import ProximityPrize.SubmissionLower.R6966ProofTerminalBanks
import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.R6960PrefixReceipt

import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.MiscMomFast
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.Z6969Pack0520
import ProximityPrize.SubmissionLower.Z6969Pack0424
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.Port79_46
import ProximityPrize.SubmissionLower.NativeAffineShave6978
import ProximityPrize.SubmissionLower.Z6969Pack0422
import ProximityPrize.SubmissionLower.R6960RetainedCompressionPureNodes

/-!
# Koala 69.80, upper interval 2734–33599

Based on the independent r2wholek01 HIGH §§1–5 and our 69.79
Port79_31 and UpperGlue proofs (join05 with its strict owner-width step).
Our Port79_46 supplies the rectangular sheet argument. The earlier
crit07 review motivated bounded blocks for arithmetic and the explicit
positivity and injection arguments. The underlying
CRT, rank, contact, elimination and projection theory is due to SinatrasC
and earlier contributors to the public 69.78 foundation at 26c6d07.

At agreement 179633 the previous free and helper volumes fail at 2734.
We change the first two shapes and all four seed budgets, and split the
nonlinear exception at seed degree 7 for every jet degree from 2 to 7.
The two branches share the same four jet shapes. Their last reserves are
52 and 61 respectively. Every preterminal row uses all 179633 hits.

The 179613 threshold applies to the terminal bank and the weaker word
estimates. Each such use keeps the same labelled support. The degree cap
uses only the signed overhead upper bound, independently of the model
parameter 33949. In particular there is no change of the CRT chart.

Focus27 patch of Rise09. The powered corner computations use the exact
fraction formula in the public Z6969FastHist. The two index vectors here
are for the 179633 banks.
-/

namespace Koala6980.Rise09.Part31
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
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

abbrev hits:ℕ:=179613
abbrev degreeCap:ℕ:=164670
abbrev nodes:ℕ:=262144
abbrev terminal:Shape:= ⟨2000,2788,592,400000⟩
abbrev Box:=Fin 4 → ℕ
abbrev Ideals:=Finset (Ideal Ambient)

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ:Finset K}

def word (M:P1.ModelAt 33949 u del) (i:I):L:=algebraMap K L (M.word i)

/-- This is only a lower bound for the cardinality of the original set. -/
theorem reduced_support (F:P1.FamilyAt 179633 M Γ) {γ:K} (m:γ ∈ Γ) :
    hits ≤ (F.mark γ m).bad.support.card:=
  (by decide:hits ≤ 179633).trans (F.mark γ m).bad.agreement

def incident (F:P1.FamilyAt 179633 M Γ) (J:Ideal Ambient):Finset K:=
  Γ.filter fun γ => OnJet J (M.label γ) (F.scalar γ)

private theorem label_inj (M:P1.ModelAt 33949 u del):Function.Injective M.label:=
  fun _ _ eq => sub_left_inj.mp eq

private theorem scalar_bound (F:P1.FamilyAt 179633 M Γ) {γ:K} (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with h | h
  · rw [h,natDegree_zero]
    exact Nat.zero_le _
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at h
    omega

private theorem degree_on (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    {γ:K} (hγ:γ ∈ Γ): (F.scalar γ).natDegree ≤ degreeCap:=
  (scalar_bound F hγ).trans (Nat.add_le_add_left hi 131071)

/- Count on the current regular subset. A common hit is recomputed here,
   even when some original marks were removed on a preceding visit. -/
theorem common_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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

theorem incidence (F:P1.FamilyAt 179633 M Γ) {T:Finset K} (sub:T ⊆ Γ)
    (b:ℕ) (localBound: ∀ i:I,(∃ γ ∈ T,(F.scalar γ).eval (node i) ≠ M.word i) →
      (T.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card ≤ b) :
    (hits - (persistentNodes M.word T F.scalar).card) * T.card ≤
      (nodes - (persistentNodes M.word T F.scalar).card) * b:=by
  let common:=persistentNodes M.word T F.scalar
  let free:Finset I:=univ \ common
  let agrees (γ:K) (i:I):= (F.scalar γ).eval (node i) = M.word i
  have lower (γ:K) (hγ:γ ∈ T):hits - common.card ≤ (free.filter (agrees γ)).card:=by
    let B:=F.mark γ (sub hγ)
    have hB:hits ≤ B.bad.support.card:=reduced_support F (sub hγ)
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

private theorem regular_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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
      change common.card ≤ 164670 at hc
      change 179613 * max 1 (164670 - common.card) ≤ 164670 * (179613 - common.card)
      by_cases short:164670 - common.card ≤ 1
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
The rate here is the numerator with denominator 179613. -/
def rateNum (g:ℕ):ℕ:= (hits + 2 * nodes * degreeCap) * taylorPower g

theorem root_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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

/-- The index 0 contributes zero. Grades above 80 use the seed bound alone. -/
def beta (a:ℕ):ℕ:=
  (range 81).sup fun g => ceiling ((p + 1 - g * a) * rateNum g) ((p + 1) * hits)

theorem beta_spec (a g:ℕ) (small:g ≤ 80) :
    (p + 1 - g * a) * rateNum g ≤ (p + 1) * hits * beta a:=by
  exact (ceiling_spec _ _ (by decide:0 < (p + 1) * hits)).trans
    (Nat.mul_le_mul_left _ (Finset.le_sup
      (f:=fun j => ceiling ((p + 1 - j * a) * rateNum j) ((p + 1) * hits))
      (mem_range.mpr (show g < 81 by omega))))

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
theorem curve_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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
theorem proper_cut_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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

def losses (F:P1.FamilyAt 179633 M Γ) (A B:Ideals):Finset K:=
  (A \ B).biUnion (incident F)

/-- A single proper cutter is required per failed ideal, not per label. -/
theorem visit_bound (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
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

/-- One adjacent chart for the full family. All restricted groups use it. -/
structure Chart (F:P1.FamilyAt 179633 M Γ) where
  poles:PoleData M.overhead.toNat
  crt:CRTLift poles
  regular: ∀ j i,(poles.block j).eval (nodeL i) ≠ 0
  residues: ∀ γ ∈ Γ,MarkResidues poles (M.label γ) (F.scalar γ)

theorem chart_exists (F:P1.FamilyAt 179633 M Γ):Nonempty (Chart F):=by
  obtain ⟨poles,⟨crt⟩,regular,res⟩:=Lower6960.Far6978PoleChart.of_family M F
  exact ⟨⟨poles,crt,regular,res⟩⟩

variable {F:P1.FamilyAt 179633 M Γ}

/-- A failure is lifted on the original chart at m * 179613 - 1.
The count of 179633 is used only to certify the same support. -/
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
  apply vanishes _ _ (C.residues γ mem) deg B.bad.support
    (reduced_support F mem)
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
theorem terminal_group (C:Chart F) (hi:M.overhead.toNat ≤ 33599) (G:Group) :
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
def OnSurface (F:P1.FamilyAt 179633 M Γ) (q:Surface) (γ:K):Prop:=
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
theorem paid_surfaces (C:Chart F) (hi:M.overhead.toNat ≤ 33599)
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

open K1_14_2 (ODE fixedAt)
open K1_14_2_2 (ODECaps ordinateIncl fixedOn eval_fixed)
open K1_14_2_2_2 (ComponentsOn length_le_mass ordinate_eq)
open K1_14_2_2_4 (pairCap)
open K1_14_3_2 (ProperPair)
open P1_7_4_1 (SectionGeometry)

/-- Input from the fixed-equation estimate. Only scalar equations occur
here, without any hypothesis about the terminal surfaces. -/
structure FixedCosts (F:P1.FamilyAt 179633 M Γ) (cap v:Box):Prop where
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

open K1_14_2_2 (FixedPart fixedIncl orderOn)
open K1_14_2_2R (chainCompatible)
open K1_14_2_2_3 (shiftedWord)
open K1_14_3 (NoMovingCommon)
open Lower6960.DifferentialContact (Native native_power)
open Lower6960.HelperPrefix (dual_order_of_tests exceptional_history timesShape)
open Lower6960.PrefixRows (power_caps contact_of_crt)

/-- Keep precisely the original witnesses on a subset such as the
complement of the exceptional graph. -/
def restrictFamily (F:P1.FamilyAt 179633 M Γ) {U:Finset K} (sub:U ⊆ Γ) :
    P1.FamilyAt 179633 M U:=
  ⟨F.scalar,fun γ m => F.mark γ (sub m),F.distinct.mono sub⟩

def Chart.restrict (C:Chart F) {U:Finset K} (sub:U ⊆ Γ) :
    Chart (restrictFamily F sub):=
  ⟨C.poles,C.crt,C.regular,fun γ m => C.residues γ (sub m)⟩

def MarkContact (F:P1.FamilyAt 179633 M Γ) (P:Jet) (l:ℕ):Prop:=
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

def PairTest (P Q:Jet) (l n:ℕ) (J:Ideal Ambient):Prop:=
  Native J l P ∧ Native J n Q ∧ chainCompatible P Q J

/-- A failed pair has a proper cutter at the unpowered row caps. -/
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
theorem pair_visit (hi:M.overhead.toNat ≤ 33599) {P Q:Jet} {l n:ℕ}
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


end
end Koala6980.Rise09.Part31
