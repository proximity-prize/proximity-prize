import ProximityPrize.SubmissionLower.Link24Join
import ProximityPrize.SubmissionLower.Solve15Dimension
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Critical02
import ProximityPrize.SubmissionLower.Solve13Graph

section Pack
/-! From local intersection orders to the site tests in Crit02.
The curve's set of labels includes every incident mark. The allocated
order may be zero even at some of those marks. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Sites87 : ContactRegime87 := ⟨0⟩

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
end Pack

section Pack
/-! One surface for the whole regular part of a lower point factor.
Failure, integration and simple cuts are charged at its actual mass. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Solve87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row Geom shape extend atJet indexDegree taylorLength InBox TrueWeightLE)
open K1_13_6 (separant toGeneric membershipTest markIdeal GeoJets)
open K1_13_6_3 (SimpleCut)
open K1_13_7_2 (liftLower lowerFlow)
open Koala6978.Jet4.Subcase2b (toGen)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2bSing (trueWeight_lowerFlow)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv)
open Join03 (Word Messages Surface Jets Point)
open Part19 (Messages6979)
open Part26 (extendJets)
open Proof04 (deg idx rowMap)
open Proof06 (point components Survivor Stable flow)
open Solve13 (unpaid success Ready routed curveHit surfaceHit)
open Crit02 (lowerRate lowerSize)
open MvPolynomial (pderiv)
open scoped Classical BigOperators

variable {Γ Δ:Finset K} {s:Messages} {w:Word} {a:K} {F:Row 3}
  {R:Row 4} {g:Jets} {b j:ℕ} {P:Surface}

theorem lower_eq (F:Row 3):lowerFlow F = totalDeriv F:=flow_lift F

theorem of_simple_cut {G:Row 4} {«Z» W:Ideal GeoJets} (cut:SimpleCut G «Z» W) :
    SimpleSection G «Z» W:= ⟨cut.proper,cut.minimal,cut.one,cut.next⟩

theorem Regular.span (h:Regular F) :
    (Ideal.span {row₀ F,row₁ F}).IsMinimalPrime (component F):=by
  rw [← Part23.pairIdeal_eq]
  exact h.minimal

theorem Regular.only (h:Regular F)
    (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0)
    (hp:P ∈ components (row₀ F) (row₁ F)) (here:P ≤ point s a) :
    P = component F:=by
  have hm:=Ideal.mem_minimalPrimesFinset.mp hp
  rw [← Part23.pairIdeal_eq] at hm
  exact h.unique hm (fun hx => (pivot_at F _).mpr hd (here hx))

theorem Regular.ready (h:Regular F) (ir:Irreducible (liftLower F))
    (light:TrueWeightLE (liftLower F) 2130706432)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j) :
    Ready (liftLower F) (totalDeriv F) ∧ TrueWeightLE (totalDeriv F) 2130706432:=by
  have light' :=trueWeight_lowerFlow light
  rw [lower_eq] at light'
  refine ⟨⟨?_,ir,light,fun m hm => (light' m hm).trans (by decide)⟩,light'⟩
  have hp:Prime (row₀ F):=by
    rw [row₀,Proof04.rowMap_lift]
    exact Proof04.up_prime (Proof04.rowMap_prime h.irr h.top)
  have d₀: (row₀ F).totalDegree ≤ 358:= (Crit02.lower_shape F).1.le.trans (db.trans ub)
  have d₁: (row₁ F).totalDegree ≤ 358:=by
    rw [← MvPolynomial.weightedTotalDegree_one,row₁,Proof04.rowMap_wt,
      MvPolynomial.weightedTotalDegree_one]
    exact (flow_shape hb hj db dj).1.trans ub
  exact ⟨hp.irreducible,h.coprime.symm,Nat.mul_le_mul d₀ (d₁.trans (by decide))⟩

/-- The alternative to an open mark is a coefficient image on this
very surface or a curve charged to its own membership divisor. -/
theorem Regular.route (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j)
    (r:Ready (liftLower F) (totalDeriv F)) (light:TrueWeightLE (totalDeriv F) 2130706432)
    (hr:Survivor (Part21.U w) (component F)) (st:Stable (flow (row₁ F)) (component F))
    (short: (s a).natDegree < taylorLength)
    (hf:atJet F (extend (s a)) = 0) (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0)
    (bad: ¬ success w s a (component F)) :
    surfaceHit (totalDeriv F) s (component F) a ∨ curveHit (totalDeriv F) s (component F) a:=by
  let G:=totalDeriv F
  let S:=extend (s a)
  have z:=Solve13.survivor_lift hr
  have hz: (surface F).IsPrime:=h.nonsplit hf hd
  have inc:surface F ≤ markIdeal S:=Part26.branch_through_mark
    ((Link24.over F).trans_le (incidence hf hd))
  have reg:atJet (separant G) S ≠ 0:= (regular_at F _).mpr hd
  have inq:row₁ F ∈ component F:=h.span.le (Ideal.subset_span (by simp))
  have sub:toGeneric G ∈ surface F:= (surface_row F G).mpr inq
  have route:routed s G (liftLower F) G (component F) a:=by
    by_cases all:toGeneric (membershipTest G) ∈ surface F
    · exact Solve13.integrated_route short r h.span light inq (Or.inl light) z rfl st
        hz le_rfl inc reg all h.invariant (Or.inl rfl)
    by_cases ex: ∃ W:Ideal GeoJets,SimpleCut G (surface F) W ∧ W ≤ markIdeal S
    · obtain ⟨W,cut,hit⟩:=ex
      have data:=h.simple hz (of_simple_cut cut)
      have testW:toGeneric (membershipTest G) ∈ W:=
        cut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      exact Solve13.integrated_route short r h.span light inq (Or.inl light) z rfl st
        data.prime (le_sup_left.trans cut.minimal.le) hit reg testW data.invariant (Or.inr cut)
    have small:InBox (shape G) ⟨600,400,100⟩:=
      Proof05.box_trans (flow_shape hb hj db dj)
        ⟨ub.trans (by decide),(Nat.succ_le_succ uj).trans (by decide),(by decide:1 ≤ 100)⟩
    exact (bad ⟨h.witness hb ub hj uj db dj hf hd,hr,G,small,
      sub,h.invariant,inc,reg,all,fun W cut hit => ex ⟨W,cut,hit⟩⟩).elim
  rcases route with ⟨T,ht,le,paid⟩ | curve
  · have he:=h.only hd ht le
    rw [he] at paid
    have hs:toGen (separant G) ∉ component F:=by
      change rowMap (separant (totalDeriv F)) ∉ component F
      rw [sep_flow]
      exact h.opened
    exact Or.inl (Solve13.surface_chart (F:=G) hr inq hs paid)
  exact Or.inr curve

/-- A lower bound on the one graph term from the unpaid labels. The
original index cap is used in both the failure and final statements. -/
theorem Regular.unpaid_le (h:Regular F) (hm:Messages6979 w Δ s)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j)
    (ir:Irreducible (liftLower F)) (light:TrueWeightLE (liftLower F) 2130706432)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    ((unpaid w s Δ {component F}).card:ℝ) ≤
      lowerRate b j * term F (plane hb (by omega:0 < j)):=by
  have d:F.totalDegree ≤ b:=by
    rw [← db,deg,Proof04.rowMap_wt,MvPolynomial.weightedTotalDegree_one]
  have i:indexDegree F ≤ j:=by
    rw [← dj,idx,Proof04.rowMap_wt,K1_13_1.indexDegree_eq]
  have pj:0 < j:=by omega
  let P:=component F
  let L:=unpaid w s Δ {P}
  have hl:L ⊆ Δ:=filter_subset _ _
  have up:Part23.Upper (plane hb pj) P 2 (lowerSize b j):=by
    subst b j
    exact (upper_four h hb hj).of_le h.minimal.le
  have hr:3208120 ≤ lowerRate b j:=by
    unfold lowerRate Crit02.lambda
    linarith only [Crit02.qge hb ub j]
  rw [h.term_eq]
  change (L.card:ℝ) ≤ lowerRate b j * Part23.delta (plane hb pj) P 2
  rcases L.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg ((by norm_num: (0:ℝ) ≤ 3208120).trans hr) up.delta_nonneg
  obtain ⟨rd,lq⟩:=h.ready ir light hb ub hj d i
  have onP (x:K) (hx:x ∈ L):P ≤ point s x:=
    incidence (here x (hl hx)) (reg x (hl hx))
  have regq (x:K) (hx:x ∈ L):row₁ F ∈ point s x ∧ pderiv 3 (row₁ F) ∉ point s x:=by
    refine ⟨onP x hx (h.span.le (Ideal.subset_span (by simp))),?_⟩
    rw [pivot_eq,pivot_at]
    exact reg x (hl hx)
  have box:=flow_shape hb hj d i
  have bq:InBox (shape4 (row₁ F)) ⟨358,156,48⟩:=by
    change InBox (shape4 (toGen (totalDeriv F))) _
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen]
    exact Proof05.box_trans box ⟨ub,Nat.succ_le_succ uj,(by decide:1 ≤ 48)⟩
  have row:=Proof06.lower_row (here a (hl ha)) (reg a (hl ha))
  rw [lower_eq] at row
  obtain ⟨_,_,z₂,d₂,d₃,q⟩:=row
  have fac:=Crit02.factorial (g:=row₁ F) (s:=s) (a:=a) (regq a ha).1 (regq a ha).2
  obtain ⟨_,route⟩:= (Solve13.source hm).graph rd.pair h.span (onP a ha)
    z₂ q bq d₂ d₃ fac hb ub pj
  rcases route with cut | ⟨sur,_⟩
  · have site:=h.sections (hm.mono hl) hb hj d i
      (fun x hx => here x (hl hx)) (fun x hx => reg x (hl hx))
    have paid:=Crit02.charge hm hb pj h.minimal.isPrime up (by decide:0 < 1)
      (by norm_num: (0:ℚ) < 4) cut hl ⟨a,ha⟩ onP regq site
    simp only [Nat.cast_one,Rat.cast_ofNat,one_mul] at paid
    exact paid
  have st:= (rd.pair.graph_stable h.span (fun e => d₃ (onP a ha e))
    (fun e => d₂ (onP a ha e)) z₂ q).2
  have larger:=Solve13.padded_upper hb pj up
  have cost:=Solve13.continued_cost (F:=totalDeriv F) (hm.mono hl) hb
    (by omega:3 ≤ j+1) larger sur box.1 box.2.1
    (fun x hx => (regular_at F _).mpr (reg x (hl hx)))
    (fun x hx => h.route hb ub hj uj d i rd lq sur st (Solve13.short hm x (hl hx))
      (here x (hl hx)) (reg x (hl hx)) (fun ok =>
        (mem_filter.mp hx).2 ⟨P,mem_singleton_self P,ok⟩))
  have bound:=cost.trans (mul_le_mul_of_nonneg_left larger.delta_le (by norm_num))
  exact bound.trans ((show (802030:ℝ)*(4 * Part23.delta (plane hb pj) P 2) =
      3208120 * Part23.delta (plane hb pj) P 2 by ring).le.trans
    (mul_le_mul_of_nonneg_right hr up.delta_nonneg))


end
end Koala6979.Link24
end Pack

section Pack
/-! A canonical deletion set for an actual lower factor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Factor87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row Geom atJet extend InBox Shape shape)
open K1_13_6 (toGeneric separant membershipTest markIdeal)
open K1_13_6_3 (SimpleCut)
open K1_13_7_2 (liftLower)
open Koala6978.Jet4.AlgGeo (totalDeriv)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part19 (Messages6979)
open Proof04 (deg idx rowMap)
open Join03 (Point Jets Word Messages mark Retains)
open Solve13 (unpaid success)
open Crit02 (lowerRate lowerSize)
open MvPolynomial (pderiv)
open scoped Classical ENat

variable {Γ Δ:Finset K} {s:Messages} {w:Word} {a:K}
  {F:Row 3} {g:Jets} {R:Row 4} {b j:ℕ}

/-- Success can be checked on the actual total derivative. In particular
there is no existential quantifier over auxiliary regular charts. -/
theorem Regular.success_iff (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:F.totalDegree ≤ b) (dj:K1_13.indexDegree F ≤ j)
    (hf:atJet F (extend (s a)) = 0)
    (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    success w s a (component F) ↔
      Retains w (component F) ∧ test (totalDeriv F) ∉ component F ∧
      ∀ W,SimpleCut (totalDeriv F) (surface F) W → ¬ W ≤ markIdeal (extend (s a)):=by
  let G:=totalDeriv F
  letI hp:=h.minimal.isPrime
  have hz:=h.nonsplit hf hd
  have reg:atJet (separant G) (extend (s a)) ≠ 0:= (regular_at F _).mpr hd
  have mem:toGeneric G ∈ surface F:=
    (surface_row F G).mpr (h.span.le (Ideal.subset_span (by simp [G,row₁])))
  have e:toGeneric (membershipTest G) ∈ surface F ↔ test G ∈ component F:=
    surface_row _ _
  constructor
  · rintro ⟨_,sur,_,_,opened⟩
    have hG:=opened.transfer hz mem reg
    exact ⟨(Solve13.survivor_branch sur).retains,mt e.mpr hG.2.2.2.2.1,hG.2.2.2.2.2⟩
  rintro ⟨keep,out,no⟩
  obtain ⟨ht,hl⟩:=h.fibre hz
  have z:Proof06.Lift (component F) (surface F):=
    ⟨hz,Link24.over F,ht,hl.trans_lt (by exact_mod_cast (by decide:1 < K1.p))⟩
  have sur:Proof06.Survivor (Part21.U w) (component F):=by
    refine ⟨_,z,rfl,?_⟩
    intro r x hx
    exact (Koala6977.HigherDetect.sym_iff (P:=component F) (r:=r-3) (f:=x)).mpr
      (keep.span hp r hx)
  have box:InBox (shape G) ⟨600,400,100⟩:=
    Proof05.box_trans (flow_shape hb hj db dj)
      ⟨ub.trans (by decide),(Nat.succ_le_succ uj).trans (by decide),(by decide:1 ≤ 100)⟩
  exact ⟨h.witness hb ub hj uj db dj hf hd,sur,G,box,mem,h.invariant,
    Part26.branch_through_mark ((Link24.over F).trans_le (incidence hf hd)),reg,mt e.mp out,no⟩

theorem physical_degrees (rep:Proof05.Represents g (liftLower F)) :
    deg (rowMap F) = (shape4 g).b ∧ idx (rowMap F) = (shape4 g).j:=by
  have e:=Crit02.represents_shape rep
  rw [deg,idx,Proof04.rowMap_wt,Proof04.rowMap_wt,
    MvPolynomial.weightedTotalDegree_one,← K1_13_1.indexDegree_eq]
  exact ⟨(Crit02.lower_shape F).1.symm.trans (congrArg Shape.b e),
    (Crit02.lower_shape F).2.symm.trans (congrArg Shape.j e)⟩

def deleted (w:Word) (s:Messages) (Δ:Finset K) (F:Row 3):=
  unpaid w s Δ {component F}

theorem bounds_at (h:Regular F) (hb:0 < b) (hj:2 ≤ j)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j) :
    let V:=plane hb (by omega:0 < j)
    (b:ℝ) * (min b j:ℕ) ≤ term F V ∧ term F V ≤ lowerSize b j:=by
  subst b j
  exact regular_four h hb hj

/-- Combined lower bound at the original Solve13 slope, in the
normalization of the pair budget. The upper bound is its polar price. -/
theorem contribution (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ) (ne:Δ.Nonempty)
    (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (dvd:g ∣ Part21.generic R) (box:InBox (shape4 g) ⟨358,155,48⟩)
    (hb:0 < (shape4 g).b) (hj:2 ≤ (shape4 g).j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    let b:= (shape4 g).b
    let j:= (shape4 g).j
    let V:=plane hb (by omega:0 < j)
    max ((b:ℝ) * (min b j:ℕ)) (((deleted w s Δ F).card:ℝ) / lowerRate b j)
        ≤ term F V ∧ term F V ≤ lowerSize b j:=by
  obtain ⟨a,ha⟩:=ne
  obtain ⟨db,dj⟩:=physical_degrees rep
  have d:F.totalDegree ≤ 358:=by
    rw [deg,Proof04.rowMap_wt,MvPolynomial.weightedTotalDegree_one] at db
    exact db.le.trans box.1
  have h:=regular_of_lift rep.irr d (reg a ha)
  have light:=Solve13.lower_weight hp rep dvd (here a ha) (reg a ha)
  have cost:=h.unpaid_le (hm.mono sub) hb box.1 hj box.2.1 db dj rep.irr light here reg
  have price:0 < lowerRate (shape4 g).b (shape4 g).j:=
    lt_of_lt_of_le (by norm_num) (Crit02.rate_lower hb box.1 _).1
  have bounds:=bounds_at h hb hj db dj
  dsimp only at bounds ⊢
  refine ⟨max_le bounds.1 ((div_le_iff₀ price).mpr ?_),bounds.2⟩
  rw [mul_comm]
  exact cost

/-- This version includes the empty regular locus. Its deletion set
and its surface are explicit, so the list bound is one. -/
theorem singleton (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (dvd:g ∣ Part21.generic R) (box:InBox (shape4 g) ⟨358,155,48⟩)
    (hb:0 < (shape4 g).b) (hj:2 ≤ (shape4 g).j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    ((deleted w s Δ F).card:ℝ) ≤ max 0
      (lowerRate (shape4 g).b (shape4 g).j * lowerSize (shape4 g).b (shape4 g).j) ∧
    ∀ a ∈ Δ,a ∉ deleted w s Δ F →
      Join03.Branch w (component F) ∧ Join03.Witness s a (component F) ∧
        Solve13.allow w s a (component F):=by
  constructor
  · rcases Δ.eq_empty_or_nonempty with empty | ne
    · simp [empty,deleted,unpaid]
    have price:0 < lowerRate (shape4 g).b (shape4 g).j:=
      lt_of_lt_of_le (by norm_num) (Crit02.rate_lower hb box.1 _).1
    obtain ⟨lo,hi⟩:=contribution hm sub ne hp rep dvd box hb hj here reg
    have e:= (div_le_iff₀ price).mp ((le_max_right _ _).trans (lo.trans hi))
    exact le_max_of_le_right (e.trans_eq (mul_comm _ _))
  intro a ha out
  obtain ⟨P,hP,branch,witness,allow⟩:=Solve13.local_assignment
    (T:= {component F}) ha out
  rw [mem_singleton.mp hP] at branch witness allow
  exact ⟨branch,witness,allow⟩


end
end Koala6979.Link24
end Pack
