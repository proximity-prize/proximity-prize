import ProximityPrize.SubmissionLower.Link24Sites
import ProximityPrize.SubmissionLower.Solve13Graph

/-! One surface for the whole regular part of a lower point factor.
Failure, integration and simple cuts are charged at its actual mass. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Solve87 : ContactRegime87 := {tier := 0}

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
