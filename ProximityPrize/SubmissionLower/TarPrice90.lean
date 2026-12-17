import ProximityPrize.SubmissionLower.TarReady90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14_2 (RootAmbient SmallRootCurve OnRoot)
open K1_14_2_4 (taylorPower)
open P1_7_3 (persistentNodes hits_persistent)
private abbrev agreement : ℕ := 179497
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 133774

structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]

theorem price (T:Finset K) (z:K→K) (s:K→Polynomial K) (w:I→K)
    (J:Ideal RootAmbient) (g H:ℕ) (hg:0<g) (gc:g≤80) 
    (hcurve:SmallRootCurve J g H) (hinj:Set.InjOn z (T:Set K))
    (hmark:∀ γ∈T,OnRoot J (z γ) (s γ))
    (hw:FixedWord w T s endpointDegree) :
    (T.card:ℚ)≤((2*(g:ℚ)-1)*267551+1)*H+g :=by
  obtain ⟨U,hu,ex,n,A,W,wf,⟨b⟩⟩:=active_chart T z s J g H hg
    (gc.trans_lt (by decide)) hw.distinct hcurve hinj hmark
  have wu:FixedWord w U s endpointDegree:=
    ⟨hw.distinct.mono hu,fun _ h=>hw.degree _ (hu h),fun _ h=>hw.hits _ (hu h)⟩
  let d:=endpointDegree
  have reg : U.card≤Frame.fee g d*H+1:=by
    by_cases sm:U.card≤1
    · omega
    by_contra! h
    have cap:=persistent_card_le wu (by omega)
    have loss:=section_incidence wu (192*(g*H)+H) (fun i =>
      b.occupancy hg gc (by decide) (by decide) (show Frame.fee g d*H<U.card by omega)
      wu.degree (node i) (w i))
    have rate : blockLength-(persistentNodes w U s).card≤3*(agreement-(persistentNodes w U s).card):=by
      unfold blockLength agreement endpointDegree at *
      omega
    have pos:0<agreement-(persistentNodes w U s).card:=by
      unfold agreement endpointDegree at *
      omega
    have hh:=loss.trans (Nat.mul_le_mul_right _ rate)
    rw [mul_comm 3, mul_assoc] at hh
    have vv:=Nat.le_of_mul_le_mul_left hh pos
    have le:3*(192*(g*H)+H)≤Frame.fee g d*H:=by
      rw [←mul_assoc 192,←add_one_mul,←mul_assoc]
      apply Nat.mul_le_mul_right
      unfold Frame.fee d endpointDegree
      omega
    exact h.not_ge ((vv.trans le).trans (Nat.le_succ _))
  have hs : T.card≤((2*g-1)*267551+1)*H+g := by
    rw [←Finset.card_sdiff_add_card_eq_card hu]
    refine (Nat.add_le_add ex reg).trans ?_
    unfold taylorPower Frame.fee d endpointDegree
    rw [←add_assoc,←add_mul]
    apply Nat.add_le_add _ hg
    apply Nat.mul_le_mul_right
    omega
  have hq:= (show (T.card:ℚ)≤((((2*g-1)*267551+1)*H+g:ℕ):ℚ) by exact_mod_cast hs)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤2*g by omega),Nat.cast_one,
    Nat.cast_ofNat] using hq
end TarDX

end Band78A1.Chart90
end

