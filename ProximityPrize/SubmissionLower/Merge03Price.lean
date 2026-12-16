import ProximityPrize.SubmissionLower.DynamicAssign
import ProximityPrize.SubmissionLower.Supply87
import ProximityPrize.SubmissionLower.Link14
import ProximityPrize.SubmissionLower.Link24Boundary
import ProximityPrize.SubmissionLower.SolveCore88
import ProximityPrize.SubmissionLower.Solve12Head

/-!
Price only the labels left after each restriction. The early partition chooses a
pole pair separately on the incident labels of each irreducible factor. On its complement we can choose a fresh point equation. A label
with any retained witness in the union of the candidate lists is kept, even
when it fails the test for its own first factor.

The head tariff uses orders 8949, 11017, 11648, 12363 and 12600 according to degree.
The point factors not dividing the head share one delay inequality with the head itself.
This pays the linear part without changing the retained-group charge.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Merge03
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row)
open Join03 (Word Messages Jets Surface Head Point RadicalFactors Branch mark incident)
open Part19 (Messages6979)
open Koala6978.Jet4.Subcase2bCore (shape4 one_le_totalDegree_of_irreducible)
open scoped Classical BigOperators

variable {w:Word} {s:Messages} {Γ Δ E:Finset K} {H:Head w}
    {R:Row 4} {S:Finset Jets}

local instance (priority := low) mergeWindow87 : ContactRegime87 := ⟨0⟩

/-- Assign a live label to just one prime. The common chart and mixed
intersection bound use exactly the resulting non-singleton bins. -/
theorem grouped (ready:Proof07.Retained.Verified88 0 422) (hm:Messages6979 w Γ s) (full:H.Full)
    (sub:Δ ⊆ Γ) (off: ∀ a ∈ Δ,H.product ∉ mark s a)
    (T:Finset Surface) (keep: ∀ a ∈ Δ,∃ P ∈ T,Crit02.Kept w s a P) :
    Solve12.charge H + Δ.card ≤ 261000000000000000 + T.card:=by
  obtain ⟨U,B,_,total,grp,disj⟩:=
    Part27.retained_assignment Δ T (Crit02.Kept w s) keep
  have groups (P:Surface) (hP:P ∈ U) :
      2 ≤ (B P).card ∧ B P ⊆ Γ ∧ ∀ a ∈ B P,Crit02.Allowed w s a P:=
    ⟨(grp P hP).1,fun a ha => sub ((grp P hP).2 a ha).1,
      fun a ha => ((grp P hP).2 a ha).2.2⟩
  have piece (P:Surface) (hP:P ∈ U):Branch w P ∧ H.product ∉ P:=by
    obtain ⟨a,ha⟩:=card_pos.mp ((by decide:0 < 2).trans_le (grp P hP).1)
    obtain ⟨inD,hw,ok⟩:= (grp P hP).2 a ha
    exact ⟨Crit02.branch ok.1,fun h => off a inD (hw.1.native h)⟩
  obtain ⟨D,rfl,rfl,_⟩:=Crit02.retained_groups hm groups disj
  have price:=Solve12.accountAll88 D full (fun P hp => (piece P hp).1)
    (fun P hp => (piece P hp).2) ready
  have covered:Δ.card ≤ T.card + D.paid.card:=by
    rw [D.paid_card]
    exact total
  omega

/-- Every factor gets its own candidate list. Only incidences outside
the head are used. -/
theorem lists (hm:Messages6979 w Γ s) (full:H.Full)
    (hp:Point Γ s R) (hs:RadicalFactors (Part21.generic R) S) :
    ∃ L:Jets → Finset Surface,∀ g ∈ S,
      (L g).card ≤ Crit02.limit g ∧
      (Crit02.lacking w s (Crit02.outside Γ ∅ s H g) (L g)).card ≤ Crit02.rate w g:=by
  have bd:Link24.Boundaries Γ ∅ s H S:=Link24.boundaries hm hp hs
  have each (g:Jets) (hg:g ∈ S):=Link24.all_factors hm hp full hs bd hg
  unfold Crit02.Covered at each
  choose! L hL using each
  exact ⟨L,hL⟩

/-- The list cost and failed test cost obey different degree constraints.
The extra tariff depends on the true delay of the irreducible factor. -/
theorem point_bill (w:Word) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S) :
    (∑ f ∈ S,Crit02.limit f) ≤ 11641802 ∧
    (∑ f ∈ S,Crit02.rate w f) ≤ 13647642660369933:=by
  refine ⟨?_,Proof05.deletion_budget w hp hs⟩
  have total:= (Proof05.factor_caps hp hs).1
  have cmp: (∑ f ∈ S,Crit02.limit f) ≤
      ∑ f ∈ S,(shape4 f).b * (32160+358+1):=by
    apply sum_le_sum
    intro f hf
    unfold Crit02.limit
    apply Nat.mul_le_mul_left
    have h:= (single_le_sum (f:=fun g:Jets => (shape4 g).b)
      (fun _ _ => Nat.zero_le _) hf).trans total
    omega
  rw [← sum_mul] at cmp
  exact cmp.trans (Nat.mul_le_mul_right _ total)

theorem outside_price (ready:Proof07.Retained.Verified88 0 422) (hm:Messages6979 w Γ s) (full:H.Full)
    (off: ∀ a ∈ Γ,H.product ∉ mark s a) :
    Solve12.charge H + Γ.card ≤ 274647642672011735:=by
  obtain ⟨Q,hp⟩:=Join03.point_of_good (Crit02.good hm)
  obtain ⟨S,hs,cov⟩:=Join03.point_factors hp
  obtain ⟨L,hL⟩:=lists hm full hp hs
  let T:=S.biUnion L
  let bad:=Crit02.lacking w s Γ T
  have sub:bad ⊆ Γ:=filter_subset _ _
  have ok (a:K) (ha:a ∈ Γ \ bad): ∃ P ∈ T,Crit02.Kept w s a P:=by
    obtain ⟨inG,h⟩:=mem_sdiff.mp ha
    exact Classical.byContradiction fun no => h (mem_filter.mpr ⟨inG,no⟩)
  have grp:=grouped ready hm full (show Γ \ bad ⊆ Γ from sdiff_subset)
    (fun a ha => off a (mem_sdiff.mp ha).1) T ok
  have sizes:=point_bill w hp hs
  have nt:T.card ≤ 11641802:=
    card_biUnion_le.trans ((sum_le_sum fun f hf => (hL f hf).1).trans sizes.1)
  let U:= S.filter (fun f => ¬ f ∣ H.product)
  have subU : U ⊆ S := filter_subset _ _
  let lost:=fun f => Crit02.lacking w s (Crit02.outside Γ ∅ s H f) (L f)
  have miss:bad ⊆ U.biUnion lost:=by
    intro a ha
    obtain ⟨ag,no⟩:=mem_filter.mp ha
    obtain ⟨f,hf,hit⟩:=cov a ag
    have ax:a ∈ Crit02.outside Γ ∅ s H f:=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ag,notMem_empty _⟩,hit⟩,off a ag⟩
    have nohead : ¬ f ∣ H.product := fun hd => off a ag ((mark s a).mem_of_dvd hd hit)
    refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,nohead⟩,mem_filter.mpr ⟨ax,?_⟩⟩
    rintro ⟨P,hP,k⟩
    exact no ⟨P,mem_biUnion.mpr ⟨f,hf,hP⟩,k⟩
  have cost : bad.card ≤ ∑ f ∈ U, Crit02.rate w f :=
    (card_le_card miss).trans
      (card_biUnion_le.trans (sum_le_sum fun f hf => (hL f (subU hf)).2))
  have nb := (Finset.sum_le_sum_of_subset subU (f:=fun f => Crit02.rate w f)).trans sizes.2
  have split:=card_sdiff_add_card_eq_card sub
  omega

/-- Keep the actual intersection size, even when the given pole book
has labels outside the family. -/
theorem price_pair (ready:Proof07.Retained.Verified88 0 422) (hm:Messages6979 w Γ s) (A:Finish14.Supply87 Γ E s)
    (H:Head w) (full:H.Full) :
    Γ.card ≤ 274647642672011735 + (Γ ∩ E).card:=by
  obtain ⟨D⟩:=Proof05.first_partition Γ E s H
  have sub:D.rest ⊆ Γ:=fun a ha => (mem_sdiff.mp ((D.off a).mp ha).1).1
  have early := early_total hm A D (fun h => Solve12.subproduct h) (fun hf => Solve12.factor_delayed hf)
  have rest:=outside_price ready (hm.mono sub) full (fun a ha => ((D.off a).mp ha).2)
  have eq:=D.count
  have cut:=card_sdiff_add_card_inter Γ E
  omega

end
end Koala6979.Merge03
