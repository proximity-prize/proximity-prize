import ProximityPrize.SubmissionLower.Link14
import ProximityPrize.SubmissionLower.Link24Boundary
import ProximityPrize.SubmissionLower.Solve12
import ProximityPrize.SubmissionLower.Solve12Head

/-!
Price only the labels left after each restriction. The early partition uses one
pole pair. On its complement we can choose a fresh point equation. A label
with any retained witness in the union of the candidate lists is kept, even
when it fails the test for its own first factor.

The correction for contact order 13072 is additive in the head index.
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

/-- Transfer the open, singular and missed-boundary prices to the
integer tariff, at the actual factor shape. -/
theorem early_fibre (hm:Messages6979 w Γ s) (A:Solve14.Pair Γ E s)
    (he:E.card ≤ 59600) {f:Jets} (hf:f ∈ H.factors) :
    (incident Γ E s f).card ≤
      Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j:=by
  have state:=Solve12.factor_state (H:=H) hf
  by_cases small: (shape4 f).b ≤ 1
  · have eq:=le_antisymm small (one_le_totalDegree_of_irreducible (H.irr f hf))
    exact (Crit01.early_linear (H:=H) (seed:=E) hm hf small).trans
      ((Solve12.linear state eq).trans (Nat.le_add_right _ _))
  have big:2 ≤ (shape4 f).b:=by omega
  have bank:Crit01.LowerBanks Γ E s A.r A.h:=
    ⟨he,A.nr,A.nh,A.rb,A.rj,A.hb,A.hj,by
      have ho:=A.contact
      unfold Crit01.OrderAt
      generalize (13072:ℕ) = n at ho ⊢
      exact ho⟩
  have bill:=Link14.early_bound (H:=H) hm bank hf big
  have hlam_le : Crit01.lam ≤ Solve12.Vol.lam := by
    norm_num [Crit01.lam, Part25.lowLambda, Solve12.Vol.lam]
  have hlam0 : (0 : ℝ) ≤ Crit01.lam := Crit01.lam_pos.le
  have hyz : 0 ≤ Proof04.Y (shape4 f).b (shape4 f).j ∧ 0 ≤ Proof04.Z (shape4 f).b (shape4 f).j := by
    rw [Solve12.Vol.Y_eq, Solve12.Vol.Z_eq]
    rcases state with ⟨h0, _⟩ | ⟨hj1, hj2, hjb, hbl⟩
    · omega
    have hchk : ∀ j : Fin 10, ∀ b : Fin 41,
        2 ≤ b.val → j.val + 3 ≤ 3 * b.val → b.val ≤ Solve12.lastB (j.val + 3) →
        0 ≤ Solve12.Vol.y b.val (j.val + 3) ∧ 0 ≤ Solve12.Vol.z b.val (j.val + 3) := by
      decide +kernel
    have hle : (shape4 f).b ≤ 40 := by
      refine hbl.trans ?_
      have hjv := hj1; have hjv2 := hj2
      generalize (shape4 f).j = jv at hjv hjv2 ⊢
      interval_cases jv <;> decide
    have hres := hchk ⟨(shape4 f).j - 3, by omega⟩ ⟨(shape4 f).b, by omega⟩ big (by dsimp; omega)
      (by dsimp; rwa [Nat.sub_add_cancel hj1])
    dsimp at hres
    rw [Nat.sub_add_cancel hj1] at hres
    exact ⟨div_nonneg (by exact_mod_cast hres.1) (by norm_num),
      div_nonneg (by exact_mod_cast hres.2) (by norm_num)⟩
  have lt:Crit01.earlyCost (shape4 f).b (shape4 f).j <
      ((Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j:ℕ):ℝ)
        + 1:=by
    have vol:= (Solve12.Vol.bound state big).1
    have hle : Crit01.earlyCost (shape4 f).b (shape4 f).j ≤
        max (Solve12.Vol.g₁ (shape4 f).b (shape4 f).j) (Solve12.Vol.g₂ (shape4 f).b (shape4 f).j) +
        Solve12.Vol.singular (shape4 f).b (shape4 f).j + Solve12.Vol.edge (shape4 f).b := by
      unfold Crit01.earlyCost Crit01.earlyRegularCost Crit01.topBoundary Crit01.ordinary
        Solve12.Vol.g₁ Solve12.Vol.g₂ Solve12.Vol.singular Solve12.Vol.edge
      have hrho : Crit01.rho = Solve12.Vol.rho := by norm_num [Crit01.rho, Solve12.Vol.rho]
      have hb2 : (0 : ℝ) ≤ ((shape4 f).b : ℝ)^2 - 1 := by
        have : (2 : ℝ) ≤ (shape4 f).b := by exact_mod_cast big
        nlinarith
      have hsq : Crit01.lam ^ 2 ≤ Solve12.Vol.lam ^ 2 := by nlinarith
      have hy0 := hyz.1
      have hz0 := hyz.2
      have hreg : max (Proof04.Z (shape4 f).b (shape4 f).j * Crit01.rho ^ 3 * (133500 : ℝ) ^ 2)
          (Proof04.R₀ (shape4 f).b (shape4 f).j * (133500 + 3800) * (133500 + 8400) +
            Proof04.Z (shape4 f).b (shape4 f).j * 133500 *
              (Crit01.lam ^ 2 / 3801 + (133500 + 3800) * (Crit01.lam / 4601))) ≤
          max (Proof04.Z (shape4 f).b (shape4 f).j * Solve12.Vol.rho ^ 3 * (133500 : ℝ) ^ 2)
          (Proof04.R₀ (shape4 f).b (shape4 f).j * (133500 + 3800) * (133500 + 8400) +
            Proof04.Z (shape4 f).b (shape4 f).j * 133500 *
              (Solve12.Vol.lam ^ 2 / 3801 + (133500 + 3800) * (Solve12.Vol.lam / 4601))) := by
        rw [hrho]
        apply max_le_max le_rfl
        have : Crit01.lam ^ 2 / 3801 + (133500 + 3800) * (Crit01.lam / 4601) ≤
            Solve12.Vol.lam ^ 2 / 3801 + (133500 + 3800) * (Solve12.Vol.lam / 4601) := by linarith
        nlinarith
      have hsing : 3 * Crit01.lam ^ 2 * Proof04.Y (shape4 f).b (shape4 f).j ≤
          3 * Solve12.Vol.lam ^ 2 * Proof04.Y (shape4 f).b (shape4 f).j := by nlinarith
      have hedge : (((shape4 f).b : ℝ)^2 - 1) * (((shape4 f).b : ℝ)^2 * (2 * Crit01.lam + 1)) ≤
          (((shape4 f).b : ℝ)^2 - 1) * (((shape4 f).b : ℝ)^2 * (2 * Solve12.Vol.lam + 1)) := by
        have hpos : (0 : ℝ) ≤ (((shape4 f).b : ℝ)^2 - 1) * ((shape4 f).b : ℝ)^2 := by positivity
        nlinarith
      linarith
    push_cast at vol ⊢
    exact hle.trans_lt vol
  exact Nat.le_of_lt_succ (by exact_mod_cast bill.trans_lt lt)

/-- Only the assigned fibres enter the sum, so overlap on the early
divisor cannot spend the same label twice. -/
theorem early_sum (hm:Messages6979 w Γ s) (A:Solve14.Pair Γ E s)
    (he:E.card ≤ 59600) (D:Proof05.First Γ E s H) :
    (∑ f ∈ H.factors,(D.early f).card) ≤
      Solve12.charge H + Solve12.Vol.surcharge (shape4 H.product).j:=by
  unfold Solve12.charge
  rw [H.shape.1,H.shape.2.1]
  refine Part28.early_bound H.factors (fun f => (shape4 f).b) (fun f => (shape4 f).j)
    (fun f => (D.early f).card) H.state
    (fun b j => Solve12.price b j + Solve12.Vol.surcharge j)
    (fun T sub => ⟨H.feasible T sub,T,sub,rfl,rfl⟩) ?_ ?_
  · intro f hf
    refine le_trans (card_le_card ?_) (early_fibre (H:=H) hm A he hf)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp (D.fibres.inside f hf ha)).1,
      D.fibres.on f hf a ha⟩
  · intro x y u v hx hu ht
    rw [add_add_add_comm]
    apply Nat.add_le_add (Solve12.merge H x y u v hx hu ht)
    apply Solve12.Vol.surcharge_sub
    rcases Solve12.subproduct ht with ⟨_,hz⟩ | ⟨_,hi,_,_⟩
    · omega
    · exact hi

/-- Assign a live label to just one prime. The common chart and mixed
intersection bound use exactly the resulting non-singleton bins. -/
theorem grouped (hm:Messages6979 w Γ s) (full:H.Full)
    (sub:Δ ⊆ Γ) (off: ∀ a ∈ Δ,H.product ∉ mark s a)
    (T:Finset Surface) (keep: ∀ a ∈ Δ,∃ P ∈ T,Crit02.Kept w s a P) :
    Solve12.charge H + Δ.card ≤ 256600000000000000 + T.card:=by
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
  have price:=Solve12.accounting D full (fun P hp => (piece P hp).1)
    (fun P hp => (piece P hp).2)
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

/-- The smaller box bounds the aggregate tariff even when every factor
pays both the ordinary rate and the extra rate. -/
private theorem tight_rate (w:Word) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S)
    (ht:K1_13.InBox (shape4 (Part21.generic R)) ⟨214,92,45⟩) :
    (∑ f ∈ S,Crit02.rate w f) ≤ 16070297914207004 := by
  have h:=Proof05.box_trans (Proof05.box_dvd (Proof05.row_nonzero hp.1) hs.2.2.1) ht
  have he:=Proof05.sum_shape S (fun x => x) (fun f hf => (hs.1 f hf).ne_zero)
  unfold K1_13.InBox at h
  rw [he.1,he.2.1] at h
  have hb:(∑ f ∈ S,(shape4 f).b) ≤ 214:=h.1
  have hj:(∑ f ∈ S,(shape4 f).j) ≤ 92:=h.2.1
  have hw:(∑ f ∈ S,Join03.ν f) ≤ 674:=by
    unfold Join03.ν
    rw [sum_add_distrib,← mul_sum]
    omega
  have hbase:121*(∑ f ∈ S,Proof05.baseCap f) ≤ 1966000000000000*674:=by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hw)
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun f _ => Proof05.base_rate f
  have hextra:63*(∑ f ∈ S,Proof05.extraCap f) ≤ 478500000000000*674:=by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hw)
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun f _ => Proof05.extra_rate f
  have both:(∑ f ∈ S,Crit02.rate w f) ≤
      (∑ f ∈ S,Proof05.baseCap f)+(∑ f ∈ S,Proof05.extraCap f):=by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro f _
    unfold Crit02.rate
    split
    · exact le_rfl
    · exact Nat.add_le_add_left (Nat.zero_le _) _
  omega

theorem point_bill (w:Word) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S)
    (ht:K1_13.InBox (shape4 (Part21.generic R)) ⟨214,92,45⟩) :
    (∑ f ∈ S,Crit02.limit f) ≤ 10984662 ∧
    (∑ f ∈ S,Crit02.rate w f) ≤ 16070297914207004:=by
  refine ⟨?_,tight_rate w hp hs ht⟩
  have total:= (Proof05.factor_caps hp hs).1
  have cmp: (∑ f ∈ S,Crit02.limit f) ≤
      ∑ f ∈ S,(shape4 f).b * (32160+338+1):=by
    apply sum_le_sum
    intro f hf
    unfold Crit02.limit
    apply Nat.mul_le_mul_left
    have h:= (single_le_sum (f:=fun g:Jets => (shape4 g).b)
      (fun _ _ => Nat.zero_le _) hf).trans total
    omega
  rw [← sum_mul] at cmp
  exact cmp.trans (Nat.mul_le_mul_right _ total)

theorem outside_price (hm:Messages6979 w Γ s) (full:H.Full)
    (off: ∀ a ∈ Γ,H.product ∉ mark s a) :
    Solve12.charge H + Γ.card ≤ 272670297925191666:=by
  obtain ⟨Q,hp,ht⟩:=Join03.point_of_good_tight (Crit02.good hm)
  obtain ⟨S,hs,cov⟩:=Join03.point_factors hp
  obtain ⟨L,hL⟩:=lists hm full hp hs
  let T:=S.biUnion L
  let bad:=Crit02.lacking w s Γ T
  have sub:bad ⊆ Γ:=filter_subset _ _
  have ok (a:K) (ha:a ∈ Γ \ bad): ∃ P ∈ T,Crit02.Kept w s a P:=by
    obtain ⟨inG,h⟩:=mem_sdiff.mp ha
    exact Classical.byContradiction fun no => h (mem_filter.mpr ⟨inG,no⟩)
  have grp:=grouped hm full (show Γ \ bad ⊆ Γ from sdiff_subset)
    (fun a ha => off a (mem_sdiff.mp ha).1) T ok
  have sizes:=point_bill w hp hs ht
  have nt:T.card ≤ 10984662:=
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
theorem price_pair (hm:Messages6979 w Γ s) (A:Solve14.Pair Γ E s)
    (he:E.card ≤ 59600) (H:Head w) (full:H.Full) :
    Γ.card ≤ 272670297925191666 + (Γ ∩ E).card:=by
  obtain ⟨D⟩:=Proof05.first_partition Γ E s H
  have sub:D.rest ⊆ Γ:=fun a ha => (mem_sdiff.mp ((D.off a).mp ha).1).1
  have early:=early_sum hm A he D
  have hj: (shape4 H.product).j ≤ 12:=by
    rcases Solve12.head_state H with ⟨_,hz⟩ | ⟨_,hi,_,_⟩
    · exact hz.le.trans (Nat.zero_le _)
    · exact hi
  have extra:Solve12.Vol.surcharge (shape4 H.product).j ≤
      0:=
    Solve12.Vol.surcharge_le hj
  have rest:=outside_price (hm.mono sub) full (fun a ha => ((D.off a).mp ha).2)
  have eq:=D.count
  have cut:=card_sdiff_add_card_inter Γ E
  omega

end
end Koala6979.Merge03
