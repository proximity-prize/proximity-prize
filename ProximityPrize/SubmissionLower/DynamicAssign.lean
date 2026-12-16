import ProximityPrize.SubmissionLower.DynamicCharge
import ProximityPrize.SubmissionLower.LowRemoval6979
import ProximityPrize.SubmissionLower.DynamicRate
import ProximityPrize.SubmissionLower.Link14
import ProximityPrize.SubmissionLower.Supply87
import ProximityPrize.SubmissionLower.Proof05Low

section Pack
/- A delayed singleton can be estimated on its own section. If there
are two or more factors, it suffices to use the old prices on the two parts. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
namespace Koala6979.Solve12
noncomputable section
open Finset
open scoped Classical
open Join03 (Word Head Jets delay)
open Koala6978.Jet4.Subcase2bCore (shape4 one_le_totalDegree_of_irreducible)
variable {w : Word} {H:Head w}

theorem sum_charge (cost : Jets → ℕ)
    (state : ∀ {b j}, H.state b j → State b j)
    (one : ∀ f ∈ H.factors, cost f ≤ price (shape4 f).b (shape4 f).j)
    (late : ∀ f ∈ H.factors, 4 ≤ delay w f →
      Vol.special (shape4 f).b (shape4 f).j ≠ 0 →
      cost f ≤ Vol.special (shape4 f).b (shape4 f).j) :
    (∑ f ∈ H.factors, cost f) ≤ charge H := by
  let B := fun f : Jets => (shape4 f).b
  let J := fun f : Jets => (shape4 f).j
  have st (T : Finset Jets) (sub : T ⊆ H.factors) : State (∑ f ∈ T, B f) (∑ f ∈ T, J f) :=
    state ⟨H.feasible T sub,T,sub,rfl,rfl⟩
  have all (T : Finset Jets) (sub : T ⊆ H.factors) :
      (∑ f ∈ T, cost f) ≤ price (∑ f ∈ T, B f) (∑ f ∈ T, J f) :=
    Part28.early_bound T B J cost State price (fun U h => st U (h.trans sub))
      (fun f h => one f (sub h)) (fun _ _ _ _ => price_merge)
  unfold charge
  dsimp only
  split
  · rw [H.shape.1,H.shape.2.1]
    exact all _ le_rfl
  rename_i hdelay
  rcases H.factors.eq_empty_or_nonempty with hem | ⟨f,hf⟩
  · rw [hem,sum_empty]
    exact Nat.zero_le _
  have he : insert f (H.factors.erase f) = H.factors := insert_erase hf
  rcases (H.factors.erase f).eq_empty_or_nonempty with h | ⟨g,hg⟩
  · rw [h] at he
    have eq : H.product = f := by rw [Join03.Head.product,← he]; simp
    rw [eq] at hdelay ⊢
    rw [← he]
    simp only [insert_empty_eq,sum_singleton]
    unfold reduced
    split
    · exact one f hf
    · exact late f hf (by omega) (by assumption)
  have hs : State (B f) (J f) := by
    simpa only [sum_singleton] using st {f} (singleton_subset_iff.mpr hf)
  have ht := st (H.factors.erase f) (erase_subset _ _)
  have hw := st H.factors le_rfl
  have h₁ : 0 < B f := one_le_totalDegree_of_irreducible (H.irr f hf)
  have h₂ : 0 < ∑ a ∈ H.factors.erase f, B a :=
    (show 0 < B g from one_le_totalDegree_of_irreducible (H.irr g (mem_erase.mp hg).2)).trans_le
      (single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) hg)
  rw [H.shape.1,H.shape.2.1]
  rw [← he,sum_insert (notMem_erase _ _),sum_insert (notMem_erase _ _)] at hw
  rw [← he,sum_insert (notMem_erase _ _),sum_insert (notMem_erase _ _),sum_insert (notMem_erase _ _)]
  exact (Nat.add_le_add (one f hf) (all _ (erase_subset _ _))).trans
    (reduced_merge hs ht hw h₁ h₂)
end
end Koala6979.Solve12
#print axioms Koala6979.Solve12.sum_charge
end Pack

section Pack
/- The previous price is still valid on arbitrary factors. For some single
factors we need the smaller bound coming from the full fourth-order section. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979
noncomputable section
namespace Solve12.Vol
variable [regime87 : ContactRegime87]

def admissible (b j cost : ℕ) : Prop :=
  first b j < denominator*((cost:ℤ)+1) ∧
  dynamicSecond b j < denominator*((cost:ℤ)+1)

instance (b j cost : ℕ) : Decidable (admissible b j cost) := by
  unfold admissible
  infer_instance

theorem discounted {b j cost:ℕ} (h:admissible b j cost) (which : regime87.tier = tier88 b) :
    max (g₁ b j) (dynamicG₂ b j) + singular b j + edge b < (cost:ℝ) + 1 := by
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a < denominator*((cost:ℤ)+1)) :
      (a:ℝ)/(denominator:ℝ) < (cost:ℝ) + 1:=by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    exact_mod_cast ha
  rcases le_total (g₁ b j) (dynamicG₂ b j) with he | he
  · rw [max_eq_right he]
    exact (dynamicSecond_eq b j which).trans_lt (coe _ h.2)
  · rw [max_eq_left he]
    exact (first_eq b j).trans_lt (coe _ h.1)


theorem special_valid {b j:ℕ} (h : special b j ≠ 0) :
    2 ≤ b ∧ admissible b j (special b j) := by
  unfold special at *
  split at h <;> first | contradiction | (subst_vars; decide +kernel)

end Solve12.Vol
namespace Companion
variable [regime87 : ContactRegime87]
open P1 (K)
open Join03 (Word Messages Jets Head incident)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part19 (Messages6979)
open Crit01 (lam)
variable {w:Word} {s:Messages} {Γ seed:Finset K} {f:Jets} {H:Head w}

theorem special_fibre (pay : Regular) (hm : Messages6979 w Γ s)
    (hf : f ∈ H.factors) (hd : 4 ≤ Join03.delay w f)
    (special : Solve12.Vol.special (shape4 f).b (shape4 f).j ≠ 0)
    (which : regime87.tier = tier88 (shape4 f).b) :
    (incident Γ seed s f).card ≤ Solve12.Vol.special (shape4 f).b (shape4 f).j := by
  obtain ⟨hb,cert⟩ := Solve12.Vol.special_valid special
  have bill := early_bound (seed:=seed) pay hm hf hb hd
  have eq:Crit01.lam = Solve12.Vol.lam:=by
    norm_num [Crit01.lam,Part25.lowLambda,Solve12.Vol.lam]
  have lt : charge (shape4 f).b (shape4 f).j + 3*lam^2*Proof04.Y (shape4 f).b (shape4 f).j +
      Crit01.topBoundary (shape4 f).b <
      (Solve12.Vol.special (shape4 f).b (shape4 f).j:ℝ)+1 := by
    unfold charge Crit01.topBoundary Crit01.ordinary
    rw [eq]
    exact Solve12.Vol.discounted cert which
  exact Nat.le_of_lt_succ (by exact_mod_cast bill.trans_lt lt)
end Companion
end
end Koala6979
#print axioms Koala6979.Companion.special_fibre
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
namespace Koala6979.Companion
variable [regime87 : ContactRegime87]

theorem actual : Regular := by
  intro w s Δ F u hb hj hm geo inc light
  exact Link14.regular hm geo inc light

end Koala6979.Companion
#print axioms Koala6979.Companion.actual
end Pack

section Pack
/- Pay assigned fibres with no exceptional three-variable set on a late branch. -/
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
theorem early_fibre [regime87 : ContactRegime87] (hm:Messages6979 w Γ s) (A:Solve14.Pair Γ E s)
    (he:E.card ≤ 59600) {f:Jets} (hf:f ∈ H.factors)
    (state : Solve12.State (shape4 f).b (shape4 f).j)
    (old : (shape4 f).b ≤ Solve12.oldLastB (shape4 f).j)
    (which : regime87.tier = tier88 ( (shape4 f).b)) :
    (incident Γ E s f).card ≤
      Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j:=by
  by_cases small: (shape4 f).b ≤ 1
  · have eq:=le_antisymm small (one_le_totalDegree_of_irreducible (H.irr f hf))
    exact (Crit01.early_linear (H:=H) (seed:=E) hm hf small).trans
      ((Solve12.linear state eq).trans (Nat.le_add_right _ _))
  have big:2 ≤ (shape4 f).b:=by omega
  have bank:Crit01.LowerBanks Γ E s A.r A.h:=
    ⟨he,A.nr,A.nh,A.rb,A.rj,A.hb,A.hj,by
      have ho:=A.contact
      unfold Crit01.OrderAt
      generalize (contactOrder87:ℕ) = n at ho ⊢
      exact ho⟩
  have bill:=Link14.early_bound (H:=H) hm bank hf big
  have eq:Crit01.lam = Solve12.Vol.lam:=by
    norm_num [Crit01.lam,Part25.lowLambda,Solve12.Vol.lam]
  have lt:Crit01.earlyCost (shape4 f).b (shape4 f).j <
      ((Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j:ℕ):ℝ)
        + 1:=by
    unfold Crit01.earlyCost Crit01.earlyRegularCost Crit01.topBoundary Crit01.ordinary
    rw [eq]
    have vol:= (Solve12.Vol.bound state big old which).1
    push_cast at vol ⊢
    exact vol
  exact Nat.le_of_lt_succ (by exact_mod_cast bill.trans_lt lt)

local instance (priority := low) mergeBase87 : ContactRegime87 := ⟨0⟩


theorem early_total (hm:Messages6979 w Γ s) (A:Finish14.Supply87 Γ E s)
    (D:Proof05.First Γ E s H)
    (st : ∀ {b j}, H.state b j → Solve12.State b j)
    (fast : ∀ {f}, f ∈ H.factors → Solve12.oldLastB (shape4 f).j < (shape4 f).b →
      4 ≤ Join03.delay w f) :
    (∑ f ∈ H.factors,(D.early f).card) ≤ Solve12.charge H := by
  have restrict (f:Jets) (hf:f ∈ H.factors) :
      D.early f ⊆ Γ \ E := fun a ha => (mem_filter.mp (D.fibres.inside f hf ha)).1
  have includeAll (f:Jets) (hf:f ∈ H.factors) :
      D.early f ⊆ incident (D.early f) ∅ s f := fun a ha =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,notMem_empty _⟩,D.fibres.on f hf a ha⟩
  apply Solve12.sum_charge _ st
  · intro f hf
    letI c : ContactRegime87 := ⟨tier88 (shape4 f).b⟩
    have sub := restrict f hf
    have state : Solve12.State (shape4 f).b (shape4 f).j := by
      have h : ({f}:Finset Jets) ⊆ H.factors := singleton_subset_iff.mpr hf
      apply st
      refine ⟨?_,{f},h,by simp,by simp⟩
      simpa only [sum_singleton] using H.feasible {f} h
    have hpos : 0 < (shape4 f).b := one_le_totalDegree_of_irreducible (H.irr f hf)
    by_cases hnew : Solve12.oldLastB (shape4 f).j < (shape4 f).b
    · have big : 2 ≤ (shape4 f).b := by
        rcases state with hz | ⟨hj,hj',hi,_⟩
        · omega
        by_contra! h
        have eq : (shape4 f).j = 3 := by omega
        rw [eq] at hnew
        norm_num [Solve12.oldLastB] at hnew
        omega
      have bound := Companion.dynamic_fibre (seed:=∅) Companion.actual
        (hm.mono (sub.trans sdiff_subset)) hf state big (fast hf hnew) hnew rfl
      exact (card_le_card (includeAll f hf)).trans bound
    have old := le_of_not_gt hnew
    have hb : (8*(shape4 f).b+20*(shape4 f).t ≤ 364) ∧
        ((shape4 f).j≤11 ∨ (shape4 f).b≤12) ∧ (shape4 f).j≤12 := by
      have ht : 3*(shape4 f).t ≤ (shape4 f).j := Part42.top_le_index f
      rcases state with h | ⟨hj,hj',_,hw⟩
      · omega
      generalize (shape4 f).j = j at hj hj' ht old ⊢
      interval_cases j <;> norm_num [Solve12.oldLastB] at old <;> omega
    have onP (a:K) (ha:a ∈ D.early f) :
        MvPolynomial.eval (Part26.nativePoint (K1_13.extend (s a))) f = 0 := by
      apply RingHom.mem_ker.mp
      have mark := D.fibres.on f hf a ha
      change f ∈ Join03.mark s a at mark
      rw [Crit01.mark_eq] at mark
      exact mark
    obtain ⟨B⟩ := A f (H.irr f hf) hb.1 hb.2.1 hb.2.2 (H.top f hf).1 (D.early f) sub onP
    have cost := early_fibre (H:=H) (hm.mono (sub.trans sdiff_subset)) B
      (by simp) hf state old rfl
    exact (card_le_card (includeAll f hf)).trans cost
  · intro f hf hd special
    letI c : ContactRegime87 := ⟨tier88 (shape4 f).b⟩
    exact (card_le_card (includeAll f hf)).trans
      (Companion.special_fibre Companion.actual (hm.mono ((restrict f hf).trans sdiff_subset))
        hf hd special rfl)
end
end Koala6979.Merge03
#print axioms Koala6979.Merge03.early_total
end Pack
