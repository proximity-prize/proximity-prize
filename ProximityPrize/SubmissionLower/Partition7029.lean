import ProximityPrize.SubmissionLower.Exceptions7029

/-! Partition the marks using jets of three coefficients, with a single
exceptional factor fixed globally before the partition is made. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {A B : Finset K} {J : Marks} {W : WindowCert}

lemma split_mark (A : Finset K) (P : K → Prop) :
    ∃ B C : Finset K, B ⊆ A ∧ C ⊆ A ∧ (∀ γ ∈ B, ¬P γ) ∧ (∀ γ ∈ C, P γ) ∧
      A.card ≤ B.card + C.card := by
  refine ⟨A.filter (fun γ => ¬P γ), A.filter P, Finset.filter_subset _ _, Finset.filter_subset _ _,
    fun _ h => (Finset.mem_filter.mp h).2, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro γ hγ
  by_cases h : P γ
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h⟩)

lemma plain_le (c : Class4) : leClass4 Reserve.plain.loss c :=
  ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _⟩

variable (a : PassData W A J) (f : Factors (a.D.G 4))

lemma right_count (hs : B ⊆ A) (hi : Fails W.mI a.i.q B J)
    (hrow : W.ones 4 = W.ones 5) (hy : common (yPlan W)) (ht : common (tPlan W))
    {e : Reserve} (hc : checks (yPlan W) e) (hct : slopeChecks (tPlan W) .plain)
    (z : Poly4) (hz : z ≠ 0) (hzl : leClass4 e.loss (exactClass4 z))
    (hzp : ∀ j < 5, z ^ ((W.ones (later j)).g + 1) ∣ a.D.G (later j))
    (hzq : ∀ p, Irreducible p → p^(W.mI+1) ∣ a.i.q → ¬ p ∣ z)
    (ho : ∀ p ∈ through a.D f 5, ¬p ∣ z → ordinaryCert (xPlan W) A J p) :
    B.card ≤ cost (yPlan W) e + slopeCost (tPlan W) .plain := by
  obtain ⟨setY,setT,hY,hT,hsy,hft,hcB⟩ := split_mark B (jetZero W.mT J a.t.q)
  exact hcB.trans (Nat.add_le_add
    (middle_count a f (hY.trans hs) (fun γ h => hi γ (hY h)) hsy hrow hy hc z hz hzl hzp hzq ho)
    (final_count a (hT.trans hs) hft ht hct))

lemma on_count (hs : B ⊆ A) {p : Poly4} (hi : Irreducible p)
    (hp : Terminal a.D p) (h7 : exceptional (exactClass4 p))
    (hon : ∀ γ ∈ B, p ∈ J γ) (hu : W.skU.u ≤ W.mU) (hup : common (uPlan W))
    (he : (tier (exactClass4 p)).guards W (pricing (uPlan W)))
    (hg : (pricing (iPlan W)).guards (tier (exactClass4 p)).upper (uCap W) = true) :
    B.card ≤ (tier (exactClass4 p)).fee W (pricing (uPlan W)) + uPair W (tier (exactClass4 p)) := by
  obtain ⟨setU,setV,hU,hV,hsu,hfv,hcB⟩ := split_mark B (jetZero W.mU J a.u.q)
  have hpay := bad_price a.oracle (a.cutU setU (hU.trans hs) hsu) (hU.trans hs) he hp hi h7
  have hl : locus setU J p = setU := Finset.filter_true_of_mem fun γ h => hon γ (hU h)
  rw [hl] at hpay
  exact hcB.trans (Nat.add_le_add hpay
    (last_pair a (hV.trans hs) hfv hu hup (e := tier (exactClass4 p)) hg hi hp
      (tier_range hp h7).2.2 (fun γ h => hon γ (hV h))))

include a in
theorem partition_count (b : Budget W) : staticPrice W + A.card ≤ middleCap := by
  obtain ⟨hrow,_,hu,_,hy,ht,hi,hup,hcx,hcy,hct,hbudget⟩ := b.plain
  obtain ⟨f⟩ := factors_exist (a.D.ne 4)
  obtain ⟨setX,setY,hX,hY,hsx,hfy,hA⟩ := split_mark A (jetZero W.mI J a.i.q)
  by_cases hall : ∀ p ∈ through a.D f 5, ordinaryCert (xPlan W) A J p
  · have hXb := initial_count a f hX hsx hcx (E := ∅) (Finset.empty_subset _) (plain_le _)
      (fun p hp _ => hall p hp)
    rw [Finset.sum_empty, add_zero] at hXb
    have hYb := right_count a f hY hfy hrow hy ht hcy hct 1 one_ne_zero (plain_le _)
      (fun _ _ => by simp) (fun _ hp _ hd => hp.not_isUnit (isUnit_of_dvd_one hd))
      (fun p hp _ => hall p hp)
    unfold ordinaryTotal at hbudget
    omega
  push Not at hall
  obtain ⟨p,hp,hbad⟩ := hall
  have hterm := terminal_of_mem a.D f hp
  have hir := f.irr p (through_f a.D f 5 hp)
  have h7 : exceptional (exactClass4 p) := by
    by_contra hn
    exact hbad (a.oracle.ordinary hterm hn)
  let e := tier (exactClass4 p)
  obtain ⟨hne,hl,hupp⟩ := tier_range hterm h7
  obtain ⟨cx,cy,ci,ex,eu,g3,hfst,hsnd⟩ := b.other e hne
  have hXb := initial_count a f hX hsx cx (E := {p}) (Finset.singleton_subset_iff.mpr hp)
    (by rw [volume_single]; exact hl) (fun q hq hn =>
      at_most_one f a.oracle hp hq (fun heq => hn (Finset.mem_singleton.mpr heq.symm)) hbad)
  rw [Finset.sum_singleton] at hXb
  by_cases hpow : p^(W.mI+1) ∣ a.i.q
  · have hz : locus setX J p = ∅ :=
      locus_empty_off fun γ hγ h => hsx γ hγ (jetZero_of_power hpow h)
    rw [hz,Finset.card_empty,add_zero] at hXb
    obtain ⟨Off,On,hOff,hOn,hoff,hon,hYc⟩ := split_mark setY (fun γ => p ∈ J γ)
    have hOffb := away_count a (hOff.trans hY) (fun γ h => hfy γ (hOff h)) hi ci
      hir hterm hpow hl hoff
    have hOnb := on_count a (hOn.trans hY) hir hterm h7 hon hu hup eu g3
    change On.card ≤ e.fee W (pricing (uPlan W)) + uPair W e at hOnb
    unfold secondTotal at hsnd
    omega
  · have hxp := bad_price a.oracle (a.cutI setX hX hsx) hX ex hterm hir h7
    have hzq : ∀ q, Irreducible q → q^(W.mI+1) ∣ a.i.q → ¬ q ∣ p := by
      intro q hq hqd hqp
      exact hpow ((pow_dvd_pow_of_dvd (hq.associated_of_dvd hir hqp).symm.dvd _).trans hqd)
    have hYb := right_count a f hY hfy hrow hy ht cy hct p hterm.ne hl
      (fun j hj => inherits a.D f (j := j) (through_mono a.D f hj hp)) hzq
      (fun q hq hn => at_most_one f a.oracle hp hq (fun heq => hn (heq ▸ dvd_rfl)) hbad)
    change (locus setX J p).card ≤ e.fee W (pricing (xPlan W)) at hxp
    unfold firstTotal at hfst
    omega

end
end Koala7024
