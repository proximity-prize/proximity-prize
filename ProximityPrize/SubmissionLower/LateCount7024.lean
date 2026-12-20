import ProximityPrize.SubmissionLower.Rounded7039
import ProximityPrize.SubmissionLower.DonorSteps7024
import ProximityPrize.SubmissionLower.MarkPairs7024

/-! Cost of all late factors, with a single exceptional allowance. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

def ordinaryCert (W : WindowCert) (A : Finset K) (J : Marks) (p : Poly4) : Prop :=
  ∃ U V : Poly4, ¬p ∣ U*V ∧ HasCap4 U (Reserve.plain.bank W) ∧ HasCap4 V (partnerCap W) ∧
    ∀ γ ∈ A, p ∈ J γ → U*V ∈ J γ

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable (D : Donors W A J) (f : Factors (D.G 4))

structure Reserved (e : Reserve) (E : Finset Poly4) : Prop where
  heavy : E ⊆ Koala7024.heavy W f
  loss : leClass4 (debit W e) (volume E)

structure Continuation (e : Reserve) (E : Finset Poly4) : Prop where
  sub : E ⊆ through D f 5
  disc : Discount D f e E
  rest : ∀ p ∈ through D f 5, p ∉ E → ordinaryCert W A J p

lemma reserved_empty {e : Reserve} (h : debit W e = zeroClass4) : Reserved D f e ∅ := by
  refine ⟨Finset.empty_subset _,?_⟩
  rw [h]
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

variable {σ : Share}

theorem late_count (h : Estimates σ (pricing W) A J) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) (past : Continuation D f e E) (hc : checks W e) :
    σ.bill ((heavy W f).biUnion (locus A J)) ≤
      order W * fee ((pricing W).early (firstCap W e)) (volume (heavy W f \ E)) +
        tailFee W e + (∑ p ∈ E, σ.bill (locus A J p)) := by
  let S := fun j => through D f j \ E
  let B := A.filter fun γ => ∀ a ∈ E, a ∉ J γ
  let L := fun p => σ.bill (locus B J p)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hs : ∀ j ≤ 5, ∀ p ∈ S j, p ≠ 0 :=
    fun j _ p hp => through_ne D f j p (Finset.mem_sdiff.mp hp).1
  have hsub : ∀ j < 5, S (j+1) ⊆ S j := by
    intro j _ p hp
    obtain ⟨hp',hne⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨through_mono D f (Nat.le_succ j) hp',hne⟩
  have hb : ∀ j ≤ 5, leClass4 (volume (S j)) (remaining W e j) :=
    remainder_bound D f past.sub r.loss
  have hx : ∀ j, j ≤ 5 → ∀ p ∈ S j, leClass4 (exactClass4 p) (remaining W e j) :=
    fun j hj p hp => leClass4_trans (vol_single (hs j hj) hp) (hb j hj)
  have hl : ∀ j < 5, ∀ p ∈ S j \ S (j+1), L p ≤ fee (laterRate W e j) (exactClass4 p) := by
    intro j hj p hp
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hin
    obtain ⟨q,hn,hcap,hvan⟩ := leaves_partner D f hj past.sub r.loss past.disc hc.2.2.1 ht he (fun h' => hout (Finset.mem_sdiff.mpr ⟨h',he⟩))
    apply σ.bill_le.mpr
    exact h.simple (f.irr p (through_f D f j ht)) hn (remaining_ch W e j)
      (trim_ch _) (hx j hj.le p hin) hcap (hc.2.1 ⟨j,hj⟩)
      ((Finset.filter_subset _ _).trans hBA) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (hBA (Finset.mem_filter.mp hγ).1) (h.prime γ)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 (Finset.mem_filter.mp hγ).2)
  have ht : ∀ p ∈ S 5, L p ≤ fee (terminalRate W e) (exactClass4 p) := by
    intro p hp
    obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨U,V,hn,hU,hV,hvan⟩ := past.rest p hm hne
    apply σ.bill_le.mpr
    exact h.split (f.irr p (through_f D f 5 hm)) hn (remaining_ch W e 5)
      (Reserve.plain.ch W).2 (trim_ch _) (hx 5 le_rfl p hp) hU hV hc.2.2.2.1 hc.2.2.2.2
      ((Finset.filter_subset _ _).trans hBA) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (hBA (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
  have hcover : (heavy W f).biUnion (locus A J) ⊆
      (S 0).biUnion (locus B J) ∪ E.biUnion (locus A J) := by
    intro γ hγ
    obtain ⟨p,hp,hmem⟩ := Finset.mem_biUnion.mp hγ
    obtain ⟨ha,hit⟩ := Finset.mem_filter.mp hmem
    by_cases hb' : ∀ a ∈ E, a ∉ J γ
    · have hne : p ∉ E := fun h => hb' p h hit
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_sdiff.mpr ⟨hp,hne⟩,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hb'⟩,hit⟩⟩)
    · push Not at hb'
      obtain ⟨a,hE,hJ⟩ := hb'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,hE,Finset.mem_filter.mpr ⟨ha,hJ⟩⟩)
  refine (σ.bill_mono hcover).trans ((σ.bill_union _ _).trans ?_)
  exact Nat.add_le_add (σ.bill_biUnion.trans (late_pay W e L S hsub hs hb hl ht))
    σ.bill_biUnion

/-- When the remaining second-order degree is zero, only the
first-order differential partner is needed. -/
theorem slope_count (h : Estimates σ (pricing W) A J) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) (hc : slopeChecks W e) :
    σ.bill ((heavy W f).biUnion (locus A J)) ≤
      order W * fee ((pricing W).early (firstCap W e)) (volume (heavy W f \ E)) +
        slopeFee W e + (∑ p ∈ E, σ.bill (locus A J p)) := by
  let S := heavy W f \ E
  let x := remaining W e 0
  have hs : ∀ p ∈ S, p ≠ 0 := fun p hp => through_ne D f 0 p (Finset.mem_sdiff.mp hp).1
  have hb : leClass4 (volume S) x := start_remaining D f r.heavy r.loss
  have hu : x.1.2.2.1 = 0 := hc.2.1
  have hchx := hc.2.2.1
  have hchy := hc.2.2.2.1
  have hl : ∀ p ∈ S, σ.bill (locus A J p) ≤ fee (slopeRate W e) (exactClass4 p) := by
    intro p hp
    have ht := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    have hirr := f.irr p ht.1
    have hle := leClass4_trans (vol_single hs hp) hb
    have he : (exactClass4 p).1.2.2.1 = 0 := Nat.eq_zero_of_le_zero (hle.1.2.2.1.trans_eq hu)
    obtain ⟨q,hn,hcap,hvan⟩ := D.slope p hirr ht.2.2.1 (slope_lt D f ht.1) he
    have hx : leClass4 (exactClass4 p) (slopeX x) :=
      ⟨⟨hle.1.1, hle.1.2.1, by rw [he]; exact Nat.zero_le _, hle.1.2.2.2.trans (le_max_left _ _)⟩, hle.2⟩
    have hy : HasCap4 q (slopeY x) :=
      hasCap4_mono (c1 := slopeY (exactClass4 p)) ⟨⟨hle.1.1, Nat.succ_le_succ hle.1.2.1, le_rfl, Nat.succ_le_succ hle.1.2.2.2⟩, hle.2⟩ hcap
    apply σ.bill_le.mpr
    exact h.simple hirr hn hchx hchy hx hy hc.2.2.2.2 (Finset.filter_subset _ _)
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
  let a := prefixRate W e 0
  let b := diff a (slopeRate W e)
  have hsum : (∑ p ∈ S, σ.bill (locus A J p)) ≤ fee a (volume S) + fee b x := by
    refine (Finset.sum_le_sum hl).trans ?_
    rw [← fee_vol S hs]
    have hle : ∀ i, slopeRate W e i ≤ a i + b i := by
      intro i
      dsimp only [b,diff]
      omega
    refine (fee_mono hle (leClass4_refl _)).trans ?_
    rw [fee_add]
    exact Nat.add_le_add_left (fee_mono (fun _ => le_rfl) hb) _
  have ha : fee a (volume S) = order W * fee ((pricing W).early (firstCap W e)) (volume S) := by
    rw [show a = (fun i => order W * (pricing W).early (firstCap W e) i) from rfl, fee_scale]
  rw [ha] at hsum
  refine σ.bill_biUnion.trans ?_
  rw [← Finset.sum_sdiff r.heavy]
  exact Nat.add_le_add hsum le_rfl

private lemma step_total_at (L : Poly4 → ℕ) (S T : Finset Poly4) (hT : T ⊆ S)
    (a b : Rate) (hc : ∀ p ∈ S \ T, L p ≤ fee b (exactClass4 p))
    (hs : ∀ p ∈ S, p ≠ 0) {c : Class4} (hb : leClass4 (volume S) c) :
    (∑ p ∈ S, L p) + fee (fun i => max (a i) (b i)) (volume T) ≤
      (∑ p ∈ T, L p) + fee a (volume S) + fee (diff a b) c := by
  let r : Rate := fun i => max (a i) (b i)
  have hta : fee r (volume T) = ∑ p ∈ T, fee r (exactClass4 p) :=
    fee_vol T (fun p hp => hs p (hT hp)) r
  have hsa : fee r (volume S) = ∑ p ∈ S, fee r (exactClass4 p) := fee_vol S hs r
  have hsd : (∑ p ∈ S \ T, L p) ≤ ∑ p ∈ S \ T, fee r (exactClass4 p) :=
    Finset.sum_le_sum fun p hp => (hc p hp).trans
      (fee_mono (fun i => le_max_right (a i) (b i)) (leClass4_refl _))
  have heq : r = fun i => a i + diff a b i := by
    funext i
    unfold r diff
    omega
  have hfee : fee r (volume S) ≤ fee a (volume S) + fee (diff a b) c := by
    rw [heq, fee_add]
    exact Nat.add_le_add_left (fee_mono (fun _ => le_rfl) hb) _
  have ha := Finset.sum_sdiff (f := L) hT
  have hf := Finset.sum_sdiff (f := fun p => fee r (exactClass4 p)) hT
  change (∑ p ∈ S, L p) + fee r (volume T) ≤ _
  omega

lemma late_pay_at (W : WindowCert) (e : Reserve) (R : Pricing) (r0 : Rate) (vm : Class4)
    (L : Poly4 → ℕ) (S : ℕ → Finset Poly4)
    (hsub : ∀ j < 5, S (j + 1) ⊆ S j)
    (hs : ∀ j ≤ 5, ∀ p ∈ S j, p ≠ 0)
    (hb : ∀ j ≤ 5, leClass4 (volume (S j)) (remAt W e vm j))
    (hl : ∀ j < 5, ∀ p ∈ S j \ S (j + 1), L p ≤ fee (laterRateAt W e R vm j) (exactClass4 p))
    (ht : ∀ p ∈ S 5, L p ≤ fee (terminalRateAt W e R vm) (exactClass4 p)) :
    (∑ p ∈ S 0, L p) ≤
      order W * fee r0 (volume (S 0)) + tailFeeAt W e R r0 vm := by
  have hprev : ∀ j ≤ 5,
      (∑ p ∈ S 0, L p) + fee (prefixRateAt W e R r0 vm j) (volume (S j)) ≤
      (∑ p ∈ S j, L p) + fee (prefixRateAt W e R r0 vm 0) (volume (S 0)) +
        incrementAt W e R r0 vm j := by
    intro j
    induction j with
    | zero => intro; rw [incrementAt, add_zero]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hi := step_total_at L (S j) (S (j + 1)) (hsub j hj)
        (prefixRateAt W e R r0 vm j) (laterRateAt W e R vm j) (hl j hj)
        (hs j (by omega)) (hb j (by omega))
      rw [incrementAt, show prefixRateAt W e R r0 vm (j + 1) =
        (fun i => max (prefixRateAt W e R r0 vm j i) (laterRateAt W e R vm j i)) from rfl]
      omega
  have hp := hprev 5 le_rfl
  have he := step_total_at L (S 5) ∅ (Finset.empty_subset _) (prefixRateAt W e R r0 vm 5)
    (terminalRateAt W e R vm) (by simpa only [Finset.sdiff_empty] using ht) (hs 5 le_rfl)
    (hb 5 le_rfl)
  rw [Finset.sum_empty] at he
  have hfirst : fee (prefixRateAt W e R r0 vm 0) (volume (S 0)) =
      order W * fee r0 (volume (S 0)) := by
    rw [prefixRateAt, fee_scale]
  unfold tailFeeAt
  omega

lemma remainder_bound_at {e : Reserve} {E : Finset Poly4} (he : E ⊆ through D f 5)
    (hloss : leClass4 (debit W e) (volume E)) {vm : Class4}
    (hvm : leClass4 (volume (heavy W f \ E)) (divClass vm (order W))) :
    ∀ j ≤ 5, leClass4 (volume (through D f j \ E)) (remAt W e vm j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [remAt]
    refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
    rw [coord_min]
    exact le_min (coord_le (start_remaining D f (he.trans (through_sub D f 5)) hloss) i)
      (coord_le hvm i)
  | succ j ih =>
    intro hj
    have hpre := ih (by omega)
    have hsub : through D f (j + 1) \ E ⊆ through D f j \ E := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨through_mono D f (Nat.le_succ _) (Finset.mem_sdiff.mp hp).1,
        (Finset.mem_sdiff.mp hp).2⟩
    have hstep := leClass4_trans (vol_mono
      (fun p hp => through_ne D f j p (Finset.mem_sdiff.mp hp).1) hsub) hpre
    have hrem := remainder_bound D f he hloss (j + 1) hj
    rw [remAt]
    refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
    rw [coord_min]
    exact le_min (coord_le hstep i) (coord_le hrem i)

/-- Late-factor accounting under a general pricing `R`, initial rate `r0`, and
tightened moving-factor budget `vm` (using `clampU` in pair guards). -/
theorem late_count_at {R : Pricing} {r0 : Rate} {Q vm : Class4}
    (h : Estimates σ R A J) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) (past : Continuation D f e E)
    (hvm : leClass4 (volume (heavy W f \ E)) (divClass vm (order W)))
    (hc : CellChecks W e R Q vm) :
    σ.bill ((heavy W f).biUnion (locus A J)) ≤
      order W * fee r0 (volume (heavy W f \ E)) +
        tailFeeAt W e R r0 vm + (∑ p ∈ E, σ.bill (locus A J p)) := by
  let S := fun j => through D f j \ E
  let B := A.filter fun γ => ∀ a ∈ E, a ∉ J γ
  let L := fun p => σ.bill (locus B J p)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hs : ∀ j ≤ 5, ∀ p ∈ S j, p ≠ 0 :=
    fun j _ p hp => through_ne D f j p (Finset.mem_sdiff.mp hp).1
  have hsub : ∀ j < 5, S (j + 1) ⊆ S j := by
    intro j _ p hp
    obtain ⟨hp', hne⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨through_mono D f (Nat.le_succ j) hp', hne⟩
  have hb : ∀ j ≤ 5, leClass4 (volume (S j)) (remAt W e vm j) :=
    remainder_bound_at D f past.sub r.loss hvm
  have hx : ∀ j, j ≤ 5 → ∀ p ∈ S j, leClass4 (exactClass4 p) (clampU (remAt W e vm j)) :=
    fun j hj p hp => leClass4_trans (leClass4_trans (vol_single (hs j hj) hp) (hb j hj))
      (le_clampU _)
  have hl : ∀ j < 5, ∀ p ∈ S j \ S (j + 1), L p ≤ fee (laterRateAt W e R vm j) (exactClass4 p) := by
    intro j hj p hp
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ht, he⟩ := Finset.mem_sdiff.mp hin
    obtain ⟨q, hn, hcap, hvan⟩ := leaves_partner D f hj past.sub r.loss past.disc hc.slope
      ht he (fun h' => hout (Finset.mem_sdiff.mpr ⟨h', he⟩))
    apply σ.bill_le.mpr
    exact h.simple (f.irr p (through_f D f j ht)) hn (clampU_ch (remAt_ch W e vm j))
      (trim_ch _) (hx j hj.le p hin) hcap (hc.gLater ⟨j, hj⟩)
      ((Finset.filter_subset _ _).trans hBA) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (hBA (Finset.mem_filter.mp hγ).1) (h.prime γ)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 (Finset.mem_filter.mp hγ).2)
  have ht : ∀ p ∈ S 5, L p ≤ fee (terminalRateAt W e R vm) (exactClass4 p) := by
    intro p hp
    obtain ⟨hm, hne⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨U, V, hn, hU, hV, hvan⟩ := past.rest p hm hne
    apply σ.bill_le.mpr
    exact h.split (f.irr p (through_f D f 5 hm)) hn (clampU_ch (remAt_ch W e vm 5))
      (Reserve.plain.ch W).2 (trim_ch _) (hx 5 le_rfl p hp) hU hV hc.gBank hc.gPartner
      ((Finset.filter_subset _ _).trans hBA) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (hBA (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
  have hcover : (heavy W f).biUnion (locus A J) ⊆
      (S 0).biUnion (locus B J) ∪ E.biUnion (locus A J) := by
    intro γ hγ
    obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp hγ
    obtain ⟨ha, hit⟩ := Finset.mem_filter.mp hmem
    by_cases hb' : ∀ a ∈ E, a ∉ J γ
    · have hne : p ∉ E := fun h => hb' p h hit
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_sdiff.mpr ⟨hp, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, hb'⟩, hit⟩⟩)
    · push Not at hb'
      obtain ⟨a, hE, hJ⟩ := hb'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hE, Finset.mem_filter.mpr ⟨ha, hJ⟩⟩)
  refine (σ.bill_mono hcover).trans ((σ.bill_union _ _).trans ?_)
  exact Nat.add_le_add (σ.bill_biUnion.trans (late_pay_at W e R r0 vm L S hsub hs hb hl ht))
    σ.bill_biUnion

end
end Koala7024
