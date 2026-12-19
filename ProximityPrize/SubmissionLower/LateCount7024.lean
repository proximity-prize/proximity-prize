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
  ∃ U V : Poly4, ¬p ∣ U*V ∧ HasCap4 U Reserve.plain.bank ∧ HasCap4 V (partnerCap W) ∧
    ∀ γ ∈ A, p ∈ J γ → U*V ∈ J γ

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable (D : Donors W A J) (f : Factors (D.G 4))

structure Reserved (e : Reserve) (E : Finset Poly4) : Prop where
  sub : E ⊆ through D f 5
  loss : leClass4 e.loss (volume E)
  cost : (∑ p ∈ E, (locus A J p).card) ≤ e.fee (pricing W)
  rest : ∀ p ∈ through D f 5, p ∉ E → ordinaryCert W A J p

theorem late_count (h : Estimates (pricing W) A J) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) {limit : ℕ} (hc : checks W e limit) :
    (∑ p ∈ heavy f, (locus A J p).card) ≤
      5 * fee ((pricing W).early (firstCap W e)) (volume (heavy f \ E)) +
        tailFee W e + e.fee (pricing W) := by
  let S := fun j => through D f j \ E
  let L := fun p => (locus A J p).card
  have hs : ∀ j ≤ 5, ∀ p ∈ S j, p ≠ 0 :=
    fun j _ p hp => through_ne D f j p (Finset.mem_sdiff.mp hp).1
  have hsub : ∀ j < 5, S (j+1) ⊆ S j := by
    intro j _ p hp
    obtain ⟨hp',hne⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨through_mono D f (Nat.le_succ j) hp',hne⟩
  have hb : ∀ j ≤ 5, leClass4 (volume (S j)) (remaining W e j) :=
    remainder_bound D f r.sub r.loss
  have hx : ∀ j, j ≤ 5 → ∀ p ∈ S j, leClass4 (exactClass4 p) (remaining W e j) :=
    fun j hj p hp => leClass4_trans (vol_single (hs j hj) hp) (hb j hj)
  have hl : ∀ j < 5, ∀ p ∈ S j \ S (j+1), L p ≤ fee (laterRate W e j) (exactClass4 p) := by
    intro j hj p hp
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hin
    obtain ⟨q,hn,hcap,hvan⟩ := leaves_partner D f ht (fun h' => hout (Finset.mem_sdiff.mpr ⟨h',he⟩))
    exact h.simple (f.irr p (through_f D f j ht)) hn (remaining_ch W e j)
      (ch_row (D.good.2.2.1 (later j))) (hx j hj.le p hin) hcap (hc.2.2.1 ⟨j,hj⟩)
      (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
  have ht : ∀ p ∈ S 5, L p ≤ fee (terminalRate W e) (exactClass4 p) := by
    intro p hp
    obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨U,V,hn,hU,hV,hvan⟩ := r.rest p hm hne
    exact h.split (f.irr p (through_f D f 5 hm)) hn (remaining_ch W e 5)
      Reserve.plain.ch.2 (trim_ch _) (hx 5 le_rfl p hp) hU hV hc.2.2.2.1 hc.2.2.2.2.1
      (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
  rw [← Finset.sum_sdiff (r.sub.trans (through_sub D f 5))]
  exact Nat.add_le_add (late_pay W e L S hsub hs hb hl ht) r.cost

end
end Koala7024
