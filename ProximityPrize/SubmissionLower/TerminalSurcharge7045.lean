import ProximityPrize.SubmissionLower.ScopedMount7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.CascadePair Koala7014.CascadePair.Surface
open Koala7000.Cascade26A Koala7024 Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

section
variable {W : WindowCert} {A : Finset K} {J : Marks} {σ : Share}
  (D : Donors W A J) (g : Factors (D.G 4))

private theorem late_surcharge (est : Estimates σ (pricing W) A J) (hc : checks W .plain)
    (bump : Poly4 → ℕ)
    (terminal : ∀ p ∈ through D g 5,
      σ.bill (locus A J p) ≤ fee (terminalRate W .plain) (exactClass4 p) + bump p) :
    σ.bill (loci A J (heavy W g)) ≤
      order W * fee ((pricing W).early (firstCap W .plain)) (volume (heavy W g)) +
        tailFee W .plain + ∑ p ∈ heavy W g, bump p := by
  let L := fun p => σ.bill (locus A J p) - bump p
  have hs : ∀ j ≤ 5, ∀ p ∈ through D g j, p ≠ 0 :=
    fun j _ p hp => through_ne D g j p hp
  have he : (∅ : Finset Poly4) ⊆ through D g 5 := Finset.empty_subset _
  have hloss : leClass4 (debit W .plain) (volume ∅) := by
    simpa [debit,Reserve.loss] using (plain_loss (volume (∅ : Finset Poly4)))
  have hb : ∀ j ≤ 5, leClass4 (volume (through D g j)) (remaining W .plain j) := by
    intro j hj
    simpa only [Finset.sdiff_empty] using remainder_bound D g he hloss j hj
  have hl : ∀ j < 5, ∀ p ∈ through D g j \ through D g (j+1),
      L p ≤ fee (laterRate W .plain j) (exactClass4 p) := by
    intro j hj p hp
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨q,hn,hcap,hvan⟩ := leaves_partner D g hj he hloss (discount_plain D g ∅)
      hc.2.2.1 hin (Finset.notMem_empty p) hout
    have hx := leClass4_trans (vol_single (hs j hj.le) hin) (hb j hj.le)
    refine (Nat.sub_le _ _).trans (σ.bill_le.mpr ?_)
    exact est.simple (g.irr p (through_f D g j hin)) hn (remaining_ch W .plain j)
      (trim_ch _) hx hcap (hc.2.1 ⟨j,hj⟩) (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (Finset.mem_filter.mp hγ).1 (est.prime γ)
        (by simp) (Finset.mem_filter.mp hγ).2)
  have ht : ∀ p ∈ through D g 5, L p ≤ fee (terminalRate W .plain) (exactClass4 p) := by
    intro p hp
    have b := terminal p hp
    dsimp only [L]
    omega
  have htotal := late_pay W .plain L (through D g) (fun j _ => through_mono D g (Nat.le_succ j))
    hs hb hl ht
  have hsum : (∑ p ∈ heavy W g, σ.bill (locus A J p)) ≤
      (∑ p ∈ heavy W g, L p) + ∑ p ∈ heavy W g, bump p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    dsimp only [L]
    omega
  unfold loci
  exact σ.bill_biUnion.trans (hsum.trans (Nat.add_le_add_right htotal _))

theorem clean_surcharge (est : Estimates σ (pricing W) A J)
    (hcheap : (cheap g A J).card ≤ basicFee W) (hfixed : staticPrices D g)
    (hc : checks W .plain) (bump : Poly4 → ℕ) (limit : ℕ)
    (hbump : (∑ p ∈ heavy W g, bump p) ≤ limit)
    (terminal : ∀ p ∈ through D g 5,
      σ.bill (locus A J p) ≤ fee (terminalRate W .plain) (exactClass4 p) + bump p) :
    σ.bill A ≤ cost W .plain + limit := by
  have r : Reserved D g .plain ∅ := reserved_empty D g (by simp [debit,Reserve.loss])
  have hlt := rest_bound D g est r hc.1
  have hfx := fixed_bound D g hfixed r
  have hhv := late_surcharge D g est hc bump terminal
  have hshare := fee_mono (r := (pricing W).early (firstCap W .plain)) (fun _ => le_rfl)
    (allocation_bound D g r)
  rw [fee_total] at hshare
  have hpart := partition_card D g σ
  unfold cost
  unfold loci at hpart hfx hhv
  simp only [Finset.sdiff_empty] at hshare
  omega

end

end

#print axioms clean_surcharge

end Koala7039
