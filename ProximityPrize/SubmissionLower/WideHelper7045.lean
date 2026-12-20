import ProximityPrize.SubmissionLower.ScopedSingleton7045
import ProximityPrize.SubmissionLower.TerminalOmissions7045
import ProximityPrize.SubmissionLower.TerminalSurcharge7045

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

private def decClassLE (a b : Class4) : Decidable (leClass4 a b) := by
  unfold leClass4 leCap4
  infer_instance

def terminalSingletonBump (W : WindowCert) (low x y z : Class4) : ℕ :=
  letI := decClassLE low (remaining W .plain 5)
  if leClass4 low (remaining W .plain 5) then
    fee (diff (terminalRate W .plain)
      (fun i => (pricing W).rates x y i + (pricing W).rates x z i)) x
  else 0

def terminalSingletonChecks (W : WindowCert) (low x y z : Class4) : Prop :=
  leClass4 low (remaining W .plain 5) → singletonGuards (pricing W) x y z

instance (W : WindowCert) (low x y z : Class4) :
    Decidable (terminalSingletonChecks W low x y z) := by
  unfold terminalSingletonChecks
  letI := decClassLE low (remaining W .plain 5)
  infer_instance

private theorem fee_le_with_terminal_diff (a b : Rate) {p x : Class4} (hp : leClass4 p x) :
    fee b p ≤ fee a p + fee (diff a b) x := by
  calc
    fee b p ≤ fee (fun i => a i + diff a b i) p := by
      apply fee_mono _ (leClass4_refl _)
      intro i
      unfold diff
      omega
    _ ≤ fee a p + fee (diff a b) x := by
      rw [fee_add]
      exact Nat.add_le_add_left (fee_mono (fun _ => le_rfl) hp) _

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {A B : Finset K} {W : WindowCert}
    {D : Donors (xPlan W) A (kernels M F)} {f : Factors (D.G 4)}
    {p U V : Poly4} {low x y z : Class4} {σ : Share}

theorem helper_singleton_surcharge {r last : BankRow} {m : ℕ}
    (start : OmissionStart D) (a : Helper r m) (hs : B ⊆ A) (hv : Fails m a.q B (kernels M F))
    (prior : startingPrice W A (kernels M F) a.q)
    (irr : Irreducible p) (nd : ¬p ∣ U * V)
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hz : Chamber4 z.1)
    (hlo : leClass4 low (exactClass4 p)) (hpx : leClass4 (exactClass4 p) x)
    (hUy : HasCap4 U y) (hVz : HasCap4 V z)
    (on : ∀ γ ∈ A, p ∈ kernels M F γ → U * V ∈ kernels M F γ)
    (other : ∀ q ∈ through D f 5, q ≠ p → ordinaryCert (xPlan W) A (kernels M F) q)
    (est : Estimates σ (pricing (replaceFirst W (coeffRow r m) last true)) B (kernels M F))
    (hcommon : common (replaceFirst W (coeffRow r m) last true))
    (hc : checks (replaceFirst W (coeffRow r m) last true) .plain)
    (hchecked : terminalSingletonChecks (replaceFirst W (coeffRow r m) last true) low x y z) :
    σ.bill B ≤ cost (replaceFirst W (coeffRow r m) last true) .plain +
      terminalSingletonBump (replaceFirst W (coeffRow r m) last true) low x y z := by
  classical
  let W' := replaceFirst W (coeffRow r m) last true
  let T : Donors W' B (kernels M F) := useHelper D a last true hs hv hcommon
  have hinit : T.G 4 = a.q := useHelper_first D a last true hs hv hcommon
  have hlate : ∀ j, T.G (later j) = D.G (later j) := useHelper_later D a last true hs hv hcommon
  obtain ⟨g⟩ := factors_exist (T.ne 4)
  let C := (through T g 5).filter fun q => p ∣ q
  let k := terminalSingletonBump W' low x y z
  let bump := fun q : Poly4 => if q ∈ C then k else 0
  have hsC : C ⊆ heavy W' g := (Finset.filter_subset _ _).trans (through_sub T g 5)
  have hC : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq t ht
    have hqm := Finset.mem_filter.mp hq
    have htm := Finset.mem_filter.mp ht
    have hqg := through_f T g 5 hqm.1
    have htg := through_f T g 5 htm.1
    exact g.sep q hqg t htg
      ((irr.associated_of_dvd (g.irr q hqg) hqm.2).symm.trans
        (irr.associated_of_dvd (g.irr t htg) htm.2))
  have hsum : (∑ q ∈ heavy W' g, bump q) ≤ k := by
    have heq : (∑ q ∈ heavy W' g, bump q) = ∑ q ∈ C, bump q := by
      symm
      refine Finset.sum_subset hsC ?_
      intro q _ hq
      exact ite_eq_right hq
    rw [heq]
    have hconst : (∑ q ∈ C, bump q) = C.card * k := by
      rw [show (∑ q ∈ C, bump q) = ∑ _q ∈ C, k by
        exact Finset.sum_congr rfl fun q hq => ite_eq_left hq]
      simp
    rw [hconst]
    exact (Nat.mul_le_mul_right k hC).trans_eq (one_mul k)
  obtain ⟨hcheap,hfixed⟩ := prior W' rfl rfl B hs T hinit g
  refine clean_surcharge T g est hcheap hfixed hc bump k hsum ?_
  intro q hq
  have hi := g.irr q (through_f T g 5 hq)
  have he : (∅ : Finset Poly4) ⊆ through T g 5 := Finset.empty_subset _
  have hzero : leClass4 (debit W' .plain) (volume ∅) := by
    simpa [debit,Reserve.loss] using (plain_loss (volume (∅ : Finset Poly4)))
  have hb : leClass4 (volume (through T g 5)) (remaining W' .plain 5) := by
    simpa only [Finset.sdiff_empty] using remainder_bound T g he hzero 5 le_rfl
  have hqr := leClass4_trans (vol_single (through_ne T g 5) hq) hb
  by_cases special : p ∣ q
  · have hmem : q ∈ C := Finset.mem_filter.mpr ⟨hq,special⟩
    have ha := irr.associated_of_dvd hi special
    have hback := ha.symm.dvd
    have hle := exactClass4_le_of_dvd hi.ne_zero special
    have hge := exactClass4_le_of_dvd irr.ne_zero hback
    have hlow : leClass4 low (remaining W' .plain 5) := leClass4_trans hlo (leClass4_trans hle hqr)
    have hp' := leClass4_trans hge hpx
    have guard := hchecked hlow
    have count := est.split hi (fun hd => nd (special.trans hd)) hx hy hz hp' hUy hVz guard.1 guard.2
      (B := locus B (kernels M F) q) (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => on γ (hs (Finset.mem_filter.mp hγ).1)
        ((kernels M F γ).mem_of_dvd hback (Finset.mem_filter.mp hγ).2))
    have count' := σ.bill_le.mpr count
    have bound := fee_le_with_terminal_diff (terminalRate W' .plain)
      (fun i => (pricing W').rates x y i + (pricing W').rates x z i) hp'
    rw [show bump q = k from ite_eq_left hmem]
    exact count'.trans (by simpa [k,terminalSingletonBump,ite_eq_left hlow] using bound)
  · obtain ⟨q0,hq0,hq0q,hqq0⟩ := lift_survivor D T start.rows start.copy hlate f g hq
    have hnq : q0 ≠ p := by intro eq; exact special (eq ▸ hqq0)
    obtain ⟨G,H,hn,hG,hH,hvan⟩ := ordinary_restrict hs rfl rfl (other q0 hq0 hnq) hqq0 hq0q
    have count := est.split hi hn (remaining_ch W' .plain 5) (Reserve.plain.ch W').2
      (trim_ch _) hqr hG hH hc.2.2.2.1 hc.2.2.2.2
      (B := locus B (kernels M F) q) (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hvan γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
    exact (σ.bill_le.mpr count).trans (Nat.le_add_right _ _)

end

end

#print axioms helper_singleton_surcharge

end Koala7039
