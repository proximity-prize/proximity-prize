import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039

set_option autoImplicit false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing
open Koala7000.MiddleBanks Koala7024
open Koala7014.ReverseCheck
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

def EarlyExceptionalQuote7045 (limit : ℕ) : Prop :=
  ∀ {m d r : ℕ}, 122 ≤ m → m ≤ limit →
    (r = 2 ∧ 1 ≤ d ∧ d ≤ 11) ∨ (r = 3 ∧ 5 ≤ d ∧ d ≤ 11) →
    Quote false m d r 1 (383, 122, 58, 2350000)

structure EarlyCell7045 (limit : ℕ) (W : WindowCert) : Prop where
  dimensions : windowCheck W = true
  sizes : sizeOK W
  copy : W.ones 4 = W.ones 5
  init : common (xPlan W)
  hA : W.h0.A ≤ 25000
  plain : feasible W .plain 50000000000
  ending : W.hi ≤ limit

lemma EarlyCell7045.budget {limit : ℕ} {W : WindowCert} (hlim : limit ≤ 1760)
    (quotes : EarlyExceptionalQuote7045 limit) (cell : EarlyCell7045 limit W) :
    Budget39 W := by
  refine ⟨cell.sizes, cell.copy, cell.init, cell.hA, cell.plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp ho he
  have h := Koala7000.Cascade26A.chamber4_exactClass4 p
  unfold Koala7014.Bezout4Cap.Chamber4 at h
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have hb : ¬ 2600 < W.hi := by have := cell.ending; omega
  have hq := quotes (m := M.overhead.toNat) (d := (exactClass4 p).1.1)
    (r := (exactClass4 p).1.2.2.2) (by omega) (hh.trans cell.ending) (by omega)
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_false hb, hu]
  exact hq

theorem early_window_of_cells {limit : ℕ} (hlim : limit ≤ 1760)
    (coverage : ∀ m : ℕ, 122 ≤ m → m ≤ limit → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : EarlyExceptionalQuote7045 limit)
    (cells : ∀ m : ℕ, 122 ≤ m → m ≤ limit →
      ∃ W : WindowCert, W.lo ≤ m ∧ m ≤ W.hi ∧ EarlyCell7045 limit W) :
    WindowBound 122 (limit : ℤ) 272878210606244935 := by
  intro u d M Γ F hl hh
  obtain ⟨W, hWL, hWH, cert⟩ := cells M.overhead.toNat (by omega) (by omega)
  have hmid : M.overhead ≤ 3439 := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks W cert.dimensions M F hl hmid hWL hWH
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage M.overhead.toNat (by omega) (by omega)) hl hmid W banks (cert.budget hlim quotes)

#print axioms early_window_of_cells

end Koala7039
