import ProximityPrize.SubmissionLower.BookPersistentCheck7064
import ProximityPrize.SubmissionLower.FractionBridge7063

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

namespace Koala7054.Columns.RisePersistent
noncomputable section
open Fast Range Rise Tight
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7054.Layer

theorem finalizeSemantic (d : Seed) (loss : ℤ) (lo hi ss tt N : ℕ)
    (ts : List Stop) (y : Ticket) (u : Plan)
    (hg : Ready d.grid) (hloss : GoodLoss d.grid loss) (hprice : FracPrice lo ss tt)
    (h : doorsSemantic d lo hi ss tt ts) (ht : y.ready d hi = true)
    (hq : ok u d y ts = true) (h₀ : fitAllPlus d loss lo hi N ts = true) : Works lo hi N := by
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := doorsSemantic_sound h (P:=P) rule hm hprice hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (fundedPlus (safePlus_ok _ _ _ _ _ ha) he hg hloss hm)

theorem finalizePlus (d : Seed) (loss : ℤ) (lo hi N : ℕ) (ts : List Stop)
    (y : Ticket) (u : Plan) (hg : Ready d.grid) (hloss : GoodLoss d.grid loss)
    (h : doorsPlus d lo hi ts) (ht : y.ready d hi = true)
    (hq : ok u d y ts = true) (h₀ : fitAllPlus d loss lo hi N ts = true) : Works lo hi N := by
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := doorsPlus_sound h (P:=P) rule hm hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (fundedPlus (safePlus_ok _ _ _ _ _ ha) he hg hloss hm)
end
end Koala7054.Columns.RisePersistent
