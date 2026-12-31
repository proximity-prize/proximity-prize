import ProximityPrize.SubmissionLower.Schedule18
import ProximityPrize.SubmissionLower.Prime18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
abbrev ChartList := List (ℕ × ℕ × ℕ)
def keep (t : ℕ × ℕ × ℕ) :=
  if t.2.2 = feeRule.costs.cut t.1 t.2.1 then (t.1,t.2.1) else (128,0)
def graphOK (n : ℕ) : Bool :=
  allN 3 19 fun u => allN 0 63 fun b =>
    !decide (nav4 b u) || n.testBit (codeKey b u)
theorem coverGraph {xs : ChartList} (h : Settled18 xs) (ok : graphOK (panel keep xs)) :
    ∀ b u,nav4 b u → Bound18 b u (feeRule.costs.cut b u) := by
  intro b u hw
  obtain ⟨hb,hu,hv⟩ := smallWedge hw
  unfold graphOK at ok
  have hline := allN.atIdx (a:=3) (w:=19) (i:=u)
    (f:=fun u => allN 0 63 fun b => !decide (nav4 b u) || Nat.testBit (panel keep xs) (codeKey b u)) ok hu hv
  have hs := allN.atIdx (a:=0) (w:=63) (i:=b)
    (f:=fun b => !decide (nav4 b u) || Nat.testBit (panel keep xs) (codeKey b u))
    hline (Nat.zero_le b) hb
  simp only [hw,decide_true,Bool.not_true,Bool.false_or] at hs
  obtain ⟨⟨i,j,q⟩,hn,he⟩ := panel.lookup (show b < 128 by omega) hs
  have hh : Bound18 i j q := h _ hn
  simp only [keep] at he
  split at he
  · rename_i hq
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    rw [← hq]
    exact @hh
  have hbad : 128 = b := (Prod.mk.inj he).1
  omega
end Aster71.Contact.Window18
end
