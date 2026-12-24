import ProximityPrize.SubmissionLower.PluckerExtra7063
import ProximityPrize.SubmissionLower.BookLayerLead7059

/-! One active seed, using the certified upper bound for the Plücker loss. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.Tight
noncomputable section
open Koala7000.TriNodeRank
open Fast Range
open Koala7054.Layer

def relayGrid : Grid :=
  ⟨6820,2270,5017,⟨7337760256,58094319730560,21651384396000,1059541740680605056⟩,
    126700360662924⟩
def relayLoss : ℤ := 1049122435024718712
theorem relayReady : Ready relayGrid := Ready.ok _ (by decide +kernel)
theorem relayLoss_ok : GoodLoss relayGrid relayLoss :=
  checkLossWide_ok _ _ relayReady (by decide +kernel)
theorem volume66 : triCount 6820 2270 2270 (2270/2) = 7337760256 := by
  have h := table_count 6820 2270
  rw [card_eq (by decide : 2270 ≤ 6820)] at h
  have ht : card 6820 2270 = relayGrid.C := relayReady.board
  rw [ht] at h
  change (7337760256 : ℤ) = _ at h
  exact_mod_cast h.symm

def credit (y : ℕ) := ((y+1)*7146820706682928 - (446*43713434792696613+1)) / ((y+1)*7337760256)
def seed66 (y : ℕ) : Seed := ⟨relayGrid,y,credit y,credit y⟩
def paid66 (y : ℕ) := safePlusRun (seed66 y) relayLoss 261 446 0 = true
instance (y : ℕ) : Decidable (paid66 y) := by unfold paid66; infer_instance
def relayRank (y b : ℕ) := (y+1)*7337760256*(credit y-b)+1

theorem bank66 {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K1.K}
    (F : P1.FamilyAt 178798 M Γ) (lo : 261 ≤ M.overhead) (hi : M.overhead ≤ 446)
    {y : ℕ} (pay : paid66 y) :
    Supply M F 6820 2270 y (5017*178798+M.overhead.toNat*(6820+2270)) (credit y) := by
  have hm : Interval M 261 446 := ⟨by omega, by omega, by omega, by omega⟩
  exact fundedPlus (P:=F) (d:=seed66 y) (loss:=relayLoss)
    (safePlus_ok (seed66 y) relayLoss 261 446 0 pay) rfl relayReady relayLoss_ok hm

end
end Koala7054.Columns.Tight

#print axioms Koala7054.Columns.Tight.bank66
