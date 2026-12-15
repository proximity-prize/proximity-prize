import ProximityPrize.SubmissionLower.Mix86Cost
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Koala6978.Mid80.MixAtlas

open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def envelope : Shape := ⟨2978,4145,900,491000⟩
def plan : Shape := ⟨2875,3991,896,491000⟩
def box : Fin 2 → ℕ := ![245500,245500]
def nodes : ℕ := 732236922486784
def moment : ℕ := 7164886072615
def limit : ℕ := 1026753426
def Pays (e a z : ℕ) : Prop :=
  ∃ code:ℕ, Nat.ble (Mix86.bank86 code 2875 3991 896 179574 2539 e a z) 1026753426 = true

private theorem nodes_ok : P1_7_1.nodeRows plan ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows plan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (plan.m - 2*plan.J) plan.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_ok : P1_7_1.groupedPoleMoment plan.B plan.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 3991 896 7164886072615 (by decide) (by decide +kernel)

private theorem first : KoalaRect.rectDebit 2416 nodes moment box + KoalaRect.area box * (2 * 2416) * limit
  < KoalaRect.area box * HelperWindowPrefix.volume (plan.m * 179574) plan.B plan.J (131071 - 2416) := by decide +kernel
private theorem last : KoalaRect.rectDebit 2539 nodes moment box + KoalaRect.area box * (2 * 2539) * limit
  < KoalaRect.area box * HelperWindowPrefix.volume (plan.m * 179574) plan.B plan.J (131071 - 2539) := by decide +kernel

theorem ready {h e a z : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179574 envelope q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree)
    (ep:0<e) (ap:1≤a) (full:2 * 131071 * SpreadInterval.maxOrder plan e < plan.m * 179574)
    (works:Pays e a z) : Mix86.Blocked S e a z := by
  obtain ⟨code,checked⟩:=works
  have fits : TerminalBanks.inside plan envelope := by unfold TerminalBanks.inside; decide
  have width : plan.B * (131071 - h) ≤ plan.m * 179574 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  exact Mix86.charged_block (by omega) (by omega) (by change h < 2130706433; omega)
    Crt word box fits (by decide) (by decide) (by decide) (by decide) width nodes_ok pole_ok
    geo pass whole ep deg code limit ap lower upper (by decide) (by decide) (by decide)
    full checked first last
end Koala6978.Mid80.MixAtlas
