import ProximityPrize.SubmissionLower.Mix87OctCharge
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
def plan : Shape := ⟨2953,4104,900,491000⟩
def box : Fin 2 → ℕ := ![347189,347189]
def nodes : ℕ := 780113223614464
def moment : ℕ := 7866172868362
def limit : ℕ := 1067566611
def Pays (e a z : ℕ) : Prop :=
  ∃ code:ℕ, Mix87Charge.Safe code a (e-z+a) (z-a) ∧ Nat.ble (Mix87Charge.bank87 code 2953 4104 900 179565 2559 e a z) 1067566611 = true

private theorem nodes_ok : P1_7_1.nodeRows plan ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows plan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (plan.m - 2*plan.J) plan.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_ok : P1_7_1.groupedPoleMoment plan.B plan.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem first : Oct86.rectDebit plan.U 2414 nodes moment box + Oct86.area plan.U box * (2 * 2414) * limit
  < Oct86.area plan.U box * HelperWindowPrefix.volume (plan.m * 179565) plan.B plan.J (131071 - 2414) := by decide +kernel
private theorem last : Oct86.rectDebit plan.U 2559 nodes moment box + Oct86.area plan.U box * (2 * 2559) * limit
  < Oct86.area plan.U box * HelperWindowPrefix.volume (plan.m * 179565) plan.B plan.J (131071 - 2559) := by decide +kernel

theorem ready {h e a z : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179565 envelope q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree)
    (ep:0<e) (ap:1≤a) (full:2 * 131071 * SpreadInterval.maxOrder plan e < plan.m * 179565)
    (works:Pays e a z) : Mix86.Blocked S e a z := by
  obtain ⟨code,safe,checked⟩:=works
  have fits : TerminalBanks.inside plan envelope := by unfold TerminalBanks.inside; decide
  have width : plan.B * (131071 - h) ≤ plan.m * 179565 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  exact Mix87OctCharge.charged_block (by omega) (by omega) (by change h < 2130706433; omega)
    Crt word box fits (by decide) (by decide) (by decide) (by decide) width nodes_ok pole_ok
    geo pass whole ep deg code limit ap safe lower upper (by decide) (by decide) (by decide)
    full checked first last
end Koala6978.Mid80.MixAtlas
