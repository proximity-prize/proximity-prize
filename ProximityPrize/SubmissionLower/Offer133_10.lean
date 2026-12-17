import ProximityPrize.SubmissionLower.Supply114

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
namespace Aux114
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Banks (bank_ok_fast)
open Research6969.PhysicalWindow (Cover)
open Lower6960.HelperSource (WidthGuard)
noncomputable section
def v10_rule : Rule := ⟨⟨2720,73,20⟩,1,⟨0,733,161,22308⟩,⟨421,584,130,13500⟩,4,11053300⟩
private def v10_q0 : Ticket := ⟨6,1,98,4⟩
private def v10_q1 : Ticket := ⟨7,1,64,1⟩
private def v10_q2 : Ticket := ⟨8,1,31,1⟩
private def v10_q3 : Ticket := ⟨9,1,1,1⟩
private def v10_q4 : Ticket := ⟨1,1,111,4⟩
private def v10_q5 : Ticket := ⟨3,2,77,3⟩
private def v10_q6 : Ticket := ⟨4,2,44,2⟩
private def v10_q7 : Ticket := ⟨5,2,11,1⟩
private def v10_q8 : Ticket := ⟨6,2,1,1⟩
private def v10_q9 : Ticket := ⟨10,1,1,4⟩
private def v10_q10 : Ticket := ⟨3,3,1,4⟩
private def v10_tree : Tree := (.splitY 1 (.splitX 5 (.splitX 2 (.splitX 1 (.splitZ 264 .dead (.pay v10_q4)) (.splitZ 230 .dead (.pay v10_q4))) (.splitX 3 (.splitZ 197 .dead (.pay v10_q4)) (.splitX 4 (.splitZ 164 .dead (.pay v10_q4)) (.splitZ 130 .dead (.pay v10_q4))))) (.splitX 7 (.splitX 6 (.splitZ 97 .dead (.pay v10_q0)) (.splitZ 63 .dead (.splitZ 211 (.pay v10_q1) (.pay v10_q0)))) (.splitX 8 (.splitZ 30 .dead (.splitZ 181 (.pay v10_q2) (.pay v10_q0))) (.splitX 9 (.splitZ 152 (.pay v10_q3) (.pay v10_q0)) (.pay v10_q9))))) (.splitX 1 .dead (.splitY 2 (.splitX 5 (.splitX 3 (.splitX 2 (.splitZ 110 .dead (.pay v10_q4)) (.splitZ 76 .dead (.splitZ 1268 (.pay v10_q5) (.pay v10_q4)))) (.splitX 4 (.splitZ 43 .dead (.splitZ 716 (.pay v10_q6) (.pay v10_q4))) (.splitZ 10 .dead (.splitZ 165 (.pay v10_q7) (.pay v10_q4))))) (.splitX 7 (.splitX 6 (.splitZ 135 (.pay v10_q8) (.pay v10_q0)) (.splitZ 106 (.pay v10_q8) (.pay v10_q0))) (.splitX 8 (.splitZ 76 (.pay v10_q8) (.splitZ 1120 (.pay v10_q5) (.pay v10_q0))) (.splitX 9 (.splitZ 47 (.pay v10_q3) (.splitZ 569 (.pay v10_q6) (.pay v10_q0))) (.pay v10_q9))))) (.splitX 2 .dead (.pay v10_q10)))))
private theorem v10_ok : test v10_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v10_tree=true := by decide +kernel
private abbrev v10_base : P1_7.Bank := ⟨⟨421,584,130,13500⟩,2304993132544,3303157719⟩
private theorem v10_good : P3_7_1.BankOK v10_base :=
  bank_ok_fast 421 584 130 13500 2304993132544 3303157719 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v10_cut0 : Cover (Oct86.Check (ask v10_base 3 6 1 98) 2195 10800) 2703 2401 [2435, 2613, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant0 : Delivery v10_rule v10_q0 :=
  deliver (by decide) (by decide) v10_cut0 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut1 : Cover (Oct86.Check (ask v10_base 0 7 1 64) 9546 9546) 2703 2401 [2425, 2551, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant1 : Delivery v10_rule v10_q1 :=
  deliver (by decide) (by decide) v10_cut1 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut2 : Cover (Oct86.Check (ask v10_base 0 8 1 31) 9546 9546) 2703 2401 [2418, 2509, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant2 : Delivery v10_rule v10_q2 :=
  deliver (by decide) (by decide) v10_cut2 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut3 : Cover (Oct86.Check (ask v10_base 0 9 1 1) 9546 9546) 2703 2401 [2459, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant3 : Delivery v10_rule v10_q3 :=
  deliver (by decide) (by decide) v10_cut3 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut4 : Cover (Oct86.Check (ask v10_base 3 1 1 111) 2004 10800) 2703 2401 [2414, 2484, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant4 : Delivery v10_rule v10_q4 :=
  deliver (by decide) (by decide) v10_cut4 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut5 : Cover (Oct86.Check (ask v10_base 2 3 2 77) 9546 9546) 2703 2401 [2419, 2515, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant5 : Delivery v10_rule v10_q5 :=
  deliver (by decide) (by decide) v10_cut5 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut6 : Cover (Oct86.Check (ask v10_base 1 4 2 44) 9546 9546) 2703 2401 [2403, 2418, 2494, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant6 : Delivery v10_rule v10_q6 :=
  deliver (by decide) (by decide) v10_cut6 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut7 : Cover (Oct86.Check (ask v10_base 0 5 2 11) 9546 9546) 2703 2401 [2404, 2424, 2524, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant7 : Delivery v10_rule v10_q7 :=
  deliver (by decide) (by decide) v10_cut7 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut8 : Cover (Oct86.Check (ask v10_base 0 6 2 1) 9546 9546) 2703 2401 [2457, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant8 : Delivery v10_rule v10_q8 :=
  deliver (by decide) (by decide) v10_cut8 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut9 : Cover (Oct86.Check (ask v10_base 3 10 1 1) 9546 9546) 2703 2401 [2402, 2412, 2462, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant9 : Delivery v10_rule v10_q9 :=
  deliver (by decide) (by decide) v10_cut9 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v10_cut10 : Cover (Oct86.Check (ask v10_base 3 3 3 1) 9546 9546) 2703 2401 [2618, 2703] := Oct86.cover (by decide +kernel)
private theorem v10_grant10 : Delivery v10_rule v10_q10 :=
  deliver (by decide) (by decide) v10_cut10 v10_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v10_registered : Registered v10_rule := by
  refine ⟨v10_tree,v10_ok,?_⟩
  simp only [v10_tree,all,v10_grant0,v10_grant1,v10_grant2,v10_grant3,v10_grant4,v10_grant5,v10_grant6,v10_grant7,v10_grant8,v10_grant9,v10_grant10,and_true]

end
end Aux114
