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
def v3_rule : Rule := ⟨⟨1800,73,20⟩,1,⟨0,733,161,22308⟩,⟨505,701,156,13680⟩,5,9324000⟩
private def v3_q0 : Ticket := ⟨1,1,114,5⟩
private def v3_q1 : Ticket := ⟨6,1,86,5⟩
private def v3_q2 : Ticket := ⟨7,1,58,2⟩
private def v3_q3 : Ticket := ⟨8,1,30,2⟩
private def v3_q4 : Ticket := ⟨9,1,2,2⟩
private def v3_q5 : Ticket := ⟨10,1,1,5⟩
private def v3_q6 : Ticket := ⟨2,2,97,5⟩
private def v3_q7 : Ticket := ⟨3,2,69,4⟩
private def v3_q8 : Ticket := ⟨4,2,41,3⟩
private def v3_q9 : Ticket := ⟨5,2,13,2⟩
private def v3_q10 : Ticket := ⟨6,2,1,2⟩
private def v3_q11 : Ticket := ⟨3,3,1,5⟩
private def v3_tree : Tree := (.splitY 1 (.splitX 5 (.splitX 2 (.splitX 1 (.splitZ 224 .dead (.pay v3_q0)) (.splitZ 196 .dead (.pay v3_q0))) (.splitX 3 (.splitZ 168 .dead (.pay v3_q0)) (.splitX 4 (.splitZ 140 .dead (.pay v3_q0)) (.splitZ 113 .dead (.pay v3_q0))))) (.splitX 7 (.splitX 6 (.splitZ 85 .dead (.pay v3_q1)) (.splitZ 57 .dead (.splitZ 503 (.pay v3_q2) (.pay v3_q0)))) (.splitX 8 (.splitZ 29 .dead (.splitZ 481 (.pay v3_q3) (.pay v3_q0))) (.splitX 9 (.splitZ 1 .dead (.splitZ 459 (.pay v3_q4) (.pay v3_q0))) (.pay v3_q5))))) (.splitX 1 .dead (.splitY 2 (.splitX 5 (.splitX 3 (.splitX 2 (.splitZ 96 .dead (.pay v3_q6)) (.splitZ 68 .dead (.splitZ 1246 (.pay v3_q7) (.pay v3_q0)))) (.splitX 4 (.splitZ 40 .dead (.splitZ 857 (.pay v3_q8) (.pay v3_q0))) (.splitZ 12 .dead (.splitZ 469 (.pay v3_q9) (.pay v3_q0))))) (.splitX 7 (.splitX 6 (.splitZ 447 (.pay v3_q10) (.pay v3_q0)) (.splitZ 425 (.pay v3_q10) (.pay v3_q0))) (.splitX 8 (.splitZ 403 (.pay v3_q10) (.pay v3_q0)) (.splitX 9 (.splitZ 381 (.pay v3_q10) (.pay v3_q0)) (.pay v3_q5))))) (.splitX 2 .dead (.pay v3_q11)))))
private theorem v3_ok : test v3_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v3_tree=true := by decide +kernel
private abbrev v3_base : P1_7.Bank := ⟨⟨505,701,156,13680⟩,3972147707904,6839537121⟩
private theorem v3_good : P3_7_1.BankOK v3_base :=
  bank_ok_fast 505 701 156 13680 3972147707904 6839537121 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v3_cut0 : Cover (Oct86.Check (ask v3_base 4 1 1 114) 2514 10944) 2703 2401 [2511, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant0 : Delivery v3_rule v3_q0 :=
  deliver (by decide) (by decide) v3_cut0 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut1 : Cover (Oct86.Check (ask v3_base 4 6 1 86) 2901 10944) 2703 2401 [2402, 2411, 2454, 2659, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant1 : Delivery v3_rule v3_q1 :=
  deliver (by decide) (by decide) v3_cut1 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut2 : Cover (Oct86.Check (ask v3_base 1 7 1 58) 9673 9673) 2703 2401 [2430, 2574, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant2 : Delivery v3_rule v3_q2 :=
  deliver (by decide) (by decide) v3_cut2 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut3 : Cover (Oct86.Check (ask v3_base 1 8 1 30) 9673 9673) 2703 2401 [2419, 2510, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant3 : Delivery v3_rule v3_q3 :=
  deliver (by decide) (by decide) v3_cut3 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut4 : Cover (Oct86.Check (ask v3_base 1 9 1 2) 9673 9673) 2703 2401 [2440, 2634, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant4 : Delivery v3_rule v3_q4 :=
  deliver (by decide) (by decide) v3_cut4 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut5 : Cover (Oct86.Check (ask v3_base 4 10 1 1) 9673 9673) 2703 2401 [2417, 2498, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant5 : Delivery v3_rule v3_q5 :=
  deliver (by decide) (by decide) v3_cut5 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut6 : Cover (Oct86.Check (ask v3_base 4 2 2 97) 9673 9673) 2703 2401 [2487, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant6 : Delivery v3_rule v3_q6 :=
  deliver (by decide) (by decide) v3_cut6 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut7 : Cover (Oct86.Check (ask v3_base 3 3 2 69) 9673 9673) 2703 2401 [2445, 2664, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant7 : Delivery v3_rule v3_q7 :=
  deliver (by decide) (by decide) v3_cut7 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut8 : Cover (Oct86.Check (ask v3_base 2 4 2 41) 9673 9673) 2703 2401 [2417, 2499, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant8 : Delivery v3_rule v3_q8 :=
  deliver (by decide) (by decide) v3_cut8 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut9 : Cover (Oct86.Check (ask v3_base 1 5 2 13) 9673 9673) 2703 2401 [2404, 2423, 2514, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant9 : Delivery v3_rule v3_q9 :=
  deliver (by decide) (by decide) v3_cut9 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut10 : Cover (Oct86.Check (ask v3_base 1 6 2 1) 9673 9673) 2703 2401 [2434, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant10 : Delivery v3_rule v3_q10 :=
  deliver (by decide) (by decide) v3_cut10 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v3_cut11 : Cover (Oct86.Check (ask v3_base 4 3 3 1) 9673 9673) 2703 2401 [2625, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v3_grant11 : Delivery v3_rule v3_q11 :=
  deliver (by decide) (by decide) v3_cut11 v3_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v3_registered : Registered v3_rule := by
  refine ⟨v3_tree,v3_ok,?_⟩
  simp only [v3_tree,all,v3_grant0,v3_grant1,v3_grant2,v3_grant3,v3_grant4,v3_grant5,v3_grant6,v3_grant7,v3_grant8,v3_grant9,v3_grant10,v3_grant11,and_true]

end
end Aux114
