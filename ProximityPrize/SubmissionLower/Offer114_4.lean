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
def v4_rule : Rule := ⟨⟨2400,73,20⟩,1,⟨0,733,161,22308⟩,⟨505,701,156,13680⟩,5,10493380⟩
private def v4_q0 : Ticket := ⟨6,1,95,5⟩
private def v4_q1 : Ticket := ⟨7,1,64,3⟩
private def v4_q2 : Ticket := ⟨8,1,32,2⟩
private def v4_q3 : Ticket := ⟨9,1,1,2⟩
private def v4_q4 : Ticket := ⟨1,1,107,5⟩
private def v4_q5 : Ticket := ⟨3,2,76,5⟩
private def v4_q6 : Ticket := ⟨4,2,44,3⟩
private def v4_q7 : Ticket := ⟨5,2,13,2⟩
private def v4_q8 : Ticket := ⟨6,2,1,2⟩
private def v4_q9 : Ticket := ⟨24,1,1,5⟩
private def v4_q10 : Ticket := ⟨3,3,1,5⟩
private def v4_tree : Tree := (.splitY 1 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 1 (.splitZ 252 .dead (.pay v4_q4)) (.splitX 2 (.splitZ 220 .dead (.pay v4_q4)) (.splitZ 189 .dead (.pay v4_q4)))) (.splitX 4 (.splitZ 157 .dead (.pay v4_q4)) (.splitX 5 (.splitZ 126 .dead (.pay v4_q4)) (.splitZ 94 .dead (.pay v4_q0))))) (.splitX 9 (.splitX 7 (.splitZ 63 .dead (.splitZ 969 (.pay v4_q1) (.pay v4_q0))) (.splitX 8 (.splitZ 31 .dead (.splitZ 531 (.pay v4_q2) (.pay v4_q0))) (.splitZ 505 (.pay v4_q3) (.pay v4_q0)))) (.splitX 10 (.splitZ 480 (.pay v4_q3) (.pay v4_q0)) (.splitX 11 (.splitZ 454 (.pay v4_q3) (.pay v4_q0)) (.splitZ 429 (.pay v4_q3) (.pay v4_q0)))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 403 (.pay v4_q3) (.pay v4_q0)) (.splitX 14 (.splitZ 378 (.pay v4_q3) (.pay v4_q0)) (.splitZ 352 (.pay v4_q3) (.pay v4_q0)))) (.splitX 16 (.splitZ 327 (.pay v4_q3) (.pay v4_q0)) (.splitX 17 (.splitZ 301 (.pay v4_q3) (.pay v4_q0)) (.splitZ 276 (.pay v4_q3) (.pay v4_q0))))) (.splitX 21 (.splitX 19 (.splitZ 250 (.pay v4_q3) (.pay v4_q0)) (.splitX 20 (.splitZ 225 (.pay v4_q3) (.pay v4_q0)) (.splitZ 199 (.pay v4_q3) (.pay v4_q0)))) (.splitX 22 (.splitZ 174 (.pay v4_q3) (.pay v4_q0)) (.splitX 23 (.splitZ 148 (.pay v4_q3) (.pay v4_q0)) (.pay v4_q9)))))) (.splitX 1 .dead (.splitY 2 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 2 (.splitZ 106 .dead (.pay v4_q4)) (.splitZ 75 .dead (.pay v4_q5))) (.splitX 4 (.splitZ 43 .dead (.splitZ 955 (.pay v4_q6) (.pay v4_q4))) (.splitX 5 (.splitZ 12 .dead (.splitZ 516 (.pay v4_q7) (.pay v4_q4))) (.splitZ 491 (.pay v4_q8) (.pay v4_q0))))) (.splitX 9 (.splitX 7 (.splitZ 465 (.pay v4_q8) (.pay v4_q0)) (.splitX 8 (.splitZ 440 (.pay v4_q8) (.pay v4_q0)) (.splitZ 414 (.pay v4_q3) (.pay v4_q0)))) (.splitX 10 (.splitZ 389 (.pay v4_q3) (.pay v4_q0)) (.splitX 11 (.splitZ 363 (.pay v4_q3) (.pay v4_q0)) (.splitZ 338 (.pay v4_q3) (.pay v4_q0)))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 312 (.pay v4_q3) (.pay v4_q0)) (.splitX 14 (.splitZ 287 (.pay v4_q3) (.pay v4_q0)) (.splitZ 261 (.pay v4_q3) (.pay v4_q0)))) (.splitX 16 (.splitZ 236 (.pay v4_q3) (.pay v4_q0)) (.splitX 17 (.splitZ 210 (.pay v4_q3) (.pay v4_q0)) (.splitZ 185 (.pay v4_q3) (.pay v4_q0))))) (.splitX 21 (.splitX 19 (.splitZ 159 (.pay v4_q3) (.pay v4_q0)) (.splitX 20 (.splitZ 134 (.pay v4_q3) (.pay v4_q0)) (.splitZ 108 (.pay v4_q3) (.pay v4_q0)))) (.splitX 22 (.splitZ 83 (.pay v4_q3) (.pay v4_q5)) (.splitX 23 (.splitZ 57 (.pay v4_q3) (.splitZ 470 (.pay v4_q6) (.pay v4_q0))) (.pay v4_q9)))))) (.splitX 2 .dead (.pay v4_q10)))))
private theorem v4_ok : test v4_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v4_tree=true := by decide +kernel
private abbrev v4_base : P1_7.Bank := ⟨⟨505,701,156,13680⟩,3972147707904,6839537121⟩
private theorem v4_good : P3_7_1.BankOK v4_base :=
  bank_ok_fast 505 701 156 13680 3972147707904 6839537121 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v4_cut0 : Cover (Oct86.Check (ask v4_base 4 6 1 95) 2901 10944) 2703 2401 [2496, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant0 : Delivery v4_rule v4_q0 :=
  deliver (by decide) (by decide) v4_cut0 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut1 : Cover (Oct86.Check (ask v4_base 2 7 1 64) 9673 9673) 2703 2401 [2411, 2464, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant1 : Delivery v4_rule v4_q1 :=
  deliver (by decide) (by decide) v4_cut1 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut2 : Cover (Oct86.Check (ask v4_base 1 8 1 32) 9673 9673) 2703 2401 [2431, 2581, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant2 : Delivery v4_rule v4_q2 :=
  deliver (by decide) (by decide) v4_cut2 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut3 : Cover (Oct86.Check (ask v4_base 1 9 1 1) 9673 9673) 2703 2401 [2435, 2604, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant3 : Delivery v4_rule v4_q3 :=
  deliver (by decide) (by decide) v4_cut3 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut4 : Cover (Oct86.Check (ask v4_base 4 1 1 107) 2224 10944) 2703 2401 [2455, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant4 : Delivery v4_rule v4_q4 :=
  deliver (by decide) (by decide) v4_cut4 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut5 : Cover (Oct86.Check (ask v4_base 4 3 2 76) 9673 9673) 2703 2401 [2425, 2546, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant5 : Delivery v4_rule v4_q5 :=
  deliver (by decide) (by decide) v4_cut5 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut6 : Cover (Oct86.Check (ask v4_base 2 4 2 44) 9673 9673) 2703 2401 [2434, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant6 : Delivery v4_rule v4_q6 :=
  deliver (by decide) (by decide) v4_cut6 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut7 : Cover (Oct86.Check (ask v4_base 1 5 2 13) 9673 9673) 2703 2401 [2404, 2423, 2514, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant7 : Delivery v4_rule v4_q7 :=
  deliver (by decide) (by decide) v4_cut7 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut8 : Cover (Oct86.Check (ask v4_base 1 6 2 1) 9673 9673) 2703 2401 [2434, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant8 : Delivery v4_rule v4_q8 :=
  deliver (by decide) (by decide) v4_cut8 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut9 : Cover (Oct86.Check (ask v4_base 4 24 1 1) 9673 9673) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant9 : Delivery v4_rule v4_q9 :=
  deliver (by decide) (by decide) v4_cut9 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v4_cut10 : Cover (Oct86.Check (ask v4_base 4 3 3 1) 9673 9673) 2703 2401 [2625, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v4_grant10 : Delivery v4_rule v4_q10 :=
  deliver (by decide) (by decide) v4_cut10 v4_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v4_registered : Registered v4_rule := by
  refine ⟨v4_tree,v4_ok,?_⟩
  simp only [v4_tree,all,v4_grant0,v4_grant1,v4_grant2,v4_grant3,v4_grant4,v4_grant5,v4_grant6,v4_grant7,v4_grant8,v4_grant9,v4_grant10,and_true]

end
end Aux114
