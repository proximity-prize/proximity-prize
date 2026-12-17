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
def v13_rule : Rule := ⟨⟨2060,73,20⟩,1,⟨0,733,161,22308⟩,⟨456,633,141,14700⟩,5,9572340⟩
private def v13_q0 : Ticket := ⟨1,1,109,5⟩
private def v13_q1 : Ticket := ⟨6,1,80,2⟩
private def v13_q2 : Ticket := ⟨7,1,51,1⟩
private def v13_q3 : Ticket := ⟨8,1,21,1⟩
private def v13_q4 : Ticket := ⟨9,1,1,2⟩
private def v13_q5 : Ticket := ⟨2,2,91,4⟩
private def v13_q6 : Ticket := ⟨3,2,62,3⟩
private def v13_q7 : Ticket := ⟨4,2,33,2⟩
private def v13_q8 : Ticket := ⟨5,2,3,1⟩
private def v13_q9 : Ticket := ⟨6,2,1,2⟩
private def v13_q10 : Ticket := ⟨24,1,1,5⟩
private def v13_q11 : Ticket := ⟨3,3,1,5⟩
private def v13_tree : Tree := (.splitY 1 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 1 (.splitZ 226 .dead (.pay v13_q0)) (.splitX 2 (.splitZ 197 .dead (.pay v13_q0)) (.splitZ 167 .dead (.pay v13_q0)))) (.splitX 4 (.splitZ 138 .dead (.pay v13_q0)) (.splitX 5 (.splitZ 108 .dead (.pay v13_q0)) (.splitZ 79 .dead (.splitZ 590 (.pay v13_q1) (.pay v13_q0)))))) (.splitX 9 (.splitX 7 (.splitZ 50 .dead (.splitZ 147 (.pay v13_q2) (.pay v13_q0))) (.splitX 8 (.splitZ 20 .dead (.splitZ 122 (.pay v13_q3) (.pay v13_q0))) (.splitZ 514 (.pay v13_q4) (.pay v13_q0)))) (.splitX 10 (.splitZ 488 (.pay v13_q4) (.pay v13_q0)) (.splitX 11 (.splitZ 463 (.pay v13_q4) (.pay v13_q0)) (.splitZ 437 (.pay v13_q4) (.pay v13_q0)))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 412 (.pay v13_q4) (.pay v13_q0)) (.splitX 14 (.splitZ 386 (.pay v13_q4) (.pay v13_q0)) (.splitZ 361 (.pay v13_q4) (.pay v13_q0)))) (.splitX 16 (.splitZ 335 (.pay v13_q4) (.pay v13_q0)) (.splitX 17 (.splitZ 310 (.pay v13_q4) (.pay v13_q0)) (.splitZ 284 (.pay v13_q4) (.pay v13_q0))))) (.splitX 21 (.splitX 19 (.splitZ 259 (.pay v13_q4) (.pay v13_q0)) (.splitX 20 (.splitZ 233 (.pay v13_q4) (.pay v13_q0)) (.splitZ 208 (.pay v13_q4) (.pay v13_q0)))) (.splitX 22 (.splitZ 182 (.pay v13_q4) (.pay v13_q0)) (.splitX 23 (.splitZ 157 (.pay v13_q4) (.pay v13_q0)) (.pay v13_q10)))))) (.splitX 1 .dead (.splitY 2 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 2 (.splitZ 90 .dead (.splitZ 1435 (.pay v13_q5) (.pay v13_q0))) (.splitZ 61 .dead (.splitZ 992 (.pay v13_q6) (.pay v13_q0)))) (.splitX 4 (.splitZ 32 .dead (.splitZ 550 (.pay v13_q7) (.pay v13_q0))) (.splitX 5 (.splitZ 2 .dead (.splitZ 107 (.pay v13_q8) (.splitZ 1359 (.pay v13_q5) (.pay v13_q0)))) (.splitZ 499 (.pay v13_q9) (.pay v13_q0))))) (.splitX 9 (.splitX 7 (.splitZ 474 (.pay v13_q9) (.pay v13_q0)) (.splitX 8 (.splitZ 448 (.pay v13_q9) (.pay v13_q0)) (.splitZ 423 (.pay v13_q4) (.pay v13_q0)))) (.splitX 10 (.splitZ 397 (.pay v13_q4) (.pay v13_q0)) (.splitX 11 (.splitZ 372 (.pay v13_q4) (.pay v13_q0)) (.splitZ 346 (.pay v13_q4) (.pay v13_q0)))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 321 (.pay v13_q4) (.pay v13_q0)) (.splitX 14 (.splitZ 295 (.pay v13_q4) (.pay v13_q0)) (.splitZ 270 (.pay v13_q4) (.pay v13_q0)))) (.splitX 16 (.splitZ 244 (.pay v13_q4) (.pay v13_q0)) (.splitX 17 (.splitZ 219 (.pay v13_q4) (.pay v13_q0)) (.splitZ 193 (.pay v13_q4) (.pay v13_q0))))) (.splitX 21 (.splitX 19 (.splitZ 168 (.pay v13_q4) (.pay v13_q0)) (.splitX 20 (.splitZ 142 (.pay v13_q4) (.pay v13_q0)) (.splitZ 117 (.pay v13_q4) (.pay v13_q0)))) (.splitX 22 (.splitZ 92 (.pay v13_q4) (.splitZ 926 (.pay v13_q5) (.pay v13_q0))) (.splitX 23 (.splitZ 66 (.pay v13_q4) (.splitZ 483 (.pay v13_q6) (.pay v13_q0))) (.pay v13_q10)))))) (.splitX 2 .dead (.pay v13_q11)))))
private theorem v13_ok : test v13_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v13_tree=true := by decide +kernel
private abbrev v13_base : P1_7.Bank := ⟨⟨456,633,141,14700⟩,2929508220928,4556551876⟩
private theorem v13_good : P3_7_1.BankOK v13_base :=
  bank_ok_fast 456 633 141 14700 2929508220928 4556551876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v13_cut0 : Cover (Oct86.Check (ask v13_base 4 1 1 109) 2182 11760) 2703 2401 [2403, 2417, 2486, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant0 : Delivery v13_rule v13_q0 :=
  deliver (by decide) (by decide) v13_cut0 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut1 : Cover (Oct86.Check (ask v13_base 1 6 1 80) 2390 11760) 2703 2401 [2469, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant1 : Delivery v13_rule v13_q1 :=
  deliver (by decide) (by decide) v13_cut1 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut2 : Cover (Oct86.Check (ask v13_base 0 7 1 51) 10394 10394) 2703 2401 [2403, 2417, 2486, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant2 : Delivery v13_rule v13_q2 :=
  deliver (by decide) (by decide) v13_cut2 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut3 : Cover (Oct86.Check (ask v13_base 0 8 1 21) 10394 10394) 2703 2401 [2425, 2549, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant3 : Delivery v13_rule v13_q3 :=
  deliver (by decide) (by decide) v13_cut3 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut4 : Cover (Oct86.Check (ask v13_base 1 9 1 1) 10394 10394) 2703 2401 [2449, 2694, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant4 : Delivery v13_rule v13_q4 :=
  deliver (by decide) (by decide) v13_cut4 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut5 : Cover (Oct86.Check (ask v13_base 3 2 2 91) 10394 10394) 2703 2401 [2423, 2537, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant5 : Delivery v13_rule v13_q5 :=
  deliver (by decide) (by decide) v13_cut5 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut6 : Cover (Oct86.Check (ask v13_base 2 3 2 62) 10394 10394) 2703 2401 [2411, 2465, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant6 : Delivery v13_rule v13_q6 :=
  deliver (by decide) (by decide) v13_cut6 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut7 : Cover (Oct86.Check (ask v13_base 1 4 2 33) 10394 10394) 2703 2401 [2412, 2471, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant7 : Delivery v13_rule v13_q7 :=
  deliver (by decide) (by decide) v13_cut7 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut8 : Cover (Oct86.Check (ask v13_base 0 5 2 3) 10394 10394) 2703 2401 [2424, 2542, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant8 : Delivery v13_rule v13_q8 :=
  deliver (by decide) (by decide) v13_cut8 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut9 : Cover (Oct86.Check (ask v13_base 1 6 2 1) 10394 10394) 2703 2401 [2447, 2682, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant9 : Delivery v13_rule v13_q9 :=
  deliver (by decide) (by decide) v13_cut9 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut10 : Cover (Oct86.Check (ask v13_base 4 24 1 1) 10394 10394) 2703 2401 [2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant10 : Delivery v13_rule v13_q10 :=
  deliver (by decide) (by decide) v13_cut10 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v13_cut11 : Cover (Oct86.Check (ask v13_base 4 3 3 1) 10394 10394) 2703 2401 [2622, 2703] := Oct86.cover (by decide +kernel)
private theorem v13_grant11 : Delivery v13_rule v13_q11 :=
  deliver (by decide) (by decide) v13_cut11 v13_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v13_registered : Registered v13_rule := by
  refine ⟨v13_tree,v13_ok,?_⟩
  simp only [v13_tree,all,v13_grant0,v13_grant1,v13_grant2,v13_grant3,v13_grant4,v13_grant5,v13_grant6,v13_grant7,v13_grant8,v13_grant9,v13_grant10,v13_grant11,and_true]

end
end Aux114
