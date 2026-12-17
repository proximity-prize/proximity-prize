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
def v14_rule : Rule := ⟨⟨1320,73,20⟩,1,⟨0,810,178,24228⟩,⟨485,673,150,10700⟩,4,9756680⟩
private def v14_q0 : Ticket := ⟨5,1,98,4⟩
private def v14_q1 : Ticket := ⟨7,1,73,3⟩
private def v14_q2 : Ticket := ⟨8,1,48,2⟩
private def v14_q3 : Ticket := ⟨9,1,24,2⟩
private def v14_q4 : Ticket := ⟨10,1,1,2⟩
private def v14_q5 : Ticket := ⟨1,1,107,4⟩
private def v14_q6 : Ticket := ⟨3,2,82,4⟩
private def v14_q7 : Ticket := ⟨4,2,58,3⟩
private def v14_q8 : Ticket := ⟨5,2,33,2⟩
private def v14_q9 : Ticket := ⟨6,2,9,1⟩
private def v14_q10 : Ticket := ⟨7,2,1,1⟩
private def v14_q11 : Ticket := ⟨37,1,1,4⟩
private def v14_q12 : Ticket := ⟨3,3,1,4⟩
private def v14_tree : Tree := (.splitY 1 (.splitX 18 (.splitX 9 (.splitX 4 (.splitX 2 (.splitX 1 (.splitZ 220 .dead (.pay v14_q5)) (.splitZ 195 .dead (.pay v14_q5))) (.splitX 3 (.splitZ 171 .dead (.pay v14_q5)) (.splitZ 146 .dead (.pay v14_q5)))) (.splitX 6 (.splitX 5 (.splitZ 121 .dead (.pay v14_q0)) (.splitZ 97 .dead (.pay v14_q0))) (.splitX 7 (.splitZ 72 .dead (.splitZ 1020 (.pay v14_q1) (.pay v14_q0))) (.splitX 8 (.splitZ 47 .dead (.splitZ 604 (.pay v14_q2) (.pay v14_q0))) (.splitZ 23 .dead (.splitZ 587 (.pay v14_q3) (.pay v14_q0))))))) (.splitX 13 (.splitX 11 (.splitX 10 (.splitZ 570 (.pay v14_q4) (.pay v14_q0)) (.splitZ 553 (.pay v14_q4) (.pay v14_q0))) (.splitX 12 (.splitZ 536 (.pay v14_q4) (.pay v14_q0)) (.splitZ 519 (.pay v14_q4) (.pay v14_q0)))) (.splitX 15 (.splitX 14 (.splitZ 502 (.pay v14_q4) (.pay v14_q0)) (.splitZ 485 (.pay v14_q4) (.pay v14_q0))) (.splitX 16 (.splitZ 469 (.pay v14_q4) (.pay v14_q0)) (.splitX 17 (.splitZ 452 (.pay v14_q4) (.pay v14_q0)) (.splitZ 435 (.pay v14_q4) (.pay v14_q0))))))) (.splitX 27 (.splitX 22 (.splitX 20 (.splitX 19 (.splitZ 418 (.pay v14_q4) (.pay v14_q0)) (.splitZ 401 (.pay v14_q4) (.pay v14_q0))) (.splitX 21 (.splitZ 384 (.pay v14_q4) (.pay v14_q0)) (.splitZ 367 (.pay v14_q4) (.pay v14_q0)))) (.splitX 24 (.splitX 23 (.splitZ 350 (.pay v14_q4) (.pay v14_q0)) (.splitZ 334 (.pay v14_q4) (.pay v14_q0))) (.splitX 25 (.splitZ 317 (.pay v14_q4) (.pay v14_q0)) (.splitX 26 (.splitZ 300 (.pay v14_q4) (.pay v14_q0)) (.splitZ 283 (.pay v14_q4) (.pay v14_q0)))))) (.splitX 32 (.splitX 29 (.splitX 28 (.splitZ 266 (.pay v14_q4) (.pay v14_q0)) (.splitZ 249 (.pay v14_q4) (.pay v14_q0))) (.splitX 30 (.splitZ 232 (.pay v14_q4) (.pay v14_q0)) (.splitX 31 (.splitZ 215 (.pay v14_q4) (.pay v14_q0)) (.splitZ 199 (.pay v14_q4) (.pay v14_q0))))) (.splitX 34 (.splitX 33 (.splitZ 182 (.pay v14_q4) (.pay v14_q0)) (.splitZ 165 (.pay v14_q4) (.pay v14_q0))) (.splitX 35 (.splitZ 148 (.pay v14_q4) (.pay v14_q0)) (.splitX 36 (.splitZ 131 (.pay v14_q4) (.pay v14_q0)) (.pay v14_q11))))))) (.splitX 1 .dead (.splitY 2 (.splitX 19 (.splitX 10 (.splitX 5 (.splitX 3 (.splitX 2 (.splitZ 106 .dead (.pay v14_q5)) (.splitZ 81 .dead (.pay v14_q6))) (.splitX 4 (.splitZ 57 .dead (.splitZ 1011 (.pay v14_q7) (.pay v14_q5))) (.splitZ 32 .dead (.splitZ 594 (.pay v14_q8) (.pay v14_q0))))) (.splitX 7 (.splitX 6 (.splitZ 8 .dead (.splitZ 177 (.pay v14_q9) (.pay v14_q0))) (.splitZ 160 (.pay v14_q10) (.pay v14_q0))) (.splitX 8 (.splitZ 144 (.pay v14_q10) (.pay v14_q0)) (.splitX 9 (.splitZ 127 (.pay v14_q10) (.pay v14_q0)) (.splitZ 510 (.pay v14_q4) (.pay v14_q0)))))) (.splitX 14 (.splitX 12 (.splitX 11 (.splitZ 493 (.pay v14_q4) (.pay v14_q0)) (.splitZ 476 (.pay v14_q4) (.pay v14_q0))) (.splitX 13 (.splitZ 459 (.pay v14_q4) (.pay v14_q0)) (.splitZ 442 (.pay v14_q4) (.pay v14_q0)))) (.splitX 16 (.splitX 15 (.splitZ 425 (.pay v14_q4) (.pay v14_q0)) (.splitZ 408 (.pay v14_q4) (.pay v14_q0))) (.splitX 17 (.splitZ 391 (.pay v14_q4) (.pay v14_q0)) (.splitX 18 (.splitZ 375 (.pay v14_q4) (.pay v14_q0)) (.splitZ 358 (.pay v14_q4) (.pay v14_q0))))))) (.splitX 28 (.splitX 23 (.splitX 21 (.splitX 20 (.splitZ 341 (.pay v14_q4) (.pay v14_q0)) (.splitZ 324 (.pay v14_q4) (.pay v14_q0))) (.splitX 22 (.splitZ 307 (.pay v14_q4) (.pay v14_q0)) (.splitZ 290 (.pay v14_q4) (.pay v14_q0)))) (.splitX 25 (.splitX 24 (.splitZ 273 (.pay v14_q4) (.pay v14_q0)) (.splitZ 256 (.pay v14_q4) (.pay v14_q0))) (.splitX 26 (.splitZ 240 (.pay v14_q4) (.pay v14_q0)) (.splitX 27 (.splitZ 223 (.pay v14_q4) (.pay v14_q0)) (.splitZ 206 (.pay v14_q4) (.pay v14_q0)))))) (.splitX 32 (.splitX 30 (.splitX 29 (.splitZ 189 (.pay v14_q4) (.pay v14_q0)) (.splitZ 172 (.pay v14_q4) (.pay v14_q0))) (.splitX 31 (.splitZ 155 (.pay v14_q4) (.pay v14_q0)) (.splitZ 138 (.pay v14_q4) (.pay v14_q0)))) (.splitX 34 (.splitX 33 (.splitZ 121 (.pay v14_q4) (.pay v14_q0)) (.splitZ 104 (.pay v14_q4) (.pay v14_q0))) (.splitX 35 (.splitZ 88 (.pay v14_q4) (.pay v14_q6)) (.splitX 36 (.splitZ 71 (.pay v14_q4) (.splitZ 470 (.pay v14_q7) (.pay v14_q0))) (.pay v14_q11))))))) (.splitX 2 .dead (.pay v14_q12)))))
private theorem v14_ok : test v14_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v14_tree=true := by decide +kernel
private abbrev v14_base : P1_7.Bank := ⟨⟨485,673,150,10700⟩,3523151134720,5820303891⟩
private theorem v14_good : P3_7_1.BankOK v14_base :=
  bank_ok_fast 485 673 150 10700 3523151134720 5820303891 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v14_cut0 : Cover (Oct86.Check (ask v14_base 3 5 1 98) 2648 8560) 2703 2401 [2486, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant0 : Delivery v14_rule v14_q0 :=
  deliver (by decide) (by decide) v14_cut0 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut1 : Cover (Oct86.Check (ask v14_base 2 7 1 73) 7566 7566) 2703 2401 [2433, 2594, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant1 : Delivery v14_rule v14_q1 :=
  deliver (by decide) (by decide) v14_cut1 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut2 : Cover (Oct86.Check (ask v14_base 1 8 1 48) 7566 7566) 2703 2401 [2442, 2648, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant2 : Delivery v14_rule v14_q2 :=
  deliver (by decide) (by decide) v14_cut2 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut3 : Cover (Oct86.Check (ask v14_base 1 9 1 24) 7566 7566) 2703 2401 [2433, 2594, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant3 : Delivery v14_rule v14_q3 :=
  deliver (by decide) (by decide) v14_cut3 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut4 : Cover (Oct86.Check (ask v14_base 1 10 1 1) 7566 7566) 2703 2401 [2454, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant4 : Delivery v14_rule v14_q4 :=
  deliver (by decide) (by decide) v14_cut4 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut5 : Cover (Oct86.Check (ask v14_base 3 1 1 107) 2269 8560) 2703 2401 [2461, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant5 : Delivery v14_rule v14_q5 :=
  deliver (by decide) (by decide) v14_cut5 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut6 : Cover (Oct86.Check (ask v14_base 3 3 2 82) 7566 7566) 2703 2401 [2473, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant6 : Delivery v14_rule v14_q6 :=
  deliver (by decide) (by decide) v14_cut6 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut7 : Cover (Oct86.Check (ask v14_base 2 4 2 58) 7566 7566) 2703 2401 [2436, 2612, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant7 : Delivery v14_rule v14_q7 :=
  deliver (by decide) (by decide) v14_cut7 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut8 : Cover (Oct86.Check (ask v14_base 1 5 2 33) 7566 7566) 2703 2401 [2408, 2446, 2630, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant8 : Delivery v14_rule v14_q8 :=
  deliver (by decide) (by decide) v14_cut8 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut9 : Cover (Oct86.Check (ask v14_base 0 6 2 9) 7566 7566) 2703 2401 [2402, 2412, 2460, 2691, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant9 : Delivery v14_rule v14_q9 :=
  deliver (by decide) (by decide) v14_cut9 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut10 : Cover (Oct86.Check (ask v14_base 0 7 2 1) 7566 7566) 2703 2401 [2450, 2696, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant10 : Delivery v14_rule v14_q10 :=
  deliver (by decide) (by decide) v14_cut10 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut11 : Cover (Oct86.Check (ask v14_base 3 37 1 1) 7566 7566) 2703 2401 [2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant11 : Delivery v14_rule v14_q11 :=
  deliver (by decide) (by decide) v14_cut11 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v14_cut12 : Cover (Oct86.Check (ask v14_base 3 3 3 1) 7566 7566) 2703 2401 [2523, 2703] := Oct86.cover (by decide +kernel)
private theorem v14_grant12 : Delivery v14_rule v14_q12 :=
  deliver (by decide) (by decide) v14_cut12 v14_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v14_registered : Registered v14_rule := by
  refine ⟨v14_tree,v14_ok,?_⟩
  simp only [v14_tree,all,v14_grant0,v14_grant1,v14_grant2,v14_grant3,v14_grant4,v14_grant5,v14_grant6,v14_grant7,v14_grant8,v14_grant9,v14_grant10,v14_grant11,v14_grant12,and_true]

end
end Aux114
