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
def v5_rule : Rule := ⟨⟨3300,73,20⟩,21,⟨0,2239,492,65270⟩,⟨718,998,220,35000⟩,37,1808440⟩
private def v5_q0 : Ticket := ⟨1,1,304,32⟩
private def v5_q1 : Ticket := ⟨2,1,268,30⟩
private def v5_q2 : Ticket := ⟨3,1,232,28⟩
private def v5_q3 : Ticket := ⟨4,1,195,26⟩
private def v5_q4 : Ticket := ⟨5,1,159,22⟩
private def v5_q5 : Ticket := ⟨6,1,123,18⟩
private def v5_q6 : Ticket := ⟨7,1,87,13⟩
private def v5_q7 : Ticket := ⟨8,1,50,12⟩
private def v5_q8 : Ticket := ⟨9,1,14,13⟩
private def v5_q9 : Ticket := ⟨10,1,1,16⟩
private def v5_q10 : Ticket := ⟨14,1,107,30⟩
private def v5_q11 : Ticket := ⟨15,1,68,30⟩
private def v5_q12 : Ticket := ⟨16,1,28,31⟩
private def v5_q13 : Ticket := ⟨17,1,1,31⟩
private def v5_q14 : Ticket := ⟨2,2,138,20⟩
private def v5_q15 : Ticket := ⟨3,2,101,15⟩
private def v5_q16 : Ticket := ⟨4,2,65,13⟩
private def v5_q17 : Ticket := ⟨5,2,29,12⟩
private def v5_q18 : Ticket := ⟨6,2,1,12⟩
private def v5_q19 : Ticket := ⟨7,2,41,17⟩
private def v5_q20 : Ticket := ⟨8,2,2,17⟩
private def v5_q21 : Ticket := ⟨9,2,1,19⟩
private def v5_q22 : Ticket := ⟨3,3,1,21⟩
private def v5_q23 : Ticket := ⟨12,3,153,34⟩
private def v5_q24 : Ticket := ⟨13,3,114,34⟩
private def v5_q25 : Ticket := ⟨14,3,74,34⟩
private def v5_q26 : Ticket := ⟨15,3,34,34⟩
private def v5_q27 : Ticket := ⟨16,3,1,34⟩
private def v5_q28 : Ticket := ⟨9,4,130,35⟩
private def v5_q29 : Ticket := ⟨10,4,90,35⟩
private def v5_q30 : Ticket := ⟨11,4,51,35⟩
private def v5_q31 : Ticket := ⟨12,4,11,34⟩
private def v5_q32 : Ticket := ⟨13,4,1,35⟩
private def v5_q33 : Ticket := ⟨1,1,516,37⟩
private def v5_q34 : Ticket := ⟨18,1,278,37⟩
private def v5_q35 : Ticket := ⟨5,5,146,37⟩
private def v5_q36 : Ticket := ⟨6,5,106,37⟩
private def v5_q37 : Ticket := ⟨7,5,67,37⟩
private def v5_q38 : Ticket := ⟨8,5,1,36⟩
private def v5_q39 : Ticket := ⟨24,1,1,37⟩
private def v5_q40 : Ticket := ⟨6,6,1,37⟩
private def v5_tree : Tree := (.splitY 3 (.splitY 1 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 1 (.splitZ 303 .dead (.splitZ 1424 (.pay v5_q0) (.pay v5_q33))) (.splitX 2 (.splitZ 267 .dead (.splitZ 1284 (.pay v5_q1) (.pay v5_q33))) (.splitZ 231 .dead (.splitZ 1144 (.pay v5_q2) (.pay v5_q33))))) (.splitX 4 (.splitZ 194 .dead (.splitZ 1004 (.pay v5_q3) (.pay v5_q33))) (.splitX 5 (.splitZ 158 .dead (.splitZ 764 (.pay v5_q4) (.pay v5_q33))) (.splitZ 122 .dead (.splitZ 523 (.pay v5_q5) (.pay v5_q33)))))) (.splitX 9 (.splitX 7 (.splitZ 86 .dead (.splitZ 233 (.pay v5_q6) (.splitZ 986 (.pay v5_q2) (.pay v5_q33)))) (.splitX 8 (.splitZ 49 .dead (.splitZ 143 (.pay v5_q7) (.splitZ 444 (.pay v5_q5) (.splitZ 1147 (.pay v5_q0) (.pay v5_q33))))) (.splitZ 13 .dead (.splitZ 154 (.pay v5_q8) (.splitZ 405 (.pay v5_q5) (.splitZ 1108 (.pay v5_q0) (.pay v5_q33))))))) (.splitX 10 (.splitZ 265 (.pay v5_q9) (.splitZ 867 (.pay v5_q2) (.pay v5_q33))) (.splitX 11 (.splitZ 225 (.pay v5_q9) (.splitZ 727 (.pay v5_q3) (.pay v5_q33))) (.splitZ 186 (.pay v5_q9) (.splitZ 487 (.pay v5_q4) (.splitZ 989 (.pay v5_q0) (.pay v5_q33)))))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 146 (.pay v5_q9) (.splitZ 246 (.pay v5_q5) (.splitZ 748 (.pay v5_q2) (.pay v5_q33)))) (.splitX 14 (.splitZ 106 (.pay v5_q9) (.splitZ 809 (.pay v5_q10) (.pay v5_q33))) (.splitZ 67 (.pay v5_q9) (.splitZ 770 (.pay v5_q11) (.pay v5_q33))))) (.splitX 16 (.splitZ 27 (.pay v5_q9) (.splitZ 780 (.pay v5_q12) (.pay v5_q33))) (.splitX 17 (.splitZ 741 (.pay v5_q13) (.pay v5_q33)) (.splitZ 701 (.pay v5_q13) (.pay v5_q33))))) (.splitX 21 (.splitX 19 (.splitZ 662 (.pay v5_q13) (.pay v5_q33)) (.splitX 20 (.splitZ 622 (.pay v5_q13) (.pay v5_q33)) (.splitZ 582 (.pay v5_q13) (.pay v5_q33)))) (.splitX 22 (.splitZ 543 (.pay v5_q13) (.pay v5_q33)) (.splitX 23 (.splitZ 503 (.pay v5_q13) (.pay v5_q34)) (.pay v5_q39)))))) (.splitX 1 .dead (.splitY 2 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 2 (.splitZ 137 .dead (.splitZ 640 (.pay v5_q14) (.pay v5_q33))) (.splitZ 100 .dead (.splitZ 349 (.pay v5_q15) (.splitZ 1203 (.pay v5_q0) (.pay v5_q33))))) (.splitX 4 (.splitZ 64 .dead (.splitZ 209 (.pay v5_q16) (.splitZ 862 (.pay v5_q3) (.pay v5_q33)))) (.splitX 5 (.splitZ 28 .dead (.splitZ 120 (.pay v5_q17) (.splitZ 270 (.pay v5_q15) (.splitZ 1023 (.pay v5_q1) (.pay v5_q33))))) (.splitZ 80 (.pay v5_q18) (.splitZ 130 (.pay v5_q16) (.splitZ 381 (.pay v5_q5) (.splitZ 1084 (.pay v5_q0) (.pay v5_q33)))))))) (.splitX 9 (.splitX 7 (.splitZ 40 (.pay v5_q18) (.splitZ 291 (.pay v5_q19) (.splitZ 944 (.pay v5_q1) (.pay v5_q33)))) (.splitX 8 (.splitZ 1 (.pay v5_q18) (.splitZ 252 (.pay v5_q20) (.splitZ 804 (.pay v5_q2) (.pay v5_q33)))) (.splitZ 313 (.pay v5_q21) (.splitZ 965 (.pay v5_q0) (.pay v5_q33))))) (.splitX 10 (.splitZ 273 (.pay v5_q21) (.splitZ 825 (.pay v5_q1) (.pay v5_q33))) (.splitX 11 (.splitZ 234 (.pay v5_q21) (.splitZ 685 (.pay v5_q2) (.pay v5_q33))) (.splitZ 194 (.pay v5_q21) (.splitZ 545 (.pay v5_q3) (.pay v5_q33))))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 154 (.pay v5_q21) (.splitZ 205 (.pay v5_q14) (.splitZ 506 (.pay v5_q3) (.splitZ 807 (.pay v5_q0) (.pay v5_q33))))) (.splitX 14 (.splitZ 115 (.pay v5_q21) (.splitZ 667 (.pay v5_q10) (.pay v5_q33))) (.splitZ 75 (.pay v5_q21) (.splitZ 627 (.pay v5_q11) (.pay v5_q33))))) (.splitX 16 (.splitZ 36 (.pay v5_q21) (.splitZ 638 (.pay v5_q12) (.pay v5_q33))) (.splitX 17 (.splitZ 598 (.pay v5_q13) (.pay v5_q33)) (.splitZ 559 (.pay v5_q13) (.pay v5_q33))))) (.splitX 21 (.splitX 19 (.splitZ 519 (.pay v5_q13) (.pay v5_q33)) (.splitX 20 (.splitZ 480 (.pay v5_q13) (.pay v5_q34)) (.splitZ 440 (.pay v5_q13) (.pay v5_q34)))) (.splitX 22 (.splitZ 401 (.pay v5_q13) (.pay v5_q34)) (.splitX 23 (.splitZ 361 (.pay v5_q13) (.pay v5_q34)) (.pay v5_q39)))))) (.splitX 2 .dead (.splitX 13 (.splitX 7 (.splitX 4 (.splitX 3 (.splitZ 508 (.pay v5_q22) (.splitZ 1061 (.pay v5_q0) (.pay v5_q33))) (.splitZ 469 (.pay v5_q22) (.splitZ 1021 (.pay v5_q0) (.pay v5_q33)))) (.splitX 5 (.splitZ 429 (.pay v5_q22) (.splitZ 982 (.pay v5_q0) (.pay v5_q33))) (.splitX 6 (.splitZ 390 (.pay v5_q22) (.splitZ 942 (.pay v5_q0) (.pay v5_q33))) (.splitZ 350 (.pay v5_q22) (.splitZ 902 (.pay v5_q0) (.pay v5_q33)))))) (.splitX 10 (.splitX 8 (.splitZ 310 (.pay v5_q22) (.splitZ 863 (.pay v5_q0) (.pay v5_q33))) (.splitX 9 (.splitZ 271 (.pay v5_q22) (.splitZ 723 (.pay v5_q1) (.pay v5_q33))) (.splitZ 231 (.pay v5_q22) (.splitZ 583 (.pay v5_q2) (.pay v5_q33))))) (.splitX 11 (.splitZ 192 (.pay v5_q22) (.splitZ 242 (.pay v5_q4) (.splitZ 543 (.pay v5_q2) (.pay v5_q33)))) (.splitX 12 (.splitZ 152 (.pay v5_q22) (.splitZ 805 (.pay v5_q23) (.pay v5_q33))) (.splitZ 113 (.pay v5_q22) (.splitZ 765 (.pay v5_q24) (.pay v5_q33))))))) (.splitX 18 (.splitX 15 (.splitX 14 (.splitZ 73 (.pay v5_q22) (.splitZ 726 (.pay v5_q25) (.pay v5_q33))) (.splitZ 33 (.pay v5_q22) (.splitZ 686 (.pay v5_q26) (.pay v5_q33)))) (.splitX 16 (.splitZ 646 (.pay v5_q27) (.pay v5_q33)) (.splitX 17 (.splitZ 607 (.pay v5_q27) (.pay v5_q33)) (.splitZ 567 (.pay v5_q27) (.pay v5_q33))))) (.splitX 21 (.splitX 19 (.splitZ 528 (.pay v5_q27) (.pay v5_q33)) (.splitX 20 (.splitZ 488 (.pay v5_q27) (.pay v5_q34)) (.splitZ 449 (.pay v5_q27) (.pay v5_q34)))) (.splitX 22 (.splitZ 409 (.pay v5_q27) (.pay v5_q34)) (.splitX 23 (.splitZ 369 (.pay v5_q27) (.pay v5_q34)) (.pay v5_q39)))))))))) (.splitX 3 .dead (.splitY 4 (.splitX 13 (.splitX 8 (.splitX 5 (.splitX 4 (.splitZ 327 (.pay v5_q22) (.splitZ 879 (.pay v5_q0) (.pay v5_q33))) (.splitZ 287 (.pay v5_q22) (.splitZ 739 (.pay v5_q1) (.pay v5_q33)))) (.splitX 6 (.splitZ 247 (.pay v5_q22) (.splitZ 599 (.pay v5_q2) (.pay v5_q33))) (.splitX 7 (.splitZ 208 (.pay v5_q22) (.splitZ 459 (.pay v5_q3) (.splitZ 760 (.pay v5_q0) (.pay v5_q33)))) (.splitZ 168 (.pay v5_q22) (.splitZ 218 (.pay v5_q4) (.splitZ 419 (.pay v5_q3) (.splitZ 721 (.pay v5_q0) (.pay v5_q33)))))))) (.splitX 10 (.splitX 9 (.splitZ 129 (.pay v5_q22) (.splitZ 832 (.pay v5_q28) (.pay v5_q33))) (.splitZ 89 (.pay v5_q22) (.splitZ 792 (.pay v5_q29) (.pay v5_q33)))) (.splitX 11 (.splitZ 50 (.pay v5_q22) (.splitZ 752 (.pay v5_q30) (.pay v5_q33))) (.splitX 12 (.splitZ 10 (.pay v5_q22) (.splitZ 663 (.pay v5_q31) (.pay v5_q33))) (.splitZ 673 (.pay v5_q32) (.pay v5_q33)))))) (.splitX 18 (.splitX 15 (.splitX 14 (.splitZ 634 (.pay v5_q32) (.pay v5_q33)) (.splitZ 594 (.pay v5_q32) (.pay v5_q33))) (.splitX 16 (.splitZ 554 (.pay v5_q32) (.pay v5_q33)) (.splitX 17 (.splitZ 515 (.pay v5_q32) (.pay v5_q33)) (.splitZ 475 (.pay v5_q32) (.pay v5_q34))))) (.splitX 21 (.splitX 19 (.splitZ 436 (.pay v5_q32) (.pay v5_q34)) (.splitX 20 (.splitZ 396 (.pay v5_q32) (.pay v5_q34)) (.splitZ 357 (.pay v5_q32) (.pay v5_q34)))) (.splitX 22 (.splitZ 317 (.pay v5_q32) (.pay v5_q34)) (.splitX 23 (.splitZ 277 (.pay v5_q32) (.pay v5_q34)) (.pay v5_q39)))))) (.splitX 4 .dead (.splitY 5 (.splitX 14 (.splitX 9 (.splitX 6 (.splitX 5 (.splitZ 145 (.pay v5_q22) (.pay v5_q35)) (.splitZ 105 (.pay v5_q22) (.pay v5_q36))) (.splitX 7 (.splitZ 66 (.pay v5_q22) (.pay v5_q37)) (.splitX 8 (.splitZ 779 (.pay v5_q38) (.pay v5_q33)) (.splitZ 740 (.pay v5_q38) (.pay v5_q33))))) (.splitX 11 (.splitX 10 (.splitZ 700 (.pay v5_q38) (.pay v5_q33)) (.splitZ 660 (.pay v5_q38) (.pay v5_q33))) (.splitX 12 (.splitZ 621 (.pay v5_q38) (.pay v5_q33)) (.splitX 13 (.splitZ 581 (.pay v5_q38) (.pay v5_q33)) (.splitZ 542 (.pay v5_q38) (.pay v5_q33)))))) (.splitX 19 (.splitX 16 (.splitX 15 (.splitZ 502 (.pay v5_q38) (.pay v5_q35)) (.splitZ 462 (.pay v5_q38) (.pay v5_q35))) (.splitX 17 (.splitZ 423 (.pay v5_q38) (.pay v5_q35)) (.splitX 18 (.splitZ 383 (.pay v5_q38) (.pay v5_q34)) (.splitZ 344 (.pay v5_q38) (.pay v5_q34))))) (.splitX 21 (.splitX 20 (.splitZ 304 (.pay v5_q38) (.pay v5_q34)) (.splitZ 265 (.pay v5_q38) (.pay v5_q35))) (.splitX 22 (.splitZ 225 (.pay v5_q38) (.pay v5_q35)) (.splitX 23 (.splitZ 185 (.pay v5_q38) (.pay v5_q35)) (.pay v5_q39)))))) (.splitX 5 .dead (.pay v5_q40)))))))
private theorem v5_ok : test v5_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v5_tree=true := by decide +kernel
private abbrev v5_base : P1_7.Bank := ⟨⟨718,998,220,35000⟩,11315113099264,27794611337⟩
private theorem v5_good : P3_7_1.BankOK v5_base :=
  bank_ok_fast 718 998 220 35000 11315113099264 27794611337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v5_cut0 : Cover (Oct86.Check (ask v5_base 31 1 1 304) 5197 28000) 2703 2401 [2411, 2460, 2679, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant0 : Delivery v5_rule v5_q0 :=
  deliver (by decide) (by decide) v5_cut0 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut1 : Cover (Oct86.Check (ask v5_base 29 2 1 268) 5197 28000) 2703 2401 [2424, 2531, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant1 : Delivery v5_rule v5_q1 :=
  deliver (by decide) (by decide) v5_cut1 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut2 : Cover (Oct86.Check (ask v5_base 27 3 1 232) 4702 28000) 2703 2401 [2425, 2537, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant2 : Delivery v5_rule v5_q2 :=
  deliver (by decide) (by decide) v5_cut2 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut3 : Cover (Oct86.Check (ask v5_base 25 4 1 195) 4702 28000) 2703 2401 [2406, 2433, 2553, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant3 : Delivery v5_rule v5_q3 :=
  deliver (by decide) (by decide) v5_cut3 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut4 : Cover (Oct86.Check (ask v5_base 21 5 1 159) 3959 28000) 2703 2401 [2439, 2616, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant4 : Delivery v5_rule v5_q4 :=
  deliver (by decide) (by decide) v5_cut4 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut5 : Cover (Oct86.Check (ask v5_base 17 6 1 123) 3959 28000) 2703 2401 [2437, 2604, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant5 : Delivery v5_rule v5_q5 :=
  deliver (by decide) (by decide) v5_cut5 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut6 : Cover (Oct86.Check (ask v5_base 12 7 1 87) 3959 28000) 2703 2401 [2411, 2460, 2679, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant6 : Delivery v5_rule v5_q6 :=
  deliver (by decide) (by decide) v5_cut6 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut7 : Cover (Oct86.Check (ask v5_base 11 8 1 50) 24749 24749) 2703 2401 [2401, 2406, 2428, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant7 : Delivery v5_rule v5_q7 :=
  deliver (by decide) (by decide) v5_cut7 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut8 : Cover (Oct86.Check (ask v5_base 12 9 1 14) 24749 24749) 2703 2401 [2420, 2510, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant8 : Delivery v5_rule v5_q8 :=
  deliver (by decide) (by decide) v5_cut8 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut9 : Cover (Oct86.Check (ask v5_base 15 10 1 1) 24749 24749) 2703 2401 [2419, 2504, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant9 : Delivery v5_rule v5_q9 :=
  deliver (by decide) (by decide) v5_cut9 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut10 : Cover (Oct86.Check (ask v5_base 29 14 1 107) 24749 24749) 2703 2401 [2402, 2411, 2451, 2629, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant10 : Delivery v5_rule v5_q10 :=
  deliver (by decide) (by decide) v5_cut10 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut11 : Cover (Oct86.Check (ask v5_base 29 15 1 68) 24749 24749) 2703 2401 [2421, 2515, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant11 : Delivery v5_rule v5_q11 :=
  deliver (by decide) (by decide) v5_cut11 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut12 : Cover (Oct86.Check (ask v5_base 30 16 1 28) 24749 24749) 2703 2401 [2402, 2411, 2451, 2629, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant12 : Delivery v5_rule v5_q12 :=
  deliver (by decide) (by decide) v5_cut12 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut13 : Cover (Oct86.Check (ask v5_base 30 17 1 1) 24749 24749) 2703 2401 [2434, 2587, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant13 : Delivery v5_rule v5_q13 :=
  deliver (by decide) (by decide) v5_cut13 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut14 : Cover (Oct86.Check (ask v5_base 19 2 2 138) 3959 28000) 2703 2401 [2434, 2587, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant14 : Delivery v5_rule v5_q14 :=
  deliver (by decide) (by decide) v5_cut14 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut15 : Cover (Oct86.Check (ask v5_base 14 3 2 101) 3959 28000) 2703 2401 [2438, 2610, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant15 : Delivery v5_rule v5_q15 :=
  deliver (by decide) (by decide) v5_cut15 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut16 : Cover (Oct86.Check (ask v5_base 12 4 2 65) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant16 : Delivery v5_rule v5_q16 :=
  deliver (by decide) (by decide) v5_cut16 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut17 : Cover (Oct86.Check (ask v5_base 11 5 2 29) 24749 24749) 2703 2401 [2427, 2549, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant17 : Delivery v5_rule v5_q17 :=
  deliver (by decide) (by decide) v5_cut17 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut18 : Cover (Oct86.Check (ask v5_base 11 6 2 1) 24749 24749) 2703 2401 [2436, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant18 : Delivery v5_rule v5_q18 :=
  deliver (by decide) (by decide) v5_cut18 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut19 : Cover (Oct86.Check (ask v5_base 16 7 2 41) 24749 24749) 2703 2401 [2425, 2537, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant19 : Delivery v5_rule v5_q19 :=
  deliver (by decide) (by decide) v5_cut19 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut20 : Cover (Oct86.Check (ask v5_base 16 8 2 2) 24749 24749) 2703 2401 [2421, 2515, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant20 : Delivery v5_rule v5_q20 :=
  deliver (by decide) (by decide) v5_cut20 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut21 : Cover (Oct86.Check (ask v5_base 18 9 2 1) 24749 24749) 2703 2401 [2430, 2565, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant21 : Delivery v5_rule v5_q21 :=
  deliver (by decide) (by decide) v5_cut21 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut22 : Cover (Oct86.Check (ask v5_base 20 3 3 1) 24749 24749) 2703 2401 [2415, 2482, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant22 : Delivery v5_rule v5_q22 :=
  deliver (by decide) (by decide) v5_cut22 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut23 : Cover (Oct86.Check (ask v5_base 33 12 3 153) 24749 24749) 2703 2401 [2405, 2428, 2530, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant23 : Delivery v5_rule v5_q23 :=
  deliver (by decide) (by decide) v5_cut23 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut24 : Cover (Oct86.Check (ask v5_base 33 13 3 114) 24749 24749) 2703 2401 [2403, 2416, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant24 : Delivery v5_rule v5_q24 :=
  deliver (by decide) (by decide) v5_cut24 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut25 : Cover (Oct86.Check (ask v5_base 33 14 3 74) 24749 24749) 2703 2401 [2403, 2416, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant25 : Delivery v5_rule v5_q25 :=
  deliver (by decide) (by decide) v5_cut25 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut26 : Cover (Oct86.Check (ask v5_base 33 15 3 34) 24749 24749) 2703 2401 [2408, 2443, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant26 : Delivery v5_rule v5_q26 :=
  deliver (by decide) (by decide) v5_cut26 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut27 : Cover (Oct86.Check (ask v5_base 33 16 3 1) 24749 24749) 2703 2401 [2420, 2510, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant27 : Delivery v5_rule v5_q27 :=
  deliver (by decide) (by decide) v5_cut27 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut28 : Cover (Oct86.Check (ask v5_base 34 9 4 130) 24749 24749) 2703 2401 [2419, 2504, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant28 : Delivery v5_rule v5_q28 :=
  deliver (by decide) (by decide) v5_cut28 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut29 : Cover (Oct86.Check (ask v5_base 34 10 4 90) 24749 24749) 2703 2401 [2410, 2454, 2651, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant29 : Delivery v5_rule v5_q29 :=
  deliver (by decide) (by decide) v5_cut29 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut30 : Cover (Oct86.Check (ask v5_base 34 11 4 51) 24749 24749) 2703 2401 [2403, 2417, 2479, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant30 : Delivery v5_rule v5_q30 :=
  deliver (by decide) (by decide) v5_cut30 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut31 : Cover (Oct86.Check (ask v5_base 33 12 4 11) 24749 24749) 2703 2401 [2437, 2604, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant31 : Delivery v5_rule v5_q31 :=
  deliver (by decide) (by decide) v5_cut31 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut32 : Cover (Oct86.Check (ask v5_base 34 13 4 1) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant32 : Delivery v5_rule v5_q32 :=
  deliver (by decide) (by decide) v5_cut32 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut33 : Cover (Oct86.Check (ask v5_base 36 1 1 516) 7424 28000) 2703 2401 [2480, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant33 : Delivery v5_rule v5_q33 :=
  deliver (by decide) (by decide) v5_cut33 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut34 : Cover (Oct86.Check (ask v5_base 36 18 1 278) 24749 24749) 2703 2401 [2439, 2615, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant34 : Delivery v5_rule v5_q34 :=
  deliver (by decide) (by decide) v5_cut34 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut35 : Cover (Oct86.Check (ask v5_base 36 5 5 146) 24749 24749) 2703 2401 [2423, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant35 : Delivery v5_rule v5_q35 :=
  deliver (by decide) (by decide) v5_cut35 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut36 : Cover (Oct86.Check (ask v5_base 36 6 5 106) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant36 : Delivery v5_rule v5_q36 :=
  deliver (by decide) (by decide) v5_cut36 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut37 : Cover (Oct86.Check (ask v5_base 36 7 5 67) 24749 24749) 2703 2401 [2405, 2428, 2530, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant37 : Delivery v5_rule v5_q37 :=
  deliver (by decide) (by decide) v5_cut37 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut38 : Cover (Oct86.Check (ask v5_base 35 8 5 1) 24749 24749) 2703 2401 [2423, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant38 : Delivery v5_rule v5_q38 :=
  deliver (by decide) (by decide) v5_cut38 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut39 : Cover (Oct86.Check (ask v5_base 36 24 1 1) 24749 24749) 2703 2401 [2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant39 : Delivery v5_rule v5_q39 :=
  deliver (by decide) (by decide) v5_cut39 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v5_cut40 : Cover (Oct86.Check (ask v5_base 36 6 6 1) 24749 24749) 2703 2401 [2481, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v5_grant40 : Delivery v5_rule v5_q40 :=
  deliver (by decide) (by decide) v5_cut40 v5_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v5_registered : Registered v5_rule := by
  refine ⟨v5_tree,v5_ok,?_⟩
  simp only [v5_tree,all,v5_grant0,v5_grant1,v5_grant2,v5_grant3,v5_grant4,v5_grant5,v5_grant6,v5_grant7,v5_grant8,v5_grant9,v5_grant10,v5_grant11,v5_grant12,v5_grant13,v5_grant14,v5_grant15,v5_grant16,v5_grant17,v5_grant18,v5_grant19,v5_grant20,v5_grant21,v5_grant22,v5_grant23,v5_grant24,v5_grant25,v5_grant26,v5_grant27,v5_grant28,v5_grant29,v5_grant30,v5_grant31,v5_grant32,v5_grant33,v5_grant34,v5_grant35,v5_grant36,v5_grant37,v5_grant38,v5_grant39,v5_grant40,and_true]

end
end Aux114
