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
def v7_rule : Rule := ⟨⟨2400,73,20⟩,21,⟨0,2239,492,65270⟩,⟨718,998,220,35000⟩,38,1585980⟩
private def v7_q0 : Ticket := ⟨1,1,271,30⟩
private def v7_q1 : Ticket := ⟨2,1,241,29⟩
private def v7_q2 : Ticket := ⟨3,1,210,26⟩
private def v7_q3 : Ticket := ⟨4,1,179,24⟩
private def v7_q4 : Ticket := ⟨5,1,148,21⟩
private def v7_q5 : Ticket := ⟨6,1,117,17⟩
private def v7_q6 : Ticket := ⟨7,1,87,13⟩
private def v7_q7 : Ticket := ⟨8,1,56,12⟩
private def v7_q8 : Ticket := ⟨9,1,25,14⟩
private def v7_q9 : Ticket := ⟨10,1,1,16⟩
private def v7_q10 : Ticket := ⟨14,1,105,29⟩
private def v7_q11 : Ticket := ⟨15,1,71,30⟩
private def v7_q12 : Ticket := ⟨16,1,37,31⟩
private def v7_q13 : Ticket := ⟨17,1,3,31⟩
private def v7_q14 : Ticket := ⟨18,1,1,33⟩
private def v7_q15 : Ticket := ⟨2,2,130,19⟩
private def v7_q16 : Ticket := ⟨3,2,99,15⟩
private def v7_q17 : Ticket := ⟨4,2,68,13⟩
private def v7_q18 : Ticket := ⟨5,2,37,13⟩
private def v7_q19 : Ticket := ⟨6,2,6,13⟩
private def v7_q20 : Ticket := ⟨7,2,1,15⟩
private def v7_q21 : Ticket := ⟨9,2,109,24⟩
private def v7_q22 : Ticket := ⟨11,2,84,27⟩
private def v7_q23 : Ticket := ⟨12,2,50,27⟩
private def v7_q24 : Ticket := ⟨13,2,16,28⟩
private def v7_q25 : Ticket := ⟨14,2,1,29⟩
private def v7_q26 : Ticket := ⟨3,3,1,21⟩
private def v7_q27 : Ticket := ⟨14,1,418,38⟩
private def v7_q28 : Ticket := ⟨1,1,510,38⟩
private def v7_q29 : Ticket := ⟨8,4,161,35⟩
private def v7_q30 : Ticket := ⟨10,4,93,35⟩
private def v7_q31 : Ticket := ⟨11,4,59,35⟩
private def v7_q32 : Ticket := ⟨12,4,25,35⟩
private def v7_q33 : Ticket := ⟨13,4,1,35⟩
private def v7_q34 : Ticket := ⟨5,5,107,37⟩
private def v7_q35 : Ticket := ⟨7,5,73,37⟩
private def v7_q36 : Ticket := ⟨8,5,39,37⟩
private def v7_q37 : Ticket := ⟨9,5,4,36⟩
private def v7_q38 : Ticket := ⟨10,5,1,37⟩
private def v7_q39 : Ticket := ⟨18,4,266,38⟩
private def v7_q40 : Ticket := ⟨20,1,198,38⟩
private def v7_q41 : Ticket := ⟨25,1,1,38⟩
private def v7_q42 : Ticket := ⟨6,6,1,38⟩
private def v7_tree : Tree := (.splitY 3 (.splitY 1 (.splitX 12 (.splitX 6 (.splitX 3 (.splitX 1 (.splitZ 270 .dead (.splitZ 1164 (.pay v7_q0) (.pay v7_q28))) (.splitX 2 (.splitZ 240 .dead (.splitZ 1085 (.pay v7_q1) (.pay v7_q28))) (.splitZ 209 .dead (.splitZ 919 (.pay v7_q2) (.pay v7_q28))))) (.splitX 4 (.splitZ 178 .dead (.splitZ 797 (.pay v7_q3) (.pay v7_q28))) (.splitX 5 (.splitZ 147 .dead (.splitZ 631 (.pay v7_q4) (.pay v7_q28))) (.splitZ 116 .dead (.splitZ 421 (.pay v7_q5) (.splitZ 993 (.pay v7_q0) (.pay v7_q28))))))) (.splitX 9 (.splitX 7 (.splitZ 86 .dead (.splitZ 210 (.pay v7_q6) (.splitZ 783 (.pay v7_q2) (.pay v7_q28)))) (.splitX 8 (.splitZ 55 .dead (.splitZ 132 (.pay v7_q7) (.splitZ 353 (.pay v7_q5) (.splitZ 925 (.pay v7_q0) (.pay v7_q28))))) (.splitZ 24 .dead (.splitZ 186 (.pay v7_q8) (.splitZ 627 (.pay v7_q3) (.pay v7_q28)))))) (.splitX 10 (.splitZ 240 (.pay v7_q9) (.splitZ 813 (.pay v7_q1) (.pay v7_q28))) (.splitX 11 (.splitZ 206 (.pay v7_q9) (.splitZ 558 (.pay v7_q3) (.pay v7_q28))) (.splitZ 172 (.pay v7_q9) (.splitZ 392 (.pay v7_q4) (.splitZ 789 (.pay v7_q0) (.pay v7_q28)))))))) (.splitX 18 (.splitX 15 (.splitX 13 (.splitZ 138 (.pay v7_q9) (.splitZ 182 (.pay v7_q5) (.splitZ 490 (.pay v7_q3) (.splitZ 754 (.pay v7_q0) (.pay v7_q28))))) (.splitX 14 (.splitZ 104 (.pay v7_q9) (.splitZ 676 (.pay v7_q10) (.pay v7_q27))) (.splitZ 70 (.pay v7_q9) (.splitZ 686 (.pay v7_q11) (.pay v7_q27))))) (.splitX 16 (.splitZ 36 (.pay v7_q9) (.splitZ 696 (.pay v7_q12) (.pay v7_q27))) (.splitX 17 (.splitZ 2 (.pay v7_q9) (.splitZ 662 (.pay v7_q13) (.pay v7_q27))) (.splitZ 716 (.pay v7_q14) (.pay v7_q27))))) (.splitX 21 (.splitX 19 (.splitZ 682 (.pay v7_q14) (.pay v7_q27)) (.splitX 20 (.splitZ 648 (.pay v7_q14) (.pay v7_q27)) (.splitZ 614 (.pay v7_q14) (.pay v7_q27)))) (.splitX 23 (.splitX 22 (.splitZ 580 (.pay v7_q14) (.pay v7_q27)) (.splitZ 546 (.pay v7_q14) (.pay v7_q27))) (.splitX 24 (.splitZ 512 (.pay v7_q14) (.pay v7_q27)) (.pay v7_q41)))))) (.splitX 1 .dead (.splitY 2 (.splitX 13 (.splitX 7 (.splitX 4 (.splitX 2 (.splitZ 129 .dead (.splitZ 522 (.pay v7_q15) (.pay v7_q28))) (.splitX 3 (.splitZ 98 .dead (.splitZ 312 (.pay v7_q16) (.splitZ 973 (.pay v7_q0) (.pay v7_q28)))) (.splitZ 67 .dead (.splitZ 190 (.pay v7_q17) (.splitZ 674 (.pay v7_q3) (.pay v7_q28)))))) (.splitX 5 (.splitZ 36 .dead (.splitZ 156 (.pay v7_q18) (.splitZ 508 (.pay v7_q4) (.splitZ 904 (.pay v7_q0) (.pay v7_q28))))) (.splitX 6 (.splitZ 5 .dead (.splitZ 122 (.pay v7_q19) (.splitZ 298 (.pay v7_q5) (.splitZ 870 (.pay v7_q0) (.pay v7_q28))))) (.splitZ 176 (.pay v7_q20) (.splitZ 440 (.pay v7_q4) (.splitZ 836 (.pay v7_q0) (.pay v7_q28))))))) (.splitX 10 (.splitX 8 (.splitZ 142 (.pay v7_q20) (.splitZ 318 (.pay v7_q15) (.splitZ 802 (.pay v7_q0) (.pay v7_q28)))) (.splitX 9 (.splitZ 108 (.pay v7_q20) (.splitZ 504 (.pay v7_q21) (.splitZ 768 (.pay v7_q0) (.pay v7_q28)))) (.splitZ 118 (.pay v7_q9) (.splitZ 470 (.pay v7_q21) (.splitZ 734 (.pay v7_q0) (.pay v7_q28)))))) (.splitX 11 (.splitZ 83 (.pay v7_q9) (.splitZ 568 (.pay v7_q22) (.pay v7_q28))) (.splitX 12 (.splitZ 49 (.pay v7_q9) (.splitZ 534 (.pay v7_q23) (.pay v7_q28))) (.splitZ 15 (.pay v7_q9) (.splitZ 544 (.pay v7_q24) (.pay v7_q28))))))) (.splitX 19 (.splitX 16 (.splitX 14 (.splitZ 554 (.pay v7_q25) (.pay v7_q27)) (.splitX 15 (.splitZ 519 (.pay v7_q25) (.pay v7_q27)) (.splitZ 485 (.pay v7_q25) (.pay v7_q27)))) (.splitX 17 (.splitZ 451 (.pay v7_q25) (.pay v7_q27)) (.splitX 18 (.splitZ 593 (.pay v7_q14) (.pay v7_q27)) (.splitZ 559 (.pay v7_q14) (.pay v7_q27))))) (.splitX 22 (.splitX 20 (.splitZ 525 (.pay v7_q14) (.pay v7_q27)) (.splitX 21 (.splitZ 491 (.pay v7_q14) (.pay v7_q27)) (.splitZ 457 (.pay v7_q14) (.pay v7_q27)))) (.splitX 23 (.splitZ 423 (.pay v7_q14) (.pay v7_q27)) (.splitX 24 (.splitZ 389 (.pay v7_q14) (.pay v7_q40)) (.pay v7_q41)))))) (.splitX 2 .dead (.splitX 13 (.splitX 7 (.splitX 4 (.splitX 3 (.splitZ 454 (.pay v7_q26) (.splitZ 850 (.pay v7_q0) (.pay v7_q28))) (.splitZ 419 (.pay v7_q26) (.splitZ 816 (.pay v7_q0) (.pay v7_q28)))) (.splitX 5 (.splitZ 385 (.pay v7_q26) (.splitZ 782 (.pay v7_q0) (.pay v7_q28))) (.splitX 6 (.splitZ 351 (.pay v7_q26) (.splitZ 748 (.pay v7_q0) (.pay v7_q28))) (.splitZ 317 (.pay v7_q26) (.splitZ 713 (.pay v7_q0) (.pay v7_q28)))))) (.splitX 10 (.splitX 8 (.splitZ 283 (.pay v7_q26) (.splitZ 679 (.pay v7_q0) (.pay v7_q28))) (.splitX 9 (.splitZ 249 (.pay v7_q26) (.splitZ 601 (.pay v7_q1) (.pay v7_q28))) (.splitZ 215 (.pay v7_q26) (.splitZ 435 (.pay v7_q2) (.splitZ 611 (.pay v7_q0) (.pay v7_q28)))))) (.splitX 11 (.splitZ 181 (.pay v7_q26) (.splitZ 445 (.pay v7_q22) (.splitZ 577 (.pay v7_q0) (.pay v7_q28)))) (.splitX 12 (.splitZ 147 (.pay v7_q26) (.splitZ 411 (.pay v7_q22) (.splitZ 543 (.pay v7_q0) (.pay v7_q28)))) (.splitZ 113 (.pay v7_q26) (.splitZ 421 (.pay v7_q24) (.splitZ 509 (.pay v7_q0) (.pay v7_q28)))))))) (.splitX 19 (.splitX 16 (.splitX 14 (.splitZ 431 (.pay v7_q25) (.pay v7_q27)) (.splitX 15 (.splitZ 397 (.pay v7_q25) (.splitZ 441 (.pay v7_q0) (.pay v7_q27))) (.splitZ 363 (.pay v7_q25) (.splitZ 451 (.pay v7_q12) (.pay v7_q27))))) (.splitX 17 (.splitZ 329 (.pay v7_q25) (.splitZ 417 (.pay v7_q12) (.pay v7_q27))) (.splitX 18 (.splitZ 471 (.pay v7_q14) (.pay v7_q27)) (.splitZ 436 (.pay v7_q14) (.pay v7_q27))))) (.splitX 22 (.splitX 20 (.splitZ 402 (.pay v7_q14) (.pay v7_q40)) (.splitX 21 (.splitZ 368 (.pay v7_q14) (.pay v7_q40)) (.splitZ 334 (.pay v7_q14) (.pay v7_q40)))) (.splitX 23 (.splitZ 300 (.pay v7_q14) (.pay v7_q40)) (.splitX 24 (.splitZ 266 (.pay v7_q14) (.pay v7_q40)) (.pay v7_q41)))))))))) (.splitX 3 .dead (.splitY 4 (.splitX 14 (.splitX 8 (.splitX 5 (.splitX 4 (.splitZ 297 (.pay v7_q26) (.splitZ 693 (.pay v7_q0) (.pay v7_q28))) (.splitZ 263 (.pay v7_q26) (.splitZ 615 (.pay v7_q1) (.pay v7_q28)))) (.splitX 6 (.splitZ 229 (.pay v7_q26) (.splitZ 449 (.pay v7_q2) (.splitZ 625 (.pay v7_q0) (.pay v7_q28)))) (.splitX 7 (.splitZ 194 (.pay v7_q26) (.splitZ 327 (.pay v7_q3) (.splitZ 591 (.pay v7_q0) (.pay v7_q28)))) (.splitZ 160 (.pay v7_q26) (.splitZ 777 (.pay v7_q29) (.pay v7_q28)))))) (.splitX 11 (.splitX 9 (.splitZ 126 (.pay v7_q26) (.splitZ 258 (.pay v7_q21) (.splitZ 743 (.pay v7_q29) (.pay v7_q28)))) (.splitX 10 (.splitZ 92 (.pay v7_q26) (.splitZ 709 (.pay v7_q30) (.pay v7_q28))) (.splitZ 58 (.pay v7_q26) (.splitZ 674 (.pay v7_q31) (.pay v7_q28))))) (.splitX 12 (.splitZ 24 (.pay v7_q26) (.splitZ 640 (.pay v7_q32) (.pay v7_q28))) (.splitX 13 (.splitZ 606 (.pay v7_q33) (.pay v7_q28)) (.splitZ 572 (.pay v7_q33) (.pay v7_q27)))))) (.splitX 19 (.splitX 16 (.splitX 15 (.splitZ 538 (.pay v7_q33) (.pay v7_q27)) (.splitZ 504 (.pay v7_q33) (.pay v7_q27))) (.splitX 17 (.splitZ 470 (.pay v7_q33) (.pay v7_q27)) (.splitX 18 (.splitZ 436 (.pay v7_q33) (.pay v7_q27)) (.splitZ 402 (.pay v7_q33) (.pay v7_q39))))) (.splitX 22 (.splitX 20 (.splitZ 368 (.pay v7_q33) (.pay v7_q39)) (.splitX 21 (.splitZ 334 (.pay v7_q33) (.pay v7_q39)) (.splitZ 299 (.pay v7_q33) (.pay v7_q39)))) (.splitX 23 (.splitZ 265 (.pay v7_q33) (.pay v7_q39)) (.splitX 24 (.splitZ 231 (.pay v7_q33) (.pay v7_q40)) (.pay v7_q41)))))) (.splitX 4 .dead (.splitY 5 (.splitX 14 (.splitX 9 (.splitX 6 (.splitX 5 (.splitZ 140 (.pay v7_q26) (.splitZ 844 (.pay v7_q34) (.pay v7_q28))) (.splitZ 106 (.pay v7_q26) (.splitZ 810 (.pay v7_q34) (.pay v7_q28)))) (.splitX 7 (.splitZ 72 (.pay v7_q26) (.splitZ 776 (.pay v7_q35) (.pay v7_q28))) (.splitX 8 (.splitZ 38 (.pay v7_q26) (.splitZ 742 (.pay v7_q36) (.pay v7_q28))) (.splitZ 3 (.pay v7_q26) (.splitZ 664 (.pay v7_q37) (.pay v7_q28)))))) (.splitX 11 (.splitX 10 (.splitZ 674 (.pay v7_q38) (.pay v7_q28)) (.splitZ 640 (.pay v7_q38) (.pay v7_q28))) (.splitX 12 (.splitZ 606 (.pay v7_q38) (.pay v7_q28)) (.splitX 13 (.splitZ 572 (.pay v7_q38) (.pay v7_q28)) (.splitZ 537 (.pay v7_q38) (.pay v7_q27)))))) (.splitX 19 (.splitX 16 (.splitX 15 (.splitZ 503 (.pay v7_q38) (.pay v7_q27)) (.splitZ 469 (.pay v7_q38) (.pay v7_q27))) (.splitX 17 (.splitZ 435 (.pay v7_q38) (.pay v7_q27)) (.splitX 18 (.splitZ 401 (.pay v7_q38) (.pay v7_q39)) (.splitZ 367 (.pay v7_q38) (.pay v7_q39))))) (.splitX 22 (.splitX 20 (.splitZ 333 (.pay v7_q38) (.pay v7_q39)) (.splitX 21 (.splitZ 299 (.pay v7_q38) (.pay v7_q39)) (.splitZ 265 (.pay v7_q38) (.pay v7_q39)))) (.splitX 23 (.splitZ 231 (.pay v7_q38) (.pay v7_q40)) (.splitX 24 (.splitZ 197 (.pay v7_q38) (.pay v7_q40)) (.pay v7_q41)))))) (.splitX 5 .dead (.pay v7_q42)))))))
private theorem v7_ok : test v7_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v7_tree=true := by decide +kernel
private abbrev v7_base : P1_7.Bank := ⟨⟨718,998,220,35000⟩,11315113099264,27794611337⟩
private theorem v7_good : P3_7_1.BankOK v7_base :=
  bank_ok_fast 718 998 220 35000 11315113099264 27794611337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v7_cut0 : Cover (Oct86.Check (ask v7_base 29 1 1 271) 5197 28000) 2703 2401 [2423, 2527, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant0 : Delivery v7_rule v7_q0 :=
  deliver (by decide) (by decide) v7_cut0 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut1 : Cover (Oct86.Check (ask v7_base 28 2 1 241) 4702 28000) 2703 2401 [2401, 2406, 2428, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant1 : Delivery v7_rule v7_q1 :=
  deliver (by decide) (by decide) v7_cut1 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut2 : Cover (Oct86.Check (ask v7_base 25 3 1 210) 4702 28000) 2703 2401 [2440, 2620, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant2 : Delivery v7_rule v7_q2 :=
  deliver (by decide) (by decide) v7_cut2 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut3 : Cover (Oct86.Check (ask v7_base 23 4 1 179) 4702 28000) 2703 2401 [2425, 2538, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant3 : Delivery v7_rule v7_q3 :=
  deliver (by decide) (by decide) v7_cut3 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut4 : Cover (Oct86.Check (ask v7_base 20 5 1 148) 3959 28000) 2703 2401 [2426, 2543, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant4 : Delivery v7_rule v7_q4 :=
  deliver (by decide) (by decide) v7_cut4 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut5 : Cover (Oct86.Check (ask v7_base 16 6 1 117) 3959 28000) 2703 2401 [2439, 2616, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant5 : Delivery v7_rule v7_q5 :=
  deliver (by decide) (by decide) v7_cut5 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut6 : Cover (Oct86.Check (ask v7_base 12 7 1 87) 3959 28000) 2703 2401 [2411, 2460, 2679, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant6 : Delivery v7_rule v7_q6 :=
  deliver (by decide) (by decide) v7_cut6 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut7 : Cover (Oct86.Check (ask v7_base 11 8 1 56) 24749 24749) 2703 2401 [2420, 2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant7 : Delivery v7_rule v7_q7 :=
  deliver (by decide) (by decide) v7_cut7 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut8 : Cover (Oct86.Check (ask v7_base 13 9 1 25) 24749 24749) 2703 2401 [2410, 2455, 2655, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant8 : Delivery v7_rule v7_q8 :=
  deliver (by decide) (by decide) v7_cut8 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut9 : Cover (Oct86.Check (ask v7_base 15 10 1 1) 24749 24749) 2703 2401 [2419, 2504, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant9 : Delivery v7_rule v7_q9 :=
  deliver (by decide) (by decide) v7_cut9 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut10 : Cover (Oct86.Check (ask v7_base 28 14 1 105) 24749 24749) 2703 2401 [2440, 2620, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant10 : Delivery v7_rule v7_q10 :=
  deliver (by decide) (by decide) v7_cut10 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut11 : Cover (Oct86.Check (ask v7_base 29 15 1 71) 24749 24749) 2703 2401 [2424, 2532, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant11 : Delivery v7_rule v7_q11 :=
  deliver (by decide) (by decide) v7_cut11 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut12 : Cover (Oct86.Check (ask v7_base 30 16 1 37) 24749 24749) 2703 2401 [2410, 2455, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant12 : Delivery v7_rule v7_q12 :=
  deliver (by decide) (by decide) v7_cut12 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut13 : Cover (Oct86.Check (ask v7_base 30 17 1 3) 24749 24749) 2703 2401 [2436, 2598, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant13 : Delivery v7_rule v7_q13 :=
  deliver (by decide) (by decide) v7_cut13 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut14 : Cover (Oct86.Check (ask v7_base 32 18 1 1) 24749 24749) 2703 2401 [2406, 2433, 2553, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant14 : Delivery v7_rule v7_q14 :=
  deliver (by decide) (by decide) v7_cut14 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut15 : Cover (Oct86.Check (ask v7_base 18 2 2 130) 3959 28000) 2703 2401 [2432, 2576, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant15 : Delivery v7_rule v7_q15 :=
  deliver (by decide) (by decide) v7_cut15 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut16 : Cover (Oct86.Check (ask v7_base 14 3 2 99) 3959 28000) 2703 2401 [2424, 2532, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant16 : Delivery v7_rule v7_q16 :=
  deliver (by decide) (by decide) v7_cut16 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut17 : Cover (Oct86.Check (ask v7_base 12 4 2 68) 24749 24749) 2703 2401 [2422, 2521, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant17 : Delivery v7_rule v7_q17 :=
  deliver (by decide) (by decide) v7_cut17 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut18 : Cover (Oct86.Check (ask v7_base 12 5 2 37) 24749 24749) 2703 2401 [2411, 2460, 2678, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant18 : Delivery v7_rule v7_q18 :=
  deliver (by decide) (by decide) v7_cut18 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut19 : Cover (Oct86.Check (ask v7_base 12 6 2 6) 24749 24749) 2703 2401 [2410, 2455, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant19 : Delivery v7_rule v7_q19 :=
  deliver (by decide) (by decide) v7_cut19 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut20 : Cover (Oct86.Check (ask v7_base 14 7 2 1) 24749 24749) 2703 2401 [2408, 2444, 2604, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant20 : Delivery v7_rule v7_q20 :=
  deliver (by decide) (by decide) v7_cut20 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut21 : Cover (Oct86.Check (ask v7_base 23 9 2 109) 24749 24749) 2703 2401 [2435, 2593, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant21 : Delivery v7_rule v7_q21 :=
  deliver (by decide) (by decide) v7_cut21 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut22 : Cover (Oct86.Check (ask v7_base 26 11 2 84) 24749 24749) 2703 2401 [2410, 2454, 2651, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant22 : Delivery v7_rule v7_q22 :=
  deliver (by decide) (by decide) v7_cut22 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut23 : Cover (Oct86.Check (ask v7_base 26 12 2 50) 24749 24749) 2703 2401 [2429, 2560, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant23 : Delivery v7_rule v7_q23 :=
  deliver (by decide) (by decide) v7_cut23 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut24 : Cover (Oct86.Check (ask v7_base 27 13 2 16) 24749 24749) 2703 2401 [2414, 2477, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant24 : Delivery v7_rule v7_q24 :=
  deliver (by decide) (by decide) v7_cut24 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut25 : Cover (Oct86.Check (ask v7_base 28 14 2 1) 24749 24749) 2703 2401 [2421, 2515, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant25 : Delivery v7_rule v7_q25 :=
  deliver (by decide) (by decide) v7_cut25 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut26 : Cover (Oct86.Check (ask v7_base 20 3 3 1) 24749 24749) 2703 2401 [2415, 2482, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant26 : Delivery v7_rule v7_q26 :=
  deliver (by decide) (by decide) v7_cut26 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut27 : Cover (Oct86.Check (ask v7_base 37 14 1 418) 8662 28000) 2703 2401 [2428, 2554, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant27 : Delivery v7_rule v7_q27 :=
  deliver (by decide) (by decide) v7_cut27 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut28 : Cover (Oct86.Check (ask v7_base 37 1 1 510) 6434 28000) 2703 2401 [2434, 2587, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant28 : Delivery v7_rule v7_q28 :=
  deliver (by decide) (by decide) v7_cut28 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut29 : Cover (Oct86.Check (ask v7_base 34 8 4 161) 24749 24749) 2703 2401 [2423, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant29 : Delivery v7_rule v7_q29 :=
  deliver (by decide) (by decide) v7_cut29 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut30 : Cover (Oct86.Check (ask v7_base 34 10 4 93) 24749 24749) 2703 2401 [2412, 2465, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant30 : Delivery v7_rule v7_q30 :=
  deliver (by decide) (by decide) v7_cut30 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut31 : Cover (Oct86.Check (ask v7_base 34 11 4 59) 24749 24749) 2703 2401 [2409, 2449, 2627, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant31 : Delivery v7_rule v7_q31 :=
  deliver (by decide) (by decide) v7_cut31 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut32 : Cover (Oct86.Check (ask v7_base 34 12 4 25) 24749 24749) 2703 2401 [2407, 2438, 2576, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant32 : Delivery v7_rule v7_q32 :=
  deliver (by decide) (by decide) v7_cut32 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut33 : Cover (Oct86.Check (ask v7_base 34 13 4 1) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant33 : Delivery v7_rule v7_q33 :=
  deliver (by decide) (by decide) v7_cut33 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut34 : Cover (Oct86.Check (ask v7_base 36 5 5 107) 24749 24749) 2703 2401 [2401, 2406, 2428, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant34 : Delivery v7_rule v7_q34 :=
  deliver (by decide) (by decide) v7_cut34 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut35 : Cover (Oct86.Check (ask v7_base 36 7 5 73) 24749 24749) 2703 2401 [2408, 2444, 2605, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant35 : Delivery v7_rule v7_q35 :=
  deliver (by decide) (by decide) v7_cut35 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut36 : Cover (Oct86.Check (ask v7_base 36 8 5 39) 24749 24749) 2703 2401 [2404, 2422, 2502, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant36 : Delivery v7_rule v7_q36 :=
  deliver (by decide) (by decide) v7_cut36 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut37 : Cover (Oct86.Check (ask v7_base 35 9 5 4) 24749 24749) 2703 2401 [2439, 2615, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant37 : Delivery v7_rule v7_q37 :=
  deliver (by decide) (by decide) v7_cut37 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut38 : Cover (Oct86.Check (ask v7_base 36 10 5 1) 24749 24749) 2703 2401 [2412, 2466, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant38 : Delivery v7_rule v7_q38 :=
  deliver (by decide) (by decide) v7_cut38 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut39 : Cover (Oct86.Check (ask v7_base 37 18 4 266) 24749 24749) 2703 2401 [2535, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant39 : Delivery v7_rule v7_q39 :=
  deliver (by decide) (by decide) v7_cut39 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut40 : Cover (Oct86.Check (ask v7_base 37 20 1 198) 24749 24749) 2703 2401 [2410, 2455, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant40 : Delivery v7_rule v7_q40 :=
  deliver (by decide) (by decide) v7_cut40 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut41 : Cover (Oct86.Check (ask v7_base 37 25 1 1) 24749 24749) 2703 2401 [2458, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant41 : Delivery v7_rule v7_q41 :=
  deliver (by decide) (by decide) v7_cut41 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v7_cut42 : Cover (Oct86.Check (ask v7_base 37 6 6 1) 24749 24749) 2703 2401 [2440, 2621, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v7_grant42 : Delivery v7_rule v7_q42 :=
  deliver (by decide) (by decide) v7_cut42 v7_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v7_registered : Registered v7_rule := by
  refine ⟨v7_tree,v7_ok,?_⟩
  simp only [v7_tree,all,v7_grant0,v7_grant1,v7_grant2,v7_grant3,v7_grant4,v7_grant5,v7_grant6,v7_grant7,v7_grant8,v7_grant9,v7_grant10,v7_grant11,v7_grant12,v7_grant13,v7_grant14,v7_grant15,v7_grant16,v7_grant17,v7_grant18,v7_grant19,v7_grant20,v7_grant21,v7_grant22,v7_grant23,v7_grant24,v7_grant25,v7_grant26,v7_grant27,v7_grant28,v7_grant29,v7_grant30,v7_grant31,v7_grant32,v7_grant33,v7_grant34,v7_grant35,v7_grant36,v7_grant37,v7_grant38,v7_grant39,v7_grant40,v7_grant41,v7_grant42,and_true]

end
end Aux114
