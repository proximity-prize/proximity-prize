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
def v8_rule : Rule := ⟨⟨1300,73,20⟩,81,⟨0,7121,1565,225000⟩,⟨718,998,220,35000⟩,36,1200460⟩
private def v8_q0 : Ticket := ⟨1,1,262,30⟩
private def v8_q1 : Ticket := ⟨2,1,236,28⟩
private def v8_q2 : Ticket := ⟨3,1,211,27⟩
private def v8_q3 : Ticket := ⟨4,1,185,25⟩
private def v8_q4 : Ticket := ⟨5,1,160,22⟩
private def v8_q5 : Ticket := ⟨6,1,134,20⟩
private def v8_q6 : Ticket := ⟨7,1,109,17⟩
private def v8_q7 : Ticket := ⟨8,1,84,14⟩
private def v8_q8 : Ticket := ⟨9,1,58,16⟩
private def v8_q9 : Ticket := ⟨10,1,33,18⟩
private def v8_q10 : Ticket := ⟨11,1,7,19⟩
private def v8_q11 : Ticket := ⟨12,1,1,22⟩
private def v8_q12 : Ticket := ⟨17,1,169,35⟩
private def v8_q13 : Ticket := ⟨18,1,142,35⟩
private def v8_q14 : Ticket := ⟨19,1,115,36⟩
private def v8_q15 : Ticket := ⟨20,1,87,36⟩
private def v8_q16 : Ticket := ⟨21,1,1,36⟩
private def v8_q17 : Ticket := ⟨2,2,144,21⟩
private def v8_q18 : Ticket := ⟨3,2,119,18⟩
private def v8_q19 : Ticket := ⟨4,2,93,15⟩
private def v8_q20 : Ticket := ⟨5,2,68,15⟩
private def v8_q21 : Ticket := ⟨6,2,42,15⟩
private def v8_q22 : Ticket := ⟨7,2,17,16⟩
private def v8_q23 : Ticket := ⟨8,2,1,17⟩
private def v8_q24 : Ticket := ⟨10,2,129,27⟩
private def v8_q25 : Ticket := ⟨15,2,125,33⟩
private def v8_q26 : Ticket := ⟨16,2,98,34⟩
private def v8_q27 : Ticket := ⟨17,2,70,34⟩
private def v8_q28 : Ticket := ⟨18,2,43,35⟩
private def v8_q29 : Ticket := ⟨19,2,16,35⟩
private def v8_q30 : Ticket := ⟨20,2,1,36⟩
private def v8_q31 : Ticket := ⟨3,3,27,22⟩
private def v8_q32 : Ticket := ⟨4,3,1,22⟩
private def v8_q33 : Ticket := ⟨12,3,108,33⟩
private def v8_q34 : Ticket := ⟨13,3,81,33⟩
private def v8_q35 : Ticket := ⟨14,3,53,33⟩
private def v8_q36 : Ticket := ⟨15,3,26,34⟩
private def v8_q37 : Ticket := ⟨16,3,1,34⟩
private def v8_q38 : Ticket := ⟨1,1,430,36⟩
private def v8_q39 : Ticket := ⟨6,4,146,34⟩
private def v8_q40 : Ticket := ⟨8,4,91,34⟩
private def v8_q41 : Ticket := ⟨10,4,64,34⟩
private def v8_q42 : Ticket := ⟨11,4,9,34⟩
private def v8_q43 : Ticket := ⟨13,4,1,35⟩
private def v8_q44 : Ticket := ⟨11,1,360,36⟩
private def v8_q45 : Ticket := ⟨16,3,278,36⟩
private def v8_q46 : Ticket := ⟨5,5,74,36⟩
private def v8_q47 : Ticket := ⟨7,5,1,36⟩
private def v8_q48 : Ticket := ⟨6,6,1,36⟩
private def v8_tree : Tree := (.splitY 3 (.splitY 1 (.splitX 10 (.splitX 5 (.splitX 2 (.splitX 1 (.splitZ 261 .dead (.splitZ 873 (.pay v8_q0) (.pay v8_q38))) (.splitZ 235 .dead (.splitZ 779 (.pay v8_q1) (.pay v8_q38)))) (.splitX 3 (.splitZ 210 .dead (.splitZ 718 (.pay v8_q2) (.pay v8_q38))) (.splitX 4 (.splitZ 184 .dead (.splitZ 624 (.pay v8_q3) (.pay v8_q38))) (.splitZ 159 .dead (.splitZ 497 (.pay v8_q4) (.pay v8_q38)))))) (.splitX 7 (.splitX 6 (.splitZ 133 .dead (.splitZ 403 (.pay v8_q5) (.splitZ 736 (.pay v8_q0) (.pay v8_q38)))) (.splitZ 108 .dead (.splitZ 275 (.pay v8_q6) (.splitZ 709 (.pay v8_q0) (.pay v8_q38))))) (.splitX 8 (.splitZ 83 .dead (.splitZ 148 (.pay v8_q7) (.splitZ 348 (.pay v8_q5) (.splitZ 681 (.pay v8_q0) (.pay v8_q38))))) (.splitX 9 (.splitZ 57 .dead (.splitZ 187 (.pay v8_q8) (.splitZ 487 (.pay v8_q3) (.pay v8_q38)))) (.splitZ 32 .dead (.splitZ 227 (.pay v8_q9) (.splitZ 527 (.pay v8_q2) (.pay v8_q38)))))))) (.splitX 15 (.splitX 12 (.splitX 11 (.splitZ 6 .dead (.splitZ 233 (.pay v8_q10) (.splitZ 499 (.pay v8_q2) (.pay v8_q38)))) (.splitZ 305 (.pay v8_q11) (.splitZ 572 (.pay v8_q0) (.pay v8_q38)))) (.splitX 13 (.splitZ 278 (.pay v8_q11) (.splitZ 544 (.pay v8_q0) (.pay v8_q38))) (.splitX 14 (.splitZ 250 (.pay v8_q11) (.splitZ 450 (.pay v8_q1) (.pay v8_q38))) (.splitZ 223 (.pay v8_q11) (.splitZ 390 (.pay v8_q2) (.pay v8_q44)))))) (.splitX 18 (.splitX 16 (.splitZ 196 (.pay v8_q11) (.splitZ 296 (.pay v8_q3) (.splitZ 462 (.pay v8_q0) (.pay v8_q38)))) (.splitX 17 (.splitZ 168 (.pay v8_q11) (.splitZ 602 (.pay v8_q12) (.pay v8_q38))) (.splitZ 141 (.pay v8_q11) (.splitZ 574 (.pay v8_q13) (.pay v8_q38))))) (.splitX 19 (.splitZ 114 (.pay v8_q11) (.pay v8_q14)) (.splitX 20 (.splitZ 86 (.pay v8_q11) (.pay v8_q15)) (.pay v8_q16)))))) (.splitX 1 .dead (.splitY 2 (.splitX 10 (.splitX 5 (.splitX 3 (.splitX 2 (.splitZ 143 .dead (.splitZ 447 (.pay v8_q17) (.pay v8_q38))) (.splitZ 118 .dead (.splitZ 319 (.pay v8_q18) (.splitZ 719 (.pay v8_q0) (.pay v8_q38))))) (.splitX 4 (.splitZ 92 .dead (.splitZ 192 (.pay v8_q19) (.splitZ 525 (.pay v8_q3) (.pay v8_q38)))) (.splitZ 67 .dead (.splitZ 165 (.pay v8_q20) (.splitZ 398 (.pay v8_q4) (.splitZ 664 (.pay v8_q0) (.pay v8_q38))))))) (.splitX 7 (.splitX 6 (.splitZ 41 .dead (.splitZ 137 (.pay v8_q21) (.splitZ 304 (.pay v8_q5) (.splitZ 637 (.pay v8_q0) (.pay v8_q38))))) (.splitZ 16 .dead (.splitZ 143 (.pay v8_q22) (.splitZ 310 (.pay v8_q17) (.splitZ 610 (.pay v8_q0) (.pay v8_q38)))))) (.splitX 8 (.splitZ 149 (.pay v8_q23) (.splitZ 282 (.pay v8_q17) (.splitZ 582 (.pay v8_q0) (.pay v8_q38)))) (.splitX 9 (.splitZ 122 (.pay v8_q23) (.splitZ 155 (.pay v8_q18) (.splitZ 255 (.pay v8_q17) (.splitZ 488 (.pay v8_q1) (.pay v8_q38))))) (.splitZ 94 (.pay v8_q23) (.splitZ 128 (.pay v8_q9) (.splitZ 428 (.pay v8_q24) (.splitZ 528 (.pay v8_q0) (.pay v8_q38))))))))) (.splitX 15 (.splitX 12 (.splitX 11 (.splitZ 67 (.pay v8_q23) (.splitZ 134 (.pay v8_q10) (.splitZ 400 (.pay v8_q24) (.pay v8_q44)))) (.splitZ 206 (.pay v8_q11) (.splitZ 373 (.pay v8_q24) (.pay v8_q44)))) (.splitX 13 (.splitZ 179 (.pay v8_q11) (.splitZ 345 (.pay v8_q24) (.splitZ 445 (.pay v8_q0) (.pay v8_q38)))) (.splitX 14 (.splitZ 151 (.pay v8_q11) (.splitZ 318 (.pay v8_q24) (.splitZ 418 (.pay v8_q0) (.pay v8_q44)))) (.splitZ 124 (.pay v8_q11) (.splitZ 491 (.pay v8_q25) (.pay v8_q38)))))) (.splitX 17 (.splitX 16 (.splitZ 97 (.pay v8_q11) (.splitZ 497 (.pay v8_q26) (.pay v8_q38))) (.splitZ 69 (.pay v8_q11) (.splitZ 469 (.pay v8_q27) (.pay v8_q38)))) (.splitX 18 (.splitZ 42 (.pay v8_q11) (.splitZ 475 (.pay v8_q28) (.pay v8_q38))) (.splitX 19 (.splitZ 15 (.pay v8_q11) (.splitZ 448 (.pay v8_q29) (.pay v8_q14))) (.pay v8_q30)))))) (.splitX 2 .dead (.splitX 11 (.splitX 6 (.splitX 4 (.splitX 3 (.splitZ 26 .dead (.splitZ 354 (.pay v8_q31) (.splitZ 620 (.pay v8_q0) (.pay v8_q38)))) (.splitZ 326 (.pay v8_q32) (.splitZ 593 (.pay v8_q0) (.pay v8_q38)))) (.splitX 5 (.splitZ 299 (.pay v8_q32) (.splitZ 565 (.pay v8_q0) (.pay v8_q38))) (.splitZ 271 (.pay v8_q32) (.splitZ 538 (.pay v8_q0) (.pay v8_q38))))) (.splitX 8 (.splitX 7 (.splitZ 244 (.pay v8_q32) (.splitZ 444 (.pay v8_q1) (.pay v8_q38))) (.splitZ 217 (.pay v8_q32) (.splitZ 383 (.pay v8_q2) (.splitZ 483 (.pay v8_q0) (.pay v8_q38))))) (.splitX 9 (.splitZ 189 (.pay v8_q32) (.splitZ 289 (.pay v8_q3) (.splitZ 456 (.pay v8_q0) (.pay v8_q38)))) (.splitX 10 (.splitZ 162 (.pay v8_q32) (.splitZ 329 (.pay v8_q24) (.splitZ 429 (.pay v8_q0) (.pay v8_q38)))) (.splitZ 135 (.pay v8_q32) (.splitZ 301 (.pay v8_q24) (.splitZ 401 (.pay v8_q0) (.pay v8_q44)))))))) (.splitX 15 (.splitX 13 (.splitX 12 (.splitZ 107 (.pay v8_q11) (.splitZ 474 (.pay v8_q33) (.pay v8_q38))) (.splitZ 80 (.pay v8_q11) (.splitZ 446 (.pay v8_q34) (.pay v8_q38)))) (.splitX 14 (.splitZ 52 (.pay v8_q11) (.splitZ 419 (.pay v8_q35) (.pay v8_q44))) (.splitZ 25 (.pay v8_q11) (.splitZ 425 (.pay v8_q36) (.pay v8_q44))))) (.splitX 17 (.splitX 16 (.splitZ 398 (.pay v8_q37) (.pay v8_q44)) (.splitZ 370 (.pay v8_q37) (.pay v8_q44))) (.splitX 18 (.splitZ 343 (.pay v8_q37) (.pay v8_q45)) (.splitX 19 (.splitZ 316 (.pay v8_q37) (.pay v8_q14)) (.pay v8_q30)))))))))) (.splitX 3 .dead (.splitY 4 (.splitX 11 (.splitX 7 (.splitX 5 (.splitX 4 (.splitZ 227 (.pay v8_q32) (.splitZ 394 (.pay v8_q2) (.splitZ 494 (.pay v8_q0) (.pay v8_q38)))) (.splitZ 200 (.pay v8_q32) (.splitZ 300 (.pay v8_q3) (.splitZ 466 (.pay v8_q0) (.pay v8_q38))))) (.splitX 6 (.splitZ 172 (.pay v8_q32) (.splitZ 572 (.pay v8_q39) (.pay v8_q38))) (.splitZ 145 (.pay v8_q32) (.splitZ 545 (.pay v8_q39) (.pay v8_q38))))) (.splitX 9 (.splitX 8 (.splitZ 118 (.pay v8_q32) (.splitZ 518 (.pay v8_q40) (.pay v8_q38))) (.splitZ 90 (.pay v8_q32) (.splitZ 490 (.pay v8_q40) (.pay v8_q38)))) (.splitX 10 (.splitZ 63 (.pay v8_q32) (.splitZ 463 (.pay v8_q41) (.pay v8_q38))) (.splitZ 36 (.pay v8_q32) (.splitZ 435 (.pay v8_q42) (.pay v8_q38)))))) (.splitX 15 (.splitX 13 (.splitX 12 (.splitZ 8 (.pay v8_q11) (.splitZ 408 (.pay v8_q42) (.pay v8_q44))) (.splitZ 414 (.pay v8_q43) (.pay v8_q44))) (.splitX 14 (.splitZ 387 (.pay v8_q43) (.pay v8_q44)) (.splitZ 359 (.pay v8_q43) (.pay v8_q44)))) (.splitX 17 (.splitX 16 (.splitZ 332 (.pay v8_q43) (.pay v8_q45)) (.splitZ 305 (.pay v8_q43) (.pay v8_q45))) (.splitX 18 (.splitZ 277 (.pay v8_q43) (.pay v8_q45)) (.splitX 19 (.splitZ 250 (.pay v8_q43) (.pay v8_q14)) (.pay v8_q30)))))) (.splitX 4 .dead (.splitY 5 (.splitX 5 (.splitZ 101 (.pay v8_q32) (.pay v8_q46)) (.splitX 6 (.splitZ 73 (.pay v8_q32) (.pay v8_q46)) (.pay v8_q47))) (.splitX 5 .dead (.pay v8_q48)))))))
private theorem v8_ok : test v8_rule ⟨1,1,1⟩ ⟨0,0,0⟩ v8_tree=true := by decide +kernel
private abbrev v8_base : P1_7.Bank := ⟨⟨718,998,220,35000⟩,11315113099264,27794611337⟩
private theorem v8_good : P3_7_1.BankOK v8_base :=
  bank_ok_fast 718 998 220 35000 11315113099264 27794611337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem v8_cut0 : Cover (Oct86.Check (ask v8_base 29 1 1 262) 4702 28000) 2703 2401 [2401, 2406, 2428, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant0 : Delivery v8_rule v8_q0 :=
  deliver (by decide) (by decide) v8_cut0 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut1 : Cover (Oct86.Check (ask v8_base 27 2 1 236) 4702 28000) 2703 2401 [2425, 2538, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant1 : Delivery v8_rule v8_q1 :=
  deliver (by decide) (by decide) v8_cut1 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut2 : Cover (Oct86.Check (ask v8_base 26 3 1 211) 4702 28000) 2703 2401 [2406, 2433, 2553, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant2 : Delivery v8_rule v8_q2 :=
  deliver (by decide) (by decide) v8_cut2 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut3 : Cover (Oct86.Check (ask v8_base 24 4 1 185) 4702 28000) 2703 2401 [2409, 2449, 2628, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant3 : Delivery v8_rule v8_q3 :=
  deliver (by decide) (by decide) v8_cut3 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut4 : Cover (Oct86.Check (ask v8_base 21 5 1 160) 3959 28000) 2703 2401 [2440, 2621, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant4 : Delivery v8_rule v8_q4 :=
  deliver (by decide) (by decide) v8_cut4 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut5 : Cover (Oct86.Check (ask v8_base 19 6 1 134) 3959 28000) 2703 2401 [2414, 2477, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant5 : Delivery v8_rule v8_q5 :=
  deliver (by decide) (by decide) v8_cut5 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut6 : Cover (Oct86.Check (ask v8_base 16 7 1 109) 3959 28000) 2703 2401 [2416, 2488, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant6 : Delivery v8_rule v8_q6 :=
  deliver (by decide) (by decide) v8_cut6 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut7 : Cover (Oct86.Check (ask v8_base 13 8 1 84) 24749 24749) 2703 2401 [2426, 2543, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant7 : Delivery v8_rule v8_q7 :=
  deliver (by decide) (by decide) v8_cut7 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut8 : Cover (Oct86.Check (ask v8_base 15 9 1 58) 24749 24749) 2703 2401 [2416, 2488, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant8 : Delivery v8_rule v8_q8 :=
  deliver (by decide) (by decide) v8_cut8 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut9 : Cover (Oct86.Check (ask v8_base 17 10 1 33) 24749 24749) 2703 2401 [2410, 2455, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant9 : Delivery v8_rule v8_q9 :=
  deliver (by decide) (by decide) v8_cut9 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut10 : Cover (Oct86.Check (ask v8_base 18 11 1 7) 24749 24749) 2703 2401 [2440, 2620, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant10 : Delivery v8_rule v8_q10 :=
  deliver (by decide) (by decide) v8_cut10 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut11 : Cover (Oct86.Check (ask v8_base 21 12 1 1) 24749 24749) 2703 2401 [2419, 2505, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant11 : Delivery v8_rule v8_q11 :=
  deliver (by decide) (by decide) v8_cut11 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut12 : Cover (Oct86.Check (ask v8_base 34 17 1 169) 24749 24749) 2703 2401 [2408, 2444, 2605, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant12 : Delivery v8_rule v8_q12 :=
  deliver (by decide) (by decide) v8_cut12 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut13 : Cover (Oct86.Check (ask v8_base 34 18 1 142) 24749 24749) 2703 2401 [2428, 2554, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant13 : Delivery v8_rule v8_q13 :=
  deliver (by decide) (by decide) v8_cut13 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut14 : Cover (Oct86.Check (ask v8_base 35 19 1 115) 24749 24749) 2703 2401 [2408, 2443, 2599, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant14 : Delivery v8_rule v8_q14 :=
  deliver (by decide) (by decide) v8_cut14 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut15 : Cover (Oct86.Check (ask v8_base 35 20 1 87) 24749 24749) 2703 2401 [2426, 2543, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant15 : Delivery v8_rule v8_q15 :=
  deliver (by decide) (by decide) v8_cut15 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut16 : Cover (Oct86.Check (ask v8_base 35 21 1 1) 24749 24749) 2703 2401 [2414, 2476, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant16 : Delivery v8_rule v8_q16 :=
  deliver (by decide) (by decide) v8_cut16 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut17 : Cover (Oct86.Check (ask v8_base 20 2 2 144) 3959 28000) 2703 2401 [2424, 2531, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant17 : Delivery v8_rule v8_q17 :=
  deliver (by decide) (by decide) v8_cut17 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut18 : Cover (Oct86.Check (ask v8_base 17 3 2 119) 3959 28000) 2703 2401 [2435, 2593, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant18 : Delivery v8_rule v8_q18 :=
  deliver (by decide) (by decide) v8_cut18 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut19 : Cover (Oct86.Check (ask v8_base 14 4 2 93) 24749 24749) 2703 2401 [2416, 2488, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant19 : Delivery v8_rule v8_q19 :=
  deliver (by decide) (by decide) v8_cut19 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut20 : Cover (Oct86.Check (ask v8_base 14 5 2 68) 24749 24749) 2703 2401 [2418, 2498, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant20 : Delivery v8_rule v8_q20 :=
  deliver (by decide) (by decide) v8_cut20 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut21 : Cover (Oct86.Check (ask v8_base 14 6 2 42) 24749 24749) 2703 2401 [2426, 2543, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant21 : Delivery v8_rule v8_q21 :=
  deliver (by decide) (by decide) v8_cut21 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut22 : Cover (Oct86.Check (ask v8_base 15 7 2 17) 24749 24749) 2703 2401 [2407, 2439, 2581, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant22 : Delivery v8_rule v8_q22 :=
  deliver (by decide) (by decide) v8_cut22 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut23 : Cover (Oct86.Check (ask v8_base 16 8 2 1) 24749 24749) 2703 2401 [2419, 2504, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant23 : Delivery v8_rule v8_q23 :=
  deliver (by decide) (by decide) v8_cut23 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut24 : Cover (Oct86.Check (ask v8_base 26 10 2 129) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant24 : Delivery v8_rule v8_q24 :=
  deliver (by decide) (by decide) v8_cut24 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut25 : Cover (Oct86.Check (ask v8_base 32 15 2 125) 24749 24749) 2703 2401 [2431, 2571, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant25 : Delivery v8_rule v8_q25 :=
  deliver (by decide) (by decide) v8_cut25 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut26 : Cover (Oct86.Check (ask v8_base 33 16 2 98) 24749 24749) 2703 2401 [2412, 2465, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant26 : Delivery v8_rule v8_q26 :=
  deliver (by decide) (by decide) v8_cut26 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut27 : Cover (Oct86.Check (ask v8_base 33 17 2 70) 24749 24749) 2703 2401 [2432, 2576, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant27 : Delivery v8_rule v8_q27 :=
  deliver (by decide) (by decide) v8_cut27 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut28 : Cover (Oct86.Check (ask v8_base 34 18 2 43) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant28 : Delivery v8_rule v8_q28 :=
  deliver (by decide) (by decide) v8_cut28 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut29 : Cover (Oct86.Check (ask v8_base 34 19 2 16) 24749 24749) 2703 2401 [2434, 2587, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant29 : Delivery v8_rule v8_q29 :=
  deliver (by decide) (by decide) v8_cut29 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut30 : Cover (Oct86.Check (ask v8_base 35 20 2 1) 24749 24749) 2703 2401 [2422, 2520, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant30 : Delivery v8_rule v8_q30 :=
  deliver (by decide) (by decide) v8_cut30 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut31 : Cover (Oct86.Check (ask v8_base 21 3 3 27) 24749 24749) 2703 2401 [2418, 2498, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant31 : Delivery v8_rule v8_q31 :=
  deliver (by decide) (by decide) v8_cut31 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut32 : Cover (Oct86.Check (ask v8_base 21 4 3 1) 24749 24749) 2703 2401 [2416, 2487, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant32 : Delivery v8_rule v8_q32 :=
  deliver (by decide) (by decide) v8_cut32 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut33 : Cover (Oct86.Check (ask v8_base 32 12 3 108) 24749 24749) 2703 2401 [2404, 2422, 2502, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant33 : Delivery v8_rule v8_q33 :=
  deliver (by decide) (by decide) v8_cut33 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut34 : Cover (Oct86.Check (ask v8_base 32 13 3 81) 24749 24749) 2703 2401 [2414, 2476, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant34 : Delivery v8_rule v8_q34 :=
  deliver (by decide) (by decide) v8_cut34 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut35 : Cover (Oct86.Check (ask v8_base 32 14 3 53) 24749 24749) 2703 2401 [2425, 2538, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant35 : Delivery v8_rule v8_q35 :=
  deliver (by decide) (by decide) v8_cut35 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut36 : Cover (Oct86.Check (ask v8_base 33 15 3 26) 24749 24749) 2703 2401 [2402, 2411, 2451, 2629, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant36 : Delivery v8_rule v8_q36 :=
  deliver (by decide) (by decide) v8_cut36 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut37 : Cover (Oct86.Check (ask v8_base 33 16 3 1) 24749 24749) 2703 2401 [2420, 2510, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant37 : Delivery v8_rule v8_q37 :=
  deliver (by decide) (by decide) v8_cut37 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut38 : Cover (Oct86.Check (ask v8_base 35 1 1 430) 6434 28000) 2703 2401 [2435, 2593, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant38 : Delivery v8_rule v8_q38 :=
  deliver (by decide) (by decide) v8_cut38 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut39 : Cover (Oct86.Check (ask v8_base 33 6 4 146) 24749 24749) 2703 2401 [2414, 2477, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant39 : Delivery v8_rule v8_q39 :=
  deliver (by decide) (by decide) v8_cut39 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut40 : Cover (Oct86.Check (ask v8_base 33 8 4 91) 24749 24749) 2703 2401 [2410, 2455, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant40 : Delivery v8_rule v8_q40 :=
  deliver (by decide) (by decide) v8_cut40 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut41 : Cover (Oct86.Check (ask v8_base 33 10 4 64) 24749 24749) 2703 2401 [2431, 2570, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant41 : Delivery v8_rule v8_q41 :=
  deliver (by decide) (by decide) v8_cut41 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut42 : Cover (Oct86.Check (ask v8_base 33 11 4 9) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant42 : Delivery v8_rule v8_q42 :=
  deliver (by decide) (by decide) v8_cut42 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut43 : Cover (Oct86.Check (ask v8_base 34 13 4 1) 24749 24749) 2703 2401 [2413, 2471, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant43 : Delivery v8_rule v8_q43 :=
  deliver (by decide) (by decide) v8_cut43 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut44 : Cover (Oct86.Check (ask v8_base 35 11 1 360) 7424 28000) 2703 2401 [2418, 2498, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant44 : Delivery v8_rule v8_q44 :=
  deliver (by decide) (by decide) v8_cut44 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut45 : Cover (Oct86.Check (ask v8_base 35 16 3 278) 24749 24749) 2703 2401 [2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant45 : Delivery v8_rule v8_q45 :=
  deliver (by decide) (by decide) v8_cut45 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut46 : Cover (Oct86.Check (ask v8_base 35 5 5 74) 24749 24749) 2703 2401 [2422, 2520, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant46 : Delivery v8_rule v8_q46 :=
  deliver (by decide) (by decide) v8_cut46 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut47 : Cover (Oct86.Check (ask v8_base 35 7 5 1) 24749 24749) 2703 2401 [2409, 2449, 2627, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant47 : Delivery v8_rule v8_q47 :=
  deliver (by decide) (by decide) v8_cut47 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
private theorem v8_cut48 : Cover (Oct86.Check (ask v8_base 35 6 6 1) 24749 24749) 2703 2401 [2523, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem v8_grant48 : Delivery v8_rule v8_q48 :=
  deliver (by decide) (by decide) v8_cut48 v8_good (by decide) (by decide)
    (by decide) (by unfold WidthGuard;decide +kernel) (by decide) (by decide) rfl rfl
theorem v8_registered : Registered v8_rule := by
  refine ⟨v8_tree,v8_ok,?_⟩
  simp only [v8_tree,all,v8_grant0,v8_grant1,v8_grant2,v8_grant3,v8_grant4,v8_grant5,v8_grant6,v8_grant7,v8_grant8,v8_grant9,v8_grant10,v8_grant11,v8_grant12,v8_grant13,v8_grant14,v8_grant15,v8_grant16,v8_grant17,v8_grant18,v8_grant19,v8_grant20,v8_grant21,v8_grant22,v8_grant23,v8_grant24,v8_grant25,v8_grant26,v8_grant27,v8_grant28,v8_grant29,v8_grant30,v8_grant31,v8_grant32,v8_grant33,v8_grant34,v8_grant35,v8_grant36,v8_grant37,v8_grant38,v8_grant39,v8_grant40,v8_grant41,v8_grant42,v8_grant43,v8_grant44,v8_grant45,v8_grant46,v8_grant47,v8_grant48,and_true]

end
end Aux114
