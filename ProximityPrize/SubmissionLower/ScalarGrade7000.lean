import ProximityPrize.SubmissionLower.ScalarCore7000
import ProximityPrize.SubmissionLower.Steps7034

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open Finset Koala7034
open scoped BigOperators

private def low (x y : ℕ) : ℕ := if x ≤ y then x else y
private lemma low_eq (x y : ℕ) : low x y = min x y := by unfold low; split <;> omega

private def slope1 (s n : ℕ) : ℕ :=
  let m := low s n
  m*s - m*(m-1)/2

private def slope2 (s n : ℕ) : ℕ :=
  let m := low n ((s+1)/2)
  m*(s+1-m)

private lemma slope1_eq (s n : ℕ) : slope1 s n = ∑ i ∈ range n, (s-i) := by
  let m := min s n
  have hc : (∑ i ∈ range m, (s-i)) = ∑ i ∈ range n, (s-i) := by
    apply sum_subset (range_mono (min_le_right _ _))
    intro i hi hn
    rw [mem_range] at hi hn
    omega
  have h : (∑ i ∈ range m, (s-i)) + ∑ i ∈ range m, i = ∑ _i ∈ range m, s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold m at hi
    omega
  rw [sum_range_id, sum_const, card_range, smul_eq_mul] at h
  rw [← hc]
  simp only [slope1,low_eq]
  change m*s - m*(m-1)/2 = _
  omega

private lemma slope2_eq (s n : ℕ) : slope2 s n = ∑ i ∈ range n, (s-2*i) := by
  simp only [slope2,low_eq]
  change cutAt s n*(s+1-cutAt s n) = steps s n
  rw [← steps_cut]
  have hm : cutAt s n ≤ (s+1)/2 := min_le_right _ _
  have h := steps_eq _ _ hm
  rw [← Int.natCast_inj, Nat.cast_mul,Nat.cast_sub (by omega),h]
  push_cast
  rfl

/-- Count pairs i,j with i+j ≤ q and 2i+j < s, with i < n. -/
private def wedge (q n s : ℕ) := slope2 s n - slope1 (s-(q+1)) n

private lemma wedge_eq (q n s : ℕ) (hn : n ≤ q+1) :
    wedge q n s = ∑ i ∈ range n, min (q+1-i) (s-2*i) := by
  unfold wedge
  rw [slope2_eq,slope1_eq]
  have h : (∑ i ∈ range n, min (q+1-i) (s-2*i)) + (∑ i ∈ range n, (s-(q+1)-i)) =
      ∑ i ∈ range n, (s-2*i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    omega
  omega

private def rowSum (q u : ℕ) :=
  wedge q (q+1) (717-q-u) - wedge q (q+1) (219-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (219-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (717-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 101 (q+1)) 220 - wedge q (low 101 (q+1)) (219-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 101 (q+1)
  let m := min q 219 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (220-2*i) - min (q+1-i) (219-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (219-u-2*i) ≤ b ∧ b < min (q+1-i) (220-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (220-2*i) - min (q+1-i) (219-u-2*i)) := by
    simp_rw [hv]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    unfold m at hb
    unfold colLenCut
    rw [subcount n _ _ (by unfold n colHiCut; omega)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold n at hi
    unfold colLo colHiCut cut
    split_ifs <;> omega
  rw [h]
  symm
  apply Finset.sum_tsub_distrib
  intro i hi
  omega

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (717 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (717 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]


private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]


private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 27678 :=
  block_add (b := 6) (y := 27678) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 178269 :=
  block_add (b := 6) (y := 150591) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 553185 :=
  block_add (b := 6) (y := 374916) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1249950 :=
  block_add (b := 6) (y := 696765) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 2362200 :=
  block_add (b := 6) (y := 1112250) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 3979683 :=
  block_add (b := 6) (y := 1617483) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 6188259 :=
  block_add (b := 6) (y := 2208576) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 9069900 :=
  block_add (b := 6) (y := 2881641) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 12702690 :=
  block_add (b := 6) (y := 3632790) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 17160825 :=
  block_add (b := 6) (y := 4458135) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 22514613 :=
  block_add (b := 6) (y := 5353788) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 28830474 :=
  block_add (b := 6) (y := 6315861) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 36170940 :=
  block_add (b := 6) (y := 7340466) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 44594655 :=
  block_add (b := 6) (y := 8423715) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 54156375 :=
  block_add (b := 6) (y := 9561720) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 64906968 :=
  block_add (b := 6) (y := 10750593) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 76893017 :=
  block_add (b := 6) (y := 11986049) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 90125860 :=
  block_add (b := 6) (y := 13232843) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 104566067 :=
  block_add (b := 6) (y := 14440207) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 120170412 :=
  block_add (b := 6) (y := 15604345) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 136874547 :=
  block_add (b := 6) (y := 16704135) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 154562750 :=
  block_add (b := 6) (y := 17688203) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 173115678 :=
  block_add (b := 6) (y := 18552928) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 192418005 :=
  block_add (b := 6) (y := 19302327) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 212358316 :=
  block_add (b := 6) (y := 19940311) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 232829146 :=
  block_add (b := 6) (y := 20470830) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 253726871 :=
  block_add (b := 6) (y := 20897725) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 274951791 :=
  block_add (b := 6) (y := 21224920) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 296408110 :=
  block_add (b := 6) (y := 21456319) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 318003920 :=
  block_add (b := 6) (y := 21595810) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 339651201 :=
  block_add (b := 6) (y := 21647281) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 361265821 :=
  block_add (b := 6) (y := 21614620) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 382767536 :=
  block_add (b := 6) (y := 21501715) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 404079980 :=
  block_add (b := 6) (y := 21312444) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 425130660 :=
  block_add (b := 6) (y := 21050680) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 445850995 :=
  block_add (b := 6) (y := 20720335) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 466176570 :=
  block_add (b := 6) (y := 20325575) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 486068640 :=
  block_add (b := 6) (y := 19892070) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 505524390 :=
  block_add (b := 6) (y := 19455750) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 524543820 :=
  block_add (b := 6) (y := 19019430) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 543126930 :=
  block_add (b := 6) (y := 18583110) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 561273720 :=
  block_add (b := 6) (y := 18146790) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 578984190 :=
  block_add (b := 6) (y := 17710470) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 596258340 :=
  block_add (b := 6) (y := 17274150) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 613096170 :=
  block_add (b := 6) (y := 16837830) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 629497680 :=
  block_add (b := 6) (y := 16401510) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 645462874 :=
  block_add (b := 6) (y := 15965194) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 660991940 :=
  block_add (b := 6) (y := 15529066) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 676085516 :=
  block_add (b := 6) (y := 15093576) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 690744845 :=
  block_add (b := 6) (y := 14659329) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 704971790 :=
  block_add (b := 6) (y := 14226945) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 718768575 :=
  block_add (b := 6) (y := 13796785) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 732137950 :=
  block_add (b := 6) (y := 13369375) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 745083112 :=
  block_add (b := 6) (y := 12945162) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 757607631 :=
  block_add (b := 6) (y := 12524519) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 769715467 :=
  block_add (b := 6) (y := 12107836) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 781410940 :=
  block_add (b := 6) (y := 11695473) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 792698680 :=
  block_add (b := 6) (y := 11287740) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 803583665 :=
  block_add (b := 6) (y := 10884985) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 814071168 :=
  block_add (b := 6) (y := 10487503) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 824166697 :=
  block_add (b := 6) (y := 10095529) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 833876084 :=
  block_add (b := 6) (y := 9709387) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 843205356 :=
  block_add (b := 6) (y := 9329272) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 852160780 :=
  block_add (b := 6) (y := 8955424) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 860748864 :=
  block_add (b := 6) (y := 8588084) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 868976301 :=
  block_add (b := 6) (y := 8227437) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 876849965 :=
  block_add (b := 6) (y := 7873664) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 884376920 :=
  block_add (b := 6) (y := 7526955) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 891564397 :=
  block_add (b := 6) (y := 7187477) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 898419761 :=
  block_add (b := 6) (y := 6855364) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 904950529 :=
  block_add (b := 6) (y := 6530768) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 911164342 :=
  block_add (b := 6) (y := 6213813) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 917068979 :=
  block_add (b := 6) (y := 5904637) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 922672301 :=
  block_add (b := 6) (y := 5603322) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 927982279 :=
  block_add (b := 6) (y := 5309978) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 933006978 :=
  block_add (b := 6) (y := 5024699) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 937754529 :=
  block_add (b := 6) (y := 4747551) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 942233116 :=
  block_add (b := 6) (y := 4478587) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 946451032 :=
  block_add (b := 6) (y := 4217916) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 950416559 :=
  block_add (b := 6) (y := 3965527) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 954138065 :=
  block_add (b := 6) (y := 3721506) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 957623896 :=
  block_add (b := 6) (y := 3485831) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 960882457 :=
  block_add (b := 6) (y := 3258561) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 963922158 :=
  block_add (b := 6) (y := 3039701) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 966751410 :=
  block_add (b := 6) (y := 2829252) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 969378617 :=
  block_add (b := 6) (y := 2627207) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 971812126 :=
  block_add (b := 6) (y := 2433509) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 974060309 :=
  block_add (b := 6) (y := 2248183) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 976131488 :=
  block_add (b := 6) (y := 2071179) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 978033921 :=
  block_add (b := 6) (y := 1902433) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 979775817 :=
  block_add (b := 6) (y := 1741896) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 981365332 :=
  block_add (b := 6) (y := 1589515) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 982810524 :=
  block_add (b := 6) (y := 1445192) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 984119390 :=
  block_add (b := 6) (y := 1308866) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 985299819 :=
  block_add (b := 6) (y := 1180429) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 986359584 :=
  block_add (b := 6) (y := 1059765) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 987306354 :=
  block_add (b := 6) (y := 946770) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 988147681 :=
  block_add (b := 6) (y := 841327) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 988890953 :=
  block_add (b := 6) (y := 743272) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 989543417 :=
  block_add (b := 6) (y := 652464) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 990112165 :=
  block_add (b := 6) (y := 568748) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 990604116 :=
  block_add (b := 6) (y := 491951) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 991025988 :=
  block_add (b := 6) (y := 421872) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 991384307 :=
  block_add (b := 6) (y := 358319) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 991685350 :=
  block_add (b := 6) (y := 301043) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 991935190 :=
  block_add (b := 6) (y := 249840) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 992139621 :=
  block_add (b := 6) (y := 204431) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 992304180 :=
  block_add (b := 6) (y := 164559) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 992434133 :=
  block_add (b := 6) (y := 129953) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 992534472 :=
  block_add (b := 6) (y := 100339) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 992609837 :=
  block_add (b := 6) (y := 75365) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 992664583 :=
  block_add (b := 6) (y := 54746) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 992702712 :=
  block_add (b := 6) (y := 38129) prefix_672 (by decide +kernel)
private lemma prefix_679 : total fastGrade 679 = 992707707 :=
  block_add (b := 1) (y := 4995) prefix_678 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 679 ≤ 992707707 := by
  change (∑ q ∈ range 679, ∑ u ∈ range (717 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 219)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 679, ∑ u ∈ range (717 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 679 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 992707707 := prefix_679
end Koala7000.ScalarCore
