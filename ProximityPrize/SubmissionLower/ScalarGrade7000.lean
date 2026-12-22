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
  wedge q (q+1) (772-q-u) - wedge q (q+1) (236-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (236-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (772-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 109 (q+1)) 237 - wedge q (low 109 (q+1)) (236-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 109 (q+1)
  let m := min q 236 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (237-2*i) - min (q+1-i) (236-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (236-u-2*i) ≤ b ∧ b < min (q+1-i) (237-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (237-2*i) - min (q+1-i) (236-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (772 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (772 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 29806 :=
  block_add (b := 6) (y := 29806) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 192101 :=
  block_add (b := 6) (y := 162295) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 596505 :=
  block_add (b := 6) (y := 404404) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1348750 :=
  block_add (b := 6) (y := 752245) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 2550680 :=
  block_add (b := 6) (y := 1201930) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 4300251 :=
  block_add (b := 6) (y := 1749571) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 6691531 :=
  block_add (b := 6) (y := 2391280) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 9814700 :=
  block_add (b := 6) (y := 3123169) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 13756050 :=
  block_add (b := 6) (y := 3941350) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 18597985 :=
  block_add (b := 6) (y := 4841935) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 24419021 :=
  block_add (b := 6) (y := 5821036) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 31293786 :=
  block_add (b := 6) (y := 6874765) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 39293020 :=
  block_add (b := 6) (y := 7999234) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 48483575 :=
  block_add (b := 6) (y := 9190555) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 58928415 :=
  block_add (b := 6) (y := 10444840) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 70686616 :=
  block_add (b := 6) (y := 11758201) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 83813366 :=
  block_add (b := 6) (y := 13126750) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 98359965 :=
  block_add (b := 6) (y := 14546599) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 114358992 :=
  block_add (b := 6) (y := 15999027) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 131778632 :=
  block_add (b := 6) (y := 17419640) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 150572130 :=
  block_add (b := 6) (y := 18793498) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 170688824 :=
  block_add (b := 6) (y := 20116694) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 192027457 :=
  block_add (b := 6) (y := 21338633) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 214457292 :=
  block_add (b := 6) (y := 22429835) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 237851266 :=
  block_add (b := 6) (y := 23393974) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 262086290 :=
  block_add (b := 6) (y := 24235024) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 287043177 :=
  block_add (b := 6) (y := 24956887) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 312606691 :=
  block_add (b := 6) (y := 25563514) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 338665442 :=
  block_add (b := 6) (y := 26058751) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 365111940 :=
  block_add (b := 6) (y := 26446498) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 391842613 :=
  block_add (b := 6) (y := 26730673) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 418757777 :=
  block_add (b := 6) (y := 26915164) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 445761636 :=
  block_add (b := 6) (y := 27003859) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 472762282 :=
  block_add (b := 6) (y := 27000646) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 499671695 :=
  block_add (b := 6) (y := 26909413) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 526405743 :=
  block_add (b := 6) (y := 26734048) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 552884172 :=
  block_add (b := 6) (y := 26478429) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 579030601 :=
  block_add (b := 6) (y := 26146429) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 604772561 :=
  block_add (b := 6) (y := 25741960) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 630042661 :=
  block_add (b := 6) (y := 25270100) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 654807772 :=
  block_add (b := 6) (y := 24765111) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 679066687 :=
  block_add (b := 6) (y := 24258915) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 702819406 :=
  block_add (b := 6) (y := 23752719) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 726065929 :=
  block_add (b := 6) (y := 23246523) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 748806256 :=
  block_add (b := 6) (y := 22740327) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 771040387 :=
  block_add (b := 6) (y := 22234131) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 792768322 :=
  block_add (b := 6) (y := 21727935) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 813990061 :=
  block_add (b := 6) (y := 21221739) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 834705604 :=
  block_add (b := 6) (y := 20715543) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 854914951 :=
  block_add (b := 6) (y := 20209347) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 874618148 :=
  block_add (b := 6) (y := 19703197) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 893815603 :=
  block_add (b := 6) (y := 19197455) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 912508216 :=
  block_add (b := 6) (y := 18692613) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 930697597 :=
  block_add (b := 6) (y := 18189381) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 948385779 :=
  block_add (b := 6) (y := 17688182) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 965575330 :=
  block_add (b := 6) (y := 17189551) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 982269219 :=
  block_add (b := 6) (y := 16693889) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 998470887 :=
  block_add (b := 6) (y := 16201668) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 1014184178 :=
  block_add (b := 6) (y := 15713291) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 1029413305 :=
  block_add (b := 6) (y := 15229127) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 1044162841 :=
  block_add (b := 6) (y := 14749536) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 1058437697 :=
  block_add (b := 6) (y := 14274856) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 1072243125 :=
  block_add (b := 6) (y := 13805428) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 1085584662 :=
  block_add (b := 6) (y := 13341537) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 1098468116 :=
  block_add (b := 6) (y := 12883454) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 1110899602 :=
  block_add (b := 6) (y := 12431486) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 1122885458 :=
  block_add (b := 6) (y := 11985856) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 1134432259 :=
  block_add (b := 6) (y := 11546801) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 1145546850 :=
  block_add (b := 6) (y := 11114591) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 1156236247 :=
  block_add (b := 6) (y := 10689397) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 1166507678 :=
  block_add (b := 6) (y := 10271431) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 1176368556 :=
  block_add (b := 6) (y := 9860878) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 1185826481 :=
  block_add (b := 6) (y := 9457925) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 1194889217 :=
  block_add (b := 6) (y := 9062736) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 1203564664 :=
  block_add (b := 6) (y := 8675447) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 1211860898 :=
  block_add (b := 6) (y := 8296234) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 1219786100 :=
  block_add (b := 6) (y := 7925202) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 1227348572 :=
  block_add (b := 6) (y := 7562472) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 1234556753 :=
  block_add (b := 6) (y := 7208181) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 1241419167 :=
  block_add (b := 6) (y := 6862414) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 1247944429 :=
  block_add (b := 6) (y := 6525262) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 1254141254 :=
  block_add (b := 6) (y := 6196825) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 1260018421 :=
  block_add (b := 6) (y := 5877167) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 1265584753 :=
  block_add (b := 6) (y := 5566332) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 1270849191 :=
  block_add (b := 6) (y := 5264438) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 1275820652 :=
  block_add (b := 6) (y := 4971461) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 1280508151 :=
  block_add (b := 6) (y := 4687499) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 1284920677 :=
  block_add (b := 6) (y := 4412526) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 1289067273 :=
  block_add (b := 6) (y := 4146596) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 1292956998 :=
  block_add (b := 6) (y := 3889725) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 1296598910 :=
  block_add (b := 6) (y := 3641912) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 1300002068 :=
  block_add (b := 6) (y := 3403158) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 1303175493 :=
  block_add (b := 6) (y := 3173425) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 1306128182 :=
  block_add (b := 6) (y := 2952689) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 1308869155 :=
  block_add (b := 6) (y := 2740973) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 1311407329 :=
  block_add (b := 6) (y := 2538174) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 1313751592 :=
  block_add (b := 6) (y := 2344263) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 1315910801 :=
  block_add (b := 6) (y := 2159209) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 1317893705 :=
  block_add (b := 6) (y := 1982904) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 1319709009 :=
  block_add (b := 6) (y := 1815304) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 1321365305 :=
  block_add (b := 6) (y := 1656296) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 1322871129 :=
  block_add (b := 6) (y := 1505824) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 1324234854 :=
  block_add (b := 6) (y := 1363725) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 1325464794 :=
  block_add (b := 6) (y := 1229940) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 1326569110 :=
  block_add (b := 6) (y := 1104316) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 1327555850 :=
  block_add (b := 6) (y := 986740) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 1328432886 :=
  block_add (b := 6) (y := 877036) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 1329207954 :=
  block_add (b := 6) (y := 775068) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 1329888626 :=
  block_add (b := 6) (y := 680672) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 1330482287 :=
  block_add (b := 6) (y := 593661) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 1330996137 :=
  block_add (b := 6) (y := 513850) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 1331437158 :=
  block_add (b := 6) (y := 441021) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 1331812097 :=
  block_add (b := 6) (y := 374939) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 1332127509 :=
  block_add (b := 6) (y := 315412) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 1332389629 :=
  block_add (b := 6) (y := 262120) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 1332604486 :=
  block_add (b := 6) (y := 214857) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 1332777797 :=
  block_add (b := 6) (y := 173311) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 1332915032 :=
  block_add (b := 6) (y := 137235) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 1333021307 :=
  block_add (b := 6) (y := 106275) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 1333101458 :=
  block_add (b := 6) (y := 80151) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 1333159981 :=
  block_add (b := 6) (y := 58523) prefix_720 (by decide +kernel)
private lemma prefix_731 : total fastGrade 731 = 1333195233 :=
  block_add (b := 5) (y := 35252) prefix_726 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 731 ≤ 1333195233 := by
  change (∑ q ∈ range 731, ∑ u ∈ range (772 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 236)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 731, ∑ u ∈ range (772 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 731 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 1333195233 := prefix_731
end Koala7000.ScalarCore
