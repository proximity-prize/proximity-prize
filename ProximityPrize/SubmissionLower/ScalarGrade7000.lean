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
  wedge q (q+1) (835-q-u) - wedge q (q+1) (255-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (255-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (835-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 118 (q+1)) 256 - wedge q (low 118 (q+1)) (255-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 118 (q+1)
  let m := min q 255 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (256-2*i) - min (q+1-i) (255-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (255-u-2*i) ≤ b ∧ b < min (q+1-i) (256-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (256-2*i) - min (q+1-i) (255-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (835 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (835 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 32270 :=
  block_add (b := 6) (y := 32270) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 208117 :=
  block_add (b := 6) (y := 175847) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 646665 :=
  block_add (b := 6) (y := 438548) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1463150 :=
  block_add (b := 6) (y := 816485) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 2768920 :=
  block_add (b := 6) (y := 1305770) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 4671435 :=
  block_add (b := 6) (y := 1902515) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 7274267 :=
  block_add (b := 6) (y := 2602832) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 10677100 :=
  block_add (b := 6) (y := 3402833) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 14975730 :=
  block_add (b := 6) (y := 4298630) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 20262065 :=
  block_add (b := 6) (y := 5286335) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 26624125 :=
  block_add (b := 6) (y := 6362060) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 34146042 :=
  block_add (b := 6) (y := 7521917) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 42908060 :=
  block_add (b := 6) (y := 8762018) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 52986535 :=
  block_add (b := 6) (y := 10078475) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 64453935 :=
  block_add (b := 6) (y := 11467400) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 77378840 :=
  block_add (b := 6) (y := 12924905) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 91825942 :=
  block_add (b := 6) (y := 14447102) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 107856045 :=
  block_add (b := 6) (y := 16030103) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 125526065 :=
  block_add (b := 6) (y := 17670020) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 144887185 :=
  block_add (b := 6) (y := 19361120) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 165939312 :=
  block_add (b := 6) (y := 21052127) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 188633554 :=
  block_add (b := 6) (y := 22694242) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 212919382 :=
  block_add (b := 6) (y := 24285828) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 238730880 :=
  block_add (b := 6) (y := 25811498) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 265938682 :=
  block_add (b := 6) (y := 27207802) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 294401761 :=
  block_add (b := 6) (y := 28463079) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 323983131 :=
  block_add (b := 6) (y := 29581370) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 354549782 :=
  block_add (b := 6) (y := 30566651) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 385972579 :=
  block_add (b := 6) (y := 31422797) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 418126347 :=
  block_add (b := 6) (y := 32153768) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 450889786 :=
  block_add (b := 6) (y := 32763439) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 484145448 :=
  block_add (b := 6) (y := 33255662) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 517779821 :=
  block_add (b := 6) (y := 33634373) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 551683285 :=
  block_add (b := 6) (y := 33903464) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 585750108 :=
  block_add (b := 6) (y := 34066823) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 619878446 :=
  block_add (b := 6) (y := 34128338) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 653970343 :=
  block_add (b := 6) (y := 34091897) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 687931731 :=
  block_add (b := 6) (y := 33961388) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 721672430 :=
  block_add (b := 6) (y := 33740699) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 755106145 :=
  block_add (b := 6) (y := 33433715) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 788150445 :=
  block_add (b := 6) (y := 33044300) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 820726808 :=
  block_add (b := 6) (y := 32576363) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 852760929 :=
  block_add (b := 6) (y := 32034121) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 884207853 :=
  block_add (b := 6) (y := 31446924) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 915064305 :=
  block_add (b := 6) (y := 30856452) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 945330285 :=
  block_add (b := 6) (y := 30265980) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 975005793 :=
  block_add (b := 6) (y := 29675508) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 1004090829 :=
  block_add (b := 6) (y := 29085036) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 1032585393 :=
  block_add (b := 6) (y := 28494564) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 1060489485 :=
  block_add (b := 6) (y := 27904092) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 1087803105 :=
  block_add (b := 6) (y := 27313620) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 1114526253 :=
  block_add (b := 6) (y := 26723148) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 1140658929 :=
  block_add (b := 6) (y := 26132676) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 1166201133 :=
  block_add (b := 6) (y := 25542204) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 1191152889 :=
  block_add (b := 6) (y := 24951756) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 1215514524 :=
  block_add (b := 6) (y := 24361635) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 1239286841 :=
  block_add (b := 6) (y := 23772317) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 1262471335 :=
  block_add (b := 6) (y := 23184494) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 1285070047 :=
  block_add (b := 6) (y := 22598712) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 1307085407 :=
  block_add (b := 6) (y := 22015360) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 1328520383 :=
  block_add (b := 6) (y := 21434976) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 1349378417 :=
  block_add (b := 6) (y := 20858034) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 1369663318 :=
  block_add (b := 6) (y := 20284901) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 1389379315 :=
  block_add (b := 6) (y := 19715997) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 1408531014 :=
  block_add (b := 6) (y := 19151699) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 1427123388 :=
  block_add (b := 6) (y := 18592374) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 1445161747 :=
  block_add (b := 6) (y := 18038359) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 1462651685 :=
  block_add (b := 6) (y := 17489938) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 1479599152 :=
  block_add (b := 6) (y := 16947467) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 1496010385 :=
  block_add (b := 6) (y := 16411233) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 1511891840 :=
  block_add (b := 6) (y := 15881455) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 1527250293 :=
  block_add (b := 6) (y := 15358453) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 1542092744 :=
  block_add (b := 6) (y := 14842451) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 1556426406 :=
  block_add (b := 6) (y := 14333662) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 1570258748 :=
  block_add (b := 6) (y := 13832342) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 1583597432 :=
  block_add (b := 6) (y := 13338684) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 1596450311 :=
  block_add (b := 6) (y := 12852879) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 1608825433 :=
  block_add (b := 6) (y := 12375122) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 1620731014 :=
  block_add (b := 6) (y := 11905581) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 1632175438 :=
  block_add (b := 6) (y := 11444424) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 1643167257 :=
  block_add (b := 6) (y := 10991819) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 1653715143 :=
  block_add (b := 6) (y := 10547886) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 1663827904 :=
  block_add (b := 6) (y := 10112761) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 1673514489 :=
  block_add (b := 6) (y := 9686585) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 1682783969 :=
  block_add (b := 6) (y := 9269480) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 1691645487 :=
  block_add (b := 6) (y := 8861518) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 1700108322 :=
  block_add (b := 6) (y := 8462835) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 1708181818 :=
  block_add (b := 6) (y := 8073496) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 1715875414 :=
  block_add (b := 6) (y := 7693596) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 1723198591 :=
  block_add (b := 6) (y := 7323177) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 1730160950 :=
  block_add (b := 6) (y := 6962359) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 1736772097 :=
  block_add (b := 6) (y := 6611147) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 1743041679 :=
  block_add (b := 6) (y := 6269582) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 1748979424 :=
  block_add (b := 6) (y := 5937745) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 1754595089 :=
  block_add (b := 6) (y := 5615665) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 1759898402 :=
  block_add (b := 6) (y := 5303313) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 1764899137 :=
  block_add (b := 6) (y := 5000735) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 1769607082 :=
  block_add (b := 6) (y := 4707945) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 1774032024 :=
  block_add (b := 6) (y := 4424942) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 1778183719 :=
  block_add (b := 6) (y := 4151695) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 1782071901 :=
  block_add (b := 6) (y := 3888182) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 1785706322 :=
  block_add (b := 6) (y := 3634421) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 1789096635 :=
  block_add (b := 6) (y := 3390313) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 1792252527 :=
  block_add (b := 6) (y := 3155892) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 1795183572 :=
  block_add (b := 6) (y := 2931045) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 1797899291 :=
  block_add (b := 6) (y := 2715719) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 1800409191 :=
  block_add (b := 6) (y := 2509900) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 1802722622 :=
  block_add (b := 6) (y := 2313431) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 1804848928 :=
  block_add (b := 6) (y := 2126306) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 1806797298 :=
  block_add (b := 6) (y := 1948370) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 1808576855 :=
  block_add (b := 6) (y := 1779557) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 1810196610 :=
  block_add (b := 6) (y := 1619755) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 1811665437 :=
  block_add (b := 6) (y := 1468827) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 1812992073 :=
  block_add (b := 6) (y := 1326636) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 1814185139 :=
  block_add (b := 6) (y := 1193066) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 1815253103 :=
  block_add (b := 6) (y := 1067964) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 1816204265 :=
  block_add (b := 6) (y := 951162) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 1817046757 :=
  block_add (b := 6) (y := 842492) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 1817788538 :=
  block_add (b := 6) (y := 741781) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 1818437351 :=
  block_add (b := 6) (y := 648813) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 1819000778 :=
  block_add (b := 6) (y := 563427) prefix_720 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 1819486142 :=
  block_add (b := 6) (y := 485364) prefix_726 (by decide +kernel)
private lemma prefix_738 : total fastGrade 738 = 1819900514 :=
  block_add (b := 6) (y := 414372) prefix_732 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 1820250761 :=
  block_add (b := 6) (y := 350247) prefix_738 (by decide +kernel)
private lemma prefix_750 : total fastGrade 750 = 1820543442 :=
  block_add (b := 6) (y := 292681) prefix_744 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 1820784894 :=
  block_add (b := 6) (y := 241452) prefix_750 (by decide +kernel)
private lemma prefix_762 : total fastGrade 762 = 1820981115 :=
  block_add (b := 6) (y := 196221) prefix_756 (by decide +kernel)
private lemma prefix_768 : total fastGrade 768 = 1821137872 :=
  block_add (b := 6) (y := 156757) prefix_762 (by decide +kernel)
private lemma prefix_774 : total fastGrade 774 = 1821260578 :=
  block_add (b := 6) (y := 122706) prefix_768 (by decide +kernel)
private lemma prefix_780 : total fastGrade 780 = 1821354329 :=
  block_add (b := 6) (y := 93751) prefix_774 (by decide +kernel)
private lemma prefix_786 : total fastGrade 786 = 1821423893 :=
  block_add (b := 6) (y := 69564) prefix_780 (by decide +kernel)
private lemma prefix_791 : total fastGrade 791 = 1821466579 :=
  block_add (b := 5) (y := 42686) prefix_786 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 791 ≤ 1821466579 := by
  change (∑ q ∈ range 791, ∑ u ∈ range (835 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 255)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 791, ∑ u ∈ range (835 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 791 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 1821466579 := prefix_791
end Koala7000.ScalarCore
