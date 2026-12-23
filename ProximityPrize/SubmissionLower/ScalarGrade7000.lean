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
  wedge q (q+1) (902-q-u) - wedge q (q+1) (276-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (276-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (902-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 127 (q+1)) 277 - wedge q (low 127 (q+1)) (276-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 127 (q+1)
  let m := min q 276 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (277-2*i) - min (q+1-i) (276-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (276-u-2*i) ≤ b ∧ b < min (q+1-i) (277-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (277-2*i) - min (q+1-i) (276-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (902 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (902 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 34846 :=
  block_add (b := 6) (y := 34846) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 224861 :=
  block_add (b := 6) (y := 190015) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 699105 :=
  block_add (b := 6) (y := 474244) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1582750 :=
  block_add (b := 6) (y := 883645) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 2997080 :=
  block_add (b := 6) (y := 1414330) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 5059491 :=
  block_add (b := 6) (y := 2062411) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 7883491 :=
  block_add (b := 6) (y := 2824000) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 11578700 :=
  block_add (b := 6) (y := 3695209) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 16250850 :=
  block_add (b := 6) (y := 4672150) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 22001785 :=
  block_add (b := 6) (y := 5750935) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 28929461 :=
  block_add (b := 6) (y := 6927676) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 37127946 :=
  block_add (b := 6) (y := 8198485) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 46687420 :=
  block_add (b := 6) (y := 9559474) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 57694175 :=
  block_add (b := 6) (y := 11006755) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 70230615 :=
  block_add (b := 6) (y := 12536440) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 84375256 :=
  block_add (b := 6) (y := 14144641) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 100202726 :=
  block_add (b := 6) (y := 15827470) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 117783765 :=
  block_add (b := 6) (y := 17581039) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 137185225 :=
  block_add (b := 6) (y := 19401460) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 158470070 :=
  block_add (b := 6) (y := 21284845) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 181697376 :=
  block_add (b := 6) (y := 23227306) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 206904978 :=
  block_add (b := 6) (y := 25207602) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 234055805 :=
  block_add (b := 6) (y := 27150827) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 263095326 :=
  block_add (b := 6) (y := 29039521) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 293969234 :=
  block_add (b := 6) (y := 30873908) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 326606604 :=
  block_add (b := 6) (y := 32637370) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 360867937 :=
  block_add (b := 6) (y := 34261333) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 396600880 :=
  block_add (b := 6) (y := 35732943) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 433657166 :=
  block_add (b := 6) (y := 37056286) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 471892493 :=
  block_add (b := 6) (y := 38235327) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 511166518 :=
  block_add (b := 6) (y := 39274025) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 551342770 :=
  block_add (b := 6) (y := 40176252) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 592288693 :=
  block_add (b := 6) (y := 40945923) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 633875659 :=
  block_add (b := 6) (y := 41586966) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 675978928 :=
  block_add (b := 6) (y := 42103269) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 718477606 :=
  block_add (b := 6) (y := 42498678) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 761254699 :=
  block_add (b := 6) (y := 42777093) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 804197131 :=
  block_add (b := 6) (y := 42942432) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 847195714 :=
  block_add (b := 6) (y := 42998583) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 890145148 :=
  block_add (b := 6) (y := 42949434) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 932944021 :=
  block_add (b := 6) (y := 42798873) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 975494809 :=
  block_add (b := 6) (y := 42550788) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 1017703876 :=
  block_add (b := 6) (y := 42209067) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 1059481474 :=
  block_add (b := 6) (y := 41777598) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 1100741743 :=
  block_add (b := 6) (y := 41260269) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 1141402711 :=
  block_add (b := 6) (y := 40660968) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 1181393194 :=
  block_add (b := 6) (y := 39990483) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 1220693305 :=
  block_add (b := 6) (y := 39300111) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 1259303044 :=
  block_add (b := 6) (y := 38609739) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 1297222411 :=
  block_add (b := 6) (y := 37919367) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 1334451406 :=
  block_add (b := 6) (y := 37228995) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 1370990029 :=
  block_add (b := 6) (y := 36538623) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 1406838280 :=
  block_add (b := 6) (y := 35848251) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 1441996159 :=
  block_add (b := 6) (y := 35157879) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 1476463666 :=
  block_add (b := 6) (y := 34467507) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 1510240801 :=
  block_add (b := 6) (y := 33777135) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 1543327564 :=
  block_add (b := 6) (y := 33086763) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 1575723955 :=
  block_add (b := 6) (y := 32396391) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 1607429978 :=
  block_add (b := 6) (y := 31706023) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 1638445821 :=
  block_add (b := 6) (y := 31015843) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 1668772240 :=
  block_add (b := 6) (y := 30326419) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 1698410639 :=
  block_add (b := 6) (y := 29638399) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 1727362951 :=
  block_add (b := 6) (y := 28952312) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 1755631513 :=
  block_add (b := 6) (y := 28268562) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 1783219284 :=
  block_add (b := 6) (y := 27587771) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 1810129628 :=
  block_add (b := 6) (y := 26910344) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 1836366334 :=
  block_add (b := 6) (y := 26236706) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 1861933630 :=
  block_add (b := 6) (y := 25567296) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 1886836137 :=
  block_add (b := 6) (y := 24902507) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 1911078849 :=
  block_add (b := 6) (y := 24242712) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 1934667119 :=
  block_add (b := 6) (y := 23588270) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 1957606641 :=
  block_add (b := 6) (y := 22939522) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 1979903449 :=
  block_add (b := 6) (y := 22296808) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 2001563837 :=
  block_add (b := 6) (y := 21660388) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 2022594439 :=
  block_add (b := 6) (y := 21030602) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 2043002169 :=
  block_add (b := 6) (y := 20407730) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 2062794168 :=
  block_add (b := 6) (y := 19791999) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 2081977864 :=
  block_add (b := 6) (y := 19183696) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 2100560929 :=
  block_add (b := 6) (y := 18583065) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 2118551237 :=
  block_add (b := 6) (y := 17990308) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 2135956886 :=
  block_add (b := 6) (y := 17405649) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 2152786212 :=
  block_add (b := 6) (y := 16829326) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 2169047718 :=
  block_add (b := 6) (y := 16261506) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 2184750090 :=
  block_add (b := 6) (y := 15702372) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 2199902204 :=
  block_add (b := 6) (y := 15152114) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 2214513104 :=
  block_add (b := 6) (y := 14610900) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 2228591975 :=
  block_add (b := 6) (y := 14078871) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 2242148160 :=
  block_add (b := 6) (y := 13556185) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 2255191119 :=
  block_add (b := 6) (y := 13042959) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 2267730478 :=
  block_add (b := 6) (y := 12539359) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 2279775972 :=
  block_add (b := 6) (y := 12045494) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 2291337417 :=
  block_add (b := 6) (y := 11561445) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 2302424768 :=
  block_add (b := 6) (y := 11087351) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 2313048072 :=
  block_add (b := 6) (y := 10623304) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 2323217440 :=
  block_add (b := 6) (y := 10169368) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 2332943089 :=
  block_add (b := 6) (y := 9725649) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 2342235293 :=
  block_add (b := 6) (y := 9292204) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 2351104367 :=
  block_add (b := 6) (y := 8869074) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 2359560752 :=
  block_add (b := 6) (y := 8456385) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 2367614855 :=
  block_add (b := 6) (y := 8054103) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 2375277191 :=
  block_add (b := 6) (y := 7662336) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 2382558237 :=
  block_add (b := 6) (y := 7281046) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 2389468553 :=
  block_add (b := 6) (y := 6910316) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 2396018709 :=
  block_add (b := 6) (y := 6550156) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 2402219276 :=
  block_add (b := 6) (y := 6200567) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 2408080824 :=
  block_add (b := 6) (y := 5861548) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 2413613924 :=
  block_add (b := 6) (y := 5533100) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 2418829146 :=
  block_add (b := 6) (y := 5215222) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 2423737026 :=
  block_add (b := 6) (y := 4907880) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 2428348044 :=
  block_add (b := 6) (y := 4611018) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 2432672727 :=
  block_add (b := 6) (y := 4324683) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 2436721482 :=
  block_add (b := 6) (y := 4048755) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 2440504687 :=
  block_add (b := 6) (y := 3783205) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 2444032702 :=
  block_add (b := 6) (y := 3528015) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 2447315770 :=
  block_add (b := 6) (y := 3283068) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 2450364089 :=
  block_add (b := 6) (y := 3048319) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 2453187766 :=
  block_add (b := 6) (y := 2823677) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 2455796839 :=
  block_add (b := 6) (y := 2609073) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 2458201212 :=
  block_add (b := 6) (y := 2404373) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 2460410727 :=
  block_add (b := 6) (y := 2209515) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 2462435091 :=
  block_add (b := 6) (y := 2024364) prefix_720 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 2464283869 :=
  block_add (b := 6) (y := 1848778) prefix_726 (by decide +kernel)
private lemma prefix_738 : total fastGrade 738 = 2465966533 :=
  block_add (b := 6) (y := 1682664) prefix_732 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 2467492401 :=
  block_add (b := 6) (y := 1525868) prefix_738 (by decide +kernel)
private lemma prefix_750 : total fastGrade 750 = 2468870630 :=
  block_add (b := 6) (y := 1378229) prefix_744 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 2470110236 :=
  block_add (b := 6) (y := 1239606) prefix_750 (by decide +kernel)
private lemma prefix_762 : total fastGrade 762 = 2471220067 :=
  block_add (b := 6) (y := 1109831) prefix_756 (by decide +kernel)
private lemma prefix_768 : total fastGrade 768 = 2472208781 :=
  block_add (b := 6) (y := 988714) prefix_762 (by decide +kernel)
private lemma prefix_774 : total fastGrade 774 = 2473084853 :=
  block_add (b := 6) (y := 876072) prefix_768 (by decide +kernel)
private lemma prefix_780 : total fastGrade 780 = 2473856549 :=
  block_add (b := 6) (y := 771696) prefix_774 (by decide +kernel)
private lemma prefix_786 : total fastGrade 786 = 2474531943 :=
  block_add (b := 6) (y := 675394) prefix_780 (by decide +kernel)
private lemma prefix_792 : total fastGrade 792 = 2475118854 :=
  block_add (b := 6) (y := 586911) prefix_786 (by decide +kernel)
private lemma prefix_798 : total fastGrade 798 = 2475624840 :=
  block_add (b := 6) (y := 505986) prefix_792 (by decide +kernel)
private lemma prefix_804 : total fastGrade 804 = 2476057255 :=
  block_add (b := 6) (y := 432415) prefix_798 (by decide +kernel)
private lemma prefix_810 : total fastGrade 810 = 2476423144 :=
  block_add (b := 6) (y := 365889) prefix_804 (by decide +kernel)
private lemma prefix_816 : total fastGrade 816 = 2476729331 :=
  block_add (b := 6) (y := 306187) prefix_810 (by decide +kernel)
private lemma prefix_822 : total fastGrade 822 = 2476982300 :=
  block_add (b := 6) (y := 252969) prefix_816 (by decide +kernel)
private lemma prefix_828 : total fastGrade 828 = 2477188309 :=
  block_add (b := 6) (y := 206009) prefix_822 (by decide +kernel)
private lemma prefix_834 : total fastGrade 834 = 2477353257 :=
  block_add (b := 6) (y := 164948) prefix_828 (by decide +kernel)
private lemma prefix_840 : total fastGrade 840 = 2477482736 :=
  block_add (b := 6) (y := 129479) prefix_834 (by decide +kernel)
private lemma prefix_846 : total fastGrade 846 = 2477582019 :=
  block_add (b := 6) (y := 99283) prefix_840 (by decide +kernel)
private lemma prefix_852 : total fastGrade 852 = 2477656020 :=
  block_add (b := 6) (y := 74001) prefix_846 (by decide +kernel)
private lemma prefix_854 : total fastGrade 854 = 2477675856 :=
  block_add (b := 2) (y := 19836) prefix_852 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 854 ≤ 2477675856 := by
  change (∑ q ∈ range 854, ∑ u ∈ range (902 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 276)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 854, ∑ u ∈ range (902 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 854 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 2477675856 := prefix_854
end Koala7000.ScalarCore
