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
  wedge q (q+1) (1083-q-u) - wedge q (q+1) (331-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (331-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (1083-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 152 (q+1)) 332 - wedge q (low 152 (q+1)) (331-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 152 (q+1)
  let m := min q 331 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (332-2*i) - min (q+1-i) (331-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (331-u-2*i) ≤ b ∧ b < min (q+1-i) (332-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (332-2*i) - min (q+1-i) (331-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (1083 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (1083 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 41902 :=
  block_add (b := 6) (y := 41902) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 270725 :=
  block_add (b := 6) (y := 228823) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 842745 :=
  block_add (b := 6) (y := 572020) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1910350 :=
  block_add (b := 6) (y := 1067605) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 3622040 :=
  block_add (b := 6) (y := 1711690) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 6122427 :=
  block_add (b := 6) (y := 2500387) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 9552235 :=
  block_add (b := 6) (y := 3429808) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 14048300 :=
  block_add (b := 6) (y := 4496065) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 19743570 :=
  block_add (b := 6) (y := 5695270) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 26767105 :=
  block_add (b := 6) (y := 7023535) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 35244077 :=
  block_add (b := 6) (y := 8476972) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 45295770 :=
  block_add (b := 6) (y := 10051693) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 57039580 :=
  block_add (b := 6) (y := 11743810) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 70589015 :=
  block_add (b := 6) (y := 13549435) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 86053695 :=
  block_add (b := 6) (y := 15464680) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 103539352 :=
  block_add (b := 6) (y := 17485657) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 123147830 :=
  block_add (b := 6) (y := 19608478) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 144977085 :=
  block_add (b := 6) (y := 21829255) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 169121185 :=
  block_add (b := 6) (y := 24144100) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 195670310 :=
  block_add (b := 6) (y := 26549125) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 224710752 :=
  block_add (b := 6) (y := 29040442) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 256324915 :=
  block_add (b := 6) (y := 31614163) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 290591315 :=
  block_add (b := 6) (y := 34266400) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 327584580 :=
  block_add (b := 6) (y := 36993265) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 367375450 :=
  block_add (b := 6) (y := 39790870) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 410018825 :=
  block_add (b := 6) (y := 42643375) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 455483107 :=
  block_add (b := 6) (y := 45464282) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 503702928 :=
  block_add (b := 6) (y := 48219821) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 554613144 :=
  block_add (b := 6) (y := 50910216) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 608148831 :=
  block_add (b := 6) (y := 53535687) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 664225019 :=
  block_add (b := 6) (y := 56076188) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 722673871 :=
  block_add (b := 6) (y := 58448852) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 783311329 :=
  block_add (b := 6) (y := 60637458) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 845957478 :=
  block_add (b := 6) (y := 62646149) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 910436419 :=
  block_add (b := 6) (y := 64478941) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 976576188 :=
  block_add (b := 6) (y := 66139769) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 1044208782 :=
  block_add (b := 6) (y := 67632594) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 1113170057 :=
  block_add (b := 6) (y := 68961275) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 1183299847 :=
  block_add (b := 6) (y := 70129790) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 1254441836 :=
  block_add (b := 6) (y := 71141989) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 1326443569 :=
  block_add (b := 6) (y := 72001733) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 1399156545 :=
  block_add (b := 6) (y := 72712976) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 1472436152 :=
  block_add (b := 6) (y := 73279607) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 1546141666 :=
  block_add (b := 6) (y := 73705514) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 1620136251 :=
  block_add (b := 6) (y := 73994585) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 1694286923 :=
  block_add (b := 6) (y := 74150672) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 1768464586 :=
  block_add (b := 6) (y := 74177663) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 1842544068 :=
  block_add (b := 6) (y := 74079482) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 1916404085 :=
  block_add (b := 6) (y := 73860017) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 1989927241 :=
  block_add (b := 6) (y := 73523156) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 2063000028 :=
  block_add (b := 6) (y := 73072787) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 2135512826 :=
  block_add (b := 6) (y := 72512798) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 2207359903 :=
  block_add (b := 6) (y := 71847077) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 2278439415 :=
  block_add (b := 6) (y := 71079512) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 2348653406 :=
  block_add (b := 6) (y := 70213991) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 2417911973 :=
  block_add (b := 6) (y := 69258567) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 2486180531 :=
  block_add (b := 6) (y := 68268558) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 2553458657 :=
  block_add (b := 6) (y := 67278126) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 2619746351 :=
  block_add (b := 6) (y := 66287694) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 2685043613 :=
  block_add (b := 6) (y := 65297262) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 2749350443 :=
  block_add (b := 6) (y := 64306830) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 2812666841 :=
  block_add (b := 6) (y := 63316398) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 2874992807 :=
  block_add (b := 6) (y := 62325966) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 2936328341 :=
  block_add (b := 6) (y := 61335534) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 2996673443 :=
  block_add (b := 6) (y := 60345102) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 3056028113 :=
  block_add (b := 6) (y := 59354670) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 3114392351 :=
  block_add (b := 6) (y := 58364238) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 3171766157 :=
  block_add (b := 6) (y := 57373806) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 3228149531 :=
  block_add (b := 6) (y := 56383374) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 3283542473 :=
  block_add (b := 6) (y := 55392942) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 3337944994 :=
  block_add (b := 6) (y := 54402521) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 3391357356 :=
  block_add (b := 6) (y := 53412362) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 3443780423 :=
  block_add (b := 6) (y := 52423067) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 3495215707 :=
  block_add (b := 6) (y := 51435284) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 3545665121 :=
  block_add (b := 6) (y := 50449414) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 3595131207 :=
  block_add (b := 6) (y := 49466086) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 3643617033 :=
  block_add (b := 6) (y := 48485826) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 3691126122 :=
  block_add (b := 6) (y := 47509089) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 3737662418 :=
  block_add (b := 6) (y := 46536296) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 3783230388 :=
  block_add (b := 6) (y := 45567970) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 3827834892 :=
  block_add (b := 6) (y := 44604504) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 3871481175 :=
  block_add (b := 6) (y := 43646283) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 3914174886 :=
  block_add (b := 6) (y := 42693711) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 3955922049 :=
  block_add (b := 6) (y := 41747163) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 3996729047 :=
  block_add (b := 6) (y := 40806998) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 4036602606 :=
  block_add (b := 6) (y := 39873559) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 4075549750 :=
  block_add (b := 6) (y := 38947144) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 4113577865 :=
  block_add (b := 6) (y := 38028115) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 4150694642 :=
  block_add (b := 6) (y := 37116777) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 4186908001 :=
  block_add (b := 6) (y := 36213359) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 4222226231 :=
  block_add (b := 6) (y := 35318230) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 4256657787 :=
  block_add (b := 6) (y := 34431556) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 4290211482 :=
  block_add (b := 6) (y := 33553695) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 4322896295 :=
  block_add (b := 6) (y := 32684813) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 4354721499 :=
  block_add (b := 6) (y := 31825204) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 4385696576 :=
  block_add (b := 6) (y := 30975077) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 4415831203 :=
  block_add (b := 6) (y := 30134627) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 4445135290 :=
  block_add (b := 6) (y := 29304087) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 4473618929 :=
  block_add (b := 6) (y := 28483639) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 4501292428 :=
  block_add (b := 6) (y := 27673499) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 4528166263 :=
  block_add (b := 6) (y := 26873835) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 4554251078 :=
  block_add (b := 6) (y := 26084815) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 4579557685 :=
  block_add (b := 6) (y := 25306607) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 4604097064 :=
  block_add (b := 6) (y := 24539379) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 4627880323 :=
  block_add (b := 6) (y := 23783259) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 4650918729 :=
  block_add (b := 6) (y := 23038406) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 4673223679 :=
  block_add (b := 6) (y := 22304950) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 4694806722 :=
  block_add (b := 6) (y := 21583043) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 4715679473 :=
  block_add (b := 6) (y := 20872751) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 4735853700 :=
  block_add (b := 6) (y := 20174227) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 4755341296 :=
  block_add (b := 6) (y := 19487596) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 4774154169 :=
  block_add (b := 6) (y := 18812873) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 4792304423 :=
  block_add (b := 6) (y := 18150254) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 4809804163 :=
  block_add (b := 6) (y := 17499740) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 4826665648 :=
  block_add (b := 6) (y := 16861485) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 4842901129 :=
  block_add (b := 6) (y := 16235481) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 4858523009 :=
  block_add (b := 6) (y := 15621880) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 4873543684 :=
  block_add (b := 6) (y := 15020675) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 4887975603 :=
  block_add (b := 6) (y := 14431919) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 4901831313 :=
  block_add (b := 6) (y := 13855710) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 4915123372 :=
  block_add (b := 6) (y := 13292059) prefix_720 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 4927864345 :=
  block_add (b := 6) (y := 12740973) prefix_726 (by decide +kernel)
private lemma prefix_738 : total fastGrade 738 = 4940066882 :=
  block_add (b := 6) (y := 12202537) prefix_732 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 4951743623 :=
  block_add (b := 6) (y := 11676741) prefix_738 (by decide +kernel)
private lemma prefix_750 : total fastGrade 750 = 4962907195 :=
  block_add (b := 6) (y := 11163572) prefix_744 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 4973570270 :=
  block_add (b := 6) (y := 10663075) prefix_750 (by decide +kernel)
private lemma prefix_762 : total fastGrade 762 = 4983745525 :=
  block_add (b := 6) (y := 10175255) prefix_756 (by decide +kernel)
private lemma prefix_768 : total fastGrade 768 = 4993445621 :=
  block_add (b := 6) (y := 9700096) prefix_762 (by decide +kernel)
private lemma prefix_774 : total fastGrade 774 = 5002683180 :=
  block_add (b := 6) (y := 9237559) prefix_768 (by decide +kernel)
private lemma prefix_780 : total fastGrade 780 = 5011470849 :=
  block_add (b := 6) (y := 8787669) prefix_774 (by decide +kernel)
private lemma prefix_786 : total fastGrade 786 = 5019821278 :=
  block_add (b := 6) (y := 8350429) prefix_780 (by decide +kernel)
private lemma prefix_792 : total fastGrade 792 = 5027747032 :=
  block_add (b := 6) (y := 7925754) prefix_786 (by decide +kernel)
private lemma prefix_798 : total fastGrade 798 = 5035260667 :=
  block_add (b := 6) (y := 7513635) prefix_792 (by decide +kernel)
private lemma prefix_804 : total fastGrade 804 = 5042374662 :=
  block_add (b := 6) (y := 7113995) prefix_798 (by decide +kernel)
private lemma prefix_810 : total fastGrade 810 = 5049101527 :=
  block_add (b := 6) (y := 6726865) prefix_804 (by decide +kernel)
private lemma prefix_816 : total fastGrade 816 = 5055453646 :=
  block_add (b := 6) (y := 6352119) prefix_810 (by decide +kernel)
private lemma prefix_822 : total fastGrade 822 = 5061443347 :=
  block_add (b := 6) (y := 5989701) prefix_816 (by decide +kernel)
private lemma prefix_828 : total fastGrade 828 = 5067082959 :=
  block_add (b := 6) (y := 5639612) prefix_822 (by decide +kernel)
private lemma prefix_834 : total fastGrade 834 = 5072384637 :=
  block_add (b := 6) (y := 5301678) prefix_828 (by decide +kernel)
private lemma prefix_840 : total fastGrade 840 = 5077360568 :=
  block_add (b := 6) (y := 4975931) prefix_834 (by decide +kernel)
private lemma prefix_846 : total fastGrade 846 = 5082022735 :=
  block_add (b := 6) (y := 4662167) prefix_840 (by decide +kernel)
private lemma prefix_852 : total fastGrade 852 = 5086383122 :=
  block_add (b := 6) (y := 4360387) prefix_846 (by decide +kernel)
private lemma prefix_858 : total fastGrade 858 = 5090453566 :=
  block_add (b := 6) (y := 4070444) prefix_852 (by decide +kernel)
private lemma prefix_864 : total fastGrade 864 = 5094245797 :=
  block_add (b := 6) (y := 3792231) prefix_858 (by decide +kernel)
private lemma prefix_870 : total fastGrade 870 = 5097771450 :=
  block_add (b := 6) (y := 3525653) prefix_864 (by decide +kernel)
private lemma prefix_876 : total fastGrade 876 = 5101042046 :=
  block_add (b := 6) (y := 3270596) prefix_870 (by decide +kernel)
private lemma prefix_882 : total fastGrade 882 = 5104068947 :=
  block_add (b := 6) (y := 3026901) prefix_876 (by decide +kernel)
private lemma prefix_888 : total fastGrade 888 = 5106863379 :=
  block_add (b := 6) (y := 2794432) prefix_882 (by decide +kernel)
private lemma prefix_894 : total fastGrade 894 = 5109436452 :=
  block_add (b := 6) (y := 2573073) prefix_888 (by decide +kernel)
private lemma prefix_900 : total fastGrade 900 = 5111799118 :=
  block_add (b := 6) (y := 2362666) prefix_894 (by decide +kernel)
private lemma prefix_906 : total fastGrade 906 = 5113962161 :=
  block_add (b := 6) (y := 2163043) prefix_900 (by decide +kernel)
private lemma prefix_912 : total fastGrade 912 = 5115936197 :=
  block_add (b := 6) (y := 1974036) prefix_906 (by decide +kernel)
private lemma prefix_918 : total fastGrade 918 = 5117731674 :=
  block_add (b := 6) (y := 1795477) prefix_912 (by decide +kernel)
private lemma prefix_924 : total fastGrade 924 = 5119358858 :=
  block_add (b := 6) (y := 1627184) prefix_918 (by decide +kernel)
private lemma prefix_930 : total fastGrade 930 = 5120827798 :=
  block_add (b := 6) (y := 1468940) prefix_924 (by decide +kernel)
private lemma prefix_936 : total fastGrade 936 = 5122148385 :=
  block_add (b := 6) (y := 1320587) prefix_930 (by decide +kernel)
private lemma prefix_942 : total fastGrade 942 = 5123330244 :=
  block_add (b := 6) (y := 1181859) prefix_936 (by decide +kernel)
private lemma prefix_948 : total fastGrade 948 = 5124382761 :=
  block_add (b := 6) (y := 1052517) prefix_942 (by decide +kernel)
private lemma prefix_954 : total fastGrade 954 = 5125315109 :=
  block_add (b := 6) (y := 932348) prefix_948 (by decide +kernel)
private lemma prefix_960 : total fastGrade 960 = 5126136219 :=
  block_add (b := 6) (y := 821110) prefix_954 (by decide +kernel)
private lemma prefix_966 : total fastGrade 966 = 5126854716 :=
  block_add (b := 6) (y := 718497) prefix_960 (by decide +kernel)
private lemma prefix_972 : total fastGrade 972 = 5127479050 :=
  block_add (b := 6) (y := 624334) prefix_966 (by decide +kernel)
private lemma prefix_978 : total fastGrade 978 = 5128017297 :=
  block_add (b := 6) (y := 538247) prefix_972 (by decide +kernel)
private lemma prefix_984 : total fastGrade 984 = 5128477359 :=
  block_add (b := 6) (y := 460062) prefix_978 (by decide +kernel)
private lemma prefix_990 : total fastGrade 990 = 5128866746 :=
  block_add (b := 6) (y := 389387) prefix_984 (by decide +kernel)
private lemma prefix_996 : total fastGrade 996 = 5129192726 :=
  block_add (b := 6) (y := 325980) prefix_990 (by decide +kernel)
private lemma prefix_1002 : total fastGrade 1002 = 5129462261 :=
  block_add (b := 6) (y := 269535) prefix_996 (by decide +kernel)
private lemma prefix_1008 : total fastGrade 1008 = 5129681968 :=
  block_add (b := 6) (y := 219707) prefix_1002 (by decide +kernel)
private lemma prefix_1014 : total fastGrade 1014 = 5129858112 :=
  block_add (b := 6) (y := 176144) prefix_1008 (by decide +kernel)
private lemma prefix_1020 : total fastGrade 1020 = 5129996633 :=
  block_add (b := 6) (y := 138521) prefix_1014 (by decide +kernel)
private lemma prefix_1026 : total fastGrade 1026 = 5130103105 :=
  block_add (b := 6) (y := 106472) prefix_1020 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 1026 ≤ 5130103105 := by
  change (∑ q ∈ range 1026, ∑ u ∈ range (1083 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 331)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 1026, ∑ u ∈ range (1083 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 1026 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 5130103105 := prefix_1026
end Koala7000.ScalarCore
