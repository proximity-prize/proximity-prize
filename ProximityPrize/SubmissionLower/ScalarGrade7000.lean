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
  wedge q (q+1) (988-q-u) - wedge q (q+1) (302-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (302-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (988-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 139 (q+1)) 303 - wedge q (low 139 (q+1)) (302-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 139 (q+1)
  let m := min q 302 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (303-2*i) - min (q+1-i) (302-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (302-u-2*i) ≤ b ∧ b < min (q+1-i) (303-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (303-2*i) - min (q+1-i) (302-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (988 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (988 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 38206 :=
  block_add (b := 6) (y := 38206) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 246701 :=
  block_add (b := 6) (y := 208495) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 767505 :=
  block_add (b := 6) (y := 520804) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1738750 :=
  block_add (b := 6) (y := 971245) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 3294680 :=
  block_add (b := 6) (y := 1555930) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 5565651 :=
  block_add (b := 6) (y := 2270971) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 8678131 :=
  block_add (b := 6) (y := 3112480) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 12754700 :=
  block_add (b := 6) (y := 4076569) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 17914050 :=
  block_add (b := 6) (y := 5159350) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 24270985 :=
  block_add (b := 6) (y := 6356935) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 31936421 :=
  block_add (b := 6) (y := 7665436) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 41017386 :=
  block_add (b := 6) (y := 9080965) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 51617020 :=
  block_add (b := 6) (y := 10599634) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 63834575 :=
  block_add (b := 6) (y := 12217555) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 77765415 :=
  block_add (b := 6) (y := 13930840) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 93501016 :=
  block_add (b := 6) (y := 15735601) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 111128966 :=
  block_add (b := 6) (y := 17627950) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 130732965 :=
  block_add (b := 6) (y := 19603999) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 152392825 :=
  block_add (b := 6) (y := 21659860) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 176184470 :=
  block_add (b := 6) (y := 23791645) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 202179936 :=
  block_add (b := 6) (y := 25995466) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 230447371 :=
  block_add (b := 6) (y := 28267435) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 261051035 :=
  block_add (b := 6) (y := 30603664) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 294032267 :=
  block_add (b := 6) (y := 32981232) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 329350492 :=
  block_add (b := 6) (y := 35318225) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 366945995 :=
  block_add (b := 6) (y := 37595503) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 406759285 :=
  block_add (b := 6) (y := 39813290) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 448725797 :=
  block_add (b := 6) (y := 41966512) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 492715829 :=
  block_add (b := 6) (y := 43990032) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 538560962 :=
  block_add (b := 6) (y := 45845133) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 586096419 :=
  block_add (b := 6) (y := 47535457) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 635161429 :=
  block_add (b := 6) (y := 49065010) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 685599188 :=
  block_add (b := 6) (y := 50437759) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 737256798 :=
  block_add (b := 6) (y := 51657610) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 789985309 :=
  block_add (b := 6) (y := 52728511) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 843639596 :=
  block_add (b := 6) (y := 53654287) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 898078494 :=
  block_add (b := 6) (y := 54438898) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 953164735 :=
  block_add (b := 6) (y := 55086241) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 1008764939 :=
  block_add (b := 6) (y := 55600204) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 1064749589 :=
  block_add (b := 6) (y := 55984650) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 1120993035 :=
  block_add (b := 6) (y := 56243446) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 1177373560 :=
  block_add (b := 6) (y := 56380525) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 1233773336 :=
  block_add (b := 6) (y := 56399776) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 1290078423 :=
  block_add (b := 6) (y := 56305087) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 1346178769 :=
  block_add (b := 6) (y := 56100346) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 1401968210 :=
  block_add (b := 6) (y := 55789441) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 1457344470 :=
  block_add (b := 6) (y := 55376260) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 1512209161 :=
  block_add (b := 6) (y := 54864691) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 1566467783 :=
  block_add (b := 6) (y := 54258622) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 1620029724 :=
  block_add (b := 6) (y := 53561941) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 1672809779 :=
  block_add (b := 6) (y := 52780055) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 1724765720 :=
  block_add (b := 6) (y := 51955941) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 1775896001 :=
  block_add (b := 6) (y := 51130281) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 1826200622 :=
  block_add (b := 6) (y := 50304621) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 1875679583 :=
  block_add (b := 6) (y := 49478961) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 1924332884 :=
  block_add (b := 6) (y := 48653301) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 1972160525 :=
  block_add (b := 6) (y := 47827641) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 2019162506 :=
  block_add (b := 6) (y := 47001981) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 2065338827 :=
  block_add (b := 6) (y := 46176321) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 2110689488 :=
  block_add (b := 6) (y := 45350661) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 2155214489 :=
  block_add (b := 6) (y := 44525001) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 2198913830 :=
  block_add (b := 6) (y := 43699341) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 2241787511 :=
  block_add (b := 6) (y := 42873681) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 2283835532 :=
  block_add (b := 6) (y := 42048021) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 2325057917 :=
  block_add (b := 6) (y := 41222385) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 2365455014 :=
  block_add (b := 6) (y := 40397097) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 2405027795 :=
  block_add (b := 6) (y := 39572781) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 2443777880 :=
  block_add (b := 6) (y := 38750085) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 2481707284 :=
  block_add (b := 6) (y := 37929404) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 2518818641 :=
  block_add (b := 6) (y := 37111357) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 2555115012 :=
  block_add (b := 6) (y := 36296371) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 2590600018 :=
  block_add (b := 6) (y := 35485006) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 2625277632 :=
  block_add (b := 6) (y := 34677614) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 2659152289 :=
  block_add (b := 6) (y := 33874657) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 2692228830 :=
  block_add (b := 6) (y := 33076541) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 2724512486 :=
  block_add (b := 6) (y := 32283656) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 2756008846 :=
  block_add (b := 6) (y := 31496360) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 2786723858 :=
  block_add (b := 6) (y := 30715012) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 2816663809 :=
  block_add (b := 6) (y := 29939951) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 2845835326 :=
  block_add (b := 6) (y := 29171517) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 2874245281 :=
  block_add (b := 6) (y := 28409955) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 2901900905 :=
  block_add (b := 6) (y := 27655624) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 2928809701 :=
  block_add (b := 6) (y := 26908796) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 2954979403 :=
  block_add (b := 6) (y := 26169702) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 2980418041 :=
  block_add (b := 6) (y := 25438638) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 3005133891 :=
  block_add (b := 6) (y := 24715850) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 3029135423 :=
  block_add (b := 6) (y := 24001532) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 3052431371 :=
  block_add (b := 6) (y := 23295948) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 3075030677 :=
  block_add (b := 6) (y := 22599306) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 3096942482 :=
  block_add (b := 6) (y := 21911805) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 3118176111 :=
  block_add (b := 6) (y := 21233629) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 3138741078 :=
  block_add (b := 6) (y := 20564967) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 3158647083 :=
  block_add (b := 6) (y := 19906005) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 3177903994 :=
  block_add (b := 6) (y := 19256911) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 3196521814 :=
  block_add (b := 6) (y := 18617820) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 3214510717 :=
  block_add (b := 6) (y := 17988903) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 3231881029 :=
  block_add (b := 6) (y := 17370312) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 3248643171 :=
  block_add (b := 6) (y := 16762142) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 3264807705 :=
  block_add (b := 6) (y := 16164534) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 3280385336 :=
  block_add (b := 6) (y := 15577631) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 3295386845 :=
  block_add (b := 6) (y := 15001509) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 3309823120 :=
  block_add (b := 6) (y := 14436275) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 3323705169 :=
  block_add (b := 6) (y := 13882049) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 3337044039 :=
  block_add (b := 6) (y := 13338870) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 3349850915 :=
  block_add (b := 6) (y := 12806876) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 3362137010 :=
  block_add (b := 6) (y := 12286095) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 3373913602 :=
  block_add (b := 6) (y := 11776592) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 3385192069 :=
  block_add (b := 6) (y := 11278467) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 3395983806 :=
  block_add (b := 6) (y := 10791737) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 3406300228 :=
  block_add (b := 6) (y := 10316422) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 3416152842 :=
  block_add (b := 6) (y := 9852614) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 3425553185 :=
  block_add (b := 6) (y := 9400343) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 3434512753 :=
  block_add (b := 6) (y := 8959568) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 3443043100 :=
  block_add (b := 6) (y := 8530347) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 3451155795 :=
  block_add (b := 6) (y := 8112695) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 3458862408 :=
  block_add (b := 6) (y := 7706613) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 3466174508 :=
  block_add (b := 6) (y := 7312100) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 3473103649 :=
  block_add (b := 6) (y := 6929141) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 3479661327 :=
  block_add (b := 6) (y := 6557678) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 3485859079 :=
  block_add (b := 6) (y := 6197752) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 3491708366 :=
  block_add (b := 6) (y := 5849287) prefix_720 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 3497220632 :=
  block_add (b := 6) (y := 5512266) prefix_726 (by decide +kernel)
private lemma prefix_738 : total fastGrade 738 = 3502407280 :=
  block_add (b := 6) (y := 5186648) prefix_732 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 3507279639 :=
  block_add (b := 6) (y := 4872359) prefix_738 (by decide +kernel)
private lemma prefix_750 : total fastGrade 750 = 3511848995 :=
  block_add (b := 6) (y := 4569356) prefix_744 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 3516126567 :=
  block_add (b := 6) (y := 4277572) prefix_750 (by decide +kernel)
private lemma prefix_762 : total fastGrade 762 = 3520123484 :=
  block_add (b := 6) (y := 3996917) prefix_756 (by decide +kernel)
private lemma prefix_768 : total fastGrade 768 = 3523850826 :=
  block_add (b := 6) (y := 3727342) prefix_762 (by decide +kernel)
private lemma prefix_774 : total fastGrade 774 = 3527319555 :=
  block_add (b := 6) (y := 3468729) prefix_768 (by decide +kernel)
private lemma prefix_780 : total fastGrade 780 = 3530540545 :=
  block_add (b := 6) (y := 3220990) prefix_774 (by decide +kernel)
private lemma prefix_786 : total fastGrade 786 = 3533524589 :=
  block_add (b := 6) (y := 2984044) prefix_780 (by decide +kernel)
private lemma prefix_792 : total fastGrade 792 = 3536282335 :=
  block_add (b := 6) (y := 2757746) prefix_786 (by decide +kernel)
private lemma prefix_798 : total fastGrade 798 = 3538824330 :=
  block_add (b := 6) (y := 2541995) prefix_792 (by decide +kernel)
private lemma prefix_804 : total fastGrade 804 = 3541160993 :=
  block_add (b := 6) (y := 2336663) prefix_798 (by decide +kernel)
private lemma prefix_810 : total fastGrade 810 = 3543302622 :=
  block_add (b := 6) (y := 2141629) prefix_804 (by decide +kernel)
private lemma prefix_816 : total fastGrade 816 = 3545259363 :=
  block_add (b := 6) (y := 1956741) prefix_810 (by decide +kernel)
private lemma prefix_822 : total fastGrade 822 = 3547041191 :=
  block_add (b := 6) (y := 1781828) prefix_816 (by decide +kernel)
private lemma prefix_828 : total fastGrade 828 = 3548657946 :=
  block_add (b := 6) (y := 1616755) prefix_822 (by decide +kernel)
private lemma prefix_834 : total fastGrade 834 = 3550119300 :=
  block_add (b := 6) (y := 1461354) prefix_828 (by decide +kernel)
private lemma prefix_840 : total fastGrade 840 = 3551434739 :=
  block_add (b := 6) (y := 1315439) prefix_834 (by decide +kernel)
private lemma prefix_846 : total fastGrade 846 = 3552613560 :=
  block_add (b := 6) (y := 1178821) prefix_840 (by decide +kernel)
private lemma prefix_852 : total fastGrade 852 = 3553664875 :=
  block_add (b := 6) (y := 1051315) prefix_846 (by decide +kernel)
private lemma prefix_858 : total fastGrade 858 = 3554597560 :=
  block_add (b := 6) (y := 932685) prefix_852 (by decide +kernel)
private lemma prefix_864 : total fastGrade 864 = 3555420278 :=
  block_add (b := 6) (y := 822718) prefix_858 (by decide +kernel)
private lemma prefix_870 : total fastGrade 870 = 3556141465 :=
  block_add (b := 6) (y := 721187) prefix_864 (by decide +kernel)
private lemma prefix_876 : total fastGrade 876 = 3556769270 :=
  block_add (b := 6) (y := 627805) prefix_870 (by decide +kernel)
private lemma prefix_882 : total fastGrade 882 = 3557311637 :=
  block_add (b := 6) (y := 542367) prefix_876 (by decide +kernel)
private lemma prefix_888 : total fastGrade 888 = 3557776203 :=
  block_add (b := 6) (y := 464566) prefix_882 (by decide +kernel)
private lemma prefix_894 : total fastGrade 894 = 3558170382 :=
  block_add (b := 6) (y := 394179) prefix_888 (by decide +kernel)
private lemma prefix_900 : total fastGrade 900 = 3558501234 :=
  block_add (b := 6) (y := 330852) prefix_894 (by decide +kernel)
private lemma prefix_906 : total fastGrade 906 = 3558775609 :=
  block_add (b := 6) (y := 274375) prefix_900 (by decide +kernel)
private lemma prefix_912 : total fastGrade 912 = 3558999989 :=
  block_add (b := 6) (y := 224380) prefix_906 (by decide +kernel)
private lemma prefix_918 : total fastGrade 918 = 3559180550 :=
  block_add (b := 6) (y := 180561) prefix_912 (by decide +kernel)
private lemma prefix_924 : total fastGrade 924 = 3559323155 :=
  block_add (b := 6) (y := 142605) prefix_918 (by decide +kernel)
private lemma prefix_930 : total fastGrade 930 = 3559433315 :=
  block_add (b := 6) (y := 110160) prefix_924 (by decide +kernel)
private lemma prefix_936 : total fastGrade 936 = 3559516177 :=
  block_add (b := 6) (y := 82862) prefix_930 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 936 ≤ 3559516177 := by
  change (∑ q ∈ range 936, ∑ u ∈ range (988 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 302)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 936, ∑ u ∈ range (988 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 936 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 3559516177 := prefix_936
end Koala7000.ScalarCore
