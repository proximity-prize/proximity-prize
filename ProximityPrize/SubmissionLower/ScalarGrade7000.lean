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
  wedge q (q+1) (1370-q-u) - wedge q (q+1) (420-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (420-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (1370-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 193 (q+1)) 421 - wedge q (low 193 (q+1)) (420-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 193 (q+1)
  let m := min q 420 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (421-2*i) - min (q+1-i) (420-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (420-u-2*i) ≤ b ∧ b < min (q+1-i) (421-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (421-2*i) - min (q+1-i) (420-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (1370 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (1370 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 52990 :=
  block_add (b := 6) (y := 52990) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 342797 :=
  block_add (b := 6) (y := 289807) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 1068465 :=
  block_add (b := 6) (y := 725668) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 2425150 :=
  block_add (b := 6) (y := 1356685) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 4604120 :=
  block_add (b := 6) (y := 2178970) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 7792755 :=
  block_add (b := 6) (y := 3188635) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 12174547 :=
  block_add (b := 6) (y := 4381792) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 17929100 :=
  block_add (b := 6) (y := 5754553) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 25232130 :=
  block_add (b := 6) (y := 7303030) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 34255465 :=
  block_add (b := 6) (y := 9023335) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 45167045 :=
  block_add (b := 6) (y := 10911580) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 58130922 :=
  block_add (b := 6) (y := 12963877) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 73307260 :=
  block_add (b := 6) (y := 15176338) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 90852335 :=
  block_add (b := 6) (y := 17545075) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 110918535 :=
  block_add (b := 6) (y := 20066200) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 133654360 :=
  block_add (b := 6) (y := 22735825) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 159204422 :=
  block_add (b := 6) (y := 25550062) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 187709445 :=
  block_add (b := 6) (y := 28505023) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 219306265 :=
  block_add (b := 6) (y := 31596820) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 254127830 :=
  block_add (b := 6) (y := 34821565) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 292303200 :=
  block_add (b := 6) (y := 38175370) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 333957547 :=
  block_add (b := 6) (y := 41654347) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 379212155 :=
  block_add (b := 6) (y := 45254608) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 428184420 :=
  block_add (b := 6) (y := 48972265) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 480987850 :=
  block_add (b := 6) (y := 52803430) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 537732065 :=
  block_add (b := 6) (y := 56744215) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 598522797 :=
  block_add (b := 6) (y := 60790732) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 663461890 :=
  block_add (b := 6) (y := 64939093) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 732647300 :=
  block_add (b := 6) (y := 69185410) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 806173095 :=
  block_add (b := 6) (y := 73525795) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 884129455 :=
  block_add (b := 6) (y := 77956360) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 966602672 :=
  block_add (b := 6) (y := 82473217) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 1053648767 :=
  block_add (b := 6) (y := 87046095) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 1145211187 :=
  block_add (b := 6) (y := 91562420) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 1241206889 :=
  block_add (b := 6) (y := 95995702) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 1341553054 :=
  block_add (b := 6) (y := 100346165) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 1446167083 :=
  block_add (b := 6) (y := 104614029) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 1554966602 :=
  block_add (b := 6) (y := 108799519) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 1667843838 :=
  block_add (b := 6) (y := 112877236) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 1784585853 :=
  block_add (b := 6) (y := 116742015) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 1904958217 :=
  block_add (b := 6) (y := 120372364) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 2028730714 :=
  block_add (b := 6) (y := 123772497) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 2155677196 :=
  block_add (b := 6) (y := 126946482) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 2285575504 :=
  block_add (b := 6) (y := 129898308) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 2418207415 :=
  block_add (b := 6) (y := 132631911) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 2553358690 :=
  block_add (b := 6) (y := 135151275) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 2690818918 :=
  block_add (b := 6) (y := 137460228) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 2830381681 :=
  block_add (b := 6) (y := 139562763) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 2971844447 :=
  block_add (b := 6) (y := 141462766) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 3115008500 :=
  block_add (b := 6) (y := 143164053) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 3259679108 :=
  block_add (b := 6) (y := 144670608) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 3405665435 :=
  block_add (b := 6) (y := 145986327) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 3552780532 :=
  block_add (b := 6) (y := 147115097) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 3700841272 :=
  block_add (b := 6) (y := 148060740) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 3849668443 :=
  block_add (b := 6) (y := 148827171) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 3999086761 :=
  block_add (b := 6) (y := 149418318) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 4148924830 :=
  block_add (b := 6) (y := 149838069) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 4299015142 :=
  block_add (b := 6) (y := 150090312) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 4449194077 :=
  block_add (b := 6) (y := 150178935) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 4599301903 :=
  block_add (b := 6) (y := 150107826) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 4749182776 :=
  block_add (b := 6) (y := 149880873) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 4898684740 :=
  block_add (b := 6) (y := 149501964) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 5047659685 :=
  block_add (b := 6) (y := 148974945) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 5195963401 :=
  block_add (b := 6) (y := 148303716) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 5343455596 :=
  block_add (b := 6) (y := 147492195) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 5489999866 :=
  block_add (b := 6) (y := 146544270) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 5635463695 :=
  block_add (b := 6) (y := 145463829) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 5779718455 :=
  block_add (b := 6) (y := 144254760) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 5922639406 :=
  block_add (b := 6) (y := 142920951) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 6064105696 :=
  block_add (b := 6) (y := 141466290) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 6204010861 :=
  block_add (b := 6) (y := 139905165) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 6342324934 :=
  block_add (b := 6) (y := 138314073) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 6479047915 :=
  block_add (b := 6) (y := 136722981) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 6614179804 :=
  block_add (b := 6) (y := 135131889) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 6747720601 :=
  block_add (b := 6) (y := 133540797) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 6879670306 :=
  block_add (b := 6) (y := 131949705) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 7010028919 :=
  block_add (b := 6) (y := 130358613) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 7138796440 :=
  block_add (b := 6) (y := 128767521) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 7265972869 :=
  block_add (b := 6) (y := 127176429) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 7391558206 :=
  block_add (b := 6) (y := 125585337) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 7515552451 :=
  block_add (b := 6) (y := 123994245) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 7637955604 :=
  block_add (b := 6) (y := 122403153) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 7758767665 :=
  block_add (b := 6) (y := 120812061) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 7877988634 :=
  block_add (b := 6) (y := 119220969) prefix_498 (by decide +kernel)
private lemma prefix_510 : total fastGrade 510 = 7995618511 :=
  block_add (b := 6) (y := 117629877) prefix_504 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 8111657296 :=
  block_add (b := 6) (y := 116038785) prefix_510 (by decide +kernel)
private lemma prefix_522 : total fastGrade 522 = 8226104989 :=
  block_add (b := 6) (y := 114447693) prefix_516 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 8338961590 :=
  block_add (b := 6) (y := 112856601) prefix_522 (by decide +kernel)
private lemma prefix_534 : total fastGrade 534 = 8450227103 :=
  block_add (b := 6) (y := 111265513) prefix_528 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 8559901716 :=
  block_add (b := 6) (y := 109674613) prefix_534 (by decide +kernel)
private lemma prefix_546 : total fastGrade 546 = 8667986185 :=
  block_add (b := 6) (y := 108084469) prefix_540 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 8774481898 :=
  block_add (b := 6) (y := 106495713) prefix_546 (by decide +kernel)
private lemma prefix_558 : total fastGrade 558 = 8879390617 :=
  block_add (b := 6) (y := 104908719) prefix_552 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 8982714853 :=
  block_add (b := 6) (y := 103324236) prefix_558 (by decide +kernel)
private lemma prefix_570 : total fastGrade 570 = 9084457740 :=
  block_add (b := 6) (y := 101742887) prefix_564 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 9184622633 :=
  block_add (b := 6) (y := 100164893) prefix_570 (by decide +kernel)
private lemma prefix_582 : total fastGrade 582 = 9283213713 :=
  block_add (b := 6) (y := 98591080) prefix_576 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 9380235396 :=
  block_add (b := 6) (y := 97021683) prefix_582 (by decide +kernel)
private lemma prefix_594 : total fastGrade 594 = 9475692651 :=
  block_add (b := 6) (y := 95457255) prefix_588 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 9569590961 :=
  block_add (b := 6) (y := 93898310) prefix_594 (by decide +kernel)
private lemma prefix_606 : total fastGrade 606 = 9661936140 :=
  block_add (b := 6) (y := 92345179) prefix_600 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 9752734452 :=
  block_add (b := 6) (y := 90798312) prefix_606 (by decide +kernel)
private lemma prefix_618 : total fastGrade 618 = 9841992574 :=
  block_add (b := 6) (y := 89258122) prefix_612 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 9929717571 :=
  block_add (b := 6) (y := 87724997) prefix_618 (by decide +kernel)
private lemma prefix_630 : total fastGrade 630 = 10015916879 :=
  block_add (b := 6) (y := 86199308) prefix_624 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 10100598307 :=
  block_add (b := 6) (y := 84681428) prefix_630 (by decide +kernel)
private lemma prefix_642 : total fastGrade 642 = 10183770011 :=
  block_add (b := 6) (y := 83171704) prefix_636 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 10265440501 :=
  block_add (b := 6) (y := 81670490) prefix_642 (by decide +kernel)
private lemma prefix_654 : total fastGrade 654 = 10345618627 :=
  block_add (b := 6) (y := 80178126) prefix_648 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 10424313519 :=
  block_add (b := 6) (y := 78694892) prefix_654 (by decide +kernel)
private lemma prefix_666 : total fastGrade 666 = 10501534620 :=
  block_add (b := 6) (y := 77221101) prefix_660 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 10577291754 :=
  block_add (b := 6) (y := 75757134) prefix_666 (by decide +kernel)
private lemma prefix_678 : total fastGrade 678 = 10651594918 :=
  block_add (b := 6) (y := 74303164) prefix_672 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 10724454476 :=
  block_add (b := 6) (y := 72859558) prefix_678 (by decide +kernel)
private lemma prefix_690 : total fastGrade 690 = 10795881043 :=
  block_add (b := 6) (y := 71426567) prefix_684 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 10865885487 :=
  block_add (b := 6) (y := 70004444) prefix_690 (by decide +kernel)
private lemma prefix_702 : total fastGrade 702 = 10934478931 :=
  block_add (b := 6) (y := 68593444) prefix_696 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 11001672779 :=
  block_add (b := 6) (y := 67193848) prefix_702 (by decide +kernel)
private lemma prefix_714 : total fastGrade 714 = 11067478610 :=
  block_add (b := 6) (y := 65805831) prefix_708 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 11131908296 :=
  block_add (b := 6) (y := 64429686) prefix_714 (by decide +kernel)
private lemma prefix_726 : total fastGrade 726 = 11194973921 :=
  block_add (b := 6) (y := 63065625) prefix_720 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 11256687746 :=
  block_add (b := 6) (y := 61713825) prefix_726 (by decide +kernel)
private lemma prefix_738 : total fastGrade 738 = 11317062282 :=
  block_add (b := 6) (y := 60374536) prefix_732 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 11376110210 :=
  block_add (b := 6) (y := 59047928) prefix_738 (by decide +kernel)
private lemma prefix_750 : total fastGrade 750 = 11433844454 :=
  block_add (b := 6) (y := 57734244) prefix_744 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 11490278100 :=
  block_add (b := 6) (y := 56433646) prefix_750 (by decide +kernel)
private lemma prefix_762 : total fastGrade 762 = 11545424392 :=
  block_add (b := 6) (y := 55146292) prefix_756 (by decide +kernel)
private lemma prefix_768 : total fastGrade 768 = 11599296775 :=
  block_add (b := 6) (y := 53872383) prefix_762 (by decide +kernel)
private lemma prefix_774 : total fastGrade 774 = 11651908865 :=
  block_add (b := 6) (y := 52612090) prefix_768 (by decide +kernel)
private lemma prefix_780 : total fastGrade 780 = 11703274429 :=
  block_add (b := 6) (y := 51365564) prefix_774 (by decide +kernel)
private lemma prefix_786 : total fastGrade 786 = 11753407381 :=
  block_add (b := 6) (y := 50132952) prefix_780 (by decide +kernel)
private lemma prefix_792 : total fastGrade 792 = 11802321817 :=
  block_add (b := 6) (y := 48914436) prefix_786 (by decide +kernel)
private lemma prefix_798 : total fastGrade 798 = 11850031927 :=
  block_add (b := 6) (y := 47710110) prefix_792 (by decide +kernel)
private lemma prefix_804 : total fastGrade 804 = 11896552095 :=
  block_add (b := 6) (y := 46520168) prefix_798 (by decide +kernel)
private lemma prefix_810 : total fastGrade 810 = 11941896800 :=
  block_add (b := 6) (y := 45344705) prefix_804 (by decide +kernel)
private lemma prefix_816 : total fastGrade 816 = 11986080688 :=
  block_add (b := 6) (y := 44183888) prefix_810 (by decide +kernel)
private lemma prefix_822 : total fastGrade 822 = 12029118444 :=
  block_add (b := 6) (y := 43037756) prefix_816 (by decide +kernel)
private lemma prefix_828 : total fastGrade 828 = 12071024947 :=
  block_add (b := 6) (y := 41906503) prefix_822 (by decide +kernel)
private lemma prefix_834 : total fastGrade 834 = 12111815194 :=
  block_add (b := 6) (y := 40790247) prefix_828 (by decide +kernel)
private lemma prefix_840 : total fastGrade 840 = 12151504178 :=
  block_add (b := 6) (y := 39688984) prefix_834 (by decide +kernel)
private lemma prefix_846 : total fastGrade 846 = 12190107110 :=
  block_add (b := 6) (y := 38602932) prefix_840 (by decide +kernel)
private lemma prefix_852 : total fastGrade 852 = 12227639221 :=
  block_add (b := 6) (y := 37532111) prefix_846 (by decide +kernel)
private lemma prefix_858 : total fastGrade 858 = 12264115881 :=
  block_add (b := 6) (y := 36476660) prefix_852 (by decide +kernel)
private lemma prefix_864 : total fastGrade 864 = 12299552490 :=
  block_add (b := 6) (y := 35436609) prefix_858 (by decide +kernel)
private lemma prefix_870 : total fastGrade 870 = 12333964578 :=
  block_add (b := 6) (y := 34412088) prefix_864 (by decide +kernel)
private lemma prefix_876 : total fastGrade 876 = 12367367675 :=
  block_add (b := 6) (y := 33403097) prefix_870 (by decide +kernel)
private lemma prefix_882 : total fastGrade 882 = 12399777488 :=
  block_add (b := 6) (y := 32409813) prefix_876 (by decide +kernel)
private lemma prefix_888 : total fastGrade 888 = 12431209682 :=
  block_add (b := 6) (y := 31432194) prefix_882 (by decide +kernel)
private lemma prefix_894 : total fastGrade 894 = 12461679996 :=
  block_add (b := 6) (y := 30470314) prefix_888 (by decide +kernel)
private lemma prefix_900 : total fastGrade 900 = 12491204300 :=
  block_add (b := 6) (y := 29524304) prefix_894 (by decide +kernel)
private lemma prefix_906 : total fastGrade 906 = 12519798414 :=
  block_add (b := 6) (y := 28594114) prefix_900 (by decide +kernel)
private lemma prefix_912 : total fastGrade 912 = 12547478241 :=
  block_add (b := 6) (y := 27679827) prefix_906 (by decide +kernel)
private lemma prefix_918 : total fastGrade 918 = 12574259699 :=
  block_add (b := 6) (y := 26781458) prefix_912 (by decide +kernel)
private lemma prefix_924 : total fastGrade 924 = 12600158813 :=
  block_add (b := 6) (y := 25899114) prefix_918 (by decide +kernel)
private lemma prefix_930 : total fastGrade 930 = 12625191546 :=
  block_add (b := 6) (y := 25032733) prefix_924 (by decide +kernel)
private lemma prefix_936 : total fastGrade 936 = 12649373889 :=
  block_add (b := 6) (y := 24182343) prefix_930 (by decide +kernel)
private lemma prefix_942 : total fastGrade 942 = 12672721894 :=
  block_add (b := 6) (y := 23348005) prefix_936 (by decide +kernel)
private lemma prefix_948 : total fastGrade 948 = 12695251612 :=
  block_add (b := 6) (y := 22529718) prefix_942 (by decide +kernel)
private lemma prefix_954 : total fastGrade 954 = 12716979095 :=
  block_add (b := 6) (y := 21727483) prefix_948 (by decide +kernel)
private lemma prefix_960 : total fastGrade 960 = 12737920394 :=
  block_add (b := 6) (y := 20941299) prefix_954 (by decide +kernel)
private lemma prefix_966 : total fastGrade 966 = 12758091561 :=
  block_add (b := 6) (y := 20171167) prefix_960 (by decide +kernel)
private lemma prefix_972 : total fastGrade 972 = 12777508647 :=
  block_add (b := 6) (y := 19417086) prefix_966 (by decide +kernel)
private lemma prefix_978 : total fastGrade 978 = 12796187704 :=
  block_add (b := 6) (y := 18679057) prefix_972 (by decide +kernel)
private lemma prefix_984 : total fastGrade 984 = 12814144723 :=
  block_add (b := 6) (y := 17957019) prefix_978 (by decide +kernel)
private lemma prefix_990 : total fastGrade 990 = 12831395667 :=
  block_add (b := 6) (y := 17250944) prefix_984 (by decide +kernel)
private lemma prefix_996 : total fastGrade 996 = 12847956549 :=
  block_add (b := 6) (y := 16560882) prefix_990 (by decide +kernel)
private lemma prefix_1002 : total fastGrade 1002 = 12863843239 :=
  block_add (b := 6) (y := 15886690) prefix_996 (by decide +kernel)
private lemma prefix_1008 : total fastGrade 1008 = 12879071691 :=
  block_add (b := 6) (y := 15228452) prefix_1002 (by decide +kernel)
private lemma prefix_1014 : total fastGrade 1014 = 12893657725 :=
  block_add (b := 6) (y := 14586034) prefix_1008 (by decide +kernel)
private lemma prefix_1020 : total fastGrade 1020 = 12907617153 :=
  block_add (b := 6) (y := 13959428) prefix_1014 (by decide +kernel)
private lemma prefix_1026 : total fastGrade 1026 = 12920965722 :=
  block_add (b := 6) (y := 13348569) prefix_1020 (by decide +kernel)
private lemma prefix_1032 : total fastGrade 1032 = 12933719138 :=
  block_add (b := 6) (y := 12753416) prefix_1026 (by decide +kernel)
private lemma prefix_1038 : total fastGrade 1038 = 12945892994 :=
  block_add (b := 6) (y := 12173856) prefix_1032 (by decide +kernel)
private lemma prefix_1044 : total fastGrade 1044 = 12957502913 :=
  block_add (b := 6) (y := 11609919) prefix_1038 (by decide +kernel)
private lemma prefix_1050 : total fastGrade 1050 = 12968564338 :=
  block_add (b := 6) (y := 11061425) prefix_1044 (by decide +kernel)
private lemma prefix_1056 : total fastGrade 1056 = 12979092714 :=
  block_add (b := 6) (y := 10528376) prefix_1050 (by decide +kernel)
private lemma prefix_1062 : total fastGrade 1062 = 12989103335 :=
  block_add (b := 6) (y := 10010621) prefix_1056 (by decide +kernel)
private lemma prefix_1068 : total fastGrade 1068 = 12998611503 :=
  block_add (b := 6) (y := 9508168) prefix_1062 (by decide +kernel)
private lemma prefix_1074 : total fastGrade 1074 = 13007632290 :=
  block_add (b := 6) (y := 9020787) prefix_1068 (by decide +kernel)
private lemma prefix_1080 : total fastGrade 1080 = 13016180782 :=
  block_add (b := 6) (y := 8548492) prefix_1074 (by decide +kernel)
private lemma prefix_1086 : total fastGrade 1086 = 13024271934 :=
  block_add (b := 6) (y := 8091152) prefix_1080 (by decide +kernel)
private lemma prefix_1092 : total fastGrade 1092 = 13031920543 :=
  block_add (b := 6) (y := 7648609) prefix_1086 (by decide +kernel)
private lemma prefix_1098 : total fastGrade 1098 = 13039141344 :=
  block_add (b := 6) (y := 7220801) prefix_1092 (by decide +kernel)
private lemma prefix_1104 : total fastGrade 1104 = 13045948955 :=
  block_add (b := 6) (y := 6807611) prefix_1098 (by decide +kernel)
private lemma prefix_1110 : total fastGrade 1110 = 13052357827 :=
  block_add (b := 6) (y := 6408872) prefix_1104 (by decide +kernel)
private lemma prefix_1116 : total fastGrade 1116 = 13058382277 :=
  block_add (b := 6) (y := 6024450) prefix_1110 (by decide +kernel)
private lemma prefix_1122 : total fastGrade 1122 = 13064036512 :=
  block_add (b := 6) (y := 5654235) prefix_1116 (by decide +kernel)
private lemma prefix_1128 : total fastGrade 1128 = 13069334604 :=
  block_add (b := 6) (y := 5298092) prefix_1122 (by decide +kernel)
private lemma prefix_1134 : total fastGrade 1134 = 13074290439 :=
  block_add (b := 6) (y := 4955835) prefix_1128 (by decide +kernel)
private lemma prefix_1140 : total fastGrade 1140 = 13078917756 :=
  block_add (b := 6) (y := 4627317) prefix_1134 (by decide +kernel)
private lemma prefix_1146 : total fastGrade 1146 = 13083230143 :=
  block_add (b := 6) (y := 4312387) prefix_1140 (by decide +kernel)
private lemma prefix_1152 : total fastGrade 1152 = 13087241017 :=
  block_add (b := 6) (y := 4010874) prefix_1146 (by decide +kernel)
private lemma prefix_1158 : total fastGrade 1158 = 13090963594 :=
  block_add (b := 6) (y := 3722577) prefix_1152 (by decide +kernel)
private lemma prefix_1164 : total fastGrade 1164 = 13094410932 :=
  block_add (b := 6) (y := 3447338) prefix_1158 (by decide +kernel)
private lemma prefix_1170 : total fastGrade 1170 = 13097595903 :=
  block_add (b := 6) (y := 3184971) prefix_1164 (by decide +kernel)
private lemma prefix_1176 : total fastGrade 1176 = 13100531151 :=
  block_add (b := 6) (y := 2935248) prefix_1170 (by decide +kernel)
private lemma prefix_1182 : total fastGrade 1182 = 13103229172 :=
  block_add (b := 6) (y := 2698021) prefix_1176 (by decide +kernel)
private lemma prefix_1188 : total fastGrade 1188 = 13105702175 :=
  block_add (b := 6) (y := 2473003) prefix_1182 (by decide +kernel)
private lemma prefix_1194 : total fastGrade 1194 = 13107962140 :=
  block_add (b := 6) (y := 2259965) prefix_1188 (by decide +kernel)
private lemma prefix_1200 : total fastGrade 1200 = 13110020839 :=
  block_add (b := 6) (y := 2058699) prefix_1194 (by decide +kernel)
private lemma prefix_1206 : total fastGrade 1206 = 13111889808 :=
  block_add (b := 6) (y := 1868969) prefix_1200 (by decide +kernel)
private lemma prefix_1212 : total fastGrade 1212 = 13113580279 :=
  block_add (b := 6) (y := 1690471) prefix_1206 (by decide +kernel)
private lemma prefix_1218 : total fastGrade 1218 = 13115103308 :=
  block_add (b := 6) (y := 1523029) prefix_1212 (by decide +kernel)
private lemma prefix_1224 : total fastGrade 1224 = 13116469607 :=
  block_add (b := 6) (y := 1366299) prefix_1218 (by decide +kernel)
private lemma prefix_1230 : total fastGrade 1230 = 13117689693 :=
  block_add (b := 6) (y := 1220086) prefix_1224 (by decide +kernel)
private lemma prefix_1236 : total fastGrade 1236 = 13118773746 :=
  block_add (b := 6) (y := 1084053) prefix_1230 (by decide +kernel)
private lemma prefix_1242 : total fastGrade 1242 = 13119731735 :=
  block_add (b := 6) (y := 957989) prefix_1236 (by decide +kernel)
private lemma prefix_1248 : total fastGrade 1248 = 13120573238 :=
  block_add (b := 6) (y := 841503) prefix_1242 (by decide +kernel)
private lemma prefix_1254 : total fastGrade 1254 = 13121307628 :=
  block_add (b := 6) (y := 734390) prefix_1248 (by decide +kernel)
private lemma prefix_1260 : total fastGrade 1260 = 13121943956 :=
  block_add (b := 6) (y := 636328) prefix_1254 (by decide +kernel)
private lemma prefix_1266 : total fastGrade 1266 = 13122490884 :=
  block_add (b := 6) (y := 546928) prefix_1260 (by decide +kernel)
private lemma prefix_1272 : total fastGrade 1272 = 13122956820 :=
  block_add (b := 6) (y := 465936) prefix_1266 (by decide +kernel)
private lemma prefix_1278 : total fastGrade 1278 = 13123349823 :=
  block_add (b := 6) (y := 393003) prefix_1272 (by decide +kernel)
private lemma prefix_1284 : total fastGrade 1284 = 13123677599 :=
  block_add (b := 6) (y := 327776) prefix_1278 (by decide +kernel)
private lemma prefix_1290 : total fastGrade 1290 = 13123947500 :=
  block_add (b := 6) (y := 269901) prefix_1284 (by decide +kernel)
private lemma prefix_1295 : total fastGrade 1295 = 13124133266 :=
  block_add (b := 5) (y := 185766) prefix_1290 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 1295 ≤ 13124133266 := by
  change (∑ q ∈ range 1295, ∑ u ∈ range (1370 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 420)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 1295, ∑ u ∈ range (1370 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 1295 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 13124133266 := prefix_1295
end Koala7000.ScalarCore
