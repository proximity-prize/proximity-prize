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
  wedge q (q+1) (445-q-u) - wedge q (q+1) (136-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (136-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (445-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 63 (q+1)) 137 - wedge q (low 63 (q+1)) (136-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 63 (q+1)
  let m := min q 136 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (137-2*i) - min (q+1-i) (136-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (136-u-2*i) ≤ b ∧ b < min (q+1-i) (137-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (137-2*i) - min (q+1-i) (136-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (445 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (445 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]


private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]


private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 17094 :=
  block_add (b := 6) (y := 17094) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 109473 :=
  block_add (b := 6) (y := 92379) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 337725 :=
  block_add (b := 6) (y := 228252) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 758550 :=
  block_add (b := 6) (y := 420825) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 1424760 :=
  block_add (b := 6) (y := 666210) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 2385279 :=
  block_add (b := 6) (y := 960519) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 3685143 :=
  block_add (b := 6) (y := 1299864) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 5365500 :=
  block_add (b := 6) (y := 1680357) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 7463610 :=
  block_add (b := 6) (y := 2098110) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 10012845 :=
  block_add (b := 6) (y := 2549235) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 13040245 :=
  block_add (b := 6) (y := 3027400) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 16539203 :=
  block_add (b := 6) (y := 3498958) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 20480642 :=
  block_add (b := 6) (y := 3941439) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 24806640 :=
  block_add (b := 6) (y := 4325998) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 29443759 :=
  block_add (b := 6) (y := 4637119) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 34322287 :=
  block_add (b := 6) (y := 4878528) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 39376450 :=
  block_add (b := 6) (y := 5054163) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 44544354 :=
  block_add (b := 6) (y := 5167904) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 49767978 :=
  block_add (b := 6) (y := 5223624) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 54993213 :=
  block_add (b := 6) (y := 5225235) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 60169839 :=
  block_add (b := 6) (y := 5176626) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 65251524 :=
  block_add (b := 6) (y := 5081685) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 70195824 :=
  block_add (b := 6) (y := 4944300) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 74973549 :=
  block_add (b := 6) (y := 4777725) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 79581174 :=
  block_add (b := 6) (y := 4607625) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 84018699 :=
  block_add (b := 6) (y := 4437525) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 88286124 :=
  block_add (b := 6) (y := 4267425) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 92383449 :=
  block_add (b := 6) (y := 4097325) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 96310674 :=
  block_add (b := 6) (y := 3927225) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 100067879 :=
  block_add (b := 6) (y := 3757205) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 103655596 :=
  block_add (b := 6) (y := 3587717) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 107074823 :=
  block_add (b := 6) (y := 3419227) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 110327144 :=
  block_add (b := 6) (y := 3252321) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 113414528 :=
  block_add (b := 6) (y := 3087384) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 116339354 :=
  block_add (b := 6) (y := 2924826) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 119104371 :=
  block_add (b := 6) (y := 2765017) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 121712633 :=
  block_add (b := 6) (y := 2608262) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 124167500 :=
  block_add (b := 6) (y := 2454867) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 126472598 :=
  block_add (b := 6) (y := 2305098) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 128631797 :=
  block_add (b := 6) (y := 2159199) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 130649168 :=
  block_add (b := 6) (y := 2017371) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 132528990 :=
  block_add (b := 6) (y := 1879822) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 134275719 :=
  block_add (b := 6) (y := 1746729) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 135893958 :=
  block_add (b := 6) (y := 1618239) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 137388459 :=
  block_add (b := 6) (y := 1494501) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 138764075 :=
  block_add (b := 6) (y := 1375616) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 140025778 :=
  block_add (b := 6) (y := 1261703) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 141178618 :=
  block_add (b := 6) (y := 1152840) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 142227717 :=
  block_add (b := 6) (y := 1049099) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 143178257 :=
  block_add (b := 6) (y := 950540) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 144035437 :=
  block_add (b := 6) (y := 857180) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 144804505 :=
  block_add (b := 6) (y := 769068) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 145490712 :=
  block_add (b := 6) (y := 686207) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 146099306 :=
  block_add (b := 6) (y := 608594) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 146635486 :=
  block_add (b := 6) (y := 536180) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 147104456 :=
  block_add (b := 6) (y := 468970) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 147511339 :=
  block_add (b := 6) (y := 406883) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 147861196 :=
  block_add (b := 6) (y := 349857) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 148159012 :=
  block_add (b := 6) (y := 297816) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 148409676 :=
  block_add (b := 6) (y := 250664) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 148617943 :=
  block_add (b := 6) (y := 208267) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 148788444 :=
  block_add (b := 6) (y := 170501) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 148925663 :=
  block_add (b := 6) (y := 137219) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 149033907 :=
  block_add (b := 6) (y := 108244) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 149117283 :=
  block_add (b := 6) (y := 83376) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 149179691 :=
  block_add (b := 6) (y := 62408) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 149224756 :=
  block_add (b := 6) (y := 45065) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 149255871 :=
  block_add (b := 6) (y := 31115) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 149276108 :=
  block_add (b := 6) (y := 20237) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 149288252 :=
  block_add (b := 6) (y := 12144) prefix_414 (by decide +kernel)
private lemma prefix_422 : total fastGrade 422 = 149290930 :=
  block_add (b := 2) (y := 2678) prefix_420 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 422 ≤ 149290930 := by
  change (∑ q ∈ range 422, ∑ u ∈ range (445 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 136)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 422, ∑ u ∈ range (445 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 422 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 149290930 := prefix_422
end Koala7000.ScalarCore
