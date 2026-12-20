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
  wedge q (q+1) (425-q-u) - wedge q (q+1) (129-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (129-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (425-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 60 (q+1)) 130 - wedge q (low 60 (q+1)) (129-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 60 (q+1)
  let m := min q 129 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (130-2*i) - min (q+1-i) (129-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (129-u-2*i) ≤ b ∧ b < min (q+1-i) (130-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (130-2*i) - min (q+1-i) (129-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (425 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (425 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]


private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]


private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 16366 :=
  block_add (b := 6) (y := 16366) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 104741 :=
  block_add (b := 6) (y := 88375) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 322905 :=
  block_add (b := 6) (y := 218164) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 724750 :=
  block_add (b := 6) (y := 401845) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 1360280 :=
  block_add (b := 6) (y := 635530) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 2275611 :=
  block_add (b := 6) (y := 915331) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 3512971 :=
  block_add (b := 6) (y := 1237360) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 5110700 :=
  block_add (b := 6) (y := 1597729) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 7103250 :=
  block_add (b := 6) (y := 1992550) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 9521185 :=
  block_add (b := 6) (y := 2417935) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 12378189 :=
  block_add (b := 6) (y := 2857004) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 15653089 :=
  block_add (b := 6) (y := 3274900) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 19302182 :=
  block_add (b := 6) (y := 3649093) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 23256022 :=
  block_add (b := 6) (y := 3953840) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 27446842 :=
  block_add (b := 6) (y := 4190820) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 31810812 :=
  block_add (b := 6) (y := 4363970) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 36287967 :=
  block_add (b := 6) (y := 4477155) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 40822245 :=
  block_add (b := 6) (y := 4534278) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 45361482 :=
  block_add (b := 6) (y := 4539237) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 49857402 :=
  block_add (b := 6) (y := 4495920) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 54265617 :=
  block_add (b := 6) (y := 4408215) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 58545792 :=
  block_add (b := 6) (y := 4280175) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 62674302 :=
  block_add (b := 6) (y := 4128510) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 66649452 :=
  block_add (b := 6) (y := 3975150) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 70471242 :=
  block_add (b := 6) (y := 3821790) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 74139672 :=
  block_add (b := 6) (y := 3668430) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 77654742 :=
  block_add (b := 6) (y := 3515070) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 81016452 :=
  block_add (b := 6) (y := 3361710) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 84224882 :=
  block_add (b := 6) (y := 3208430) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 87280568 :=
  block_add (b := 6) (y := 3055686) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 90184512 :=
  block_add (b := 6) (y := 2903944) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 92938286 :=
  block_add (b := 6) (y := 2753774) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 95543841 :=
  block_add (b := 6) (y := 2605555) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 98003536 :=
  block_add (b := 6) (y := 2459695) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 100320079 :=
  block_add (b := 6) (y := 2316543) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 102496470 :=
  block_add (b := 6) (y := 2176391) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 104536027 :=
  block_add (b := 6) (y := 2039557) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 106442291 :=
  block_add (b := 6) (y := 1906264) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 108219043 :=
  block_add (b := 6) (y := 1776752) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 109870279 :=
  block_add (b := 6) (y := 1651236) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 111400163 :=
  block_add (b := 6) (y := 1529884) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 112813027 :=
  block_add (b := 6) (y := 1412864) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 114113336 :=
  block_add (b := 6) (y := 1300309) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 115305693 :=
  block_add (b := 6) (y := 1192357) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 116394804 :=
  block_add (b := 6) (y := 1089111) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 117385452 :=
  block_add (b := 6) (y := 990648) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 118282497 :=
  block_add (b := 6) (y := 897045) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 119090860 :=
  block_add (b := 6) (y := 808363) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 119815485 :=
  block_add (b := 6) (y := 724625) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 120461353 :=
  block_add (b := 6) (y := 645868) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 121033446 :=
  block_add (b := 6) (y := 572093) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 121536745 :=
  block_add (b := 6) (y := 503299) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 121976194 :=
  block_add (b := 6) (y := 439449) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 122356697 :=
  block_add (b := 6) (y := 380503) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 122683103 :=
  block_add (b := 6) (y := 326406) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 122960189 :=
  block_add (b := 6) (y := 277086) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 123192648 :=
  block_add (b := 6) (y := 232459) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 123385042 :=
  block_add (b := 6) (y := 192394) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 123541833 :=
  block_add (b := 6) (y := 156791) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 123667325 :=
  block_add (b := 6) (y := 125492) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 123765654 :=
  block_add (b := 6) (y := 98329) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 123840775 :=
  block_add (b := 6) (y := 75121) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 123896424 :=
  block_add (b := 6) (y := 55649) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 123936103 :=
  block_add (b := 6) (y := 39679) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 123963024 :=
  block_add (b := 6) (y := 26921) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 123980140 :=
  block_add (b := 6) (y := 17116) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 123990081 :=
  block_add (b := 6) (y := 9941) prefix_396 (by decide +kernel)
private lemma prefix_404 : total fastGrade 404 = 123992212 :=
  block_add (b := 2) (y := 2131) prefix_402 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 404 ≤ 123992212 := by
  change (∑ q ∈ range 404, ∑ u ∈ range (425 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 129)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 404, ∑ u ∈ range (425 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 404 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 123992212 := prefix_404
end Koala7000.ScalarCore
