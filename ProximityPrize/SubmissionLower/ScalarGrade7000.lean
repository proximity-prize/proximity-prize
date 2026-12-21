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
  wedge q (q+1) (536-q-u) - wedge q (q+1) (163-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (163-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (536-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 76 (q+1)) 164 - wedge q (low 76 (q+1)) (163-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 76 (q+1)
  let m := min q 163 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (164-2*i) - min (q+1-i) (163-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (163-u-2*i) ≤ b ∧ b < min (q+1-i) (164-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (164-2*i) - min (q+1-i) (163-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (536 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (536 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]


private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]


private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 20678 :=
  block_add (b := 6) (y := 20678) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 132769 :=
  block_add (b := 6) (y := 112091) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 410685 :=
  block_add (b := 6) (y := 277916) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 924950 :=
  block_add (b := 6) (y := 514265) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 1742200 :=
  block_add (b := 6) (y := 817250) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 2925183 :=
  block_add (b := 6) (y := 1182983) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 4532759 :=
  block_add (b := 6) (y := 1607576) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 6619900 :=
  block_add (b := 6) (y := 2087141) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 9237690 :=
  block_add (b := 6) (y := 2617790) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 12433325 :=
  block_add (b := 6) (y := 3195635) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 16250113 :=
  block_add (b := 6) (y := 3816788) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 20727474 :=
  block_add (b := 6) (y := 4477361) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 25899755 :=
  block_add (b := 6) (y := 5172281) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 31767187 :=
  block_add (b := 6) (y := 5867432) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 38298073 :=
  block_add (b := 6) (y := 6530886) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 45437035 :=
  block_add (b := 6) (y := 7138962) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 53095505 :=
  block_add (b := 6) (y := 7658470) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 61186038 :=
  block_add (b := 6) (y := 8090533) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 69625114 :=
  block_add (b := 6) (y := 8439076) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 78333137 :=
  block_add (b := 6) (y := 8708023) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 87234396 :=
  block_add (b := 6) (y := 8901259) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 96257044 :=
  block_add (b := 6) (y := 9022648) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 105333143 :=
  block_add (b := 6) (y := 9076099) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 114398649 :=
  block_add (b := 6) (y := 9065506) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 123393406 :=
  block_add (b := 6) (y := 8994757) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 132261146 :=
  block_add (b := 6) (y := 8867740) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 140949489 :=
  block_add (b := 6) (y := 8688343) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 149412008 :=
  block_add (b := 6) (y := 8462519) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 157631234 :=
  block_add (b := 6) (y := 8219226) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 165606956 :=
  block_add (b := 6) (y := 7975722) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 173339174 :=
  block_add (b := 6) (y := 7732218) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 180827888 :=
  block_add (b := 6) (y := 7488714) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 188073098 :=
  block_add (b := 6) (y := 7245210) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 195074804 :=
  block_add (b := 6) (y := 7001706) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 201833006 :=
  block_add (b := 6) (y := 6758202) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 208347750 :=
  block_add (b := 6) (y := 6514744) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 214619479 :=
  block_add (b := 6) (y := 6271729) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 220649149 :=
  block_add (b := 6) (y := 6029670) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 226438269 :=
  block_add (b := 6) (y := 5789120) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 231988802 :=
  block_add (b := 6) (y := 5550533) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 237303174 :=
  block_add (b := 6) (y := 5314372) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 242384196 :=
  block_add (b := 6) (y := 5081022) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 247235030 :=
  block_add (b := 6) (y := 4850834) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 251859179 :=
  block_add (b := 6) (y := 4624149) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 256260480 :=
  block_add (b := 6) (y := 4401301) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 260443010 :=
  block_add (b := 6) (y := 4182530) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 264411149 :=
  block_add (b := 6) (y := 3968139) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 268169488 :=
  block_add (b := 6) (y := 3758339) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 271722848 :=
  block_add (b := 6) (y := 3553360) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 275076265 :=
  block_add (b := 6) (y := 3353417) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 278234947 :=
  block_add (b := 6) (y := 3158682) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 281204270 :=
  block_add (b := 6) (y := 2969323) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 283989766 :=
  block_add (b := 6) (y := 2785496) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 286597095 :=
  block_add (b := 6) (y := 2607329) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 289032054 :=
  block_add (b := 6) (y := 2434959) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 291300536 :=
  block_add (b := 6) (y := 2268482) prefix_330 (by decide +kernel)
private lemma prefix_342 : total fastGrade 342 = 293408529 :=
  block_add (b := 6) (y := 2107993) prefix_336 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 295362105 :=
  block_add (b := 6) (y := 1953576) prefix_342 (by decide +kernel)
private lemma prefix_354 : total fastGrade 354 = 297167400 :=
  block_add (b := 6) (y := 1805295) prefix_348 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 298830612 :=
  block_add (b := 6) (y := 1663212) prefix_354 (by decide +kernel)
private lemma prefix_366 : total fastGrade 366 = 300357953 :=
  block_add (b := 6) (y := 1527341) prefix_360 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 301755696 :=
  block_add (b := 6) (y := 1397743) prefix_366 (by decide +kernel)
private lemma prefix_378 : total fastGrade 378 = 303030119 :=
  block_add (b := 6) (y := 1274423) prefix_372 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 304187499 :=
  block_add (b := 6) (y := 1157380) prefix_378 (by decide +kernel)
private lemma prefix_390 : total fastGrade 390 = 305234114 :=
  block_add (b := 6) (y := 1046615) prefix_384 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 306176199 :=
  block_add (b := 6) (y := 942085) prefix_390 (by decide +kernel)
private lemma prefix_402 : total fastGrade 402 = 307019970 :=
  block_add (b := 6) (y := 843771) prefix_396 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 307771599 :=
  block_add (b := 6) (y := 751629) prefix_402 (by decide +kernel)
private lemma prefix_414 : total fastGrade 414 = 308437175 :=
  block_add (b := 6) (y := 665576) prefix_408 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 309022757 :=
  block_add (b := 6) (y := 585582) prefix_414 (by decide +kernel)
private lemma prefix_426 : total fastGrade 426 = 309534260 :=
  block_add (b := 6) (y := 511503) prefix_420 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 309977540 :=
  block_add (b := 6) (y := 443280) prefix_426 (by decide +kernel)
private lemma prefix_438 : total fastGrade 438 = 310358336 :=
  block_add (b := 6) (y := 380796) prefix_432 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 310682236 :=
  block_add (b := 6) (y := 323900) prefix_438 (by decide +kernel)
private lemma prefix_450 : total fastGrade 450 = 310954700 :=
  block_add (b := 6) (y := 272464) prefix_444 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 311181020 :=
  block_add (b := 6) (y := 226320) prefix_450 (by decide +kernel)
private lemma prefix_462 : total fastGrade 462 = 311366320 :=
  block_add (b := 6) (y := 185300) prefix_456 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 311515534 :=
  block_add (b := 6) (y := 149214) prefix_462 (by decide +kernel)
private lemma prefix_474 : total fastGrade 474 = 311633367 :=
  block_add (b := 6) (y := 117833) prefix_468 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 311724272 :=
  block_add (b := 6) (y := 90905) prefix_474 (by decide +kernel)
private lemma prefix_486 : total fastGrade 486 = 311792484 :=
  block_add (b := 6) (y := 68212) prefix_480 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 311841913 :=
  block_add (b := 6) (y := 49429) prefix_486 (by decide +kernel)
private lemma prefix_498 : total fastGrade 498 = 311876209 :=
  block_add (b := 6) (y := 34296) prefix_492 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 311898694 :=
  block_add (b := 6) (y := 22485) prefix_498 (by decide +kernel)
private lemma prefix_509 : total fastGrade 509 = 311910571 :=
  block_add (b := 5) (y := 11877) prefix_504 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 509 ≤ 311910571 := by
  change (∑ q ∈ range 509, ∑ u ∈ range (536 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 163)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 509, ∑ u ∈ range (536 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 509 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 311910571 := prefix_509
end Koala7000.ScalarCore
