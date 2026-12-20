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
  wedge q (q+1) (354-q-u) - wedge q (q+1) (107-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (107-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (354-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 50 (q+1)) 108 - wedge q (low 50 (q+1)) (107-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 50 (q+1)
  let m := min q 107 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (108-2*i) - min (q+1-i) (107-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (107-u-2*i) ≤ b ∧ b < min (q+1-i) (108-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (108-2*i) - min (q+1-i) (107-u-2*i)) := by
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

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (354 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (354 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]


private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]


private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_6 : total fastGrade 6 = 13622 :=
  block_add (b := 6) (y := 13622) prefix_0 (by decide +kernel)
private lemma prefix_12 : total fastGrade 12 = 86905 :=
  block_add (b := 6) (y := 73283) prefix_6 (by decide +kernel)
private lemma prefix_18 : total fastGrade 18 = 267045 :=
  block_add (b := 6) (y := 180140) prefix_12 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 597350 :=
  block_add (b := 6) (y := 330305) prefix_18 (by decide +kernel)
private lemma prefix_30 : total fastGrade 30 = 1117240 :=
  block_add (b := 6) (y := 519890) prefix_24 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 1862247 :=
  block_add (b := 6) (y := 745007) prefix_30 (by decide +kernel)
private lemma prefix_42 : total fastGrade 42 = 2864015 :=
  block_add (b := 6) (y := 1001768) prefix_36 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 4150300 :=
  block_add (b := 6) (y := 1286285) prefix_42 (by decide +kernel)
private lemma prefix_54 : total fastGrade 54 = 5741078 :=
  block_add (b := 6) (y := 1590778) prefix_48 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 7626056 :=
  block_add (b := 6) (y := 1884978) prefix_54 (by decide +kernel)
private lemma prefix_66 : total fastGrade 66 = 9768833 :=
  block_add (b := 6) (y := 2142777) prefix_60 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 12111950 :=
  block_add (b := 6) (y := 2343117) prefix_66 (by decide +kernel)
private lemma prefix_78 : total fastGrade 78 = 14599984 :=
  block_add (b := 6) (y := 2488034) prefix_72 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 17181394 :=
  block_add (b := 6) (y := 2581410) prefix_78 (by decide +kernel)
private lemma prefix_90 : total fastGrade 90 = 19808551 :=
  block_add (b := 6) (y := 2627157) prefix_84 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 22437715 :=
  block_add (b := 6) (y := 2629164) prefix_90 (by decide +kernel)
private lemma prefix_102 : total fastGrade 102 = 25029034 :=
  block_add (b := 6) (y := 2591319) prefix_96 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 27546544 :=
  block_add (b := 6) (y := 2517510) prefix_102 (by decide +kernel)
private lemma prefix_114 : total fastGrade 114 = 29962894 :=
  block_add (b := 6) (y := 2416350) prefix_108 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 32273044 :=
  block_add (b := 6) (y := 2310150) prefix_114 (by decide +kernel)
private lemma prefix_126 : total fastGrade 126 = 34476994 :=
  block_add (b := 6) (y := 2203950) prefix_120 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 36574744 :=
  block_add (b := 6) (y := 2097750) prefix_126 (by decide +kernel)
private lemma prefix_138 : total fastGrade 138 = 38566294 :=
  block_add (b := 6) (y := 1991550) prefix_132 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 40451655 :=
  block_add (b := 6) (y := 1885361) prefix_138 (by decide +kernel)
private lemma prefix_150 : total fastGrade 150 = 42231089 :=
  block_add (b := 6) (y := 1779434) prefix_144 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 43905383 :=
  block_add (b := 6) (y := 1674294) prefix_150 (by decide +kernel)
private lemma prefix_162 : total fastGrade 162 = 45475797 :=
  block_add (b := 6) (y := 1570414) prefix_156 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 46944029 :=
  block_add (b := 6) (y := 1468232) prefix_162 (by decide +kernel)
private lemma prefix_174 : total fastGrade 174 = 48312158 :=
  block_add (b := 6) (y := 1368129) prefix_168 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 49582596 :=
  block_add (b := 6) (y := 1270438) prefix_174 (by decide +kernel)
private lemma prefix_186 : total fastGrade 186 = 50758027 :=
  block_add (b := 6) (y := 1175431) prefix_180 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 51841422 :=
  block_add (b := 6) (y := 1083395) prefix_186 (by decide +kernel)
private lemma prefix_198 : total fastGrade 198 = 52835955 :=
  block_add (b := 6) (y := 994533) prefix_192 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 53745006 :=
  block_add (b := 6) (y := 909051) prefix_198 (by decide +kernel)
private lemma prefix_210 : total fastGrade 210 = 54572123 :=
  block_add (b := 6) (y := 827117) prefix_204 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 55321015 :=
  block_add (b := 6) (y := 748892) prefix_210 (by decide +kernel)
private lemma prefix_222 : total fastGrade 222 = 55995497 :=
  block_add (b := 6) (y := 674482) prefix_216 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 56599504 :=
  block_add (b := 6) (y := 604007) prefix_222 (by decide +kernel)
private lemma prefix_234 : total fastGrade 234 = 57137040 :=
  block_add (b := 6) (y := 537536) prefix_228 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 57612187 :=
  block_add (b := 6) (y := 475147) prefix_234 (by decide +kernel)
private lemma prefix_246 : total fastGrade 246 = 58029052 :=
  block_add (b := 6) (y := 416865) prefix_240 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 58391780 :=
  block_add (b := 6) (y := 362728) prefix_246 (by decide +kernel)
private lemma prefix_258 : total fastGrade 258 = 58704515 :=
  block_add (b := 6) (y := 312735) prefix_252 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 58971398 :=
  block_add (b := 6) (y := 266883) prefix_258 (by decide +kernel)
private lemma prefix_270 : total fastGrade 270 = 59196517 :=
  block_add (b := 6) (y := 225119) prefix_264 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 59383910 :=
  block_add (b := 6) (y := 187393) prefix_270 (by decide +kernel)
private lemma prefix_282 : total fastGrade 282 = 59537564 :=
  block_add (b := 6) (y := 153654) prefix_276 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 59661347 :=
  block_add (b := 6) (y := 123783) prefix_282 (by decide +kernel)
private lemma prefix_294 : total fastGrade 294 = 59759027 :=
  block_add (b := 6) (y := 97680) prefix_288 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 59834236 :=
  block_add (b := 6) (y := 75209) prefix_294 (by decide +kernel)
private lemma prefix_306 : total fastGrade 306 = 59890438 :=
  block_add (b := 6) (y := 56202) prefix_300 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 59930917 :=
  block_add (b := 6) (y := 40479) prefix_306 (by decide +kernel)
private lemma prefix_318 : total fastGrade 318 = 59958738 :=
  block_add (b := 6) (y := 27821) prefix_312 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 59976714 :=
  block_add (b := 6) (y := 17976) prefix_318 (by decide +kernel)
private lemma prefix_330 : total fastGrade 330 = 59987387 :=
  block_add (b := 6) (y := 10673) prefix_324 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 59992981 :=
  block_add (b := 6) (y := 5594) prefix_330 (by decide +kernel)
private lemma prefix_337 : total fastGrade 337 = 59993556 :=
  block_add (b := 1) (y := 575) prefix_336 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 337 ≤ 59993556 := by
  change (∑ q ∈ range 337, ∑ u ∈ range (354 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 107)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 337, ∑ u ∈ range (354 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 337 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 59993556 := prefix_337

private def hallCenter (q : ℕ) : ℕ := (330 - q) / 3

private def hallCredit (q : ℕ) : ℕ :=
  if 260 ≤ q ∧ q ≤ 330 then
    low (rowSum q (hallCenter q)) (colSum q (hallCenter q)) - coverPrice q (hallCenter q) 24
  else 0

private noncomputable def rankAt (q u : ℕ) : ℕ := (CJ0.blockMatrix source q ((u : ℤ) - 107)).rank

private lemma rank_nominal (q u : ℕ) : rankAt q u ≤ nominalCut q u :=
  (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)

private lemma grade_credit (q : ℕ) :
    (∑ u ∈ range (354 - q), rankAt q u) + hallCredit q ≤ fastGrade q := by
  unfold hallCredit
  rw [fastGrade_eq]
  split
  · rename_i hq
    let s := range (354 - q)
    let w := hallCenter q
    have hw : w ∈ s := by
      change (330 - q) / 3 ∈ range (354 - q)
      rw [mem_range]
      omega
    change (∑ u ∈ s, rankAt q u) +
      (low (rowSum q w) (colSum q w) - coverPrice q w 24) ≤ ∑ u ∈ s, nominalCut q u
    have left := sum_erase_add s (rankAt q) hw
    have right := sum_erase_add s (nominalCut q) hw
    have rest : (∑ u ∈ s.erase w, rankAt q u) ≤ ∑ u ∈ s.erase w, nominalCut q u :=
      sum_le_sum fun u _ => rank_nominal q u
    have basic := rank_nominal q w
    have cover : rankAt q w ≤ coverPrice q w 24 :=
      (block_rank_le_cut q w).trans (rank_le_coverPrice q w 24 (by decide))
    rw [← left, ← right, low_eq, rowSum_eq, colSum_eq]
    change (∑ u ∈ s.erase w, rankAt q u) + rankAt q w +
      (nominalCut q w - coverPrice q w 24) ≤ _
    omega
  · simpa using (sum_le_sum (fun u _ => rank_nominal q u) :
      (∑ u ∈ range (354 - q), rankAt q u) ≤ ∑ u ∈ range (354 - q), nominalCut q u)

private lemma credit_add {a b x y : ℕ} (hp : total hallCredit a = x)
    (ht : total (fun i => hallCredit (a+i)) b = y) : total hallCredit (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma credit_0 : total hallCredit 0 = 0 := rfl
private lemma credit_5 : total hallCredit 5 = 0 :=
  credit_add (b := 5) (y := 0) credit_0 (by decide +kernel)
private lemma credit_10 : total hallCredit 10 = 0 :=
  credit_add (b := 5) (y := 0) credit_5 (by decide +kernel)
private lemma credit_15 : total hallCredit 15 = 0 :=
  credit_add (b := 5) (y := 0) credit_10 (by decide +kernel)
private lemma credit_20 : total hallCredit 20 = 0 :=
  credit_add (b := 5) (y := 0) credit_15 (by decide +kernel)
private lemma credit_25 : total hallCredit 25 = 0 :=
  credit_add (b := 5) (y := 0) credit_20 (by decide +kernel)
private lemma credit_30 : total hallCredit 30 = 0 :=
  credit_add (b := 5) (y := 0) credit_25 (by decide +kernel)
private lemma credit_35 : total hallCredit 35 = 0 :=
  credit_add (b := 5) (y := 0) credit_30 (by decide +kernel)
private lemma credit_40 : total hallCredit 40 = 0 :=
  credit_add (b := 5) (y := 0) credit_35 (by decide +kernel)
private lemma credit_45 : total hallCredit 45 = 0 :=
  credit_add (b := 5) (y := 0) credit_40 (by decide +kernel)
private lemma credit_50 : total hallCredit 50 = 0 :=
  credit_add (b := 5) (y := 0) credit_45 (by decide +kernel)
private lemma credit_55 : total hallCredit 55 = 0 :=
  credit_add (b := 5) (y := 0) credit_50 (by decide +kernel)
private lemma credit_60 : total hallCredit 60 = 0 :=
  credit_add (b := 5) (y := 0) credit_55 (by decide +kernel)
private lemma credit_65 : total hallCredit 65 = 0 :=
  credit_add (b := 5) (y := 0) credit_60 (by decide +kernel)
private lemma credit_70 : total hallCredit 70 = 0 :=
  credit_add (b := 5) (y := 0) credit_65 (by decide +kernel)
private lemma credit_75 : total hallCredit 75 = 0 :=
  credit_add (b := 5) (y := 0) credit_70 (by decide +kernel)
private lemma credit_80 : total hallCredit 80 = 0 :=
  credit_add (b := 5) (y := 0) credit_75 (by decide +kernel)
private lemma credit_85 : total hallCredit 85 = 0 :=
  credit_add (b := 5) (y := 0) credit_80 (by decide +kernel)
private lemma credit_90 : total hallCredit 90 = 0 :=
  credit_add (b := 5) (y := 0) credit_85 (by decide +kernel)
private lemma credit_95 : total hallCredit 95 = 0 :=
  credit_add (b := 5) (y := 0) credit_90 (by decide +kernel)
private lemma credit_100 : total hallCredit 100 = 0 :=
  credit_add (b := 5) (y := 0) credit_95 (by decide +kernel)
private lemma credit_105 : total hallCredit 105 = 0 :=
  credit_add (b := 5) (y := 0) credit_100 (by decide +kernel)
private lemma credit_110 : total hallCredit 110 = 0 :=
  credit_add (b := 5) (y := 0) credit_105 (by decide +kernel)
private lemma credit_115 : total hallCredit 115 = 0 :=
  credit_add (b := 5) (y := 0) credit_110 (by decide +kernel)
private lemma credit_120 : total hallCredit 120 = 0 :=
  credit_add (b := 5) (y := 0) credit_115 (by decide +kernel)
private lemma credit_125 : total hallCredit 125 = 0 :=
  credit_add (b := 5) (y := 0) credit_120 (by decide +kernel)
private lemma credit_130 : total hallCredit 130 = 0 :=
  credit_add (b := 5) (y := 0) credit_125 (by decide +kernel)
private lemma credit_135 : total hallCredit 135 = 0 :=
  credit_add (b := 5) (y := 0) credit_130 (by decide +kernel)
private lemma credit_140 : total hallCredit 140 = 0 :=
  credit_add (b := 5) (y := 0) credit_135 (by decide +kernel)
private lemma credit_145 : total hallCredit 145 = 0 :=
  credit_add (b := 5) (y := 0) credit_140 (by decide +kernel)
private lemma credit_150 : total hallCredit 150 = 0 :=
  credit_add (b := 5) (y := 0) credit_145 (by decide +kernel)
private lemma credit_155 : total hallCredit 155 = 0 :=
  credit_add (b := 5) (y := 0) credit_150 (by decide +kernel)
private lemma credit_160 : total hallCredit 160 = 0 :=
  credit_add (b := 5) (y := 0) credit_155 (by decide +kernel)
private lemma credit_165 : total hallCredit 165 = 0 :=
  credit_add (b := 5) (y := 0) credit_160 (by decide +kernel)
private lemma credit_170 : total hallCredit 170 = 0 :=
  credit_add (b := 5) (y := 0) credit_165 (by decide +kernel)
private lemma credit_175 : total hallCredit 175 = 0 :=
  credit_add (b := 5) (y := 0) credit_170 (by decide +kernel)
private lemma credit_180 : total hallCredit 180 = 0 :=
  credit_add (b := 5) (y := 0) credit_175 (by decide +kernel)
private lemma credit_185 : total hallCredit 185 = 0 :=
  credit_add (b := 5) (y := 0) credit_180 (by decide +kernel)
private lemma credit_190 : total hallCredit 190 = 0 :=
  credit_add (b := 5) (y := 0) credit_185 (by decide +kernel)
private lemma credit_195 : total hallCredit 195 = 0 :=
  credit_add (b := 5) (y := 0) credit_190 (by decide +kernel)
private lemma credit_200 : total hallCredit 200 = 0 :=
  credit_add (b := 5) (y := 0) credit_195 (by decide +kernel)
private lemma credit_205 : total hallCredit 205 = 0 :=
  credit_add (b := 5) (y := 0) credit_200 (by decide +kernel)
private lemma credit_210 : total hallCredit 210 = 0 :=
  credit_add (b := 5) (y := 0) credit_205 (by decide +kernel)
private lemma credit_215 : total hallCredit 215 = 0 :=
  credit_add (b := 5) (y := 0) credit_210 (by decide +kernel)
private lemma credit_220 : total hallCredit 220 = 0 :=
  credit_add (b := 5) (y := 0) credit_215 (by decide +kernel)
private lemma credit_225 : total hallCredit 225 = 0 :=
  credit_add (b := 5) (y := 0) credit_220 (by decide +kernel)
private lemma credit_230 : total hallCredit 230 = 0 :=
  credit_add (b := 5) (y := 0) credit_225 (by decide +kernel)
private lemma credit_235 : total hallCredit 235 = 0 :=
  credit_add (b := 5) (y := 0) credit_230 (by decide +kernel)
private lemma credit_240 : total hallCredit 240 = 0 :=
  credit_add (b := 5) (y := 0) credit_235 (by decide +kernel)
private lemma credit_245 : total hallCredit 245 = 0 :=
  credit_add (b := 5) (y := 0) credit_240 (by decide +kernel)
private lemma credit_250 : total hallCredit 250 = 0 :=
  credit_add (b := 5) (y := 0) credit_245 (by decide +kernel)
private lemma credit_255 : total hallCredit 255 = 0 :=
  credit_add (b := 5) (y := 0) credit_250 (by decide +kernel)
private lemma credit_260 : total hallCredit 260 = 0 :=
  credit_add (b := 5) (y := 0) credit_255 (by decide +kernel)
private lemma credit_265 : total hallCredit 265 = 79 :=
  credit_add (b := 5) (y := 79) credit_260 (by decide +kernel)
private lemma credit_270 : total hallCredit 270 = 334 :=
  credit_add (b := 5) (y := 255) credit_265 (by decide +kernel)
private lemma credit_275 : total hallCredit 275 = 783 :=
  credit_add (b := 5) (y := 449) credit_270 (by decide +kernel)
private lemma credit_280 : total hallCredit 280 = 1380 :=
  credit_add (b := 5) (y := 597) credit_275 (by decide +kernel)
private lemma credit_285 : total hallCredit 285 = 2045 :=
  credit_add (b := 5) (y := 665) credit_280 (by decide +kernel)
private lemma credit_290 : total hallCredit 290 = 2742 :=
  credit_add (b := 5) (y := 697) credit_285 (by decide +kernel)
private lemma credit_295 : total hallCredit 295 = 3446 :=
  credit_add (b := 5) (y := 704) credit_290 (by decide +kernel)
private lemma credit_300 : total hallCredit 300 = 4173 :=
  credit_add (b := 5) (y := 727) credit_295 (by decide +kernel)
private lemma credit_305 : total hallCredit 305 = 4875 :=
  credit_add (b := 5) (y := 702) credit_300 (by decide +kernel)
private lemma credit_310 : total hallCredit 310 = 5563 :=
  credit_add (b := 5) (y := 688) credit_305 (by decide +kernel)
private lemma credit_315 : total hallCredit 315 = 6188 :=
  credit_add (b := 5) (y := 625) credit_310 (by decide +kernel)
private lemma credit_320 : total hallCredit 320 = 6713 :=
  credit_add (b := 5) (y := 525) credit_315 (by decide +kernel)
private lemma credit_325 : total hallCredit 325 = 7100 :=
  credit_add (b := 5) (y := 387) credit_320 (by decide +kernel)
private lemma credit_330 : total hallCredit 330 = 7293 :=
  credit_add (b := 5) (y := 193) credit_325 (by decide +kernel)
private lemma credit_335 : total hallCredit 335 = 7319 :=
  credit_add (b := 5) (y := 26) credit_330 (by decide +kernel)
private lemma credit_337 : total hallCredit 337 = 7319 :=
  credit_add (b := 2) (y := 0) credit_335 (by decide +kernel)

theorem prefix_bound_7045 : CJ0.prefixRank source 337 ≤ 59986237 := by
  change (∑ q ∈ range 337, ∑ u ∈ range (354 - q), rankAt q u) ≤ _
  have h : (∑ q ∈ range 337, ((∑ u ∈ range (354 - q), rankAt q u) + hallCredit q)) ≤
      ∑ q ∈ range 337, fastGrade q := sum_le_sum fun q _ => grade_credit q
  have hc : (∑ q ∈ range 337, hallCredit q) = 7319 :=
    (total_eq_sum hallCredit 337).symm.trans credit_337
  have hn : (∑ q ∈ range 337, fastGrade q) = 59993556 :=
    (total_eq_sum fastGrade 337).symm.trans prefix_337
  rw [sum_add_distrib,hc,hn] at h
  omega

#print axioms prefix_bound_7045

end Koala7000.ScalarCore
