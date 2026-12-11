import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.LocalMoments

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411H16Moments

open scoped BigOperators
open B6407GradedShear
open B6407TotalDegree (diagonalTop gradeCount gradeCharge momentsAt moments)
open B6407HomogeneousShear (cut)
open B6401ContactKerD (rankKerD)
open B6402LocalMoments (localMoment basic high)

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

def polyTri12 (m K : ℤ) : ℤ :=
  6 * K * (m * m + m) - 3 * (2 * m + 1) * K * (K - 1) + K * (K - 1) * (2 * K - 1)

def polyRect6 (m s K : ℤ) : ℤ :=
  6 * (s - 1) * m * K - 3 * (m + s - 1) * K * (K - 1) + K * (K - 1) * (2 * K - 1)

def polyBasic24 (m K sh : ℤ) : ℤ :=
  let c0 := 6 * sh * (m * m + m) + 4 * (m ^ 3 - m)
  let c1 := -6 * m * m + 6 * m + 4 - 6 * sh * (2 * m + 1)
  2 * c0 * K + c1 * K * (K - 1) + (2 * sh - 2) * K * (K - 1) * (2 * K - 1) + K * K * (K - 1) * (K - 1)

def polyHigh24 (m s K : ℤ) : ℤ :=
  let a := m
  let b := s - 1
  let c := 2 * m + s
  12 * a * b * c * K - 6 * (a * b + a * c + b * c) * K * (K - 1) +
    2 * (a + b + c) * K * (K - 1) * (2 * K - 1) - 3 * K * K * (K - 1) * (K - 1)

def rankKerDNum12 (m s : ℕ) : ℤ :=
  let K0 : ℤ := (min (s + 1) m : ℕ)
  let K1 : ℤ := (min s m : ℕ)
  let K2 : ℤ := (min (s - 1) m : ℕ)
  polyTri12 m K0 + polyTri12 m K1 + 2 * polyRect6 m s K2

def localMomentNum24 (m s : ℕ) : ℤ :=
  let K0 : ℤ := (min (s + 1) m : ℕ)
  let K1 : ℤ := (min s m : ℕ)
  let K2 : ℤ := (min (s - 1) m : ℕ)
  polyBasic24 m K0 0 + polyBasic24 m K1 1 + polyHigh24 m s K2

private theorem sum_tri_12 (m K : ℕ) (hK : K ≤ m) :
    12 * ((∑ q ∈ Finset.range K, (m - q) * (m - q + 1) / 2 : ℕ) : ℤ) = polyTri12 m K := by
  induction K with
  | zero => simp [polyTri12]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
    have hdiv : ((m - k) * (m - k + 1) / 2) * 2 = (m - k) * (m - k + 1) :=
      Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (m - k))
    have hdivZ : (((m - k) * (m - k + 1) / 2 : ℕ) : ℤ) * 2 = ((m : ℤ) - k) * ((m : ℤ) - k + 1) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) hdiv
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : k ≤ m)] at h
      exact h
    unfold polyTri12
    rw [Nat.cast_succ]
    linear_combination 6 * hdivZ

private theorem sum_rect_6 (m s K : ℕ) (hm : K ≤ m) (hs : K ≤ s - 1) :
    6 * ((∑ q ∈ Finset.range K, (s - 1 - q) * (m - q) : ℕ) : ℤ) = polyRect6 m s K := by
  induction K with
  | zero => simp [polyRect6]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega) (by omega)]
    have hs1 : 1 ≤ s := by omega
    have hks : k ≤ s - 1 := by omega
    have hkm : k ≤ m := by omega
    push_cast [Nat.cast_sub hks, Nat.cast_sub hs1, Nat.cast_sub hkm]
    unfold polyRect6
    ring

private theorem three_dvd_cube_sub (n : ℕ) : 3 ∣ (n ^ 3 - n) := by
  have h : n ^ 3 - n = (n - 1) * n * (n + 1) := by
    cases n with
    | zero => decide
    | succ k =>
      have h1 : (k + 1) ^ 3 = k * (k + 1) * (k + 2) + (k + 1) := by ring
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [h]
  cases n with
  | zero => simp
  | succ k =>
    have h3 : (k % 3 = 0) ∨ (k % 3 = 1) ∨ (k % 3 = 2) := by omega
    rcases h3 with h0 | h1 | h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _

private theorem sum_basic_24 (m K sh : ℕ) (hK : K ≤ m) :
    24 * ((∑ q ∈ Finset.range K, basic (q + sh) (m - q) : ℕ) : ℤ) = polyBasic24 m K sh := by
  induction K with
  | zero => simp [polyBasic24]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
    let n := m - k
    have hkm : k ≤ m := by omega
    have h2 : (n * (n + 1) / 2) * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
    have h3 : ((n ^ 3 - n) / 3) * 3 = n ^ 3 - n := Nat.div_mul_cancel (three_dvd_cube_sub n)
    have hn3 : n ≤ n ^ 3 := by
      cases n with
      | zero => decide
      | succ t =>
        have : (t + 1) ^ 3 = (t + 1) + t * (t + 1) * (t + 2) := by ring
        omega
    have h2Z : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 = ((m : ℤ) - k) * ((m : ℤ) - k + 1) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add] at h
      have hnZ : (n : ℤ) = (m : ℤ) - k := Nat.cast_sub hkm
      rw [hnZ] at h
      simpa using h
    have h3Z : (((n ^ 3 - n) / 3 : ℕ) : ℤ) * 3 = ((m : ℤ) - k) ^ 3 - ((m : ℤ) - k) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) h3
      rw [Nat.cast_mul, Nat.cast_sub hn3, Nat.cast_pow] at h
      have hnZ : (n : ℤ) = (m : ℤ) - k := Nat.cast_sub hkm
      rw [hnZ] at h
      simpa using h
    have hbas : (basic (k + sh) n : ℤ) = ((k : ℤ) + sh) * ((n * (n + 1) / 2 : ℕ) : ℤ) + (((n ^ 3 - n) / 3 : ℕ) : ℤ) := by
      unfold basic
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add]
    change _ + 24 * (basic (k + sh) n : ℤ) = _
    rw [hbas]
    unfold polyBasic24
    rw [Nat.cast_succ]
    linear_combination 12 * ((k : ℤ) + sh) * h2Z + 8 * h3Z

private theorem sum_high_24 (m s K : ℕ) (hm : K ≤ m) (hs : K ≤ s - 1) :
    24 * ((∑ q ∈ Finset.range K, high q (m - q) (s - q + 1 - 2) : ℕ) : ℤ) = polyHigh24 m s K := by
  induction K with
  | zero => simp [polyHigh24]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega) (by omega)]
    let n := m - k
    let c := s - 1 - k
    have hc_eq : s - k + 1 - 2 = c := by dsimp [c]; omega
    have hkm : k ≤ m := by omega
    have hs1 : 1 ≤ s := by omega
    have hks : k ≤ s - 1 := by omega
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have h2 : (c * (c - 1) / 2) * 2 = c * (c - 1) := by
      cases hc : c with
      | zero => omega
      | succ t =>
        simp only [Nat.succ_sub_one]
        simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one t)
    have hnZ : (n : ℤ) = (m : ℤ) - k := Nat.cast_sub hkm
    have hcZ : (c : ℤ) = (s : ℤ) - 1 - k := by
      dsimp only [c]; rw [Nat.cast_sub hks, Nat.cast_sub hs1]; push_cast; ring
    have h2Z : ((c * (c - 1) / 2 : ℕ) : ℤ) * 2 = ((s : ℤ) - 1 - k) * ((s : ℤ) - 1 - k - 1) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc1, hcZ] at h
      simpa using h
    have hhi : (high k n c : ℤ) =
        ((m : ℤ) - k) * (((s : ℤ) - 1 - k) * ((k : ℤ) + 2) + ((c * (c - 1) / 2 : ℕ) : ℤ)) +
        ((s : ℤ) - 1 - k) * (((m : ℤ) - k) * (((m : ℤ) - k) - 1)) := by
      unfold high
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, hnZ, hcZ]
      push_cast; ring
    rw [hc_eq]
    change _ + 24 * (high k n c : ℤ) = _
    rw [hhi]
    unfold polyHigh24
    rw [Nat.cast_succ]
    linear_combination 12 * ((m : ℤ) - k) * h2Z

private theorem sum_range_ite_le {M : Type*} [AddCommMonoid M] (N K : ℕ) (f : ℕ → M) (hKN : K ≤ N) :
    (∑ q ∈ Finset.range N, if q < K then f q else 0) = ∑ q ∈ Finset.range K, f q := by
  rw [← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem rankKerD_closed (m s : ℕ) : 12 * (rankKerD m s : ℤ) = rankKerDNum12 m s := by
  unfold rankKerD rankKerDNum12
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ q ∈ Finset.range (min (s + 1) m), if q + 1 ≤ s then (m - q) * (m - q + 1) / 2 else 0) =
      ∑ q ∈ Finset.range (min s m), (m - q) * (m - q + 1) / 2 := by
    trans ∑ q ∈ Finset.range (min (s + 1) m), if q < min s m then (m - q) * (m - q + 1) / 2 else 0
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqm := Finset.mem_range.mp hq
      by_cases h : q + 1 ≤ s <;> by_cases h' : q < min s m <;> simp [h, h'] <;> omega
    · exact sum_range_ite_le _ _ _ (by omega)
  have h2 : (∑ q ∈ Finset.range (min (s + 1) m), if q + 2 ≤ s then (s - 1 - q) * (m - q) else 0) =
      ∑ q ∈ Finset.range (min (s - 1) m), (s - 1 - q) * (m - q) := by
    trans ∑ q ∈ Finset.range (min (s + 1) m), if q < min (s - 1) m then (s - 1 - q) * (m - q) else 0
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqm := Finset.mem_range.mp hq
      by_cases h : q + 2 ≤ s <;> by_cases h' : q < min (s - 1) m <;> simp [h, h'] <;> omega
    · exact sum_range_ite_le _ _ _ (by omega)
  rw [h1, h2, Nat.cast_add, Nat.cast_add]
  have t0 := sum_tri_12 m (min (s + 1) m) (min_le_right _ _)
  have t1 := sum_tri_12 m (min s m) (min_le_right _ _)
  have t2 := sum_rect_6 m s (min (s - 1) m) (min_le_right _ _) (min_le_left _ _)
  linarith only [t0, t1, t2]

theorem localMoment_closed (m s : ℕ) : 24 * (localMoment m s : ℤ) = localMomentNum24 m s := by
  unfold localMoment localMomentNum24
  simp only [Finset.sum_add_distrib]
  have h0 : (∑ q ∈ Finset.range (min (s + 1) m), basic q (m - q)) =
      ∑ q ∈ Finset.range (min (s + 1) m), basic (q + 0) (m - q) := by simp
  have h1 : (∑ q ∈ Finset.range (min (s + 1) m), if q + 1 ≤ s then basic (q + 1) (m - q) else 0) =
      ∑ q ∈ Finset.range (min s m), basic (q + 1) (m - q) := by
    trans ∑ q ∈ Finset.range (min (s + 1) m), if q < min s m then basic (q + 1) (m - q) else 0
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqm := Finset.mem_range.mp hq
      by_cases h : q + 1 ≤ s <;> by_cases h' : q < min s m <;> simp [h, h'] <;> omega
    · exact sum_range_ite_le _ _ _ (by omega)
  have h2 : (∑ q ∈ Finset.range (min (s + 1) m), if q + 2 ≤ s then high q (m - q) (s - q + 1 - 2) else 0) =
      ∑ q ∈ Finset.range (min (s - 1) m), high q (m - q) (s - q + 1 - 2) := by
    trans ∑ q ∈ Finset.range (min (s + 1) m), if q < min (s - 1) m then high q (m - q) (s - q + 1 - 2) else 0
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqm := Finset.mem_range.mp hq
      by_cases h : q + 2 ≤ s <;> by_cases h' : q < min (s - 1) m <;> simp [h, h'] <;> omega
    · exact sum_range_ite_le _ _ _ (by omega)
  rw [h0, h1, h2, Nat.cast_add, Nat.cast_add]
  have t0 := sum_basic_24 m (min (s + 1) m) 0 (min_le_right _ _)
  have t1 := sum_basic_24 m (min s m) 1 (min_le_right _ _)
  have t2 := sum_high_24 m s (min (s - 1) m) (min_le_right _ _) (min_le_left _ _)
  simp only [Nat.cast_zero, Nat.cast_one] at t0 t1
  linarith only [t0, t1, t2]

theorem closed_rank_local_receipt (m s R L : ℕ)
    (hR : rankKerDNum12 m s = 12 * (R : ℤ))
    (hL : localMomentNum24 m s = 24 * (L : ℤ)) :
    rankKerD m s = R ∧ localMoment m s = L := by
  have hr := rankKerD_closed m s
  have hl := localMoment_closed m s
  rw [hR] at hr; rw [hL] at hl
  exact ⟨by exact_mod_cast (by linarith only [hr] : (rankKerD m s : ℤ) = R),
         by exact_mod_cast (by linarith only [hl] : (localMoment m s : ℤ) = L)⟩

private theorem momentsAt_eq_affine (w s J d : ℕ) (hd : d ≤ J) :
    momentsAt w s d =
      (affineMomentAt w s J d 0, affineMomentAt w s J d 1,
       affineMomentAt w s J d 3, affineMomentAt w s J d 4) := by
  have hcut : cut J d = 0 := Nat.sub_eq_zero_of_le hd
  have hw : diagonalWidth s J d = gradeCount s d := by
    simp [diagonalWidth, gradeCount, hcut]
  have hidx : diagonalIndexSum s J d = diagonalTop s d * gradeCount s d / 2 := by
    simp [diagonalIndexSum, hcut, hw, gradeCount, Nat.mul_comm]
  have hch : diagonalChargeSum w s J d = gradeCharge w s d := by
    simp [diagonalChargeSum, gradeCharge, hw, hidx]
  simp [momentsAt, affineMomentAt, hw, hch]

theorem moments_eq_affineMoments (w s J : ℕ) :
    moments w s (J + 1) =
      (affineMoments w s J (J + 1) 0, affineMoments w s J (J + 1) 1,
       affineMoments w s J (J + 1) 3, affineMoments w s J (J + 1) 4) := by
  unfold moments affineMoments
  have p0 : (∑ d ∈ Finset.range (J + 1), momentsAt w s d).1 =
      ∑ d ∈ Finset.range (J + 1), (momentsAt w s d).1 :=
    map_sum (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) _ _
  have p1 : (∑ d ∈ Finset.range (J + 1), momentsAt w s d).2.1 =
      ∑ d ∈ Finset.range (J + 1), (momentsAt w s d).2.1 :=
    map_sum ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ))) _ _
  have p3 : (∑ d ∈ Finset.range (J + 1), momentsAt w s d).2.2.1 =
      ∑ d ∈ Finset.range (J + 1), (momentsAt w s d).2.2.1 :=
    map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) _ _
  have p4 : (∑ d ∈ Finset.range (J + 1), momentsAt w s d).2.2.2 =
      ∑ d ∈ Finset.range (J + 1), (momentsAt w s d).2.2.2 :=
    map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) _ _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only; rw [p0, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact congrArg Prod.fst (momentsAt_eq_affine w s J d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
  · dsimp only; rw [p1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact congrArg (fun p => p.2.1) (momentsAt_eq_affine w s J d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
  · dsimp only; rw [p3, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact congrArg (fun p => p.2.2.1) (momentsAt_eq_affine w s J d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
  · dsimp only; rw [p4, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact congrArg (fun p => p.2.2.2) (momentsAt_eq_affine w s J d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

private theorem t_src_pref0 : affineMoments 1048575 2400 30262 2401 = ![2883601,4613761600,0,4837872762839200,8709380441301269800,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem t_src_pref1 : affineMoments 1048575 2400 30262 30263 = ![69766332,1096909089892,0,1150191366384063100,23250925213663935096400,0,0,0] := by
  apply extendPairReceipt 1048575 2400 30262 2401 13931 0 2400 0 2401 0 0 (by decide) _ _ t_src_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_t_src : B6407TotalDegree.moments 1048575 2400 30263 = (69766332, 1096909089892, 1150191366384063100, 23250925213663935096400) := by
  rw [moments_eq_affineMoments 1048575 2400 30262, t_src_pref1]
  decide +kernel
private theorem t_cof_pref0 : affineMoments 1048575 2399 30257 2400 = ![2881200,4607999200,0,4831830457140400,8694878907624149800,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem t_cof_pref1 : affineMoments 1048575 2399 30257 30258 = ![69726471,1096091013688,0,1149333552209700271,23229723612639101224288,0,0,0] := by
  apply extendPairReceipt 1048575 2399 30257 2400 13929 0 2399 0 2400 0 0 (by decide) _ _ t_cof_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_t_cof : B6407TotalDegree.moments 1048575 2399 30258 = (69726471, 1096091013688, 1149333552209700271, 23229723612639101224288) := by
  rw [moments_eq_affineMoments 1048575 2399 30257, t_cof_pref1]
  decide +kernel
private theorem u2520_src_pref0 : affineMoments 1048575 2520 34550 2521 = ![3178981,5340688080,0,5600109333141960,10585606666971589890,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u2520_src_pref1 : affineMoments 1048575 2520 34550 34551 = ![83910596,1501741545920,0,1574688537141063960,36331710901993194369990,0,0,0] := by
  apply extendPairReceipt 1048575 2520 34550 2521 16015 0 2520 0 2521 0 0 (by decide) _ _ u2520_src_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u2520_src : B6407TotalDegree.moments 1048575 2520 34551 = (83910596, 1501741545920, 1574688537141063960, 36331710901993194369990) := by
  rw [moments_eq_affineMoments 1048575 2520 34550, u2520_src_pref1]
  decide +kernel
private theorem u2520_cof_pref0 : affineMoments 1048575 2519 34545 2520 = ![3176460,5334335160,0,5593447823229420,10568819661991989090,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u2520_cof_pref1 : affineMoments 1048575 2519 34545 34546 = ![83865967,1500712631644,0,1573609643450674027,36301534311093286847194,0,0,0] := by
  apply extendPairReceipt 1048575 2519 34545 2520 16013 0 2519 0 2520 0 0 (by decide) _ _ u2520_cof_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u2520_cof : B6407TotalDegree.moments 1048575 2519 34546 = (83865967, 1500712631644, 1573609643450674027, 36301534311093286847194) := by
  rw [moments_eq_affineMoments 1048575 2519 34545, u2520_cof_pref1]
  decide +kernel
private theorem u2150_src_pref0 : affineMoments 1048575 2150 34550 2151 = ![2314476,3317415600,0,3478557404062200,5610043453401313050,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u2150_src_pref1 : affineMoments 1048575 2150 34550 34551 = ![71990676,1281910531800,0,1344179259338977200,30999490333465040008050,0,0,0] := by
  apply extendPairReceipt 1048575 2150 34550 2151 16200 0 2150 0 2151 0 0 (by decide) _ _ u2150_src_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u2150_src : B6407TotalDegree.moments 1048575 2150 34551 = (71990676, 1281910531800, 1344179259338977200, 30999490333465040008050) := by
  rw [moments_eq_affineMoments 1048575 2150 34550, u2150_src_pref1]
  decide +kernel
private theorem u2150_cof_pref0 : affineMoments 1048575 2149 34545 2150 = ![2312325,3312790950,0,3473708114000775,5599617479769249300,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u2150_cof_pref1 : affineMoments 1048575 2149 34545 34546 = ![71947527,1280944667744,0,1343166478517649527,30971626976399374554744,0,0,0] := by
  apply extendPairReceipt 1048575 2149 34545 2150 16198 0 2149 0 2150 0 0 (by decide) _ _ u2150_cof_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u2150_cof : B6407TotalDegree.moments 1048575 2149 34546 = (71947527, 1280944667744, 1343166478517649527, 30971626976399374554744) := by
  rw [moments_eq_affineMoments 1048575 2149 34545, u2150_cof_pref1]
  decide +kernel
private theorem u1750_src_pref0 : affineMoments 1048575 1750 34550 1751 = ![1533876,1789522000,0,1876447136389000,2463305978294659750,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u1750_src_pref1 : affineMoments 1048575 1750 34550 34551 = ![58950276,1043925898400,0,1094634547795019000,25234184303830943729750,0,0,0] := by
  apply extendPairReceipt 1048575 1750 34550 1751 16400 0 1750 0 1751 0 0 (by decide) _ _ u1750_src_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u1750_src : B6407TotalDegree.moments 1048575 1750 34551 = (58950276, 1043925898400, 1094634547795019000, 25234184303830943729750) := by
  rw [moments_eq_affineMoments 1048575 1750 34550, u1750_src_pref1]
  decide +kernel
private theorem u1750_cof_pref0 : affineMoments 1048575 1749 34545 1750 = ![1532125,1786457750,0,1873234041977375,2457683063074316000,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem u1750_cof_pref1 : affineMoments 1048575 1749 34545 34546 = ![58908727,1043028350744,0,1093693401826662527,25208822430939000592244,0,0,0] := by
  apply extendPairReceipt 1048575 1749 34545 1750 16398 0 1749 0 1750 0 0 (by decide) _ _ u1750_cof_pref0
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem moments_u1750_cof : B6407TotalDegree.moments 1048575 1749 34546 = (58908727, 1043028350744, 1093693401826662527, 25208822430939000592244) := by
  rw [moments_eq_affineMoments 1048575 1749 34545, u1750_cof_pref1]
  decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6411H16Moments
