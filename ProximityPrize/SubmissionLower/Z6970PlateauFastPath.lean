import ProximityPrize.SubmissionLower.Z6970PlateauNaturalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace ExpandedPlateauNatural6970

private theorem ceiling_le {a d x : ℕ} (hd : 0 < d) (h : a ≤ d*x) :
    ceiling a d ≤ x := by
  unfold ceiling
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm x d]
  omega

private def fastClip (offset lo hi : ℕ) (l : Ray) : ℕ :=
  let y := l.base + l.slope * lo
  if offset ≤ y then polynomial (y-offset) l.slope (hi-lo) / 6
  else clipped offset lo hi l

private theorem fastClip_eq (offset lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastClip offset lo hi l = clipped offset lo hi l := by
  by_cases good : offset ≤ l.base + l.slope * lo
  · simp only [fastClip, ite_eq_left good]
    have hc : ceiling (offset-l.base) l.slope ≤ lo :=
      ceiling_le hd (by omega)
    unfold clipped
    simp only [max_eq_left hc]
    by_cases hz : hi ≤ lo
    · simp [hz, Nat.sub_eq_zero_of_le hz, polynomial]
    · simp [hz]
  · simp only [fastClip, ite_eq_right good]

private def fastBill (lo hi : ℕ) (l : Ray) : ℕ :=
  if hi ≤ lo then 0 else fastClip 10000 lo hi l - fastClip 11835 lo hi l

private theorem fastBill_eq (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastBill lo hi l = bill lo hi l := by
  simp only [fastBill, bill, fastClip_eq _ _ _ _ hd]

private def fastStop (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => max lo hi
  | k :: ks =>
      if l.base + l.slope*lo ≤ k.base + k.slope*lo then lo
      else min (ceiling (l.base-k.base) (k.slope-l.slope)) (fastStop lo hi l ks)

private theorem fastStop_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (ord : ∀ k ∈ ls, l.slope < k.slope) :
    fastStop lo hi l ls = max lo (stop hi l ls) := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    have hk := ord k (by simp)
    have hd : 0 < k.slope-l.slope := by omega
    specialize ih (fun a ha => ord a (List.mem_cons_of_mem _ ha))
    simp only [fastStop, stop]
    by_cases done : l.base + l.slope*lo ≤ k.base + k.slope*lo
    · rw [ite_eq_left done]
      have hcross : (l.base-k.base) ≤ (k.slope-l.slope)*lo := by
        rw [Nat.sub_mul]
        omega
      exact (max_eq_left ((min_le_left _ _).trans (ceiling_le hd hcross))).symm
    · rw [ite_eq_right done, ih]
      have hcross : lo < ceiling (l.base-k.base) (k.slope-l.slope) := by
        unfold ceiling
        have hdiff : (k.slope-l.slope)*lo < l.base-k.base := by
          have hmul := Nat.mul_le_mul_right lo (Nat.le_of_lt hk)
          rw [Nat.sub_mul]
          omega
        have next : (lo+1)*(k.slope-l.slope) ≤ l.base-k.base + (k.slope-l.slope-1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm lo]
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr next
      omega

def fastIntegrate (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => fastBill lo hi l
  | k :: ks => if hi ≤ lo then 0 else
      let t := fastStop lo hi l (k::ks)
      fastBill lo t l + fastIntegrate t hi k ks

theorem fast_integrate_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (pos : ∀ k ∈ l::ls, 0 < k.slope)
    (ord : (l::ls).Pairwise (fun a b => a.slope < b.slope)) :
    fastIntegrate lo hi l ls = integrate lo hi l ls := by
  induction ls generalizing lo hi l with
  | nil => exact fastBill_eq _ _ _ (pos l (by simp))
  | cons k ks ih =>
    have hpos := pos l (by simp)
    obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
    simp only [fastIntegrate, integrate, fastStop_eq _ _ _ _ higher]
    split
    · rfl
    · rw [fastBill_eq _ _ l hpos, ih _ _ k (fun a ha => pos a (List.mem_cons_of_mem _ ha)) sorted]
      have same : bill lo (max lo (stop hi l (k::ks))) l = bill lo (stop hi l (k::ks)) l := by
        rcases le_total lo (stop hi l (k::ks)) with h|h
        · rw [max_eq_right h]
        · simp [max_eq_left h, bill, h]
      rw [same]

def fastStrip (f c r : ℕ) : ℕ :=
  let n := ExpandedPlateauSum6970.spanLength c f r
  if n = 0 then 0 else
    let pair := rays f c r
    fastIntegrate 0 n pair.1 pair.2

def fastColumn (f c : ℕ) : ℕ :=
  fastStrip f c 0 + fastStrip f c 1 + fastStrip f c 2

def fastColumns (f start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastColumns f start n + fastColumn f (start+n)

theorem fast_strip_eq (f c r : ℕ) : fastStrip f c r = strip f c r := by
  by_cases h : ExpandedPlateauSum6970.spanLength c f r = 0
  · simp only [fastStrip, strip, ite_eq_left h]
  · simp only [fastStrip, strip, ite_eq_right h]
    exact fast_integrate_eq _ _ _ _ (by simp [rays]) (by simp [rays])

theorem fast_columns_eq (f start n : ℕ) : fastColumns f start n = columns f start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fastColumns, columns, ih, fastColumn, column, fast_strip_eq]

theorem row_of_fast_total (f v : ℕ) (hf : f ≤ 500)
    (h : fastColumns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  row_of_total f v hf ((fast_columns_eq f 0 _).symm.trans h)

end ExpandedPlateauNatural6970
