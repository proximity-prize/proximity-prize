import ProximityPrize.SubmissionLower.ScalarSection
set_option linter.all false

/-! A comparison of the two upper corners when the multiplicity is large.
The two windows have the same trim. Past the last affected cell the two
bills for a given window coincide, so we can compare equal length rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
variable {a b c d e f h i j l m n p q r s t u v w z Y₀ K T M : ℕ}

private def roof (b c s : ℕ) :=
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))

private theorem roof_exact (he : s+b+c ≤ e) (hf : s+b+c ≤ f) (a : ℕ) :
    Tickets.pairedGain a b c s e f = min (3*a) (roof b c s) := by
  have hr : s+b+c ≤ min e f := le_min he hf
  let g := min (3*a) (roof b c s)
  have h₁ : g ≤ 3*a := min_le_left ..
  have h₂ : g ≤ 3*s := (min_le_right ..).trans (min_le_left ..)
  have h₃ : g ≤ s+b+c := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have h₄ : 4*g ≤ 6*s+3*b := by
    have h' : g ≤ (6*s+3*b)/4 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    omega
  apply le_antisymm
  · unfold Tickets.pairedGain Tickets.gain Tickets.limit roof
    dsimp only
    repeat' apply le_min
    all_goals omega
  change g ≤ _
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
  all_goals omega

private def fullCell (a w m i j d s : ℕ) :=
  Hinge.charge w w w m (point a w i j d s)
private def trimCell (a w m Y₀ i j d s : ℕ) :=
  paid a w w w Y₀ m (point a w i j d s)
private def pane (a w m i j d s q : ℕ) :=
  m - (a-w-i+s+j + min (3*q) (roof (w+d-2*j-s) (j-2*d) s))

private theorem pane_eq (h : Fit a w w w Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) (ht : t ≤ a-w-i+s+j)
    (hq : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w w w (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      pane a w m i j d s q := by
  have := h.narrow
  have h₀ : w-((w+d-2*j-s)+2*(j-2*d)+3*d) = s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,h₀,roof_exact (by omega) (by omega)]
  have h₁ : roof (w+d-2*j-s) (j-2*d) s ≤ 3*s := min_le_left ..
  unfold pane
  omega

private theorem cells (h : Fit a w w w Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) (m : ℕ) :
    fullCell a w m i j d s = pane a w m i j d s s ∧
    trimCell a w m Y₀ i j d s =
      if Y₀-i-j ≤ s then pane a w m i j d s (s-(Y₀-i-j)) else 0 := by
  have := h.tall
  have := h.narrow
  constructor
  · exact pane_eq h hi hj hd hs (t:=0) (by omega) (by omega)
  unfold trimCell paid
  simp only [kept_iff h hi hj hd hs]
  split
  next hr =>
    rw [charge,(info h hi hj hd hs).1]
    exact pane_eq h hi hj hd hs (t:=offset (a+w-Y₀) (a-i))
      (by unfold offset;omega) (by unfold offset;omega)
  rfl

private theorem flat_end (h : Fit a w w w Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) (m : ℕ)
    (hT : w+3*Y₀ ≤ 3*s+4*j) :
    fullCell a w m i j d s = trimCell a w m Y₀ i j d s := by
  have := h.narrow
  obtain ⟨h₀,h₁⟩ := cells h hi hj hd hs m
  rw [h₀,h₁,ite_eq_left (by omega)]
  have hb : roof (w+d-2*j-s) (j-2*d) s ≤ s+(w+d-2*j-s)+(j-2*d) :=
    (min_le_right ..).trans (min_le_left ..)
  unfold pane
  rw [min_eq_right (by omega),min_eq_right (by omega)]

private theorem roof_shift (b c s : ℕ) :
    roof b c s ≤ roof (b-4) c s + 4 ∧ roof (b-4) c s ≤ roof b c s := by
  unfold roof
  omega

private theorem cell_compare (h : Fit a w w w Y₀)
    (h' : Fit (a-10) (w-4) (w-4) (w-4) Y₀)
    (hi : i < Y₀) (hj : j < Y₀-i) (hd : d < j/2+1)
    (hs : s < (w-4)+d-2*j+1) (hw : 4 ≤ w) (ha : 10 ≤ a)
    (hK : K ≤ 6) (_hm : K ≤ m) :
    fullCell (a-10) (w-4) (m-K) i j d s + trimCell a w m Y₀ i j d s ≤
      fullCell a w m i j d s + trimCell (a-10) (w-4) (m-K) Y₀ i j d s + (10-K) := by
  have ht := h.tall
  have hv := h'.tall
  have hy := h'.narrow
  obtain ⟨h₁,h₂⟩ := cells h hi hj hd (s:=s) (by omega) m
  obtain ⟨h₃,h₄⟩ := cells h' hi hj hd hs (m-K)
  rw [h₁,h₂,h₃,h₄]
  have hgap : a-w-i = (a-10-(w-4)-i)+6 := by omega
  have hr := roof_shift (w+d-2*j-s) (j-2*d) s
  have hr' : w-4+d-2*j-s = w+d-2*j-s-4 := by omega
  have A (q : ℕ) : pane a w m i j d s q ≤ pane (a-10) (w-4) (m-K) i j d s q ∧
      pane (a-10) (w-4) (m-K) i j d s q ≤ pane a w m i j d s q + (10-K) := by
    unfold pane
    rw [hr']
    omega
  have hA := (A s).2
  have hB := (A (s-(Y₀-i-j))).1
  split <;> omega

private def cutLine (w Y₀ j : ℕ) := (w+3*Y₀+2-4*j)/3

private def rawRow (a w m Y₀ i j d s : ℕ) :=
  (fullCell a w m i j d s:ℤ) - trimCell a w m Y₀ i j d s

private theorem keep_part (h : Fit a w w w Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (he : T ≤ w+d-2*j+1) (hs : w+3*Y₀ ≤ 3*T+4*j) (m : ℕ) :
    (∑ s ∈ range (w+d-2*j+1), rawRow a w m Y₀ i j d s) =
      ∑ s ∈ range T, rawRow a w m Y₀ i j d s := by
  refine (sum_subset (range_mono he) ?_).symm
  intro s hn ht
  have H := mem_range.mp hn
  have G : T ≤ s := le_of_not_gt (fun hx => ht (mem_range.mpr hx))
  rw [rawRow,flat_end h hi hj hd H m (by omega),sub_self]

private theorem compare_row (h : Fit a w w w Y₀)
    (h' : Fit (a-10) (w-4) (w-4) (w-4) Y₀)
    (hi : i < Y₀) (hj : j < Y₀-i) (hd : d < j/2+1)
    (hw : 4 ≤ w) (ha : 10 ≤ a) (hy : 5*Y₀+12 ≤ 2*w)
    (hK : K ≤ 6) (hm : K ≤ m) :
    (∑ s ∈ range (w-4+d-2*j+1), rawRow (a-10) (w-4) (m-K) Y₀ i j d s) ≤
    (∑ s ∈ range (w+d-2*j+1), rawRow a w m Y₀ i j d s) +
      (((w/3+Y₀+1)*(10-K):ℕ):ℤ) := by
  let t := cutLine w Y₀ j
  have ht : t ≤ w-4+d-2*j+1 := by unfold t cutLine;omega
  have hn : w+3*Y₀ ≤ 3*t+4*j := by unfold t cutLine;omega
  have hb : t ≤ w/3+Y₀+1 := by unfold t cutLine;omega
  rw [keep_part h' hi hj hd ht (by omega),keep_part h hi hj hd (T:=t) (by omega) hn]
  have hx := Nat.mul_le_mul_right (10-K) hb
  refine le_trans ?_ (add_le_add_right (Int.ofNat_le.mpr hx) _)
  rw [Nat.cast_mul,←nsmul_eq_mul,←card_range t,←sum_const,card_range,←sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hC := cell_compare h h' hi hj hd ((mem_range.mp hs).trans_le ht) hw ha hK hm
  unfold rawRow
  omega

private theorem tier_count (n : ℕ) :
    4*(∑ j ∈ range n,(j/2+1)) ≤ n*(n+3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    ring_nf at ih ⊢
    omega

private theorem tier_sum (n : ℕ) :
    12*(∑ i ∈ range n, ∑ j ∈ range (n-i), (j/2+1)) ≤ (n+3)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    have h := tier_count (n+1)
    ring_nf at ih h ⊢
    omega

private theorem charges_corner (h : Fit a w w w Y₀) (m : ℕ) :
    (bulk a w w w m:ℤ) - bill a w w w (a+w-Y₀) m =
    ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i), ∑ d ∈ range (j/2+1),
      ∑ s ∈ range (w+d-2*j+1), rawRow a w m Y₀ i j d s := by
  have ht : tiles a w w w (a+w-Y₀) ⊆ Hinge.pool a w w w := by
    rw [tiles]; exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w w w,paid a w w w Y₀ m x = bill a w w w (a+w-Y₀) m := by
    rw [←sum_subset ht (f:=paid a w w w Y₀ m) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  have hv := board_inside h
  have hx : (∑ x ∈ Hinge.pool a w w w \ (board w Y₀).image (display a w), Hinge.charge w w w m x) =
      (∑ x ∈ Hinge.pool a w w w \ (board w Y₀).image (display a w), paid a w w w Y₀ m x) :=
    sum_congr rfl fun x hx => off_board h (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [bulk,←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w w w Y₀ m),hx,
    Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub,
    sum_image (display_inj h),sum_image (display_inj h)]
  unfold board
  simp only [sum_sigma,Nat.cast_sum,←sum_sub_distrib]
  rfl

/-- Error allowance for the low orders. Here the local demand need not
satisfy the stronger hypothesis used by the exact row formula. -/
def coarseAllowance (w y k : ℕ) :=
  ((y+3)^3 / 12) * ((w/3+y+1)*(10-k))

theorem corner_estimate (h : Fit a w w w Y₀)
    (h' : Fit (a-10) (w-4) (w-4) (w-4) Y₀)
    (hw : 4 ≤ w) (ha : 10 ≤ a) (hy : 5*Y₀+12 ≤ 2*w)
    (hK : K ≤ 6) (hm : K ≤ m) :
    bill a w w w (a+w-Y₀) m + bulk (a-10) (w-4) (w-4) (w-4) (m-K) ≤
    bulk a w w w m + bill (a-10) (w-4) (w-4) (w-4) (a-10+(w-4)-Y₀) (m-K) +
    coarseAllowance w Y₀ K := by
  suffices H : (bulk (a-10) (w-4) (w-4) (w-4) (m-K):ℤ) -
      bill (a-10) (w-4) (w-4) (w-4) (a-10+(w-4)-Y₀) (m-K) ≤
      (bulk a w w w m:ℤ) - bill a w w w (a+w-Y₀) m + coarseAllowance w Y₀ K by omega
  rw [charges_corner h,charges_corner h']
  let U := (w/3+Y₀+1)*(10-K)
  have he : (∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i), ∑ _d ∈ range (j/2+1), (U:ℤ)) ≤
      (coarseAllowance w Y₀ K:ℤ) := by
    have hc := tier_sum Y₀
    have hc' : (∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i), (j/2+1)) ≤ (Y₀+3)^3/12 := by omega
    have hr := Int.ofNat_le.mpr (Nat.mul_le_mul_right U hc')
    simp only [sum_const,card_range,nsmul_eq_mul,←sum_mul]
    push_cast at hr
    exact hr
  refine le_trans ?_ (add_le_add_right he _)
  simp only [←sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun d hd => ?_
  exact compare_row h h' (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) hw ha hy hK hm

end Aster71.Bevel.Flat
end
