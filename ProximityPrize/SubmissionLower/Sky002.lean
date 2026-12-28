-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky001
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisDualScale -/
section
namespace Iris71.Dual
def unit : ℕ := 100000000
def val (x : ℕ) : ℚ := Certificate.rat unit x
def times (x y : ℕ) := x*y/unit
def «over» (x y : ℕ) := x*unit/y
def timesUp (x y : ℕ) := times x y+1
def overUp (x y : ℕ) := «over» x y+1
theorem unit_pos : 0 < unit := by decide
theorem unit_q : 0 < (unit : ℚ) := by exact_mod_cast unit_pos
theorem val_nn (x : ℕ) : 0 ≤ val x := Certificate.rat_nonneg _ _
theorem val_pos {x : ℕ} (h : 0 < x) : 0 < val x := by
  exact div_pos (by exact_mod_cast h) unit_q
@[simp] theorem val_zero : val 0 = 0 := by simp [val,Certificate.rat]
@[simp] theorem val_unit : val unit = 1 := div_self unit_q.ne'
theorem val_le {x y : ℕ} : val x ≤ val y ↔ x ≤ y := Certificate.rat_le unit_pos
theorem val_add (x y : ℕ) : val (x+y) = val x + val y := Certificate.rat_add _ _ _
theorem val_sub {x y : ℕ} (h : y ≤ x) : val (x-y) = val x - val y := by
  unfold val Certificate.rat
  rw [Nat.cast_sub h,sub_div]
theorem val_max (x y : ℕ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (val_le.mpr h)]
theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (val_le.mpr h)]
theorem val_ramp (x y : ℕ) : val (x-y) = max 0 (val x-val y) := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,val_zero,max_eq_left (sub_nonpos.mpr (val_le.mpr h))]
  · rw [val_sub h,max_eq_right (sub_nonneg.mpr (val_le.mpr h))]
theorem val_scale (n x : ℕ) : val (n*x) = n*val x := by
  unfold val Certificate.rat
  rw [Nat.cast_mul,mul_div_assoc]
theorem val_whole (n : ℕ) : val (n*unit) = n := by rw [val_scale,val_unit,mul_one]
theorem times_le (x y : ℕ) : val (times x y) ≤ val x*val y := by
  have h : ((x*y/unit : ℕ) : ℚ)*unit ≤ x*(y : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x*y) unit
  have hu := unit_q
  unfold val Certificate.rat times
  field_simp
  linarith only [h]
theorem le_timesUp (x y : ℕ) : val x*val y ≤ val (timesUp x y) := by
  have h : x*(y : ℚ) ≤ ((x*y/unit+1 : ℕ) : ℚ)*unit := by
    exact_mod_cast (Nat.lt_mul_div_succ (x*y) unit_pos).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val Certificate.rat timesUp times
  field_simp
  linarith only [h]
theorem over_le (x y : ℕ) : val («over» x y)*val y ≤ val x := by
  have h : ((x*unit/y : ℕ) : ℚ)*y ≤ x*(unit : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x*unit) y
  have hu := unit_q
  unfold val Certificate.rat «over»
  field_simp
  linarith only [h]
theorem le_overUp (x : ℕ) {y : ℕ} (hy : 0 < y) : val x ≤ val (overUp x y)*val y := by
  have h : x*(unit : ℚ) ≤ ((x*unit/y+1 : ℕ) : ℚ)*y := by
    exact_mod_cast (Nat.lt_mul_div_succ (x*unit) hy).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val Certificate.rat overUp «over»
  field_simp
  linarith only [h]
theorem over_div (x : ℕ) {y : ℕ} (hy : 0 < y) : val («over» x y) ≤ val x / val y :=
  (le_div_iff₀ (val_pos hy)).mpr (over_le _ _)
theorem div_over (x : ℕ) {y : ℕ} (hy : 0 < y) : val x / val y ≤ val (overUp x y) :=
  (div_le_iff₀ (val_pos hy)).mpr (le_overUp _ hy)
theorem val_half (x : ℕ) : val (x/2) ≤ val x/2 := by
  have hh := val_le.mpr (Nat.div_mul_le_self x 2)
  rw [mul_comm,val_scale] at hh
  norm_num at hh
  linarith only [hh]
end Iris71.Dual
end

/- IrisSlices -/
section
open Finset
namespace Iris71
namespace Layers
variable {m : ℚ}
def count (L : Layers m) (n j : ℕ) : ℚ :=
  (∑ i ∈ range L.n, (if strip n j < L.R i then (1 : ℚ) else 0)) / L.scale
def density (L : Layers m) (n j : ℕ) : ℚ :=
  min ((n : ℚ) * m) (L.count n j)
theorem count_bound (L : Layers m) {n j : ℕ} {x : ℚ} (hx : L.Width (strip n j) x) :
    L.count n j ≤ x :=
  (div_le_iff₀ L.pos).mpr (strip_upper L.pos hx.1 hx.2)
theorem density_le (L : Layers m) {n j : ℕ} {x : ℚ} (hx : L.Width (strip n j) x) :
    L.density n j ≤ x :=
  (min_le_right _ _).trans (L.count_bound hx)
theorem density_relaxed (L : Layers m) {n j : ℕ} {x : ℚ}
    (hx : L.RelaxedWidth n (strip n j) x) : L.density n j ≤ x := by
  rcases hx.2 with h|h
  · exact (min_le_left _ _).trans h
  · exact L.density_le h
theorem integrate_density (L : Layers m) (hm : 0 ≤ m) {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * m ≤ ∑ j ∈ range n, L.density n j := by
  have hc : ∀ j, 0 ≤ L.count n j := by
    intro j
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le
  by_cases h : ∀ j < n, L.count n j ≤ (n : ℚ) * m
  · have heq : ∑ j ∈ range n, L.density n j = ∑ j ∈ range n, L.count n j :=
      sum_congr rfl fun j hj => min_eq_right (h j (mem_range.mp hj))
    rw [heq]
    apply le_of_mul_le_mul_right _ L.pos
    calc
      (n : ℚ) * m * L.scale = n * (m * L.scale) := by ring
      _ ≤ n * ∑ i ∈ range L.n, L.R i :=
        mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg n)
      _ = ∑ i ∈ range L.n, (n : ℚ)*L.R i := by rw [mul_sum]
      _ ≤ ∑ i ∈ range L.n, ∑ j ∈ range n,
          (if strip n j < L.R i then (1 : ℚ) else 0) :=
        sum_le_sum fun i hi => strips_lower hn (L.upper i (mem_range.mp hi))
      _ = ∑ j ∈ range n, ∑ i ∈ range L.n,
          (if strip n j < L.R i then (1 : ℚ) else 0) := sum_comm
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => (div_mul_cancel₀ _ L.pos.ne').symm
  · push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hnon : ∀ i ∈ range n, 0 ≤ L.density n i :=
      fun i _ => le_min (by positivity) (hc i)
    apply le_trans _ (single_le_sum hnon (mem_range.mpr hj))
    exact le_min le_rfl hj'.le
end Layers
namespace Certificate
def segment (l r : ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ j ∈ range r, f j) - ∑ j ∈ range l, f j
variable {l r n : ℕ} {f g : ℕ → ℚ}
lemma segment_le (hlr : l ≤ r) (h : ∀ j, l ≤ j → j < r → f j ≤ g j) :
    segment l r f ≤ segment l r g := by
  induction r, hlr using Nat.le_induction with
  | base => simp [segment]
  | succ r hlr ih =>
    have hprev := ih (fun j hj hk => h j hj (Nat.lt_succ_of_lt hk))
    have hlast := h r hlr (Nat.lt_succ_self _)
    unfold segment at *
    rw [sum_range_succ, sum_range_succ]
    linarith only [hprev,hlast]
lemma segment_eq (hlr : l ≤ r) (h : ∀ j, l ≤ j → j < r → f j = g j) :
    segment l r f = segment l r g :=
  le_antisymm (segment_le hlr fun j hj hk => (h j hj hk).le)
    (segment_le hlr fun j hj hk => (h j hj hk).ge)
lemma segment_const (l r : ℕ) (a : ℚ) :
    segment l r (fun _ => a) = ((r : ℚ)-l)*a := by
  simp [segment, sub_mul]
lemma segment_add (l r : ℕ) (f g : ℕ → ℚ) :
    segment l r (fun j => f j + g j) = segment l r f + segment l r g := by
  simp only [segment,sum_add_distrib]
  ring
lemma segment_sub (l r : ℕ) (f g : ℕ → ℚ) :
    segment l r (fun j => f j - g j) = segment l r f - segment l r g := by
  simp only [segment,sum_sub_distrib]
  ring
lemma segment_mul (l r : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    segment l r (fun j => a * f j) = a * segment l r f := by
  simp only [segment, ← mul_sum, mul_sub]
lemma segment_div (l r : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    segment l r (fun j => f j / a) = segment l r f / a := by
  simp only [segment, div_eq_mul_inv, ← sum_mul, sub_mul]
def diff (p : ℕ → ℕ) (l r : ℕ) : ℕ := p r - p l
def cell (p : ℕ → ℕ) (i : ℕ) : ℕ := diff p i (i+1)
def monoN (n : ℕ) (p : ℕ → ℕ) : Bool := allN n fun i => decide (p i ≤ p (i+1))
theorem monoN.le {p : ℕ → ℕ} (h : monoN n p = true) (hlr : l ≤ r) (hr : r ≤ n) :
    p l ≤ p r := by
  induction r,hlr using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    exact (ih (Nat.le_of_succ_le hr)).trans
      (of_decide_eq_true (allN_eq.mp h r hr))
theorem segment_cells {p : ℕ → ℕ} (s : ℕ) (h : monoN n p = true) (hlr : l ≤ r)
    (hr : r ≤ n) : segment l r (fun i => rat s (cell p i)) = rat s (diff p l r) := by
  induction r,hlr using Nat.le_induction with
  | base => simp [segment,rat,diff]
  | succ r hlr ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    have h₁ := monoN.le h hlr (Nat.le_of_succ_le hr)
    have h₂ := monoN.le h (Nat.le_succ _) hr
    have hz : diff p l (r+1) = diff p l r + cell p r := by
      change p (r+1) - p l = p r - p l + (p (r+1) - p r)
      have h₂x27 : p r ≤ p (r+1) := h₂
      omega
    rw [hz,rat_add,←hprev]
    unfold segment
    rw [sum_range_succ]
    ring
end Certificate
end Iris71
end

/- IrisRuns -/
section
open Finset
namespace Iris71.Certificate
/- Store the 11-bit endpoint and 2-bit tag together for all runs, then the 35-bit arguments. A plan using no arguments needs only its header and endpoint table. -/
def blocks (p : ℕ) : ℕ := p % 16
def stop (p i : ℕ) : ℕ := if i = 0 then 0 else (p >>> (4 + (i-1)*13)) % 2048
def tag (p i : ℕ) : ℕ := (p >>> (15 + i*13)) % 4
def arg (p i : ℕ) : ℕ := (p >>> (4 + blocks p * 13 + i*35)) % (1 <<< 35)
-- [ag1 esp_quinticrows_nat: runCheck]
private def runCheckLoop (n lim : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, _, _, acc => Nat.beq l n && Nat.ble (Nat.add acc 1) lim
  | rem + 1, l, hdr, args, acc =>
    let r := Nat.land hdr 2047
    let t := Nat.land (Nat.shiftRight hdr 11) 3
    let q := Nat.land args 34359738367
    Nat.ble (Nat.add l 1) r && Nat.ble r n && test l r t q &&
    runCheckLoop n lim test cost rem r (Nat.shiftRight hdr 13) (Nat.shiftRight args 35)
      (Nat.add acc (cost l r t q))

def runCheck (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  let bl := Nat.land p 15
  runCheckLoop n (Nat.mul n m) test cost bl 0
    (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0

theorem segments_telescope (p n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range n, segment (stop p i) (stop p (i+1)) f) =
      ∑ j ∈ range (stop p n), f j := by
  induction n with
  | zero => simp [stop]
  | succ n ih => rw [sum_range_succ,ih,segment]; ring

private theorem runCheckLoop_sound {n lim s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (rem l hdr args acc : ℕ)
    (h : runCheckLoop n lim test cost rem l hdr args acc = true) :
    (∑ j ∈ range n, f j) - (∑ j ∈ range l, f j) + rat s acc < rat s lim := by
  induction rem generalizing l hdr args acc with
  | zero =>
    unfold runCheckLoop at h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨rfl, hacc⟩
    rw [sub_self, zero_add]
    have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
    rw [rat, rat, div_lt_div_iff_of_pos_right hs']
    have hlt : acc < lim := by change acc + 1 ≤ lim at hacc; omega
    exact_mod_cast hlt
  | succ rem ih =>
    unfold runCheckLoop at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hlr, hrn⟩, htest⟩, hrec⟩
    have hlt : l < Nat.land hdr 2047 := by change l + 1 ≤ _ at hlr; omega
    have hih := ih _ _ _ _ hrec
    have hseg := hblock _ _ _ _ hlt hrn htest
    unfold segment at hseg
    have hadd : rat s (Nat.add acc (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367))) =
        rat s acc + rat s (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367)) :=
      rat_add s acc _
    rw [hadd] at hih
    linarith only [hih, hseg]

theorem runCheck.sound {n m p s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (h : runCheck n m p test cost = true) :
    ∑ j ∈ range n, f j < (n : ℚ) * rat s m := by
  unfold runCheck at h
  dsimp only at h
  have hres := runCheckLoop_sound hs hblock _ 0 _ _ 0 h
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, rat, Nat.cast_zero, zero_div, add_zero] at hres ⊢
  have hm : ((Nat.mul n m : ℕ) : ℚ) / (s : ℚ) = (n : ℚ) * ((m : ℚ) / (s : ℚ)) := by
    change ((n * m : ℕ) : ℚ) / (s : ℚ) = _
    rw [Nat.cast_mul, mul_div_assoc]
  rwa [hm] at hres
def ceiling (a b : ℕ) : ℕ := (a+b-1)/b
theorem ceiling_le {a b : ℕ} (hb : 0 < b) : (a : ℚ) ≤ (ceiling a b : ℚ)*b := by
  have h : a+b-1 < (ceiling a b+1)*b :=
    (Nat.div_lt_iff_lt_mul hb).mp (by unfold ceiling; omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  have hh : a ≤ ceiling a b*b := by omega
  exact_mod_cast hh
theorem rat_ceil {a b s : ℕ} (hb : 0 < b) :
    (a : ℚ) / b / s ≤ rat s (ceiling a b) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
  exact (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℚ))).mpr (ceiling_le hb)
end Iris71.Certificate
end

/- IrisRoots -/
section
open Finset
namespace Iris71.Certificate
variable {n s d i j : ℕ} {R P : ℕ → ℕ}
def rootsCheck (n s d : ℕ) (R P : ℕ → ℕ) : Bool :=
  monoN n R && monoN n P && allN n fun i =>
    let w := cell R i
    let u := cell P i
    decide (w ≤ s ∧ 0 < u ∧ u ≤ s ∧
      w^d * n ≤ i*s^d ∧ (s^2-u^2)^(d-1)*n ≤ i*(s^2)^(d-1) ∧
      (i+1 < n → w ≤ cell R (i+1) ∧ cell P (i+1) ≤ u))
structure Roots (n s d : ℕ) (R P : ℕ → ℕ) : Prop where
  count : 0 < n
  scale : 0 < s
  rp : monoN n R = true
  pp : monoN n P = true
  root : ∀ i < n, cell R i ≤ s ∧ rat s (cell R i)^d ≤ strip n i
  endpoint : ∀ i < n, 0 < cell P i ∧ cell P i ≤ s ∧
    (1 - rat s (cell P i)^2)^(d-1) ≤ strip n i
  order : ∀ i j, i ≤ j → j < n → cell R i ≤ cell R j ∧ cell P j ≤ cell P i
lemma pow_fraction {a b c : ℕ} (hn : 0 < n) (hs : 0 < b)
    (h : a^c*n ≤ i*b^c) : ((a : ℚ)/b)^c ≤ strip n i := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hs' : 0 < (b : ℚ) := by exact_mod_cast hs
  unfold strip
  rw [div_pow,div_le_div_iff₀ (pow_pos hs' _) hn']
  exact_mod_cast h
lemma rat_complement {a : ℕ} (hs : 0 < s) (ha : a ≤ s) :
    1 - rat s a ^ 2 = rat (s^2) (s^2-a^2) := by
  have h : a^2 ≤ s^2 := Nat.pow_le_pow_left ha _
  have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
  unfold rat
  rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_pow]
  field_simp
theorem rootsCheck.sound (hn : 0 < n) (hs : 0 < s) (h : rootsCheck n s d R P = true) :
    Roots n s d R P := by
  simp only [rootsCheck, Bool.and_eq_true, allN_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hr,hp⟩,h⟩ := h
  refine ⟨hn,hs,hr,hp,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,-,-,h₂,-⟩ := h i hi
    exact ⟨h₁,pow_fraction hn hs h₂⟩
  · intro i hi
    obtain ⟨-,h₁,h₂,-,h₃,-⟩ := h i hi
    refine ⟨h₁,h₂,?_⟩
    rw [rat_complement hs h₂]
    exact pow_fraction hn (pow_pos hs _) h₃
  · intro i j hij hj
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j _ ih =>
      have hj' := Nat.lt_of_succ_lt hj
      obtain ⟨hr,hp⟩ := ih hj'
      obtain ⟨-,-,-,-,-,ht⟩ := h j hj'
      exact ⟨hr.trans (ht hj).1,(ht hj).2.trans hp⟩
theorem Roots.rle (H : Roots n s d R P) (hi : i < n) : rat s (cell R i) ≤ 1 := by
  unfold rat
  exact (div_le_one (by exact_mod_cast H.scale : 0 < (s : ℚ))).mpr
    (by exact_mod_cast (H.root i hi).1)
theorem Roots.ple (H : Roots n s d R P) (hi : i < n) : rat s (cell P i) ≤ 1 := by
  unfold rat
  exact (div_le_one (by exact_mod_cast H.scale : 0 < (s : ℚ))).mpr
    (by exact_mod_cast (H.endpoint i hi).2.1)
theorem Roots.ppos (H : Roots n s d R P) (hi : i < n) : 0 < rat s (cell P i) :=
  div_pos (by exact_mod_cast (H.endpoint i hi).1) (by exact_mod_cast H.scale)
theorem Roots.monoR (H : Roots n s d R P) (hij : i ≤ j) (hj : j < n) :
    rat s (cell R i) ≤ rat s (cell R j) :=
  (rat_le H.scale).mpr (H.order i j hij hj).1
theorem Roots.antiP (H : Roots n s d R P) (hij : i ≤ j) (hj : j < n) :
    rat s (cell P j) ≤ rat s (cell P i) :=
  (rat_le H.scale).mpr (H.order i j hij hj).2
end Iris71.Certificate
end

/- IrisCheckPressure -/
section
set_option maxHeartbeats 800000
namespace Iris71.Certificate
open Residual4
variable {n S s b v r u w z i : ℕ}
def childCapN (s : ℕ) := min s 5322000
theorem capN_pos (hs : 0 < s) : 0 < childCapN s := lt_min hs (by decide)
def preTest (n S s b v r u z i : ℕ) : Prop :=
  r*childCapN s*S*(u*n*(S-z)+b*S*(n-i)) ≤ v*u^2*min u (childCapN s)*(u+b)*n
def postTest (S s b v r u w : ℕ) : Prop :=
  let D := u+b
  let f := w*(s+b)
  let g := w*(childCapN s+b)
  r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3
instance : Decidable (preTest n S s b v r u z i) := by unfold preTest; infer_instance
instance : Decidable (postTest S s b v r u w) := by unfold postTest; infer_instance
theorem preTest.sound (hS : 0 < S) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hb : 0 < b) (hi : i < n) (hz : z ≤ S) (h : preTest n S s b v r u z i) :
    preUpper (rat S b / (rat S u + rat S b)) (rat S z) (strip n i) ≤
      rat r v * rat S u ^ 2 * rat S (min u (childCapN s)) / rat S (childCapN s) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hs' : 0 < (childCapN s : ℚ) := by exact_mod_cast capN_pos hs
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  unfold preTest at h
  have ht : (r : ℚ)*childCapN s*S*((u : ℚ)*n*(S-(z : ℚ))+b*S*((n : ℚ)-i)) ≤
      v*(u : ℚ)^2*↑(min u (childCapN s))*(u+b)*n := by
    rw [← Nat.cast_sub hi.le, ← Nat.cast_sub hz]
    exact_mod_cast h
  unfold preUpper rat strip
  rw [← add_div]
  field_simp
  linarith only [ht]
theorem postTest.sound (hS : 0 < S) (hr : 0 < r) (hb : 0 < b) (hw : w ≤ S)
    (h : postTest S s b v r u w) :
    postUpper ((rat S s + rat S b)/(rat S u + rat S b))
      ((rat S (childCapN s) + rat S b)/(rat S u + rat S b))
      (rat S b/(rat S u + rat S b)) (rat S w) ≤
    rat r v * rat S u * rat S s := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  let D := u+b
  let f := w*(s+b)
  let g := w*(childCapN s+b)
  change r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3 at h
  have ht : (r : ℚ)*(S-(w : ℚ))*(((S : ℚ)*D)^3+f*((S : ℚ)*D)^2+
      f*(g : ℚ)*((S : ℚ)*D+w*b)) ≤ v*s*u*(S : ℚ)^2*D^3 := by
    exact_mod_cast h
  unfold postUpper rat
  rw [← add_div, ← add_div, ← add_div]
  field_simp
  unfold f g D at ht
  push_cast at ht
  linarith only [ht]
def rankTest (n S : ℕ) («Z» : ℕ → ℕ) : Bool :=
  allN n fun i =>
    let z := «Z» i
    decide (z ≤ S ∧ i*S ≤ z*n ∧ z^3*n^2 ≤ i^2*S^3)
theorem rankTest.sound {«Z» : ℕ → ℕ} (hn : 0 < n) (hS : 0 < S)
    (h : rankTest n S «Z» = true) (hi : i < n) :
    «Z» i ≤ S ∧ strip n i ≤ rat S («Z» i) ∧ rat S («Z» i)^3 ≤ (strip n i)^2 := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hi' := allN_eq.mp h i hi
  simp only [decide_eq_true_eq] at hi'
  obtain ⟨h₁,h₂,h₃⟩ := hi'
  refine ⟨h₁,?_,?_⟩
  · apply (div_le_div_iff₀ hn' hS').mpr
    exact_mod_cast h₂
  · unfold rat strip
    rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos hS' _) (pow_pos hn' _)]
    exact_mod_cast h₃
def pressureTable (n S T s b v r : ℕ) (R «Z» «X» : ℕ → ℕ) : Bool :=
  monoN n «X» && (decide (S = 100000000) && allN n fun i =>
    let x := cell «X» i
    let u := x-T
    decide (T ≤ x ∧ (u < s → preTest n S s b v r u («Z» i) i) ∧
      postTest S s b v r (max u s) (cell R i)))
theorem rat_sub {a b s : ℕ} (h : b ≤ a) : rat s (a-b) = rat s a - rat s b := by
  unfold rat
  rw [Nat.cast_sub h,sub_div]
theorem rat_one {a : ℕ} (hS : 0 < S) (ha : a ≤ S) : rat S a ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hS : 0 < (S : ℚ))).mpr
  exact_mod_cast ha
theorem rat_pos {a : ℕ} (hS : 0 < S) (ha : 0 < a) : 0 < rat S a :=
  div_pos (by exact_mod_cast ha) (by exact_mod_cast hS)
theorem rat_max {a b : ℕ} (hS : 0 < S) : rat S (max a b) = max (rat S a) (rat S b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right ((rat_le hS).mpr h)]
  · rw [max_eq_left h,max_eq_left ((rat_le hS).mpr h)]
theorem rat_min_cap {a b : ℕ} (hS : 0 < S) : rat S (min a b) = min (rat S a) (rat S b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left ((rat_le hS).mpr h)]
  · rw [min_eq_right h,min_eq_right ((rat_le hS).mpr h)]
theorem capN_rat (hS : S = 100000000) : rat S (childCapN s) = childCap (rat S s) := by
  subst S
  unfold childCapN childCap
  rw [rat_min_cap (by decide)]
  norm_num [rat]
theorem pressureTable.sound {T : ℕ} {R P «Z» «X» : ℕ → ℕ}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r)
    (h : pressureTable n S T s b v r R «Z» «X» = true) (hi : i < n) :
    PressureCheck (rat r v) (rat S s) (rat S b) (strip n i) (rat S (cell «X» i)-rat S T)
      (rat S (cell R i)) (rat S («Z» i)) := by
  obtain ⟨h₁,h₂,h₃⟩ := rankTest.sound H.count H.scale hZ hi
  simp only [pressureTable, Bool.and_eq_true] at h
  have hscl := of_decide_eq_true h.2.1
  have hcell := allN_eq.mp h.2.2 i hi
  simp only [decide_eq_true_eq] at hcell
  obtain ⟨hT,hpre,hpost⟩ := hcell
  rw [← rat_sub hT]
  refine ⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
    rat_one H.scale h₁,?_,?_⟩
  · intro hlt
    have hu : cell «X» i - T < s :=
      lt_of_not_ge fun hge => hlt.not_ge ((rat_le H.scale).mpr hge)
    simpa only [rat_min_cap H.scale, capN_rat hscl] using
      preTest.sound H.scale H.count hr hs hb hi h₁ (hpre hu)
  · rw [← rat_max H.scale]
    simpa only [capN_rat hscl] using postTest.sound H.scale hr hb (H.root i hi).1 hpost
structure PayTable {m : ℚ} (L : Layers m) (n S : ℕ) («X» : ℕ → ℕ) : Prop where
  valid : monoN n «X» = true
  width : WidthGrid L n (fun i => rat S (cell «X» i))
theorem pressureTable.pay {T : ℕ} {R P «Z» «X» : ℕ → ℕ} {m Q : ℚ} {L : Layers m}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : pressureTable n S T s b v r R «Z» «X» = true)
    (hQ : Pressure L (rat S T) (rat S s) (rat S b) Q) (hq : rat r v ≤ Q) :
    PayTable L n S «X» :=
  ⟨by simp only [pressureTable, Bool.and_eq_true] at h; exact h.1,
    WidthGrid.pressure hQ (rat_nonneg _ _) (rat_pos H.scale hs) (rat_pos H.scale hb)
      (rat_pos hr hv) hq H.count (fun _ hi => pressureTable.sound H hZ hs hb hr h hi)⟩
end Iris71.Certificate
end

/- IrisPay -/
section
open Finset
namespace Iris71.Certificate
variable {n S l r : ℕ} {«X» : ℕ → ℕ} {m : ℚ} {L : Layers m}
theorem PayTable.segment (H : PayTable L n S «X») (hlr : l ≤ r) (hr : r ≤ n) :
    segment l r (L.density n) ≤ rat S (diff «X» l r) := by
  rw [← segment_cells S H.valid hlr hr]
  exact segment_le hlr fun j _ hj =>
    L.density_relaxed (H.width.bound j (hj.trans_le hr))
theorem PayTable.cap {M : ℕ} {L : Layers (rat S M)} (H : PayTable L n S «X»)
    (hS : 0 < S) (ht : diff «X» 0 n < n*M) : False := by
  have h := H.segment (Nat.zero_le n) le_rfl
  simp only [Certificate.segment,range_zero,sum_empty,sub_zero] at h
  have h' := (L.integrate_density (rat_nonneg _ _) H.width.pos).trans h
  unfold rat at h'
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right
    (by exact_mod_cast hS : 0 < (S : ℚ))] at h'
  exact ht.not_ge (by exact_mod_cast h')
def unbounded (n S i : ℕ) : ℕ := i * (n*S)
theorem PayTable.free (hn : 0 < n) (hS : 0 < S) (hm : m ≤ 1) (L : Layers m) :
    PayTable L n S (unbounded n S) := by
  refine ⟨allN_eq.mpr ?_,WidthGrid.free L hn ?_⟩
  · intro i _
    exact decide_eq_true (Nat.mul_le_mul_right _ (Nat.le_succ i))
  · intro j _
    have h : cell (unbounded n S) j = n*S := by
      simp [cell,diff,unbounded,Nat.add_mul]
    rw [h]
    refine ⟨rat_nonneg _ _,?_⟩
    have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
    unfold rat
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hS'.ne']
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm
theorem pressureTable.cap {T s b M v D : ℕ} {R P «Z» : ℕ → ℕ}
    {Q : ℚ} {L : Layers (rat S M)}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < D) (hv : 0 < v)
    (h : pressureTable n S T s b v D R «Z» «X» = true) (ht : diff «X» 0 n < n*M)
    (hQ : Pressure L (rat S T) (rat S s) (rat S b) Q) : Q < rat D v := by
  by_contra! hq
  exact (pressureTable.pay H hZ hs hb hr hv h hQ hq).cap H.scale ht
end Iris71.Certificate
end

/- IrisSupports -/
section
namespace Iris71.Certificate
variable {d n S l r : ℕ} {R P : ℕ → ℕ} {a T u v c w D ρ z m : ℚ} {L : Layers m}
def EndFit (d : ℕ) (a T u : ℚ) : Prop :=
  2 * ((d : ℚ)-1) * u * a ≤ T * (d + ((d : ℚ)-2)*u^2)
theorem EndFit.mono (h : EndFit d a T u) (hd : GoodDim d) (hT : 0 < T)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hle : v ≤ u) : EndFit d a T v := by
  have hd' : 0 ≤ (d : ℚ) - 2 := by rcases hd with rfl|rfl <;> norm_num
  have h₁ : 0 ≤ d - ((d : ℚ)-2)*u*v := by
    have h := mul_le_of_le_one_right hd' hu'
    have h' := mul_le_of_le_one_right (mul_nonneg hd' hu.le) (hle.trans hu')
    linarith only [h,h']
  have h₂ := mul_nonneg (mul_nonneg hT.le (sub_nonneg.mpr hle)) h₁
  apply le_of_mul_le_mul_left _ hu
  unfold EndFit at *
  linarith only [h₂,mul_le_mul_of_nonneg_left h hv.le]
theorem EndFit.tangent (h : EndFit d a T u) (hd : GoodDim d)
    (hu : 0 < u) (hu' : u ≤ 1) (hc : (1-u^2)^(d-1) ≤ ρ) :
    Tangent d a T ρ (T*u) u (1-u^2) := by
  have hpow : (1-u^2)^d ≤ ρ*(1-u^2) := by
    have h' : (1-u^2)^d = (1-u^2)^(d-1)*(1-u^2) := by
      rcases hd with rfl|rfl <;> ring
    rw [h']
    exact mul_le_mul_of_nonneg_right hc (by nlinarith only [hu,hu'])
  refine ⟨hu,hu',hpow,?_⟩
  unfold EndFit at h
  rw [max_eq_right (sub_nonneg.mpr h)]
  exact le_of_eq (by ring)
structure AffineFit (d : ℕ) (a T u c D : ℚ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  coefficient : 0 ≤ c
  power : c^d ≤ 1-u^2
  nonneg : 0 ≤ D
  bound : D ≤ a
  line : T * (d + ((d : ℚ)-2)*u^2) ≤ 2 * ((d : ℚ)-1) * u * a
  slope : 2 * ((d : ℚ)-1) * u * D ≤ d*T*c
theorem AffineFit.tangent (h : AffineFit d a T u c D) (hw : 0 ≤ w) (hρ : w^d ≤ ρ) :
    Tangent d a T ρ (a-D*w) u (c*w) := by
  refine ⟨h.pos,h.small,?_,?_⟩
  · rw [mul_pow,mul_comm]
    exact mul_le_mul hρ h.power (pow_nonneg h.coefficient _) ((pow_nonneg hw _).trans hρ)
  · rw [max_eq_left (sub_nonpos.mpr h.line)]
    linarith only [mul_le_mul_of_nonneg_right h.slope hw]
theorem end_segment (H : Roots n S d R P) (M : Moving L d z a T)
    (hd : GoodDim d) (hT : 0 < T) (hz : 0 ≤ z)
    (hlr : l < r) (hr : r ≤ n) (he : EndFit d a T (rat S (cell P l))) :
    segment l r (L.density n) ≤ ((r : ℚ)-l)*z + T*rat S (diff P l r) := by
  have hl := hlr.trans_le hr
  calc
    _ ≤ segment l r (fun i => z + T*rat S (cell P i)) := by
      refine segment_le hlr.le fun i hli hir => ?_
      have hi := hir.trans_le hr
      have he' := he.mono hd hT (H.ppos hl) (H.ple hl) (H.ppos hi) (H.antiP hli hi)
      have ht := he'.tangent hd (H.ppos hi) (H.ple hi) (H.endpoint i hi).2.2
      exact L.density_le (M.width hd hT (strip_nonneg _ _)
        (add_nonneg hz (mul_nonneg hT.le (rat_nonneg _ _))) ht)
    _ = _ := by
      rw [segment_add,segment_const,segment_mul,segment_cells S H.pp hlr.le hr]
theorem affine_segment (H : Roots n S d R P) (M : Moving L d z a T)
    (hd : GoodDim d) (hT : 0 < T) (hz : 0 ≤ z)
    (hlr : l < r) (hr : r ≤ n) (ha : AffineFit d a T u c D) :
    segment l r (L.density n) ≤ ((r : ℚ)-l)*(z+a) - D*rat S (diff R l r) := by
  calc
    _ ≤ segment l r (fun i => (z+a) - D*rat S (cell R i)) := by
      refine segment_le hlr.le fun i _ hir => ?_
      have hi := hir.trans_le hr
      have ht := ha.tangent (rat_nonneg _ _) (H.root i hi).2
      have hD := (mul_le_of_le_one_right ha.nonneg (H.rle hi)).trans ha.bound
      rw [add_sub_assoc]
      exact L.density_le (M.width hd hT (strip_nonneg _ _) (add_nonneg hz (sub_nonneg.mpr hD)) ht)
    _ = _ := by
      rw [segment_sub,segment_const,segment_mul,segment_cells S H.rp hlr.le hr]
theorem moving_increase {z' : ℚ} (M : Moving L d z a T) (hz : z ≤ z') :
    Moving L d z' a T := by
  intro i hi hR
  obtain ⟨t,y,ht,ht',hy,hr,h⟩ := M i hi hR
  refine ⟨t,y,ht,ht',hy,hr,le_trans ?_ h⟩
  gcongr
end Iris71.Certificate
end

/- IrisCheckMove -/
section
set_option maxHeartbeats 500000
namespace Iris71.Certificate
variable {d n S l r a T u c D z y : ℕ} {R P «X» : ℕ → ℕ}
-- [ag1 esp_quinticrows_nat: moveCheck]
private theorem qr_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem qr_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem qr_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem qr_div (a b : ℕ) : Nat.div a b = a / b := rfl

def endOK (d S a T u : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.sub d 1)) u) a) S)
    (Nat.mul T (Nat.add (Nat.mul d (Nat.mul S S)) (Nat.mul (Nat.sub d 2) (Nat.mul u u))))

def affineOK (d S a T u c D : ℕ) : Bool :=
  let s2 := Nat.mul S S
  let u2 := Nat.mul u u
  let cd := match d with
    | 3 => Nat.mul (Nat.mul c c) c
    | 4 => let c2 := Nat.mul c c; Nat.mul c2 c2
    | _ => Nat.pow c d
  let sd2 := match d with
    | 3 => S
    | 4 => s2
    | _ => Nat.pow S (Nat.sub d 2)
  let d1u2 := Nat.mul (Nat.mul 2 (Nat.sub d 1)) u
  Nat.ble 1 u && Nat.ble u S && Nat.ble cd (Nat.mul (Nat.sub s2 u2) sd2) && Nat.ble D a &&
  Nat.ble (Nat.mul T (Nat.add (Nat.mul d s2) (Nat.mul (Nat.sub d 2) u2))) (Nat.mul (Nat.mul d1u2 a) S) &&
  Nat.ble (Nat.mul d1u2 D) (Nat.mul (Nat.mul d T) c)

theorem endOK.sound (hd : GoodDim d) (hS : 0 < S)
    (h : endOK d S a T u = true) :
    EndFit d (rat S a) (rat S T) (rat S u) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have h₂ : 2 ≤ d := by rcases hd with rfl|rfl <;> decide
  unfold endOK at h
  rw [Nat.ble_eq] at h
  simp only [qr_add, qr_mul, qr_sub] at h
  have h' : 2 * (d - 1) * u * a * S ≤ T * (d * S ^ 2 + (d - 2) * u ^ 2) := by
    simpa only [sq] using h
  have hh := Nat.cast_le (α := ℚ) |>.mpr h'
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h₁,
    Nat.cast_sub h₂, Nat.cast_one, Nat.cast_ofNat] at hh
  unfold EndFit rat
  field_simp
  linarith only [hh]

theorem affineOK.sound (hd : GoodDim d) (hS : 0 < S)
    (h : affineOK d S a T u c D = true) :
    AffineFit d (rat S a) (rat S T) (rat S u) (rat S c) (rat S D) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have h₂ : 2 ≤ d := by rcases hd with rfl|rfl <;> decide
  unfold affineOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hu1, hu'⟩, hc0⟩, hD⟩, hl0⟩, hs0⟩ := h
  have hu : 0 < u := by omega
  have hc : c ^ d ≤ (S ^ 2 - u ^ 2) * S ^ (d - 2) := by
    rcases hd with rfl | rfl
    · change c * c * c ≤ (S * S - u * u) * S at hc0
      have h1 : c * c * c = c ^ 3 := by ring
      have h2 : S * S = S ^ 2 := by ring
      have h3 : u * u = u ^ 2 := by ring
      rw [h1, h2, h3] at hc0; simpa using hc0
    · change c * c * (c * c) ≤ (S * S - u * u) * (S * S) at hc0
      have h1 : c * c * (c * c) = c ^ 4 := by ring
      have h2 : S * S = S ^ 2 := by ring
      have h3 : u * u = u ^ 2 := by ring
      rw [h1, h2, h3] at hc0; simpa using hc0
  simp only [qr_add, qr_mul, qr_sub] at hl0 hs0
  have hl : T * (d * S ^ 2 + (d - 2) * u ^ 2) ≤ 2 * (d - 1) * u * a * S := by simpa only [sq] using hl0
  have hs : 2 * (d - 1) * u * D ≤ d * T * c := hs0
  refine ⟨rat_pos hS hu, rat_one hS hu', rat_nonneg _ _, ?_, rat_nonneg _ _,
    (rat_le hS).mpr hD, ?_, ?_⟩
  · rw [rat_complement hS hu']
    unfold rat
    rw [div_pow,div_le_div_iff₀ (pow_pos hS' _) (by positivity)]
    suffices c^d*S^2 ≤ (S^2-u^2)*S^d from by exact_mod_cast this
    have heq : S^d = S^(d-2)*S^2 := by rw [← pow_add, Nat.sub_add_cancel h₂]
    rw [heq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hl
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h₁,
      Nat.cast_sub h₂, Nat.cast_one, Nat.cast_ofNat] at hh
    unfold rat
    field_simp
    linarith only [hh]
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hs
    simp only [Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_one, Nat.cast_ofNat] at hh
    unfold rat
    field_simp
    linarith only [hh]

def endCost (S z T y l r : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) z) S) (Nat.mul T y)) (Nat.sub S 1)) S

def affineCost (S z a D y l r : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.sub (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add z a)) S) (Nat.mul D y)) (Nat.sub S 1)) S

theorem endCost.sound (hS : 0 < S) (hlr : l ≤ r) :
    ((r : ℚ)-l)*rat S z + rat S T * rat S y ≤ rat S (endCost S z T y l r) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have heq : endCost S z T y l r = ceiling ((r - l) * z * S + T * y) S := by
    unfold endCost ceiling; simp only [qr_add, qr_mul, qr_sub, qr_div]; congr 1; omega
  rw [heq]
  apply le_trans _ (rat_ceil hS)
  unfold rat
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlr,Nat.cast_mul]
  field_simp
  exact le_rfl

theorem affineCost.sound (hS : 0 < S) (hlr : l ≤ r) :
    ((r : ℚ)-l)*(rat S z + rat S a) - rat S D * rat S y ≤
      rat S (affineCost S z a D y l r) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have heq : affineCost S z a D y l r = ceiling ((r - l) * (z + a) * S - D * y) S := by
    unfold affineCost ceiling; simp only [qr_add, qr_mul, qr_sub, qr_div]; congr 1; omega
  rw [heq]
  apply le_trans _ (rat_ceil hS)
  have h : ((r-l)*(z+a)*S : ℕ) ≤ ((r-l)*(z+a)*S-D*y)+D*y := by omega
  have hh := Nat.cast_le (α := ℚ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hlr] at hh
  unfold rat
  field_simp
  linarith only [hh]

def moveTest (d S a T u c D : ℕ) (P : ℕ → ℕ) (l _r t _q : ℕ) : Bool :=
  match t with
  | 0 => true
  | 1 => endOK d S a T (Nat.sub (P (Nat.add l 1)) (P l))
  | _ => affineOK d S a T u c D

def moveCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t _q : ℕ) : ℕ :=
  match t with
  | 0 => Nat.sub («X» r) («X» l)
  | 1 => endCost S z T (Nat.sub (P r) (P l)) l r
  | _ => affineCost S z a D (Nat.sub (R r) (R l)) l r

def moveCheck (n S M d z a T u c D p : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M p (moveTest d S a T u c D P) (moveCost S z a T D R P «X»)

theorem moveCheck.sound {M p : ℕ} {L : Layers (rat S M)} {b : ℚ}
    (H : Roots n S d R P) (hX : PayTable L n S «X») (hd : GoodDim d)
    (hT : 0 < rat S T) (hM : Moving L d b (rat S a) (rat S T))
    (h : moveCheck n S M d z a T u c D p R P «X» = true) :
    rat S z < b := by
  by_contra! hb
  have hm := moving_increase hM hb
  apply (L.integrate_density (rat_nonneg _ _) H.count).not_gt
  apply runCheck.sound H.scale _ h
  intro l r t q hlr hr ht
  unfold moveTest at ht
  unfold moveCost
  rcases t with _ | _ | t
  · exact hX.segment hlr.le hr
  · exact (end_segment H hm hd hT (rat_nonneg _ _) hlr hr
      (endOK.sound hd H.scale ht)).trans (endCost.sound H.scale hlr.le)
  · exact (affine_segment H hm hd hT (rat_nonneg _ _) hlr hr
      (affineOK.sound hd H.scale ht)).trans (affineCost.sound H.scale hlr.le)
end Iris71.Certificate
end

/- IrisRates -/
section
set_option maxHeartbeats 500000
namespace Iris71.Certificate
structure Rates where
  d : ℕ
  y : ℕ
  second : ℕ
  quad : ℕ
  line : ℕ
  cross : ℕ
  base : ℕ
  static : ℕ
structure Rates.Valid (C : Rates) (P : Motion) : Prop where
  den : 0 < C.d
  volume : P.E*P.V ≤ rat C.d C.second
  degree : rat C.d C.y ≤ P.Y
  quadratic : P.E^2*P.V ≤ rat C.d C.quad * (P.E-1)
  linear : P.V*P.Y^2 ≤ rat C.d C.line
  transition : P.E ≤ rat C.d C.cross * (P.E-1)
  limit : P.C ≤ rat C.d C.base * P.L
  length : 0 ≤ P.L
  cubic : P.A*P.C^3 ≤ P.f * rat C.d C.static
def Rates.check (C : Rates) (S W a T : ℕ) : Bool :=
  decide (0 < W ∧ 0 < a ∧ 0 < T ∧
    C.second*S^3 ≤ T^2*W*C.d ∧ S*C.d ≤ a*C.y ∧ C.quad*S^3 ≤ W*a^2*C.d ∧
    (C.line*S^2 + W*S*C.d ≤ W*a*C.y ∨ C.cross*S ≤ a*C.y) ∧
    C.base*S ≤ a*C.d ∧ C.static*S^4 ≤ a^3*W*C.d)
variable {C : Rates} {S W a T : ℕ} {P : Motion}
theorem Rates.check.sound (hS : 0 < S) (HC : C.Valid P)
    (h : C.check S W a T = true) : MotionRate P (rat S W) (rat S a) (rat S T) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have he := sub_pos.mpr P.heavy
  have hy := P.degree
  have hv := P.volume
  unfold Rates.check at h
  obtain ⟨hW,ha,hT,hq,hy',hq',hl,hb,hc⟩ := of_decide_eq_true h
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  refine ⟨hW',hA,rat_pos hS hT, HC.volume.trans ?_, ⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hq
    push_cast at hh
    linarith only [hh]
  · apply le_trans _ hy₀
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hy'
    push_cast at hh
    linarith only [hh]
  · have h₁ : rat C.d C.quad ≤ rat S W * rat S a^2 := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hq'
      push_cast at hh
      linarith only [hh]
    have hh := HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
    calc
      P.E^2 ≤ rat S W * rat S a^2 * (P.E-1) / P.V := (le_div_iff₀ hv).mpr hh
      _ = _ := by field_simp
  · rcases hl with hl|hl
    · left
      have h₁ : rat C.d C.line ≤ rat S W * (rat S a*rat C.d C.y-1) := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hl
        push_cast at hh
        linarith only [hh]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact HC.linear.trans (h₁.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hy₀ _) hW'.le))
    · right
      have h₁ : rat C.d C.cross ≤ rat S a * rat C.d C.y := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hl
        push_cast at hh
        linarith only [hh]
      exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
  · have h₁ : rat C.d C.base ≤ rat S a := by
      exact (div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
    exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
  · apply HC.cubic.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.rate.le
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hc
    push_cast at hh
    linarith only [hh]
end Iris71.Certificate
end

/- IrisGrid -/
section
open Finset
namespace Iris71.Certificate
structure Rows where
  last : ℕ
  w : ℕ → ℕ
  z : ℕ → ℕ
-- [ag1 esp_quinticrows_nat: rowsCheck]
def Rows.check (J : Rows) (T₀ TE : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.ble (J.z 0) T₀ && Nat.ble (Nat.add TE 1) (J.z (Nat.add J.last 1)) && allN (Nat.add J.last 1) test
def Rows.momentCheck (J : Rows) (S U C : ℕ) : Bool :=
  allN (J.last+1) fun i => decide (J.w i * (U-J.z i) ≤ C*S)
def Rows.prefixCheck (J : Rows) (n : ℕ) (right cap pick : ℕ → ℕ) : Bool :=
  allN n fun i => decide
    (pick i ≤ J.last ∧ J.w (pick i) ≤ cap i ∧ right i < J.z (pick i + 1))
def Rows.Ready (J : Rows) {ι : Type*} (S T₀ TE : ℕ)
    (I : Finset ι) (weight t : ι → ℚ) : Prop :=
  Grid I weight t (rat S T₀) (rat S TE) J.last (fun j => rat S (J.w j))
    (fun j => rat S (J.z j))
variable {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
variable {J : Rows} {S T₀ TE U C n : ℕ}
theorem rat_lt {x y : ℕ} (hS : 0 < S) (h : x < y) : rat S x < rat S y := by
  unfold rat
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hS : 0 < (S : ℚ))]
  exact_mod_cast h
theorem Rows.ready {test : ℕ → Bool} (hS : 0 < S) (h : J.check T₀ TE test = true)
    (H : ∀ j ≤ J.last, test j = true →
      AtMass I weight t (rat S (J.w j)) (rat S (J.z (j+1)))) :
    J.Ready S T₀ TE I weight t := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,allN_eq] at h
  have hte : TE + 1 ≤ J.z (J.last + 1) := h.1.2
  exact ⟨(rat_le hS).mpr h.1.1,rat_lt hS (by omega),
    fun j hj => H j hj (h.2 j (Nat.lt_succ_of_le hj))⟩
theorem Rows.Ready.moment (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (hM : Mass I weight t (rat S T₀) (rat S TE)) (h : J.momentCheck S U C = true) :
    (∑ i ∈ I, weight i * max 0 (rat S U - t i)) ≤ rat S C := by
  apply Grid.moment H hM (rat_nonneg _ _)
  intro j hj
  have hj' := allN_eq.mp h j (Nat.lt_succ_of_le hj)
  have hx : J.w j * (U-J.z j) ≤ C*S := of_decide_eq_true hj'
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le hS).mpr hle)), mul_zero]
    exact rat_nonneg _ _
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le hS).mpr hle)), ← rat_sub hle]
    have hs' : 0 < (S : ℚ) := by exact_mod_cast hS
    unfold rat
    field_simp
    rw [Nat.mul_comm C] at hx
    exact_mod_cast hx
theorem Rows.Ready.atCap {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (h : J.prefixCheck n right cap pick = true) {i : ℕ} (hi : i < n) :
    ∃ z : ℚ, rat S (right i) < z ∧ AtMass I weight t (rat S (cap i)) z := by
  have hslot := allN_eq.mp h i hi
  simp only [decide_eq_true_eq] at hslot
  obtain ⟨hj,hw,hz⟩ := hslot
  exact ⟨_,rat_lt hS hz,(Grid.row H _ hj).mono ((rat_le hS).mpr hw) le_rfl⟩
theorem Rows.Ready.prefix {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I weight t) (hS : 0 < S)
    (hw : ∀ i ∈ I, 0 ≤ weight i)
    (h : J.prefixCheck n right cap pick = true) {i : ℕ} (hi : i < n) :
    (∑ j ∈ I with t j ≤ rat S (right i), weight j) ≤ rat S (cap i) := by
  obtain ⟨_,hz,ha⟩ := H.atCap hS h hi
  exact ha.prefix hw (rat_nonneg _ _) hz
structure MoveRows extends Rows where
  a : ℕ → ℕ
  T : ℕ → ℕ
  u : ℕ → ℕ
  c : ℕ → ℕ
  D : ℕ → ℕ
  plan : ℕ → ℕ
def MoveRows.check (J : MoveRows) (n S M T₀ TE d : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    moveCheck n S M d (J.z (i+1)) (J.a i) (J.T i) (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.ready {J : MoveRows} {M : ℕ} {L : Layers (rat S M)}
    {F : Motion} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : Motion.Source κ F L I weight t N) (hX : PayTable L n S «X»)
    (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (h : J.check n S M T₀ TE F.dim C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  have hr := Rates.check.sound hR.scale hC hj.1
  intro K hK hp hm
  have hv : Moving L F.dim (mean K weight t) (rat S (J.a j)) (rat S (J.T j)) :=
    fun i hi hiR => (H.layer K hK hp i hi hiR).moving hr
      (fun k hk => H.nonneg k (hK hk)) hm (fun k hk => H.price k (hK hk))
  exact (moveCheck.sound hR hX F.good hr.scale hv hj.2).le
end Iris71.Certificate
end

/- IrisOutput -/
section
open Finset
namespace Iris71.Certificate
structure Table where
  size : ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  G : ℕ → ℕ
  H : ℕ → ℕ
  g : ℕ → ℕ
  h : ℕ → ℕ
  B : ℕ → ℕ
  moments : ℕ → ℕ
def Prefix {ι : Type*} (I : Finset ι) (w t : ι → ℚ) (S n : ℕ)
    (right cap : ℕ → ℕ) : Prop :=
  ∀ i < n, (∑ j ∈ I with t j ≤ rat S (right i), w j) ≤ rat S (cap i)
structure Guard {ι : Type*} (I : Finset ι) (w t : ι → ℚ) (S n : ℕ)
    (right cap : ℕ → ℕ) (U₀ U₁ C₀ C₁ : ℕ) : Prop where
  pref : Prefix I w t S n right cap
  moment₀ : (∑ j ∈ I, w j * max 0 (rat S U₀ - t j)) ≤ rat S C₀
  moment₁ : (∑ j ∈ I, w j * max 0 (rat S U₁ - t j)) ≤ rat S C₁
theorem Prefix.single {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {S n : ℕ}
    {right cap : ℕ → ℕ} (h : Prefix I w t S n right cap)
    (hw : ∀ j ∈ I, 0 ≤ w j) {i : ℕ} (hi : i < n) {j : ι}
    (hj : j ∈ I) (ht : t j ≤ rat S (right i)) : w j ≤ rat S (cap i) :=
  le_trans (single_le_sum (f := w) (fun k hk => hw k (mem_filter.mp hk).1)
    (mem_filter.mpr ⟨hj,ht⟩)) (h i hi)
def Rows.guardCheck (J : Rows) (S n : ℕ) (right cap pick : ℕ → ℕ)
    (U₀ U₁ C₀ C₁ : ℕ) : Bool :=
  J.prefixCheck n right cap pick && J.momentCheck S U₀ C₀ && J.momentCheck S U₁ C₁
theorem Rows.Ready.guard {ι : Type*} {I : Finset ι} {w t : ι → ℚ}
    {J : Rows} {S n T₀ TE U₀ U₁ C₀ C₁ : ℕ} {right cap pick : ℕ → ℕ}
    (H : J.Ready S T₀ TE I w t) (hS : 0 < S)
    (hM : Mass I w t (rat S T₀) (rat S TE))
    (h : J.guardCheck S n right cap pick U₀ U₁ C₀ C₁ = true) :
    Guard I w t S n right cap U₀ U₁ C₀ C₁ := by
  simp only [guardCheck,Bool.and_eq_true] at h
  exact ⟨fun _ hi => H.prefix hS hM.nonneg h.1.1 hi,
    H.moment hS hM h.1.2,H.moment hS hM h.2⟩
end Iris71.Certificate
end

/- IrisBin -/
section
open Finset
namespace Iris71.Certificate
def Table.ok (A : Table) : Bool :=
  decide (0 < A.size ∧ 5310000 ≤ A.right (A.size-1)) &&
  allN A.size fun i =>
    decide (250000 ≤ A.left i ∧ A.left i ≤ A.right i ∧ A.right i ≤ 6200000 ∧
      A.left i ≤ (if i = 0 then 250000 else A.right (i-1)) ∧
      A.G i ≤ 413*100000000 ∧ A.H i ≤ 694*100000000 ∧ A.g i ≤ 831*100000000 ∧
      A.h i ≤ 1600*100000000 ∧ A.B i ≤ 1500*100000000)
structure Table.Valid (A : Table) : Prop where
  pos : 0 < A.size
  last : 5310000 ≤ A.right (A.size-1)
  row : ∀ i < A.size, 250000 ≤ A.left i ∧ A.left i ≤ A.right i ∧ A.right i ≤ 6200000 ∧
    A.left i ≤ (if i = 0 then 250000 else A.right (i-1)) ∧
    A.G i ≤ 413*100000000 ∧ A.H i ≤ 694*100000000 ∧ A.g i ≤ 831*100000000 ∧
    A.h i ≤ 1600*100000000 ∧ A.B i ≤ 1500*100000000
theorem Table.ok.sound {A : Table} (h : A.ok = true) : A.Valid := by
  simp only [ok,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem Table.Valid.cover {A : Table} (h : A.Valid) {t : ℚ}
    (hlo : rat 100000000 250000 ≤ t) (hhi : t ≤ rat 100000000 5310000) :
    ∃ i < A.size, rat 100000000 (A.left i) ≤ t ∧ t ≤ rat 100000000 (A.right i) := by
  have hs : 0 < (100000000 : ℕ) := by decide
  by_contra! hfail
  have hm : ∀ i < A.size, rat 100000000 (A.right i) < t := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h₀ := (h.row _ hi).2.2.2.1
      simp only [↓reduceIte] at h₀
      exact hfail 0 hi (((rat_le hs).mpr h₀).trans hlo)
    | succ i ih =>
      intro hi
      have h₀ := (h.row _ hi).2.2.2.1
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] at h₀
      exact hfail _ hi (((rat_le hs).mpr h₀).trans (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hm (A.size-1) (Nat.sub_lt h.pos (by decide))).not_ge
    (hhi.trans ((rat_le hs).mpr h.last))
structure Parameters where
  mass : ℕ
  gap : ℕ
  U₀ : ℕ
  U₁ : ℕ
  h₀ : ℕ
  h₁ : ℕ
  B₀ : ℕ
  B₁ : ℕ
  G : Motion
  H : Motion
  g : Motion
  h : Motion
def Parameters.forHeight (p : Parameters) : Parameters :=
  { p with U₀ := p.h₀, U₁ := p.h₁ }
def Parameters.forBoth (p : Parameters) : Parameters :=
  { p with U₀ := p.B₀, U₁ := p.B₁ }
structure Bin where
  upper : ℕ
  «X» : ℕ → ℕ
  table : Table
def Bin.Selected (b : Bin) {m : ℚ} (L : Layers m) (Q : ℚ) : Prop :=
  Q ≤ rat 200 b.upper ∧ PayTable L 1024 100000000 b.X
structure Bin.Valid (b : Bin) (p : Parameters) : Prop where
  grid : b.table.Valid
  strongG : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.G L I w t N →
    Prefix I w t 100000000 b.table.size b.table.right b.table.G
  strongH : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.H L I w t N →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  weakG : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.g L I w t N →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
      (b.table.moments 0) (b.table.moments 1)
  weakH : ∀ {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Source κ p.h L I w t N →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
      (b.table.moments 2) (b.table.moments 3)
  coarse : ∀ {ι : Type*} {I : Finset ι} {w t : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
      (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate
end

/- IrisDualMoments -/
section
open Finset
namespace Iris71.Dual
open Certificate
inductive Family
  | full
  | weak
  | front
  | back
  | base
  deriving DecidableEq, Repr
def Family.useG : Family → Bool
  | .full | .weak => true
  | _ => false
def Family.useH : Family → Bool
  | .full | .weak | .front => true
  | _ => false
def Family.strongG : Family → Bool
  | .full => true
  | _ => false
def Family.strongH : Family → Bool
  | .full | .front => true
  | _ => false
def Family.strongJ : Family → Bool
  | .full | .back => true
  | _ => false
structure Entry where
  family : Family
  t : ℚ
  N : ℚ
  Q : ℚ
  G : ℚ
  H : ℚ
  J : ℚ
def Entry.g (z : Entry) := if z.family.useG then z.G else 0
def Entry.h (z : Entry) := if z.family.useH then z.H else 0
def Entry.sG (z : Entry) := if z.family.strongG then z.G else 0
def Entry.sH (z : Entry) := if z.family.strongH then z.H else 0
def Entry.sJ (z : Entry) := if z.family.strongJ then z.J else 0
structure Entry.Basic (z : Entry) : Prop where
  time : val 250000 ≤ z.t
  endTime : z.t ≤ val 5310000
  samples : 0 ≤ z.N
  charge : 0 ≤ z.Q
  degree : 0 ≤ z.G
  height : 0 ≤ z.H
  reverse : 0 ≤ z.J
structure Pair where
  u : ℕ
  v : ℕ
structure Weights where
  «X» : ℕ
  g : Pair
  h : Pair
  H : Pair
  J : Pair
def Pair.coeff (c : Pair) (p : Parameters) (t : ℚ) :=
  val c.u * max 0 (val p.U₀-t) + val c.v * max 0 (val p.U₁-t)
def Pair.objective (c : Pair) (A : Table) (i : ℕ) :=
  val c.u * val (A.moments i) + val c.v * val (A.moments (i+1))
def Weights.objective (w : Weights) (b : Bin) :=
  val w.X * rat 200 b.upper +
    w.g.objective b.table 0 + w.h.objective b.table 2 +
    w.H.objective b.table 4 + w.J.objective b.table 4
def Weights.charge (w : Weights) (p : Parameters) (z : Entry) :=
  val w.X * z.Q +
    w.g.coeff p z.t * z.g + w.h.coeff p.forHeight z.t * z.h +
    w.H.coeff p.forBoth z.t * z.H + w.J.coeff p.forBoth z.t * z.J
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {p : Parameters} {b : Bin}
def Moment (p : Parameters) (A : Table) (r : ι → Entry) (I : Finset ι)
    (f : Entry → ℚ) (i : ℕ) : Prop :=
  (∑ z ∈ I, f (r z) * max 0 (val p.U₀-(r z).t)) ≤ val (A.moments i) ∧
  (∑ z ∈ I, f (r z) * max 0 (val p.U₁-(r z).t)) ≤ val (A.moments (i+1))
structure Totals (p : Parameters) (b : Bin) (r : ι → Entry) (I : Finset ι) : Prop where
  Q : (∑ z ∈ I, (r z).Q) ≤ rat 200 b.upper
  g : Moment p b.table r I Entry.g 0
  h : Moment p.forHeight b.table r I Entry.h 2
  H : Moment p.forBoth b.table r I Entry.H 4
  J : Moment p.forBoth b.table r I Entry.J 4
theorem Moment.charge {A : Table} {f : Entry → ℚ} {i : ℕ}
    (h : Moment p A r I f i) (c : Pair) :
    (∑ z ∈ I, c.coeff p (r z).t * f (r z)) ≤ c.objective A i := by
  unfold Pair.objective
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h.1 (val_nn c.u))
    (mul_le_mul_of_nonneg_left h.2 (val_nn c.v)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by unfold Pair.coeff; exact le_of_eq (by ring)
theorem Totals.bound {w : Weights} {n : ℚ}
    (h : Totals p b r I) (cost : w.objective b ≤ n)
    (localBound : ∀ z ∈ I, (r z).N ≤ w.charge p (r z)) :
    (∑ z ∈ I, (r z).N) ≤ n := by
  apply (sum_le_sum localBound).trans
  simp only [Weights.charge,sum_add_distrib,← mul_sum]
  apply le_trans _ cost
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.Q (val_nn _)) (h.g.charge _)) (h.h.charge _))
    (h.H.charge _)) (h.J.charge _)
def Weights.check (w : Weights) (b : Bin) (n : ℕ) : Bool :=
  let term (c : Pair) (i : ℕ) := c.u*b.table.moments i + c.v*b.table.moments (i+1)
  decide (w.X*b.upper*unit +
    200*(term w.g 0 + term w.h 2 + term w.H 4 + term w.J 4) ≤ n*200*unit)
theorem Weights.check.sound {w : Weights} {n : ℕ} (h : w.check b n = true) :
    w.objective b ≤ val n := by
  unfold Weights.check at h
  dsimp only at h
  have hh := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h)
  push_cast at hh
  unfold Weights.objective Pair.objective val rat
  have := unit_q
  field_simp
  norm_num
  linarith only [hh]
end Iris71.Dual
end

/- IrisDualWindow -/
section
open Finset
namespace Iris71.Dual
open Certificate
structure Window where
  l : ℕ
  t : ℕ
  G : ℕ
  H : ℕ
  g : ℕ
  h : ℕ
  C : ℕ
structure Window.Inside (W : Window) (z : Entry) : Prop where
  left : val W.l ≤ z.t
  right : z.t ≤ val W.t
  G : z.sG ≤ val W.G
  H : z.sH ≤ val W.H
  J : z.sJ ≤ val W.H
  g : z.g ≤ val W.g
  h : z.h ≤ val W.h
  front : z.H ≤ val W.C
  back : z.J ≤ val W.C
def Window.covers (W : Window) (A : Table) (i : ℕ) : Bool :=
  decide (W.l ≤ A.left i ∧ A.right i ≤ W.t ∧ A.G i ≤ W.G ∧ A.H i ≤ W.H ∧
    A.g i ≤ W.g ∧ A.h i ≤ W.h ∧ A.B i ≤ W.C)
def caps {ι : Type*} (I : Finset ι) (r : ι → Entry) (A : Table)
    (f : Entry → ℚ) (bound : ℕ → ℕ) : Prop :=
  Prefix I (fun z => f (r z)) (fun z => (r z).t) unit A.size A.right bound
structure Upper {ι : Type*} (I : Finset ι) (r : ι → Entry) (A : Table) : Prop where
  sG : caps I r A Entry.sG A.G
  sH : caps I r A Entry.sH A.H
  sJ : caps I r A Entry.sJ A.H
  g : caps I r A Entry.g A.g
  h : caps I r A Entry.h A.h
  H : caps I r A Entry.H A.B
  J : caps I r A Entry.J A.B
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {A : Table} {W : Window}
theorem caps.bound {z : ι} {i y : ℕ} {f : Entry → ℚ} {b : ℕ → ℕ}
    (h : caps I r A f b) (hn : ∀ z ∈ I, 0 ≤ f (r z))
    (hi : i < A.size) (hz : z ∈ I) (ht : (r z).t ≤ val (A.right i)) (hb : b i ≤ y) :
    f (r z) ≤ val y :=
  (Prefix.single h hn hi hz ht).trans (val_le.mpr hb)
theorem Upper.in_window (h : Upper I r A) (hn : ∀ z ∈ I, (r z).Basic)
    {z : ι} {i : ℕ} (hi : i < A.size) (hz : z ∈ I)
    (hl : val (A.left i) ≤ (r z).t) (ht : (r z).t ≤ val (A.right i))
    (hc : W.covers A i = true) : W.Inside (r z) := by
  obtain ⟨l,t,G,H,g,w,C⟩ := of_decide_eq_true hc
  refine ⟨(val_le.mpr l).trans hl,ht.trans (val_le.mpr t),h.sG.bound ?_ hi hz ht G,
    h.sH.bound ?_ hi hz ht H,h.sJ.bound ?_ hi hz ht H,h.g.bound ?_ hi hz ht g,
    h.h.bound ?_ hi hz ht w,h.H.bound (fun i h => (hn i h).height) hi hz ht C,
    h.J.bound (fun i h => (hn i h).reverse) hi hz ht C⟩
  · intro i h
    unfold Entry.sG
    split
    · exact (hn i h).degree
    · exact le_rfl
  · intro i h
    unfold Entry.sH
    split
    · exact (hn i h).height
    · exact le_rfl
  · intro i h
    unfold Entry.sJ
    split
    · exact (hn i h).reverse
    · exact le_rfl
  · intro i h
    unfold Entry.g
    split
    · exact (hn i h).degree
    · exact le_rfl
  · intro i h
    unfold Entry.h
    split
    · exact (hn i h).height
    · exact le_rfl
structure Atlas where
  size : ℕ
  window : ℕ → Window
def Atlas.covers (D : Atlas) (A : Table) (atRow : ℕ → ℕ) : Bool :=
  allN A.size fun i =>
    decide (atRow i < D.size) && (D.window (atRow i)).covers A i
theorem Atlas.exists_window {D : Atlas} {atRow : ℕ → ℕ} (hc : D.covers A atRow = true)
    (hv : A.Valid) (h : Upper I r A) (hn : ∀ z ∈ I, (r z).Basic)
    {z : ι} (hz : z ∈ I) : ∃ j < D.size, (D.window j).Inside (r z) := by
  obtain ⟨i,hi,hl,ht⟩ := hv.cover (hn z hz).time (hn z hz).endTime
  obtain ⟨hs,hw⟩ := Bool.and_eq_true_iff.mp (allN_eq.mp hc i hi)
  exact ⟨atRow i,of_decide_eq_true hs,h.in_window hn hi hz hl ht hw⟩
end Iris71.Dual
end

/- IrisDualScore -/
section
namespace Iris71.Dual
open Certificate
structure Score where
  «X» : ℕ
  g : ℕ
  h : ℕ
  H : ℕ
  J : ℕ
def Pair.atTime (c : Pair) (p : Parameters) (t : ℕ) :=
  times c.u (p.U₀-t) + times c.v (p.U₁-t)
def Weights.atTime (w : Weights) (p : Parameters) (t : ℕ) : Score :=
  ⟨w.X,w.g.atTime p t,w.h.atTime p.forHeight t,w.H.atTime p.forBoth t,w.J.atTime p.forBoth t⟩
def Score.pass (s : Score) (f : Family) (g h j q : ℕ) : Bool :=
  decide (unit*unit ≤ s.X*q +
    s.g*(if f.useG then g else 0) + s.h*(if f.useH then h else 0) + s.H*h + s.J*j)
structure Lower (z : Entry) (f : Family) (g h j q : ℕ) : Prop where
  mode : z.family = f
  degree : val g * z.N ≤ z.G
  height : val h * z.N ≤ z.H
  reverse : val j * z.N ≤ z.J
  charge : val q * z.N ≤ z.Q
variable {f : Family} {t g h j q : ℕ} {p : Parameters} {z : Entry} {w : Weights}
theorem Pair.atTime_le (c : Pair) (ht : z.t ≤ val t) :
    val (c.atTime p t) ≤ c.coeff p z.t := by
  unfold atTime coeff
  rw [val_add]
  apply add_le_add
  · apply (times_le _ _).trans
    rw [val_ramp]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
  · apply (times_le _ _).trans
    rw [val_ramp]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
theorem Pair.payment {x : ℕ} {«Y» : ℚ} (c : Pair) (ht : z.t ≤ val t) (hn : 0 ≤ z.N)
    (hy : val x * z.N ≤ «Y») :
    val (c.atTime p t)*val x*z.N ≤ c.coeff p z.t * «Y» := by
  have h₀ := mul_nonneg (val_nn x) hn
  rw [mul_assoc]
  exact mul_le_mul (c.atTime_le ht) hy h₀ ((val_nn _).trans (c.atTime_le ht))
theorem Score.pass_one {s : Score} (hs : s.pass f g h j q = true) :
    1 ≤ val s.X * val q + val s.g * val (if f.useG then g else 0) +
      val s.h * val (if f.useH then h else 0) + val s.H * val h + val s.J * val j := by
  have hh := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hs)
  simp only [Nat.cast_mul,Nat.cast_add] at hh
  unfold val rat
  have := unit_q
  field_simp
  linarith only [hh]
theorem Score.sound (ht : z.t ≤ val t) (hn : 0 ≤ z.N) (hl : Lower z f g h j q)
    (hs : (w.atTime p t).pass f g h j q = true) :
    z.N ≤ w.charge p z := by
  have hg : val (if f.useG then g else 0) * z.N ≤ z.g := by
    unfold Entry.g
    rw [hl.mode]
    split
    · exact hl.degree
    · simp
  have hh : val (if f.useH then h else 0) * z.N ≤ z.h := by
    unfold Entry.h
    rw [hl.mode]
    split
    · exact hl.height
    · simp
  have he := mul_le_mul_of_nonneg_right (pass_one hs) hn
  rw [one_mul] at he
  simp only [add_mul] at he
  apply he.trans
  apply add_le_add _ (w.J.payment (p:=p.forBoth) ht hn hl.reverse)
  apply add_le_add _ (w.H.payment (p:=p.forBoth) ht hn hl.height)
  apply add_le_add _ (w.h.payment (p:=p.forHeight) ht hn hh)
  apply add_le_add _ (w.g.payment ht hn hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl.charge (val_nn _)
end Iris71.Dual
end

/- IrisDualRate -/
section
namespace Iris71.Dual
def reciprocal (z : ℚ) : ℚ :=
  let e := max 0 (1-z/274860000)
  min (10/89) (e^2/(4001/1000*(1+e)))
def reciprocalN (z : ℕ) : ℕ :=
  let e := unit - (z/274860000+1)
  min 11235955 (1000*e*e / (4001*(unit+e)))
theorem reciprocal_nn (z : ℚ) : 0 ≤ reciprocal z := by
  unfold reciprocal
  dsimp only
  apply le_min <;> positivity
theorem reciprocal_anti {u v : ℚ} (huv : u ≤ v) : reciprocal v ≤ reciprocal u := by
  let f := max 0 (1-u/274860000)
  let e := max 0 (1-v/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hef : e ≤ f := max_le_max le_rfl (by linarith only [huv])
  have hf := he.trans hef
  apply min_le_min le_rfl
  change e^2/(4001/1000*(1+e)) ≤ f^2/(4001/1000*(1+f))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_le_sq' (show -f ≤ e by linarith only [he,hf]) hef,
    mul_le_mul_of_nonneg_right hef (mul_nonneg he hf)]
theorem reciprocalN_bound (z : ℕ) : val (reciprocalN z) ≤ reciprocal (val z) := by
  let e := unit - (z/274860000+1)
  have he : val e ≤ max 0 (1-val z/274860000) := by
    have h : z ≤ (z/274860000+1)*274860000 :=
      (Nat.lt_mul_div_succ z (show 0 < 274860000 by decide)).le.trans_eq (mul_comm _ _)
    have h' := val_le.mpr h
    rw [mul_comm,val_scale] at h'
    norm_num at h'
    unfold e
    rw [val_ramp,val_unit]
    exact max_le_max le_rfl (by linarith only [h'])
  have h₁ : 0 < 4001*(unit+e) := by have := unit_pos; positivity
  let y := 1000*e*e/(4001*(unit+e))
  have hy : y*(4001*(unit+e)) ≤ 1000*e*e := Nat.div_mul_le_self _ _
  have hy' : val y ≤ (val e)^2/(4001/1000*(1+val e)) := by
    have hz := Nat.cast_le (α := ℚ) |>.mpr hy
    push_cast at hz
    have hu := unit_q
    unfold val Certificate.rat
    field_simp
    linarith only [hz]
  have hsmall : val 11235955 ≤ 10/89 := by norm_num [val,Certificate.rat,unit]
  have hcut := reciprocal_anti (u := val z) (v := 274860000*(1-val e))
  by_cases hneg : 1-val z/274860000 ≤ 0
  · rw [max_eq_left hneg] at he
    have h₀ : val e = 0 := le_antisymm he (val_nn _)
    rw [h₀] at hy'
    have hh : val y ≤ 0 := by simpa using hy'
    exact le_trans (val_le.mpr (min_le_right _ y)) (hh.trans (reciprocal_nn _))
  · rw [max_eq_right (le_of_not_ge hneg)] at he
    apply le_trans _ (hcut (by linarith only [he]))
    unfold reciprocalN reciprocal
    dsimp only
    rw [val_min,show 1-274860000*(1-val e)/274860000 = val e by ring,
      max_eq_right (val_nn _)]
    exact min_le_min hsmall hy'
theorem reciprocalN_le {z : ℕ} {v : ℚ} (h : v ≤ val z) :
    val (reciprocalN z) ≤ reciprocal v :=
  (reciprocalN_bound _).trans (reciprocal_anti h)
theorem reciprocalN_pos {z : ℕ} (h : 0 < val (reciprocalN z)) : 0 < reciprocal (val z) :=
  h.trans_le (reciprocalN_bound _)
end Iris71.Dual
end
