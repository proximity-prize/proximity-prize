-- Direct-primitive pure-Nat fused kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all definitions and theorems preserved.
-- EntryRamp
import ProximityPrize.SubmissionLower.BevelDepth
import ProximityPrize.SubmissionLower.Arc030
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section EntryRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp (m z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j)

theorem reverse_ranges (m z n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
      (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j) =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem reverse_eq (m z n r f u : ℕ) (hr : r ≤ f) :
    reverseRamp m z n r f u =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (191-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (191-(b+c+d)),Tickets.Joint.fee 98 27 43 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.Entry
end
end EntryRamp

section EntryRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 190 the edge n + b + c + d = 288 cuts each row once. -/

private theorem nat_div_eq_g (a b : ℕ) : Nat.div a b = a / b := rfl
private def nMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
private def nMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private theorem cond_ble_eq {α : Type} (x y : ℕ) (t f : α) :
    cond (Nat.ble x y) t f = if x ≤ y then t else f := by
  by_cases h : x ≤ y
  · rw [if_pos h, Nat.ble_eq.mpr h, cond_true]
  · rw [if_neg h]
    have hf : Nat.ble x y = false := by
      cases hb : Nat.ble x y
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false]

private theorem nMin_eq (a b : ℕ) : nMin a b = min a b := by
  unfold nMin; rw [cond_ble_eq]
  by_cases h : a ≤ b
  · rw [if_pos h, min_eq_left h]
  · rw [if_neg h, min_eq_right (le_of_not_ge h)]

private theorem nMax_eq (a b : ℕ) : nMax a b = max a b := by
  unfold nMax; rw [cond_ble_eq]
  by_cases h : a ≤ b
  · rw [if_pos h, max_eq_right h]
  · rw [if_neg h, max_eq_left (le_of_not_ge h)]

private def rampF (m s n : ℕ) : ℕ :=
  let j := nMin n (Nat.add (Nat.div m s) 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2

private theorem rampF_eq (m s n : ℕ) : rampF m s n = ramp m s n := by
  unfold rampF ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def ramp1F (m n : ℕ) : ℕ :=
  let j := nMin n (Nat.add m 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul j (Nat.sub j 1))) 2

private theorem ramp1F_eq (m n : ℕ) : ramp1F m n = ramp m 1 n := by
  unfold ramp1F ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g, Nat.div_one, Nat.mul_one]

private def ramp2F (m n : ℕ) : ℕ :=
  let j := nMin n (Nat.add (Nat.div m 2) 1)
  Nat.sub (Nat.mul j m) (Nat.mul j (Nat.sub j 1))

private theorem ramp2F_eq (m n : ℕ) : ramp2F m n = ramp m 2 n := by
  unfold ramp2F ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]
  set j := min n (m / 2 + 1)
  rw [show 2 * j * m = 2 * (j * m) by ring,
      show j * (j - 1) * 2 = 2 * (j * (j - 1)) by ring,
      ← Nat.mul_sub_left_distrib 2 (j * m) (j * (j - 1)),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private def limitF (b c s e : ℕ) : ℕ :=
  nMin (nMin (nMin (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) e))
    (nMin (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) e)))
    (nMin (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) e) 3))

private theorem limitF_eq (b c s e : ℕ) : limitF b c s e = Tickets.limit b c s e := by
  unfold limitF Tickets.limit
  simp only [nMin_eq, Nat.add_eq, Nat.mul_eq, nat_div_eq_g]

private def clippedRampF (m n r f u l0 h0 j0 : ℕ) : ℕ :=
  let l := nMin n l0
  let h := nMin n (nMax l h0)
  let j := nMin n (nMax h j0)
  Nat.add (Nat.add (Nat.add (rampF m 4 l) (rampF (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (ramp2F (Nat.sub (Nat.sub m (Nat.add f r)) (Nat.mul 2 h)) (Nat.sub j h)))
    (ramp1F (Nat.sub (Nat.sub m u) j) (Nat.sub n j))

private theorem clippedRampF_eq (m n r f u : ℕ) :
    clippedRampF m n r f u (Nat.add (nMin r (Nat.div u 3)) 1)
      (Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1) (Nat.add (Nat.sub u (Nat.add f r)) 1) =
      clippedRamp m n r f u := by
  unfold clippedRampF clippedRamp; dsimp only
  simp only [nMin_eq, nMax_eq, rampF_eq, ramp1F_eq, ramp2F_eq,
    Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def reverseRampF (m z n r f u l0 h0 j0 : ℕ) : ℕ :=
  let l := nMin n l0
  let h := nMin n (nMax l h0)
  let j := nMin n (nMax h j0)
  let mz := Nat.sub m z
  Nat.add (Nat.add (Nat.add (ramp2F mz l) (ramp1F (Nat.sub (Nat.sub mz r) l) (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub mz (Nat.add f r))))
    (ramp1F (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) (Nat.sub n j))

private theorem reverseRampF_eq (m z n r f u : ℕ) :
    reverseRampF m z n r f u (Nat.add (nMin r (Nat.div u 3)) 1)
      (Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1) (Nat.add (Nat.sub u (Nat.add f r)) 1) =
      reverseRamp m z n r f u := by
  unfold reverseRampF reverseRamp; dsimp only
  simp only [nMin_eq, nMax_eq, ramp1F_eq, ramp2F_eq,
    Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def loopN (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n

private theorem loopN_eq (f : ℕ → ℕ) (n : ℕ) : loopN f n = loop f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (loopN f n) (f n) = loop f n + f n
    rw [Nat.add_eq, ih]

private theorem loop_clip_eq (C : ℕ) (g : ℕ → ℕ) (n : ℕ)
    (hz : ∀ c, C < c → g c = 0) :
    loop g n = loop g (min n (C + 1)) := by
  by_cases h : n ≤ C + 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : C + 1 ≤ n), loop_eq, loop_eq]
    symm
    apply sum_subset (range_mono (by omega))
    intro c _ hnc
    exact hz c (by simp only [mem_range] at hnc; omega)

def tailLen (g : ℕ) : ℕ := nMin 39 (Nat.sub 98 g)
private theorem tailLen_eq (g : ℕ) : tailLen g = min (229-190) (98-g) := by
  unfold tailLen; rw [nMin_eq]; rfl

def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add c d) 43) (row b c d) 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 98 →
      row b c d = ∑ i ∈ range (191-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 98 27 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped,cond_ble_eq,Nat.add_eq]
  by_cases hc : c+d ≤ 43
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 191-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 229+1-(b+c+d) := by unfold t; rw [tailLen_eq]; omega
    have eq (i : ℕ) (hi : i < 229+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t headroom topCap; rw [tailLen_eq]
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  rampF (Nat.sub q (Nat.mul g p)) p (Nat.add (Nat.sub 191 g) (tailLen g))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 98 27 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,rampF_eq,Nat.add_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 288 (98-g) r f u -
    reverseRamp (m+2*g) 288 (98-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 98) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (191-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 288 (98-g) r f u - reverseRamp (m+2*g) 288 (98-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 98-g := by rw [tailLen_eq]; exact min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 98 := by unfold g;omega
  let i := 98-g-1-j
  let a := 191-g+j
  have he : a+b+c+d=191+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(191+j)-288 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(191+j)-288) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (27-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(288+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 98 27 43 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(191+j)-288)+i=288 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (27-d) f = v
  omega

def rowBill (m b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  let s := Nat.sub 98 (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
  let f := Nat.sub 43 (Nat.add c d)
  let r := nMin (Nat.sub 27 d) f
  let u := nMin (limitF b c s r) (nMin (Nat.add (Nat.add s f) r)
    (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
  let l0 := Nat.add (nMin r (Nat.div u 3)) 1
  let h0 := Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1
  let j0 := Nat.add (Nat.sub u (Nat.add f r)) 1
  let n1 := Nat.sub 98 g
  let m2 := Nat.add m (Nat.mul 2 g)
  Nat.add (clippedRampF m (Nat.sub 191 g) r f u l0 h0 j0)
    (Nat.sub (reverseRampF m2 288 n1 r f u l0 h0 j0)
      (reverseRampF m2 288 (Nat.sub n1 (tailLen g)) r f u l0 h0 j0))

private theorem rowBill_eq (m b c d : ℕ) :
    rowBill m b c d = baseFee m b c d + edgeFee m b c d := by
  unfold rowBill baseFee edgeFee
  dsimp only
  rw [clippedRampF_eq, reverseRampF_eq, reverseRampF_eq]
  simp only [nMin_eq, limitF_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

theorem fee_rows (m : ℕ) : rows 98 27 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill_eq,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 98 27 43 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]


def subEntryFast (row : ℕ → ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  cond (Nat.ble d 27)
    (let rem := Nat.sub 98 (Nat.mul 3 d)
     let cLim := nMin (Nat.add (Nat.div rem 2) 1) (Nat.sub 44 d)
     loopN (fun c => loopN (fun b => row b c d) (Nat.add (Nat.sub rem (Nat.mul 2 c)) 1)) cLim)
    0

theorem subEntryFast_eq (row : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :
    subEntryFast row d =
      if d ≤ 27 then
        loop (fun c => loop (fun b => clipped row b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1)
      else 0 := by
  unfold subEntryFast
  rw [cond_ble_eq]
  split_ifs with hd
  · dsimp only
    rw [loopN_eq, nMin_eq]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]
    have hclip : loop (fun c => loop (fun b => clipped row b c d) (98 - 3 * d - 2 * c + 1)) ((98 - 3 * d) / 2 + 1) =
        loop (fun c => loop (fun b => clipped row b c d) (98 - 3 * d - 2 * c + 1))
          (min ((98 - 3 * d) / 2 + 1) (43 - d + 1)) := by
      apply loop_clip_eq (43 - d)
      intro c hc
      rw [loop_eq]; apply sum_eq_zero; intro b _
      unfold clipped; rw [cond_ble_eq, Nat.add_eq, if_neg (by omega)]
    rw [hclip, show 43 - d + 1 = 44 - d by omega, loop_eq, loop_eq]
    apply sum_congr rfl; intro c hc
    have hcd : c + d ≤ 43 := by
      have := mem_range.mp hc
      have : c < 44 - d := lt_of_lt_of_le this (min_le_right _ _)
      omega
    rw [loopN_eq, loop_eq, loop_eq]
    apply sum_congr rfl; intro b _
    unfold clipped; rw [cond_ble_eq, Nat.add_eq, if_pos hcd]
  · rfl

end Aster71.Contact.JointSeed.Entry
end
end EntryRows
