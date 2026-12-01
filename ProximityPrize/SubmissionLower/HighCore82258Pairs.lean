import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.UpperBranch6

section ZMerged_GoldBranch7N4
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_7_4
open Finset
open K1_14 (Shape)
open P3 (HighBand agreement)
open P3_7 (Bank  debit jointGain   )
export P1_7_6 (orderEnd linearEnd Quad prefixProduct intervalProduct seedEnd yStart seedQuad scaledDebit)
def width (s : Shape) (h q j t : ℕ) : ℤ :=
  (s.m * agreement : ℕ) + (j : ℤ) - (131071 - (h : ℤ)) * q - 2 * (h : ℤ) * t
def surplus (h : ℕ) (b : Bank) (E v : ℕ) : ℤ :=
  (jointGain h b.shape E v : ℤ) - (debit h b : ℤ)
def colEnd (s : Shape) (h t : ℕ) : ℕ :=
  linearEnd (2*h*t) (131071-h) (s.m*agreement) (s.B+1)
def edgeShift (s : Shape) (h t : ℕ) : ℕ :=
  2*h*t + (131071-h)*colEnd s h t + 1 - s.m*agreement
def innerEnd (s : Shape) (h E v d t R : ℕ) : ℕ :=
  linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd (s : Shape) (h E v d t R : ℕ) : ℕ :=
  min (t+1-edgeShift s h t)
    (linearEnd (yStart E d t) (E-1) (colEnd s h t+1) (seedEnd s v d R))
def widthOrigin (s : Shape) (h t : ℕ) : ℤ :=
  (s.m*agreement : ℕ) + (t : ℤ) - 2*(h : ℤ)*t
def innerQuad (s : Shape) (h E d t : ℕ) : Quad :=
  let D : ℤ := (131071-h : ℕ)
  let k : ℤ := colEnd s h t
  let l : ℤ := yStart E d t
  let p : ℤ := (E-1 : ℕ)
  P1_7_6.Quad.ofLines (k-l) (-p) (2*widthOrigin s h t-D*(l+k-1)) (-2-D*p)
def outerQuad (s : Shape) (h t : ℕ) : Quad :=
  ⟨2*(widthOrigin s h t-((131071-h : ℕ) : ℤ)*colEnd s h t), -2, 0⟩
def phaseBlock (s : Shape) (h E v d t : ℕ) : ℤ :=
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let c := seedQuad s v d
  intervalProduct c (innerQuad s h E d t) L (innerEnd s h E v d t R) +
    if colEnd s h t < s.B+1 then
      intervalProduct c (outerQuad s h t) L (outerEnd s h E v d t R)
    else 0
def blockSurplus (s : Shape) (N P h E v : ℕ) : ℤ :=
  (∑ t ∈ range (s.J+orderEnd s E v), (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) -
    scaledDebit s N P h
def BlockChecks (s : Shape) (N P h E v : ℕ) : Prop :=
  0 < blockSurplus s N P h E v ∧ blockSurplus s N P h E v ≤ blockSurplus s N P (h+1) E v
end P3_7_4
end
section
namespace P3_7_4
open Finset
open K1_14 (Shape shapeSum slots)
open P3 (agreement)
open P3_7 (Bank debit jointGain)
open P1_7_6 (rise_of_convex)
theorem width_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    (↑(s.m * agreement + j - q * (131071-h) - 2*h*t : ℕ) : ℤ) =
      max 0 (width s h q j t) := by
  rw [Nat.sub_sub]
  have hd : (↑(131071-h : ℕ) : ℤ) = 131071 - h := Nat.cast_sub hh
  have he : (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(q*(131071-h)+2*h*t : ℕ) : ℤ) =
      width s h q j t := by
    simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd]
    ring
  generalize s.m*agreement+j = x at *
  generalize q*(131071-h)+2*h*t = y at *
  by_cases hxy : y ≤ x
  · rw [Int.ofNat_sub hxy, he, max_eq_right (by omega)]
  · have hz : x-y = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz, Int.ofNat_zero, max_eq_left (by omega)]
private theorem width_convex (s : Shape) (h q j t : ℕ) :
    max 0 (width s (h+1) q j t) + max 0 (width s (h+1) q j t) ≤
      max 0 (width s h q j t) + max 0 (width s (h+2) q j t) := by
  have hlin : width s (h+1) q j t + width s (h+1) q j t =
      width s h q j t + width s (h+2) q j t := by
    simp only [width, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  by_cases hn : width s (h+1) q j t ≤ 0
  · rw [max_eq_left hn, zero_add]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · rw [max_eq_right (le_of_not_ge hn), hlin]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
private theorem weighted_convex (s : Shape) (h q j t c : ℕ) (hh : h+2 ≤ 131071) :
    let f := fun h => (↑(c * (s.m * agreement + j - q*(131071-h) - 2*h*t) : ℕ) : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  dsimp only
  simp only [Nat.cast_mul, width_cast s h q j t (by omega),
    width_cast s (h+1) q j t (by omega), width_cast s (h+2) q j t hh, ← mul_add]
  exact mul_le_mul_of_nonneg_left (width_convex s h q j t) (Int.natCast_nonneg c)
private theorem gain_convex (s : Shape) (h E v : ℕ) (hh : h+2 ≤ 131071) :
    let f := fun h => (jointGain h s E v : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  simp only [jointGain, shapeSum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  let g := (q-j)/E
  let raw := fun k a => s.m*agreement+j-q*(131071-k)-2*k*(j+a)
  let A := fun k => (↑(∑ a ∈ range g, (slots s.U (a*v) - slots s.U ((a+1)*v))*raw k a : ℕ) : ℤ)
  let B := fun k => (↑(slots s.U (g*v)*raw k g : ℕ) : ℤ)
  simp only [Nat.cast_add]
  change A (h+1) + B (h+1) + (A (h+1) + B (h+1)) ≤ A h + B h + (A (h+2) + B (h+2))
  rw [add_add_add_comm (A (h+1)), add_add_add_comm (A h)]
  apply add_le_add
  · simp only [A, Nat.cast_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    exact weighted_convex s h q j (j+a) (slots s.U (a*v) - slots s.U ((a+1)*v)) hh
  · exact weighted_convex s h q j (j+(q-j)/E) (slots s.U (((q-j)/E)*v)) hh
private theorem debit_affine (h : ℕ) (b : Bank) :
    (debit (h+1) b : ℤ) + (debit (h+1) b : ℤ) =
      (debit h b : ℤ) + (debit (h+2) b : ℤ) := by
  simp only [debit, P1_7.debit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring
private theorem surplus_convex (h : ℕ) (b : Bank) (E v : ℕ) (hh : h+2 ≤ 131071) :
    surplus (h+1) b E v + surplus (h+1) b E v ≤
      surplus h b E v + surplus (h+2) b E v := by
  have hg := gain_convex b.shape h E v hh
  have hd := debit_affine h b
  dsimp only at hg
  unfold surplus
  omega
end P3_7_4
end
section
namespace P3_7_4
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P3 (agreement)
open P3_7 (jointGain)
open P1_7_6 (slots_anti sum_range_guard diagonal)
def phase (s : Shape) (h E v d : ℕ) : ℤ :=
  ∑ t ∈ range (s.J + orderEnd s E v), ∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
    (slots s.U ((a+d)*v) : ℤ) *
      ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)
private theorem position_phases (s : Shape) (h E v q j : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => slots s.U (a*v)
    let x := s.m*agreement+j-q*(131071-h)
    let g := (q-j)/E
    let f := fun d a => (c (a+d) : ℤ)*max 0 (width s h q j (j+a))
    (↑((∑ a ∈ range g, (c a - c (a+1))*(x-2*h*(j+a))) + c g*(x-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+0) ≤ q then f 0 a else 0) -
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+1) ≤ q then f 1 a else 0) := by
  dsimp only
  let g := (q-j)/E
  let f := fun d a => (slots s.U ((a+d)*v) : ℤ)*max 0 (width s h q j (j+a))
  have step (a : ℕ) : slots s.U ((a+1)*v) ≤ slots s.U (a*v) :=
    slots_anti _ (Nat.mul_le_mul_right v (by omega))
  have hdiff :
      (↑((∑ a ∈ range g, (slots s.U (a*v) - slots s.U ((a+1)*v)) *
          (s.m*agreement+j-q*(131071-h)-2*h*(j+a))) +
        slots s.U (g*v)*(s.m*agreement+j-q*(131071-h)-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (g+1), f 0 a) - ∑ a ∈ range g, f 1 a := by
    rw [sum_range_succ, Nat.cast_add, Nat.cast_sum]
    rw [show (∑ a ∈ range g, f 0 a) + f 0 g - (∑ a ∈ range g, f 1 a) =
        ((∑ a ∈ range g, f 0 a) - (∑ a ∈ range g, f 1 a)) + f 0 g by ring,
      ← sum_sub_distrib]
    simp only [Nat.cast_mul, width_cast s h _ _ _ hh, f, Nat.add_zero]
    have hs (a : ℕ) :
        (↑(slots s.U (a*v) - slots s.U ((a+1)*v) : ℕ) : ℤ) =
          (slots s.U (a*v) : ℤ) - slots s.U ((a+1)*v) := Int.ofNat_sub (step a)
    simp only [hs, sub_mul]
  rw [hdiff]
  have hz (d a : ℕ) (ha : orderEnd s E v ≤ a) (hg : a+d ≤ g) : f d a = 0 := by
    have hcap : g ≤ s.B/E := Nat.div_le_div_right (by omega)
    have hab : a < s.B/E+1 := by omega
    unfold orderEnd at ha
    split at ha
    · omega
    · rename_i hv
      have hlarge : s.U/v < a+d := by omega
      have hout : s.U < (a+d)*v := by
        by_contra! hm
        exact (Nat.not_le_of_lt hlarge) ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hv)).2 hm)
      simp [f, slots, Nat.not_le_of_lt hout]
  have hdiv (a d : ℕ) : j+E*(a+d) ≤ q ↔ a+d ≤ g := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm (a+d) E]
    omega
  rw [sum_range_guard (g+1) _ (fun a ha hb => hz 0 a ha (by omega)),
    sum_range_guard g _ (fun a ha hb => hz 1 a ha (by omega))]
  have hzero (a : ℕ) : j+E*a ≤ q ↔ a ≤ g := by simpa using hdiv a 0
  simp only [hzero, Nat.add_zero, Nat.lt_succ_iff, Nat.add_one_le_iff, f]
private def phaseQ (s : Shape) (h E v d : ℕ) : ℤ :=
  ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
    if j + E*(a+d) ≤ q then
      (slots s.U ((a+d)*v) : ℤ) * max 0 (width s h q j (j+a)) else 0
private theorem phaseQ_expand (s : Shape) (h E v d q : ℕ) :
    (∑ j ∈ range (min q s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (slots s.U ((a+d)*v) : ℤ)*max 0 (width s h q j (j+a)) else 0) =
    ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (slots s.U ((a+d)*v) : ℤ)*max 0 (width s h q j (j+a)) else 0 := by
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hnot
  apply sum_eq_zero
  intro a _
  rw [ite_eq_right (by omega)]
private theorem phaseQ_eq (s : Shape) (h E v d : ℕ) : phaseQ s h E v d = phase s h E v d := by
  have hR : orderEnd s E v-1+1 = orderEnd s E v := by
    apply Nat.sub_add_cancel
    unfold orderEnd
    split
    · exact Nat.succ_pos _
    · exact le_min (Nat.succ_pos _) (Nat.succ_pos _)
  unfold phaseQ phase
  rw [sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  conv_lhs =>
    rw [← hR]
    rw [diagonal]
  rw [Nat.add_assoc, hR]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro a ha
  have hta : t-a+a = t := Nat.sub_add_cancel (by have := (mem_Ico.mp ha).2; omega)
  rw [mul_sum, ← sum_filter]
  have hf : (range (s.B+1)).filter (fun q => t-a+E*(a+d) ≤ q) =
      Ico (t-a+E*(a+d)) (s.B+1) := by
    ext q
    simp only [mem_range, mem_filter, mem_Ico]
    tauto
  rw [hf, hta]
end P3_7_4
end
section
namespace P3_7_4
open Finset
open P3 (agreement)
open K1_14 (Shape)
open K1_14_2_1 (twice_sum_linear)
export P1_7_6 (lt_linearEnd)
private theorem width_eq_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    width s h q j t = (↑(s.m*agreement+j : ℕ) : ℤ) -
      (↑(2*h*t+(131071-h)*q : ℕ) : ℤ) := by
  simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
theorem width_sum (s : Shape) (h t j l : ℕ) (hh : h ≤ 131071) (hj : j ≤ 131071-h) :
    (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
      (∑ q ∈ Ico l (colEnd s h t), width s h q j t) +
        if colEnd s h t < s.B+1 ∧ l ≤ colEnd s h t ∧ edgeShift s h t ≤ j then
          width s h (colEnd s h t) j t else 0 := by
  let k := colEnd s h t
  let D := 131071-h
  have hk (q : ℕ) : q < k ↔ q < s.B+1 ∧ 2*h*t + D*q < s.m*agreement :=
    lt_linearEnd _ _ _ _ _
  have hkB : k ≤ s.B+1 := by
    by_contra! h
    exact (Nat.lt_irrefl _) ((hk (s.B+1)).mp h).1
  have hpos (q : ℕ) (hq : q < k) : 0 ≤ width s h q j t := by
    have hp := ((hk q).mp hq).2
    rw [width_eq_cast s h q j t hh]
    change 2*h*t+D*q < s.m*agreement at hp
    change 0 ≤ (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ)
    omega
  have hsum : (∑ q ∈ Ico l k, max 0 (width s h q j t)) = ∑ q ∈ Ico l k, width s h q j t := by
    apply sum_congr rfl
    intro q hq
    exact max_eq_right (hpos q (mem_Ico.mp hq).2)
  by_cases hb : k < s.B+1
  · have hbase : s.m*agreement ≤ 2*h*t + D*k := by
      by_contra! he
      exact (Nat.lt_irrefl _) ((hk k).mpr ⟨hb,he⟩)
    have hzero (q : ℕ) (hq : k < q) : max 0 (width s h q j t) = 0 := by
      have hm : D*(k+1) ≤ D*q := Nat.mul_le_mul_left D (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      apply max_eq_left
      rw [width_eq_cast s h q j t hh]
      change j ≤ D at hj
      change (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ) ≤ 0
      omega
    have hrestrict :
        (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
          ∑ q ∈ Ico l (k+1), max 0 (width s h q j t) := by
      symm
      apply sum_subset
      · intro q hq
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact mem_Ico.mpr ⟨ha,by omega⟩
      · intro q hq hn
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact hzero q (by
          by_contra! hle
          exact hn (mem_Ico.mpr ⟨ha,by omega⟩))
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [hrestrict]
    by_cases hl : l ≤ k
    · rw [sum_Ico_succ_top hl, hsum]
      simp only [hb, hl, true_and]
      congr 1
      have hsign : 0 < width s h k j t ↔ edgeShift s h t ≤ j := by
        rw [width_eq_cast s h k j t hh]
        change (0 : ℤ) < (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*k : ℕ) : ℤ) ↔
          2*h*t+D*k+1-s.m*agreement ≤ j
        omega
      by_cases hw : edgeShift s h t ≤ j
      · rw [ite_eq_left hw, max_eq_right ((hsign.mpr hw).le)]
      · rw [ite_eq_right hw, max_eq_left (by have := mt hsign.mp hw; omega)]
    · have he : Ico l (k+1) = ∅ := Ico_eq_empty_of_le (by omega)
      have hf : Ico l k = ∅ := Ico_eq_empty_of_le (by omega)
      simp [he,hf,hl]
  · have he : k = s.B+1 := by omega
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [← he, hsum]
    simp
theorem twice_width_interval (s : Shape) (h t j l k : ℕ) (hh : h ≤ 131071)
    (hl : l ≤ k) :
    2 * (∑ q ∈ Ico l k, width s h q j t) =
      ((k : ℤ)-l) * (2*((s.m*agreement : ℕ)+(j : ℤ)-2*(h : ℤ)*t) -
        ((131071-h : ℕ) : ℤ)*((l : ℤ)+k-1)) := by
  rw [sum_Ico_eq_sum_range]
  have hf (a : ℕ) : width s h (l+a) j t =
      width s h l j t + (-((131071-h : ℕ) : ℤ))*(a : ℤ) := by
    simp only [width, Nat.cast_add, Nat.cast_sub hh, Nat.cast_ofNat]
    ring
  simp_rw [hf]
  rw [twice_sum_linear]
  simp only [Nat.cast_sub hl, width, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
end P3_7_4
end
section
namespace P3_7_4
open Finset
open P3 (agreement)
open K1_14 (Shape slots triangle)
open P3_7 (debit)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (lt_seedEnd yStart_eq seedQuad_eq sum_clipped)
private theorem widthOrigin_eq (s : Shape) (h t a q : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    width s h q (t-a) t = widthOrigin s h t - a - ((131071-h : ℕ) : ℤ)*q := by
  simp only [width, widthOrigin, Nat.cast_sub hh, Nat.cast_sub ha, Nat.cast_ofNat]
  ring
private theorem innerQuad_eq (s : Shape) (h E d t a : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (ha : a ≤ t) (hl : t-a+E*(a+d) ≤ colEnd s h t) :
    2*(∑ q ∈ Ico (t-a+E*(a+d)) (colEnd s h t), width s h q (t-a) t) =
      (innerQuad s h E d t).eval a := by
  rw [twice_width_interval s h t (t-a) _ _ hh hl, innerQuad, P1_7_6.Quad.eval_ofLines,
    yStart_eq E d t a he ha]
  simp only [widthOrigin, Nat.cast_sub ha, Nat.cast_add, Nat.cast_mul]
  ring
private theorem outerQuad_eq (s : Shape) (h t a : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    2*width s h (colEnd s h t) (t-a) t = (outerQuad s h t).eval a := by
  rw [widthOrigin_eq s h t a _ hh ha]
  simp only [outerQuad, P1_7_6.Quad.eval]
  ring
theorem phaseBlock_eq (s : Shape) (h E v d t : ℕ)
    (hh : h ≤ 131071) (hj : s.J ≤ 131071-h) (he : 0 < E) :
    240*(∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
      (slots s.U ((a+d)*v) : ℤ) *
        ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)) =
      phaseBlock s h E v d t := by
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let k := colEnd s h t
  let l := fun a => t-a+E*(a+d)
  let c := fun a => (slots s.U ((a+d)*v) : ℤ)
  let inner := fun a => ∑ q ∈ Ico (l a) k, width s h q (t-a) t
  let outer := fun a =>
    if k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a then width s h k (t-a) t else 0
  let R₁ := innerEnd s h E v d t R
  let R₂ := outerEnd s h E v d t R
  have ht (a : ℕ) (ha : a < R) : a ≤ t :=
    (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
  have hcore (a : ℕ) : a < R₁ ↔ a < R ∧ (a+d)*v ≤ s.U ∧ l a < k := by
    simp only [R₁, innerEnd, lt_linearEnd, lt_seedEnd]
    constructor
    · rintro ⟨⟨ha,hv⟩,hk⟩
      exact ⟨ha,hv,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
    · rintro ⟨ha,hv,hk⟩
      exact ⟨⟨ha,hv⟩,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
  have hedge (a : ℕ) :
      a < R₂ ↔ a < R ∧ (a+d)*v ≤ s.U ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a := by
    simp only [R₂, outerEnd, lt_min_iff, lt_linearEnd, lt_seedEnd]
    constructor
    · rintro ⟨hs,⟨ha,hv⟩,hk⟩
      refine ⟨ha,hv,?_,by omega⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
    · rintro ⟨ha,hv,hk,hs⟩
      refine ⟨by have := ht a ha; omega,⟨ha,hv⟩,?_⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
  have hw (a : ℕ) (ha : a ∈ Ico L R) :
      (∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) = inner a + outer a := by
    obtain ⟨ha₀,_⟩ := mem_Ico.mp ha
    exact width_sum s h t (t-a) (l a) hh ((by dsimp [L] at ha₀; omega : t-a ≤ s.J).trans hj)
  have hsplit :
      (∑ a ∈ Ico L R, c a * ∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) =
        (∑ a ∈ Ico L R, c a * inner a) + (∑ a ∈ Ico L R, c a * outer a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a ha => by rw [hw a ha, mul_add])
  have normalize (x y : ℤ) : 4*(x*y) = (2*x)*(2*y) := by ring
  have hi :
      4*(∑ a ∈ Ico L R, c a * inner a) =
        ∑ a ∈ Ico L R₁, (seedQuad s v d).eval a * (innerQuad s h E d t).eval a := by
    rw [mul_sum]
    apply sum_clipped (fun a ha => ((hcore a).mp ha).1)
    · intro a ha hn
      have haR := (mem_Ico.mp ha).2
      by_cases hv : (a+d)*v ≤ s.U
      · have hl : k ≤ l a := by
          by_contra! hl
          exact (Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
        simp [inner, Ico_eq_empty_of_le hl]
      · simp [c, slots, hv]
    · intro a ha
      obtain ⟨haR,hv,hl⟩ := (hcore a).mp (mem_Ico.mp ha).2
      rw [normalize, seedQuad_eq s v d a hv, ← innerQuad_eq s h E d t a hh he (ht a haR) hl.le]
  have ho :
      240*(∑ a ∈ Ico L R, c a * outer a) =
        if k < s.B+1 then intervalProduct (seedQuad s v d) (outerQuad s h t) L R₂ else 0 := by
    by_cases hk : k < s.B+1
    · rw [ite_eq_left hk, ← intervalProduct_eq, show (240 : ℤ) = 60*4 by decide, mul_assoc, mul_sum]
      congr 1
      apply sum_clipped (fun a ha => ((hedge a).mp ha).1)
      · intro a ha hn
        have haR := (mem_Ico.mp ha).2
        by_cases hv : (a+d)*v ≤ s.U
        · have hbound : ¬(k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a) :=
            fun ⟨_,hl,hs⟩ => (Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
          simp only [outer, ite_eq_right hbound, mul_zero]
        · simp [c, slots, hv]
      · intro a ha
        obtain ⟨haR,hv,hl,hs⟩ := (hedge a).mp (mem_Ico.mp ha).2
        rw [normalize, seedQuad_eq s v d a hv, ← outerQuad_eq s h t a hh (ht a haR)]
        simp only [outer, hk, hl, hs, and_self, ite_true]
        rfl
    · simp [outer, hk]
  change _ = intervalProduct _ _ L R₁ + if k < s.B+1 then intervalProduct _ _ L R₂ else 0
  rw [hsplit, mul_add, ho, ← intervalProduct_eq (seedQuad s v d) (innerQuad s h E d t), ← hi]
  ring
end P3_7_4
end
section
namespace P3_7_4
open Finset
open K1_14 (Shape)
open P3 (agreement)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
open P1_7_6 (lt_seedEnd)
def bankCore (s : Shape) (h E v d k : ℕ) : Core :=
  let D : ℤ := (131071-h : ℕ)
  let p : ℤ := (E-1 : ℕ)
  let w : ℤ := (E*d : ℕ)
  ⟨k,E*d,E-1,seedEnd s v d (orderEnd s E v),seedQuad s v d,
    ⟨(k : ℤ)-w,-p⟩, ⟨2*(s.m*agreement : ℕ)-D*(w+k-1),-2-D*p⟩,
    2-4*(h : ℤ)-D⟩
def outerPart (s : Shape) (h E v d t : ℕ) : ℤ :=
  if colEnd s h t < s.B+1 then
    intervalProduct (seedQuad s v d) (outerQuad s h t) (t-s.J)
      (outerEnd s h E v d t (min t (orderEnd s E v-1)+1))
  else 0
private theorem diagonal_eq (s : Shape) (h E v d t k : ℕ) (hk : colEnd s h t = k) :
    phaseBlock s h E v d t = 60*diagonalCore (bankCore s h E v d k) s.J t + outerPart s h E v d t := by
  let C := bankCore s h E v d k
  let R := min t (orderEnd s E v-1)+1
  change intervalProduct (seedQuad s v d) (innerQuad s h E d t) (t-s.J)
      (innerEnd s h E v d t R) + outerPart s h E v d t =
    60*diagonalCore C s.J t + outerPart s h E v d t
  rw [← intervalProduct_eq, diagonalCore, ← sum_filter]
  congr 2
  have hmem : Ico (t-s.J) (innerEnd s h E v d t R) =
      (range C.cap).filter (fun a => a ≤ t ∧ t < a+(s.J+1) ∧ t+(C.offset+C.step*a) < C.column) := by
    have hend : 0 < orderEnd s E v := by
      unfold orderEnd
      split
      · exact Nat.succ_pos _
      · exact lt_min (Nat.succ_pos _) (Nat.succ_pos _)
    ext a
    simp only [mem_Ico, mem_filter, mem_range, C, bankCore, innerEnd, lt_linearEnd, lt_seedEnd,
      hk, yStart, R]
    omega
  apply sum_congr hmem
  intro a _
  have ht : (innerQuad s h E d t).eval a = C.term a t := by
    simp only [C, bankCore, Core.term, P1_7_6_4.Line.at, innerQuad, hk, P1_7_6.Quad.eval_ofLines,
      widthOrigin, yStart, Nat.cast_add]
    ring
  rw [ht]
  rfl
private theorem colEnd_lt (s : Shape) (h t q : ℕ) :
    q < colEnd s h t ↔ q < s.B+1 ∧ 2*h*t+(131071-h)*q < s.m*agreement :=
  lt_linearEnd _ _ _ _ _
private theorem outer_sum (s : Shape) (h E v d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    (∑ t ∈ Ico l r, outerPart s h E v d t) = if l < r then outerPart s h E v d l else 0 := by
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    have hkl := hk l (mem_Ico.mpr ⟨le_rfl,hl⟩)
    apply sum_eq_single l
    · intro t ht hne
      have hat : l+1 ≤ t := by have := (mem_Ico.mp ht).1; omega
      have hkt := hk t ht
      unfold outerPart
      rw [hkt]
      split
      next hb =>
        have htop : s.m*agreement ≤ 2*h*l+(131071-h)*k := by
          by_contra! hpos
          exact (Nat.lt_irrefl _) (hkl ▸ (colEnd_lt s h l k).mpr ⟨hb,hpos⟩)
        have hstep := Nat.mul_le_mul_left (2*h) hat
        rw [Nat.mul_add, Nat.mul_one] at hstep
        have he : s.J < edgeShift s h t := by unfold edgeShift; rw [hkt]; omega
        have hz : outerEnd s h E v d t (min t (orderEnd s E v-1)+1) ≤ t-s.J :=
          (min_le_left _ _).trans (by omega)
        exact ite_eq_right (not_lt_of_ge hz)
      next => rfl
    · exact fun h => (h (mem_Ico.mpr ⟨le_rfl,hl⟩)).elim
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
def groupValue (s : Shape) (h E v d l r k : ℕ) : ℤ :=
  if l < r then
    let C := bankCore s h E v d k
    corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l
  else 0
theorem groupValue_eq (s : Shape) (h E v d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    groupValue s h E v d l r k = 6*(∑ t ∈ Ico l r, phaseBlock s h E v d t) := by
  unfold groupValue
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    let C := bankCore s h E v d k
    change corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l = _
    have hs : (∑ t ∈ Ico l r, phaseBlock s h E v d t) =
        ∑ t ∈ Ico l r, (60*diagonalCore C s.J t + outerPart s h E v d t) :=
      sum_congr rfl fun t ht => diagonal_eq s h E v d t k (hk t ht)
    rw [hs, sum_add_distrib, ← mul_sum, outer_sum s h E v d l r k hJ hk, ite_eq_left hl]
    simp only [corePrefix, Core.prefix_eq, diagonalCore]
    rw [sum_Ico_eq_sub _ hl.le]
    ring
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
end P3_7_4
end
section
namespace P3_7_4
open P3 (HighBand)
open P3_7 (Bank Grade   terminal)
end P3_7_4
end
section
namespace P3_7_4
open Finset
open K1_14 (Shape)
open P3 (agreement)
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)
def boundary (s : Shape) (h n i : ℕ) : ℕ :=
  if i = 0 then 0
  else linearEnd ((131071-h)*(s.B+1-i)) (2*h) (s.m*agreement) n
private theorem lt_boundary (s : Shape) (h n i t : ℕ) (hi : 0 < i) (hB : i ≤ s.B+1) :
    t < boundary s h n i ↔ t < n ∧ s.B+1-i < colEnd s h t := by
  have hb : s.B+1-i < s.B+1 := by omega
  simp only [boundary, ite_eq_right (Nat.ne_of_gt hi), colEnd, lt_linearEnd, hb, true_and, add_comm]
private theorem boundary_step (s : Shape) (h n i : ℕ) (hi : i+1 ≤ s.B+1) :
    boundary s h n i ≤ boundary s h n (i+1) := by
  by_cases hz : i = 0
  · simp [hz,boundary]
  by_contra! hn
  let t := boundary s h n (i+1)
  obtain ⟨ht,hk⟩ := (lt_boundary s h n i t (by omega) (by omega)).mp hn
  exact (Nat.lt_irrefl _) ((lt_boundary s h n (i+1) t (by omega) hi).mpr ⟨ht,by omega⟩)
private theorem group_column (s : Shape) (h n i t : ℕ) (hi : i+1 ≤ s.B+1)
    (ht : t ∈ Ico (boundary s h n i) (boundary s h n (i+1))) :
    colEnd s h t = s.B+1-i := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  obtain ⟨htn,hq⟩ := (lt_boundary s h n (i+1) t (by omega) hi).mp hr
  have hu : colEnd s h t ≤ s.B+1-i := by
    by_contra! hh
    by_cases hz : i = 0
    · subst i
      have he : s.B+1 < colEnd s h t := by simpa using hh
      exact (Nat.lt_irrefl _) ((lt_linearEnd _ _ _ _ _).mp he).1
    · exact (not_lt_of_ge hl) ((lt_boundary s h n i t (by omega) (by omega)).mpr ⟨htn,hh⟩)
  omega
private theorem sum_groups (s : Shape) (h n count : ℕ) (hc : count ≤ s.B+1) (f : ℕ → ℤ) :
    (∑ i ∈ range count, ∑ t ∈ Ico (boundary s h n i) (boundary s h n (i+1)), f t) =
      ∑ t ∈ range (boundary s h n count), f t := by
  induction count with
  | zero => simp [boundary]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega : i ≤ s.B+1), sum_range_add_sum_Ico f (boundary_step s h n i hc)]
def runValue (s : Shape) (h E v n i : ℕ) : ℤ :=
  let l := boundary s h n i
  let r := boundary s h n (i+1)
  let k := s.B+1-i
  groupValue s h E v 0 l r k - groupValue s h E v 1 l r k
def runRow (s : Shape) (h E v n i : ℕ) : Row :=
  ⟨true,runValue s h E v n i,runValue s (h+1) E v n i⟩
private theorem run_sum (s : Shape) (h E v n count : ℕ) (hc : count ≤ s.B+1)
    (hJ : s.J < 2*h) (hb : boundary s h n count = n) :
    (∑ i ∈ range count, runValue s h E v n i) =
      6*(∑ t ∈ range n, (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) := by
  conv_rhs => rw [← hb, ← sum_groups s h n count hc, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hc' : i+1 ≤ s.B+1 := Nat.le_trans (mem_range.mp hi) hc
  have hk := fun t ht => group_column s h n i t hc' ht
  rw [runValue, groupValue_eq _ _ _ _ _ _ _ _ hJ hk,
    groupValue_eq _ _ _ _ _ _ _ _ hJ hk, sum_sub_distrib]
  ring
theorem checks_of_runs (s : Shape) (N P h E v n count : ℕ) (left next cost costNext : ℤ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : scan (runRow s h E v n) 0 count = ⟨true,left,next⟩)
    (hl : 6*scaledDebit s N P h = cost) (hr : 6*scaledDebit s N P (h+1) = costNext)
    (hp : cost < left) (hd : left+costNext ≤ next+cost) :
    BlockChecks s N P h E v := by
  have hbase := scan_sum (runRow s h E v n) 0 count false
  have hnext := scan_sum (runRow s h E v n) 0 count true
  rw [hs] at hbase hnext
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, runRow] at hbase hnext
  rw [run_sum s h E v n count hc hJ hb] at hbase
  rw [run_sum s (h+1) E v n count hc (by omega) hbNext] at hnext
  unfold BlockChecks blockSurplus
  rw [hn]
  omega
end P3_7_4
end
section
namespace P3_7_4
open K1_14 (Shape)
open P0_10_5 (Row scan joinRows)
inductive Parts (f : ℕ → Row) (last : ℕ) : ℕ → ℕ → ℤ → ℤ → Prop
  | final {a : ℕ} {gain next : ℤ} :
      scan f a last = ⟨true, gain, next⟩ → Parts f last a last gain next
  | more {a count : ℕ} {gain next restGain restNext : ℤ} :
      scan f a 16 = ⟨true, gain, next⟩ → Parts f last (a+16) count restGain restNext →
      Parts f last a (16+count) (gain+restGain) (next+restNext)
theorem Parts.scan_eq {f : ℕ → Row} {last a count : ℕ} {gain next : ℤ}
    (parts : Parts f last a count gain next) : scan f a count = ⟨true, gain, next⟩ := by
  induction parts with
  | final h => exact h
  | @more a count gain next restGain restNext h _ ih =>
    exact joinRows a 16 count _ _ h ih rfl
theorem certify {s : Shape} {N P h E v n last count : ℕ}
    {gain next cost costNext : ℤ}
    (parts : Parts (runRow s h E v n) last 0 count gain next)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hl : 6*scaledDebit s N P h = cost) (hr : 6*scaledDebit s N P (h+1) = costNext)
    (hp : cost < gain) (hd : gain+costNext ≤ next+cost) :
    BlockChecks s N P h E v :=
  checks_of_runs s N P h E v n count gain next cost costNext
    hn hc hJ hb hbNext parts.scan_eq hl hr hp hd
end P3_7_4
end
section
namespace P3_7_4
open P0_10_5 (Row)
local notation "S" u => (⟨124,173,32,u⟩ : K1_14.Shape)
local notation "N" => 0xc4fd80000
local notation "P" => 22832869
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4
end
section
namespace P3_7_4_1
open P0_10_5 (Row)
open P3_7_4 (BlockChecks  Parts certify )
local notation "S" u => (⟨6600,9172,1952,u⟩ : K1_14.Shape)
local notation "N" => 0x1e372113d00000
local notation "P" => 0xae27f29bc6cc
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "p!" l "," r ";" p => Parts.more (gain := l) (next := r) (Row.eq_of_check rfl) p
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4_1
end
section
namespace P3_7_4_2
open P3_7 ( terminal)
open P0_10_5 (Row)
open P3_7_4 (BlockChecks  Parts certify)
local notation "S" u => (⟨7550,10506,2218,u⟩ : K1_14.Shape)
local notation "N" => 0x2cfea55aa80000
local notation "P" => 0x129e297a45c0c
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "p!" l "," r ";" p => Parts.more (gain := l) (next := r) (Row.eq_of_check rfl) p
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4_2
end
section
namespace P3_7_4_2
open P3_7 ( terminal)
open P0_10_5 (Row)
open P3_7_4 (BlockChecks  Parts certify)
local notation "S" u => (⟨7550,10506,2218,u⟩ : K1_14.Shape)
local notation "N" => 0x2cfea55aa80000
local notation "P" => 0x129e297a45c0c
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "p!" l "," r ";" p => Parts.more (gain := l) (next := r) (Row.eq_of_check rfl) p
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4_2
end
section
namespace P3_7_4_2
open P3_7 ( terminal)
open P0_10_5 (Row)
open P3_7_4 (BlockChecks  Parts certify)
local notation "S" u => (⟨7550,10506,2218,u⟩ : K1_14.Shape)
local notation "N" => 0x2cfea55aa80000
local notation "P" => 0x129e297a45c0c
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "p!" l "," r ";" p => Parts.more (gain := l) (next := r) (Row.eq_of_check rfl) p
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4_2
end
section
namespace P3_7_4_2
open P3_7 ( terminal)
open P0_10_5 (Row)
open P3_7_4 (BlockChecks  Parts certify)
local notation "S" u => (⟨7550,10506,2218,u⟩ : K1_14.Shape)
local notation "N" => 0x2cfea55aa80000
local notation "P" => 0x129e297a45c0c
local notation "z!" l "," r => Parts.final (gain := l) (next := r) (Row.eq_of_check rfl)
local notation "p!" l "," r ";" p => Parts.more (gain := l) (next := r) (Row.eq_of_check rfl) p
local notation "r!" nn "," d ";" l "," r ";" p => certify
  (n := nn) (last := d) (cost := l) (costNext := r)
  p rfl (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
end P3_7_4_2
end

end ZMerged_GoldBranch7N4

section ZMerged_HighCore82258Pairs
set_option Elab.async false

-- merged module UpperBranch2
section Merged_UpperBranch2
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_7_2
noncomputable section
open K1_14 (Shape Jet Seeds Equation FX Banks triangle shapeSum)
open K1_14_3 (RowCaps LeadingFilter)
open Polynomial Finset
open K1_14_2_1_2 (seed_finrank)
def eligible (h N W q j : ℕ) : Prop :=
  q * (131071 - h) ≤ W + j ∧ N ≤ W + 2 * h * j
private instance (h N W q j : ℕ) : Decidable (eligible h N W q j) := by
  unfold eligible
  infer_instance
private theorem cutoff_interval_card (N j t d : ℕ) (hj : j ≤ t) :
    (∑ W ∈ range N, if t ≤ W+j ∧ W+d < N then 1 else 0) = N+j-t-d := by
  rw [← card_filter]
  have hr : (range N).filter (fun W => t ≤ W+j ∧ W+d < N) =
      Ico (t-j) (N-d) := by
    ext W
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hr, Nat.card_Ico]
  omega
private theorem position_sum (h N q j : ℕ) (hj : j ≤ q * (131071-h)) :
    (∑ W ∈ range N, if eligible h N W q j then 1 else 0) +
      (N+j-q*(131071-h)-2*h*j) = N+j-q*(131071-h) := by
  let t := q * (131071-h)
  let d := 2*h*j
  change (∑ W ∈ range N, if eligible h N W q j then 1 else 0) +
    (N+j-t-d) = N+j-t
  rw [← cutoff_interval_card N j t d hj, ← sum_add_distrib]
  have hraw := cutoff_interval_card N j t 0 hj
  rw [Nat.sub_zero] at hraw
  rw [← hraw]
  apply sum_congr rfl
  intro W hW
  have hw := mem_range.mp hW
  by_cases ht : t ≤ W+j
  · by_cases hd : W+d < N
    · have he : ¬ eligible h N W q j := fun he => (Nat.not_le_of_lt hd) he.2
      simp [he, ht, hd, hw]
    · have he : eligible h N W q j := ⟨ht, Nat.le_of_not_gt hd⟩
      simp [he, ht, hd, hw]
  · have he : ¬ eligible h N W q j := fun he => ht he.1
    simp [he, ht]
theorem cutoff_total (s : Shape) (h N : ℕ) (hk : 1 ≤ 131071-h) :
    (∑ W ∈ range N, shapeSum s (fun q j => if eligible h N W q j then 1 else 0)) +
      shapeSum s (fun q j => N+j-q*(131071-h)-2*h*j) =
      shapeSum s (fun q j => N+j-q*(131071-h)) := by
  have hswap :
      (∑ W ∈ range N, shapeSum s (fun q j => if eligible h N W q j then 1 else 0)) =
      shapeSum s (fun q j => ∑ W ∈ range N, if eligible h N W q j then 1 else 0) := by
    unfold shapeSum
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  rw [hswap]
  simp only [shapeSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hjq : j ≤ q := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
  have hq : q ≤ q*(131071-h) := by simpa using Nat.mul_le_mul_left q hk
  exact position_sum h N q j (hjq.trans hq)
end
end P1_7_2
end

end Merged_UpperBranch2

-- merged module FrontBranch4
section Merged_FrontBranch4
set_option Elab.async false
set_option autoImplicit true
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace P1_4
open P1 Finset
open K1_11 (V J)
open P0_7 (countRow gradeRow count grade contactRow V_affine rational_fee)
theorem dims_5_16_10 : count 5 16 10 = 2982 ∧ grade 5 16 10 = 9324 := by
  constructor
  · have r0 : countRow 5 16 10 0 = 867 := by decide
    have r1 : countRow 5 16 10 1 = 720 := by decide
    have r2 : countRow 5 16 10 2 = 570 := by decide
    have r3 : countRow 5 16 10 3 = 420 := by decide
    have r4 : countRow 5 16 10 4 = 273 := by decide
    have r5 : countRow 5 16 10 5 = 132 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 16 10 i) = 9324
    have r0 : gradeRow 5 16 10 0 = 1870 := by decide
    have r1 : gradeRow 5 16 10 1 = 2000 := by decide
    have r2 : gradeRow 5 16 10 2 = 1920 := by decide
    have r3 : gradeRow 5 16 10 3 = 1652 := by decide
    have r4 : gradeRow 5 16 10 4 = 1222 := by decide
    have r5 : gradeRow 5 16 10 5 = 660 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_15_8 : count 4 15 8 = 1675 ∧ grade 4 15 8 = 4189 := by
  constructor
  · have r0 : countRow 4 15 8 0 = 560 := by decide
    have r1 : countRow 4 15 8 1 = 450 := by decide
    have r2 : countRow 4 15 8 2 = 336 := by decide
    have r3 : countRow 4 15 8 3 = 221 := by decide
    have r4 : countRow 4 15 8 4 = 108 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 15 8 i) = 4189
    have r0 : gradeRow 4 15 8 0 = 960 := by decide
    have r1 : gradeRow 4 15 8 1 = 1050 := by decide
    have r2 : gradeRow 4 15 8 2 = 980 := by decide
    have r3 : gradeRow 4 15 8 3 = 767 := by decide
    have r4 : gradeRow 4 15 8 4 = 432 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_16_10 : J 4 16 10 = 3326 := by
  change (∑ i ∈ range 4, contactRow 4 16 10 i) = 3326
  have r0 : contactRow 4 16 10 0 = 1700 := by decide
  have r1 : contactRow 4 16 10 1 = 992 := by decide
  have r2 : contactRow 4 16 10 2 = 480 := by decide
  have r3 : contactRow 4 16 10 3 = 154 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_15_8 : J 3 15 8 = 1316 := by
  change (∑ i ∈ range 3, contactRow 3 15 8 i) = 1316
  have r0 : contactRow 3 15 8 0 = 800 := by decide
  have r1 : contactRow 3 15 8 1 = 390 := by decide
  have r2 : contactRow 3 15 8 2 = 126 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_8_7 : count 5 8 7 = 952 ∧ grade 5 8 7 = 2814 := by
  constructor
  · have r0 : countRow 5 8 7 0 = 297 := by decide
    have r1 : countRow 5 8 7 1 = 240 := by decide
    have r2 : countRow 5 8 7 2 = 182 := by decide
    have r3 : countRow 5 8 7 3 = 126 := by decide
    have r4 : countRow 5 8 7 4 = 75 := by decide
    have r5 : countRow 5 8 7 5 = 32 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 8 7 i) = 2814
    have r0 : gradeRow 5 8 7 0 = 585 := by decide
    have r1 : gradeRow 5 8 7 1 = 640 := by decide
    have r2 : gradeRow 5 8 7 2 = 602 := by decide
    have r3 : gradeRow 5 8 7 3 = 492 := by decide
    have r4 : gradeRow 5 8 7 4 = 335 := by decide
    have r5 : gradeRow 5 8 7 5 = 160 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_7_4 : count 4 7 4 = 355 ∧ grade 4 7 4 = 809 := by
  constructor
  · have r0 : countRow 4 7 4 0 = 120 := by decide
    have r1 : countRow 4 7 4 1 = 98 := by decide
    have r2 : countRow 4 7 4 2 = 72 := by decide
    have r3 : countRow 4 7 4 3 = 45 := by decide
    have r4 : countRow 4 7 4 4 = 20 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 7 4 i) = 809
    have r0 : gradeRow 4 7 4 0 = 160 := by decide
    have r1 : gradeRow 4 7 4 1 = 210 := by decide
    have r2 : gradeRow 4 7 4 2 = 204 := by decide
    have r3 : gradeRow 4 7 4 3 = 155 := by decide
    have r4 : gradeRow 4 7 4 4 = 80 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_8_7 : J 4 8 7 = 1191 := by
  change (∑ i ∈ range 4, contactRow 4 8 7 i) = 1191
  have r0 : contactRow 4 8 7 0 = 630 := by decide
  have r1 : contactRow 4 8 7 1 = 352 := by decide
  have r2 : contactRow 4 8 7 2 = 161 := by decide
  have r3 : contactRow 4 8 7 3 = 48 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_7_4 : J 3 7 4 = 336 := by
  change (∑ i ∈ range 3, contactRow 3 7 4 i) = 336
  have r0 : contactRow 3 7 4 0 = 208 := by decide
  have r1 : contactRow 3 7 4 1 = 98 := by decide
  have r2 : contactRow 3 7 4 2 = 30 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_10_16 : count 5 10 16 = 2982 ∧ grade 5 10 16 = 9324 := by
  constructor
  · have r0 : countRow 5 10 16 0 = 957 := by decide
    have r1 : countRow 5 10 16 1 = 750 := by decide
    have r2 : countRow 5 10 16 2 = 558 := by decide
    have r3 : countRow 5 10 16 3 = 384 := by decide
    have r4 : countRow 5 10 16 4 = 231 := by decide
    have r5 : countRow 5 10 16 5 = 102 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 10 16 i) = 9324
    have r0 : gradeRow 5 10 16 0 = 2200 := by decide
    have r1 : gradeRow 5 10 16 1 = 2150 := by decide
    have r2 : gradeRow 5 10 16 2 = 1908 := by decide
    have r3 : gradeRow 5 10 16 3 = 1520 := by decide
    have r4 : gradeRow 5 10 16 4 = 1036 := by decide
    have r5 : gradeRow 5 10 16 5 = 510 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_8_15 : count 4 8 15 = 1675 ∧ grade 4 8 15 = 4189 := by
  constructor
  · have r0 : countRow 4 8 15 0 = 630 := by decide
    have r1 : countRow 4 8 15 1 = 464 := by decide
    have r2 : countRow 4 8 15 2 = 315 := by decide
    have r3 : countRow 4 8 15 3 = 186 := by decide
    have r4 : countRow 4 8 15 4 = 80 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 8 15 i) = 4189
    have r0 : gradeRow 4 8 15 0 = 1170 := by decide
    have r1 : gradeRow 4 8 15 1 = 1120 := by decide
    have r2 : gradeRow 4 8 15 2 = 931 := by decide
    have r3 : gradeRow 4 8 15 3 = 648 := by decide
    have r4 : gradeRow 4 8 15 4 = 320 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_10_16 : J 4 10 16 = 3326 := by
  change (∑ i ∈ range 4, contactRow 4 10 16 i) = 3326
  have r0 : contactRow 4 10 16 0 = 1760 := by decide
  have r1 : contactRow 4 10 16 1 = 980 := by decide
  have r2 : contactRow 4 10 16 2 = 450 := by decide
  have r3 : contactRow 4 10 16 3 = 136 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_8_15 : J 3 8 15 = 1316 := by
  change (∑ i ∈ range 3, contactRow 3 8 15 i) = 1316
  have r0 : contactRow 3 8 15 0 = 828 := by decide
  have r1 : contactRow 3 8 15 1 = 376 := by decide
  have r2 : contactRow 3 8 15 2 = 112 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_11_10 : count 5 11 10 = 2002 ∧ grade 5 11 10 = 6174 := by
  constructor
  · have r0 : countRow 5 11 10 0 = 612 := by decide
    have r1 : countRow 5 11 10 1 = 495 := by decide
    have r2 : countRow 5 11 10 2 = 380 := by decide
    have r3 : countRow 5 11 10 3 = 270 := by decide
    have r4 : countRow 5 11 10 4 = 168 := by decide
    have r5 : countRow 5 11 10 5 = 77 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 11 10 i) = 6174
    have r0 : gradeRow 5 11 10 0 = 1320 := by decide
    have r1 : gradeRow 5 11 10 1 = 1375 := by decide
    have r2 : gradeRow 5 11 10 2 = 1280 := by decide
    have r3 : gradeRow 5 11 10 3 = 1062 := by decide
    have r4 : gradeRow 5 11 10 4 = 752 := by decide
    have r5 : gradeRow 5 11 10 5 = 385 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_9_8 : count 4 9 8 = 985 ∧ grade 4 9 8 = 2419 := by
  constructor
  · have r0 : countRow 4 9 8 0 = 350 := by decide
    have r1 : countRow 4 9 8 1 = 270 := by decide
    have r2 : countRow 4 9 8 2 = 192 := by decide
    have r3 : countRow 4 9 8 3 = 119 := by decide
    have r4 : countRow 4 9 8 4 = 54 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 9 8 i) = 2419
    have r0 : gradeRow 4 9 8 0 = 600 := by decide
    have r1 : gradeRow 4 9 8 1 = 630 := by decide
    have r2 : gradeRow 4 9 8 2 = 560 := by decide
    have r3 : gradeRow 4 9 8 3 = 413 := by decide
    have r4 : gradeRow 4 9 8 4 = 216 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_11_10 : J 4 11 10 = 2301 := by
  change (∑ i ∈ range 4, contactRow 4 11 10 i) = 2301
  have r0 : contactRow 4 11 10 0 = 1200 := by decide
  have r1 : contactRow 4 11 10 1 = 682 := by decide
  have r2 : contactRow 4 11 10 2 = 320 := by decide
  have r3 : contactRow 4 11 10 3 = 99 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_9_8 : J 3 9 8 = 806 := by
  change (∑ i ∈ range 3, contactRow 3 9 8 i) = 806
  have r0 : contactRow 3 9 8 0 = 500 := by decide
  have r1 : contactRow 3 9 8 1 = 234 := by decide
  have r2 : contactRow 3 9 8 2 = 72 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_8_6 : count 5 8 6 = 798 ∧ grade 5 8 6 = 2324 := by
  constructor
  · have r0 : countRow 5 8 6 0 = 243 := by decide
    have r1 : countRow 5 8 6 1 = 200 := by decide
    have r2 : countRow 5 8 6 2 = 154 := by decide
    have r3 : countRow 5 8 6 3 = 108 := by decide
    have r4 : countRow 5 8 6 4 = 65 := by decide
    have r5 : countRow 5 8 6 5 = 28 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 8 6 i) = 2324
    have r0 : gradeRow 5 8 6 0 = 450 := by decide
    have r1 : gradeRow 5 8 6 1 = 520 := by decide
    have r2 : gradeRow 5 8 6 2 = 504 := by decide
    have r3 : gradeRow 5 8 6 3 = 420 := by decide
    have r4 : gradeRow 5 8 6 4 = 290 := by decide
    have r5 : gradeRow 5 8 6 5 = 140 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_6_3 : count 4 6 3 = 215 ∧ grade 4 6 3 = 459 := by
  constructor
  · have r0 : countRow 4 6 3 0 = 70 := by decide
    have r1 : countRow 4 6 3 1 = 60 := by decide
    have r2 : countRow 4 6 3 2 = 45 := by decide
    have r3 : countRow 4 6 3 3 = 28 := by decide
    have r4 : countRow 4 6 3 4 = 12 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 6 3 i) = 459
    have r0 : gradeRow 4 6 3 0 = 70 := by decide
    have r1 : gradeRow 4 6 3 1 = 120 := by decide
    have r2 : gradeRow 4 6 3 2 = 125 := by decide
    have r3 : gradeRow 4 6 3 3 = 96 := by decide
    have r4 : gradeRow 4 6 3 4 = 48 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_8_6 : J 4 8 6 = 1026 := by
  change (∑ i ∈ range 4, contactRow 4 8 6 i) = 1026
  have r0 : contactRow 4 8 6 0 = 540 := by decide
  have r1 : contactRow 4 8 6 1 = 304 := by decide
  have r2 : contactRow 4 8 6 2 = 140 := by decide
  have r3 : contactRow 4 8 6 3 = 42 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_6_3 : J 3 6 3 = 226 := by
  change (∑ i ∈ range 3, contactRow 3 6 3 i) = 226
  have r0 : contactRow 3 6 3 0 = 140 := by decide
  have r1 : contactRow 3 6 3 1 = 66 := by decide
  have r2 : contactRow 3 6 3 2 = 20 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_7_8 : count 5 7 8 = 952 ∧ grade 5 7 8 = 2814 := by
  constructor
  · have r0 : countRow 5 7 8 0 = 312 := by decide
    have r1 : countRow 5 7 8 1 = 245 := by decide
    have r2 : countRow 5 7 8 2 = 180 := by decide
    have r3 : countRow 5 7 8 3 = 120 := by decide
    have r4 : countRow 5 7 8 4 = 68 := by decide
    have r5 : countRow 5 7 8 5 = 27 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 7 8 i) = 2814
    have r0 : gradeRow 5 7 8 0 = 640 := by decide
    have r1 : gradeRow 5 7 8 1 = 665 := by decide
    have r2 : gradeRow 5 7 8 2 = 600 := by decide
    have r3 : gradeRow 5 7 8 3 = 470 := by decide
    have r4 : gradeRow 5 7 8 4 = 304 := by decide
    have r5 : gradeRow 5 7 8 5 = 135 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_4_7 : count 4 4 7 = 355 ∧ grade 4 4 7 = 809 := by
  constructor
  · have r0 : countRow 4 4 7 0 = 150 := by decide
    have r1 : countRow 4 4 7 1 = 104 := by decide
    have r2 : countRow 4 4 7 2 = 63 := by decide
    have r3 : countRow 4 4 7 3 = 30 := by decide
    have r4 : countRow 4 4 7 4 = 8 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 4 7 i) = 809
    have r0 : gradeRow 4 4 7 0 = 250 := by decide
    have r1 : gradeRow 4 4 7 1 = 240 := by decide
    have r2 : gradeRow 4 4 7 2 = 183 := by decide
    have r3 : gradeRow 4 4 7 3 = 104 := by decide
    have r4 : gradeRow 4 4 7 4 = 32 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_7_8 : J 4 7 8 = 1191 := by
  change (∑ i ∈ range 4, contactRow 4 7 8 i) = 1191
  have r0 : contactRow 4 7 8 0 = 640 := by decide
  have r1 : contactRow 4 7 8 1 = 350 := by decide
  have r2 : contactRow 4 7 8 2 = 156 := by decide
  have r3 : contactRow 4 7 8 3 = 45 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_4_7 : J 3 4 7 = 336 := by
  change (∑ i ∈ range 3, contactRow 3 4 7 i) = 336
  have r0 : contactRow 3 4 7 0 = 220 := by decide
  have r1 : contactRow 3 4 7 1 = 92 := by decide
  have r2 : contactRow 3 4 7 2 = 24 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_5_6_8 : count 5 6 8 = 798 ∧ grade 5 6 8 = 2324 := by
  constructor
  · have r0 : countRow 5 6 8 0 = 273 := by decide
    have r1 : countRow 5 6 8 1 = 210 := by decide
    have r2 : countRow 5 6 8 2 = 150 := by decide
    have r3 : countRow 5 6 8 3 = 96 := by decide
    have r4 : countRow 5 6 8 4 = 51 := by decide
    have r5 : countRow 5 6 8 5 = 18 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 6 8 i) = 2324
    have r0 : gradeRow 5 6 8 0 = 560 := by decide
    have r1 : gradeRow 5 6 8 1 = 570 := by decide
    have r2 : gradeRow 5 6 8 2 = 500 := by decide
    have r3 : gradeRow 5 6 8 3 = 376 := by decide
    have r4 : gradeRow 5 6 8 4 = 228 := by decide
    have r5 : gradeRow 5 6 8 5 = 90 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem dims_4_3_6 : count 4 3 6 = 215 ∧ grade 4 3 6 = 459 := by
  constructor
  · have r0 : countRow 4 3 6 0 = 100 := by decide
    have r1 : countRow 4 3 6 1 = 66 := by decide
    have r2 : countRow 4 3 6 2 = 36 := by decide
    have r3 : countRow 4 3 6 3 = 13 := by decide
    have r4 : countRow 4 3 6 4 = 0 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 3 6 i) = 459
    have r0 : gradeRow 4 3 6 0 = 160 := by decide
    have r1 : gradeRow 4 3 6 1 = 150 := by decide
    have r2 : gradeRow 4 3 6 2 = 104 := by decide
    have r3 : gradeRow 4 3 6 3 = 45 := by decide
    have r4 : gradeRow 4 3 6 4 = 0 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_4_6_8 : J 4 6 8 = 1026 := by
  change (∑ i ∈ range 4, contactRow 4 6 8 i) = 1026
  have r0 : contactRow 4 6 8 0 = 560 := by decide
  have r1 : contactRow 4 6 8 1 = 300 := by decide
  have r2 : contactRow 4 6 8 2 = 130 := by decide
  have r3 : contactRow 4 6 8 3 = 36 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem jets_3_3_6 : J 3 3 6 = 226 := by
  change (∑ i ∈ range 3, contactRow 3 3 6 i) = 226
  have r0 : contactRow 3 3 6 0 = 152 := by decide
  have r1 : contactRow 3 3 6 1 = 60 := by decide
  have r2 : contactRow 3 3 6 2 = 14 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_4_3_5 : count 4 3 5 = 175 ∧ grade 4 3 5 = 364 := by
  constructor
  · have r0 : countRow 4 3 5 0 = 80 := by decide
    have r1 : countRow 4 3 5 1 = 54 := by decide
    have r2 : countRow 4 3 5 2 = 30 := by decide
    have r3 : countRow 4 3 5 3 = 11 := by decide
    have r4 : countRow 4 3 5 4 = 0 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 3 5 i) = 364
    have r0 : gradeRow 4 3 5 0 = 120 := by decide
    have r1 : gradeRow 4 3 5 1 = 120 := by decide
    have r2 : gradeRow 4 3 5 2 = 86 := by decide
    have r3 : gradeRow 4 3 5 3 = 38 := by decide
    have r4 : gradeRow 4 3 5 4 = 0 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_3_3_5 : J 3 3 5 = 191 := by
  change (∑ i ∈ range 3, contactRow 3 3 5 i) = 191
  have r0 : contactRow 3 3 5 0 = 128 := by decide
  have r1 : contactRow 3 3 5 1 = 51 := by decide
  have r2 : contactRow 3 3 5 2 = 12 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
end P1_4
end

end Merged_FrontBranch4

-- merged module SilverBase
section Merged_SilverBase
set_option Elab.async false
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P2
noncomputable section
open Polynomial Matrix CoreDefinitions Code FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators NNReal
export P0 (K I Words node p blockLength k Frac Bivar TypeAtMostOne coefficientBlocks
  extendSeed IsCommonGCD atSlope seed liftX twist amplitudeDegree sixNorm columnRank
  threeU threeV sameDirection relationOn)
abbrev Rung := P1.Rung
abbrev target : Rung := ⟨179935,336731609,1073741824,2365,0x3a5b3ea2263e00a,8352383558747982⟩
abbrev agreement := target.agreement
abbrev radiusNumerator := target.numerator
abbrev radiusDenominator := target.denominator
abbrev t : ℕ := blockLength - agreement
abbrev L : ℕ := agreement - k
abbrev heightCap : ℕ := t + 1 - L - 2
def queryRadius : ℝ≥0 := claimedRadius radiusNumerator radiusDenominator
def radius : ℝ := queryRadius
def BadFamily (u : Words) (Γ : Finset K) : Prop :=
  ∀ γ ∈ Γ, IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius
abbrev BadMarkAt := P1.BadMarkAt
abbrev BadMark := BadMarkAt agreement
def ordinary (u : Words) := hankel node (u 0) (u 1) L t
def twoBlock (u : Words) := stacked p node (u 0) (u 1) L t
def stackRank (u : Words) := GenericLayer.genericRank (twoBlock u)
def nullity (u : Words) := GenericLayer.genericNullity (twoBlock u)
def Normal (u : Words) (γ : K) : Prop :=
  ((twoBlock u).map (evalRingHom γ)).rank = stackRank u
structure TwoActive (u : Words) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a ≤ b
  active : b ≤ t
  inactive : t < c
  top : c ≤ k
  degreeSum : a + b + c = 2 * k + 2
  nullitySum : nullity u + a + b = 2 * (t + 1)
  level : Strata.HasLevelHilbertFunction
    (fun s j => algebraMap (Polynomial K) Frac (Principal.parameterSyndromes p node (u 0) (u 1) s j))
    k a b c
def TwoActive.height {u : Words} (T : TwoActive u) := (k + 1) - T.c
abbrev Relation {u : Words} (T : TwoActive u) :=
  Strata.PolynomialRelationCertificate p node (u 0) (u 1) k T.height
def leftU {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (0, j))
def leftV {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (1, j))
def fixedNodes {u : Words} {T : TwoActive u} (R : Relation T) : Finset I := by
  classical
  exact Finset.univ.filter fun i =>
    (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0
structure Reduction (u : Words) (T : TwoActive u) (R : Relation T) where
  U : Bivar
  V : Bivar
  output : Bivar
  height : ℕ
  height_eq : height + (fixedNodes R).card = T.height
  max_degree : max U.natDegree V.natDegree = height
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  coprime : IsCoprime (extendSeed U) (extendSeed V)
  U_factor : leftU R = liftX (locator node (fixedNodes R)) * U
  V_factor : leftV R = liftX (locator node (fixedNodes R)) * V
  output_factor : R.output = liftX (locator node (fixedNodes R)) * output
  output_degree : output.degree < (k + height : ℕ)
  deleted_error : ∀ γ, Normal u γ → ∀ M : BadMark u γ, ∀ i ∈ fixedNodes R,
    M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
structure RankThree (u : Words) (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) where
  rank_eq : columnRank D.U D.V = 3
  α : Fin 2 → (Polynomial K)
  β : Fin 2 → (Polynomial K)
  a : (Polynomial K)
  b : (Polynomial K)
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  α_primitive : IsCoprime (α 0) (α 1)
  β_primitive : IsCoprime (β 0) (β 1)
  first_degree : a.natDegree + amplitudeDegree (β 0) (β 1) ≤ D.height
  second_degree : b.natDegree + amplitudeDegree (α 0) (α 1) ≤ D.height
  same_direction : sameDirection D.U D.V (threeU a β) (threeV b α)
  output : Bivar
  output_degree : output.degree < (k + D.height : ℕ)
  nodes : relationOn u (fixedNodes R) (threeU a β) (threeV b α) output
abbrev ModelAt := P1.ModelAt
abbrev FamilyAt := @P1.FamilyAt
abbrev ModelAt.overhead := @P1.ModelAt.overhead
abbrev ModelAt.label := @P1.ModelAt.label
abbrev AnchorModel := ModelAt heightCap
abbrev AnchoredFamily {u deleted} (M : AnchorModel u deleted) := FamilyAt agreement M
abbrev AnchorModel.overhead {u deleted} (M : AnchorModel u deleted) := ModelAt.overhead M
abbrev AnchorModel.label {u deleted} (M : AnchorModel u deleted) := ModelAt.label M
abbrev HighRow := P1.HighRow
inductive HighBand where
  | h2366
  | h2380
  | h2400
  | h2420
  | h2440
  | h2450
  | h2460
  | h2480
  | h2500
  | h2520
  | h2530
  | h2540
  | h2550
  | h2560
  | h2570
  | h2585
  | h2590
  | h2600
  | h2601
  | h2611
  | h2621
  | h2640
  | h2670
  | h2700
  | h2750
  | h2800
  | h2900
  | h2950
  | h2980
  | h3000
  | h3050
  | h3100
  | h3200
  | h3400
  | h3555
  | h4000
  | h4800
  | h7745
  | h8000
  | h14500
  | h21448
  | h24000
  | h28300
  | h32411
def HighBand.row : HighBand → HighRow
  | .h2366 => ⟨2366,2379,93115474939138867,0x2527a38f00982c1⟩
  | .h2380 => ⟨2380,2399,86963514617499853,0x1fccf32e289515b⟩
  | .h2400 => ⟨2400,2419,80141144427743360,0x1cdd60170fdc3a5⟩
  | .h2420 => ⟨2420,2439,75622379684181559,0x1ba53a4844c18cf⟩
  | .h2440 => ⟨2440,2449,0xec6c9a01c501b4,0x16f8c08dfd144a0⟩
  | .h2450 => ⟨2450,2459,0xdf784c422b4446,95031637448831224⟩
  | .h2460 => ⟨2460,2479,0xd400aa56489568,87684038095193899⟩
  | .h2480 => ⟨2480,2499,0xc06b218c0e0594,73878593397754386⟩
  | .h2500 => ⟨2500,2519,0xae37b01afebac5,0xe7a9e01bb2e1cb⟩
  | .h2520 => ⟨2520,2529,0x97db23e85cf884,0xc76b58e77616e5⟩
  | .h2530 => ⟨2530,2539,0x8f4bd87e5f1747,0xba123f2a591e67⟩
  | .h2540 => ⟨2540,2549,0x87eccc7b933ab2,0xab638004c86172⟩
  | .h2550 => ⟨2550,2559,0x815ca68fc615d8,0xa0c4961e9227e7⟩
  | .h2560 => ⟨2560,2569,0x7b35caa13aa40d,0x94e4eee879f5fb⟩
  | .h2570 => ⟨2570,2584,0x75e6d9cedc8b78,0x8b925e6d61c3ef⟩
  | .h2585 => ⟨2585,2589,0x6e3d4eba25800e,0x7f9bedcfbffab2⟩
  | .h2590 => ⟨2590,2599,0x6beedc13cf3fce,0x7b4364c3ac8d1e⟩
  | .h2600 => ⟨2600,2600,0x67e2d7a116990b,0x742f5f37049655⟩
  | .h2601 => ⟨2601,2610,0x5e7d279c5cee1e,0x7864caf748b232⟩
  | .h2611 => ⟨2611,2620,0x5abc7f01347485,0x716683048d043d⟩
  | .h2621 => ⟨2621,2639,0x576c6e6f8f6fa7,0x6a9e19368e944e⟩
  | .h2640 => ⟨2640,2669,0x5249d9435f23f6,0x5eefb661488c92⟩
  | .h2670 => ⟨2670,2699,0x49f59157b93a46,0x4f9b17715a306e⟩
  | .h2700 => ⟨2700,2749,0x437a3712c2d445,0x442f4f0de3f4c6⟩
  | .h2750 => ⟨2750,2799,0x3b336d17c1cb32,0x35272981f520f4⟩
  | .h2800 => ⟨2800,2899,0x375dab361799d4,0x284ddeae93503a⟩
  | .h2900 => ⟨2900,2949,0x2b6b6c50e8eb3d,7539989889497143⟩
  | .h2950 => ⟨2950,2979,8777438934015614,6750022438537705⟩
  | .h2980 => ⟨2980,2999,8232174646093835,6265299422480654⟩
  | .h3000 => ⟨3000,3049,7920769328756114,5914027083230035⟩
  | .h3050 => ⟨3050,3099,7233131619602069,5133838392304890⟩
  | .h3100 => ⟨3100,3199,5780812131934959,4711544557140173⟩
  | .h3200 => ⟨3200,3399,4609990374200773,0xd4775ea2351fc⟩
  | .h3400 => ⟨3400,3554,0xc2cb28591a32b,0x91b1a34f0449e⟩
  | .h3555 => ⟨3555,3999,0x7bd73fd4c6710,0x7cc99261b72f8⟩
  | .h4000 => ⟨4000,4799,0x3c1dcb06bed3a,0x4e1e3a877504e⟩
  | .h4800 => ⟨4800,7744,456991479392525,705676274027289⟩
  | .h7745 => ⟨7745,7999,723244967547378,471048191238102⟩
  | .h8000 => ⟨8000,14499,651486155753195,425841080879578⟩
  | .h14500 => ⟨14500,21447,47471425797023,0x97983d103a57⟩
  | .h21448 => ⟨21448,23999,21281850144313,78255348716729⟩
  | .h24000 => ⟨24000,28299,19998784942889,63464881996079⟩
  | .h28300 => ⟨28300,32410,18715989025685,51455234429739⟩
  | .h32411 => ⟨32411,33345,3323301173093,58347874659230⟩
end
end P2
end
section
set_option autoImplicit false
namespace P2_4
noncomputable section
open P2 MvPolynomial
def WedgeBounds (h : ℕ) (U V : MvPolynomial (Fin 5) K) : Prop :=
  (L - h) * U.degreeOf 3 ≤ h ∧ (L - h) * U.degreeOf 4 ≤ L ∧
    (L - h) * V.degreeOf 3 ≤ L ∧ (L - h) * V.degreeOf 4 ≤ h
structure IndependentLift {u : Words} {T : TwoActive u} (R : Relation T) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  heights : U.degreeOf 0 ≤ T.height ∧ V.degreeOf 0 ≤ T.height
  bounds : WedgeBounds T.height U V
  primitive : ∀ q : MvPolynomial (Fin 2) K,
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ U →
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ V → IsUnit q
  content : Polynomial K
  content_ne : content ≠ 0
  graphU : K1_11_2.graph p U = Polynomial.C content * leftU R
  graphV : K1_11_2.graph p V = Polynomial.C content * leftV R
structure ReducedPair {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (A : IndependentLift R) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  U_dvd : U ∣ A.U
  V_dvd : V ∣ A.V
  relPrime : IsRelPrime U V
  height : max (U.degreeOf 0) (V.degreeOf 0) = D.height
  graphU : K1_11_2.graph p U = Polynomial.C A.content * D.U
  graphV : K1_11_2.graph p V = Polynomial.C A.content * D.V
abbrev Puncture := K1_11.Puncture
open K1_11 (sourceWeights scalarWeightY scalarWeightYS scalarWeightT
  contactLift contactWeight contactShift polynomialView scalarImages)
structure Marks (u : Words) (deleted : Finset I) (Γ : Finset K) where
  mark : ∀ γ ∈ Γ, BadMark u γ
  survives : ∀ γ (hγ : γ ∈ Γ) i, i ∈ (mark γ hγ).support → i ∉ deleted
inductive Bank
  | w22 | w22Swapped | w12 | w21 | w13 | w23 | w31 | w32 | w33 | w33Swapped
def Bank.dS : Bank → ℕ
  | .w22 | .w22Swapped | .w21 | .w23 => 2
  | .w12 | .w13 => 1
  | .w31 | .w32 | .w33 | .w33Swapped => 3
def Bank.dT : Bank → ℕ
  | .w22 | .w22Swapped | .w12 | .w32 => 2
  | .w21 | .w31 => 1
  | .w13 | .w23 | .w33 | .w33Swapped => 3
def Bank.s : Bank → ℕ
  | .w12 => 16
  | .w13 => 8
  | .w21 => 10
  | .w22 => 11
  | .w22Swapped => 10
  | .w23 => 8
  | .w31 => 7
  | .w32 => 6
  | .w33 => 6
  | .w33Swapped => 8
def Bank.t : Bank → ℕ
  | .w12 => 10
  | .w13 => 7
  | .w21 => 16
  | .w22 => 10
  | .w22Swapped => 11
  | .w23 => 6
  | .w31 => 8
  | .w32 => 8
  | .w33 => 8
  | .w33Swapped => 6
def Bank.a (b : Bank) : ℕ := b.s + 5 * b.dS
def Bank.b (b : Bank) : ℕ := b.t + 5 * (b.dT - 1)
def Bank.E (b : Bank) : ℕ := b.a + b.b
def Bank.M (b : Bank) : ℕ := (2 * 131071 - 1) * (b.E - 1) + 1
def Bank.zeroFee (b : Bank) : ℕ := b.a + p * b.b
abbrev nodeCut := K1_11.nodeCut
def Bank.relationBounds (b : Bank) (H : ℕ) : Fin 4 → ℕ := ![131071 + H, 1, b.dS, b.dT]
structure ContactInput (u : Words) {deleted : Finset I} (P : Puncture deleted)
    (b : Bank) (H : ℕ) where
  L : MvPolynomial (Fin 5) K
  L_ne : L ≠ 0
  degrees : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = b.relationBounds H j
  order_one : ∀ i : Fin P.N,
    (contactLift contactWeight
      (contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
        (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) L)).natTrailingDegree = 1
  numerator : MvPolynomial (Fin 4) K
  denominator : MvPolynomial (Fin 4) K
  denominator_ne : denominator ≠ 0
  linear : polynomialView L =
    Polynomial.C denominator * Polynomial.X - Polynomial.C numerator
  primitive : (Polynomial.C denominator * Polynomial.X - Polynomial.C numerator).IsPrimitive
  numerator_Y : numerator.weightedTotalDegree scalarWeightY ≤ 1
  denominator_Y : denominator.weightedTotalDegree scalarWeightY ≤ 0
  numerator_S : numerator.weightedTotalDegree scalarWeightYS ≤ b.dS
  denominator_S : denominator.weightedTotalDegree scalarWeightYS ≤ b.dS
  numerator_T : numerator.weightedTotalDegree scalarWeightT ≤ b.dT
  denominator_T : denominator.weightedTotalDegree scalarWeightT ≤ b.dT - 1
abbrev scalarWeightTotal := K1_11.scalarWeightTotal
structure Annihilator {u : Words} {deleted : Finset I} {Γ : Finset K}
    (F : Marks u deleted Γ) (b : Bank) where
  Q : MvPolynomial (Fin 4) K
  nonzero : Q ≠ 0
  degreeY : Q.weightedTotalDegree scalarWeightY ≤ 5
  degreeS : Q.weightedTotalDegree scalarWeightYS ≤ b.a
  degreeT : Q.weightedTotalDegree scalarWeightT ≤ b.b
  degreeTotal : Q.weightedTotalDegree scalarWeightTotal ≤ b.E
  vanishes : ∀ γ (hγ : γ ∈ Γ),
    aeval (scalarImages (F.mark γ hγ).decoder γ (γ ^ p)) Q = 0
structure TaylorChart (u : Words) {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank) (Λ : Finset K) where
  subset : Λ ⊆ Γ
  equation : MvPolynomial (Fin 3) Frac
  equation_ne : equation ≠ 0
  equation_degree : equation.totalDegree ≤ b.E
  numerator : Polynomial (MvPolynomial (Fin 3) Frac)
  numerator_degree : numerator.natDegree ≤ 131071
  denominator : MvPolynomial (Fin 3) Frac
  cut_degree : ∀ i, (nodeCut u P numerator denominator i).totalDegree ≤ b.M
  point : K → Fin 3 → Frac
  slope : ∀ γ ∈ Λ, point γ 1 = algebraMap K Frac γ
  on_equation : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) equation = 0
  regular : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) denominator ≠ 0
  reconstruction : ∀ γ (hγ : γ ∈ Λ),
    numerator.map (MvPolynomial.eval (point γ)) =
      Polynomial.C (MvPolynomial.eval (point γ) denominator) *
        (F.mark γ (subset hγ)).decoder.map (algebraMap K Frac)
end
end P2_4
end
section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace P2_4
noncomputable section
open P2 MvPolynomial
open K1_11_3 (SimpleRoot derivativeChart exists_simple_derivative_at_root)
open K1_11_3 (exceptions specializeY yView_degree specializeY_eval specializeY_iterate specializeY_derivative)
open K1_11_3 (centerPoint atCenter atCenter_degree numerator numerator_degree denominator eval_atCenter pderiv_atCenter numerator_eval_degree denominator_degree reconstruct natDegree_le_of_degree_lt_succ derivativeChart_degree)
theorem assign {u : Words} {deleted : Finset I} {Γ : Finset K}
    {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, ∃ hsub : charts j ⊆ Γ, ∀ γ (hγ : γ ∈ charts j),
        SimpleRoot (derivativeChart A.Q j) (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
  classical
  obtain ⟨exceptional, hfee, hex⟩ := exceptions A.Q A.nonzero p b.a b.b (by decide)
    (by cases b <;> decide) A.degreeS A.degreeT Γ
  have hassign (γ : K) (hγ : γ ∈ Γ) (hn : γ ∉ exceptional) :
      ∃ j : Fin 5, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p) := by
    let f := specializeY A.Q γ (γ ^ p)
    have hdeg : f.natDegree ≤ 5 :=
      (Polynomial.natDegree_map_le).trans ((yView_degree A.Q).le.trans A.degreeY)
    have hroot : f.IsRoot (F.mark γ hγ).decoder :=
      (specializeY_eval A.Q _ γ (γ ^ p)).trans (A.vanishes γ hγ)
    obtain ⟨j, hj, hz, hnz⟩ := exists_simple_derivative_at_root p 5 f
      (hex γ hγ hn) hdeg (by decide) _ hroot
    refine ⟨⟨j,hj⟩, ?_, ?_⟩
    · rw [← specializeY_eval, specializeY_iterate]
      exact hz
    · rw [← specializeY_eval, specializeY_derivative, specializeY_iterate]
      exact hnz
  let charts (j : Fin 5) := Γ.filter fun γ =>
    ∃ hγ : γ ∈ Γ, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p)
  refine ⟨exceptional, charts, hfee, ?_, ?_⟩
  · intro γ hγ
    by_cases he : γ ∈ exceptional
    · exact Or.inl he
    · obtain ⟨j,hj⟩ := hassign γ hγ he
      exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hγ, hγ, hj⟩⟩
  · intro j
    refine ⟨fun _ hγ => (Finset.mem_filter.mp hγ).1, ?_⟩
    intro γ hγ
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hγ).2
    exact h
private theorem build_chart
    {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank)
    (Λ : Finset K) (hsub : Λ ⊆ Γ) (hne : Λ.Nonempty)
    (G : MvPolynomial (Fin 4) K) (hG : G.weightedTotalDegree scalarWeightTotal ≤ b.E)
    (hroot : ∀ γ (hγ : γ ∈ Λ),
      SimpleRoot G (F.mark γ (hsub hγ)).decoder γ (γ ^ p)) :
    Nonempty (TaylorChart u P F b Λ) := by
  classical
  let point (γ : K) : Fin 3 → Frac := if h : γ ∈ Λ then
    centerPoint (F.mark γ (hsub h)).decoder γ (γ ^ p) else fun _ => 0
  have hpnt (γ : K) (hγ : γ ∈ Λ) :
      point γ = centerPoint (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
    simp [point, hγ]
  refine ⟨{
    subset := hsub
    equation := atCenter G
    equation_ne := ?_
    equation_degree := (atCenter_degree G).trans hG
    numerator := K1_11_3.numerator G 131071
    numerator_degree := numerator_degree _ _
    denominator := K1_11_3.denominator G 131071
    cut_degree := ?_
    point := point
    slope := fun γ hγ => by rw [hpnt γ hγ]; rfl
    on_equation := fun γ hγ => by rw [hpnt γ hγ, eval_atCenter, (hroot γ hγ).1, map_zero]
    regular := ?_
    reconstruction := ?_ }⟩
  · obtain ⟨γ, hγ⟩ := hne
    have hn := (hroot γ hγ).2
    intro hz
    apply hn
    apply (IsFractionRing.injective (Polynomial K) Frac)
    rw [map_zero, ← eval_atCenter, ← pderiv_atCenter, hz, map_zero, map_zero]
  · intro i
    unfold nodeCut
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact numerator_eval_degree K1_11_3_1.proof G 131071 b.E (by cases b <;> decide) hG _
    · apply (totalDegree_mul _ _).trans
      have ha : (C (σ := Fin 3) (algebraMap K Frac (u 0 (P.index i))) +
          MvPolynomial.X 1 * C (algebraMap K Frac (u 1 (P.index i)))).totalDegree ≤ 1 := by
        exact (totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans (by simp)))
      exact Nat.add_le_add (denominator_degree G 131071 b.E hG) ha
  · intro γ hγ
    rw [hpnt γ hγ, K1_11_3.denominator, map_pow, eval_atCenter]
    exact pow_ne_zero _ (fun h => (hroot γ hγ).2
      ((IsFractionRing.injective (Polynomial K) Frac) (h.trans (map_zero _).symm)))
  · intro γ hγ
    rw [hpnt γ hγ]
    apply reconstruct K1_11_3_2.proof
    · exact natDegree_le_of_degree_lt_succ (F.mark γ (hsub hγ)).degree
    · exact (hroot γ hγ).1
    · intro n hn
      have pp := CharP.char_is_prime_of_two_le K p (by decide)
      intro hz
      have hn' := pp.dvd_factorial.mp ((CharP.cast_eq_zero_iff K p _).mp hz)
      exact (not_lt_of_ge (hn'.trans hn)) (by decide)
theorem chart_cover {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, charts j = ∅ ∨ Nonempty (TaylorChart u P F b (charts j)) := by
  obtain ⟨exceptional, charts, hfee, hcover, hcharts⟩ := assign A
  refine ⟨exceptional, charts, hfee, hcover, fun j => ?_⟩
  rcases (charts j).eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  · obtain ⟨hsub, hroot⟩ := hcharts j
    exact Or.inr (build_chart P F b (charts j) hsub hn (derivativeChart A.Q j)
      ((derivativeChart_degree A.Q j).trans A.degreeTotal) hroot)
end
end P2_4
end
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace P2_4
open P2 Finset
open K1_11 (V J)
open P0_7 (countRow gradeRow count grade contactRow V_affine rational_fee)
open P1_4 (dims_5_16_10 dims_4_15_8 jets_4_16_10 jets_3_15_8 dims_5_8_7 dims_4_7_4 jets_4_8_7 jets_3_7_4 dims_5_10_16 dims_4_8_15 jets_4_10_16 jets_3_8_15 dims_5_11_10 dims_4_9_8 jets_4_11_10 jets_3_9_8 dims_5_8_6 dims_4_6_3 jets_4_8_6 jets_3_6_3 dims_5_7_8 dims_4_4_7 jets_4_7_8 jets_3_4_7 dims_5_6_8 dims_4_3_6 jets_4_6_8 jets_3_3_6 dims_4_3_5 jets_3_3_5)
theorem dims_5_10_11 : count 5 10 11 = 2002 ∧ grade 5 10 11 = 6174 := by
  constructor
  · have r0 : countRow 5 10 11 0 = 627 := by decide
    have r1 : countRow 5 10 11 1 = 500 := by decide
    have r2 : countRow 5 10 11 2 = 378 := by decide
    have r3 : countRow 5 10 11 3 = 264 := by decide
    have r4 : countRow 5 10 11 4 = 161 := by decide
    have r5 : countRow 5 10 11 5 = 72 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 10 11 i) = 6174
    have r0 : gradeRow 5 10 11 0 = 1375 := by decide
    have r1 : gradeRow 5 10 11 1 = 1400 := by decide
    have r2 : gradeRow 5 10 11 2 = 1278 := by decide
    have r3 : gradeRow 5 10 11 3 = 1040 := by decide
    have r4 : gradeRow 5 10 11 4 = 721 := by decide
    have r5 : gradeRow 5 10 11 5 = 360 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem jets_4_10_11 : J 4 10 11 = 2301 := by
  change (∑ i ∈ range 4, contactRow 4 10 11 i) = 2301
  have r0 : contactRow 4 10 11 0 = 1210 := by decide
  have r1 : contactRow 4 10 11 1 = 680 := by decide
  have r2 : contactRow 4 10 11 2 = 315 := by decide
  have r3 : contactRow 4 10 11 3 = 96 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem dims_4_8_9 : count 4 8 9 = 985 ∧ grade 4 8 9 = 2419 := by
  constructor
  · have r0 : countRow 4 8 9 0 = 360 := by decide
    have r1 : countRow 4 8 9 1 = 272 := by decide
    have r2 : countRow 4 8 9 2 = 189 := by decide
    have r3 : countRow 4 8 9 3 = 114 := by decide
    have r4 : countRow 4 8 9 4 = 50 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 8 9 i) = 2419
    have r0 : gradeRow 4 8 9 0 = 630 := by decide
    have r1 : gradeRow 4 8 9 1 = 640 := by decide
    have r2 : gradeRow 4 8 9 2 = 553 := by decide
    have r3 : gradeRow 4 8 9 3 = 396 := by decide
    have r4 : gradeRow 4 8 9 4 = 200 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_3_8_9 : J 3 8 9 = 806 := by
  change (∑ i ∈ range 3, contactRow 3 8 9 i) = 806
  have r0 : contactRow 3 8 9 0 = 504 := by decide
  have r1 : contactRow 3 8 9 1 = 232 := by decide
  have r2 : contactRow 3 8 9 2 = 70 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_4_5_3 : count 4 5 3 = 175 ∧ grade 4 5 3 = 364 := by
  constructor
  · have r0 : countRow 4 5 3 0 = 60 := by decide
    have r1 : countRow 4 5 3 1 = 50 := by decide
    have r2 : countRow 4 5 3 2 = 36 := by decide
    have r3 : countRow 4 5 3 3 = 21 := by decide
    have r4 : countRow 4 5 3 4 = 8 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 5 3 i) = 364
    have r0 : gradeRow 4 5 3 0 = 60 := by decide
    have r1 : gradeRow 4 5 3 1 = 100 := by decide
    have r2 : gradeRow 4 5 3 2 = 100 := by decide
    have r3 : gradeRow 4 5 3 3 = 72 := by decide
    have r4 : gradeRow 4 5 3 4 = 32 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_3_5_3 : J 3 5 3 = 191 := by
  change (∑ i ∈ range 3, contactRow 3 5 3 i) = 191
  have r0 : contactRow 3 5 3 0 = 120 := by decide
  have r1 : contactRow 3 5 3 1 = 55 := by decide
  have r2 : contactRow 3 5 3 2 = 16 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
end P2_4
end
section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace P2_4
noncomputable section
open MvPolynomial
open P2 (heightCap)
open K1_11 (V J filtered filteredMul filteredMul_injective mem_filteredMul_range_iff
  sourceWeights sourceBounds source_filtered_finrank JetSpace jetSpace_finrank sourceToJet
  contactShift contactLift contactWeight contactShift_parameter_weights
  truncated_mul_mem_jet contact_product_not_high_order
  jetSpace_support_bound)
open K1_11 (exists_kernel_outside)
abbrev Multipliers (F : Type*) [Field F] (b : Bank) := JetSpace F 2 (b.s - b.dS) (b.t - b.dT)
variable {F : Type*} [Field F]
structure ContactData (N : ℕ) (L : MvPolynomial (Fin 5) F) (b : Bank) where
  x : Fin N → F
  first : Fin N → F
  firstSlope : Fin N → F
  second : Fin N → F
  secondSlope : Fin N → F
  nonzero : L ≠ 0
  degreeS : L.weightedTotalDegree (sourceWeights 1 2) ≤ b.dS
  degreeT : L.weightedTotalDegree (sourceWeights 1 3) ≤ b.dT
  order_one : ∀ i, (contactLift contactWeight
    (contactShift (x i) (first i) (firstSlope i) (second i) (secondSlope i) L)).natTrailingDegree = 1
variable {N : ℕ} {L : MvPolynomial (Fin 5) F} {b : Bank} {H : ℕ} (D : ContactData N L b)
def ContactData.shifted (i : Fin N) (Q : MvPolynomial (Fin 5) F) :=
  contactShift (D.x i) (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i) Q
private theorem shifted_S (i : Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 2) ≤ b.dS := by
  apply (contactShift_parameter_weights _ _ _ _ _ L).1.trans
  exact D.degreeS
private theorem shifted_T (i : Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 3) ≤ b.dT := by
  apply (contactShift_parameter_weights _ _ _ _ _ L).2.trans
  exact D.degreeT
private theorem shifted_ne (i : Fin N) : D.shifted i L ≠ 0 := by
  intro hz
  have hh := D.order_one i
  change (contactLift contactWeight (D.shifted i L)).natTrailingDegree = 1 at hh
  simp [hz] at hh
private theorem bank_s (b : Bank) : b.s - b.dS + b.dS = b.s := by cases b <;> rfl
private theorem bank_t (b : Bank) : b.t - b.dT + b.dT = b.t := by cases b <;> rfl
def localMultiply (i : Fin N) : Multipliers F b →ₗ[F] JetSpace F 3 b.s b.t where
  toFun Q := ⟨weightedTruncation contactWeight 4 (D.shifted i L * Q.val), by
    simpa only [bank_s, bank_t] using
      truncated_mul_mem_jet 2 (b.s-b.dS) (b.t-b.dT) b.dS b.dT (D.shifted i L)
        (shifted_S D i) (shifted_T D i) Q⟩
  map_add' Q R := by apply Subtype.ext; simp [mul_add]
  map_smul' a Q := by apply Subtype.ext; simp
private theorem localMultiply_injective (i : Fin N) :
    Function.Injective (localMultiply D i) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Q hQ
  by_contra hn
  have hprod : weightedTruncation contactWeight 4 (D.shifted i L * Q.val) = 0 :=
    congrArg (fun x : JetSpace F 3 b.s b.t => x.val) hQ
  have hhigh := (weightedTruncation_eq_zero_iff _ _ _).mp hprod
  have hQn : Q.val ≠ 0 := fun hz => hn (Subtype.ext hz)
  exact contact_product_not_high_order contactWeight 4 (D.shifted i L) Q.val
    (D.order_one i) (shifted_ne D i) hQn (jetSpace_support_bound _ _ _ Q) hhigh
abbrev LocalSpace (i : Fin N) :=
  (JetSpace F 3 b.s b.t) ⧸ LinearMap.range (localMultiply D i)
theorem local_finrank (i : Fin N) :
    Module.finrank F (LocalSpace D i) = J 4 b.s b.t - J 3 (b.s-b.dS) (b.t-b.dT) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (localMultiply D i))
  rw [LinearMap.finrank_range_of_inj (localMultiply_injective D i), jetSpace_finrank,
    jetSpace_finrank] at hq
  change Module.finrank F (LocalSpace D i) + J 3 (b.s-b.dS) (b.t-b.dT) = J 4 b.s b.t at hq
  omega
end
end P2_4
end
section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace P2_4
noncomputable section
open P2 FrobeniusLocator MvPolynomial
open K1_11 (V J contactLift contactWeight contactShift
  contactLift_X_pow_dvd_iff
  contactDecoderImages_vanish decoder_contact_composition decoder_eval_degree
  eq_zero_of_many_contacts decoder_contact_multiplicity decoderImages contactDecoderImages
  sourceWeights mem_filtered correctOn nodes_injective indexedSupport indexedSupport_card
  mem_indexedSupport scalarWeightY scalarWeightYS scalarWeightT scalarEliminant
  scalarEliminant_ne_zero polynomialView_source_coefficients clearedEval_weight_bound
  polynomialView scalarEliminant_annihilates)
open K1_11 (scalar_total_weight_le)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted} {b : Bank} {H : ℕ}
    (D : ContactInput u P b H)
def ContactInput.shifted (_D : ContactInput u P b H) (i : Fin P.N) (Q : MvPolynomial (Fin 5) K) :=
  contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
    (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) Q
def asContactData : ContactData P.N D.L b where
  x := P.nodes
  first := fun i => u 0 (P.index i)
  firstSlope := fun i => u 1 (P.index i)
  second := fun i => u 0 (P.index i) ^ p
  secondSlope := fun i => u 1 (P.index i) ^ p
  nonzero := D.L_ne
  degreeS := le_of_eq (D.degrees 2)
  degreeT := le_of_eq (D.degrees 3)
  order_one := D.order_one
theorem contact_order_one_mem {σ : Type*} (v : σ → ℕ) (L : MvPolynomial σ K)
    (hL : (contactLift v L).natTrailingDegree = 1) : L ∈ restrictWeightedOrder v 1 := by
  apply (contactLift_X_pow_dvd_iff v 1 L).mp
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  omega
theorem mark_degree {u : Words} {γ : K} (M : BadMark u γ) :
    M.decoder.natDegree ≤ 131071 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072 : ℕ) from M.degree)
theorem correctOn_mark {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {γ : K} (M : BadMark u γ) :
    correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support) := by
  intro i hi
  have h := M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h, ?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [Strata.eval_coefficient_map twist M.decoder _ (Native.native_domain_fixed (P.index i)), h]
  simp only [map_add, map_mul, P0.twist, frobenius_def]
theorem bank_cancel (b : Bank) : 1 + (b.dT - 1) = b.dT := by cases b <;> rfl
end
end P2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace P2_4
noncomputable section
open P2 MvPolynomial
open scoped BigOperators
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card nodes_injective)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
open K1_11 (seed_eq_of_mismatch)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted}
  {Γ Λ : Finset K} {F : Marks u deleted Γ} {b : Bank}
private theorem pencil_bad_count (hsub : Λ ⊆ Γ) (P₀ P₁ : Polynomial K)
    (h₀ : P₀.degree < (131072 : ℕ)) (h₁ : P₁.degree < (131072 : ℕ))
    (pencil : ∀ γ (hγ : γ ∈ Λ),
      (F.mark γ (hsub hγ)).decoder = P₀ + Polynomial.C γ * P₁) :
    Λ.card ≤ P.N := by
  classical
  have mismatch (γ : Λ) :
      ∃ i : Fin P.N,
        (P₀.eval (P.nodes i) ≠ u 0 (P.index i) ∨ P₁.eval (P.nodes i) ≠ u 1 (P.index i)) ∧
        P₀.eval (P.nodes i) + (γ : K) * P₁.eval (P.nodes i) =
          u 0 (P.index i) + (γ : K) * u 1 (P.index i) := by
    let M := F.mark γ (hsub γ.property)
    obtain ⟨idx, hi, hm⟩ :
        ∃ idx ∈ M.support, P₀.eval (node idx) ≠ u 0 idx ∨ P₁.eval (node idx) ≠ u 1 idx := by
      by_contra hn
      push Not at hn
      exact M.nonjoint ⟨⟨P₀, h₀, fun j hj => (hn j hj).1⟩, ⟨P₁, h₁, fun j hj => (hn j hj).2⟩⟩
    obtain ⟨i, rfl⟩ := (P.retained idx).mpr (F.survives γ (hsub γ.property) idx hi)
    refine ⟨i, hm, ?_⟩
    have hh := M.hits (P.index i) hi
    change (F.mark (γ : K) (hsub γ.property)).decoder.eval (P.nodes i) = _ at hh
    simpa only [pencil _ γ.property, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] using hh
  let f : Λ → Fin P.N := fun γ => Classical.choose (mismatch γ)
  have hf : Function.Injective f := by
    intro γ δ he
    apply Subtype.ext
    obtain ⟨hm, hγ⟩ := Classical.choose_spec (mismatch γ)
    have hδ := (Classical.choose_spec (mismatch δ)).2
    change f γ = f δ at he
    change
      (P₀.eval (P.nodes (f γ)) ≠ u 0 (P.index (f γ)) ∨
        P₁.eval (P.nodes (f γ)) ≠ u 1 (P.index (f γ))) at hm
    change P₀.eval (P.nodes (f γ)) + (γ : K) * P₁.eval (P.nodes (f γ)) =
      u 0 (P.index (f γ)) + (γ : K) * u 1 (P.index (f γ)) at hγ
    change P₀.eval (P.nodes (f δ)) + (δ : K) * P₁.eval (P.nodes (f δ)) =
      u 0 (P.index (f δ)) + (δ : K) * u 1 (P.index (f δ)) at hδ
    rw [← he] at hδ
    exact seed_eq_of_mismatch (F := K) hγ hδ hm
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
variable (chart : TaylorChart u P F b Λ)
theorem chart_cut_iff (γ : K) (hγ : γ ∈ Λ) (i : Fin P.N) :
    MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 ↔
      (F.mark γ (chart.subset hγ)).decoder.eval (P.nodes i) =
        u 0 (P.index i) + γ * u 1 (P.index i) := by
  let val := MvPolynomial.eval (chart.point γ)
  let x := algebraMap K Frac (P.nodes i)
  change val (nodeCut u P chart.numerator chart.denominator i) = 0 ↔ _
  have heval := Polynomial.eval_map_apply val (C x) (p := chart.numerator)
  unfold nodeCut
  change val (chart.numerator.eval (C x) - _) = 0 ↔ _
  rw [map_sub, ← heval]
  change (chart.numerator.map val).eval (val (C x)) - _ = 0 ↔ _
  rw [show val (C x) = x by simp [val], show chart.numerator.map val = _ from chart.reconstruction γ hγ]
  rw [Polynomial.eval_mul, Polynomial.eval_C, show x = algebraMap K Frac (P.nodes i) from rfl,
    Polynomial.eval_map_apply, map_mul, map_add, map_mul]
  simp only [val, eval_C, eval_X, chart.slope γ hγ]
  rw [← map_mul, ← map_add, sub_eq_zero]
  constructor
  · intro h
    exact (algebraMap K Frac).injective (mul_left_cancel₀ (chart.regular γ hγ) h)
  · intro h
    rw [h]
theorem chart_persistent (J : Ideal (MvPolynomial (Fin 3) Frac)) (W : Finset K) (hW : W ⊆ Λ)
    (hzero : ∀ γ ∈ W, chart.point γ ∈ zeroLocus Frac J)
    (hpersist : 131072 ≤ {i | nodeCut u P chart.numerator chart.denominator i ∈ J}.ncard) :
    W.card ≤ P.N := by
  classical
  let keep := Finset.univ.filter fun i => nodeCut u P chart.numerator chart.denominator i ∈ J
  have hk : 131072 ≤ keep.card := by
    rw [← Set.ncard_coe_finset]
    exact hpersist.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  let P₀ := Lagrange.interpolate S P.nodes (fun i => u 0 (P.index i))
  let P₁ := Lagrange.interpolate S P.nodes (fun i => u 1 (P.index i))
  have hinj : Set.InjOn P.nodes (S : Set (Fin P.N)) := nodes_injective.injOn
  have hd₀ : P₀.degree < (131072 : ℕ) := by
    simpa only [P₀, hcard] using Lagrange.degree_interpolate_lt (fun i => u 0 (P.index i)) hinj
  have hd₁ : P₁.degree < (131072 : ℕ) := by
    simpa only [P₁, hcard] using Lagrange.degree_interpolate_lt (fun i => u 1 (P.index i)) hinj
  apply pencil_bad_count (P := P) (F := F) (fun _ hg => chart.subset (hW hg)) P₀ P₁ hd₀ hd₁
  intro γ hγ
  let M := F.mark γ (chart.subset (hW hγ))
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (mark_degree M)))
  · rw [hcard]
    have hm : (Polynomial.C γ * P₁).degree ≤ P₁.degree := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := γ)) P₁.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd₀ (hm.trans_lt hd₁))
  · intro i hi
    have hcut : nodeCut u P chart.numerator chart.denominator i ∈ J := (Finset.mem_filter.mp (hS hi)).2
    have hz : MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 :=
      hzero γ hγ _ hcut
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact (chart_cut_iff chart γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi, Lagrange.eval_interpolate_at_node _ hinj hi])
end
end P2_4
end
section
namespace P2_7
open P2 (HighBand)
abbrev Bank := P1_7.Bank
abbrev Stage := P1_7.Stage
structure Grade where
  seedCap : ℕ
  slots : ℕ
  buffer : Option ℕ
def terminal : HighBand → Bank
  | .h2366 => ⟨⟨6800,9477,2012,231200⟩,9304500718796800,0xc61e52a39be7⟩
  | .h2380 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2400 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2420 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2440 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2450 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2460 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2480 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,327528160189452⟩
  | .h2500 => ⟨⟨6500,9061,1924,217087⟩,8129289859891200,0xa595a9fe5605⟩
  | .h2520 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2530 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2540 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2550 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2560 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2570 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2585 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2590 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2600 => ⟨⟨6400,8911,1880,168072⟩,7714756723998720,0x9a1ce5e33829⟩
  | .h2601 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2611 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2621 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2640 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2670 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2700 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2750 => ⟨⟨4800,6693,1416,139703⟩,0xb9a7af1b00000,54063203881458⟩
  | .h2800 => ⟨⟨6500,9016,1885,136084⟩,8002773617213440,0xa05cc1f7753a⟩
  | .h2900 => ⟨⟨6500,9024,1885,121313⟩,8002773617213440,0xa0d1fe03ba36⟩
  | .h2950 => ⟨⟨4100,5688,1209,82080⟩,0x73aeffed40000,28309856493724⟩
  | .h2980 => ⟨⟨4100,5688,1209,82080⟩,0x73aeffed40000,28309856493724⟩
  | .h3000 => ⟨⟨4100,5688,1209,82080⟩,0x73aeffed40000,28309856493724⟩
  | .h3050 => ⟨⟨4100,5688,1209,82080⟩,0x73aeffed40000,28309856493724⟩
  | .h3100 => ⟨⟨3000,4189,858,50872⟩,779135648792576,8094070384976⟩
  | .h3200 => ⟨⟨3000,4189,858,50872⟩,779135648792576,8094070384976⟩
  | .h3400 => ⟨⟨3000,4189,858,50872⟩,779135648792576,8094070384976⟩
  | .h3555 => ⟨⟨1360,1890,386,23288⟩,72306230820864,335491349509⟩
  | .h4000 => ⟨⟨652,908,184,12230⟩,7963633254400,17851299543⟩
  | .h4800 => ⟨⟨492,686,138,6001⟩,3414278537216,5800691370⟩
  | .h7745 => ⟨⟨124,173,32,946⟩,52879163392,22832869⟩
  | .h8000 => ⟨⟨124,173,32,946⟩,52879163392,22832869⟩
  | .h14500 => ⟨⟨40,56,8,289⟩,1610612736,230946⟩
  | .h21448 => ⟨⟨30,42,6,207⟩,711983104,77331⟩
  | .h24000 => ⟨⟨30,42,6,207⟩,711983104,77331⟩
  | .h28300 => ⟨⟨30,42,6,207⟩,711983104,77331⟩
  | .h32411 => ⟨⟨8,11,1,55⟩,17039360,517⟩
def stages : HighBand → List Stage
  | .h2366 =>
    [⟨0, ⟨⟨73,101,22,876⟩,12438470656,3108650⟩, ⟨⟨377,525,110,12520⟩,1587867287552,2061878340⟩⟩,
     ⟨1, ⟨⟨78,108,24,1011⟩,15341977600,4103823⟩, ⟨⟨377,525,110,14879⟩,1587867287552,2061878340⟩⟩,
     ⟨2, ⟨⟨86,119,26,1076⟩,20190855168,5931589⟩, ⟨⟨425,591,124,15634⟩,2271510528000,3308696108⟩⟩,
     ⟨3, ⟨⟨96,133,29,1089⟩,27911782400,9174699⟩, ⟨⟨438,609,128,17789⟩,2488618188800,3734056387⟩⟩,
     ⟨4, ⟨⟨104,144,32,1142⟩,35837181952,12729182⟩, ⟨⟨499,694,146,18017⟩,3678284546048,6290986493⟩⟩,
     ⟨5, ⟨⟨112,155,34,1216⟩,44177817600,16852996⟩, ⟨⟨558,776,163,18668⟩,5131801722880,9809476816⟩⟩,
     ⟨6, ⟨⟨118,163,36,1321⟩,51745914880,20664170⟩, ⟨⟨609,847,178,19601⟩,6669510901760,13915453029⟩⟩,
     ⟨10, ⟨⟨136,188,42,1943⟩,79525314560,36641499⟩, ⟨⟨761,1058,225,24389⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨16, ⟨⟨163,226,50,3349⟩,135467106304,75401397⟩, ⟨⟨1042,1449,305,30822⟩,33334360276992,118840568423⟩⟩,
     ⟨18, ⟨⟨226,313,69,1973⟩,356954931200,273860683⟩, ⟨⟨1042,1449,305,34358⟩,33334360276992,118840568423⟩⟩,
     ⟨24, ⟨⟨186,258,57,26737⟩,200431370240,127350358⟩, ⟨⟨1042,1449,305,52384⟩,33334360276992,118840568423⟩⟩,
     ⟨32, ⟨⟨261,362,82,5348⟩,560158474240,498527994⟩, ⟨⟨1549,2154,456,51462⟩,0x63e152ac0000,581810422259⟩⟩,
     ⟨36, ⟨⟨251,348,77,35117⟩,489745285120,418551513⟩, ⟨⟨1220,1697,357,113326⟩,53453923287040,223282021540⟩⟩,
     ⟨42, ⟨⟨443,614,139,3398⟩,2716582543360,4085953544⟩, ⟨⟨1755,2441,512,69006⟩,0x90361c680000,952199116915⟩⟩,
     ⟨54, ⟨⟨429,594,135,5980⟩,2473328640000,3591463239⟩, ⟨⟨2357,3280,689,78457⟩,384417778892800,3105034566503⟩⟩,
     ⟨81, ⟨⟨635,880,195,7706⟩,7847044710400,16889053700⟩, ⟨⟨3390,4714,997,110149⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩,
     ⟨100, ⟨⟨753,1044,235,9568⟩,0xc085f900000,33814964626⟩, ⟨⟨4266,5936,1250,130569⟩,0x81acc5ab00000,33333334927556⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,11337⟩,35306242048000,124373325152⟩, ⟨⟨5461,7594,1612,174067⟩,4811423842304000,89819624460464⟩⟩]
  | .h2380 =>
    [⟨0, ⟨⟨73,101,22,841⟩,12438470656,3108650⟩, ⟨⟨352,489,103,12101⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,967⟩,15341977600,4103823⟩, ⟨⟨345,480,101,15116⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,1032⟩,20190855168,5931589⟩, ⟨⟨385,535,112,15973⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,1084⟩,26637762560,8531244⟩, ⟨⟨411,572,120,17561⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,1153⟩,33533460480,11621252⟩, ⟨⟨438,609,128,19166⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1249⟩,39862927360,14840297⟩, ⟨⟨522,726,153,18102⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1575⟩,39862927360,14526868⟩, ⟨⟨570,792,167,18952⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1697⟩,89085444096,43318982⟩, ⟨⟨696,968,204,23993⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,3170⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,33006⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1964⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,34090⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,4169⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,42853⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,5085⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,49821⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,107961⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,94310⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,92837⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,250287⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,4154⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,75123⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,7396⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,101958⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8842⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,123531⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,11069⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,162969⟩,4851195216658432,90974896361155⟩⟩]
  | .h2400 =>
    [⟨0, ⟨⟨73,101,22,817⟩,12438470656,3108650⟩, ⟨⟨352,489,103,11429⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,939⟩,15341977600,4103823⟩, ⟨⟨345,480,101,14062⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,1004⟩,20190855168,5931589⟩, ⟨⟨385,535,112,14923⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,1056⟩,26637762560,8531244⟩, ⟨⟨411,572,120,16387⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,1124⟩,33533460480,11621252⟩, ⟨⟨438,609,128,17863⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1219⟩,39862927360,14840297⟩, ⟨⟨522,726,153,17129⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1526⟩,39862927360,14526868⟩, ⟨⟨570,792,167,17978⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1657⟩,89085444096,43318982⟩, ⟨⟨696,968,204,22736⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,3054⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,31094⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1932⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,32270⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,4023⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,40429⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4914⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,47329⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,60386⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,84168⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,58505⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,190238⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,4102⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,71478⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,7261⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,97610⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8685⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,118228⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10888⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,155971⟩,4851195216658432,90974896361155⟩⟩]
  | .h2420 =>
    [⟨0, ⟨⟨73,101,22,785⟩,12438470656,3108650⟩, ⟨⟨352,489,103,10964⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,901⟩,15341977600,4103823⟩, ⟨⟨345,480,101,13344⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,967⟩,20190855168,5931589⟩, ⟨⟨385,535,112,14225⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,1022⟩,26637762560,8531244⟩, ⟨⟨411,572,120,15625⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,1090⟩,33533460480,11621252⟩, ⟨⟨438,609,128,17039⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1182⟩,39862927360,14840297⟩, ⟨⟨522,726,153,16534⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1469⟩,39862927360,14526868⟩, ⟨⟨570,792,167,17397⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1615⟩,89085444096,43318982⟩, ⟨⟨696,968,204,22025⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,2943⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,30070⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1905⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,31314⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,3898⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,39219⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4780⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,46120⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,43886⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,79500⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,45082⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,167686⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,4069⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,69795⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,7183⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,95660⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8599⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,115879⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10796⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,152904⟩,4851195216658432,90974896361155⟩⟩]
  | .h2440 =>
    [⟨0, ⟨⟨73,101,22,745⟩,12438470656,3108650⟩, ⟨⟨352,489,103,9934⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,854⟩,15341977600,4103823⟩, ⟨⟨345,480,101,11823⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,920⟩,20190855168,5931589⟩, ⟨⟨385,535,112,12680⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,974⟩,26637762560,8531244⟩, ⟨⟨411,572,120,13901⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,1042⟩,33533460480,11621252⟩, ⟨⟨438,609,128,15129⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1130⟩,39862927360,14840297⟩, ⟨⟨522,726,153,15018⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1388⟩,39862927360,14526868⟩, ⟨⟨570,792,167,15862⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1546⟩,89085444096,43318982⟩, ⟨⟨696,968,204,20046⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,2754⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,27113⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1848⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,28447⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,3657⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,35435⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4494⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,42123⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,27047⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,66375⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,29009⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,118786⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,3973⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,63900⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,6938⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,88461⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8314⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,107104⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10465⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,141320⟩,4851195216658432,90974896361155⟩⟩]
  | .h2450 =>
    [⟨0, ⟨⟨73,101,22,728⟩,12438470656,3108650⟩, ⟨⟨352,489,103,9494⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,832⟩,15341977600,4103823⟩, ⟨⟨345,480,101,11193⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,898⟩,20190855168,5931589⟩, ⟨⟨385,535,112,12034⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,953⟩,26637762560,8531244⟩, ⟨⟨411,572,120,13183⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,1020⟩,33533460480,11621252⟩, ⟨⟨438,609,128,14336⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1106⟩,39862927360,14840297⟩, ⟨⟨522,726,153,14367⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1352⟩,39862927360,14526868⟩, ⟨⟨570,792,167,15200⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1514⟩,89085444096,43318982⟩, ⟨⟨696,968,204,19195⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,2670⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,25857⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1821⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,27216⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,3549⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,33823⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4365⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,40394⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,22738⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,61371⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,24666⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,103831⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,3927⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,61341⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,6823⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,85291⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8180⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,103242⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10309⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,136223⟩,4851195216658432,90974896361155⟩⟩]
  | .h2460 =>
    [⟨0, ⟨⟨73,101,22,711⟩,12438470656,3108650⟩, ⟨⟨352,489,103,9094⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,812⟩,15341977600,4103823⟩, ⟨⟨345,480,101,10631⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,878⟩,20190855168,5931589⟩, ⟨⟨385,535,112,11456⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,932⟩,26637762560,8531244⟩, ⟨⟨411,572,120,12540⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,998⟩,33533460480,11621252⟩, ⟨⟨438,609,128,13627⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1083⟩,39862927360,14840297⟩, ⟨⟨522,726,153,13775⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1317⟩,39862927360,14526868⟩, ⟨⟨570,792,167,14596⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1484⟩,89085444096,43318982⟩, ⟨⟨696,968,204,18418⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,2591⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,24722⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1795⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,26096⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,3447⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,32363⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4244⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,38814⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,19636⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,57101⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,21477⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,92304⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,3883⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,58997⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,6713⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,82363⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8051⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,99678⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10158⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,131518⟩,4851195216658432,90974896361155⟩⟩]
  | .h2480 =>
    [⟨0, ⟨⟨73,101,22,679⟩,12438470656,3108650⟩, ⟨⟨352,489,103,8396⟩,1296449929216,1560122533⟩⟩,
     ⟨1, ⟨⟨78,108,24,775⟩,15341977600,4103823⟩, ⟨⟨345,480,101,9671⟩,1221414354944,1447711168⟩⟩,
     ⟨2, ⟨⟨86,119,26,840⟩,20190855168,5931589⟩, ⟨⟨385,535,112,10462⟩,1686840279040,2221379895⟩⟩,
     ⟨3, ⟨⟨94,130,29,894⟩,26637762560,8531244⟩, ⟨⟨411,572,120,11438⟩,2056243380224,2904427648⟩⟩,
     ⟨4, ⟨⟨102,141,31,959⟩,33533460480,11621252⟩, ⟨⟨438,609,128,12414⟩,2488618188800,3734056387⟩⟩,
     ⟨5, ⟨⟨108,150,33,1040⟩,39862927360,14840297⟩, ⟨⟨522,726,153,12738⟩,4214585819136,7540240839⟩⟩,
     ⟨6, ⟨⟨108,149,33,1254⟩,39862927360,14526868⟩, ⟨⟨570,792,167,13532⟩,5481425797120,10673329627⟩⟩,
     ⟨10, ⟨⟨142,197,43,1427⟩,89085444096,43318982⟩, ⟨⟨696,968,204,17055⟩,9967068774400,23761225895⟩⟩,
     ⟨16, ⟨⟨163,226,50,2448⟩,135467106304,75401397⟩, ⟨⟨851,1183,249,22747⟩,18172149760000,52867790342⟩⟩,
     ⟨18, ⟨⟨221,306,68,1746⟩,335886942208,251865996⟩, ⟨⟨952,1324,279,24133⟩,25456515481600,82958819253⟩⟩,
     ⟨24, ⟨⟨212,294,65,3263⟩,295979712512,214017359⟩, ⟨⟨1115,1550,329,29819⟩,41081354321920,156562227172⟩⟩,
     ⟨32, ⟨⟨261,362,82,4024⟩,560158474240,498527994⟩, ⟨⟨1463,2034,430,36029⟩,92429551140864,462204056864⟩⟩,
     ⟨36, ⟨⟨246,341,75,15466⟩,459094360064,384291762⟩, ⟨⟨1220,1696,357,50199⟩,53453923287040,222859445142⟩⟩,
     ⟨42, ⟨⟨279,386,85,17106⟩,667877376000,629746567⟩, ⟨⟨1240,1725,359,75698⟩,55666189271040,236367501665⟩⟩,
     ⟨54, ⟨⟨534,740,167,3798⟩,4737851195392,8580372579⟩, ⟨⟨2252,3131,661,54856⟩,336378654883840,2588552103973⟩⟩,
     ⟨81, ⟨⟨637,883,197,6506⟩,7963588165632,17210339526⟩, ⟨⟨3474,4830,1019,77132⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,7808⟩,0xcf60ca00000,37305519000⟩, ⟨⟨4170,5798,1223,93312⟩,0x7934721300000,30381132426145⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,9874⟩,35306242048000,124373325152⟩, ⟨⟨5487,7630,1607,123116⟩,4851195216658432,90974896361155⟩⟩]
  | .h2500 =>
    [⟨0, ⟨⟨67,93,20,744⟩,9604431872,2228964⟩, ⟨⟨280,389,81,8690⟩,649184149504,622002556⟩⟩,
     ⟨1, ⟨⟨73,101,22,835⟩,12438470656,3108650⟩, ⟨⟨325,452,94,9210⟩,0xebc42c0000,1129274177⟩⟩,
     ⟨2, ⟨⟨73,101,22,1163⟩,12438470656,3108650⟩, ⟨⟨360,501,105,9956⟩,1383041597440,1711611949⟩⟩,
     ⟨4, ⟨⟨96,133,30,1003⟩,28613279744,9411251⟩, ⟨⟨438,609,128,11414⟩,2488618188800,3734056387⟩⟩,
     ⟨6, ⟨⟨106,147,33,1225⟩,38240780288,13913593⟩, ⟨⟨485,674,140,13437⟩,3343671623680,5543427992⟩⟩,
     ⟨10, ⟨⟨134,186,40,1551⟩,74214277120,34121885⟩, ⟨⟨593,825,173,17018⟩,6150084362240,12507204741⟩⟩,
     ⟨16, ⟨⟨171,237,52,2060⟩,155191869440,90459259⟩, ⟨⟨804,1118,239,21820⟩,0xe1c7ba00000,42702576640⟩⟩,
     ⟨24, ⟨⟨208,288,64,3314⟩,280399708160,197963022⟩, ⟨⟨985,1370,289,29761⟩,28216312463360,95160984481⟩⟩,
     ⟨36, ⟨⟨253,351,78,8539⟩,503341383680,434522864⟩, ⟨⟨985,1370,289,89368⟩,28216312463360,95160984481⟩⟩,
     ⟨54, ⟨⟨438,607,139,4598⟩,2648411996160,3938005884⟩, ⟨⟨2009,2793,594,53430⟩,0xda7987240000,1649110555219⟩⟩,
     ⟨81, ⟨⟨593,822,188,7233⟩,6549464678400,13184443531⟩, ⟨⟨2730,3796,810,78509⟩,603993145344000,5637020026038⟩⟩]
  | .h2520 =>
    [⟨0, ⟨⟨60,83,18,921⟩,6978011136,1437938⟩, ⟨⟨261,363,75,8474⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,868⟩,10960502784,2641452⟩, ⟨⟨311,432,91,8671⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,968⟩,14043578368,3635193⟩, ⟨⟨320,445,93,10004⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1245⟩,20190855168,5931589⟩, ⟨⟨393,546,113,11372⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1129⟩,29954146304,10105062⟩, ⟨⟨425,591,124,11993⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1209⟩,36607098880,13013367⟩, ⟨⟨456,634,132,12828⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1743⟩,60131901440,25559185⟩, ⟨⟨558,776,163,16381⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1976⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,20760⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2472⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,22890⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2936⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,26912⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,5980⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,53906⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3482⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,37015⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,9675⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,72054⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4938⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,51832⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6470⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,74315⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7659⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,86317⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2530 =>
    [⟨0, ⟨⟨60,83,18,888⟩,6978011136,1437938⟩, ⟨⟨261,363,75,8052⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,844⟩,10960502784,2641452⟩, ⟨⟨311,432,91,8308⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,941⟩,14043578368,3635193⟩, ⟨⟨320,445,93,9538⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1208⟩,20190855168,5931589⟩, ⟨⟨393,546,113,10889⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1103⟩,29954146304,10105062⟩, ⟨⟨425,591,124,11503⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1182⟩,36607098880,13013367⟩, ⟨⟨456,634,132,12308⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1698⟩,60131901440,25559185⟩, ⟨⟨558,776,163,15703⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1938⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,19979⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2412⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,21980⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2870⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,25939⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,5744⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,49830⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3420⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,35646⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,9179⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,66171⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4852⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,49926⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6373⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,71543⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7548⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,83413⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2540 =>
    [⟨0, ⟨⟨60,83,18,857⟩,6978011136,1437938⟩, ⟨⟨261,363,75,7673⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,822⟩,10960502784,2641452⟩, ⟨⟨311,432,91,7977⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,916⟩,14043578368,3635193⟩, ⟨⟨320,445,93,9117⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1173⟩,20190855168,5931589⟩, ⟨⟨393,546,113,10449⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1079⟩,29954146304,10105062⟩, ⟨⟨425,591,124,11056⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1157⟩,36607098880,13013367⟩, ⟨⟨456,634,132,11832⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1655⟩,60131901440,25559185⟩, ⟨⟨558,776,163,15084⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1900⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,19260⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2356⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,21146⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2808⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,25042⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,5527⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,46353⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3361⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,34384⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,8736⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,61212⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4769⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,48169⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6279⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,68990⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7442⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,80718⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2550 =>
    [⟨0, ⟨⟨60,83,18,829⟩,6978011136,1437938⟩, ⟨⟨261,363,75,7330⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,801⟩,10960502784,2641452⟩, ⟨⟨311,432,91,7673⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,892⟩,14043578368,3635193⟩, ⟨⟨320,445,93,8735⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1141⟩,20190855168,5931589⟩, ⟨⟨393,546,113,10046⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1056⟩,29954146304,10105062⟩, ⟨⟨425,591,124,10644⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1132⟩,36607098880,13013367⟩, ⟨⟨456,634,132,11394⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1615⟩,60131901440,25559185⟩, ⟨⟨558,776,163,14516⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1865⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,18596⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2303⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,20379⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2748⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,24211⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,5328⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,43352⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3304⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,33218⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,8336⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,56976⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4689⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,46544⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6189⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,66631⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7340⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,78212⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2560 =>
    [⟨0, ⟨⟨60,83,18,802⟩,6978011136,1437938⟩, ⟨⟨261,363,75,7020⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,781⟩,10960502784,2641452⟩, ⟨⟨311,432,91,7394⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,870⟩,14043578368,3635193⟩, ⟨⟨320,445,93,8386⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1110⟩,20190855168,5931589⟩, ⟨⟨393,546,113,9676⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1034⟩,29954146304,10105062⟩, ⟨⟨425,591,124,10266⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1109⟩,36607098880,13013367⟩, ⟨⟨456,634,132,10991⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1578⟩,60131901440,25559185⟩, ⟨⟨558,776,163,13993⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1831⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,17981⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2253⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,19671⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2692⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,23439⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,5144⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,40735⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3249⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,32136⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,7974⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,53314⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4613⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,45036⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6102⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,64445⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7241⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,75873⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2570 =>
    [⟨0, ⟨⟨60,83,18,778⟩,6978011136,1437938⟩, ⟨⟨261,363,75,6736⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,762⟩,10960502784,2641452⟩, ⟨⟨311,432,91,7137⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,849⟩,14043578368,3635193⟩, ⟨⟨320,445,93,8066⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1081⟩,20190855168,5931589⟩, ⟨⟨393,546,113,9334⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,1013⟩,29954146304,10105062⟩, ⟨⟨425,591,124,9915⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1087⟩,36607098880,13013367⟩, ⟨⟨456,634,132,10618⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1542⟩,60131901440,25559185⟩, ⟨⟨558,776,163,13510⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1799⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,17410⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2205⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,19016⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2638⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,22720⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,4973⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,38433⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3197⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,31130⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,7645⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,50119⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4540⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,43633⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,6017⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,62413⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7145⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,73688⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2585 =>
    [⟨0, ⟨⟨60,83,18,744⟩,6978011136,1437938⟩, ⟨⟨261,363,75,6355⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,735⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6786⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,820⟩,14043578368,3635193⟩, ⟨⟨320,445,93,7634⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1041⟩,20190855168,5931589⟩, ⟨⟨393,546,113,8870⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,983⟩,29954146304,10105062⟩, ⟨⟨425,591,124,9437⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1055⟩,36607098880,13013367⟩, ⟨⟨456,634,132,10109⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1491⟩,60131901440,25559185⟩, ⟨⟨558,776,163,12851⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1753⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,16625⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2137⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,18119⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2562⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,21730⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,4740⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,35456⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3122⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,29746⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,7203⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,46021⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4435⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,41704⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5897⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,59620⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,7008⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,70664⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2590 =>
    [⟨0, ⟨⟨60,83,18,733⟩,6978011136,1437938⟩, ⟨⟨261,363,75,6238⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,727⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6677⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,810⟩,14043578368,3635193⟩, ⟨⟨320,445,93,7500⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1029⟩,20190855168,5931589⟩, ⟨⟨393,546,113,8726⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,974⟩,29954146304,10105062⟩, ⟨⟨425,591,124,9289⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1045⟩,36607098880,13013367⟩, ⟨⟨456,634,132,9951⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1476⟩,60131901440,25559185⟩, ⟨⟨558,776,163,12647⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1738⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,16381⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2116⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,17840⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2538⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,21422⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,4667⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,34570⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3098⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,29315⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,7067⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,44809⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4401⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,41103⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5858⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,58750⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,6964⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,69717⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2600 =>
    [⟨0, ⟨⟨60,83,18,713⟩,6978011136,1437938⟩, ⟨⟨261,363,75,6018⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,711⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6471⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,793⟩,14043578368,3635193⟩, ⟨⟨320,445,93,7249⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1005⟩,20190855168,5931589⟩, ⟨⟨393,546,113,8453⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨98,136,30,955⟩,29954146304,10105062⟩, ⟨⟨425,591,124,9008⟩,2271510528000,3308696108⟩⟩,
     ⟨6, ⟨⟨105,145,32,1026⟩,36607098880,13013367⟩, ⟨⟨456,634,132,9651⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨124,172,38,1445⟩,60131901440,25559185⟩, ⟨⟨558,776,163,12260⟩,5131801722880,9809476816⟩⟩,
     ⟨16, ⟨⟨171,237,52,1709⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,15916⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨174,241,53,2074⟩,163628974080,96837455⟩, ⟨⟨796,1107,231,17311⟩,0xd723df00000,40283843827⟩⟩,
     ⟨24, ⟨⟨213,295,65,2492⟩,299102633984,216359809⟩, ⟨⟨1021,1420,296,20833⟩,31133182722048,108791212955⟩⟩,
     ⟨32, ⟨⟨237,328,72,4529⟩,409731858432,328780259⟩, ⟨⟨940,1307,273,32935⟩,24338625724416,78245537261⟩⟩,
     ⟨36, ⟨⟨302,418,94,3051⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,28495⟩,72710491734016,336790759551⟩⟩,
     ⟨42, ⟨⟨284,393,87,6813⟩,707135537152,679182041⟩, ⟨⟨1141,1587,334,42579⟩,43751486259200,170894624907⟩⟩,
     ⟨54, ⟨⟨417,578,129,4336⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,39957⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5782⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,57094⟩,543617725235200,4924236090842⟩⟩,
     ⟨100, ⟨⟨753,1043,235,6877⟩,0xc085f900000,33710825496⟩, ⟨⟨3390,4714,997,67909⟩,0x41467c9ac0000,0xc1a6e7a2433⟩⟩]
  | .h2601 =>
    [⟨0, ⟨⟨60,83,18,711⟩,6978011136,1437938⟩, ⟨⟨261,363,75,5997⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,710⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6451⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,791⟩,14043578368,3635193⟩, ⟨⟨320,445,93,7225⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,1002⟩,20190855168,5931589⟩, ⟨⟨393,546,113,8427⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,1143⟩,23524802560,7319461⟩, ⟨⟨416,579,117,9452⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,1024⟩,36607098880,13013367⟩, ⟨⟨456,634,132,9622⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1344⟩,66930606080,29610973⟩, ⟨⟨580,806,168,12109⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1706⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,15871⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,2478⟩,137473556480,76546979⟩, ⟨⟨652,907,184,21252⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,4171⟩,200431370240,127350358⟩, ⟨⟨716,996,207,29933⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,11376⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,53020⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,3047⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,28415⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,4330⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,39847⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5775⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,56935⟩,543617725235200,4924236090842⟩⟩]
  | .h2611 =>
    [⟨0, ⟨⟨60,83,18,692⟩,6978011136,1437938⟩, ⟨⟨261,363,75,5795⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,694⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6260⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,774⟩,14043578368,3635193⟩, ⟨⟨320,445,93,6994⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,980⟩,20190855168,5931589⟩, ⟨⟨393,546,113,8175⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,1116⟩,23524802560,7319461⟩, ⟨⟨416,579,117,9152⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,1006⟩,36607098880,13013367⟩, ⟨⟨456,634,132,9344⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1319⟩,66930606080,29610973⟩, ⟨⟨580,806,168,11769⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1679⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,15437⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,2417⟩,137473556480,76546979⟩, ⟨⟨652,907,184,20331⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,4027⟩,200431370240,127350358⟩, ⟨⟨716,996,207,28320⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,10509⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,48698⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,3002⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,27650⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,4267⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,38778⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5702⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,55391⟩,543617725235200,4924236090842⟩⟩]
  | .h2621 =>
    [⟨0, ⟨⟨60,83,18,675⟩,6978011136,1437938⟩, ⟨⟨261,363,75,5608⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,680⟩,10960502784,2641452⟩, ⟨⟨311,432,91,6082⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,758⟩,14043578368,3635193⟩, ⟨⟨320,445,93,6778⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,958⟩,20190855168,5931589⟩, ⟨⟨393,546,113,7939⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,1090⟩,23524802560,7319461⟩, ⟨⟨416,579,117,8872⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,988⟩,36607098880,13013367⟩, ⟨⟨456,634,132,9083⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1296⟩,66930606080,29610973⟩, ⟨⟨580,806,168,11450⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1653⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,15030⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,2359⟩,137473556480,76546979⟩, ⟨⟨652,907,184,19493⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,3893⟩,200431370240,127350358⟩, ⟨⟨716,996,207,26883⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,9769⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,45054⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,2959⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,26930⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,4207⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,37773⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5631⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,53939⟩,543617725235200,4924236090842⟩⟩]
  | .h2640 =>
    [⟨0, ⟨⟨60,83,18,644⟩,6978011136,1437938⟩, ⟨⟨261,363,75,5287⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,655⟩,10960502784,2641452⟩, ⟨⟨311,432,91,5772⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,730⟩,14043578368,3635193⟩, ⟨⟨320,445,93,6407⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,920⟩,20190855168,5931589⟩, ⟨⟨393,546,113,7531⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,1045⟩,23524802560,7319461⟩, ⟨⟨416,579,117,8390⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,957⟩,36607098880,13013367⟩, ⟨⟨456,634,132,8630⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1255⟩,66930606080,29610973⟩, ⟨⟨580,806,168,10895⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1606⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,14320⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,2258⟩,137473556480,76546979⟩, ⟨⟨652,907,184,18091⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,3664⟩,200431370240,127350358⟩, ⟨⟨716,996,207,24543⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,8628⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,39499⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,2881⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,25673⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,4098⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,36018⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5503⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,51408⟩,543617725235200,4924236090842⟩⟩]
  | .h2670 =>
    [⟨0, ⟨⟨60,83,18,601⟩,6978011136,1437938⟩, ⟨⟨261,363,75,4856⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,619⟩,10960502784,2641452⟩, ⟨⟨311,432,91,5350⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,690⟩,14043578368,3635193⟩, ⟨⟨320,445,93,5906⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,866⟩,20190855168,5931589⟩, ⟨⟨393,546,113,6975⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,981⟩,23524802560,7319461⟩, ⟨⟨416,579,117,7738⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,912⟩,36607098880,13013367⟩, ⟨⟨456,634,132,8011⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1197⟩,66930606080,29610973⟩, ⟨⟨580,806,168,10134⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1537⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,13343⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,2118⟩,137473556480,76546979⟩, ⟨⟨652,907,184,16276⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,3358⟩,200431370240,127350358⟩, ⟨⟨716,996,207,21624⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,7305⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,33161⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,2768⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,23942⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,3940⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,33599⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5315⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,47922⟩,543617725235200,4924236090842⟩⟩]
  | .h2700 =>
    [⟨0, ⟨⟨60,83,18,564⟩,6978011136,1437938⟩, ⟨⟨261,363,75,4497⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,587⟩,10960502784,2641452⟩, ⟨⟨311,432,91,4993⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,654⟩,14043578368,3635193⟩, ⟨⟨320,445,93,5486⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,820⟩,20190855168,5931589⟩, ⟨⟨393,546,113,6505⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,926⟩,23524802560,7319461⟩, ⟨⟨416,579,117,7191⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,872⟩,36607098880,13013367⟩, ⟨⟨456,634,132,7486⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1144⟩,66930606080,29610973⟩, ⟨⟨580,806,168,9486⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1476⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,12509⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,1997⟩,137473556480,76546979⟩, ⟨⟨652,907,184,14823⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,3105⟩,200431370240,127350358⟩, ⟨⟨716,996,207,19372⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,6353⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,28664⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,2666⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,22461⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,3796⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,31528⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,5144⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,44941⟩,543617725235200,4924236090842⟩⟩]
  | .h2750 =>
    [⟨0, ⟨⟨60,83,18,513⟩,6978011136,1437938⟩, ⟨⟨261,363,75,4017⟩,523794120704,469552476⟩⟩,
     ⟨1, ⟨⟨70,97,21,542⟩,10960502784,2641452⟩, ⟨⟨311,432,91,4506⟩,895738707968,952519333⟩⟩,
     ⟨2, ⟨⟨76,105,23,605⟩,14043578368,3635193⟩, ⟨⟨320,445,93,4920⟩,970346725376,1065292442⟩⟩,
     ⟨4, ⟨⟨86,119,26,754⟩,20190855168,5931589⟩, ⟨⟨393,546,113,5866⟩,1777873715200,2387645191⟩⟩,
     ⟨5, ⟨⟨91,126,27,849⟩,23524802560,7319461⟩, ⟨⟨416,579,117,6454⟩,2071969136640,2960992207⟩⟩,
     ⟨6, ⟨⟨105,145,32,814⟩,36607098880,13013367⟩, ⟨⟨456,634,132,6769⟩,2786771599360,4351456177⟩⟩,
     ⟨10, ⟨⟨129,179,39,1068⟩,66930606080,29610973⟩, ⟨⟨580,806,168,8596⟩,5724127625216,11343589427⟩⟩,
     ⟨16, ⟨⟨171,237,52,1387⟩,155191869440,90459259⟩, ⟨⟨761,1058,225,11359⟩,0xbebc9480000,34123764741⟩⟩,
     ⟨18, ⟨⟨163,226,51,1827⟩,137473556480,76546979⟩, ⟨⟨652,907,184,12950⟩,7963633254400,17788313333⟩⟩,
     ⟨24, ⟨⟨186,258,57,2767⟩,200431370240,127350358⟩, ⟨⟨716,996,207,16577⟩,0x9c3ace00000,26338011946⟩⟩,
     ⟨32, ⟨⟨214,297,65,5246⟩,302242856960,221096948⟩, ⟨⟨817,1135,232,23505⟩,0xe4bfae40000,43795155603⟩⟩,
     ⟨36, ⟨⟨302,418,94,2516⟩,859675033600,878663322⟩, ⟨⟨1355,1884,393,20417⟩,72710491734016,336790759551⟩⟩,
     ⟨54, ⟨⟨417,578,129,3585⟩,2243231744000,3176332897⟩, ⟨⟨1895,2635,547,28669⟩,0xb40a7fd00000,1282176341862⟩⟩,
     ⟨81, ⟨⟨616,853,192,4888⟩,7246042890240,15095933357⟩, ⟨⟨2651,3686,769,40832⟩,543617725235200,4924236090842⟩⟩]
  | .h2800 =>
    [⟨0, ⟨⟨58,80,17,503⟩,6215172096,1227093⟩, ⟨⟨241,335,70,3607⟩,416374063104,344250867⟩⟩,
     ⟨1, ⟨⟨67,93,20,528⟩,9604431872,2228964⟩, ⟨⟨280,389,81,4036⟩,649184149504,622002556⟩⟩,
     ⟨2, ⟨⟨73,101,22,587⟩,12438470656,3108650⟩, ⟨⟨280,389,81,4450⟩,649184149504,622002556⟩⟩,
     ⟨4, ⟨⟨84,116,26,719⟩,19164561408,5468512⟩, ⟨⟨325,452,94,5301⟩,0xebc42c0000,1129274177⟩⟩,
     ⟨6, ⟨⟨96,133,30,841⟩,28613279744,9411251⟩, ⟨⟨397,552,116,6113⟩,1855024005120,2523691858⟩⟩,
     ⟨10, ⟨⟨122,169,38,1064⟩,57995165696,24161620⟩, ⟨⟨485,674,140,7810⟩,3343671623680,5543427992⟩⟩,
     ⟨16, ⟨⟨171,237,52,1310⟩,155191869440,90459259⟩, ⟨⟨656,912,194,10335⟩,8405942272000,18868434791⟩⟩,
     ⟨24, ⟨⟨208,288,64,1918⟩,280399708160,197963022⟩, ⟨⟨890,1237,263,13653⟩,20938983735296,63680038117⟩⟩,
     ⟨36, ⟨⟨241,334,76,4171⟩,442881015808,363216208⟩, ⟨⟨846,1177,251,23628⟩,18044378677248,52336361555⟩⟩,
     ⟨54, ⟨⟨417,577,129,3409⟩,2243231744000,3158702492⟩, ⟨⟨1557,2166,459,26437⟩,0x658b06900000,595336955222⟩⟩,
     ⟨81, ⟨⟨564,782,178,5237⟩,5617949081600,10765253509⟩, ⟨⟨2342,3257,695,37625⟩,381495224041472,3056207072401⟩⟩]
  | .h2900 =>
    [⟨0, ⟨⟨54,75,16,459⟩,5084807168,957077⟩, ⟨⟨208,289,59,2996⟩,263771914240,188037891⟩⟩,
     ⟨1, ⟨⟨61,84,18,516⟩,7237009408,1493513⟩, ⟨⟨241,335,70,3341⟩,416374063104,344250867⟩⟩,
     ⟨2, ⟨⟨64,89,19,610⟩,8365015040,1866743⟩, ⟨⟨253,352,72,3719⟩,473877446656,412256635⟩⟩,
     ⟨4, ⟨⟨84,116,26,628⟩,19164561408,5468512⟩, ⟨⟨325,452,94,4417⟩,0xebc42c0000,1129274177⟩⟩,
     ⟨6, ⟨⟨96,133,30,737⟩,28613279744,9411251⟩, ⟨⟨360,501,105,5132⟩,1383041597440,1711611949⟩⟩,
     ⟨10, ⟨⟨128,177,39,904⟩,65782415360,28566713⟩, ⟨⟨485,675,140,6569⟩,3343671623680,5569859382⟩⟩,
     ⟨16, ⟨⟨148,205,45,1430⟩,101033181184,50931776⟩, ⟨⟨593,825,173,8713⟩,6150084362240,12507204741⟩⟩,
     ⟨24, ⟨⟨171,237,52,2896⟩,155191869440,90459259⟩, ⟨⟨564,784,164,14625⟩,5280188334080,10186247915⟩⟩,
     ⟨36, ⟨⟨280,388,88,2375⟩,690965446656,657571316⟩, ⟨⟨1090,1516,321,15881⟩,38326569795584,143016000830⟩⟩,
     ⟨54, ⟨⟨593,821,188,2728⟩,6549464678400,13132884772⟩, ⟨⟨1814,2523,537,22682⟩,0xa10619640000,0xffe856d21a⟩⟩,
     ⟨81, ⟨⟨564,781,178,4736⟩,5617949081600,10721014375⟩, ⟨⟨2225,3095,660,32065⟩,327058085642240,2491104440193⟩⟩]
  | .h2950 =>
    [⟨0, ⟨⟨57,79,17,401⟩,5981601792,1179228⟩, ⟨⟨190,264,55,2742⟩,204603392000,133373011⟩⟩,
     ⟨1, ⟨⟨63,87,19,454⟩,8079278080,1737013⟩, ⟨⟨210,291,61,3100⟩,276307902464,197239731⟩⟩,
     ⟨2, ⟨⟨70,97,21,502⟩,10960502784,2641452⟩, ⟨⟨233,323,68,3439⟩,377887129600,299518730⟩⟩,
     ⟨4, ⟨⟨82,113,25,611⟩,17656184832,4885777⟩, ⟨⟨263,365,76,4152⟩,538134446080,482812069⟩⟩,
     ⟨5, ⟨⟨86,119,26,680⟩,20190855168,5931589⟩, ⟨⟨267,371,79,4676⟩,573046784000,524154366⟩⟩,
     ⟨6, ⟨⟨92,127,28,736⟩,24752685056,7713813⟩, ⟨⟨311,432,91,4819⟩,895738707968,952519333⟩⟩,
     ⟨10, ⟨⟨117,162,36,938⟩,50775982080,20261980⟩, ⟨⟨360,500,105,6457⟩,1383041597440,1700679003⟩⟩,
     ⟨16, ⟨⟨152,210,47,1281⟩,110731722752,56864480⟩, ⟨⟨477,662,139,8611⟩,3204474470400,5203785784⟩⟩,
     ⟨18, ⟨⟨146,202,44,1824⟩,96396902400,47762018⟩, ⟨⟨416,578,117,12867⟩,2071969136640,2944634929⟩⟩,
     ⟨24, ⟨⟨208,288,64,1628⟩,280399708160,197963022⟩, ⟨⟨635,882,186,11449⟩,7570694078464,16399828679⟩⟩,
     ⟨32, ⟨⟨214,296,65,3238⟩,302242856960,218719650⟩, ⟨⟨616,856,174,21716⟩,6723698688000,14142442253⟩⟩,
     ⟨54, ⟨⟨377,521,117,3414⟩,1663607242752,2110154682⟩, ⟨⟨1182,1642,341,22699⟩,48093513646080,193780511162⟩⟩,
     ⟨81, ⟨⟨563,779,173,4593⟩,5476835655680,10401501082⟩, ⟨⟨1729,2402,504,31993⟩,0x89d0bdc40000,893089263594⟩⟩]
  | .h2980 =>
    [⟨0, ⟨⟨57,79,17,386⟩,5981601792,1179228⟩, ⟨⟨190,264,55,2602⟩,204603392000,133373011⟩⟩,
     ⟨1, ⟨⟨63,87,19,438⟩,8079278080,1737013⟩, ⟨⟨210,291,61,2941⟩,276307902464,197239731⟩⟩,
     ⟨2, ⟨⟨70,97,21,485⟩,10960502784,2641452⟩, ⟨⟨233,323,68,3267⟩,377887129600,299518730⟩⟩,
     ⟨4, ⟨⟨82,113,25,590⟩,17656184832,4885777⟩, ⟨⟨263,365,76,3934⟩,538134446080,482812069⟩⟩,
     ⟨5, ⟨⟨86,119,26,656⟩,20190855168,5931589⟩, ⟨⟨267,371,79,4407⟩,573046784000,524154366⟩⟩,
     ⟨6, ⟨⟨92,127,28,710⟩,24752685056,7713813⟩, ⟨⟨311,432,91,4578⟩,895738707968,952519333⟩⟩,
     ⟨10, ⟨⟨117,162,36,908⟩,50775982080,20261980⟩, ⟨⟨360,500,105,6091⟩,1383041597440,1700679003⟩⟩,
     ⟨16, ⟨⟨152,210,47,1240⟩,110731722752,56864480⟩, ⟨⟨477,662,139,8133⟩,3204474470400,5203785784⟩⟩,
     ⟨18, ⟨⟨146,202,44,1738⟩,96396902400,47762018⟩, ⟨⟨416,578,117,11657⟩,2071969136640,2944634929⟩⟩,
     ⟨24, ⟨⟨208,288,64,1583⟩,280399708160,197963022⟩, ⟨⟨635,882,186,10829⟩,7570694078464,16399828679⟩⟩,
     ⟨32, ⟨⟨214,296,65,3070⟩,302242856960,218719650⟩, ⟨⟨616,856,174,19492⟩,6723698688000,14142442253⟩⟩,
     ⟨54, ⟨⟨377,521,117,3314⟩,1663607242752,2110154682⟩, ⟨⟨1182,1642,341,21429⟩,48093513646080,193780511162⟩⟩,
     ⟨81, ⟨⟨563,779,173,4477⟩,5476835655680,10401501082⟩, ⟨⟨1729,2402,504,30293⟩,0x89d0bdc40000,893089263594⟩⟩]
  | .h3000 =>
    [⟨0, ⟨⟨57,79,17,377⟩,5981601792,1179228⟩, ⟨⟨190,264,55,2518⟩,204603392000,133373011⟩⟩,
     ⟨1, ⟨⟨63,87,19,428⟩,8079278080,1737013⟩, ⟨⟨210,291,61,2846⟩,276307902464,197239731⟩⟩,
     ⟨2, ⟨⟨70,97,21,474⟩,10960502784,2641452⟩, ⟨⟨233,323,68,3163⟩,377887129600,299518730⟩⟩,
     ⟨4, ⟨⟨82,113,25,577⟩,17656184832,4885777⟩, ⟨⟨263,365,76,3803⟩,538134446080,482812069⟩⟩,
     ⟨5, ⟨⟨86,119,26,642⟩,20190855168,5931589⟩, ⟨⟨267,371,79,4248⟩,573046784000,524154366⟩⟩,
     ⟨6, ⟨⟨92,127,28,695⟩,24752685056,7713813⟩, ⟨⟨311,432,91,4432⟩,895738707968,952519333⟩⟩,
     ⟨10, ⟨⟨117,162,36,889⟩,50775982080,20261980⟩, ⟨⟨360,500,105,5872⟩,1383041597440,1700679003⟩⟩,
     ⟨16, ⟨⟨152,210,47,1214⟩,110731722752,56864480⟩, ⟨⟨477,662,139,7848⟩,3204474470400,5203785784⟩⟩,
     ⟨18, ⟨⟨146,202,44,1686⟩,96396902400,47762018⟩, ⟨⟨416,578,117,10980⟩,2071969136640,2944634929⟩⟩,
     ⟨24, ⟨⟨208,288,64,1554⟩,280399708160,197963022⟩, ⟨⟨635,882,186,10459⟩,7570694078464,16399828679⟩⟩,
     ⟨32, ⟨⟨214,296,65,2969⟩,302242856960,218719650⟩, ⟨⟨616,856,174,18265⟩,6723698688000,14142442253⟩⟩,
     ⟨54, ⟨⟨377,521,117,3252⟩,1663607242752,2110154682⟩, ⟨⟨1182,1642,341,20670⟩,48093513646080,193780511162⟩⟩,
     ⟨81, ⟨⟨563,779,173,4403⟩,5476835655680,10401501082⟩, ⟨⟨1729,2402,504,29273⟩,0x89d0bdc40000,893089263594⟩⟩]
  | .h3050 =>
    [⟨0, ⟨⟨57,79,17,357⟩,5981601792,1179228⟩, ⟨⟨190,264,55,2334⟩,204603392000,133373011⟩⟩,
     ⟨1, ⟨⟨63,87,19,404⟩,8079278080,1737013⟩, ⟨⟨210,291,61,2637⟩,276307902464,197239731⟩⟩,
     ⟨2, ⟨⟨70,97,21,450⟩,10960502784,2641452⟩, ⟨⟨233,323,68,2935⟩,377887129600,299518730⟩⟩,
     ⟨4, ⟨⟨82,113,25,548⟩,17656184832,4885777⟩, ⟨⟨263,365,76,3517⟩,538134446080,482812069⟩⟩,
     ⟨5, ⟨⟨86,119,26,608⟩,20190855168,5931589⟩, ⟨⟨267,371,79,3902⟩,573046784000,524154366⟩⟩,
     ⟨6, ⟨⟨92,127,28,658⟩,24752685056,7713813⟩, ⟨⟨311,432,91,4112⟩,895738707968,952519333⟩⟩,
     ⟨10, ⟨⟨117,162,36,846⟩,50775982080,20261980⟩, ⟨⟨360,500,105,5400⟩,1383041597440,1700679003⟩⟩,
     ⟨16, ⟨⟨152,210,47,1157⟩,110731722752,56864480⟩, ⟨⟨477,662,139,7228⟩,3204474470400,5203785784⟩⟩,
     ⟨18, ⟨⟨146,202,44,1572⟩,96396902400,47762018⟩, ⟨⟨416,578,117,9616⟩,2071969136640,2944634929⟩⟩,
     ⟨24, ⟨⟨208,288,64,1489⟩,280399708160,197963022⟩, ⟨⟨635,882,186,9651⟩,7570694078464,16399828679⟩⟩,
     ⟨32, ⟨⟨214,296,65,2748⟩,302242856960,218719650⟩, ⟨⟨616,856,174,15832⟩,6723698688000,14142442253⟩⟩,
     ⟨54, ⟨⟨377,521,117,3109⟩,1663607242752,2110154682⟩, ⟨⟨1182,1642,341,19025⟩,48093513646080,193780511162⟩⟩,
     ⟨81, ⟨⟨563,779,173,4234⟩,5476835655680,10401501082⟩, ⟨⟨1729,2402,504,27049⟩,0x89d0bdc40000,893089263594⟩⟩]
  | .h3100 =>
    [⟨0, ⟨⟨44,61,13,458⟩,2798387200,428950⟩, ⟨⟨137,191,38,2364⟩,75017486336,35709156⟩⟩,
     ⟨1, ⟨⟨47,65,14,600⟩,3407872000,552788⟩, ⟨⟨153,213,43,2663⟩,105135472640,55592342⟩⟩,
     ⟨2, ⟨⟨52,72,16,680⟩,4679270400,841239⟩, ⟨⟨171,238,48,2968⟩,146151047168,86226612⟩⟩,
     ⟨4, ⟨⟨63,87,19,808⟩,8079278080,1737013⟩, ⟨⟨208,290,58,3589⟩,260378460160,187629114⟩⟩,
     ⟨5, ⟨⟨70,97,21,809⟩,10960502784,2641452⟩, ⟨⟨239,333,67,3743⟩,395393892352,326459980⟩⟩,
     ⟨6, ⟨⟨76,105,23,856⟩,14043578368,3635193⟩, ⟨⟨254,354,72,4036⟩,478049206272,419800747⟩⟩,
     ⟨10, ⟨⟨99,137,30,1063⟩,30636769280,10343855⟩, ⟨⟨340,473,96,5131⟩,1137596432384,1327710081⟩⟩,
     ⟨16, ⟨⟨137,190,42,1292⟩,80832888832,37902732⟩, ⟨⟨443,617,127,6896⟩,2537151266816,3870016120⟩⟩,
     ⟨18, ⟨⟨131,181,39,2181⟩,69258444800,30680913⟩, ⟨⟨393,547,109,9578⟩,1729602519040,2335147916⟩⟩,
     ⟨24, ⟨⟨269,373,84,1280⟩,610154577920,559058208⟩, ⟨⟨738,1028,211,8858⟩,0xa9980180000,29591361675⟩⟩,
     ⟨32, ⟨⟨239,331,74,1974⟩,426141286400,345715284⟩, ⟨⟨772,1075,216,11547⟩,0xbee14380000,34787713530⟩⟩,
     ⟨54, ⟨⟨360,499,110,3229⟩,1432542248960,1751700680⟩, ⟨⟨1200,1672,344,17590⟩,50076691988480,206796824881⟩⟩]
  | .h3200 =>
    [⟨0, ⟨⟨44,61,13,386⟩,2798387200,428950⟩, ⟨⟨137,191,38,1959⟩,75017486336,35709156⟩⟩,
     ⟨1, ⟨⟨47,65,14,490⟩,3407872000,552788⟩, ⟨⟨153,213,43,2215⟩,105135472640,55592342⟩⟩,
     ⟨2, ⟨⟨52,72,16,557⟩,4679270400,841239⟩, ⟨⟨171,238,48,2480⟩,146151047168,86226612⟩⟩,
     ⟨4, ⟨⟨63,87,19,674⟩,8079278080,1737013⟩, ⟨⟨208,290,58,3020⟩,260378460160,187629114⟩⟩,
     ⟨5, ⟨⟨70,97,21,692⟩,10960502784,2641452⟩, ⟨⟨239,333,67,3208⟩,395393892352,326459980⟩⟩,
     ⟨6, ⟨⟨76,105,23,737⟩,14043578368,3635193⟩, ⟨⟨254,354,72,3460⟩,478049206272,419800747⟩⟩,
     ⟨10, ⟨⟨99,137,30,933⟩,30636769280,10343855⟩, ⟨⟨340,473,96,4452⟩,1137596432384,1327710081⟩⟩,
     ⟨16, ⟨⟨137,190,42,1162⟩,80832888832,37902732⟩, ⟨⟨443,617,127,5989⟩,2537151266816,3870016120⟩⟩,
     ⟨18, ⟨⟨131,181,39,1818⟩,69258444800,30680913⟩, ⟨⟨393,547,109,7693⟩,1729602519040,2335147916⟩⟩,
     ⟨24, ⟨⟨269,373,84,1220⟩,610154577920,559058208⟩, ⟨⟨738,1028,211,7963⟩,0xa9980180000,29591361675⟩⟩,
     ⟨32, ⟨⟨239,331,74,1817⟩,426141286400,345715284⟩, ⟨⟨772,1075,216,10113⟩,0xbee14380000,34787713530⟩⟩,
     ⟨54, ⟨⟨360,499,110,2967⟩,1432542248960,1751700680⟩, ⟨⟨1200,1672,344,15514⟩,50076691988480,206796824881⟩⟩]
  | .h3400 =>
    [⟨0, ⟨⟨44,61,13,299⟩,2798387200,428950⟩, ⟨⟨137,191,38,1493⟩,75017486336,35709156⟩⟩,
     ⟨1, ⟨⟨47,65,14,368⟩,3407872000,552788⟩, ⟨⟨153,213,43,1695⟩,105135472640,55592342⟩⟩,
     ⟨2, ⟨⟨52,72,16,419⟩,4679270400,841239⟩, ⟨⟨171,238,48,1908⟩,146151047168,86226612⟩⟩,
     ⟨4, ⟨⟨63,87,19,518⟩,8079278080,1737013⟩, ⟨⟨208,290,58,2342⟩,260378460160,187629114⟩⟩,
     ⟨5, ⟨⟨70,97,21,547⟩,10960502784,2641452⟩, ⟨⟨239,333,67,2544⟩,395393892352,326459980⟩⟩,
     ⟨6, ⟨⟨76,105,23,588⟩,14043578368,3635193⟩, ⟨⟨254,354,72,2745⟩,478049206272,419800747⟩⟩,
     ⟨10, ⟨⟨99,137,30,762⟩,30636769280,10343855⟩, ⟨⟨340,473,96,3586⟩,1137596432384,1327710081⟩⟩,
     ⟨16, ⟨⟨137,190,42,983⟩,80832888832,37902732⟩, ⟨⟨443,617,127,4830⟩,2537151266816,3870016120⟩⟩,
     ⟨18, ⟨⟨131,181,39,1395⟩,69258444800,30680913⟩, ⟨⟨393,547,109,5661⟩,1729602519040,2335147916⟩⟩,
     ⟨24, ⟨⟨269,373,84,1124⟩,610154577920,559058208⟩, ⟨⟨738,1028,211,6723⟩,0xa9980180000,29591361675⟩⟩,
     ⟨32, ⟨⟨239,331,74,1586⟩,426141286400,345715284⟩, ⟨⟨772,1075,216,8246⟩,0xbee14380000,34787713530⟩⟩,
     ⟨54, ⟨⟨360,499,110,2585⟩,1432542248960,1751700680⟩, ⟨⟨1200,1672,344,12766⟩,50076691988480,206796824881⟩⟩]
  | .h3555 =>
    [⟨0, ⟨⟨50,69,15,245⟩,4099932160,701658⟩, ⟨⟨122,169,35,1268⟩,54567370752,22700544⟩⟩,
     ⟨1, ⟨⟨56,77,17,282⟩,5752750080,1087341⟩, ⟨⟨141,196,41,1459⟩,84641579008,41100650⟩⟩,
     ⟨2, ⟨⟨58,80,17,333⟩,6215172096,1227093⟩, ⟨⟨148,205,42,1653⟩,95960170496,48317762⟩⟩,
     ⟨4, ⟨⟨73,101,22,396⟩,12438470656,3108650⟩, ⟨⟨189,262,55,2030⟩,202217881600,130167655⟩⟩,
     ⟨5, ⟨⟨78,108,23,442⟩,14874050560,3975609⟩, ⟨⟨203,282,58,2204⟩,246690611200,171576630⟩⟩,
     ⟨6, ⟨⟨84,116,26,472⟩,19164561408,5468512⟩, ⟨⟨208,289,59,2419⟩,263771914240,188037891⟩⟩,
     ⟨10, ⟨⟨106,147,32,636⟩,37385666560,13594640⟩, ⟨⟨267,371,79,3259⟩,573046784000,524154366⟩⟩,
     ⟨16, ⟨⟨141,195,44,861⟩,89201049600,42666368⟩, ⟨⟨360,500,105,4380⟩,1383041597440,1700679003⟩⟩,
     ⟨18, ⟨⟨124,171,38,1354⟩,60131901440,25087376⟩, ⟨⟨282,392,79,7399⟩,647128678400,625249766⟩⟩,
     ⟨32, ⟨⟨239,330,74,1462⟩,426141286400,342375034⟩, ⟨⟨582,808,165,7614⟩,5689291046912,11274483946⟩⟩]
  | .h4000 =>
    [⟨0, ⟨⟨37,51,11,205⟩,1703936000,216872⟩, ⟨⟨101,140,28,866⟩,30431510528,10519447⟩⟩,
     ⟨1, ⟨⟨44,61,13,236⟩,2798387200,428950⟩, ⟨⟨111,154,30,1016⟩,39462109184,15012021⟩⟩,
     ⟨2, ⟨⟨50,69,15,269⟩,4099932160,701658⟩, ⟨⟨128,178,36,1151⟩,61978705920,27365980⟩⟩,
     ⟨4, ⟨⟨61,84,18,344⟩,7237009408,1493513⟩, ⟨⟨171,238,48,1445⟩,146151047168,86226612⟩⟩,
     ⟨5, ⟨⟨67,93,20,374⟩,9604431872,2228964⟩, ⟨⟨172,239,48,1586⟩,148052115456,87388892⟩⟩,
     ⟨6, ⟨⟨67,93,20,439⟩,9604431872,2228964⟩, ⟨⟨180,250,50,1740⟩,168877096960,104120721⟩⟩,
     ⟨10, ⟨⟨96,133,30,536⟩,28613279744,9411251⟩, ⟨⟨253,352,70,2311⟩,463835234304,403341966⟩⟩,
     ⟨18, ⟨⟨138,191,43,824⟩,83595100160,39238708⟩, ⟨⟨352,490,98,3492⟩,1248242958336,1510758854⟩⟩,
     ⟨32, ⟨⟨203,281,63,1405⟩,262479544320,180754880⟩, ⟨⟨550,766,155,5530⟩,4781960069120,9047270849⟩⟩]
  | .h4800 =>
    [⟨0, ⟨⟨24,33,7,180⟩,489684992,40841⟩, ⟨⟨50,70,13,596⟩,3701211136,661273⟩⟩,
     ⟨2, ⟨⟨34,47,10,248⟩,1326448640,156979⟩, ⟨⟨74,103,20,807⟩,11955077120,3080759⟩⟩,
     ⟨5, ⟨⟨50,69,15,336⟩,4099932160,701658⟩, ⟨⟨111,155,30,1125⟩,39462109184,15324191⟩⟩,
     ⟨10, ⟨⟨70,97,21,559⟩,10960502784,2641452⟩, ⟨⟨155,216,41,1811⟩,104371585024,56031580⟩⟩,
     ⟨18, ⟨⟨118,163,37,719⟩,52800782336,21096205⟩, ⟨⟨267,372,72,2545⟩,534023503872,491959495⟩⟩,
     ⟨32, ⟨⟨182,252,55,1226⟩,185930350592,114923195⟩, ⟨⟨440,613,121,4035⟩,2408228061184,3649568203⟩⟩]
  | .h7745 =>
    [⟨0, ⟨⟨11,15,3,131⟩,55574528,2194⟩, ⟨⟨20,28,4,267⟩,230686720,17031⟩⟩,
     ⟨2, ⟨⟨21,29,6,154⟩,332136448,24733⟩, ⟨⟨38,53,9,387⟩,1568931840,211909⟩⟩,
     ⟨5, ⟨⟨34,47,10,235⟩,1326448640,156979⟩, ⟨⟨64,89,15,603⟩,7035944960,1564938⟩⟩,
     ⟨10, ⟨⟨54,75,16,386⟩,5084807168,957077⟩, ⟨⟨101,141,24,1013⟩,27099136000,9562298⟩⟩]
  | .h8000 =>
    [⟨0, ⟨⟨11,15,3,109⟩,55574528,2194⟩, ⟨⟨20,28,4,231⟩,230686720,17031⟩⟩,
     ⟨2, ⟨⟨21,29,6,143⟩,332136448,24733⟩, ⟨⟨38,53,9,357⟩,1568931840,211909⟩⟩,
     ⟨5, ⟨⟨34,47,10,222⟩,1326448640,156979⟩, ⟨⟨64,89,15,567⟩,7035944960,1564938⟩⟩,
     ⟨10, ⟨⟨54,75,16,368⟩,5084807168,957077⟩, ⟨⟨101,141,24,956⟩,27099136000,9562298⟩⟩]
  | .h14500 =>
    [⟨0, ⟨⟨6,8,1,46⟩,9699328,212⟩, ⟨⟨8,11,1,82⟩,17039360,517⟩⟩]
  | .h21448 =>
    [⟨0, ⟨⟨6,8,1,22⟩,9699328,212⟩, ⟨⟨8,11,1,38⟩,17039360,517⟩⟩]
  | .h24000 =>
    [⟨0, ⟨⟨6,8,1,20⟩,9699328,212⟩, ⟨⟨8,11,1,34⟩,17039360,517⟩⟩]
  | .h28300 =>
    [⟨0, ⟨⟨6,8,1,18⟩,9699328,212⟩, ⟨⟨8,11,1,30⟩,17039360,517⟩⟩]
  | .h32411 =>
    [⟨0, ⟨⟨4,5,1,14⟩,4456448,60⟩, ⟨⟨5,7,1,26⟩,6815744,147⟩⟩]
end P2_7
end
section
namespace P2_7
open P2 (K HighBand)
structure PrefixFees where
  loss : ℕ
  point : ℕ
  lowSeed : ℕ
  lowJet : ℕ
  fixedODE : ℕ
  content : ℕ
def fees : HighBand → PrefixFees
  | .h2366 => ⟨0xe6b3eaec27b59e,116861997479,876521492288411,0x56be1fb3444b08,36093253508147,0xa1fdd7428d118⟩
  | .h2380 => ⟨0xd7da5bf8c88f0f,120121004910,829961295151253,0x4de879ce710c0c,38156335697557,0xc1c5cf330d31a⟩
  | .h2400 => ⟨0xc6b4a89f175fc7,109202204960,799694610111234,0x485e6ef27fade1,38162053248458,0xaaaba8a2b00ec⟩
  | .h2420 => ⟨0xbc7c9b9657031f,104699174824,770778792970012,0x433817ba838782,38167770799362,0xa15a01828a7d0⟩
  | .h2440 => ⟨0xa5ba4c54fdb8f8,97123092498,722456501538907,0x3b18e334b1c1cb,38170629574814,0x8e58a8d23dde6⟩
  | .h2450 => ⟨0x9cb474b0b21856,93759998288,701000287653402,0x37a9848876641b,38173488350263,0x879f6e6222c34⟩
  | .h2460 => ⟨0x94bd4cafbb617f,90729212514,681214547626267,0x34959ba46895ec,38179205901170,0x81f63f920bf0e⟩
  | .h2480 => ⟨0x87404a1f4947c2,85195986838,645116119073289,0x2f308330a8a181,38184923452070,0x78ccafa1e700c⟩
  | .h2500 => ⟨0x758eb498217dff,83000086975,662025405704944,0x31c479e61e3971,0xf2c595875ec,0x47b26231210ba⟩
  | .h2520 => ⟨0x5e4b20e28b35c9,69011616860,669088697639264,0x317453bda290fd,20449002605676,0x5a87db516cf96⟩
  | .h2530 => ⟨0x5983f69b1fa65f,66032709527,644707023796535,0x2df5a9db6692cd,20450533209213,0x57533981600d0⟩
  | .h2540 => ⟨0x558b7831bf250a,63238370539,621976647446251,0x2ad19314510d11,20452063812747,0x5476965154836⟩
  | .h2550 => ⟨0x51f9a34669c6b7,60755120886,601353539775450,0x280f3de3a3e9b1,20453594416286,0x51e2f7f14a202⟩
  | .h2560 => ⟨0x4e84c65cce1f0e,58467108221,582209142378665,0x2594081cdb76ce,20455125019829,0x4f8cfd5140b56⟩
  | .h2570 => ⟨0x4b9e28b8080ee5,56373526110,564581807971278,9954786551412656,20457420925133,0x4d6b98b1381ea⟩
  | .h2585 => ⟨0x472aaf21fc6be2,53546576365,540325845824095,9125660097229378,20458186226900,0x4a8ce1b12c8ca⟩
  | .h2590 => ⟨0x45d57c0c17186e,52658248135,532742661592927,8874696388329827,20459716830439,0x49ab408128ff0⟩
  | .h2600 => ⟨0x439cbe4dc4f079,50970254110,518285818376782,8404625238494599,20459869890795,0x4801aa61224b4⟩
  | .h2601 => ⟨0x3b853ec4c81753,40999001950,509967540456296,8290466690667268,0xa412293d4cb,0x3a9ab650ec436⟩
  | .h2611 => ⟨0x39728e0660aa1c,39735374243,496535567039145,7860731024967260,0xa4154d94007,0x38ec2a30e57ba⟩
  | .h2621 => ⟨0x379a1a2f6154c2,38629285775,484531166942327,7486267955628802,0xa41b45d2563,974868506867322⟩
  | .h2640 => ⟨0x34fe7b6ef44fd9,36645832014,463064299533725,6840117752241147,0xa424b2d6711,931142149428774⟩
  | .h2670 => ⟨0x2ffea917c48294,33932729865,433219494399691,5988634705221924,0xa42e1fda8c4,875181275646198⟩
  | .h2700 => ⟨0x2c32fc093909bf,31629138521,407570050254289,5302914379007106,0xa43dd58c0f0,830440701945066⟩
  | .h2750 => ⟨0x275e48b17d4d87,28528772410,372306858653812,0xfb9c1fc0456d9,0xa44d8b3d91a,772383213031434⟩
  | .h2800 => ⟨0x2538de09cc6080,28080568800,355171717494870,0xe8fe110b23201,0xdbd1bc63251,637861062320844⟩
  | .h2900 => ⟨8211310618036248,21985174892,311688260461006,0xb1f1c7bb415a3,0xdd8f62edb28,552858659842848⟩
  | .h2950 => ⟨5779605417970943,12314607552,0xee2be809b958,0x7df0528da7cac,6697446031395,513713321237400⟩
  | .h2980 => ⟨5436736669042317,11736765360,0xe4b3000919da,0x74359e988b66f,6698445270597,492892057964352⟩
  | .h3000 => ⟨5241607407812057,11402680968,0xdf16cf08c0fd,0x6ea462987d7fa,6700943368600,480723593519778⟩
  | .h3050 => ⟨4808048251602143,10648967184,0xd25a7b07fa7c,0x62768f8ab1e4c,6703441466602,454901562246132⟩
  | .h3100 => ⟨0xc7502b3d30722,7490920973,0xd2908e0a77a5,0x625b531ead610,3531207081657,309090928848210⟩
  | .h3200 => ⟨0xa5cb1b9af72be,6025297867,0xb0511707dd41,0x44ff90ff37330,3536466905213,282086355503694⟩
  | .h3400 => ⟨0x82cdf0c1351dd,4421538731,0x882efd053a65,724019902369272,3540543268468,0xe1ed17038ed2⟩
  | .h3555 => ⟨0x4a422f35fa09b,1753633570,0x7be5c104169b,600049872150299,776330431965,0x7af82001efc0⟩
  | .h4000 => ⟨614847196277551,636562212,95856221147901,0xf56e7b7c9fc9,316305083107,76703300917566⟩
  | .h4800 => ⟨0xf647043590b5,289460748,68753635351992,74267057961282,170921398682,43014701489592⟩
  | .h7745 => ⟨690577758626885,16792623,0xede8701079c,7526287483595,9222203107,8782771920948⟩
  | .h8000 => ⟨623583651015993,12641632,0xca10b00c3ae,5699400605080,9653236886,8307624386166⟩
  | .h14500 => ⟨43982042210628,665546,2475880882196,124630598996,366856679,888504582978⟩
  | .h21448 => ⟨19521532348308,168462,1163365714284,27841155795,212139586,568898617878⟩
  | .h24000 => ⟨18370950873948,147204,0xf414000810,23193953813,218022042,556114379274⟩
  | .h28300 => ⟨0xfa96e003f24,126954,933249418956,18816293570,223645947,543330140670⟩
  | .h32411 => ⟨2627161033122,18700,485801067512,7907570234,14372295,202417111230⟩
structure PrefixBooks (b : HighBand) where
  loss : Finset K
  point : Finset K
  lowSeed : Finset K
  lowJet : Finset K
  fixedODE : Finset K
  content : Finset K
  loss_le : loss.card ≤ (fees b).loss
  point_le : point.card ≤ (fees b).point
  lowSeed_le : lowSeed.card ≤ (fees b).lowSeed
  lowJet_le : lowJet.card ≤ (fees b).lowJet
  fixedODE_le : fixedODE.card ≤ (fees b).fixedODE
  content_le : content.card ≤ (fees b).content
noncomputable def PrefixBooks.union {b} (B : PrefixBooks b) : Finset K := by
  classical exact B.loss ∪ B.point ∪ B.lowSeed ∪ B.lowJet ∪ B.fixedODE ∪ B.content
end P2_7
end
section
namespace P2_7
noncomputable section
open Polynomial
open P2 (HighBand AnchorModel AnchoredFamily K p node twist agreement)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark
  jetAt triangle slots shapeSum)
open K1_14_3 (Surface Parent)
open scoped BigOperators
def fullCutoff (s : Shape) := s.m * agreement - 1
def buffered (h r : ℕ) (s : Shape) := fullCutoff s - 2*h*r
structure BufferedPair (h : ℕ) (rows : Banks) (s : Stage) where
  free : Jet
  moving : Jet
  free_ne : free ≠ 0
  moving_ne : moving ≠ 0
  free_mem : free ∈ rows s.free.shape (buffered h s.reserve s.free.shape)
  moving_mem : moving ∈ rows s.moving.shape (buffered h s.reserve s.moving.shape)
  no_moving : K1_14_3.NoMovingCommon free moving
abbrev Pairs (b : HighBand) (h : ℕ) (rows : Banks) :=
  ∀ s ∈ stages b, BufferedPair h rows s
def BankPass (rows : Banks) (s : Shape) (q : Surface) : Prop :=
  ∀ P ∈ rows s (fullCutoff s), P ∈ q.asIdeal
def PairPass {h rows s} (pair : BufferedPair h rows s) (q : Surface) : Prop :=
  BankPass rows s.free.shape q ∧ BankPass rows s.moving.shape q ∧
    K1_14_3R.compatible pair.free pair.moving q
def MarkOn {u del} (M : AnchorModel u del) {Γ} (F : AnchoredFamily M Γ)
    (q : Surface) (γ : K) : Prop :=
  q.asIdeal ≤ RingHom.ker
    (eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
      (atX (F.scalar γ).derivative))
structure PrefixInventory (b : HighBand) {u del} (M : AnchorModel u del) {Γ}
    (F : AnchoredFamily M Γ) {rows : Banks} (pairs : Pairs b M.overhead.toNat rows) where
  books : PrefixBooks b
  parents : Finset Surface
  geometric : ∀ q ∈ parents, Parent q
  stage_pass : ∀ q ∈ parents, ∀ s (hs : s ∈ stages b), 0 < s.reserve →
    PairPass (pairs s hs) q
  terminal_pass : ∀ q ∈ parents, BankPass rows (terminal b).shape q
  covers : ∀ γ ∈ Γ, γ ∈ books.union ∨ ∃ q ∈ parents, MarkOn M F q γ
end
end P2_7
end
section
namespace P2_7_2
open P2 (agreement)
open K1_14 (Shape triangle shapeSum)
end P2_7_2
end
section
namespace P2_7_2_2
open Finset
open P2 (agreement)
open P2_7 (Bank Stage )
open K1_14 (Shape shapeSum triangle)
open K1_14_2_1 (twice_sum_linear)
def row (x y z : ℤ) (q n : ℕ) : ℤ :=
  (n : ℤ) * (x + y*q + z*((n : ℤ)-1))
def rising (x y z : ℤ) (n : ℕ) : ℤ :=
  (n : ℤ)*((n : ℤ)+1)*(3*x+2*(y+z)*((n : ℤ)-1))
def level (x y z : ℤ) (J n : ℕ) : ℤ :=
  3*(n : ℤ)*((J : ℤ)+1)*(2*(x+(y+z)*J)+y*((n : ℤ)-1))
def tailSum (f : ℕ → ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tailSum f k n + f (k+n)
end P2_7_2_2
end

end Merged_SilverBase

-- merged module GoldBranch7N2
section Merged_GoldBranch7N2
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_7_2
open P3 (agreement)
open K1_14 (Shape triangle shapeSum)
def cutoffCount (h r : ℕ) (s : Shape) : ℕ :=
  s.m * agreement - 2 * h * r
def rawWidth (h r : ℕ) (s : Shape) (q j : ℕ) : ℕ :=
  cutoffCount h r s + j - q * (131071 - h)
end P3_7_2
end
section
namespace P3_7_2
open Finset
open P3 (agreement p)
open P3_7 (Bank debit)
open K1_14 (Shape shapeSum triangle)
open K1_14_2_1 (twice_sum_linear)
open P2_7_2_2 (row)
open P2_7_2_2 (rising level tailSum)
def cut (s : Shape) (r lo mode : ℕ) : ℕ :=
  min (s.B+1) ((cutoffCount lo r s - 1 - (2*lo*mode-1)*s.J) / (131071-lo) + 1)
private def tailLength (s : Shape) (r lo mode q : ℕ) : ℕ :=
  min (min q s.J+1) ((rawWidth lo r s q 0 - 1) / (2*lo*mode-1) + 1)
private def total (s : Shape) (r lo mode : ℕ) (x y z : ℤ) : ℤ :=
  let k := cut s r lo mode
  rising x y z s.J + level x y z s.J (k-s.J) +
    6*tailSum (fun q => row x y z q (tailLength s r lo mode q)) k (s.B+1-k)
private def origin (s : Shape) (r : ℕ) (h : ℤ) : ℤ := (s.m : ℤ)*agreement - 2*h*r
private def leftTotal (s : Shape) (r lo mode : ℕ) : ℤ :=
  total s r lo mode (2*origin s r lo) (-2*(131071-(lo : ℤ))) (1-2*(lo : ℤ)*mode)
private def slopeTotal (s : Shape) (r lo mode : ℕ) : ℤ :=
  total s r lo mode (-4*(r : ℤ)) 2 (-2*(mode : ℤ))
def worstWidth (s : Shape) (r : ℕ) (h : ℤ) : ℤ :=
  origin s r h - (131071-h)*s.B
def leftSurplus (t : Bank) (r lo mode : ℕ) : ℤ :=
  (triangle t.shape.U : ℤ)*leftTotal t.shape r lo mode - 12*(debit lo t : ℤ)
def slopeSurplus (t : Bank) (r lo mode : ℕ) : ℤ :=
  (triangle t.shape.U : ℤ)*slopeTotal t.shape r lo mode - 24*((t.shape.U : ℤ)+1)*t.poleMoment
structure BankCertificate (lo r mode : ℕ) (t : Bank) : Prop where
  full_prefix : t.shape.J ≤ cut t.shape r lo mode
  width_left : 0 < worstWidth t.shape r lo
  width_slope : 2*r ≤ t.shape.B
  surplus_left : 0 < leftSurplus t r lo mode
  surplus_slope : 0 ≤ slopeSurplus t r lo mode
  seed_cap : t.shape.U < p
theorem checked {lo r mode : ℕ} {t : Bank} {k w z d : ℕ}
    (hcut : cut t.shape r lo mode = k) (hw : worstWidth t.shape r lo = (w : ℤ))
    (hz : leftSurplus t r lo mode = (z : ℤ))
    (hd : slopeSurplus t r lo mode = (d : ℤ))
    (hj : t.shape.J ≤ k) (hw' : 0 < w) (hs : 2*r ≤ t.shape.B)
    (hz' : 0 < z) (hc : t.shape.U < p) : BankCertificate lo r mode t :=
  ⟨hcut.symm ▸ hj, hw.symm ▸ Int.ofNat_lt.mpr hw', hs,
    hz.symm ▸ Int.ofNat_lt.mpr hz', hd.symm ▸ Int.natCast_nonneg _, hc⟩
end P3_7_2
end
section
namespace P3_7_2
open P3 (HighBand)
open P3_7 (Stage stages)
local notation "bank!" kk "," ww "," zz "," dd =>
  checked (k := kk) (w := ww) (z := zz) (d := dd)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
end P3_7_2
end

end Merged_GoldBranch7N2

-- merged module HighCore82258Stages
section Merged_HighCore82258Stages

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

section
namespace HighCore82258Stages
open Finset
open P3 (p)
open HighCore82258 (agreement cutoffCount rawWidth  gain)
open HighCore82258 (Bank debit)
open K1_14 (Shape shapeSum triangle)
open K1_14_2_1 (twice_sum_linear)
open P2_7_2_2 (row)
open P2_7_2_2 (rising level tailSum)
end HighCore82258Stages
end

end Merged_HighCore82258Stages

-- merged module HighCore82258StageReceipts
section Merged_HighCore82258StageReceipts

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace HighCore82258Stages

open HighCore82258
open K1_14 (Shape)
open P3 (p)

set_option quotPrecheck false

local notation "bank!" kk "," ww "," zz "," dd =>
  checked (k := kk) (w := ww) (z := zz) (d := dd)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)



end HighCore82258Stages

end Merged_HighCore82258StageReceipts

-- merged module HighCore82258Pairs
section Merged_HighCore82258Pairs

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

section
namespace HighCore82258
noncomputable section
open FrontCore82258 (AnchorModel AnchoredFamily)
open P1 (p)
open K1_14 (Shape Banks Jet FX triangle shapeSum seedHasse)
open K1_14_2 (UsesSeed)
open K1_14_2_1 (exists_layered)
open Polynomial Finset
open K1_14_3R (fixed_of_no_seed)
open P1_7_2 (eligible cutoff_total)
end
end HighCore82258
end


namespace HighCore82258
open FrontCore82258 (AnchorModel AnchoredFamily)
open K1_14 (Banks)


end HighCore82258

end Merged_HighCore82258Pairs

end ZMerged_HighCore82258Pairs
