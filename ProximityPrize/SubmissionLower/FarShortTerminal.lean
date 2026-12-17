import ProximityPrize.SubmissionLower.R6960TerminalReceipts

/-! Numerical and algebraic terminal rectangle certificates for agreement 179225 (`h ≥ 3579`). -/
-- Source: Research6970.FarTerminalArithmetic
section Z7000FarTerm0
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.FarShortTerminalArithmetic
abbrev agreement : ℕ := 179225
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)
structure RectArgs where
  U : Fin 2 → ℕ
  order : Fin 2 → ℕ
abbrev RectArgs.slots (v : RectArgs) (r : ℕ) := KoalaRect.rectSlots v.U v.order r
def RectArgs.Fits (v : RectArgs) (r : ℕ) : Prop :=
  r * v.order 0 ≤ v.U 0 ∧ r * v.order 1 ≤ v.U 1
theorem slots_eq_zero (v : RectArgs) (a : ℕ) (ha : ¬ v.Fits a) : v.slots a = 0 := by
  unfold RectArgs.Fits at ha
  unfold RectArgs.slots KoalaRect.rectSlots
  by_cases h₀ : a * v.order 0 ≤ v.U 0
  · have h₁ : v.U 1 + 1 ≤ a * v.order 1 := by omega
    rw [Nat.sub_eq_zero_of_le h₁, mul_zero]
  · have h₀' : v.U 0 + 1 ≤ a * v.order 0 := by omega
    rw [Nat.sub_eq_zero_of_le h₀', zero_mul]
def seedEnd (s : Shape) (v : RectArgs) (d R : ℕ) : ℕ :=
  P1_7_6.seedEnd {s with U := v.U 1} (v.order 1) d
    (P1_7_6.seedEnd {s with U := v.U 0} (v.order 0) d R)
open P1_7_6 (lt_seedEnd) in
theorem lt_rectEnd (s : Shape) (v : RectArgs) (d R a : ℕ) :
    a < seedEnd s v d R ↔ a < R ∧ v.Fits (a+d) := by
  unfold seedEnd RectArgs.Fits
  rw [lt_seedEnd, lt_seedEnd]
  tauto
def orderEnd (s : Shape) (E : ℕ) (v : RectArgs) : ℕ :=
  seedEnd s v 0 (s.B/E+1)
theorem orderEnd_pos (s : Shape) (E : ℕ) (v : RectArgs) : 0 < orderEnd s E v :=
  (lt_rectEnd s v 0 (s.B/E+1) 0).mpr ⟨Nat.succ_pos _, by simp [RectArgs.Fits]⟩
def seedQuad (_ : Shape) (v : RectArgs) (d : ℕ) : Quad :=
  let x : ℤ := (v.U 0 : ℤ) + 1 - d * (v.order 0 : ℤ)
  let y : ℤ := (v.U 1 : ℤ) + 1 - d * (v.order 1 : ℤ)
  Quad.ofLines (2*x) (-2*(v.order 0 : ℤ)) y (-(v.order 1 : ℤ))
theorem seedQuad_eq (s : Shape) (v : RectArgs) (d a : ℕ) (ha : v.Fits (a+d)) :
    (seedQuad s v d).eval a = 2*(v.slots (a+d) : ℤ) := by
  have h₀ : (a+d)*v.order 0 ≤ v.U 0 + 1 := ha.1.trans (Nat.le_succ _)
  have h₁ : (a+d)*v.order 1 ≤ v.U 1 + 1 := ha.2.trans (Nat.le_succ _)
  simp only [seedQuad, Quad.eval_ofLines, RectArgs.slots, KoalaRect.rectSlots, Nat.cast_mul,
    Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_add, Nat.cast_one]
  ring
def scaledDebit (v : RectArgs) (N P h : ℕ) : ℤ :=
  240*(KoalaRect.rectDebit h N P v.U : ℤ)
def width (s : Shape) (h q j t : ℕ) : ℤ :=
  (s.m*agreement : ℕ)+(j : ℤ)-(131071-(h : ℤ))*q-2*(h : ℤ)*t
def surplus (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) : ℤ :=
  (rectGain agreement h b.shape E v.U v.order : ℤ) - (rectDebit h b.nodeRows b.poleMoment v.U : ℤ)
def colEnd (s : Shape) (h t : ℕ) : ℕ :=
  linearEnd (2*h*t) (131071-h) (s.m*agreement) (s.B+1)
def edgeShift (s : Shape) (h t : ℕ) : ℕ :=
  2*h*t + (131071-h)*colEnd s h t + 1 - s.m*agreement
def innerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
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
def phaseBlock (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let c := seedQuad s v d
  intervalProduct c (innerQuad s h E d t) L (innerEnd s h E v d t R) +
    if colEnd s h t < s.B+1 then
      intervalProduct c (outerQuad s h t) L (outerEnd s h E v d t R)
    else 0
def blockSurplus (s : Shape) (N P h E : ℕ) (v : RectArgs) : ℤ :=
  (∑ t ∈ range (s.J+orderEnd s E v), (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) -
    scaledDebit v N P h
def BlockChecks (s : Shape) (N P h E : ℕ) (v : RectArgs) : Prop :=
  0 < blockSurplus s N P h E v ∧ blockSurplus s N P h E v ≤ blockSurplus s N P (h+1) E v
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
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
private theorem gain_convex (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    let f := fun h => (rectGain agreement h s E v.U v.order : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  simp only [rectGain, shapeSum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  let g := (q-j)/E
  let raw := fun k a => s.m*agreement+j-q*(131071-k)-2*k*(j+a)
  let A := fun k => (↑(∑ a ∈ range g, (v.slots a - v.slots (a+1))*raw k a : ℕ) : ℤ)
  let B := fun k => (↑(v.slots g*raw k g : ℕ) : ℤ)
  simp only [Nat.cast_add]
  change A (h+1) + B (h+1) + (A (h+1) + B (h+1)) ≤ A h + B h + (A (h+2) + B (h+2))
  rw [add_add_add_comm (A (h+1)), add_add_add_comm (A h)]
  apply add_le_add
  · simp only [A, Nat.cast_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    exact weighted_convex s h q j (j+a) (v.slots a - v.slots (a+1)) hh
  · exact weighted_convex s h q j (j+(q-j)/E) (v.slots ((q-j)/E)) hh
private theorem debit_affine (h : ℕ) (b : Bank) (v : RectArgs) :
    (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) =
      (rectDebit h b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+2) b.nodeRows b.poleMoment v.U : ℤ) := by
  simp only [rectDebit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring
private theorem surplus_convex (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    surplus (h+1) b E v + surplus (h+1) b E v ≤
      surplus h b E v + surplus (h+2) b E v := by
  have hg := gain_convex b.shape h E v hh
  have hd := debit_affine h b v
  dsimp only at hg
  unfold surplus
  omega
theorem strict_of_first_difference {lo h : ℕ} {b : Bank} {E : ℕ} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071)
    (hpos : 0 < surplus lo b E v) (hrise : surplus lo b E v ≤ surplus (lo+1) b E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  have hmon := rise_of_convex (f := fun h => surplus h b E v)
    (fun n hn => surplus_convex n b E v (by omega)) hl hrise
  have hsur := hpos.trans_le hmon.1
  unfold surplus at hsur
  omega
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)
def phase (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ t ∈ range (s.J + orderEnd s E v), ∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
    (v.slots (a+d) : ℤ) *
      ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)
private theorem position_phases (s : Shape) (h E : ℕ) (v : RectArgs) (q j : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => v.slots a
    let x := s.m*agreement+j-q*(131071-h)
    let g := (q-j)/E
    let f := fun d a => (c (a+d) : ℤ)*max 0 (width s h q j (j+a))
    (↑((∑ a ∈ range g, (c a - c (a+1))*(x-2*h*(j+a))) + c g*(x-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+0) ≤ q then f 0 a else 0) -
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+1) ≤ q then f 1 a else 0) := by
  dsimp only
  let g := (q-j)/E
  let f := fun d a => (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a))
  have step (a : ℕ) : v.slots (a+1) ≤ v.slots a :=
    rectSlots_antitone v.U v.order (by omega)
  have hdiff :
      (↑((∑ a ∈ range g, (v.slots a - v.slots (a+1)) *
          (s.m*agreement+j-q*(131071-h)-2*h*(j+a))) +
        v.slots g*(s.m*agreement+j-q*(131071-h)-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (g+1), f 0 a) - ∑ a ∈ range g, f 1 a := by
    rw [sum_range_succ, Nat.cast_add, Nat.cast_sum]
    rw [show (∑ a ∈ range g, f 0 a) + f 0 g - (∑ a ∈ range g, f 1 a) =
        ((∑ a ∈ range g, f 0 a) - (∑ a ∈ range g, f 1 a)) + f 0 g by ring,
      ← sum_sub_distrib]
    simp only [Nat.cast_mul, width_cast s h _ _ _ hh, f, Nat.add_zero]
    have hs (a : ℕ) :
        (↑(v.slots a - v.slots (a+1) : ℕ) : ℤ) =
          (v.slots a : ℤ) - v.slots (a+1) := Int.ofNat_sub (step a)
    simp only [hs, sub_mul]
  rw [hdiff]
  have hz (d a : ℕ) (ha : orderEnd s E v ≤ a) (hg : a+d ≤ g) : f d a = 0 := by
    have hcap : g ≤ s.B/E := Nat.div_le_div_right (by omega)
    have hab : a < s.B/E+1 := by omega
    have hfit : ¬ v.Fits (a+d) := by
      intro h
      have hmono (i : Fin 2) : (a+0)*v.order i ≤ (a+d)*v.order i :=
        Nat.mul_le_mul_right _ (by omega)
      have hf : v.Fits (a+0) := ⟨(hmono 0).trans h.1, (hmono 1).trans h.2⟩
      exact (not_lt_of_ge ha) ((lt_rectEnd s v 0 (s.B/E+1) a).mpr ⟨hab,hf⟩)
    simp [f, slots_eq_zero v _ hfit]
  have hdiv (a d : ℕ) : j+E*(a+d) ≤ q ↔ a+d ≤ g := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm (a+d) E]
    omega
  rw [sum_range_guard (g+1) _ (fun a ha hb => hz 0 a ha (by omega)),
    sum_range_guard g _ (fun a ha hb => hz 1 a ha (by omega))]
  have hzero (a : ℕ) : j+E*a ≤ q ↔ a ≤ g := by simpa using hdiv a 0
  simp only [hzero, Nat.add_zero, Nat.lt_succ_iff, Nat.add_one_le_iff, f]
private def phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
    if j + E*(a+d) ≤ q then
      (v.slots (a+d) : ℤ) * max 0 (width s h q j (j+a)) else 0
private theorem phaseQ_expand (s : Shape) (h E : ℕ) (v : RectArgs) (d q : ℕ) :
    (∑ j ∈ range (min q s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0) =
    ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0 := by
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hnot
  apply sum_eq_zero
  intro a _
  rw [ite_eq_right (by omega)]
private theorem gain_eq_phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phaseQ s h E v 0 - phaseQ s h E v 1 := by
  unfold rectGain shapeSum phaseQ
  push_cast only [Nat.cast_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← phaseQ_expand s h E v 0 q, ← phaseQ_expand s h E v 1 q, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range, Nat.lt_succ_iff] at hq hj
  exact position_phases s h E v q j hh he hq (hj.trans (min_le_left _ _))
private theorem phaseQ_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : phaseQ s h E v d = phase s h E v d := by
  have hR : orderEnd s E v-1+1 = orderEnd s E v := by
    exact Nat.sub_add_cancel (orderEnd_pos s E v)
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
theorem gain_eq_phases (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phase s h E v 0 - phase s h E v 1 := by
  rw [gain_eq_phaseQ s h E v hh he, phaseQ_eq, phaseQ_eq]
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)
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
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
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
theorem phaseBlock_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ)
    (hh : h ≤ 131071) (hj : s.J ≤ 131071-h) (he : 0 < E) :
    240*(∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
      (v.slots (a+d) : ℤ) *
        ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)) =
      phaseBlock s h E v d t := by
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let k := colEnd s h t
  let l := fun a => t-a+E*(a+d)
  let c := fun a => (v.slots (a+d) : ℤ)
  let inner := fun a => ∑ q ∈ Ico (l a) k, width s h q (t-a) t
  let outer := fun a =>
    if k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a then width s h k (t-a) t else 0
  let R₁ := innerEnd s h E v d t R
  let R₂ := outerEnd s h E v d t R
  have ht (a : ℕ) (ha : a < R) : a ≤ t :=
    (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
  have hcore (a : ℕ) : a < R₁ ↔ a < R ∧ v.Fits (a+d) ∧ l a < k := by
    simp only [R₁, innerEnd, lt_linearEnd, lt_rectEnd]
    constructor
    · rintro ⟨⟨ha,hv⟩,hk⟩
      exact ⟨ha,hv,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
    · rintro ⟨ha,hv,hk⟩
      exact ⟨⟨ha,hv⟩,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
  have hedge (a : ℕ) :
      a < R₂ ↔ a < R ∧ v.Fits (a+d) ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a := by
    simp only [R₂, outerEnd, lt_min_iff, lt_linearEnd, lt_rectEnd]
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
      by_cases hv : v.Fits (a+d)
      · have hl : k ≤ l a := by
          by_contra! hl
          exact (Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
        simp [inner, Ico_eq_empty_of_le hl]
      · simp [c, slots_eq_zero v _ hv]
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
        by_cases hv : v.Fits (a+d)
        · have hbound : ¬(k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a) :=
            fun ⟨_,hl,hs⟩ => (Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
          simp only [outer, ite_eq_right hbound, mul_zero]
        · simp [c, slots_eq_zero v _ hv]
      · intro a ha
        obtain ⟨haR,hv,hl,hs⟩ := (hedge a).mp (mem_Ico.mp ha).2
        rw [normalize, seedQuad_eq s v d a hv, ← outerQuad_eq s h t a hh (ht a haR)]
        simp only [outer, hk, hl, hs, and_self, ite_true]
        rfl
    · simp [outer, hk]
  change _ = intervalProduct _ _ L R₁ + if k < s.B+1 then intervalProduct _ _ L R₂ else 0
  rw [hsplit, mul_add, ho, ← intervalProduct_eq (seedQuad s v d) (innerQuad s h E d t), ← hi]
  ring
theorem blockSurplus_eq (b : HighCore82258.Bank) (h E : ℕ) (v : RectArgs)
    (hh : h ≤ 131071) (hj : b.shape.J ≤ 131071-h) (he : 0 < E) :
    blockSurplus b.shape b.nodeRows b.poleMoment h E v = 240*surplus h b E v := by
  unfold blockSurplus scaledDebit surplus
  rw [gain_eq_phases b.shape h E v hh he, mul_sub]
  congr 1
  unfold phase
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [phaseBlock_eq _ _ _ _ _ _ hh hj he, phaseBlock_eq _ _ _ _ _ _ hh hj he]
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
def bankCore (s : Shape) (h E : ℕ) (v : RectArgs) (d k : ℕ) : Core :=
  let D : ℤ := (131071-h : ℕ)
  let p : ℤ := (E-1 : ℕ)
  let w : ℤ := (E*d : ℕ)
  ⟨k,E*d,E-1,seedEnd s v d (orderEnd s E v),seedQuad s v d,
    ⟨(k : ℤ)-w,-p⟩, ⟨2*(s.m*agreement : ℕ)-D*(w+k-1),-2-D*p⟩,
    2-4*(h : ℤ)-D⟩
def outerPart (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  if colEnd s h t < s.B+1 then
    intervalProduct (seedQuad s v d) (outerQuad s h t) (t-s.J)
      (outerEnd s h E v d t (min t (orderEnd s E v-1)+1))
  else 0
private theorem diagonal_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t k : ℕ) (hk : colEnd s h t = k) :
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
    have hend := orderEnd_pos s E v
    have hp (a : ℕ) : a < R ↔ a ≤ t ∧ a < orderEnd s E v := by
      dsimp [R]
      omega
    ext a
    simp only [mem_Ico, mem_filter, mem_range, C, bankCore, innerEnd, lt_linearEnd, lt_rectEnd,
      hk, yStart]
    rw [hp]
    constructor
    · rintro ⟨hla,⟨⟨hat,haord⟩,hfit⟩,hcol⟩
      exact ⟨⟨haord,hfit⟩,hat,by omega,by omega⟩
    · rintro ⟨⟨haord,hfit⟩,hat,htj,hcol⟩
      exact ⟨by omega,⟨⟨hat,haord⟩,hfit⟩,by omega⟩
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
private theorem outer_sum (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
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
def groupValue (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) : ℤ :=
  if l < r then
    let C := bankCore s h E v d k
    corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l
  else 0
theorem groupValue_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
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
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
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
def runValue (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : ℤ :=
  let l := boundary s h n i
  let r := boundary s h n (i+1)
  let k := s.B+1-i
  groupValue s h E v 0 l r k - groupValue s h E v 1 l r k
def runRow (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : Row :=
  ⟨true,runValue s h E v n i,runValue s (h+1) E v n i⟩
private theorem run_sum (s : Shape) (h E : ℕ) (v : RectArgs) (n count : ℕ) (hc : count ≤ s.B+1)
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
theorem checks_of_runs (s : Shape) (N P h E : ℕ) (v : RectArgs) (n count : ℕ) (left next cost costNext : ℤ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : scan (runRow s h E v n) 0 count = ⟨true,left,next⟩)
    (hl : 6*scaledDebit v N P h = cost) (hr : 6*scaledDebit v N P (h+1) = costNext)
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
end Lower6960.FarShortTerminalArithmetic
end
section
namespace Lower6960.FarShortTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart prefixProduct)
open P1_7_6_4 (Line Cubic Core windowCubic prefixCubic cubicInterval corePrefix)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan joinRows)

private abbrev ZN := ℕ × ℕ
private def znVal (x : ZN) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)
private def znNat (n : ℕ) : ZN := (n, 0)
private def znNeg (x : ZN) : ZN := (x.2, x.1)
private def znAdd (a b : ZN) : ZN := (Nat.add a.1 b.1, Nat.add a.2 b.2)
private def znSub (a b : ZN) : ZN := (Nat.add a.1 b.2, Nat.add a.2 b.1)
private def znMul (a b : ZN) : ZN :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def znScale (k : ℕ) (a : ZN) : ZN := (Nat.mul k a.1, Nat.mul k a.2)
private def znBeq (a : ZN) (z : ℕ) : Bool := Nat.beq a.1 (Nat.add a.2 z)

private theorem znNat_val (n : ℕ) : znVal (znNat n) = (n : ℤ) := by unfold znVal znNat; simp
private theorem znNeg_val (x : ZN) : znVal (znNeg x) = -znVal x := by unfold znVal znNeg; ring
private theorem znAdd_val (a b : ZN) : znVal (znAdd a b) = znVal a + znVal b := by
  unfold znVal znAdd; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem znSub_val (a b : ZN) : znVal (znSub a b) = znVal a - znVal b := by
  unfold znVal znSub; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem znMul_val (a b : ZN) : znVal (znMul a b) = znVal a * znVal b := by
  unfold znVal znMul; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
private theorem znScale_val (k : ℕ) (a : ZN) : znVal (znScale k a) = (k : ℤ) * znVal a := by
  unfold znVal znScale; simp only [Nat.mul_eq, Nat.cast_mul]; ring
private theorem znBeq_eq {a : ZN} {z : ℕ} (h : znBeq a z = true) : znVal a = (z : ℤ) := by
  unfold znBeq at h; have he := Nat.eq_of_beq_eq_true h
  unfold znVal; simp only [Nat.add_eq] at he; omega

private def mnN (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)
private theorem mnN_eq (x y : ℕ) : mnN x y = min x y := by unfold mnN; simp only [Nat.sub_eq]; omega
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private def linEndN (base step bound cap : ℕ) : ℕ :=
  cond (Nat.blt base bound)
    (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
    0

private theorem linEndN_eq (base step bound cap : ℕ) :
    linEndN base step bound cap = linearEnd base step bound cap := by
  unfold linEndN linearEnd
  by_cases h1 : base < bound
  · rw [Nat.blt_eq.mpr h1, Bool.cond_true, ite_eq_left h1]
    by_cases h2 : step = 0
    · subst h2; simp
    · have hb : Nat.beq step 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h2
      rw [hb, Bool.cond_false, ite_eq_right h2, mnN_eq]; rfl
  · have hb : Nat.blt base bound = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h1
    rw [hb, Bool.cond_false, ite_eq_right h1]

private def seedEnd1N (U v d R : ℕ) : ℕ :=
  cond (Nat.beq v 0) R (mnN R (Nat.sub (Nat.add (Nat.div U v) 1) d))

private theorem seedEnd1N_eq (s : Shape) (v d R : ℕ) :
    seedEnd1N s.U v d R = P1_7_6.seedEnd s v d R := by
  unfold seedEnd1N P1_7_6.seedEnd
  by_cases hv : v = 0
  · subst hv; simp
  · have hb : Nat.beq v 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hv
    rw [hb, Bool.cond_false, ite_eq_right hv, mnN_eq]; rfl

private def seedEndN (U0 U1 o0 o1 d R : ℕ) : ℕ :=
  seedEnd1N U1 o1 d (seedEnd1N U0 o0 d R)

private theorem seedEndN_eq (s : Shape) (v : RectArgs) (d R : ℕ) :
    seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d R = seedEnd s v d R := by
  unfold seedEndN seedEnd
  rw [← seedEnd1N_eq {s with U := v.U 0}, ← seedEnd1N_eq {s with U := v.U 1}]

private structure ZLine where
  b : ZN
  s : ZN
private structure ZQuad where
  c : ZN
  l : ZN
  q : ZN
private structure ZCubic where
  c0 : ZN
  c1 : ZN
  c2 : ZN
  c3 : ZN

private def zLineVal (l : ZLine) : Line := ⟨znVal l.b, znVal l.s⟩
private def zQuadVal (q : ZQuad) : Quad := ⟨znVal q.c, znVal q.l, znVal q.q⟩
private def zCubicVal (p : ZCubic) : Cubic := ⟨znVal p.c0, znVal p.c1, znVal p.c2, znVal p.c3⟩

private def zQuadOfLines (x y z w : ZN) : ZQuad :=
  ⟨znMul x z, znAdd (znMul x w) (znMul y z), znMul y w⟩

private theorem zQuadOfLines_val (x y z w : ZN) :
    zQuadVal (zQuadOfLines x y z w) = Quad.ofLines (znVal x) (znVal y) (znVal z) (znVal w) := by
  simp only [zQuadVal, zQuadOfLines, Quad.ofLines, znMul_val, znAdd_val]

private def zLineSub (l r : ZLine) : ZLine := ⟨znSub l.b r.b, znSub l.s r.s⟩
private def zLineAddC (l : ZLine) (c : ZN) : ZLine := ⟨znAdd l.b c, l.s⟩
private def zLineScale (l : ZLine) (c : ZN) : ZLine := ⟨znMul c l.b, znMul c l.s⟩
private def zLineShift (l r : ZLine) (c : ZN) : ZLine :=
  ⟨znAdd l.b (znMul c r.b), znAdd l.s (znMul c r.s)⟩

private def zCubicLines (x y z : ZLine) : ZCubic :=
  let q := zQuadOfLines x.b x.s y.b y.s
  ⟨znMul q.c z.b, znAdd (znMul q.c z.s) (znMul q.l z.b),
   znAdd (znMul q.l z.s) (znMul q.q z.b), znMul q.q z.s⟩

private theorem zCubicLines_val (x y z : ZLine) :
    zCubicVal (zCubicLines x y z) = Cubic.lines (zLineVal x) (zLineVal y) (zLineVal z) := by
  simp only [zCubicVal, zCubicLines, Cubic.lines, zQuadOfLines, Quad.ofLines, zLineVal,
    znMul_val, znAdd_val]

private def zWindowCubic (L R xLine yLine : ZLine) (b d : ZN) : ZCubic :=
  let n := zLineSub R L
  let x := zLineShift xLine L b
  let y := zLineShift yLine L d
  let m := zLineAddC n (0, 1)
  let w := zLineAddC (zLineScale n (2, 0)) (0, 1)
  let f := zCubicLines n x y
  let g := zCubicLines n m (zLineShift (zLineScale x d) y b)
  let k := zCubicLines n m w
  let bd := znMul b d
  ⟨znAdd (znAdd (znScale 6 f.c0) (znScale 3 g.c0)) (znMul bd k.c0),
   znAdd (znAdd (znScale 6 f.c1) (znScale 3 g.c1)) (znMul bd k.c1),
   znAdd (znAdd (znScale 6 f.c2) (znScale 3 g.c2)) (znMul bd k.c2),
   znAdd (znAdd (znScale 6 f.c3) (znScale 3 g.c3)) (znMul bd k.c3)⟩

private theorem zWindowCubic_val (L R xLine yLine : ZLine) (b d : ZN) :
    zCubicVal (zWindowCubic L R xLine yLine b d) =
      windowCubic (zLineVal L) (zLineVal R) (zLineVal xLine) (zLineVal yLine) (znVal b) (znVal d) := by
  unfold zWindowCubic windowCubic
  have hsub : zLineVal (zLineSub R L) = (zLineVal R).sub (zLineVal L) := by
    simp [zLineVal, zLineSub, Line.sub, znSub_val]
  have hshx : zLineVal (zLineShift xLine L b) = (zLineVal xLine).shift (zLineVal L) (znVal b) := by
    simp [zLineVal, zLineShift, Line.shift, znAdd_val, znMul_val]
  have hshy : zLineVal (zLineShift yLine L d) = (zLineVal yLine).shift (zLineVal L) (znVal d) := by
    simp [zLineVal, zLineShift, Line.shift, znAdd_val, znMul_val]
  have hm : zLineVal (zLineAddC (zLineSub R L) (0, 1)) = ((zLineVal R).sub (zLineVal L)).addConst (-1) := by
    rw [← hsub]
    simp only [zLineVal, zLineAddC, Line.addConst, znAdd_val]
    congr 1
  have hw : zLineVal (zLineAddC (zLineScale (zLineSub R L) (2, 0)) (0, 1)) =
      (((zLineVal R).sub (zLineVal L)).scale 2).addConst (-1) := by
    rw [← hsub]
    simp only [zLineVal, zLineAddC, zLineScale, Line.addConst, Line.scale, znAdd_val, znMul_val]
    congr 1 <;> (simp only [znVal]; norm_num)
  have hxy : zLineVal (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b) =
      (((zLineVal xLine).shift (zLineVal L) (znVal b)).scale (znVal d)).shift
        ((zLineVal yLine).shift (zLineVal L) (znVal d)) (znVal b) := by
    rw [← hshx, ← hshy]; simp [zLineVal, zLineShift, zLineScale, Line.shift, Line.scale, znAdd_val, znMul_val]
  have hf := zCubicLines_val (zLineSub R L) (zLineShift xLine L b) (zLineShift yLine L d)
  have hg := zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0, 1))
    (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b)
  have hk := zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0, 1))
    (zLineAddC (zLineScale (zLineSub R L) (2, 0)) (0, 1))
  rw [hsub, hshx, hshy] at hf
  rw [hsub, hm, hxy] at hg
  rw [hsub, hm, hw] at hk
  dsimp only [zCubicVal] at hf hg hk ⊢
  have hf0 := congrArg Cubic.c0 hf; have hf1 := congrArg Cubic.c1 hf
  have hf2 := congrArg Cubic.c2 hf; have hf3 := congrArg Cubic.c3 hf
  have hg0 := congrArg Cubic.c0 hg; have hg1 := congrArg Cubic.c1 hg
  have hg2 := congrArg Cubic.c2 hg; have hg3 := congrArg Cubic.c3 hg
  have hk0 := congrArg Cubic.c0 hk; have hk1 := congrArg Cubic.c1 hk
  have hk2 := congrArg Cubic.c2 hk; have hk3 := congrArg Cubic.c3 hk
  dsimp only at hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3 hk0 hk1 hk2 hk3
  simp only [znAdd_val, znScale_val, znMul_val, Nat.cast_ofNat]
  rw [hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3, hk0, hk1, hk2, hk3]

private def zPrefixCubic (p : ZQuad) (q : ZCubic) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c0)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.c1) (znMul p.l q.c0))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.c2) (znMul p.l q.c1)) (znMul p.q q.c0))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.c q.c3) (znAdd (znMul p.l q.c2) (znMul p.q q.c1)))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znAdd (znMul p.l q.c3) (znMul p.q q.c2))
     let t5 := znMul (znScale (Nat.mul 5 tt) (Nat.mul 2 t, 1)) (znMul p.q q.c3)
     znAdd (znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4) t5)

private theorem zPrefixCubic_val (p : ZQuad) (q : ZCubic) (n : ℕ) :
    znVal (zPrefixCubic p q n) = prefixCubic (zQuadVal p) (zCubicVal q) n := by
  cases n with
  | zero => simp [zPrefixCubic, prefixCubic, znVal]
  | succ k =>
    have hne : Nat.beq (k + 1) 0 = false := rfl
    unfold zPrefixCubic prefixCubic zQuadVal zCubicVal
    rw [hne]; simp only [Bool.cond_false, znAdd_val, znScale_val, znMul_val]
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : 1 ≤ 2 * (k + 1) := by omega
    simp only [znVal, Nat.sub_eq, Nat.mul_eq]
    have h1' : k + 1 - 1 = k := by omega
    rw [h1']
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring

private def zPrefixProduct (p q : ZQuad) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.l) (znMul p.l q.c))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.q) (znMul p.l q.l)) (znMul p.q q.c))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.l q.q) (znMul p.q q.l))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znMul p.q q.q)
     znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4)

private theorem zPrefixProduct_val (p q : ZQuad) (n : ℕ) :
    znVal (zPrefixProduct p q n) = prefixProduct (zQuadVal p) (zQuadVal q) n := by
  cases n with
  | zero => simp [zPrefixProduct, prefixProduct, znVal]
  | succ k =>
    have hne : Nat.beq (k + 1) 0 = false := rfl
    unfold zPrefixProduct prefixProduct zQuadVal
    rw [hne]; simp only [Bool.cond_false, znAdd_val, znScale_val, znMul_val]
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : 1 ≤ 2 * (k + 1) := by omega
    simp only [znVal, Nat.sub_eq, Nat.mul_eq]
    have h1' : k + 1 - 1 = k := by omega
    rw [h1']
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring

private def zCubicInterval (p : ZQuad) (q : ZCubic) (l r : ℕ) : ZN :=
  cond (Nat.blt l r)
    (cond (Nat.beq l 0) (zPrefixCubic p q r) (znSub (zPrefixCubic p q r) (zPrefixCubic p q l)))
    (0, 0)

private theorem zCubicInterval_val (p : ZQuad) (q : ZCubic) (l r : ℕ) :
    znVal (zCubicInterval p q l r) = cubicInterval (zQuadVal p) (zCubicVal q) l r := by
  unfold zCubicInterval cubicInterval
  by_cases h : l < r
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h]
    by_cases hl : l = 0
    · subst hl; simp [zPrefixCubic_val]
    · have hb : Nat.beq l 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hl
      rw [hb, Bool.cond_false, ite_eq_right hl, znSub_val, zPrefixCubic_val, zPrefixCubic_val]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    rw [hb, Bool.cond_false, ite_eq_right h]; simp [znVal]

private def zIntervalProduct (p q : ZQuad) (l r : ℕ) : ZN :=
  cond (Nat.blt l r) (znSub (zPrefixProduct p q r) (zPrefixProduct p q l)) (0, 0)

private theorem zIntervalProduct_val (p q : ZQuad) (l r : ℕ) :
    znVal (zIntervalProduct p q l r) = intervalProduct (zQuadVal p) (zQuadVal q) l r := by
  unfold zIntervalProduct intervalProduct
  by_cases h : l < r
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h, znSub_val, zPrefixProduct_val, zPrefixProduct_val]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    rw [hb, Bool.cond_false, ite_eq_right h]; simp [znVal]

private def zSeedQuad (U0 U1 o0 o1 d : ℕ) : ZQuad :=
  let x : ZN := (Nat.add U0 1, Nat.mul d o0)
  let y : ZN := (Nat.add U1 1, Nat.mul d o1)
  zQuadOfLines (znScale 2 x) (0, Nat.mul 2 o0) y (0, o1)

private theorem zSeedQuad_val (s : Shape) (v : RectArgs) (d : ℕ) :
    zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d) = seedQuad s v d := by
  unfold zSeedQuad seedQuad
  rw [zQuadOfLines_val]
  congr 1 <;> (simp [znScale, znVal, Nat.add_eq, Nat.mul_eq]; try ring)

private def zCoreWindow (col off step cap : ℕ) (sd : ZQuad) (cl wl : ZLine) (ws : ZN) (x c : ℕ) : ZN :=
  let n := linEndN (Nat.add c off) (Nat.add step 1) col (mnN cap (Nat.sub x c))
  let b := linEndN (Nat.add x off) step (Nat.add col 1) n
  let L : ZLine := ⟨znNat c, (1, 0)⟩
  let fixed : ZLine := ⟨znNat x, (0, 0)⟩
  let falling : ZLine := ⟨(col, off), (0, step)⟩
  znAdd
    (zCubicInterval sd (zWindowCubic L fixed cl wl (0, 1) ws) 0 b)
    (zCubicInterval sd (zWindowCubic L falling cl wl (0, 1) ws) b n)

private theorem zCoreWindow_val (col off step cap : ℕ) (sd : ZQuad) (cl wl : ZLine) (ws : ZN) (x c : ℕ) :
    znVal (zCoreWindow col off step cap sd cl wl ws x c) =
      Core.window ⟨col, off, step, cap, zQuadVal sd, zLineVal cl, zLineVal wl, znVal ws⟩ x c := by
  unfold zCoreWindow Core.window Core.switchEnd Core.nonemptyEnd
  rw [znAdd_val, zCubicInterval_val, zCubicInterval_val, zWindowCubic_val, zWindowCubic_val]
  simp only [linEndN_eq, mnN_eq, Nat.add_eq, Nat.sub_eq]
  congr 2 <;> simp [zLineVal, znNat, znVal]

private def zGroupValue (m B J h E U0 U1 o0 o1 d l r k : ℕ) : ZN :=
  cond (Nat.blt l r)
    (let D := Nat.sub 131071 h
     let p := Nat.sub E 1
     let w := Nat.mul E d
     let oe := seedEndN U0 U1 o0 o1 0 (Nat.add (Nat.div B E) 1)
     let cap := seedEndN U0 U1 o0 o1 d oe
     let sd := zSeedQuad U0 U1 o0 o1 d
     let cl : ZLine := ⟨(k, w), (0, p)⟩
     let wl : ZLine := ⟨(Nat.mul 2 (Nat.mul m agreement), Nat.mul D (Nat.sub (Nat.add w k) 1)), (0, Nat.add 2 (Nat.mul D p))⟩
     let ws : ZN := (2, Nat.add (Nat.mul 4 h) D)
     let wr0 := zCoreWindow k w p cap sd cl wl ws r 0
     let wrJ := zCoreWindow k w p cap sd cl wl ws r (Nat.add J 1)
     let wl0 := zCoreWindow k w p cap sd cl wl ws l 0
     let wlJ := zCoreWindow k w p cap sd cl wl ws l (Nat.add J 1)
     let cpDiff := znSub (znSub wr0 wrJ) (znSub wl0 wlJ)
     let ce := linEndN (Nat.mul (Nat.mul 2 h) l) D (Nat.mul m agreement) (Nat.add B 1)
     let out :=
       cond (Nat.blt ce (Nat.add B 1))
         (let es := Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce)) 1) (Nat.mul m agreement)
          let oq : ZQuad := ⟨(Nat.mul 2 (Nat.add (Nat.mul m agreement) l),
              Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce))), (0, 2), (0, 0)⟩
          let R := Nat.add (mnN l (Nat.sub oe 1)) 1
          let oEnd := mnN (Nat.sub (Nat.add l 1) es)
            (linEndN (Nat.add l w) p (Nat.add ce 1) (seedEndN U0 U1 o0 o1 d R))
          zIntervalProduct sd oq (Nat.sub l J) oEnd)
         (0, 0)
     znAdd cpDiff (znScale 6 out))
    (0, 0)

private theorem zGroupValue_val (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hk : 1 ≤ E * d + k) :
    znVal (zGroupValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) d l r k) =
      groupValue s h E v d l r k := by
  unfold zGroupValue groupValue
  by_cases hlr : l < r
  · rw [Nat.blt_eq.mpr hlr, Bool.cond_true, ite_eq_left hlr]
    rw [znAdd_val, znSub_val, znSub_val, znSub_val, znScale_val,
      zCoreWindow_val, zCoreWindow_val, zCoreWindow_val, zCoreWindow_val]
    have hC : (⟨k, E * d, E - 1, seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
        (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (s.B / E + 1)),
        zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
        zLineVal ⟨(k, E * d), (0, E - 1)⟩,
        zLineVal ⟨(2 * (s.m * agreement), (131071 - h) * (E * d + k - 1)), (0, 2 + (131071 - h) * (E - 1))⟩,
        znVal (2, 4 * h + (131071 - h))⟩ : Core) = bankCore s h E v d k := by
      unfold bankCore orderEnd
      rw [seedEndN_eq s v 0, seedEndN_eq s v d, zSeedQuad_val s v d]
      congr 1
      · simp [zLineVal, znVal]
      · simp only [zLineVal, znVal]; congr 1
        · push_cast; rw [Nat.cast_sub hk]; push_cast; ring
        · push_cast; ring
      · simp [znVal]; ring
    have hCoreEq : ∀ x c,
        Core.window ⟨k, Nat.mul E d, Nat.sub E 1,
          seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
            (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (Nat.add (Nat.div s.B E) 1)),
          zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
          zLineVal ⟨(k, Nat.mul E d), (0, Nat.sub E 1)⟩,
          zLineVal ⟨(Nat.mul 2 (Nat.mul s.m agreement),
            Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add (Nat.mul E d) k) 1)),
            (0, Nat.add 2 (Nat.mul (Nat.sub 131071 h) (Nat.sub E 1)))⟩,
          znVal (2, Nat.add (Nat.mul 4 h) (Nat.sub 131071 h))⟩ x c =
        Core.window (bankCore s h E v d k) x c := by
      intro x c
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      rw [hC]
    rw [hCoreEq, hCoreEq, hCoreEq, hCoreEq]
    unfold corePrefix outerPart
    congr 1
    congr 1
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, linEndN_eq]
    have hce : linearEnd (2 * h * l) (131071 - h) (s.m * agreement) (s.B + 1) = colEnd s h l := rfl
    rw [hce]
    by_cases hlt : colEnd s h l < s.B + 1
    · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, ite_eq_left hlt, zIntervalProduct_val, zSeedQuad_val s v d]
      simp only [mnN_eq, linEndN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      rw [seedEndN_eq s v 0, seedEndN_eq s v d]
      congr 1
      · unfold zQuadVal outerQuad widthOrigin
        simp only [znVal, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        congr 1; ring
    · have hb : Nat.blt (colEnd s h l) (s.B + 1) = false := by
        simpa [Bool.eq_false_iff, Nat.blt_eq] using hlt
      rw [hb, Bool.cond_false, ite_eq_right hlt]; simp [znVal]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using hlr
    rw [hb, Bool.cond_false, ite_eq_right hlr]; simp [znVal]

private def zBoundary (m B h n i : ℕ) : ℕ :=
  cond (Nat.beq i 0) 0
    (linEndN (Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m agreement) n)

private theorem zBoundary_eq (s : Shape) (h n i : ℕ) :
    zBoundary s.m s.B h n i = boundary s h n i := by
  unfold zBoundary boundary
  by_cases hi : i = 0
  · subst hi; simp
  · have hb : Nat.beq i 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hi
    rw [hb, Bool.cond_false, ite_eq_right hi, linEndN_eq]; rfl

private def zRunValue (m B J h E U0 U1 o0 o1 n i : ℕ) : ZN :=
  let l := zBoundary m B h n i
  let r := zBoundary m B h n (Nat.add i 1)
  let k := Nat.sub (Nat.add B 1) i
  znSub (zGroupValue m B J h E U0 U1 o0 o1 0 l r k) (zGroupValue m B J h E U0 U1 o0 o1 1 l r k)

private theorem zRunValue_val (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) (hi : i < s.B + 1) :
    znVal (zRunValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n i) =
      runValue s h E v n i := by
  unfold zRunValue runValue
  rw [znSub_val, zBoundary_eq, zBoundary_eq, Nat.add_eq, Nat.sub_eq, Nat.add_eq,
    zGroupValue_val s h E v 0 _ _ _ (by omega),
    zGroupValue_val s h E v 1 _ _ _ (by omega)]

private def zScanLoop (m B J h E U0 U1 o0 o1 n : ℕ) : ℕ → ZN × ZN
  | 0 => ((0, 0), (0, 0))
  | k + 1 =>
    let prev := zScanLoop m B J h E U0 U1 o0 o1 n k
    (znAdd prev.1 (zRunValue m B J h E U0 U1 o0 o1 n k),
     znAdd prev.2 (zRunValue m B J (Nat.add h 1) E U0 U1 o0 o1 n k))

private theorem zScanLoop_val (s : Shape) (h E : ℕ) (v : RectArgs) (n count : ℕ) (hc : count ≤ s.B + 1) :
    znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).1 =
      (scan (runRow s h E v n) 0 count).base ∧
    znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).2 =
      (scan (runRow s h E v n) 0 count).slope ∧
    (scan (runRow s h E v n) 0 count).ok = true := by
  induction count with
  | zero => simp [zScanLoop, scan, znVal]
  | succ k ih =>
    obtain ⟨hb, hs, hok⟩ := ih (by omega)
    unfold zScanLoop scan P0_10_5.Row.add
    simp only [Nat.zero_add, runRow, znAdd_val, hb, hs, hok, Bool.and_self]
    exact ⟨by rw [zRunValue_val s h E v n k (by omega)],
           by rw [Nat.add_eq, zRunValue_val s (h + 1) E v n k (by omega)], trivial⟩

def checkScanN (s : Shape) (h E : ℕ) (v : RectArgs) (n count left next : ℕ) : Bool :=
  let res := zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count
  znBeq res.1 left && znBeq res.2 next

theorem checks_of_runs_fast (s : Shape) (N P h E : ℕ) (v : RectArgs) (n count left next cost costNext : ℕ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : checkScanN s h E v n count left next = true)
    (hl : 6*scaledDebit v N P h = (cost : ℤ)) (hr : 6*scaledDebit v N P (h+1) = (costNext : ℤ))
    (hp : cost < left) (hd : left+costNext ≤ next+cost) :
    BlockChecks s N P h E v := by
  unfold checkScanN at hs
  rw [Bool.and_eq_true] at hs
  have hval := zScanLoop_val s h E v n count hc
  have hscan : scan (runRow s h E v n) 0 count = ⟨true, (left : ℤ), (next : ℤ)⟩ := by
    cases hsc : scan (runRow s h E v n) 0 count with
    | mk ok base slope =>
      rw [hsc] at hval
      dsimp only at hval
      rw [hval.2.2, ← hval.1, ← hval.2.1, znBeq_eq hs.1, znBeq_eq hs.2]
  exact checks_of_runs s N P h E v n count (left : ℤ) (next : ℤ) (cost : ℤ) (costNext : ℤ)
    hn hc hJ hb hbNext hscan hl hr (by exact_mod_cast hp) (by exact_mod_cast hd)

end Lower6960.FarShortTerminalArithmetic
end
namespace Lower6960.FarShortTerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectGain rectDebit)
theorem strict_of_checks {lo h E : ℕ} {b : Bank} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071) (hf : lo+1 ≤ 131071)
    (hj : b.shape.J ≤ 131071 - (lo+1)) (he : 0 < E)
    (hc : BlockChecks b.shape b.nodeRows b.poleMoment lo E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  unfold BlockChecks at hc
  rw [blockSurplus_eq b lo E v (by omega) (by omega) he,
    blockSurplus_eq b (lo+1) E v hf hj he] at hc
  exact strict_of_first_difference hl hh (by omega) (by omega)
end Lower6960.FarShortTerminalArithmetic
end Z7000FarTerm0

-- Source: Research6969.FarTerminalChecks
section Z7000FarTerm1
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.FarShortTerminal
open FarShortTerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)

def terminalBank : P1_7.Bank := ⟨⟨4225,5920,1211,920817⟩,2178986634379264,32234019987393⟩

private theorem momentBlock0 : blockEstimate 5920 1211 1211 111 = 1366768900 := by decide +kernel
private theorem momentBlock1 : blockEstimate 5920 1211 1322 111 = 9268374052 := by decide +kernel
private theorem momentBlock2 : blockEstimate 5920 1211 1211 222 = 10635142952 :=
  block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3 : blockEstimate 5920 1211 1433 111 = 24581171593 := by decide +kernel
private theorem momentBlock4 : blockEstimate 5920 1211 1544 112 = 47393151260 := by decide +kernel
private theorem momentBlock5 : blockEstimate 5920 1211 1433 223 = 71974322853 :=
  block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6 : blockEstimate 5920 1211 1211 445 = 82609465805 :=
  block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7 : blockEstimate 5920 1211 1656 111 = 75905997280 := by decide +kernel
private theorem momentBlock8 : blockEstimate 5920 1211 1767 112 = 111945995980 := by decide +kernel
private theorem momentBlock9 : blockEstimate 5920 1211 1656 223 = 187851993260 :=
  block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem momentBlock10 : blockEstimate 5920 1211 1879 111 = 151612305190 := by decide +kernel
private theorem momentBlock11 : blockEstimate 5920 1211 1990 112 = 199236928660 := by decide +kernel
private theorem momentBlock12 : blockEstimate 5920 1211 1879 223 = 350849233850 :=
  block_append momentBlock10 momentBlock11 rfl rfl rfl
private theorem momentBlock13 : blockEstimate 5920 1211 1656 446 = 538701227110 :=
  block_append momentBlock9 momentBlock12 rfl rfl rfl
private theorem momentBlock14 : blockEstimate 5920 1211 1211 891 = 621310692915 :=
  block_append momentBlock6 momentBlock13 rfl rfl rfl
private theorem momentBlock15 : blockEstimate 5920 1211 2102 111 = 248007269512 := by decide +kernel
private theorem momentBlock16 : blockEstimate 5920 1211 2213 111 = 302554443403 := by decide +kernel
private theorem momentBlock17 : blockEstimate 5920 1211 2102 222 = 550561712915 :=
  block_append momentBlock15 momentBlock16 rfl rfl rfl
private theorem momentBlock18 : blockEstimate 5920 1211 2324 111 = 360855421311 := by decide +kernel
private theorem momentBlock19 : blockEstimate 5920 1211 2435 112 = 425054135184 := by decide +kernel
private theorem momentBlock20 : blockEstimate 5920 1211 2324 223 = 785909556495 :=
  block_append momentBlock18 momentBlock19 rfl rfl rfl
private theorem momentBlock21 : blockEstimate 5920 1211 2102 445 = 1336471269410 :=
  block_append momentBlock17 momentBlock20 rfl rfl rfl
private theorem momentBlock22 : blockEstimate 5920 1211 2547 111 = 479072734602 := by decide +kernel
private theorem momentBlock23 : blockEstimate 5920 1211 2658 112 = 538343023344 := by decide +kernel
private theorem momentBlock24 : blockEstimate 5920 1211 2547 223 = 1017415757946 :=
  block_append momentBlock22 momentBlock23 rfl rfl rfl
private theorem momentBlock25 : blockEstimate 5920 1211 2770 111 = 584659973004 := by decide +kernel
private theorem momentBlock26 : blockEstimate 5920 1211 2881 112 = 638131084752 := by decide +kernel
private theorem momentBlock27 : blockEstimate 5920 1211 2770 223 = 1222791057756 :=
  block_append momentBlock25 momentBlock26 rfl rfl rfl
private theorem momentBlock28 : blockEstimate 5920 1211 2547 446 = 2240206815702 :=
  block_append momentBlock24 momentBlock27 rfl rfl rfl
private theorem momentBlock29 : blockEstimate 5920 1211 2102 891 = 3576678085112 :=
  block_append momentBlock21 momentBlock28 rfl rfl rfl
private theorem momentBlock30 : blockEstimate 5920 1211 1211 1782 = 4197988778027 :=
  block_append momentBlock14 momentBlock29 rfl rfl rfl
private theorem momentBlock31 : blockEstimate 5920 1211 2993 111 = 676866927750 := by decide +kernel
private theorem momentBlock32 : blockEstimate 5920 1211 3104 111 = 717776023704 := by decide +kernel
private theorem momentBlock33 : blockEstimate 5920 1211 2993 222 = 1394642951454 :=
  block_append momentBlock31 momentBlock32 rfl rfl rfl
private theorem momentBlock34 : blockEstimate 5920 1211 3215 111 = 755369982114 := by decide +kernel
private theorem momentBlock35 : blockEstimate 5920 1211 3326 112 = 796908466032 := by decide +kernel
private theorem momentBlock36 : blockEstimate 5920 1211 3215 223 = 1552278448146 :=
  block_append momentBlock34 momentBlock35 rfl rfl rfl
private theorem momentBlock37 : blockEstimate 5920 1211 2993 445 = 2946921399600 :=
  block_append momentBlock33 momentBlock36 rfl rfl rfl
private theorem momentBlock38 : blockEstimate 5920 1211 3438 111 = 820876370820 := by decide +kernel
private theorem momentBlock39 : blockEstimate 5920 1211 3549 112 = 856254589008 := by decide +kernel
private theorem momentBlock40 : blockEstimate 5920 1211 3438 223 = 1677130959828 :=
  block_append momentBlock38 momentBlock39 rfl rfl rfl
private theorem momentBlock41 : blockEstimate 5920 1211 3661 111 = 873002475870 := by decide +kernel
private theorem momentBlock42 : blockEstimate 5920 1211 3772 112 = 902099885232 := by decide +kernel
private theorem momentBlock43 : blockEstimate 5920 1211 3661 223 = 1775102361102 :=
  block_append momentBlock41 momentBlock42 rfl rfl rfl
private theorem momentBlock44 : blockEstimate 5920 1211 3438 446 = 3452233320930 :=
  block_append momentBlock40 momentBlock43 rfl rfl rfl
private theorem momentBlock45 : blockEstimate 5920 1211 2993 891 = 6399154720530 :=
  block_append momentBlock37 momentBlock44 rfl rfl rfl
private theorem momentBlock46 : blockEstimate 5920 1211 3884 111 = 911748297264 := by decide +kernel
private theorem momentBlock47 : blockEstimate 5920 1211 3995 112 = 934444354704 := by decide +kernel
private theorem momentBlock48 : blockEstimate 5920 1211 3884 223 = 1846192651968 :=
  block_append momentBlock46 momentBlock47 rfl rfl rfl
private theorem momentBlock49 : blockEstimate 5920 1211 4107 111 = 937113835002 := by decide +kernel
private theorem momentBlock50 : blockEstimate 5920 1211 4218 112 = 953287997424 := by decide +kernel
private theorem momentBlock51 : blockEstimate 5920 1211 4107 223 = 1890401832426 :=
  block_append momentBlock49 momentBlock50 rfl rfl rfl
private theorem momentBlock52 : blockEstimate 5920 1211 3884 446 = 3736594484394 :=
  block_append momentBlock48 momentBlock51 rfl rfl rfl
private theorem momentBlock53 : blockEstimate 5920 1211 4330 111 = 949099089084 := by decide +kernel
private theorem momentBlock54 : blockEstimate 5920 1211 4441 112 = 958630813392 := by decide +kernel
private theorem momentBlock55 : blockEstimate 5920 1211 4330 223 = 1907729902476 :=
  block_append momentBlock53 momentBlock54 rfl rfl rfl
private theorem momentBlock56 : blockEstimate 5920 1211 4553 111 = 947704059510 := by decide +kernel
private theorem momentBlock57 : blockEstimate 5920 1211 4664 112 = 950472802608 := by decide +kernel
private theorem momentBlock58 : blockEstimate 5920 1211 4553 223 = 1898176862118 :=
  block_append momentBlock56 momentBlock57 rfl rfl rfl
private theorem momentBlock59 : blockEstimate 5920 1211 4330 446 = 3805906764594 :=
  block_append momentBlock55 momentBlock58 rfl rfl rfl
private theorem momentBlock60 : blockEstimate 5920 1211 3884 892 = 7542501248988 :=
  block_append momentBlock52 momentBlock59 rfl rfl rfl
private theorem momentBlock61 : blockEstimate 5920 1211 2993 1783 = 13941655969518 :=
  block_append momentBlock45 momentBlock60 rfl rfl rfl
private theorem momentBlock62 : blockEstimate 5920 1211 1211 3565 = 18139644747545 :=
  block_append momentBlock30 momentBlock61 rfl rfl rfl
private theorem momentBlock63 : blockEstimate 5920 1211 4776 111 = 932928746280 := by decide +kernel
private theorem momentBlock64 : blockEstimate 5920 1211 4887 111 = 920586578802 := by decide +kernel
private theorem momentBlock65 : blockEstimate 5920 1211 4776 222 = 1853515325082 :=
  block_append momentBlock63 momentBlock64 rfl rfl rfl
private theorem momentBlock66 : blockEstimate 5920 1211 4998 111 = 904929273780 := by decide +kernel
private theorem momentBlock67 : blockEstimate 5920 1211 5109 112 = 893842102608 := by decide +kernel
private theorem momentBlock68 : blockEstimate 5920 1211 4998 223 = 1798771376388 :=
  block_append momentBlock66 momentBlock67 rfl rfl rfl
private theorem momentBlock69 : blockEstimate 5920 1211 4776 445 = 3652286701470 :=
  block_append momentBlock65 momentBlock68 rfl rfl rfl
private theorem momentBlock70 : blockEstimate 5920 1211 5221 111 = 863453394510 := by decide +kernel
private theorem momentBlock71 : blockEstimate 5920 1211 5332 112 = 845242153392 := by decide +kernel
private theorem momentBlock72 : blockEstimate 5920 1211 5221 223 = 1708695547902 :=
  block_append momentBlock70 momentBlock71 rfl rfl rfl
private theorem momentBlock73 : blockEstimate 5920 1211 5444 111 = 808597231584 := by decide +kernel
private theorem momentBlock74 : blockEstimate 5920 1211 5555 112 = 783141377424 := by decide +kernel
private theorem momentBlock75 : blockEstimate 5920 1211 5444 223 = 1591738609008 :=
  block_append momentBlock73 momentBlock74 rfl rfl rfl
private theorem momentBlock76 : blockEstimate 5920 1211 5221 446 = 3300434156910 :=
  block_append momentBlock72 momentBlock75 rfl rfl rfl
private theorem momentBlock77 : blockEstimate 5920 1211 4776 891 = 6952720858380 :=
  block_append momentBlock69 momentBlock76 rfl rfl rfl
private theorem momentBlock78 : blockEstimate 5920 1211 5667 111 = 740360785002 := by decide +kernel
private theorem momentBlock79 : blockEstimate 5920 1211 5778 112 = 707539774704 := by decide +kernel
private theorem momentBlock80 : blockEstimate 5920 1211 5667 223 = 1447900559706 :=
  block_append momentBlock78 momentBlock79 rfl rfl rfl
private theorem momentBlock81 : blockEstimate 5920 1211 5890 111 = 658905902133 := by decide +kernel
private theorem momentBlock82 : blockEstimate 5920 1211 6001 112 = 620517044430 := by decide +kernel
private theorem momentBlock83 : blockEstimate 5920 1211 5890 223 = 1279422946563 :=
  block_append momentBlock81 momentBlock82 rfl rfl rfl
private theorem momentBlock84 : blockEstimate 5920 1211 5667 446 = 2727323506269 :=
  block_append momentBlock80 momentBlock83 rfl rfl rfl
private theorem momentBlock85 : blockEstimate 5920 1211 6113 111 = 570526606131 := by decide +kernel
private theorem momentBlock86 : blockEstimate 5920 1211 6224 112 = 530627463490 := by decide +kernel
private theorem momentBlock87 : blockEstimate 5920 1211 6113 223 = 1101154069621 :=
  block_append momentBlock85 momentBlock86 rfl rfl rfl
private theorem momentBlock88 : blockEstimate 5920 1211 6336 111 = 481383325912 := by decide +kernel
private theorem momentBlock89 : blockEstimate 5920 1211 6447 112 = 441254616315 := by decide +kernel
private theorem momentBlock90 : blockEstimate 5920 1211 6336 223 = 922637942227 :=
  block_append momentBlock88 momentBlock89 rfl rfl rfl
private theorem momentBlock91 : blockEstimate 5920 1211 6113 446 = 2023792011848 :=
  block_append momentBlock87 momentBlock90 rfl rfl rfl
private theorem momentBlock92 : blockEstimate 5920 1211 5667 892 = 4751115518117 :=
  block_append momentBlock84 momentBlock91 rfl rfl rfl
private theorem momentBlock93 : blockEstimate 5920 1211 4776 1783 = 11703836376497 :=
  block_append momentBlock77 momentBlock92 rfl rfl rfl
private theorem momentBlock94 : blockEstimate 5920 1211 6559 111 = 393978476179 := by decide +kernel
private theorem momentBlock95 : blockEstimate 5920 1211 6670 111 = 351848284876 := by decide +kernel
private theorem momentBlock96 : blockEstimate 5920 1211 6559 222 = 745826761055 :=
  block_append momentBlock94 momentBlock95 rfl rfl rfl
private theorem momentBlock97 : blockEstimate 5920 1211 6781 111 = 310998602665 := by decide +kernel
private theorem momentBlock98 : blockEstimate 5920 1211 6892 112 = 273964328527 := by decide +kernel
private theorem momentBlock99 : blockEstimate 5920 1211 6781 223 = 584962931192 :=
  block_append momentBlock97 momentBlock98 rfl rfl rfl
private theorem momentBlock100 : blockEstimate 5920 1211 6559 445 = 1330789692247 :=
  block_append momentBlock96 momentBlock99 rfl rfl rfl
private theorem momentBlock101 : blockEstimate 5920 1211 7004 111 = 233843762102 := by decide +kernel
private theorem momentBlock102 : blockEstimate 5920 1211 7115 112 = 199827449492 := by decide +kernel
private theorem momentBlock103 : blockEstimate 5920 1211 7004 223 = 433671211594 :=
  block_append momentBlock101 momentBlock102 rfl rfl rfl
private theorem momentBlock104 : blockEstimate 5920 1211 7227 111 = 164373137317 := by decide +kernel
private theorem momentBlock105 : blockEstimate 5920 1211 7338 112 = 134616406708 := by decide +kernel
private theorem momentBlock106 : blockEstimate 5920 1211 7227 223 = 298989544025 :=
  block_append momentBlock104 momentBlock105 rfl rfl rfl
private theorem momentBlock107 : blockEstimate 5920 1211 7004 446 = 732660755619 :=
  block_append momentBlock103 momentBlock106 rfl rfl rfl
private theorem momentBlock108 : blockEstimate 5920 1211 6559 891 = 2063450447866 :=
  block_append momentBlock100 momentBlock107 rfl rfl rfl
private theorem momentBlock109 : blockEstimate 5920 1211 7450 111 = 105308831935 := by decide +kernel
private theorem momentBlock110 : blockEstimate 5920 1211 7561 112 = 80931825058 := by decide +kernel
private theorem momentBlock111 : blockEstimate 5920 1211 7450 223 = 186240656993 :=
  block_append momentBlock109 momentBlock110 rfl rfl rfl
private theorem momentBlock112 : blockEstimate 5920 1211 7673 111 = 58250698002 := by decide +kernel
private theorem momentBlock113 : blockEstimate 5920 1211 7784 112 = 39943778210 := by decide +kernel
private theorem momentBlock114 : blockEstimate 5920 1211 7673 223 = 98194476212 :=
  block_append momentBlock112 momentBlock113 rfl rfl rfl
private theorem momentBlock115 : blockEstimate 5920 1211 7450 446 = 284435133205 :=
  block_append momentBlock111 momentBlock114 rfl rfl rfl
private theorem momentBlock116 : blockEstimate 5920 1211 7896 111 = 24352738340 := by decide +kernel
private theorem momentBlock117 : blockEstimate 5920 1211 8007 112 = 12816670636 := by decide +kernel
private theorem momentBlock118 : blockEstimate 5920 1211 7896 223 = 37169408976 :=
  block_append momentBlock116 momentBlock117 rfl rfl rfl
private theorem momentBlock119 : blockEstimate 5920 1211 8119 111 = 4768966384 := by decide +kernel
private theorem momentBlock120 : blockEstimate 5920 1211 8230 112 = 714906920 := by decide +kernel
private theorem momentBlock121 : blockEstimate 5920 1211 8119 223 = 5483873304 :=
  block_append momentBlock119 momentBlock120 rfl rfl rfl
private theorem momentBlock122 : blockEstimate 5920 1211 7896 446 = 42653282280 :=
  block_append momentBlock118 momentBlock121 rfl rfl rfl
private theorem momentBlock123 : blockEstimate 5920 1211 7450 892 = 327088415485 :=
  block_append momentBlock115 momentBlock122 rfl rfl rfl
private theorem momentBlock124 : blockEstimate 5920 1211 6559 1783 = 2390538863351 :=
  block_append momentBlock108 momentBlock123 rfl rfl rfl
private theorem momentBlock125 : blockEstimate 5920 1211 4776 3566 = 14094375239848 :=
  block_append momentBlock93 momentBlock124 rfl rfl rfl
private theorem momentBlock126 : blockEstimate 5920 1211 1211 7131 = 32234019987393 :=
  block_append momentBlock62 momentBlock125 rfl rfl rfl

private theorem momentChecked : momentEstimate 5920 1211 = 32234019987393 := momentBlock126

theorem bank_checked : P3_7_1.BankOK terminalBank :=
  P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) momentChecked

def witness : ℕ → RectArgs
  | 1 => ⟨![460408,460409],![0,1059252]⟩
  | 2 => ⟨![460408,460409],![0,1027154]⟩
  | 3 => ⟨![460408,460409],![0,996943]⟩
  | 4 => ⟨![460408,460409],![0,529626]⟩
  | 5 => ⟨![464033,456784],![0,329088]⟩
  | 6 => ⟨![467985,452832],![0,224478]⟩
  | 7 => ⟨![465907,454910],![0,162962]⟩
  | 8 => ⟨![468937,451880],![0,123709]⟩
  | 9 => ⟨![471811,449006],![0,97124]⟩
  | 10 => ⟨![474498,446319],![0,78282]⟩
  | 11 => ⟨![477007,443810],![0,64442]⟩
  | 12 => ⟨![485361,435456],![0,53975]⟩
  | 13 => ⟨![487526,433291],![0,45868]⟩
  | 14 => ⟨![489588,431229],![0,39460]⟩
  | 15 => ⟨![498192,422625],![0,34308]⟩
  | 16 => ⟨![500030,420787],![0,30104]⟩
  | 17 => ⟨![509072,411745],![0,26627]⟩
  | 18 => ⟨![517561,403256],![0,23721]⟩
  | 19 => ⟨![520391,400426],![0,21265]⟩
  | 20 => ⟨![530728,390089],![0,19172]⟩
  | 21 => ⟨![538590,382227],![0,17374]⟩
  | 22 => ⟨![543694,377123],![0,15818]⟩
  | 23 => ⟨![555995,364822],![0,14461]⟩
  | 24 => ⟨![562474,358343],![0,13272]⟩
  | 25 => ⟨![571824,348993],![0,12224]⟩
  | 26 => ⟨![581968,338849],![0,11295]⟩
  | 27 => ⟨![590017,330800],![0,10469]⟩
  | 28 => ⟨![599728,321089],![0,9730]⟩
  | 29 => ⟨![611361,309456],![0,9066]⟩
  | 30 => ⟨![615970,304847],![0,8468]⟩
  | 31 => ⟨![627482,293335],![0,7928]⟩
  | 32 => ⟨![638212,282605],![0,7437]⟩
  | 33 => ⟨![646916,273901],![0,6991]⟩
  | 34 => ⟨![652382,268435],![0,6584]⟩
  | 35 => ⟨![659956,260861],![0,6211]⟩
  | 36 => ⟨![668451,252366],![0,5869]⟩
  | 37 => ⟨![676442,244375],![0,5554]⟩
  | 38 => ⟨![683893,236924],![0,5265]⟩
  | 39 => ⟨![690956,229861],![0,4997]⟩
  | 40 => ⟨![697615,223202],![0,4749]⟩
  | 41 => ⟨![703906,216911],![0,4519]⟩
  | 42 => ⟨![709824,210993],![0,4306]⟩
  | 43 => ⟨![715468,205349],![0,4107]⟩
  | 44 => ⟨![720796,200021],![0,3922]⟩
  | 45 => ⟨![726013,194804],![0,3749]⟩
  | 46 => ⟨![732135,188682],![0,3587]⟩
  | 47 => ⟨![737556,183261],![0,3435]⟩
  | 48 => ⟨![742137,178680],![0,3293]⟩
  | 49 => ⟨![745644,175173],![0,3160]⟩
  | 50 => ⟨![747880,172937],![0,3034]⟩
  | 51 => ⟨![751690,169127],![0,2916]⟩
  | 52 => ⟨![755323,165494],![0,2805]⟩
  | 53 => ⟨![758878,161939],![0,2699]⟩
  | 54 => ⟨![762218,158599],![0,2600]⟩
  | 55 => ⟨![762940,157877],![0,2506]⟩
  | 56 => ⟨![766130,154687],![0,2417]⟩
  | 57 => ⟨![766840,153977],![0,2333]⟩
  | 58 => ⟨![767614,153203],![0,2253]⟩
  | 59 => ⟨![768428,152389],![0,2177]⟩
  | 60 => ⟨![767153,153664],![0,2105]⟩
  | 61 => ⟨![764046,156771],![0,2036]⟩
  | 62 => ⟨![755217,165600],![0,1971]⟩
  | 63 => ⟨![706433,214384],![0,1909]⟩
  | 64 => ⟨![662546,258271],![0,1849]⟩
  | 65 => ⟨![629966,290851],![0,1793]⟩
  | 66 => ⟨![604827,315990],![0,1739]⟩
  | 67 => ⟨![584931,335886],![0,1687]⟩
  | 68 => ⟨![568931,351886],![0,1638]⟩
  | 69 => ⟨![555738,365079],![0,1590]⟩
  | 70 => ⟨![544817,376000],![0,1545]⟩
  | 71 => ⟨![535628,385189],![0,1502]⟩
  | 72 => ⟨![527776,393041],![0,1460]⟩
  | 73 => ⟨![521095,399722],![0,1421]⟩
  | 74 => ⟨![460408,460409],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩
private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 1 (witness 1) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1212 50 665778889774800307540967760000 665782965874915154172700675200 665281554409268259303929980320 665281597150913452414508188800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 2 (witness 2) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1212 50 665778889774800307540967760000 665782965874915154172700675200 665281554409268259303929980320 665281597150913452414508188800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 3 (witness 3) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1212 50 665778889774800307540967760000 665782965874915154172700675200 665281554409268259303929980320 665281597150913452414508188800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 4 (witness 4) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1212 50 665778889774800307540967760000 665782965874915154172700675200 665281554409268259303929980320 665281597150913452414508188800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 5 (witness 5) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1213 50 665733710931137464344876190080 665737785665720552826345792960 665240333908989449140648060320 665240376650634642251226268800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 6 (witness 6) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1214 50 665591412226004901440528016960 665595485181514978885757304000 665101437572310001106164164000 665101480313955194216742372480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 7 (witness 7) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1214 50 665670974862883934982412563840 665675046701076423615401439360 665186689517921649908390340000 665186732259566843018968548480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 8 (witness 8) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1215 50 665531451003039772064039259840 665535520309977582324238085760 665053329856586875105476650400 665053372598232068216054858880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 9 (witness 9) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1216 50 665344860145480159072193272320 665348926453341358786935252480 664873594750893206957710419360 664873637492538400068288627840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 10 (witness 10) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1217 50 665122331654692406516389536000 665126394545343452642155972800 664658668909949333861146338720 664658711651594526971724547200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 11 (witness 11) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1218 50 664872448479430491102770956800 664876507601742600465600929280 664417074820446150420208068000 664417117562091343530786276480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 12 (witness 12) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1220 51 663774189905570525708991552000 663778240071652593632520492480 663327911493873358876957779360 663327954235518551987535987840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 13 (witness 13) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1221 51 663410551703241117635119549440 663414596982308591921633028480 662974189115232443762203731360 662974231856877636872781939840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 14 (witness 14) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1222 51 663035994781774282566079977600 663040034998756748956009713600 662609946318577765036328265120 662609989060222958146906473600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 15 (witness 15) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1224 51 661217107337899621093296426240 661221133829506586588974096320 660802138075378984603281040800 660802180817024177713859249280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 16 (witness 16) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1225 51 660759243824984650378189476480 660763264448566786381179701760 660355730474658772175323178400 660355773216303965285901386880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 17 (witness 17) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1227 51 658242368271308249915657423040 658246370800556004053365434240 657850956844267387756563703200 657850999585912580867141911680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 18 (witness 18) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1228 51 655411478460630506788018786560 655415460990372255292852263360 655032412106828142138612819360 655032454848473335249191027840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 19 (witness 19) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1230 51 654358494567745418199802686720 654362467358868267191576340480 653992275992079847049387091360 653992318733725040159965299840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 20 (witness 20) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1232 51 650119069133034295264676616960 650123013472325067156898057920 649765953272607724963785647520 649765996014252918074363856000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 21 (witness 21) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1233 51 646442472625498630051826385600 646446391767637268729776585920 646102594309786227718730589600 646102637051431420829308798080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 22 (witness 22) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1235 51 643843072691943598136999318400 643846972864719085433114457600 643516695653584724955602658720 643516738395229918066180867200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 23 (witness 23) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1237 51 636925530224432904123844304640 636929386149511609142108480640 636612710641668515082095863200 636612753383313708192674071680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 24 (witness 24) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1238 52 632893861544241378542567904000 632897690115025117427335488000 632594559656934195493130773920 632594602398579388603708982400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 25 (witness 25) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1240 52 626617216881324265441036824000 626621004950250156343962912000 626331480540911261218034197920 626331523282556454328612406400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 26 (witness 26) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1241 52 619188431909027533648786821600 619192172790609602960359087200 618916062838535405787730453920 618916105580180598898308662400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 27 (witness 27) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1243 52 612831737693915690508700084800 612835437684490799943581239680 612572645378513109213701776800 612572688120158302324279985280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 28 (witness 28) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1244 52 604624352022627282257902099200 604628000375482309765919889600 604378247738732838490631087520 604378290480378031601209296000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 29 (witness 29) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1246 52 594016221382179358984091712000 594019804100946807350259714240 593782931300940663186512979360 593782974042585856297091187840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 30 (witness 30) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1247 52 589570991569058222611943038080 589574544801348892809792078720 589350172688843948750097655200 589350215430489141860675863680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 31 (witness 31) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1248 52 577904756322352056856321651200 577908237923467251721273877760 577696057186902143706732996000 577696099928547336817311204480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 32 (witness 32) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1249 52 566281628222534964972283744800 566285038526945325130384517280 566084752737404508624158762400 566084795479049701734736970880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 33 (witness 33) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1251 52 556320528530477665157712045600 556323877367400682973756852640 556135093080157900100328531360 556135135821803093210906739840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 34 (witness 34) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1252 52 549818203600656619555622520960 549821511314551150971547668480 549643806719231577966647748000 549643849460876771077225956480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 35 (witness 35) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1253 52 540502956000212799174035274720 540506206243130944224494227680 540339212874161539369655379360 540339255615806732480233587840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 36 (witness 36) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1254 52 529628343624724895091302094720 529631527385311413647671261440 529474857526296822031572051360 529474900267942015142150259840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 37 (witness 37) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1255 53 518985313721603950762535204160 518988432459174082669712836800 518841708908955917704685200800 518841751650601110815263409280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 38 (witness 38) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1256 53 508700245422143851414797888000 508703301352941611235064761600 508566082938694055947194901920 508566125680339249057773110400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 39 (witness 39) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1257 53 498628956046698157310534571840 498631950518127206376508961760 498503887983405615454084179360 498503930725050808564662387840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 40 (witness 40) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1258 53 488846890577770805288262597120 488849825388072929487692590080 488730535023346727143060317600 488730577764991920253638526080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 41 (witness 41) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1259 53 479349679007187860617862658720 479352555925882887639137617440 479241665397734769606777939360 479241708139379962717356147840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 42 (witness 42) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1260 53 470188751247335750281070256000 470191572350090606938429440000 470088690072595640927965717920 470088732814240834038543926400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 43 (witness 43) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1261 53 461247162579828260764920374400 461249929238199322132958827680 461154736061764084165038613920 461154778803409277275616822400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 44 (witness 44) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1262 53 452622707447111591260949749440 452625421617081991463113272960 452537553559821113777708115360 452537596301466306888286323840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 45 (witness 45) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1263 53 444005475574711664830760159040 444008137386691547060542421760 443927278329761355639031113120 443927321071406548749609321600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 46 (witness 46) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1264 53 433677101119011484920804280320 433679700650311951173031956480 433605553412855799497759172000 433605596154500992608337380480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 47 (witness 47) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1265 53 424334565520553672011278169920 424337108619084420006871109280 424269375383135043444530259360 424269418124780236555108467840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt48 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 48 (witness 48) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1266 53 416295249811751454117720500160 416297744189473288302283806720 416236097128920927993626666400 416236139870566121104204874880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt49 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 49 (witness 49) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1267 53 410050607238348129431940844800 410053063475416756491811886400 409997193056582938633019106720 409997235798228131743597315200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt50 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 50 (witness 50) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1268 53 406026987200156994203968801920 406029418348846463458822126080 405979087431028951728816170400 405979130172674144839394378880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt51 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 51 (witness 51) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1269 53 399102897137486511640236963840 399105286316536833862834711680 399060215539892843620578141600 399060258281538036731156350080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt52 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 52 (witness 52) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1270 53 392415653298988424423560809600 392418001967425298770172256000 392377925730822120990416610720 392377968472467314100994819200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt53 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 53 (witness 53) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1271 53 385791872174470991382877864800 385794180752133770207693926560 385758923989587098024962991520 385758966731232291135541200000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt54 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 54 (witness 54) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1272 53 379496433933527699839025664000 379498704423976495940190336000 379467967584462230912553493920 379468010326107424023131702400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt55 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 55 (witness 55) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1274 54 378123059869501611840533890560 378125321116236366273363806400 378098863976698250543739741600 378098906718343443654317950080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt56 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 56 (witness 56) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1275 54 372030776163448915941678762720 372033000633890800856685564000 372010620654028089380077610400 372010663395673282490655818880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt57 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 57 (witness 57) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1277 54 370663227409968060692231652480 370665442801240326264326433120 370646868689036547985748829600 370646911430681741096327038080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt58 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 58 (witness 58) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1279 54 369169352395124260647096352800 369171558025000716809266812000 369156582910220890552822703520 369156625651866083663400912000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt59 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 59 (witness 59) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1281 54 367594637649346853791014312000 367596833108932623475870708320 367585223834389177077754799520 367585266576034370188333008000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt60 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 60 (witness 60) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1284 54 370050983060036259733958995200 370053191990972344339474992000 370044660656539449233140655520 370044703398184642343718864000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt61 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 61 (witness 61) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1288 54 375998743603998282914356273920 376000986487357327470985520640 375995250677356108340780115360 375995293419001301451358323840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt62 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 62 (witness 62) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1296 55 392575202033570830323480015360 392577541127129092383413668800 392574067907202390548735632800 392574110648847583659313841280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt63 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 63 (witness 63) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1305 55 475360226976608095210912252800 475363049638039751355979121280 475360210760403466264197244320 475360253502048659374775452800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt64 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 64 (witness 64) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1304 55 537075571012140953029567057920 537078754604035460691166756320 537074819882219764342316115360 537074862623864957452894323840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt65 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 65 (witness 65) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1303 55 575075093097136522873775588640 575078499362334556523807177760 575072305340839826443721811360 575072348082485019554300019840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt66 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 66 (witness 66) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1301 55 599844233129151493465797548160 599847784954525226429356394880 599838626976835298312565597600 599838669718480491423143806080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt67 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 67 (witness 67) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1300 55 616637165001773671731635112960 616640815914978534265860842880 616628207514466370864536659360 616628250256111563975114867840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt68 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 68 (witness 68) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1299 55 628340683824270714596357560320 628344404196979077356456897280 628327964216879785801931859360 628328006958524978912510067840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt69 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 69 (witness 69) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1297 55 636783370326954471284860377600 636787141162482368132527680000 636766665184488484293576009120 636766707926133677404154217600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt70 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 70 (witness 70) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1296 55 642946709594474825693437987200 642950517634532323634716309440 642925795179022295871448720800 642925837920667488982026929280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt71 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 71 (witness 71) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1295 55 647553556393983237984930135360 647557392577238452726441819200 647528301380137527313329071520 647528344121782720423907280000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt72 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 72 (witness 72) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1294 55 651070949732480022700811232960 651074807710277163745886450880 651041294352657580728245331360 651041337094302773838823539840
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt73 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 73 (witness 73) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1293 55 653759872737433639541712218880 653763747694331800208485405440 653725721852634525020802295200 653725764594279718131380503680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

private theorem receipt74 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    3579 74 (witness 74) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 1292 55 665281563379550554742007292800 665285495839437150539592955200 665281554409268259303929980320 665281597150913452414508188800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

theorem checked (i : Fin 75) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 3579 i.val (witness i.val) := by
  fin_cases i
  · change 0 < 0 at pos; omega
  · exact receipt1
  · exact receipt2
  · exact receipt3
  · exact receipt4
  · exact receipt5
  · exact receipt6
  · exact receipt7
  · exact receipt8
  · exact receipt9
  · exact receipt10
  · exact receipt11
  · exact receipt12
  · exact receipt13
  · exact receipt14
  · exact receipt15
  · exact receipt16
  · exact receipt17
  · exact receipt18
  · exact receipt19
  · exact receipt20
  · exact receipt21
  · exact receipt22
  · exact receipt23
  · exact receipt24
  · exact receipt25
  · exact receipt26
  · exact receipt27
  · exact receipt28
  · exact receipt29
  · exact receipt30
  · exact receipt31
  · exact receipt32
  · exact receipt33
  · exact receipt34
  · exact receipt35
  · exact receipt36
  · exact receipt37
  · exact receipt38
  · exact receipt39
  · exact receipt40
  · exact receipt41
  · exact receipt42
  · exact receipt43
  · exact receipt44
  · exact receipt45
  · exact receipt46
  · exact receipt47
  · exact receipt48
  · exact receipt49
  · exact receipt50
  · exact receipt51
  · exact receipt52
  · exact receipt53
  · exact receipt54
  · exact receipt55
  · exact receipt56
  · exact receipt57
  · exact receipt58
  · exact receipt59
  · exact receipt60
  · exact receipt61
  · exact receipt62
  · exact receipt63
  · exact receipt64
  · exact receipt65
  · exact receipt66
  · exact receipt67
  · exact receipt68
  · exact receipt69
  · exact receipt70
  · exact receipt71
  · exact receipt72
  · exact receipt73
  · exact receipt74
theorem positive {h : ℕ} (lo : 3579 ≤ h) (hi : h ≤ 3634) (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain 179225 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.FarShortTerminal
end Z7000FarTerm1
