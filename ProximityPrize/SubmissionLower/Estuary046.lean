-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary045

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DaleTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.FarDaleTerminalArithmetic
abbrev agreement : ℕ := 178469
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end
section
namespace Lower6960.FarDaleTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart prefixProduct)
open P1_7_6_4 (Line Cubic Core windowCubic prefixCubic cubicInterval corePrefix)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan)
private abbrev ZN := ℕ × ℕ
private def znVal (x : ZN) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)
private def znNat (n : ℕ) : ZN := (n, 0)
private def znAdd (a b : ZN) : ZN := (Nat.add a.1 b.1, Nat.add a.2 b.2)
private def znSub (a b : ZN) : ZN := (Nat.add a.1 b.2, Nat.add a.2 b.1)
private def znMul (a b : ZN) : ZN :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def znScale (k : ℕ) (a : ZN) : ZN := (Nat.mul k a.1, Nat.mul k a.2)
private def znBeq (a : ZN) (z : ℕ) : Bool := Nat.beq a.1 (Nat.add a.2 z)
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
private def linEndN (base step bound cap : ℕ) : ℕ :=
  cond (Nat.blt base bound)
    (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
    0
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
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
end Lower6960.FarDaleTerminalArithmetic
end
namespace Lower6960.FarDaleTerminalArithmetic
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
end Lower6960.FarDaleTerminalArithmetic
end Z7000FarTerm0
section Z7000FarTerm1
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.FarDaleTerminal
open FarDaleTerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def terminalBank : P1_7.Bank := ⟨⟨2303,3245,633,433506⟩,342009066291200,2806443835457⟩
private theorem momentBlock0 : blockEstimate 3245 633 633 60 = 121052365 := by decide +kernel
private theorem momentBlock1 : blockEstimate 3245 633 693 61 = 833716890 := by decide +kernel
private theorem momentBlock2 : blockEstimate 3245 633 633 121 = 954769255 :=
  block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3 : blockEstimate 3245 633 754 60 = 2169944155 := by decide +kernel
private theorem momentBlock4 : blockEstimate 3245 633 814 61 = 4203268867 := by decide +kernel
private theorem momentBlock5 : blockEstimate 3245 633 754 121 = 6373213022 :=
  block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6 : blockEstimate 3245 633 633 242 = 7327982277 :=
  block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7 : blockEstimate 3245 633 875 60 = 6670178575 := by decide +kernel
private theorem momentBlock8 : blockEstimate 3245 633 935 61 = 9902921353 := by decide +kernel
private theorem momentBlock9 : blockEstimate 3245 633 875 121 = 16573099928 :=
  block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem momentBlock10 : blockEstimate 3245 633 996 60 = 13302874645 := by decide +kernel
private theorem momentBlock11 : blockEstimate 3245 633 1056 61 = 17608478685 := by decide +kernel
private theorem momentBlock12 : blockEstimate 3245 633 996 121 = 30911353330 :=
  block_append momentBlock10 momentBlock11 rfl rfl rfl
private theorem momentBlock13 : blockEstimate 3245 633 875 242 = 47484453258 :=
  block_append momentBlock9 momentBlock12 rfl rfl rfl
private theorem momentBlock14 : blockEstimate 3245 633 633 484 = 54812435535 :=
  block_append momentBlock6 momentBlock13 rfl rfl rfl
private theorem momentBlock15 : blockEstimate 3245 633 1117 60 = 21749151385 := by decide +kernel
private theorem momentBlock16 : blockEstimate 3245 633 1177 61 = 26995745200 := by decide +kernel
private theorem momentBlock17 : blockEstimate 3245 633 1117 121 = 48744896585 :=
  block_append momentBlock15 momentBlock16 rfl rfl rfl
private theorem momentBlock18 : blockEstimate 3245 633 1238 60 = 31676004959 := by decide +kernel
private theorem momentBlock19 : blockEstimate 3245 633 1298 61 = 37413807710 := by decide +kernel
private theorem momentBlock20 : blockEstimate 3245 633 1238 121 = 69089812669 :=
  block_append momentBlock18 momentBlock19 rfl rfl rfl
private theorem momentBlock21 : blockEstimate 3245 633 1117 242 = 117834709254 :=
  block_append momentBlock17 momentBlock20 rfl rfl rfl
private theorem momentBlock22 : blockEstimate 3245 633 1359 60 = 41656846370 := by decide +kernel
private theorem momentBlock23 : blockEstimate 3245 633 1419 61 = 47004553633 := by decide +kernel
private theorem momentBlock24 : blockEstimate 3245 633 1359 121 = 88661400003 :=
  block_append momentBlock22 momentBlock23 rfl rfl rfl
private theorem momentBlock25 : blockEstimate 3245 633 1480 61 = 51410199028 := by decide +kernel
private theorem momentBlock26 : blockEstimate 3245 633 1541 61 = 55528032515 := by decide +kernel
private theorem momentBlock27 : blockEstimate 3245 633 1480 122 = 106938231543 :=
  block_append momentBlock25 momentBlock26 rfl rfl rfl
private theorem momentBlock28 : blockEstimate 3245 633 1359 243 = 195599631546 :=
  block_append momentBlock24 momentBlock27 rfl rfl rfl
private theorem momentBlock29 : blockEstimate 3245 633 1117 485 = 313434340800 :=
  block_append momentBlock21 momentBlock28 rfl rfl rfl
private theorem momentBlock30 : blockEstimate 3245 633 633 969 = 368246776335 :=
  block_append momentBlock14 momentBlock29 rfl rfl rfl
private theorem momentBlock31 : blockEstimate 3245 633 1602 60 = 58355626550 := by decide +kernel
private theorem momentBlock32 : blockEstimate 3245 633 1662 61 = 62844515194 := by decide +kernel
private theorem momentBlock33 : blockEstimate 3245 633 1602 121 = 121200141744 :=
  block_append momentBlock31 momentBlock32 rfl rfl rfl
private theorem momentBlock34 : blockEstimate 3245 633 1723 60 = 64995223250 := by decide +kernel
private theorem momentBlock35 : blockEstimate 3245 633 1783 61 = 69028545805 := by decide +kernel
private theorem momentBlock36 : blockEstimate 3245 633 1723 121 = 134023769055 :=
  block_append momentBlock34 momentBlock35 rfl rfl rfl
private theorem momentBlock37 : blockEstimate 3245 633 1602 242 = 255223910799 :=
  block_append momentBlock33 momentBlock36 rfl rfl rfl
private theorem momentBlock38 : blockEstimate 3245 633 1844 60 = 70520932670 := by decide +kernel
private theorem momentBlock39 : blockEstimate 3245 633 1904 61 = 74080124348 := by decide +kernel
private theorem momentBlock40 : blockEstimate 3245 633 1844 121 = 144601057018 :=
  block_append momentBlock38 momentBlock39 rfl rfl rfl
private theorem momentBlock41 : blockEstimate 3245 633 1965 61 = 76197429163 := by decide +kernel
private theorem momentBlock42 : blockEstimate 3245 633 2026 61 = 78026922070 := by decide +kernel
private theorem momentBlock43 : blockEstimate 3245 633 1965 122 = 154224351233 :=
  block_append momentBlock41 momentBlock42 rfl rfl rfl
private theorem momentBlock44 : blockEstimate 3245 633 1844 243 = 298825408251 :=
  block_append momentBlock40 momentBlock43 rfl rfl rfl
private theorem momentBlock45 : blockEstimate 3245 633 1602 485 = 554049319050 :=
  block_append momentBlock37 momentBlock44 rfl rfl rfl
private theorem momentBlock46 : blockEstimate 3245 633 2087 60 = 78253304450 := by decide +kernel
private theorem momentBlock47 : blockEstimate 3245 633 2147 61 = 80804237369 := by decide +kernel
private theorem momentBlock48 : blockEstimate 3245 633 2087 121 = 159057541819 :=
  block_append momentBlock46 momentBlock47 rfl rfl rfl
private theorem momentBlock49 : blockEstimate 3245 633 2208 60 = 80428146350 := by decide +kernel
private theorem momentBlock50 : blockEstimate 3245 633 2268 61 = 82449100600 := by decide +kernel
private theorem momentBlock51 : blockEstimate 3245 633 2208 121 = 162877246950 :=
  block_append momentBlock49 momentBlock50 rfl rfl rfl
private theorem momentBlock52 : blockEstimate 3245 633 2087 242 = 321934788769 :=
  block_append momentBlock48 momentBlock51 rfl rfl rfl
private theorem momentBlock53 : blockEstimate 3245 633 2329 60 = 81489100970 := by decide +kernel
private theorem momentBlock54 : blockEstimate 3245 633 2389 61 = 82961511763 := by decide +kernel
private theorem momentBlock55 : blockEstimate 3245 633 2329 121 = 164450612733 :=
  block_append momentBlock53 momentBlock54 rfl rfl rfl
private theorem momentBlock56 : blockEstimate 3245 633 2450 61 = 82790475998 := by decide +kernel
private theorem momentBlock57 : blockEstimate 3245 633 2511 61 = 82331628325 := by decide +kernel
private theorem momentBlock58 : blockEstimate 3245 633 2450 122 = 165122104323 :=
  block_append momentBlock56 momentBlock57 rfl rfl rfl
private theorem momentBlock59 : blockEstimate 3245 633 2329 243 = 329572717056 :=
  block_append momentBlock55 momentBlock58 rfl rfl rfl
private theorem momentBlock60 : blockEstimate 3245 633 2087 485 = 651507505825 :=
  block_append momentBlock52 momentBlock59 rfl rfl rfl
private theorem momentBlock61 : blockEstimate 3245 633 1602 970 = 1205556824875 :=
  block_append momentBlock45 momentBlock60 rfl rfl rfl
private theorem momentBlock62 : blockEstimate 3245 633 633 1939 = 1573803601210 :=
  block_append momentBlock30 momentBlock61 rfl rfl rfl
private theorem momentBlock63 : blockEstimate 3245 633 2572 60 = 80255064350 := by decide +kernel
private theorem momentBlock64 : blockEstimate 3245 633 2632 61 = 80569776244 := by decide +kernel
private theorem momentBlock65 : blockEstimate 3245 633 2572 121 = 160824840594 :=
  block_append momentBlock63 momentBlock64 rfl rfl rfl
private theorem momentBlock66 : blockEstimate 3245 633 2693 60 = 77965151450 := by decide +kernel
private theorem momentBlock67 : blockEstimate 3245 633 2753 61 = 77675472095 := by decide +kernel
private theorem momentBlock68 : blockEstimate 3245 633 2693 121 = 155640623545 :=
  block_append momentBlock66 momentBlock67 rfl rfl rfl
private theorem momentBlock69 : blockEstimate 3245 633 2572 242 = 316465464139 :=
  block_append momentBlock65 momentBlock68 rfl rfl rfl
private theorem momentBlock70 : blockEstimate 3245 633 2814 60 = 74561351270 := by decide +kernel
private theorem momentBlock71 : blockEstimate 3245 633 2874 61 = 73648715878 := by decide +kernel
private theorem momentBlock72 : blockEstimate 3245 633 2814 121 = 148210067148 :=
  block_append momentBlock70 momentBlock71 rfl rfl rfl
private theorem momentBlock73 : blockEstimate 3245 633 2935 60 = 70043663810 := by decide +kernel
private theorem momentBlock74 : blockEstimate 3245 633 2995 61 = 68489507593 := by decide +kernel
private theorem momentBlock75 : blockEstimate 3245 633 2935 121 = 138533171403 :=
  block_append momentBlock73 momentBlock74 rfl rfl rfl
private theorem momentBlock76 : blockEstimate 3245 633 2814 242 = 286743238551 :=
  block_append momentBlock72 momentBlock75 rfl rfl rfl
private theorem momentBlock77 : blockEstimate 3245 633 2572 484 = 603208702690 :=
  block_append momentBlock69 momentBlock76 rfl rfl rfl
private theorem momentBlock78 : blockEstimate 3245 633 3056 60 = 64412089070 := by decide +kernel
private theorem momentBlock79 : blockEstimate 3245 633 3116 61 = 62197847240 := by decide +kernel
private theorem momentBlock80 : blockEstimate 3245 633 3056 121 = 126609936310 :=
  block_append momentBlock78 momentBlock79 rfl rfl rfl
private theorem momentBlock81 : blockEstimate 3245 633 3177 60 = 57666627050 := by decide +kernel
private theorem momentBlock82 : blockEstimate 3245 633 3237 61 = 54799727764 := by decide +kernel
private theorem momentBlock83 : blockEstimate 3245 633 3177 121 = 112466354814 :=
  block_append momentBlock81 momentBlock82 rfl rfl rfl
private theorem momentBlock84 : blockEstimate 3245 633 3056 242 = 239076291124 :=
  block_append momentBlock80 momentBlock83 rfl rfl rfl
private theorem momentBlock85 : blockEstimate 3245 633 3298 60 = 50037686649 := by decide +kernel
private theorem momentBlock86 : blockEstimate 3245 633 3358 61 = 46922111712 := by decide +kernel
private theorem momentBlock87 : blockEstimate 3245 633 3298 121 = 96959798361 :=
  block_append momentBlock85 momentBlock86 rfl rfl rfl
private theorem momentBlock88 : blockEstimate 3245 633 3419 61 = 42947374107 := by decide +kernel
private theorem momentBlock89 : blockEstimate 3245 633 3480 61 = 39008294778 := by decide +kernel
private theorem momentBlock90 : blockEstimate 3245 633 3419 122 = 81955668885 :=
  block_append momentBlock88 momentBlock89 rfl rfl rfl
private theorem momentBlock91 : blockEstimate 3245 633 3298 243 = 178915467246 :=
  block_append momentBlock87 momentBlock90 rfl rfl rfl
private theorem momentBlock92 : blockEstimate 3245 633 3056 485 = 417991758370 :=
  block_append momentBlock84 momentBlock91 rfl rfl rfl
private theorem momentBlock93 : blockEstimate 3245 633 2572 969 = 1021200461060 :=
  block_append momentBlock77 momentBlock92 rfl rfl rfl
private theorem momentBlock94 : blockEstimate 3245 633 3541 60 = 34587040085 := by decide +kernel
private theorem momentBlock95 : blockEstimate 3245 633 3601 61 = 31406514035 := by decide +kernel
private theorem momentBlock96 : blockEstimate 3245 633 3541 121 = 65993554120 :=
  block_append momentBlock94 momentBlock95 rfl rfl rfl
private theorem momentBlock97 : blockEstimate 3245 633 3662 60 = 27306401542 := by decide +kernel
private theorem momentBlock98 : blockEstimate 3245 633 3722 61 = 24252881665 := by decide +kernel
private theorem momentBlock99 : blockEstimate 3245 633 3662 121 = 51559283207 :=
  block_append momentBlock97 momentBlock98 rfl rfl rfl
private theorem momentBlock100 : blockEstimate 3245 633 3541 242 = 117552837327 :=
  block_append momentBlock96 momentBlock99 rfl rfl rfl
private theorem momentBlock101 : blockEstimate 3245 633 3783 60 = 20559916174 := by decide +kernel
private theorem momentBlock102 : blockEstimate 3245 633 3843 61 = 17729256470 := by decide +kernel
private theorem momentBlock103 : blockEstimate 3245 633 3783 121 = 38289172644 :=
  block_append momentBlock101 momentBlock102 rfl rfl rfl
private theorem momentBlock104 : blockEstimate 3245 633 3904 61 = 14709278886 := by decide +kernel
private theorem momentBlock105 : blockEstimate 3245 633 3965 61 = 11926365639 := by decide +kernel
private theorem momentBlock106 : blockEstimate 3245 633 3904 122 = 26635644525 :=
  block_append momentBlock104 momentBlock105 rfl rfl rfl
private theorem momentBlock107 : blockEstimate 3245 633 3783 243 = 64924817169 :=
  block_append momentBlock103 momentBlock106 rfl rfl rfl
private theorem momentBlock108 : blockEstimate 3245 633 3541 485 = 182477654496 :=
  block_append momentBlock100 momentBlock107 rfl rfl rfl
private theorem momentBlock109 : blockEstimate 3245 633 4026 60 = 9266666355 := by decide +kernel
private theorem momentBlock110 : blockEstimate 3245 633 4086 61 = 7183453928 := by decide +kernel
private theorem momentBlock111 : blockEstimate 3245 633 4026 121 = 16450120283 :=
  block_append momentBlock109 momentBlock110 rfl rfl rfl
private theorem momentBlock112 : blockEstimate 3245 633 4147 60 = 5138904540 := by decide +kernel
private theorem momentBlock113 : blockEstimate 3245 633 4207 61 = 3558647419 := by decide +kernel
private theorem momentBlock114 : blockEstimate 3245 633 4147 121 = 8697551959 :=
  block_append momentBlock112 momentBlock113 rfl rfl rfl
private theorem momentBlock115 : blockEstimate 3245 633 4026 242 = 25147672242 :=
  block_append momentBlock111 momentBlock114 rfl rfl rfl
private theorem momentBlock116 : blockEstimate 3245 633 4268 60 = 2160744885 := by decide +kernel
private theorem momentBlock117 : blockEstimate 3245 633 4328 61 = 1153260225 := by decide +kernel
private theorem momentBlock118 : blockEstimate 3245 633 4268 121 = 3314005110 :=
  block_append momentBlock116 momentBlock117 rfl rfl rfl
private theorem momentBlock119 : blockEstimate 3245 633 4389 61 = 435019059 := by decide +kernel
private theorem momentBlock120 : blockEstimate 3245 633 4450 61 = 65422280 := by decide +kernel
private theorem momentBlock121 : blockEstimate 3245 633 4389 122 = 500441339 :=
  block_append momentBlock119 momentBlock120 rfl rfl rfl
private theorem momentBlock122 : blockEstimate 3245 633 4268 243 = 3814446449 :=
  block_append momentBlock118 momentBlock121 rfl rfl rfl
private theorem momentBlock123 : blockEstimate 3245 633 4026 485 = 28962118691 :=
  block_append momentBlock115 momentBlock122 rfl rfl rfl
private theorem momentBlock124 : blockEstimate 3245 633 3541 970 = 211439773187 :=
  block_append momentBlock108 momentBlock123 rfl rfl rfl
private theorem momentBlock125 : blockEstimate 3245 633 2572 1939 = 1232640234247 :=
  block_append momentBlock93 momentBlock124 rfl rfl rfl
private theorem momentBlock126 : blockEstimate 3245 633 633 3878 = 2806443835457 :=
  block_append momentBlock62 momentBlock125 rfl rfl rfl
private theorem momentChecked : momentEstimate 3245 633 = 2806443835457 := momentBlock126
theorem bank_checked : P3_7_1.BankOK terminalBank :=
  P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) momentChecked
def witness : ℕ → RectArgs
  | 1 => ⟨![216753,216753],![0,601180]⟩
  | 2 => ⟨![216753,216753],![0,582963]⟩
  | 3 => ⟨![216753,216753],![0,565817]⟩
  | 4 => ⟨![216753,216753],![0,300590]⟩
  | 5 => ⟨![220047,213459],![0,186775]⟩
  | 6 => ⟨![218999,214507],![0,127403]⟩
  | 7 => ⟨![221814,211692],![0,92490]⟩
  | 8 => ⟨![222874,210632],![0,70211]⟩
  | 9 => ⟨![222992,210514],![0,55123]⟩
  | 10 => ⟨![225432,208074],![0,44429]⟩
  | 11 => ⟨![227860,205646],![0,36574]⟩
  | 12 => ⟨![230263,203243],![0,30634]⟩
  | 13 => ⟨![232645,200861],![0,26033]⟩
  | 14 => ⟨![235018,198488],![0,22396]⟩
  | 15 => ⟨![238787,194719],![0,19472]⟩
  | 16 => ⟨![245561,187945],![0,17086]⟩
  | 17 => ⟨![248340,185166],![0,15113]⟩
  | 18 => ⟨![251066,182440],![0,13463]⟩
  | 19 => ⟨![253900,179606],![0,12069]⟩
  | 20 => ⟨![259395,174111],![0,10882]⟩
  | 21 => ⟨![265870,167636],![0,9861]⟩
  | 22 => ⟨![271903,161603],![0,8978]⟩
  | 23 => ⟨![276070,157436],![0,8208]⟩
  | 24 => ⟨![280412,153094],![0,7533]⟩
  | 25 => ⟨![285129,148377],![0,6938]⟩
  | 26 => ⟨![290279,143227],![0,6411]⟩
  | 27 => ⟨![295927,137579],![0,5942]⟩
  | 28 => ⟨![300979,132527],![0,5522]⟩
  | 29 => ⟨![304857,128649],![0,5146]⟩
  | 30 => ⟨![308551,124955],![0,4806]⟩
  | 31 => ⟨![312007,121499],![0,4500]⟩
  | 32 => ⟨![315609,117897],![0,4221]⟩
  | 33 => ⟨![322403,111103],![0,3968]⟩
  | 34 => ⟨![325134,108372],![0,3737]⟩
  | 35 => ⟨![327757,105749],![0,3525]⟩
  | 36 => ⟨![331880,101626],![0,3331]⟩
  | 37 => ⟨![335764,97742],![0,3153]⟩
  | 38 => ⟨![337891,95615],![0,2988]⟩
  | 39 => ⟨![339919,93587],![0,2836]⟩
  | 40 => ⟨![344539,88967],![0,2696]⟩
  | 41 => ⟨![346297,87209],![0,2565]⟩
  | 42 => ⟨![347967,85539],![0,2444]⟩
  | 43 => ⟨![350062,83444],![0,2331]⟩
  | 44 => ⟨![353371,80135],![0,2226]⟩
  | 45 => ⟨![354771,78735],![0,2128]⟩
  | 46 => ⟨![356139,77367],![0,2036]⟩
  | 47 => ⟨![357457,76049],![0,1950]⟩
  | 48 => ⟨![358747,74759],![0,1869]⟩
  | 49 => ⟨![359953,73553],![0,1794]⟩
  | 50 => ⟨![360772,72734],![0,1722]⟩
  | 51 => ⟨![360687,72819],![0,1655]⟩
  | 52 => ⟨![360275,73231],![0,1592]⟩
  | 53 => ⟨![358439,75067],![0,1532]⟩
  | 54 => ⟨![351421,82085],![0,1476]⟩
  | 55 => ⟨![323717,109789],![0,1423]⟩
  | 56 => ⟨![303230,130276],![0,1372]⟩
  | 57 => ⟨![288280,145226],![0,1324]⟩
  | 58 => ⟨![276975,156531],![0,1279]⟩
  | 59 => ⟨![268148,165358],![0,1236]⟩
  | 60 => ⟨![261107,172399],![0,1195]⟩
  | 61 => ⟨![255391,178115],![0,1156]⟩
  | 62 => ⟨![250685,182821],![0,1119]⟩
  | 63 => ⟨![246737,186769],![0,1083]⟩
  | 64 => ⟨![243441,190065],![0,1050]⟩
  | 65 => ⟨![240620,192886],![0,1018]⟩
  | 66 => ⟨![238189,195317],![0,987]⟩
  | 67 => ⟨![236100,197406],![0,958]⟩
  | 68 => ⟨![234276,199230],![0,930]⟩
  | 69 => ⟨![232676,200830],![0,903]⟩
  | 70 => ⟨![231265,202241],![0,877]⟩
  | 71 => ⟨![230032,203474],![0,853]⟩
  | 72 => ⟨![228921,204585],![0,829]⟩
  | 73 => ⟨![227932,205574],![0,806]⟩
  | 74 => ⟨![216753,216753],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩
private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 1 (witness 1) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 634 33 23176780494841688461749498240 23176925934755650058081352960 23147605077494481526482702720 23147606829421311605144847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 2 (witness 2) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 634 33 23176780494841688461749498240 23176925934755650058081352960 23147605077494481526482702720 23147606829421311605144847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 3 (witness 3) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 634 33 23176780494841688461749498240 23176925934755650058081352960 23147605077494481526482702720 23147606829421311605144847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 4 (witness 4) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 634 33 23176780494841688461749498240 23176925934755650058081352960 23147605077494481526482702720 23147606829421311605144847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 5 (witness 5) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 635 33 23171264658301544823759667200 23171410032739917375315571200 23142261313115775637415694720 23142263065042605716077839360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 6 (witness 6) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 635 33 23173761925353417133380480000 23173907246097831099652320000 23145120688396328059037454720 23145122440323158137699599360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 7 (witness 7) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 636 33 23163246362758919734727863200 23163391547817603416904398400 23134990497777508772243214720 23134992249704338850905359360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 8 (witness 8) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 636 33 23156995510183015170220500000 23157140579676608104203300000 23129153016990593794205454720 23129154768917423872867599360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 9 (witness 9) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 637 33 23155720082130666480702366240 23155865038485903495833759520 23128434725719067473504014720 23128436477645897552166159360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 10 (witness 10) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 638 33 23137202562523172484197709600 23137347296555944900555161600 23110508017899792371050254720 23110509769826622449712399360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 11 (witness 11) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 639 34 23112905911418987741528146080 23113050379898993452232183520 23086848450578359626524430720 23086850202505189705186575360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 12 (witness 12) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 640 34 23083086832037948381555543040 23083230992781855893823797760 23057715195762739433989902720 23057716947689569512652047360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 13 (witness 13) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 641 34 23047863583542926423396472000 23048007395698860498619194240 23023223166857562118448910720 23023224918784392197111055360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 14 (witness 14) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 642 34 23007173593062992599557178560 23007317016434883494295579840 22983304358451757634053902720 22983306110378587712716047360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 15 (witness 15) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 643 34 22931564482990288437153177600 22931707302795484468524902400 22908501099719227508811534720 22908502851646057587473679360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 16 (witness 16) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 644 34 22761098878790175130449521280 22761240521277516598214910720 22738884665254785302423310720 22738886417181615381085455360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 17 (witness 17) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 646 34 22677560177419055283774035040 22677701154979883254411109760 22656225761098053970061070720 22656227513024884048723215360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 18 (witness 18) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 647 34 22588192838898533844480414240 22588333114012006611271106880 22567752634138951726425870720 22567754386065781805088015360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 19 (witness 19) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 648 34 22487550890548979111517220320 22487690394212378328894386880 22468014102830939503879950720 22468015854757769582542095360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 20 (witness 20) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 649 34 22270712489200628935836238080 22270850527515550018494174720 22252085174261705955632910720 22252086926188536034295055360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 21 (witness 21) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 650 34 21977184240679994077908771360 21977320354683993140521737600 21959475584225302160893710720 21959477336152132239555855360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 22 (witness 22) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 651 34 21666468205641496601229926400 21666602293188009380322969600 21649676368221187579602702720 21649678120148017658264847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 23 (witness 23) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 653 35 21430648977220416684748102560 21430781486436716589542447520 21414765066073399082903310720 21414766818000229161565455360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 24 (witness 24) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 654 35 21166783859258256381501134880 21166914625806910151893665600 21151792591632780920907534720 21151794343559610999569679360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 25 (witness 25) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 655 35 20859180672759266377871625600 20859309439397917794381427200 20845063437468372039919374720 20845065189395202118581519360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 26 (witness 26) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 656 35 20498417138767950353412748800 20498543592762343199945990400 20485151827256055796360974720 20485153579182885875023119360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 27 (witness 27) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 657 35 20072840003941281531612963840 20072963763699084358673057280 20060401388572380546492174720 20060403140499210625154319360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 28 (witness 28) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 657 35 19665488251690576116213427200 19665609430841795112138374400 19653849947268482752341774720 19653851699195312831003919360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 29 (witness 29) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 658 35 19335587495496577645653221760 19335706561495349417832076800 19324718936325430106679054720 19324720688252260185341199360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 30 (witness 30) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 659 35 19007553475720071903923066880 19007670444583528554937320960 18997428742285406675166990720 18997430494212236753829135360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 31 (witness 31) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 660 35 18688469369579143485010560000 18688584300836942829139200000 18679055763435613143197454720 18679057515362443221859599360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 32 (witness 32) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 661 35 18343440358883597110541040000 18343553102700449940784440000 18334712390598866153793294720 18334714142525696232455439360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 33 (witness 33) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 661 35 17658514279179611916865044480 17658622816477766714004848640 17650435760669260488402702720 17650437512596090567064847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 34 (witness 34) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 662 35 17370023748841500435785210400 17370130448320870973887180800 17362564379340375345882894720 17362566131267205424545039360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 35 (witness 35) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 663 35 17086026566215773538150464000 17086131459483589736134200000 17079160799466964467869454720 17079162551393794546531599360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 36 (witness 36) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 36 16626291849758824724899599840 16626393894864928865404839840 16619990753474410252101390720 16619992505401240330763535360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 37 (witness 37) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 36 16177891019549491423759989600 16177990290358400014794962400 16172121512724085487200014720 16172123264650915565862159360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 38 (witness 38) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 665 36 15925817468562570005848634880 15925915139358393200380976640 15920557575396592393152270720 15920559327323422471814415360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 39 (witness 39) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 666 36 15681328709570456443476940800 15681424830437340514952294400 15676552623898934859032334720 15676554375825764937694479360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 40 (witness 40) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 666 36 15109878592203063576379315200 15109971220111942769336985600 15105557042187167584249614720 15105558794113997662911759360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 41 (witness 41) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 667 36 14886646532501342085117878400 14886737746440717477323476800 14882760009851116263335694720 14882761761777946341997839360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 42 (witness 42) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 668 36 14671772160160262908074762240 14671862014586993532354355200 14668296097911492300793614720 14668297849838322379455759360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 43 (witness 43) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 36 14398453774625466738272744160 14398541924987075419607652000 14395368421544576216753934720 14395370173471406295416079360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 44 (witness 44) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 36 13958198119799793156119880960 13958283575910086045242525440 13955479316150546390607630720 13955481068077376469269775360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 45 (witness 45) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 36 13768492731856071213134592000 13768576990582989091765248000 13766120464259767184156430720 13766122216186597262818575360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 46 (witness 46) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 671 36 13581268221789758686752460800 13581351301229761772782886400 13579224928674284451424014720 13579226680601114530086159360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 47 (witness 47) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 672 36 13399150619931503329395792000 13399232554189055323483344000 13397416871961335460816654720 13397418623888165539478799360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt48 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 48 (witness 48) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 673 36 13219255263120329893217005440 13219336068599255657699145600 13217814297649344432858894720 13217816049576174511521039360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt49 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 49 (witness 49) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 674 36 13049595311497628234961617280 13049675053519615320460734720 13048424283912191319762702720 13048426035839021398424847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt50 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 50 (witness 50) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 676 37 12933485663289113479083035040 12933564662857511806745713920 12932573979700389654849294720 12932575731627219733511439360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt51 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 51 (witness 51) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 677 37 12945303845917161584018688000 12945382869521003281152768000 12944628242188277444273934720 12944629994115107522936079360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt52 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 52 (witness 52) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 679 37 13003414443331525502510376960 13003493770322142536803415040 13002955116693325479175950720 13002956868620155557838095360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt53 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 53 (witness 53) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 682 37 13261108432423215152513664000 13261189255112220017561856000 13260845110080936700307214720 13260846862007766778969359360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt54 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 54 (witness 54) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 689 38 14216119001900049817449043200 14216205479759451744237008640 14216011934685057939433230720 14216013686611888018095375360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt55 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 55 (witness 55) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 693 38 17512913851764226585524973440 17513019951617797209729990720 17512845613768894042105614720 17512847365695724120767759360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt56 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 56 (witness 56) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 691 38 19464763138547983887075923520 19464880876068420967738415040 19464608282622770926610190720 19464610034549601005272335360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt57 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 57 (witness 57) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 690 38 20628276560424082644071070240 20628401257055175292797359040 20627955580007966063224590720 20627957331934796141886735360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt58 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 58 (witness 58) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 689 38 21362024167817595504236144640 21362153274533728318076513280 21361485790815718971041550720 21361487542742549049703695360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt59 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 59 (witness 59) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 689 38 21847498366577410676681481600 21847630411324761829805426400 21846711253811335031711502720 21846713005738165110373647360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt60 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 60 (witness 60) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 688 38 22179791672055588147250147200 22179925746848859861060316800 22178734661201815591479054720 22178736413128645670141199360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt61 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 61 (witness 61) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 687 37 22413705973284091928673669120 22413841495120594376735846400 22412364635794833611712270720 22412366387721663690374415360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt62 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 62 (witness 62) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 686 37 22582193627719887596463113280 22582330209295336771885097280 22580558115984053847222030720 22580559867910883925884175360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt63 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 63 (witness 63) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 685 37 22706767705247540446432345920 22706905085408279213312299200 22704833994836105083774734720 22704835746762935162436879360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt64 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 64 (witness 64) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 684 37 22799065829395929969838020480 22799203817707654931389426560 22796827221819019539801870720 22796828973745849618464015360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt65 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 65 (witness 65) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 683 37 22869608087503631813145492960 22869746554415226180124920480 22867064441506302928381710720 22867066193433133007043855360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt66 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 66 (witness 66) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 683 37 22924151131831650334172203200 22924289981605628970859089600 22921303486245476067731214720 22921305238172306146393359360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt67 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 67 (witness 67) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 682 37 22966413705098501581960907040 22966552865434844756576014560 22963261770448062617249550720 22963263522374892695911695360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt68 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 68 (witness 68) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 681 37 22999836030609631671260184960 22999975447867535829377485440 22996382361821591229458190720 22996384113748421308120335360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt69 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 69 (witness 69) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 681 37 23026489840669236936668261280 23026629474058011452500871520 23022737438194219524318990720 23022739190121049602981135360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt70 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 70 (witness 70) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 680 37 23047934806364312525695035840 23048074624369628592327199680 23043886954081857982195470720 23043888706008688060857615360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt71 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 71 (witness 71) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 679 37 23065104312076328374114546560 23065244288835147148630165920 23060762870345623119619854720 23060764622272453198281999360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt72 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 72 (witness 72) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 679 37 23079315990052197044189124480 23079456106921000325554292160 23074686445384728999913230720 23074688197311559078575375360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt73 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 73 (witness 73) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 678 37 23090971839368427875524194720 23091112080334519256318978880 23086058200161514032490254720 23086059952088344111152399360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt74 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5223 74 (witness 74) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 677 37 23151527554482788749999269120 23151667959882486278483558400 23147605077494481526482702720 23147606829421311605144847360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
theorem checked (i : Fin 75) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5223 i.val (witness i.val) := by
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
theorem positive {h : ℕ} (lo : 5223 ≤ h) (hi : h ≤ 5296) (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain 178469 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.FarDaleTerminal
end Z7000FarTerm1
end
