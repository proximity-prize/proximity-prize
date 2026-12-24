-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary034

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DobbyTightTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
abbrev agreement : ℕ := 178469
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)
def rectGain (A h : ℕ) (s : K1_14.Shape) (E : ℕ) (U d : Fin 2 → ℕ) : ℕ :=
  K1_14.shapeSum s fun q j =>
    let g := (q-j)/E
    let x := s.m*A+j - q*(131083-h)
    let c := KoalaRect.rectSlots U d
    (∑ a ∈ Finset.range g, (c a - c (a+1)) * (x - 2*h*(j+a))) +
      c g * (x - 2*h*(j+g))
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
  (s.m*agreement : ℕ)+(j : ℤ)-(131083-(h : ℤ))*q-2*(h : ℤ)*t
noncomputable def surplus (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) : ℤ :=
  (rectGain agreement h b.shape E v.U v.order : ℤ) - (rectDebit h b.nodeRows b.poleMoment v.U : ℤ)
def colEnd (s : Shape) (h t : ℕ) : ℕ :=
  linearEnd (2*h*t) (131083-h) (s.m*agreement) (s.B+1)
def edgeShift (s : Shape) (h t : ℕ) : ℕ :=
  2*h*t + (131083-h)*colEnd s h t + 1 - s.m*agreement
def innerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  min (t+1-edgeShift s h t)
    (linearEnd (yStart E d t) (E-1) (colEnd s h t+1) (seedEnd s v d R))
def widthOrigin (s : Shape) (h t : ℕ) : ℤ :=
  (s.m*agreement : ℕ) + (t : ℤ) - 2*(h : ℤ)*t
def innerQuad (s : Shape) (h E d t : ℕ) : Quad :=
  let D : ℤ := (131083-h : ℕ)
  let k : ℤ := colEnd s h t
  let l : ℤ := yStart E d t
  let p : ℤ := (E-1 : ℕ)
  P1_7_6.Quad.ofLines (k-l) (-p) (2*widthOrigin s h t-D*(l+k-1)) (-2-D*p)
def outerQuad (s : Shape) (h t : ℕ) : Quad :=
  ⟨2*(widthOrigin s h t-((131083-h : ℕ) : ℤ)*colEnd s h t), -2, 0⟩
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
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
open P1_7_6 (rise_of_convex)
theorem width_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131083) :
    (↑(s.m * agreement + j - q * (131083-h) - 2*h*t : ℕ) : ℤ) =
      max 0 (width s h q j t) := by
  rw [Nat.sub_sub]
  have hd : (↑(131083-h : ℕ) : ℤ) = 131083 - h := Nat.cast_sub hh
  have he : (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(q*(131083-h)+2*h*t : ℕ) : ℤ) =
      width s h q j t := by
    simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd]
    ring
  generalize s.m*agreement+j = x at *
  generalize q*(131083-h)+2*h*t = y at *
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
private theorem weighted_convex (s : Shape) (h q j t c : ℕ) (hh : h+2 ≤ 131083) :
    let f := fun h => (↑(c * (s.m * agreement + j - q*(131083-h) - 2*h*t) : ℕ) : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  dsimp only
  simp only [Nat.cast_mul, width_cast s h q j t (by omega),
    width_cast s (h+1) q j t (by omega), width_cast s (h+2) q j t hh, ← mul_add]
  exact mul_le_mul_of_nonneg_left (width_convex s h q j t) (Int.natCast_nonneg c)
private theorem gain_convex (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131083) :
    let f := fun h => (rectGain agreement h s E v.U v.order : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  simp only [rectGain, shapeSum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  let g := (q-j)/E
  let raw := fun k a => s.m*agreement+j-q*(131083-k)-2*k*(j+a)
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
private theorem surplus_convex (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131083) :
    surplus (h+1) b E v + surplus (h+1) b E v ≤
      surplus h b E v + surplus (h+2) b E v := by
  have hg := gain_convex b.shape h E v hh
  have hd := debit_affine h b v
  dsimp only at hg
  unfold surplus
  omega
theorem strict_of_first_difference {lo h : ℕ} {b : Bank} {E : ℕ} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131083)
    (hpos : 0 < surplus lo b E v) (hrise : surplus lo b E v ≤ surplus (lo+1) b E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  have hmon := rise_of_convex (f := fun h => surplus h b E v)
    (fun n hn => surplus_convex n b E v (by omega)) hl hrise
  have hsur := hpos.trans_le hmon.1
  unfold surplus at hsur
  omega
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)
def phase (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ t ∈ range (s.J + orderEnd s E v), ∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
    (v.slots (a+d) : ℤ) *
      ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)
private theorem position_phases (s : Shape) (h E : ℕ) (v : RectArgs) (q j : ℕ) (hh : h ≤ 131083)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => v.slots a
    let x := s.m*agreement+j-q*(131083-h)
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
          (s.m*agreement+j-q*(131083-h)-2*h*(j+a))) +
        v.slots g*(s.m*agreement+j-q*(131083-h)-2*h*(j+g)) : ℕ) : ℤ) =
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
private theorem gain_eq_phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131083) (he : 0 < E) :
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
theorem gain_eq_phases (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131083) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phase s h E v 0 - phase s h E v 1 := by
  rw [gain_eq_phaseQ s h E v hh he, phaseQ_eq, phaseQ_eq]
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)
private theorem width_eq_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131083) :
    width s h q j t = (↑(s.m*agreement+j : ℕ) : ℤ) -
      (↑(2*h*t+(131083-h)*q : ℕ) : ℤ) := by
  simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
theorem width_sum (s : Shape) (h t j l : ℕ) (hh : h ≤ 131083) (hj : j ≤ 131083-h) :
    (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
      (∑ q ∈ Ico l (colEnd s h t), width s h q j t) +
        if colEnd s h t < s.B+1 ∧ l ≤ colEnd s h t ∧ edgeShift s h t ≤ j then
          width s h (colEnd s h t) j t else 0 := by
  let k := colEnd s h t
  let D := 131083-h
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
theorem twice_width_interval (s : Shape) (h t j l k : ℕ) (hh : h ≤ 131083)
    (hl : l ≤ k) :
    2 * (∑ q ∈ Ico l k, width s h q j t) =
      ((k : ℤ)-l) * (2*((s.m*agreement : ℕ)+(j : ℤ)-2*(h : ℤ)*t) -
        ((131083-h : ℕ) : ℤ)*((l : ℤ)+k-1)) := by
  rw [sum_Ico_eq_sum_range]
  have hf (a : ℕ) : width s h (l+a) j t =
      width s h l j t + (-((131083-h : ℕ) : ℤ))*(a : ℤ) := by
    simp only [width, Nat.cast_add, Nat.cast_sub hh, Nat.cast_ofNat]
    ring
  simp_rw [hf]
  rw [twice_sum_linear]
  simp only [Nat.cast_sub hl, width, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
private theorem widthOrigin_eq (s : Shape) (h t a q : ℕ) (hh : h ≤ 131083) (ha : a ≤ t) :
    width s h q (t-a) t = widthOrigin s h t - a - ((131083-h : ℕ) : ℤ)*q := by
  simp only [width, widthOrigin, Nat.cast_sub hh, Nat.cast_sub ha, Nat.cast_ofNat]
  ring
private theorem innerQuad_eq (s : Shape) (h E d t a : ℕ) (hh : h ≤ 131083)
    (he : 0 < E) (ha : a ≤ t) (hl : t-a+E*(a+d) ≤ colEnd s h t) :
    2*(∑ q ∈ Ico (t-a+E*(a+d)) (colEnd s h t), width s h q (t-a) t) =
      (innerQuad s h E d t).eval a := by
  rw [twice_width_interval s h t (t-a) _ _ hh hl, innerQuad, P1_7_6.Quad.eval_ofLines,
    yStart_eq E d t a he ha]
  simp only [widthOrigin, Nat.cast_sub ha, Nat.cast_add, Nat.cast_mul]
  ring
private theorem outerQuad_eq (s : Shape) (h t a : ℕ) (hh : h ≤ 131083) (ha : a ≤ t) :
    2*width s h (colEnd s h t) (t-a) t = (outerQuad s h t).eval a := by
  rw [widthOrigin_eq s h t a _ hh ha]
  simp only [outerQuad, P1_7_6.Quad.eval]
  ring
theorem phaseBlock_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ)
    (hh : h ≤ 131083) (hj : s.J ≤ 131083-h) (he : 0 < E) :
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
    (hh : h ≤ 131083) (hj : b.shape.J ≤ 131083-h) (he : 0 < E) :
    blockSurplus b.shape b.nodeRows b.poleMoment h E v = 240*surplus h b E v := by
  unfold blockSurplus scaledDebit surplus
  rw [gain_eq_phases b.shape h E v hh he, mul_sub]
  congr 1
  unfold phase
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [phaseBlock_eq _ _ _ _ _ _ hh hj he, phaseBlock_eq _ _ _ _ _ _ hh hj he]
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
def bankCore (s : Shape) (h E : ℕ) (v : RectArgs) (d k : ℕ) : Core :=
  let D : ℤ := (131083-h : ℕ)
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
    q < colEnd s h t ↔ q < s.B+1 ∧ 2*h*t+(131083-h)*q < s.m*agreement :=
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
        have htop : s.m*agreement ≤ 2*h*l+(131083-h)*k := by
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
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)
def boundary (s : Shape) (h n i : ℕ) : ℕ :=
  if i = 0 then 0
  else linearEnd ((131083-h)*(s.B+1-i)) (2*h) (s.m*agreement) n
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
end Lower6960.FarDobbyTightTerminalArithmetic
end
section
namespace Lower6960.FarDobbyTightTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart prefixProduct)
open P1_7_6_4 (Line Cubic Core windowCubic prefixCubic cubicInterval corePrefix)
open KoalaRect (rectDebit rectSlots_antitone)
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
    (let D := Nat.sub 131083 h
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
        zLineVal ⟨(2 * (s.m * agreement), (131083 - h) * (E * d + k - 1)), (0, 2 + (131083 - h) * (E - 1))⟩,
        znVal (2, 4 * h + (131083 - h))⟩ : Core) = bankCore s h E v d k := by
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
            Nat.mul (Nat.sub 131083 h) (Nat.sub (Nat.add (Nat.mul E d) k) 1)),
            (0, Nat.add 2 (Nat.mul (Nat.sub 131083 h) (Nat.sub E 1)))⟩,
          znVal (2, Nat.add (Nat.mul 4 h) (Nat.sub 131083 h))⟩ x c =
        Core.window (bankCore s h E v d k) x c := by
      intro x c
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      rw [hC]
    rw [hCoreEq, hCoreEq, hCoreEq, hCoreEq]
    unfold corePrefix outerPart
    congr 1
    congr 1
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, linEndN_eq]
    have hce : linearEnd (2 * h * l) (131083 - h) (s.m * agreement) (s.B + 1) = colEnd s h l := rfl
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
    (linEndN (Nat.mul (Nat.sub 131083 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m agreement) n)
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
end Lower6960.FarDobbyTightTerminalArithmetic
end
namespace Lower6960.FarDobbyTightTerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectDebit)
theorem strict_of_checks {lo h E : ℕ} {b : Bank} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131083) (hf : lo+1 ≤ 131083)
    (hj : b.shape.J ≤ 131083 - (lo+1)) (he : 0 < E)
    (hc : BlockChecks b.shape b.nodeRows b.poleMoment lo E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  unfold BlockChecks at hc
  rw [blockSurplus_eq b lo E v (by omega) (by omega) he,
    blockSurplus_eq b (lo+1) E v hf hj he] at hc
  exact strict_of_first_difference hl hh (by omega) (by omega)
end Lower6960.FarDobbyTightTerminalArithmetic
end Z7000FarTerm0
section Z7000FarTerm1
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.FarDobbyTightTerminal
open FarDobbyTightTerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def terminalBank : P1_7.Bank := ⟨⟨2801,3950,770,600000⟩,615146685988864,6155181006827⟩
private theorem momentBlock0 : blockEstimate 3950 770 770 36 = 33100755 := by decide +kernel
private theorem momentBlock1 : blockEstimate 3950 770 806 37 = 229976645 := by decide +kernel
private theorem momentBlock2 : blockEstimate 3950 770 770 73 = 263077400 :=
  block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3 : blockEstimate 3950 770 843 37 = 618574140 := by decide +kernel
private theorem momentBlock4 : blockEstimate 3950 770 880 37 = 1193270757 := by decide +kernel
private theorem momentBlock5 : blockEstimate 3950 770 843 74 = 1811844897 :=
  block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6 : blockEstimate 3950 770 770 147 = 2074922297 :=
  block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7 : blockEstimate 3950 770 917 37 = 1948444013 := by decide +kernel
private theorem momentBlock8 : blockEstimate 3950 770 954 37 = 2878471425 := by decide +kernel
private theorem momentBlock9 : blockEstimate 3950 770 917 74 = 4826915438 :=
  block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem momentBlock10 : blockEstimate 3950 770 991 37 = 3977730510 := by decide +kernel
private theorem momentBlock11 : blockEstimate 3950 770 1028 37 = 5240598785 := by decide +kernel
private theorem momentBlock12 : blockEstimate 3950 770 991 74 = 9218329295 :=
  block_append momentBlock10 momentBlock11 rfl rfl rfl
private theorem momentBlock13 : blockEstimate 3950 770 917 148 = 14045244733 :=
  block_append momentBlock9 momentBlock12 rfl rfl rfl
private theorem momentBlock14 : blockEstimate 3950 770 770 295 = 16120167030 :=
  block_append momentBlock6 momentBlock13 rfl rfl rfl
private theorem momentBlock15 : blockEstimate 3950 770 1065 36 = 6461402685 := by decide +kernel
private theorem momentBlock16 : blockEstimate 3950 770 1101 37 = 8190198825 := by decide +kernel
private theorem momentBlock17 : blockEstimate 3950 770 1065 73 = 14651601510 :=
  block_append momentBlock15 momentBlock16 rfl rfl rfl
private theorem momentBlock18 : blockEstimate 3950 770 1138 37 = 9906267705 := by decide +kernel
private theorem momentBlock19 : blockEstimate 3950 770 1175 37 = 11763607802 := by decide +kernel
private theorem momentBlock20 : blockEstimate 3950 770 1138 74 = 21669875507 :=
  block_append momentBlock18 momentBlock19 rfl rfl rfl
private theorem momentBlock21 : blockEstimate 3950 770 1065 147 = 36321477017 :=
  block_append momentBlock17 momentBlock20 rfl rfl rfl
private theorem momentBlock22 : blockEstimate 3950 770 1212 37 = 13756596633 := by decide +kernel
private theorem momentBlock23 : blockEstimate 3950 770 1249 37 = 15879611715 := by decide +kernel
private theorem momentBlock24 : blockEstimate 3950 770 1212 74 = 29636208348 :=
  block_append momentBlock22 momentBlock23 rfl rfl rfl
private theorem momentBlock25 : blockEstimate 3950 770 1286 37 = 18127030565 := by decide +kernel
private theorem momentBlock26 : blockEstimate 3950 770 1323 37 = 20493230700 := by decide +kernel
private theorem momentBlock27 : blockEstimate 3950 770 1286 74 = 38620261265 :=
  block_append momentBlock25 momentBlock26 rfl rfl rfl
private theorem momentBlock28 : blockEstimate 3950 770 1212 148 = 68256469613 :=
  block_append momentBlock24 momentBlock27 rfl rfl rfl
private theorem momentBlock29 : blockEstimate 3950 770 1065 295 = 104577946630 :=
  block_append momentBlock21 momentBlock28 rfl rfl rfl
private theorem momentBlock30 : blockEstimate 3950 770 770 590 = 120698113660 :=
  block_append momentBlock14 momentBlock29 rfl rfl rfl
private theorem momentBlock31 : blockEstimate 3950 770 1360 36 = 22318167165 := by decide +kernel
private theorem momentBlock32 : blockEstimate 3950 770 1396 37 = 25488203505 := by decide +kernel
private theorem momentBlock33 : blockEstimate 3950 770 1360 73 = 47806370670 :=
  block_append momentBlock31 momentBlock32 rfl rfl rfl
private theorem momentBlock34 : blockEstimate 3950 770 1433 37 = 28174332095 := by decide +kernel
private theorem momentBlock35 : blockEstimate 3950 770 1470 37 = 30956903997 := by decide +kernel
private theorem momentBlock36 : blockEstimate 3950 770 1433 74 = 59131236092 :=
  block_append momentBlock34 momentBlock35 rfl rfl rfl
private theorem momentBlock37 : blockEstimate 3950 770 1360 147 = 106937606762 :=
  block_append momentBlock33 momentBlock36 rfl rfl rfl
private theorem momentBlock38 : blockEstimate 3950 770 1507 37 = 33830264953 := by decide +kernel
private theorem momentBlock39 : blockEstimate 3950 770 1544 37 = 36752760450 := by decide +kernel
private theorem momentBlock40 : blockEstimate 3950 770 1507 74 = 70583025403 :=
  block_append momentBlock38 momentBlock39 rfl rfl rfl
private theorem momentBlock41 : blockEstimate 3950 770 1581 37 = 39616329237 := by decide +kernel
private theorem momentBlock42 : blockEstimate 3950 770 1618 37 = 42401791098 := by decide +kernel
private theorem momentBlock43 : blockEstimate 3950 770 1581 74 = 82018120335 :=
  block_append momentBlock41 momentBlock42 rfl rfl rfl
private theorem momentBlock44 : blockEstimate 3950 770 1507 148 = 152601145738 :=
  block_append momentBlock40 momentBlock43 rfl rfl rfl
private theorem momentBlock45 : blockEstimate 3950 770 1360 295 = 259538752500 :=
  block_append momentBlock37 momentBlock44 rfl rfl rfl
private theorem momentBlock46 : blockEstimate 3950 770 1655 36 = 43855058250 := by decide +kernel
private theorem momentBlock47 : blockEstimate 3950 770 1691 37 = 47668360257 := by decide +kernel
private theorem momentBlock48 : blockEstimate 3950 770 1655 73 = 91523418507 :=
  block_append momentBlock46 momentBlock47 rfl rfl rfl
private theorem momentBlock49 : blockEstimate 3950 770 1728 37 = 50221612338 := by decide +kernel
private theorem momentBlock50 : blockEstimate 3950 770 1765 37 = 52696757493 := by decide +kernel
private theorem momentBlock51 : blockEstimate 3950 770 1728 74 = 102918369831 :=
  block_append momentBlock49 momentBlock50 rfl rfl rfl
private theorem momentBlock52 : blockEstimate 3950 770 1655 147 = 194441788338 :=
  block_append momentBlock48 momentBlock51 rfl rfl rfl
private theorem momentBlock53 : blockEstimate 3950 770 1802 37 = 55093795722 := by decide +kernel
private theorem momentBlock54 : blockEstimate 3950 770 1839 37 = 57412727025 := by decide +kernel
private theorem momentBlock55 : blockEstimate 3950 770 1802 74 = 112506522747 :=
  block_append momentBlock53 momentBlock54 rfl rfl rfl
private theorem momentBlock56 : blockEstimate 3950 770 1876 37 = 59653551402 := by decide +kernel
private theorem momentBlock57 : blockEstimate 3950 770 1913 37 = 61816268853 := by decide +kernel
private theorem momentBlock58 : blockEstimate 3950 770 1876 74 = 121469820255 :=
  block_append momentBlock56 momentBlock57 rfl rfl rfl
private theorem momentBlock59 : blockEstimate 3950 770 1802 148 = 233976343002 :=
  block_append momentBlock55 momentBlock58 rfl rfl rfl
private theorem momentBlock60 : blockEstimate 3950 770 1655 295 = 428418131340 :=
  block_append momentBlock52 momentBlock59 rfl rfl rfl
private theorem momentBlock61 : blockEstimate 3950 770 1360 590 = 687956883840 :=
  block_append momentBlock45 momentBlock60 rfl rfl rfl
private theorem momentBlock62 : blockEstimate 3950 770 770 1180 = 808654997500 :=
  block_append momentBlock30 momentBlock61 rfl rfl rfl
private theorem momentBlock63 : blockEstimate 3950 770 1950 36 = 62147094930 := by decide +kernel
private theorem momentBlock64 : blockEstimate 3950 770 1986 37 = 65854180122 := by decide +kernel
private theorem momentBlock65 : blockEstimate 3950 770 1950 73 = 128001275052 :=
  block_append momentBlock63 momentBlock64 rfl rfl rfl
private theorem momentBlock66 : blockEstimate 3950 770 2023 37 = 67784687793 := by decide +kernel
private theorem momentBlock67 : blockEstimate 3950 770 2060 37 = 69637088538 := by decide +kernel
private theorem momentBlock68 : blockEstimate 3950 770 2023 74 = 137421776331 :=
  block_append momentBlock66 momentBlock67 rfl rfl rfl
private theorem momentBlock69 : blockEstimate 3950 770 1950 147 = 265423051383 :=
  block_append momentBlock65 momentBlock68 rfl rfl rfl
private theorem momentBlock70 : blockEstimate 3950 770 2097 37 = 71411382357 := by decide +kernel
private theorem momentBlock71 : blockEstimate 3950 770 2134 37 = 73107569250 := by decide +kernel
private theorem momentBlock72 : blockEstimate 3950 770 2097 74 = 144518951607 :=
  block_append momentBlock70 momentBlock71 rfl rfl rfl
private theorem momentBlock73 : blockEstimate 3950 770 2171 37 = 74725649217 := by decide +kernel
private theorem momentBlock74 : blockEstimate 3950 770 2208 37 = 76265622258 := by decide +kernel
private theorem momentBlock75 : blockEstimate 3950 770 2171 74 = 150991271475 :=
  block_append momentBlock73 momentBlock74 rfl rfl rfl
private theorem momentBlock76 : blockEstimate 3950 770 2097 148 = 295510223082 :=
  block_append momentBlock72 momentBlock75 rfl rfl rfl
private theorem momentBlock77 : blockEstimate 3950 770 1950 295 = 560933274465 :=
  block_append momentBlock69 momentBlock76 rfl rfl rfl
private theorem momentBlock78 : blockEstimate 3950 770 2245 36 = 75608199810 := by decide +kernel
private theorem momentBlock79 : blockEstimate 3950 770 2281 37 = 79074875637 := by decide +kernel
private theorem momentBlock80 : blockEstimate 3950 770 2245 73 = 154683075447 :=
  block_append momentBlock78 momentBlock79 rfl rfl rfl
private theorem momentBlock81 : blockEstimate 3950 770 2318 37 = 80382638898 := by decide +kernel
private theorem momentBlock82 : blockEstimate 3950 770 2355 37 = 81612295233 := by decide +kernel
private theorem momentBlock83 : blockEstimate 3950 770 2318 74 = 161994934131 :=
  block_append momentBlock81 momentBlock82 rfl rfl rfl
private theorem momentBlock84 : blockEstimate 3950 770 2245 147 = 316678009578 :=
  block_append momentBlock80 momentBlock83 rfl rfl rfl
private theorem momentBlock85 : blockEstimate 3950 770 2392 37 = 82763844642 := by decide +kernel
private theorem momentBlock86 : blockEstimate 3950 770 2429 37 = 83837287125 := by decide +kernel
private theorem momentBlock87 : blockEstimate 3950 770 2392 74 = 166601131767 :=
  block_append momentBlock85 momentBlock86 rfl rfl rfl
private theorem momentBlock88 : blockEstimate 3950 770 2466 37 = 84832622682 := by decide +kernel
private theorem momentBlock89 : blockEstimate 3950 770 2503 37 = 85749851313 := by decide +kernel
private theorem momentBlock90 : blockEstimate 3950 770 2466 74 = 170582473995 :=
  block_append momentBlock88 momentBlock89 rfl rfl rfl
private theorem momentBlock91 : blockEstimate 3950 770 2392 148 = 337183605762 :=
  block_append momentBlock87 momentBlock90 rfl rfl rfl
private theorem momentBlock92 : blockEstimate 3950 770 2245 295 = 653861615340 :=
  block_append momentBlock84 momentBlock91 rfl rfl rfl
private theorem momentBlock93 : blockEstimate 3950 770 1950 590 = 1214794889805 :=
  block_append momentBlock77 momentBlock92 rfl rfl rfl
private theorem momentBlock94 : blockEstimate 3950 770 2540 36 = 84238372890 := by decide +kernel
private theorem momentBlock95 : blockEstimate 3950 770 2576 37 = 87330446802 := by decide +kernel
private theorem momentBlock96 : blockEstimate 3950 770 2540 73 = 171568819692 :=
  block_append momentBlock94 momentBlock95 rfl rfl rfl
private theorem momentBlock97 : blockEstimate 3950 770 2613 37 = 88015465653 := by decide +kernel
private theorem momentBlock98 : blockEstimate 3950 770 2650 37 = 88622377578 := by decide +kernel
private theorem momentBlock99 : blockEstimate 3950 770 2613 74 = 176637843231 :=
  block_append momentBlock97 momentBlock98 rfl rfl rfl
private theorem momentBlock100 : blockEstimate 3950 770 2540 147 = 348206662923 :=
  block_append momentBlock96 momentBlock99 rfl rfl rfl
private theorem momentBlock101 : blockEstimate 3950 770 2687 37 = 89151182577 := by decide +kernel
private theorem momentBlock102 : blockEstimate 3950 770 2724 37 = 89601880650 := by decide +kernel
private theorem momentBlock103 : blockEstimate 3950 770 2687 74 = 178753063227 :=
  block_append momentBlock101 momentBlock102 rfl rfl rfl
private theorem momentBlock104 : blockEstimate 3950 770 2761 37 = 89974471797 := by decide +kernel
private theorem momentBlock105 : blockEstimate 3950 770 2798 37 = 90268956018 := by decide +kernel
private theorem momentBlock106 : blockEstimate 3950 770 2761 74 = 180243427815 :=
  block_append momentBlock104 momentBlock105 rfl rfl rfl
private theorem momentBlock107 : blockEstimate 3950 770 2687 148 = 358996491042 :=
  block_append momentBlock103 momentBlock106 rfl rfl rfl
private theorem momentBlock108 : blockEstimate 3950 770 2540 295 = 707203153965 :=
  block_append momentBlock100 momentBlock107 rfl rfl rfl
private theorem momentBlock109 : blockEstimate 3950 770 2835 36 = 88037614170 := by decide +kernel
private theorem momentBlock110 : blockEstimate 3950 770 2871 37 = 90620893617 := by decide +kernel
private theorem momentBlock111 : blockEstimate 3950 770 2835 73 = 178658507787 :=
  block_append momentBlock109 momentBlock110 rfl rfl rfl
private theorem momentBlock112 : blockEstimate 3950 770 2908 37 = 90683168058 := by decide +kernel
private theorem momentBlock113 : blockEstimate 3950 770 2945 37 = 90667335573 := by decide +kernel
private theorem momentBlock114 : blockEstimate 3950 770 2908 74 = 181350503631 :=
  block_append momentBlock112 momentBlock113 rfl rfl rfl
private theorem momentBlock115 : blockEstimate 3950 770 2835 147 = 360009011418 :=
  block_append momentBlock111 momentBlock114 rfl rfl rfl
private theorem momentBlock116 : blockEstimate 3950 770 2982 37 = 90573396162 := by decide +kernel
private theorem momentBlock117 : blockEstimate 3950 770 3019 37 = 90401349825 := by decide +kernel
private theorem momentBlock118 : blockEstimate 3950 770 2982 74 = 180974745987 :=
  block_append momentBlock116 momentBlock117 rfl rfl rfl
private theorem momentBlock119 : blockEstimate 3950 770 3056 37 = 90151196562 := by decide +kernel
private theorem momentBlock120 : blockEstimate 3950 770 3093 37 = 89822936373 := by decide +kernel
private theorem momentBlock121 : blockEstimate 3950 770 3056 74 = 179974132935 :=
  block_append momentBlock119 momentBlock120 rfl rfl rfl
private theorem momentBlock122 : blockEstimate 3950 770 2982 148 = 360948878922 :=
  block_append momentBlock118 momentBlock121 rfl rfl rfl
private theorem momentBlock123 : blockEstimate 3950 770 2835 295 = 720957890340 :=
  block_append momentBlock115 momentBlock122 rfl rfl rfl
private theorem momentBlock124 : blockEstimate 3950 770 2540 590 = 1428161044305 :=
  block_append momentBlock108 momentBlock123 rfl rfl rfl
private theorem momentBlock125 : blockEstimate 3950 770 1950 1180 = 2642955934110 :=
  block_append momentBlock93 momentBlock124 rfl rfl rfl
private theorem momentBlock126 : blockEstimate 3950 770 770 2360 = 3451610931610 :=
  block_append momentBlock62 momentBlock125 rfl rfl rfl
private theorem momentBlock127 : blockEstimate 3950 770 3130 36 = 87005923650 := by decide +kernel
private theorem momentBlock128 : blockEstimate 3950 770 3166 37 = 88946216082 := by decide +kernel
private theorem momentBlock129 : blockEstimate 3950 770 3130 73 = 175952139732 :=
  block_append momentBlock127 momentBlock128 rfl rfl rfl
private theorem momentBlock130 : blockEstimate 3950 770 3203 37 = 88385746113 := by decide +kernel
private theorem momentBlock131 : blockEstimate 3950 770 3240 37 = 87747169218 := by decide +kernel
private theorem momentBlock132 : blockEstimate 3950 770 3203 74 = 176132915331 :=
  block_append momentBlock130 momentBlock131 rfl rfl rfl
private theorem momentBlock133 : blockEstimate 3950 770 3130 147 = 352085055063 :=
  block_append momentBlock129 momentBlock132 rfl rfl rfl
private theorem momentBlock134 : blockEstimate 3950 770 3277 37 = 87030485397 := by decide +kernel
private theorem momentBlock135 : blockEstimate 3950 770 3314 37 = 86235694650 := by decide +kernel
private theorem momentBlock136 : blockEstimate 3950 770 3277 74 = 173266180047 :=
  block_append momentBlock134 momentBlock135 rfl rfl rfl
private theorem momentBlock137 : blockEstimate 3950 770 3351 37 = 85362796977 := by decide +kernel
private theorem momentBlock138 : blockEstimate 3950 770 3388 37 = 84411792378 := by decide +kernel
private theorem momentBlock139 : blockEstimate 3950 770 3351 74 = 169774589355 :=
  block_append momentBlock137 momentBlock138 rfl rfl rfl
private theorem momentBlock140 : blockEstimate 3950 770 3277 148 = 343040769402 :=
  block_append momentBlock136 momentBlock139 rfl rfl rfl
private theorem momentBlock141 : blockEstimate 3950 770 3130 295 = 695125824465 :=
  block_append momentBlock133 momentBlock140 rfl rfl rfl
private theorem momentBlock142 : blockEstimate 3950 770 3425 36 = 81143301330 := by decide +kernel
private theorem momentBlock143 : blockEstimate 3950 770 3461 37 = 82306414197 := by decide +kernel
private theorem momentBlock144 : blockEstimate 3950 770 3425 73 = 163449715527 :=
  block_append momentBlock142 momentBlock143 rfl rfl rfl
private theorem momentBlock145 : blockEstimate 3950 770 3498 37 = 81123199818 := by decide +kernel
private theorem momentBlock146 : blockEstimate 3950 770 3535 37 = 79861878513 := by decide +kernel
private theorem momentBlock147 : blockEstimate 3950 770 3498 74 = 160985078331 :=
  block_append momentBlock145 momentBlock146 rfl rfl rfl
private theorem momentBlock148 : blockEstimate 3950 770 3425 147 = 324434793858 :=
  block_append momentBlock144 momentBlock147 rfl rfl rfl
private theorem momentBlock149 : blockEstimate 3950 770 3572 37 = 78522450282 := by decide +kernel
private theorem momentBlock150 : blockEstimate 3950 770 3609 37 = 77104915125 := by decide +kernel
private theorem momentBlock151 : blockEstimate 3950 770 3572 74 = 155627365407 :=
  block_append momentBlock149 momentBlock150 rfl rfl rfl
private theorem momentBlock152 : blockEstimate 3950 770 3646 37 = 75609273042 := by decide +kernel
private theorem momentBlock153 : blockEstimate 3950 770 3683 37 = 74035524033 := by decide +kernel
private theorem momentBlock154 : blockEstimate 3950 770 3646 74 = 149644797075 :=
  block_append momentBlock152 momentBlock153 rfl rfl rfl
private theorem momentBlock155 : blockEstimate 3950 770 3572 148 = 305272162482 :=
  block_append momentBlock151 momentBlock154 rfl rfl rfl
private theorem momentBlock156 : blockEstimate 3950 770 3425 295 = 629706956340 :=
  block_append momentBlock148 momentBlock155 rfl rfl rfl
private theorem momentBlock157 : blockEstimate 3950 770 3130 590 = 1324832780805 :=
  block_append momentBlock141 momentBlock156 rfl rfl rfl
private theorem momentBlock158 : blockEstimate 3950 770 3720 36 = 70449747210 := by decide +kernel
private theorem momentBlock159 : blockEstimate 3950 770 3756 37 = 70701487962 := by decide +kernel
private theorem momentBlock160 : blockEstimate 3950 770 3720 73 = 141151235172 :=
  block_append momentBlock158 momentBlock159 rfl rfl rfl
private theorem momentBlock161 : blockEstimate 3950 770 3793 37 = 68895529173 := by decide +kernel
private theorem momentBlock162 : blockEstimate 3950 770 3830 37 = 67011463458 := by decide +kernel
private theorem momentBlock163 : blockEstimate 3950 770 3793 74 = 135906992631 :=
  block_append momentBlock161 momentBlock162 rfl rfl rfl
private theorem momentBlock164 : blockEstimate 3950 770 3720 147 = 277058227803 :=
  block_append momentBlock160 momentBlock163 rfl rfl rfl
private theorem momentBlock165 : blockEstimate 3950 770 3867 37 = 65049290817 := by decide +kernel
private theorem momentBlock166 : blockEstimate 3950 770 3904 37 = 63009011250 := by decide +kernel
private theorem momentBlock167 : blockEstimate 3950 770 3867 74 = 128058302067 :=
  block_append momentBlock165 momentBlock166 rfl rfl rfl
private theorem momentBlock168 : blockEstimate 3950 770 3941 37 = 60895323822 := by decide +kernel
private theorem momentBlock169 : blockEstimate 3950 770 3978 37 = 58747545661 := by decide +kernel
private theorem momentBlock170 : blockEstimate 3950 770 3941 74 = 119642869483 :=
  block_append momentBlock168 momentBlock169 rfl rfl rfl
private theorem momentBlock171 : blockEstimate 3950 770 3867 148 = 247701171550 :=
  block_append momentBlock167 momentBlock170 rfl rfl rfl
private theorem momentBlock172 : blockEstimate 3950 770 3720 295 = 524759399353 :=
  block_append momentBlock164 momentBlock171 rfl rfl rfl
private theorem momentBlock173 : blockEstimate 3950 770 4015 36 = 55086931384 := by decide +kernel
private theorem momentBlock174 : blockEstimate 3950 770 4051 37 = 54479129243 := by decide +kernel
private theorem momentBlock175 : blockEstimate 3950 770 4015 73 = 109566060627 :=
  block_append momentBlock173 momentBlock174 rfl rfl rfl
private theorem momentBlock176 : blockEstimate 3950 770 4088 37 = 52308137137 := by decide +kernel
private theorem momentBlock177 : blockEstimate 3950 770 4125 37 = 50137341229 := by decide +kernel
private theorem momentBlock178 : blockEstimate 3950 770 4088 74 = 102445478366 :=
  block_append momentBlock176 momentBlock177 rfl rfl rfl
private theorem momentBlock179 : blockEstimate 3950 770 4015 147 = 212011538993 :=
  block_append momentBlock175 momentBlock178 rfl rfl rfl
private theorem momentBlock180 : blockEstimate 3950 770 4162 37 = 47970635701 := by decide +kernel
private theorem momentBlock181 : blockEstimate 3950 770 4199 37 = 45811852388 := by decide +kernel
private theorem momentBlock182 : blockEstimate 3950 770 4162 74 = 93782488089 :=
  block_append momentBlock180 momentBlock181 rfl rfl rfl
private theorem momentBlock183 : blockEstimate 3950 770 4236 37 = 43664751028 := by decide +kernel
private theorem momentBlock184 : blockEstimate 3950 770 4273 37 = 41533028654 := by decide +kernel
private theorem momentBlock185 : blockEstimate 3950 770 4236 74 = 85197779682 :=
  block_append momentBlock183 momentBlock184 rfl rfl rfl
private theorem momentBlock186 : blockEstimate 3950 770 4162 148 = 178980267771 :=
  block_append momentBlock182 momentBlock185 rfl rfl rfl
private theorem momentBlock187 : blockEstimate 3950 770 4015 295 = 390991806764 :=
  block_append momentBlock179 momentBlock186 rfl rfl rfl
private theorem momentBlock188 : blockEstimate 3950 770 3720 590 = 915751206117 :=
  block_append momentBlock172 momentBlock187 rfl rfl rfl
private theorem momentBlock189 : blockEstimate 3950 770 3130 1180 = 2240583986922 :=
  block_append momentBlock157 momentBlock188 rfl rfl rfl
private theorem momentBlock190 : blockEstimate 3950 770 4310 36 = 38382487359 := by decide +kernel
private theorem momentBlock191 : blockEstimate 3950 770 4346 37 = 37386319098 := by decide +kernel
private theorem momentBlock192 : blockEstimate 3950 770 4310 73 = 75768806457 :=
  block_append momentBlock190 momentBlock191 rfl rfl rfl
private theorem momentBlock193 : blockEstimate 3950 770 4383 37 = 35321472810 := by decide +kernel
private theorem momentBlock194 : blockEstimate 3950 770 4420 37 = 33286014618 := by decide +kernel
private theorem momentBlock195 : blockEstimate 3950 770 4383 74 = 68607487428 :=
  block_append momentBlock193 momentBlock194 rfl rfl rfl
private theorem momentBlock196 : blockEstimate 3950 770 4310 147 = 144376293885 :=
  block_append momentBlock192 momentBlock195 rfl rfl rfl
private theorem momentBlock197 : blockEstimate 3950 770 4457 37 = 31283306680 := by decide +kernel
private theorem momentBlock198 : blockEstimate 3950 770 4494 37 = 29316637267 := by decide +kernel
private theorem momentBlock199 : blockEstimate 3950 770 4457 74 = 60599943947 :=
  block_append momentBlock197 momentBlock198 rfl rfl rfl
private theorem momentBlock200 : blockEstimate 3950 770 4531 37 = 27389234074 := by decide +kernel
private theorem momentBlock201 : blockEstimate 3950 770 4568 37 = 25504250442 := by decide +kernel
private theorem momentBlock202 : blockEstimate 3950 770 4531 74 = 52893484516 :=
  block_append momentBlock200 momentBlock201 rfl rfl rfl
private theorem momentBlock203 : blockEstimate 3950 770 4457 148 = 113493428463 :=
  block_append momentBlock199 momentBlock202 rfl rfl rfl
private theorem momentBlock204 : blockEstimate 3950 770 4310 295 = 257869722348 :=
  block_append momentBlock196 momentBlock203 rfl rfl rfl
private theorem momentBlock205 : blockEstimate 3950 770 4605 36 = 23048962741 := by decide +kernel
private theorem momentBlock206 : blockEstimate 3950 770 4641 37 = 21921578810 := by decide +kernel
private theorem momentBlock207 : blockEstimate 3950 770 4605 73 = 44970541551 :=
  block_append momentBlock205 momentBlock206 rfl rfl rfl
private theorem momentBlock208 : blockEstimate 3950 770 4678 37 = 20180694648 := by decide +kernel
private theorem momentBlock209 : blockEstimate 3950 770 4715 37 = 18485053463 := by decide +kernel
private theorem momentBlock210 : blockEstimate 3950 770 4678 74 = 38665748111 :=
  block_append momentBlock208 momentBlock209 rfl rfl rfl
private theorem momentBlock211 : blockEstimate 3950 770 4605 147 = 83636289662 :=
  block_append momentBlock207 momentBlock210 rfl rfl rfl
private theorem momentBlock212 : blockEstimate 3950 770 4752 37 = 16836180885 := by decide +kernel
private theorem momentBlock213 : blockEstimate 3950 770 4789 37 = 15252957152 := by decide +kernel
private theorem momentBlock214 : blockEstimate 3950 770 4752 74 = 32089138037 :=
  block_append momentBlock212 momentBlock213 rfl rfl rfl
private theorem momentBlock215 : blockEstimate 3950 770 4826 37 = 13737325012 := by decide +kernel
private theorem momentBlock216 : blockEstimate 3950 770 4863 37 = 12291044934 := by decide +kernel
private theorem momentBlock217 : blockEstimate 3950 770 4826 74 = 26028369946 :=
  block_append momentBlock215 momentBlock216 rfl rfl rfl
private theorem momentBlock218 : blockEstimate 3950 770 4752 148 = 58117507983 :=
  block_append momentBlock214 momentBlock217 rfl rfl rfl
private theorem momentBlock219 : blockEstimate 3950 770 4605 295 = 141753797645 :=
  block_append momentBlock211 momentBlock218 rfl rfl rfl
private theorem momentBlock220 : blockEstimate 3950 770 4310 590 = 399623519993 :=
  block_append momentBlock204 momentBlock219 rfl rfl rfl
private theorem momentBlock221 : blockEstimate 3950 770 4900 36 = 10638302328 := by decide +kernel
private theorem momentBlock222 : blockEstimate 3950 770 4936 37 = 9647785449 := by decide +kernel
private theorem momentBlock223 : blockEstimate 3950 770 4900 73 = 20286087777 :=
  block_append momentBlock221 momentBlock222 rfl rfl rfl
private theorem momentBlock224 : blockEstimate 3950 770 4973 37 = 8418058445 := by decide +kernel
private theorem momentBlock225 : blockEstimate 3950 770 5010 37 = 7264660596 := by decide +kernel
private theorem momentBlock226 : blockEstimate 3950 770 4973 74 = 15682719041 :=
  block_append momentBlock224 momentBlock225 rfl rfl rfl
private theorem momentBlock227 : blockEstimate 3950 770 4900 147 = 35968806818 :=
  block_append momentBlock223 momentBlock226 rfl rfl rfl
private theorem momentBlock228 : blockEstimate 3950 770 5047 37 = 6189352509 := by decide +kernel
private theorem momentBlock229 : blockEstimate 3950 770 5084 37 = 5193887583 := by decide +kernel
private theorem momentBlock230 : blockEstimate 3950 770 5047 74 = 11383240092 :=
  block_append momentBlock228 momentBlock229 rfl rfl rfl
private theorem momentBlock231 : blockEstimate 3950 770 5121 37 = 4280026397 := by decide +kernel
private theorem momentBlock232 : blockEstimate 3950 770 5158 37 = 3449522405 := by decide +kernel
private theorem momentBlock233 : blockEstimate 3950 770 5121 74 = 7729548802 :=
  block_append momentBlock231 momentBlock232 rfl rfl rfl
private theorem momentBlock234 : blockEstimate 3950 770 5047 148 = 19112788894 :=
  block_append momentBlock230 momentBlock233 rfl rfl rfl
private theorem momentBlock235 : blockEstimate 3950 770 4900 295 = 55081595712 :=
  block_append momentBlock227 momentBlock234 rfl rfl rfl
private theorem momentBlock236 : blockEstimate 3950 770 5195 36 = 2640104370 := by decide +kernel
private theorem momentBlock237 : blockEstimate 3950 770 5231 37 = 2062262616 := by decide +kernel
private theorem momentBlock238 : blockEstimate 3950 770 5195 73 = 4702366986 :=
  block_append momentBlock236 momentBlock237 rfl rfl rfl
private theorem momentBlock239 : blockEstimate 3950 770 5268 37 = 1489959303 := by decide +kernel
private theorem momentBlock240 : blockEstimate 3950 770 5305 37 = 1007997476 := by decide +kernel
private theorem momentBlock241 : blockEstimate 3950 770 5268 74 = 2497956779 :=
  block_append momentBlock239 momentBlock240 rfl rfl rfl
private theorem momentBlock242 : blockEstimate 3950 770 5195 147 = 7200323765 :=
  block_append momentBlock238 momentBlock241 rfl rfl rfl
private theorem momentBlock243 : blockEstimate 3950 770 5342 37 = 618130405 := by decide +kernel
private theorem momentBlock244 : blockEstimate 3950 770 5379 37 = 322118946 := by decide +kernel
private theorem momentBlock245 : blockEstimate 3950 770 5342 74 = 940249351 :=
  block_append momentBlock243 momentBlock244 rfl rfl rfl
private theorem momentBlock246 : blockEstimate 3950 770 5416 37 = 121716249 := by decide +kernel
private theorem momentBlock247 : blockEstimate 3950 770 5453 37 = 18683225 := by decide +kernel
private theorem momentBlock248 : blockEstimate 3950 770 5416 74 = 140399474 :=
  block_append momentBlock246 momentBlock247 rfl rfl rfl
private theorem momentBlock249 : blockEstimate 3950 770 5342 148 = 1080648825 :=
  block_append momentBlock245 momentBlock248 rfl rfl rfl
private theorem momentBlock250 : blockEstimate 3950 770 5195 295 = 8280972590 :=
  block_append momentBlock242 momentBlock249 rfl rfl rfl
private theorem momentBlock251 : blockEstimate 3950 770 4900 590 = 63362568302 :=
  block_append momentBlock235 momentBlock250 rfl rfl rfl
private theorem momentBlock252 : blockEstimate 3950 770 4310 1180 = 462986088295 :=
  block_append momentBlock220 momentBlock251 rfl rfl rfl
private theorem momentBlock253 : blockEstimate 3950 770 3130 2360 = 2703570075217 :=
  block_append momentBlock189 momentBlock252 rfl rfl rfl
private theorem momentBlock254 : blockEstimate 3950 770 770 4720 = 6155181006827 :=
  block_append momentBlock126 momentBlock253 rfl rfl rfl
private theorem momentChecked : momentEstimate 3950 770 = 6155181006827 := momentBlock254
theorem bank_checked : P3_7_1.BankOK terminalBank :=
  P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) momentChecked
def witness : ℕ → RectArgs
  | 1 => ⟨![300000,300000],![0,701792]⟩
  | 2 => ⟨![300000,300000],![0,680526]⟩
  | 3 => ⟨![300000,300000],![0,660511]⟩
  | 4 => ⟨![300000,300000],![0,350896]⟩
  | 5 => ⟨![303294,296706],![0,218033]⟩
  | 6 => ⟨![302551,297449],![0,148725]⟩
  | 7 => ⟨![305037,294963],![0,107968]⟩
  | 8 => ⟨![307875,292125],![0,81962]⟩
  | 9 => ⟨![310618,289382],![0,64348]⟩
  | 10 => ⟨![313235,286765],![0,51865]⟩
  | 11 => ⟨![315734,284266],![0,42695]⟩
  | 12 => ⟨![318135,281865],![0,35761]⟩
  | 13 => ⟨![326492,273508],![0,30389]⟩
  | 14 => ⟨![328814,271186],![0,26144]⟩
  | 15 => ⟨![331117,268883],![0,22731]⟩
  | 16 => ⟨![340578,259422],![0,19945]⟩
  | 17 => ⟨![342984,257016],![0,17642]⟩
  | 18 => ⟨![348545,251455],![0,15716]⟩
  | 19 => ⟨![356557,243443],![0,14089]⟩
  | 20 => ⟨![359409,240591],![0,12703]⟩
  | 21 => ⟨![369781,230219],![0,11511]⟩
  | 22 => ⟨![376166,223834],![0,10480]⟩
  | 23 => ⟨![379937,220063],![0,9581]⟩
  | 24 => ⟨![388945,211055],![0,8794]⟩
  | 25 => ⟨![397526,202474],![0,8099]⟩
  | 26 => ⟨![405417,194583],![0,7484]⟩
  | 27 => ⟨![412729,187271],![0,6936]⟩
  | 28 => ⟨![419513,180487],![0,6446]⟩
  | 29 => ⟨![425798,174202],![0,6007]⟩
  | 30 => ⟨![431671,168329],![0,5611]⟩
  | 31 => ⟨![437189,162811],![0,5252]⟩
  | 32 => ⟨![442305,157695],![0,4928]⟩
  | 33 => ⟨![447145,152855],![0,4632]⟩
  | 34 => ⟨![451693,148307],![0,4362]⟩
  | 35 => ⟨![459960,140040],![0,4115]⟩
  | 36 => ⟨![463886,136114],![0,3889]⟩
  | 37 => ⟨![467521,132479],![0,3680]⟩
  | 38 => ⟨![470945,129055],![0,3488]⟩
  | 39 => ⟨![476781,123219],![0,3311]⟩
  | 40 => ⟨![480415,119585],![0,3147]⟩
  | 41 => ⟨![483235,116765],![0,2994]⟩
  | 42 => ⟨![485881,114119],![0,2853]⟩
  | 43 => ⟨![488440,111560],![0,2721]⟩
  | 44 => ⟨![493442,106558],![0,2599]⟩
  | 45 => ⟨![495673,104327],![0,2484]⟩
  | 46 => ⟨![497790,102210],![0,2377]⟩
  | 47 => ⟨![499857,100143],![0,2276]⟩
  | 48 => ⟨![501811,98189],![0,2182]⟩
  | 49 => ⟨![503677,96323],![0,2094]⟩
  | 50 => ⟨![505531,94469],![0,2010]⟩
  | 51 => ⟨![506235,93765],![0,1932]⟩
  | 52 => ⟨![507101,92899],![0,1858]⟩
  | 53 => ⟨![506973,93027],![0,1789]⟩
  | 54 => ⟨![506959,93041],![0,1723]⟩
  | 55 => ⟨![505324,94676],![0,1661]⟩
  | 56 => ⟨![495871,104129],![0,1602]⟩
  | 57 => ⟨![454369,145631],![0,1546]⟩
  | 58 => ⟨![423664,176336],![0,1493]⟩
  | 59 => ⟨![401579,198421],![0,1442]⟩
  | 60 => ⟨![385146,214854],![0,1395]⟩
  | 61 => ⟨![372386,227614],![0,1349]⟩
  | 62 => ⟨![362327,237673],![0,1306]⟩
  | 63 => ⟨![354207,245793],![0,1265]⟩
  | 64 => ⟨![347511,252489],![0,1225]⟩
  | 65 => ⟨![341985,258015],![0,1188]⟩
  | 66 => ⟨![337314,262686],![0,1152]⟩
  | 67 => ⟨![333358,266642],![0,1118]⟩
  | 68 => ⟨![329954,270046],![0,1085]⟩
  | 69 => ⟨![327030,272970],![0,1054]⟩
  | 70 => ⟨![324480,275520],![0,1024]⟩
  | 71 => ⟨![322244,277756],![0,995]⟩
  | 72 => ⟨![320294,279706],![0,968]⟩
  | 73 => ⟨![318549,281451],![0,941]⟩
  | 74 => ⟨![300000,300000],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩
private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 1 (witness 1) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 771 44 79849727303742875738586768480 79850228801337582720121117440 79751313079257313146369674880 79751318397351429966197336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 2 (witness 2) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 771 44 79849727303742875738586768480 79850228801337582720121117440 79751313079257313146369674880 79751318397351429966197336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 3 (witness 3) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 771 44 79849727303742875738586768480 79850228801337582720121117440 79751313079257313146369674880 79751318397351429966197336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 4 (witness 4) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 771 44 79849727303742875738586768480 79850228801337582720121117440 79751313079257313146369674880 79751318397351429966197336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 5 (witness 5) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 772 44 79839119331804939282310730400 79839620576736710357513160000 79741701641221727803985301120 79741706959315844623812962880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 6 (witness 6) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 772 44 79842103654795461937396512000 79842604753779826222101600000 79745548573225314689378094720 79745553891319431509205756480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 7 (witness 7) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 773 44 79823884087379310849659612160 79824384790700453547247169280 79728838835731848284623539840 79728844153825965104451201600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 8 (witness 8) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 774 44 79789846934966929340072636160 79790347135210759267921090560 79696378942331792619009674880 79696384260425909438837336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 9 (witness 9) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 775 44 79743156495368172160135646880 79743656082803439691262635200 79651445017131637093664231040 79651450335225753913491892800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 10 (witness 10) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 776 44 79685910483561842093730391680 79686409358148212923928634240 79596149756228002203891338880 79596155074322119023719000640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 11 (witness 11) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 777 44 79619654435638278165466197600 79620152509594671165780523200 79532022753646379991931489920 79532028071740496811759151680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 12 (witness 12) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 778 44 79545338340860921744087308800 79545835536812593025605032960 79459989054965497200965258880 79459994373059614020792920640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 13 (witness 13) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 780 44 79212526740656972336416330080 79213021480781883994629024000 79129627671786613095079808640 79129632989880729914907470400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 14 (witness 14) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 781 44 79096129493839037620734326400 79096623036068774245446943200 79015871322657886415303675520 79015876640752003235131337280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 15 (witness 15) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 782 45 78971152818365545356198138240 78971645097008884479434598720 78893610688801950870347648640 78893616006896067690175310400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 16 (witness 16) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 784 45 78367479618356376661946260800 78367967750486939046685496640 78292759268206154046368845440 78292764586300270866196507200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 17 (witness 17) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 785 45 78186445499445659826887275200 78186931989596152099406460000 78114666768492614866279009920 78114672086586731686106671680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 18 (witness 18) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 786 45 77732613472080488037266810880 77733096685156678950042819840 77663795258831205503923850880 77663800576925322323751512640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 19 (witness 19) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 788 45 76983637801049770352840372160 76984115954122098058145791680 76917873799117170203395559040 76917879117211287023223220800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 20 (witness 20) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 789 45 76687620748476414161774587200 76688096551214335024750920000 76624904994336852126571105920 76624910312430968946398767680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 21 (witness 21) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 790 45 75497616062823977752687171200 75498084167966623121288904000 75437954550772673838370197120 75437959868866790658197858880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 22 (witness 22) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 792 45 74669091949612908477730836000 74669554517198835815621431200 74612492229031447977368161920 74612497547125564797195823680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 23 (witness 23) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 793 45 74144637346545203215999890240 74145096204717869179217478720 74091046682575644847788723840 74091052000669761667616385600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 24 (witness 24) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 794 46 72794109169822669720725052800 72794559389345968431149245440 72743471756005125476644490880 72743477074099242296472152640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 25 (witness 25) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 795 46 71373810453995959625745469440 71374251626670617432824423680 71326078433022296343078702720 71326083751116413162906364480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 26 (witness 26) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 796 46 69952422823003672074235457280 69952854956772412005388151040 69907519770448968659574656640 69907525088543085479402318400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 27 (witness 27) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 797 46 68536733853958053847907904000 68537156998592208159317145600 68494576850770038676521160320 68494582168864155496348822080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 28 (witness 28) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 798 46 67138459661781295808408023680 67138873939183088856240979200 67098954927937202391634611840 67098960246031319211462273600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 29 (witness 29) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 799 46 65770186277739827659872254400 65770591887135126101088823680 65733229216423869084776730240 65733234534517985904604392000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 30 (witness 30) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 800 46 64428288600378304679811528960 64428685718220393248491787520 64393780384563328959905992320 64393785702657445779733654080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 31 (witness 31) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 801 46 63111773053670070559174675200 63112161849897888600651417600 63079617881922368919516155520 63079623200016485739343817280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 32 (witness 32) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 802 46 61842920783511223418317516800 61843301564868468630796124160 61813004110271319724324490880 61813009428365436544152152640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 33 (witness 33) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 803 46 60599806990296836367424112640 60600179928003776308942848000 60572037500386071021942410880 60572042818480187841770072640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 34 (witness 34) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 804 46 59393839833393789947372899200 59394205168457492754060554880 59368117975060388940056039040 59368123293154505759883700800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 35 (witness 35) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 805 46 57109657336537338595094482080 57110008641690072395538921600 57085882613382012873275018880 57085887931476129693102680640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 36 (witness 36) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 805 46 55981579527492047814516279840 55981923735236012995122910080 55959645037132049966642171520 55959650355226166786469833280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 37 (witness 37) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 806 47 54912711930290336728392652800 54913049409413874752480563200 54892539745990725624135880320 54892545064084842443963542080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 38 (witness 38) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 807 47 53884468374820962373443594240 53884799385705325035791493120 53865966396073181742167690880 53865971714167298561995352640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 39 (witness 39) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 808 47 52085283444181120116917759040 52085603394560498217136292160 52068364039616322958052757120 52068369357710439777880418880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 40 (witness 40) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 808 47 50933959533388173790094330880 50934272312902134546815431680 50918536541485262134638218880 50918541859579378954465880640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 41 (witness 41) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 809 47 50024135471319522974414304000 50024442536172714441988016640 50010143328030381656307338880 50010148646124498476135000640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 42 (witness 42) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 810 47 49157634741315368368843068480 49157936366690429133520296960 49144988388919963097288085120 49144993707014079917115746880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 43 (witness 43) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 811 47 48307842640632973748039621280 48308138938020018683067441120 48296480940462220525237898880 48296486258556337345065560640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 44 (witness 44) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 811 47 46614588192492070298592252960 46614874135903906372120671840 46604427573216257376329600640 46604432891310374196157262400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 45 (witness 45) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 812 47 45844452176993501052960518400 45844733294434355972135166720 45835441058690513009031450240 45835446376784629828859112000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 46 (witness 46) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 813 47 45105523915180998906487740960 45105800406065494803592819200 45097594701077316040455818880 45097600019171432860283480640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 47 (witness 47) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 814 47 44376410769997968089496172800 44376682702328882075987642880 44369514254576479724078567040 44369519572670596543906228800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt48 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 48 (witness 48) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 815 47 43680206951422348748682827520 43680474534490646444293559040 43674277099177137069306875520 43674282417271253889134537280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt49 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 49 (witness 49) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 816 47 43009057968655742115091551360 43009321363339588899661031040 43004036353183186310314266240 43004041671277303130141928000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt50 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 50 (witness 50) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 817 47 42336146750539396239690912000 42336405953273898668696486400 42331996503326055612337557120 42332001821420172432165218880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt51 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 51 (witness 51) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 819 48 42078559587980731929352800000 42078817093445880892814131200 42075214653316597264217738880 42075219971410714084045400640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt52 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 52 (witness 52) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 820 48 41760727593021157936574851200 41760983050229509607373102720 41758139431387706584885038720 41758144749481823404712700480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt53 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 53 (witness 53) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 822 48 41806982969678300534776961280 41807238566014995395025075840 41805088730376504042240282240 41805094048470620862067944000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt54 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 54 (witness 54) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 824 48 41811468379903077292666252800 41811723874004166229616985600 41810222048960682850097761920 41810227367054799669925423680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt55 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 55 (witness 55) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 827 48 42408002203604747330359860000 42408261145674967627800144000 42407332077531631874893614720 42407337395625748694721276480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt56 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 56 (witness 56) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 835 49 45766960486852322256977018880 45767239394476601156867112960 45766767912555865976864968320 45766773230649982796692630080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt57 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 57 (witness 57) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 840 49 58642712374148856547011129600 58643068159702032649370380800 58642619169576938214313365120 58642624487671055034141026880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt58 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 58 (witness 58) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 839 49 66205227774048577810872724800 66205628789196044607100884000 66204792513683779093476347520 66204797831777895913304009280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt59 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 59 (witness 59) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 837 49 70612279556705699905963584000 70612707004032478560763219200 70611253074399392616415432320 70611258392493509436243094080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt60 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 60 (witness 60) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 836 49 73331112641918470516291413600 73331556472650138920381325600 73329322241602449004298440320 73329327559696565824126102080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt61 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 61 (witness 61) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 835 49 75112541061901435385166248640 75112995694407019072537010400 75109898760600814857696251520 75109904078694931677523913280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt62 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 62 (witness 62) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 834 49 76313809142019960926258027520 76314271125934633669403189760 76310242126927408827906330240 76310247445021525647733992000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt63 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 63 (witness 63) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 833 49 77152980015694149865827701760 77153447196874898307602472960 77148446386988100084008423040 77148451705082216903836084800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt64 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 64 (witness 64) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 832 49 77757295834016854482328070400 77757766813978921195521811200 77751775716563259401122811520 77751781034657376220950473280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt65 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 65 (witness 65) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 831 49 78196389522380784440623918080 78196863319841433105699678720 78189857996215372302579338880 78189863314309489122407000640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt66 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 66 (witness 66) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 830 49 78525513531122003877905827200 78525989489943474015262809600 78517967461232770048537595520 78517972779326886868365257280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt67 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 67 (witness 67) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 829 48 78774186855089798863033538880 78774664495933868509873874880 78765621175355788720414592640 78765626493449905540242254400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt68 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 68 (witness 68) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 829 48 78966105873686343250164460800 78966584856023045850387460800 78956525938827981467943112320 78956531256922098287770774080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt69 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 69 (witness 69) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 828 48 79114713497166738949945352640 79115193562398539093813394720 79104120882754463410222730880 79104126200848580230050392640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt70 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 70 (witness 70) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 827 48 79232068105350645114781368480 79232549065130802156145017120 79220472630434755014620810880 79220477948528871834448472640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt71 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 71 (witness 71) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 826 48 79325604730043877084759079200 79326086440205961622183024800 79313017637991336686177685120 79313022956085453506005346880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt72 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 72 (witness 72) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 825 48 79400067145722635509101463200 79400549491345880861996448000 79386494882109229471681941120 79386500200203346291509602880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt73 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 73 (witness 73) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 825 48 79461075308873625589090536000 79461558205367588594665128000 79446536083945758560249646720 79446541402039875380077308480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt74 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5222 74 (witness 74) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 824 48 79762290263806753919485596960 79762774248049072202204438880 79751313079257313146369674880 79751318397351429966197336640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
theorem checked (i : Fin 75) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5222 i.val (witness i.val) := by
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
private theorem gain_endpoint (A : ℕ) (s : K1_14.Shape) (E : ℕ) (U d : Fin 2 → ℕ) :
    KoalaRect.rectGain_dt71 A 5222 s E U d =
      FarDobbyTightTerminalArithmetic.rectGain A 5222 s E U d := rfl
theorem positive_at_endpoint (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit 5222 terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain_dt71 178469 5222 terminalBank.shape i.val (witness i.val).U
        (witness i.val).order := by
  rw [gain_endpoint]
  exact strict_of_checks (lo:=5222) (h:=5222) (b:=terminalBank) (v:=witness i.val)
    le_rfl (by decide) (by decide) (by decide) pos (checked i pos)
private theorem gain_antitone (A : ℕ) (s : K1_14.Shape) (E : ℕ) (U d : Fin 2 → ℕ)
    {h k : ℕ} (hk : h ≤ k) :
    KoalaRect.rectGain_dt71 A k s E U d ≤ KoalaRect.rectGain_dt71 A h s E U d := by
  have term (c x t : ℕ) : c * (x - 2*k*t) ≤ c * (x - 2*h*t) :=
    Nat.mul_le_mul_left c (Nat.sub_le_sub_left (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hk)) x)
  unfold KoalaRect.rectGain_dt71 K1_14.shapeSum
  apply Finset.sum_le_sum
  intro q _
  apply Finset.sum_le_sum
  intro j _
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro a _
    exact term _ _ _
  · exact term _ _ _
private theorem debit_mono (N P : ℕ) (U : Fin 2 → ℕ) {h k : ℕ} (hk : h ≤ k) :
    KoalaRect.rectDebit h N P U ≤ KoalaRect.rectDebit k N P U := by
  unfold KoalaRect.rectDebit
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
theorem positive {h : ℕ} (_lo : 1 ≤ h) (hi : h ≤ 5222) (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain_dt71 178469 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  lt_of_le_of_lt (debit_mono _ _ _ hi)
    (lt_of_lt_of_le (positive_at_endpoint i pos) (gain_antitone _ _ _ _ _ hi))
end Lower6960.FarDobbyTightTerminal
end Z7000FarTerm1
end
