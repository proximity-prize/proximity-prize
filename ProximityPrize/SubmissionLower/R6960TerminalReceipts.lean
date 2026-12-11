import ProximityPrize.SubmissionLower.HighCore82258Source

set_option Elab.async true
-- merged module: UpperBranch6
section
set_option Elab.async true
set_option autoImplicit true
section
namespace P1_7_6
open Finset
open K1_14 (Shape triangle)
open P1 (HighBand agreement)
open P1_7 (Bank Test debit  tested  )
def width (s : Shape) (h q j t : ℕ) : ℤ :=
  (s.m * agreement : ℕ) + (j : ℤ) - (131071 - (h : ℤ)) * q - 2 * (h : ℤ) * t
def orderEnd (s : Shape) (E v : ℕ) : ℕ :=
  if v = 0 then s.B/E+1 else min (s.B/E+1) (s.U/v+1)
def linearEnd (base step bound cap : ℕ) : ℕ :=
  if base < bound then
    if step = 0 then cap else min cap ((bound - 1 - base)/step + 1)
  else 0
structure Quad where
  constant : ℤ
  linear : ℤ
  square : ℤ
def Quad.eval (p : Quad) (a : ℤ) : ℤ :=
  p.constant + p.linear*a + p.square*a*a
def Quad.ofLines (x y z w : ℤ) : Quad :=
  ⟨x*z, x*w+y*z, y*w⟩
def prefixProduct (p q : Quad) (n : ℕ) : ℤ :=
  let x : ℤ := n
  let t := x*(x-1)
  let u := t*(2*x-1)
  60*x*(p.constant*q.constant) +
    30*t*(p.constant*q.linear+p.linear*q.constant) +
    10*u*(p.constant*q.square+p.linear*q.linear+p.square*q.constant) +
    15*t*t*(p.linear*q.square+p.square*q.linear) +
    2*u*(3*t-1)*(p.square*q.square)
def intervalProduct (p q : Quad) (L R : ℕ) : ℤ :=
  if L < R then prefixProduct p q R - prefixProduct p q L else 0
def seedEnd (s : Shape) (v d R : ℕ) : ℕ :=
  if v = 0 then R else min R (s.U/v+1-d)
def yStart (E d t : ℕ) := t+E*d
def seedQuad (s : Shape) (v d : ℕ) : Quad :=
  let u : ℤ := (s.U : ℤ) - (v : ℤ)*d
  Quad.ofLines (u+1) (-(v : ℤ)) (u+2) (-(v : ℤ))
def scaledDebit (s : Shape) (N P h : ℕ) : ℤ :=
  240*((triangle s.U : ℤ)*N + 2*(h : ℤ)*(s.U+1)*P)
end P1_7_6
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape shapeSum slots)
open P1 (agreement)
open P1_7 (Bank debit )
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
theorem rise_of_convex {f : ℕ → ℤ} {lo h : ℕ}
    (hc : ∀ n < h, f (n+1) + f (n+1) ≤ f n + f (n+2))
    (hl : lo ≤ h) (hf : f lo ≤ f (lo+1)) :
    f lo ≤ f h ∧ f h ≤ f (h+1) := by
  induction h with
  | zero =>
    have he : lo = 0 := by omega
    subst lo
    exact ⟨le_rfl, hf⟩
  | succ h ih =>
    rcases Nat.lt_or_eq_of_le hl with hlt | he
    · obtain ⟨hh, hs⟩ := ih (fun n hn => hc n (by omega)) (by omega)
      have ht := hc h (by omega)
      exact ⟨hh.trans hs, by rw [show h+1+1 = h+2 by omega]; omega⟩
    · subst lo
      exact ⟨le_rfl, hf⟩
end P1_7_6
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape shapeSum slots triangle)
theorem slots_anti (U : ℕ) : Antitone (slots U) := by
  intro a b hab
  unfold slots
  split_ifs with ha hb hb
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  all_goals omega
theorem sum_range_guard {f : ℕ → ℤ} (L R : ℕ)
    (hz : ∀ a, R ≤ a → a < L → f a = 0) :
    ∑ a ∈ range L, f a = ∑ a ∈ range R, if a < L then f a else 0 := by
  have hf : (range R).filter (· < L) = range (min L R) := by
    ext a
    simp only [mem_range, mem_filter, lt_min_iff]
    tauto
  rw [← sum_filter, hf]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro a ha hnot
  simp only [mem_range, lt_min_iff] at ha hnot
  exact hz a (by omega) ha
private theorem position_phases (s : Shape) (h E v q j : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => slots s.U (a*v)
    let x := s.m*P1.agreement+j-q*(131071-h)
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
          (s.m*P1.agreement+j-q*(131071-h)-2*h*(j+a))) +
        slots s.U (g*v)*(s.m*P1.agreement+j-q*(131071-h)-2*h*(j+g)) : ℕ) : ℤ) =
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
theorem diagonal (J R : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ range (J+1), ∑ a ∈ range (R+1), f j a) =
      ∑ t ∈ range (J+R+1), ∑ a ∈ Ico (t-J) (min t R+1), f (t-a) a := by
  calc
    _ = ∑ a ∈ range (R+1), ∑ j ∈ range (J+1), f j a := sum_comm
    _ = ∑ a ∈ range (R+1), ∑ t ∈ Ico a (a+(J+1)), f (t-a) a := by
      apply sum_congr rfl
      intro a _
      rw [sum_Ico_eq_sum_range]
      simp
    _ = ∑ a ∈ range (R+1), ∑ t ∈ range (J+R+1),
        if a ≤ t ∧ t-a ≤ J then f (t-a) a else 0 := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      rw [← sum_filter]
      congr 1
      ext t
      simp only [mem_Ico, mem_filter, mem_range]
      omega
    _ = ∑ t ∈ range (J+R+1), ∑ a ∈ range (R+1),
        if a ≤ t ∧ t-a ≤ J then f (t-a) a else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_Ico, mem_filter, mem_range, Nat.lt_succ_iff, le_min_iff]
      omega
end P1_7_6
end
section
namespace P1_7_6
open Finset
open P1 (agreement)
open K1_14 (Shape)
open K1_14_2_1 (twice_sum_linear)
theorem lt_linearEnd (base step bound cap i : ℕ) :
    i < linearEnd base step bound cap ↔ i < cap ∧ base + step*i < bound := by
  unfold linearEnd
  by_cases hb : base < bound
  · rw [ite_eq_left hb]
    by_cases hs : step = 0
    · simp [hs, hb]
    · rw [ite_eq_right hs, lt_min_iff, Nat.lt_succ_iff,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hs), Nat.mul_comm i step]
      omega
  · rw [ite_eq_right hb]
    omega
end P1_7_6
end
section
namespace P1_7_6
open Finset
theorem Quad.eval_ofLines (x y z w a : ℤ) :
    (Quad.ofLines x y z w).eval a = (x+y*a)*(z+w*a) := by
  unfold Quad.ofLines Quad.eval
  dsimp only
  ring
private theorem prefix_eq (p q : Quad) (n : ℕ) :
    60 * (∑ a ∈ range n, p.eval a * q.eval a) = prefixProduct p q n := by
  induction n with
  | zero => simp [prefixProduct]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [prefixProduct, Quad.eval, Nat.cast_succ]
    ring
theorem intervalProduct_eq (p q : Quad) (L R : ℕ) :
    60 * (∑ a ∈ Ico L R, p.eval a * q.eval a) = intervalProduct p q L R := by
  unfold intervalProduct
  by_cases h : L < R
  · rw [ite_eq_left h, sum_Ico_eq_sub _ h.le, mul_sub, prefix_eq, prefix_eq]
  · rw [ite_eq_right h, Ico_eq_empty_of_le (Nat.le_of_not_gt h), sum_empty, mul_zero]
end P1_7_6
end
section
namespace P1_7_6_4
open Finset
open P1_7_6 (Quad)
structure Line where
  base : ℤ
  slope : ℤ
def Line.at (l : Line) (a : ℤ) : ℤ := l.base+l.slope*a
def Line.sub (l r : Line) : Line := ⟨l.base-r.base,l.slope-r.slope⟩
def Line.addConst (l : Line) (c : ℤ) : Line := ⟨l.base+c,l.slope⟩
def Line.scale (l : Line) (c : ℤ) : Line := ⟨c*l.base,c*l.slope⟩
def Line.shift (l r : Line) (c : ℤ) : Line := ⟨l.base+c*r.base,l.slope+c*r.slope⟩
structure Cubic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
def Cubic.at (p : Cubic) (a : ℤ) : ℤ := p.c0+p.c1*a+p.c2*a^2+p.c3*a^3
def Cubic.lines (x y z : Line) : Cubic :=
  let q := Quad.ofLines x.base x.slope y.base y.slope
  ⟨q.constant*z.base, q.constant*z.slope+q.linear*z.base,
    q.linear*z.slope+q.square*z.base, q.square*z.slope⟩
theorem Cubic.lines_at (x y z : Line) (a : ℤ) :
    (Cubic.lines x y z).at a = x.at a * y.at a * z.at a := by
  simp only [Cubic.lines, Cubic.at, Quad.ofLines, Line.at]
  ring
def windowCubic (L R xLine yLine : Line) (b d : ℤ) : Cubic :=
  let n := R.sub L
  let x := xLine.shift L b
  let y := yLine.shift L d
  let m := n.addConst (-1)
  let w := (n.scale 2).addConst (-1)
  let f := Cubic.lines n x y
  let g := Cubic.lines n m (x.scale d |>.shift y b)
  let k := Cubic.lines n m w
  ⟨6*f.c0+3*g.c0+b*d*k.c0, 6*f.c1+3*g.c1+b*d*k.c1,
    6*f.c2+3*g.c2+b*d*k.c2, 6*f.c3+3*g.c3+b*d*k.c3⟩
private theorem windowCubic_at (L R xLine yLine : Line) (b d a : ℤ) :
    (windowCubic L R xLine yLine b d).at a =
      let n := R.at a-L.at a
      let x := xLine.at a+b*L.at a
      let y := yLine.at a+d*L.at a
      6*n*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1) := by
  simp only [windowCubic, Cubic.at]
  let f := Cubic.lines (R.sub L) (xLine.shift L b) (yLine.shift L d)
  let g := Cubic.lines (R.sub L) ((R.sub L).addConst (-1))
    (((xLine.shift L b).scale d).shift (yLine.shift L d) b)
  let k := Cubic.lines (R.sub L) ((R.sub L).addConst (-1)) (((R.sub L).scale 2).addConst (-1))
  change (6*f.c0+3*g.c0+b*d*k.c0) + (6*f.c1+3*g.c1+b*d*k.c1)*a +
    (6*f.c2+3*g.c2+b*d*k.c2)*a^2 + (6*f.c3+3*g.c3+b*d*k.c3)*a^3 = _
  trans 6*f.at a+3*g.at a+b*d*k.at a
  · unfold Cubic.at
    ring
  simp only [f, g, k, Cubic.lines_at, Line.at, Line.sub, Line.shift, Line.addConst, Line.scale]
  ring
private theorem linePair_range (x y b d : ℤ) (n : ℕ) :
    6*(∑ t ∈ range n, (x+b*t)*(y+d*t)) =
      6*(n : ℤ)*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring
theorem windowCubic_eq (L R xLine yLine : Line) (b d a : ℤ) (l r : ℕ)
    (hl : L.at a = l) (hr : R.at a = r) (hle : l ≤ r) :
    (windowCubic L R xLine yLine b d).at a =
      6*(∑ t ∈ Ico l r, (xLine.at a+b*t)*(yLine.at a+d*t)) := by
  rw [windowCubic_at, hl, hr, sum_Ico_eq_sum_range]
  have hs : (∑ t ∈ range (r-l), (xLine.at a+b*(↑(l+t) : ℤ))*(yLine.at a+d*(↑(l+t) : ℤ))) =
      ∑ t ∈ range (r-l), ((xLine.at a+b*l)+b*t)*((yLine.at a+d*l)+d*t) := by
    apply sum_congr rfl
    intro t _
    push_cast
    ring
  rw [hs, linePair_range, Nat.cast_sub hle]
def prefixCubic (p : Quad) (q : Cubic) (n : ℕ) : ℤ :=
  let x : ℤ := n
  let t := x*(x-1)
  let u := t*(2*x-1)
  60*x*(p.constant*q.c0) +
    30*t*(p.constant*q.c1+p.linear*q.c0) +
    10*u*(p.constant*q.c2+p.linear*q.c1+p.square*q.c0) +
    15*t*t*(p.constant*q.c3+p.linear*q.c2+p.square*q.c1) +
    2*u*(3*t-1)*(p.linear*q.c3+p.square*q.c2) +
    5*t*t*(2*t-1)*(p.square*q.c3)
theorem prefix_eq (p : Quad) (q : Cubic) (n : ℕ) :
    prefixCubic p q n = 60*(∑ a ∈ range n, p.eval a * q.at a) := by
  induction n with
  | zero => simp [prefixCubic]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih]
    simp only [prefixCubic, Quad.eval, Cubic.at, Nat.cast_succ]
    ring
end P1_7_6_4
end
section
namespace P1_7_6_4
open Finset
open K1_14 (Shape)
open P1 (agreement)
open P1_7_6
structure Core where
  column : ℕ
  offset : ℕ
  step : ℕ
  cap : ℕ
  seed : Quad
  countLine : Line
  widthLine : Line
  widthSlope : ℤ
def Core.term (C : Core) (a t : ℕ) : ℤ :=
  (C.countLine.at a-t)*(C.widthLine.at a+C.widthSlope*t)
def Core.slice (C : Core) (x c a : ℕ) : Finset ℕ :=
  Ico (a+c) (min x (C.column-(C.offset+C.step*a)))
def Core.nonemptyEnd (C : Core) (x c : ℕ) : ℕ :=
  linearEnd (c+C.offset) (C.step+1) C.column (min C.cap (x-c))
def Core.switchEnd (C : Core) (x c : ℕ) : ℕ :=
  linearEnd (x+C.offset) C.step (C.column+1) (C.nonemptyEnd x c)
private theorem lt_nonemptyEnd (C : Core) (x c a : ℕ) :
    a < C.nonemptyEnd x c ↔ a < C.cap ∧ a+c < min x (C.column-(C.offset+C.step*a)) := by
  rw [Core.nonemptyEnd, lt_linearEnd, lt_min_iff, lt_min_iff, Nat.add_mul, Nat.one_mul]
  omega
private theorem lt_switchEnd (C : Core) (x c a : ℕ) :
    a < C.switchEnd x c ↔ a < C.nonemptyEnd x c ∧ x+C.offset+C.step*a ≤ C.column := by
  rw [Core.switchEnd, lt_linearEnd, Nat.lt_succ_iff]
def cubicInterval (p : Quad) (q : Cubic) (l r : ℕ) : ℤ :=
  if l < r then prefixCubic p q r - if l = 0 then 0 else prefixCubic p q l else 0
private theorem cubicInterval_eq (p : Quad) (q : Cubic) (l r : ℕ) :
    cubicInterval p q l r = 60*(∑ a ∈ Ico l r, p.eval a*q.at a) := by
  unfold cubicInterval
  by_cases h : l < r
  · rw [ite_eq_left h, sum_Ico_eq_sub _ h.le, mul_sub, ← prefix_eq, ← prefix_eq]
    split
    · subst l
      simp [prefixCubic]
    · rfl
  · rw [ite_eq_right h, Ico_eq_empty_of_le (by omega), sum_empty, mul_zero]
def Core.window (C : Core) (x c : ℕ) : ℤ :=
  let b := C.switchEnd x c
  let n := C.nonemptyEnd x c
  let L : Line := ⟨c,1⟩
  let fixed : Line := ⟨x,0⟩
  let falling : Line := ⟨(C.column : ℤ)-C.offset,-(C.step : ℤ)⟩
  let f := fun R => windowCubic L R C.countLine C.widthLine (-1) C.widthSlope
  cubicInterval C.seed (f fixed) 0 b + cubicInterval C.seed (f falling) b n
theorem Core.window_eq (C : Core) (x c : ℕ) :
    C.window x c = 360*(∑ a ∈ range C.cap, C.seed.eval a * ∑ t ∈ C.slice x c a, C.term a t) := by
  let n := C.nonemptyEnd x c
  let b := C.switchEnd x c
  let f := fun a : ℕ => C.seed.eval a * ∑ t ∈ C.slice x c a, C.term a t
  have hb : b ≤ n := Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((lt_switchEnd C x c n).mp h).1
  have hn : n ≤ C.cap := Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((lt_nonemptyEnd C x c C.cap).mp h).1
  have hs : (∑ a ∈ range n, f a) = ∑ a ∈ range C.cap, f a := by
    apply sum_subset (range_subset_range.mpr hn)
    intro a ha ha'
    have ha := mem_range.mp ha
    have hz : min x (C.column-(C.offset+C.step*a)) ≤ a+c := by
      by_contra! h
      exact ha' (mem_range.mpr ((lt_nonemptyEnd C x c a).mpr ⟨ha,h⟩))
    simp [f, Core.slice, Ico_eq_empty_of_le hz]
  rw [← hs, ← sum_range_add_sum_Ico f hb, mul_add]
  simp only [Core.window, ← Nat.Ico_zero_eq_range b, cubicInterval_eq]
  change 60*(∑ a ∈ Ico 0 b, _) + 60*(∑ a ∈ Ico b n, _) =
    360*(∑ a ∈ Ico 0 b, f a) + 360*(∑ a ∈ Ico b n, f a)
  have hmul : (360 : ℤ) = 60*6 := rfl
  rw [hmul]
  simp only [mul_assoc, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have hab := (mem_Ico.mp ha).2
    obtain ⟨han,hfix⟩ := (lt_switchEnd C x c a).mp hab
    have hav := ((lt_nonemptyEnd C x c a).mp han).2
    rw [show min x (C.column-(C.offset+C.step*a)) = x by omega] at hav
    have hv := windowCubic_eq ⟨(c : ℤ),1⟩ ⟨(x : ℤ),0⟩ C.countLine C.widthLine (-1)
      C.widthSlope a (a+c) x (by simp [Line.at, add_comm]) (by simp [Line.at]) hav.le
    rw [hv]
    simp only [f, Core.slice, min_eq_left (by omega : x ≤ C.column-(C.offset+C.step*a)), Core.term]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    ring
  · apply sum_congr rfl
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp ha
    have hav := ((lt_nonemptyEnd C x c a).mp ha₂).2
    have hfall : C.column-(C.offset+C.step*a) ≤ x := by
      by_contra! h
      exact (not_lt_of_ge ha₁) ((lt_switchEnd C x c a).mpr ⟨ha₂,by omega⟩)
    have hle : C.offset+C.step*a ≤ C.column := by omega
    rw [min_eq_right hfall] at hav
    have hv := windowCubic_eq ⟨(c : ℤ),1⟩
      ⟨(C.column : ℤ)-C.offset,-(C.step : ℤ)⟩ C.countLine C.widthLine (-1)
      C.widthSlope a (a+c) (C.column-(C.offset+C.step*a))
      (by simp [Line.at, add_comm])
      (by simp only [Line.at, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]; ring) hav.le
    rw [hv]
    simp only [f, Core.slice, min_eq_right hfall, Core.term]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    ring
theorem Core.prefix_eq (C : Core) (x J : ℕ) :
    C.window x 0 - C.window x (J+1) =
      360*(∑ t ∈ range x, ∑ a ∈ range C.cap,
        if a ≤ t ∧ t < a+(J+1) ∧ t+(C.offset+C.step*a) < C.column
        then C.seed.eval a*C.term a t else 0) := by
  rw [Core.window_eq, Core.window_eq, ← mul_sub, sum_comm (s := range x), ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  have hfilter (c : ℕ) :
      C.slice x c a = (range x).filter
        (fun t => a+c ≤ t ∧ t+(C.offset+C.step*a) < C.column) := by
    ext t
    simp only [Core.slice, mem_Ico, lt_min_iff, mem_filter, mem_range]
    omega
  simp_rw [hfilter, mul_sum, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hl : a ≤ t <;> by_cases hu : t < a+(J+1) <;>
    by_cases hk : t+(C.offset+C.step*a) < C.column <;>
    have hu' : a+(J+1) ≤ t ↔ ¬t < a+(J+1) := by omega
  all_goals omega
end P1_7_6_4
end
section
namespace P1_7_6
open Finset
open P1 (agreement)
open K1_14 (Shape slots triangle)
open P1_7 (debit)
theorem lt_seedEnd (s : Shape) (v d R a : ℕ) :
    a < seedEnd s v d R ↔ a < R ∧ (a+d)*v ≤ s.U := by
  unfold seedEnd
  by_cases hv : v = 0
  · simp [hv]
  · rw [ite_eq_right hv, lt_min_iff, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hv)]
    omega
theorem yStart_eq (E d t a : ℕ) (he : 0 < E) (ha : a ≤ t) :
    t-a+E*(a+d) = yStart E d t + (E-1)*a := by
  apply Int.ofNat_inj.mp
  simp only [yStart, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub he, Nat.cast_one]
  ring
theorem seedQuad_eq (s : Shape) (v d a : ℕ) (ha : (a+d)*v ≤ s.U) :
    (seedQuad s v d).eval a = 2*(slots s.U ((a+d)*v) : ℤ) := by
  let n := s.U-(a+d)*v
  have hc : (n : ℤ) = (s.U : ℤ)-((a : ℤ)+d)*v := by
    simp only [n, Nat.cast_sub ha, Nat.cast_add, Nat.cast_mul]
  have hp : ((n : ℤ)+1)*((n : ℤ)+2) = 2*(triangle n : ℤ) := by
    have ht := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n+1)))
    change (n+1)*(n+2)/2*2 = (n+1)*(n+2) at ht
    have hz := congrArg (fun k : ℕ => (k : ℤ)) ht
    change (↑(triangle n*2 : ℕ) : ℤ) = (↑((n+1)*(n+2) : ℕ) : ℤ) at hz
    push_cast at hz
    linarith
  rw [slots, ite_eq_left ha]
  change _ = 2*(triangle n : ℤ)
  rw [← hp, hc, seedQuad, Quad.eval_ofLines]
  ring
theorem sum_clipped {f g : ℕ → ℤ} {L R T : ℕ}
    (hr : ∀ a, a < T → a < R)
    (hz : ∀ a ∈ Ico L R, T ≤ a → f a = 0)
    (he : ∀ a ∈ Ico L T, f a = g a) :
    (∑ a ∈ Ico L R, f a) = ∑ a ∈ Ico L T, g a := by
  calc
    _ = ∑ a ∈ Ico L T, f a := by
      symm
      apply sum_subset
      · intro a ha
        exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1, hr a (mem_Ico.mp ha).2⟩
      · intro a ha hn
        exact hz a ha (le_of_not_gt fun h => hn (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,h⟩))
    _ = _ := sum_congr rfl he
end P1_7_6
end
section
namespace P1_7_6_4
open Finset
open K1_14 (Shape)
open P1 (agreement)
open P1_7_6
open P1_7_6 (lt_seedEnd)
def diagonalCore (C : Core) (J t : ℕ) : ℤ :=
  ∑ a ∈ range C.cap,
    if a ≤ t ∧ t < a+(J+1) ∧ t+(C.offset+C.step*a) < C.column
    then C.seed.eval a*C.term a t else 0
def corePrefix (C : Core) (J x : ℕ) : ℤ := C.window x 0 - C.window x (J+1)
end P1_7_6_4
end

end

-- merged module: R6960TerminalReceipts
section
section ZMerged_R6960TerminalArithmetic
set_option Elab.async true
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.TerminalArithmetic

open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)












































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
open P1_7_6 (rise_of_convex)














































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)








































































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)























































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
















































































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)






























































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)






































































end Lower6960.TerminalArithmetic
end
section
namespace Lower6960.TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan joinRows)











end Lower6960.TerminalArithmetic
end
namespace Lower6960.TerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectGain rectDebit)









end Lower6960.TerminalArithmetic

end ZMerged_R6960TerminalArithmetic

section ZMerged_R6960TerminalReceipts
set_option Elab.async true
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
namespace Lower6960.TerminalReceipts
open TerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

def terminalBank : P1_7.Bank := ⟨⟨4500,6286,1329,748778⟩,2693670660997120,42045879552530⟩

private theorem moment_6286_1329_part0 :
    blockEstimate 6286 1329 1329 128 = 2214802720 := by decide +kernel
private theorem moment_6286_1329_part1 :
    blockEstimate 6286 1329 1457 128 = 15027586336 := by decide +kernel
private theorem moment_6286_1329_part2 :
    blockEstimate 6286 1329 1585 128 = 39811962144 := by decide +kernel
private theorem moment_6286_1329_part3 :
    blockEstimate 6286 1329 1713 128 = 75762623776 := by decide +kernel
private theorem moment_6286_1329_part4 :
    blockEstimate 6286 1329 1841 128 = 122074264864 := by decide +kernel
private theorem moment_6286_1329_part5 :
    blockEstimate 6286 1329 1969 128 = 177941579040 := by decide +kernel
private theorem moment_6286_1329_part6 :
    blockEstimate 6286 1329 2097 128 = 242559259936 := by decide +kernel
private theorem moment_6286_1329_part7 :
    blockEstimate 6286 1329 2225 128 = 315122001184 := by decide +kernel
private theorem moment_6286_1329_part8 :
    blockEstimate 6286 1329 2353 128 = 394824496416 := by decide +kernel
private theorem moment_6286_1329_part9 :
    blockEstimate 6286 1329 2481 128 = 480861439264 := by decide +kernel
private theorem moment_6286_1329_part10 :
    blockEstimate 6286 1329 2609 128 = 572025083140 := by decide +kernel
private theorem moment_6286_1329_part11 :
    blockEstimate 6286 1329 2737 128 = 662020927680 := by decide +kernel
private theorem moment_6286_1329_part12 :
    blockEstimate 6286 1329 2865 128 = 746536235200 := by decide +kernel
private theorem moment_6286_1329_part13 :
    blockEstimate 6286 1329 2993 128 = 825473118400 := by decide +kernel
private theorem moment_6286_1329_part14 :
    blockEstimate 6286 1329 3121 128 = 898831577280 := by decide +kernel
private theorem moment_6286_1329_part15 :
    blockEstimate 6286 1329 3249 128 = 966611611840 := by decide +kernel
private theorem moment_6286_1329_part16 :
    blockEstimate 6286 1329 3377 128 = 1028813222080 := by decide +kernel
private theorem moment_6286_1329_part17 :
    blockEstimate 6286 1329 3505 128 = 1085436408000 := by decide +kernel
private theorem moment_6286_1329_part18 :
    blockEstimate 6286 1329 3633 128 = 1136481169600 := by decide +kernel
private theorem moment_6286_1329_part19 :
    blockEstimate 6286 1329 3761 128 = 1181947506880 := by decide +kernel
private theorem moment_6286_1329_part20 :
    blockEstimate 6286 1329 3889 128 = 1221835419840 := by decide +kernel
private theorem moment_6286_1329_part21 :
    blockEstimate 6286 1329 4017 128 = 1256144908480 := by decide +kernel
private theorem moment_6286_1329_part22 :
    blockEstimate 6286 1329 4145 128 = 1284875972800 := by decide +kernel
private theorem moment_6286_1329_part23 :
    blockEstimate 6286 1329 4273 128 = 1308028612800 := by decide +kernel
private theorem moment_6286_1329_part24 :
    blockEstimate 6286 1329 4401 128 = 1325602828480 := by decide +kernel
private theorem moment_6286_1329_part25 :
    blockEstimate 6286 1329 4529 128 = 1337598619840 := by decide +kernel
private theorem moment_6286_1329_part26 :
    blockEstimate 6286 1329 4657 128 = 1344015986880 := by decide +kernel
private theorem moment_6286_1329_part27 :
    blockEstimate 6286 1329 4785 128 = 1344854929600 := by decide +kernel
private theorem moment_6286_1329_part28 :
    blockEstimate 6286 1329 4913 128 = 1340115448000 := by decide +kernel
private theorem moment_6286_1329_part29 :
    blockEstimate 6286 1329 5041 128 = 1329797542080 := by decide +kernel
private theorem moment_6286_1329_part30 :
    blockEstimate 6286 1329 5169 128 = 1313901211840 := by decide +kernel
private theorem moment_6286_1329_part31 :
    blockEstimate 6286 1329 5297 128 = 1292426457280 := by decide +kernel
private theorem moment_6286_1329_part32 :
    blockEstimate 6286 1329 5425 128 = 1265373278400 := by decide +kernel
private theorem moment_6286_1329_part33 :
    blockEstimate 6286 1329 5553 128 = 1232741675200 := by decide +kernel
private theorem moment_6286_1329_part34 :
    blockEstimate 6286 1329 5681 128 = 1194531647680 := by decide +kernel
private theorem moment_6286_1329_part35 :
    blockEstimate 6286 1329 5809 128 = 1150743195840 := by decide +kernel
private theorem moment_6286_1329_part36 :
    blockEstimate 6286 1329 5937 128 = 1101376319680 := by decide +kernel
private theorem moment_6286_1329_part37 :
    blockEstimate 6286 1329 6065 128 = 1046431019200 := by decide +kernel
private theorem moment_6286_1329_part38 :
    blockEstimate 6286 1329 6193 128 = 985920946437 := by decide +kernel
private theorem moment_6286_1329_part39 :
    blockEstimate 6286 1329 6321 128 = 921179065408 := by decide +kernel
private theorem moment_6286_1329_part40 :
    blockEstimate 6286 1329 6449 128 = 854891400374 := by decide +kernel
private theorem moment_6286_1329_part41 :
    blockEstimate 6286 1329 6577 128 = 787869474317 := by decide +kernel
private theorem moment_6286_1329_part42 :
    blockEstimate 6286 1329 6705 128 = 720673141815 := by decide +kernel
private theorem moment_6286_1329_part43 :
    blockEstimate 6286 1329 6833 128 = 653842881703 := by decide +kernel
private theorem moment_6286_1329_part44 :
    blockEstimate 6286 1329 6961 128 = 587899797345 := by decide +kernel
private theorem moment_6286_1329_part45 :
    blockEstimate 6286 1329 7089 128 = 523345615005 := by decide +kernel
private theorem moment_6286_1329_part46 :
    blockEstimate 6286 1329 7217 128 = 460662686400 := by decide +kernel
private theorem moment_6286_1329_part47 :
    blockEstimate 6286 1329 7345 128 = 400313987006 := by decide +kernel
private theorem moment_6286_1329_part48 :
    blockEstimate 6286 1329 7473 128 = 342743116198 := by decide +kernel
private theorem moment_6286_1329_part49 :
    blockEstimate 6286 1329 7601 128 = 288069435510 := by decide +kernel
private theorem moment_6286_1329_part50 :
    blockEstimate 6286 1329 7729 128 = 236803710816 := by decide +kernel
private theorem moment_6286_1329_part51 :
    blockEstimate 6286 1329 7857 128 = 189859721056 := by decide +kernel
private theorem moment_6286_1329_part52 :
    blockEstimate 6286 1329 7985 128 = 147494272864 := by decide +kernel
private theorem moment_6286_1329_part53 :
    blockEstimate 6286 1329 8113 128 = 109959024480 := by decide +kernel
private theorem moment_6286_1329_part54 :
    blockEstimate 6286 1329 8241 128 = 77505634144 := by decide +kernel
private theorem moment_6286_1329_part55 :
    blockEstimate 6286 1329 8369 128 = 50385760096 := by decide +kernel
private theorem moment_6286_1329_part56 :
    blockEstimate 6286 1329 8497 128 = 28851060576 := by decide +kernel
private theorem moment_6286_1329_part57 :
    blockEstimate 6286 1329 8625 128 = 13153193824 := by decide +kernel
private theorem moment_6286_1329_part58 :
    blockEstimate 6286 1329 8753 128 = 3543818080 := by decide +kernel
private theorem moment_6286_1329_part59 :
    blockEstimate 6286 1329 8881 63 = 139859376 := by decide +kernel
private theorem moment_6286_1329_join0 :
    blockEstimate 6286 1329 1457 256 = 54839548480 :=
  block_append moment_6286_1329_part1 moment_6286_1329_part2 rfl rfl rfl
private theorem moment_6286_1329_join1 :
    blockEstimate 6286 1329 1329 384 = 57054351200 :=
  block_append moment_6286_1329_part0 moment_6286_1329_join0 rfl rfl rfl
private theorem moment_6286_1329_join2 :
    blockEstimate 6286 1329 1713 256 = 197836888640 :=
  block_append moment_6286_1329_part3 moment_6286_1329_part4 rfl rfl rfl
private theorem moment_6286_1329_join3 :
    blockEstimate 6286 1329 1969 256 = 420500838976 :=
  block_append moment_6286_1329_part5 moment_6286_1329_part6 rfl rfl rfl
private theorem moment_6286_1329_join4 :
    blockEstimate 6286 1329 1713 512 = 618337727616 :=
  block_append moment_6286_1329_join2 moment_6286_1329_join3 rfl rfl rfl
private theorem moment_6286_1329_join5 :
    blockEstimate 6286 1329 1329 896 = 675392078816 :=
  block_append moment_6286_1329_join1 moment_6286_1329_join4 rfl rfl rfl
private theorem moment_6286_1329_join6 :
    blockEstimate 6286 1329 2225 256 = 709946497600 :=
  block_append moment_6286_1329_part7 moment_6286_1329_part8 rfl rfl rfl
private theorem moment_6286_1329_join7 :
    blockEstimate 6286 1329 2481 256 = 1052886522404 :=
  block_append moment_6286_1329_part9 moment_6286_1329_part10 rfl rfl rfl
private theorem moment_6286_1329_join8 :
    blockEstimate 6286 1329 2225 512 = 1762833020004 :=
  block_append moment_6286_1329_join6 moment_6286_1329_join7 rfl rfl rfl
private theorem moment_6286_1329_join9 :
    blockEstimate 6286 1329 2737 256 = 1408557162880 :=
  block_append moment_6286_1329_part11 moment_6286_1329_part12 rfl rfl rfl
private theorem moment_6286_1329_join10 :
    blockEstimate 6286 1329 2993 256 = 1724304695680 :=
  block_append moment_6286_1329_part13 moment_6286_1329_part14 rfl rfl rfl
private theorem moment_6286_1329_join11 :
    blockEstimate 6286 1329 2737 512 = 3132861858560 :=
  block_append moment_6286_1329_join9 moment_6286_1329_join10 rfl rfl rfl
private theorem moment_6286_1329_join12 :
    blockEstimate 6286 1329 2225 1024 = 4895694878564 :=
  block_append moment_6286_1329_join8 moment_6286_1329_join11 rfl rfl rfl
private theorem moment_6286_1329_join13 :
    blockEstimate 6286 1329 1329 1920 = 5571086957380 :=
  block_append moment_6286_1329_join5 moment_6286_1329_join12 rfl rfl rfl
private theorem moment_6286_1329_join14 :
    blockEstimate 6286 1329 3377 256 = 2114249630080 :=
  block_append moment_6286_1329_part16 moment_6286_1329_part17 rfl rfl rfl
private theorem moment_6286_1329_join15 :
    blockEstimate 6286 1329 3249 384 = 3080861241920 :=
  block_append moment_6286_1329_part15 moment_6286_1329_join14 rfl rfl rfl
private theorem moment_6286_1329_join16 :
    blockEstimate 6286 1329 3633 256 = 2318428676480 :=
  block_append moment_6286_1329_part18 moment_6286_1329_part19 rfl rfl rfl
private theorem moment_6286_1329_join17 :
    blockEstimate 6286 1329 3889 256 = 2477980328320 :=
  block_append moment_6286_1329_part20 moment_6286_1329_part21 rfl rfl rfl
private theorem moment_6286_1329_join18 :
    blockEstimate 6286 1329 3633 512 = 4796409004800 :=
  block_append moment_6286_1329_join16 moment_6286_1329_join17 rfl rfl rfl
private theorem moment_6286_1329_join19 :
    blockEstimate 6286 1329 3249 896 = 7877270246720 :=
  block_append moment_6286_1329_join15 moment_6286_1329_join18 rfl rfl rfl
private theorem moment_6286_1329_join20 :
    blockEstimate 6286 1329 4145 256 = 2592904585600 :=
  block_append moment_6286_1329_part22 moment_6286_1329_part23 rfl rfl rfl
private theorem moment_6286_1329_join21 :
    blockEstimate 6286 1329 4401 256 = 2663201448320 :=
  block_append moment_6286_1329_part24 moment_6286_1329_part25 rfl rfl rfl
private theorem moment_6286_1329_join22 :
    blockEstimate 6286 1329 4145 512 = 5256106033920 :=
  block_append moment_6286_1329_join20 moment_6286_1329_join21 rfl rfl rfl
private theorem moment_6286_1329_join23 :
    blockEstimate 6286 1329 4657 256 = 2688870916480 :=
  block_append moment_6286_1329_part26 moment_6286_1329_part27 rfl rfl rfl
private theorem moment_6286_1329_join24 :
    blockEstimate 6286 1329 4913 256 = 2669912990080 :=
  block_append moment_6286_1329_part28 moment_6286_1329_part29 rfl rfl rfl
private theorem moment_6286_1329_join25 :
    blockEstimate 6286 1329 4657 512 = 5358783906560 :=
  block_append moment_6286_1329_join23 moment_6286_1329_join24 rfl rfl rfl
private theorem moment_6286_1329_join26 :
    blockEstimate 6286 1329 4145 1024 = 10614889940480 :=
  block_append moment_6286_1329_join22 moment_6286_1329_join25 rfl rfl rfl
private theorem moment_6286_1329_join27 :
    blockEstimate 6286 1329 3249 1920 = 18492160187200 :=
  block_append moment_6286_1329_join19 moment_6286_1329_join26 rfl rfl rfl
private theorem moment_6286_1329_join28 :
    blockEstimate 6286 1329 1329 3840 = 24063247144580 :=
  block_append moment_6286_1329_join13 moment_6286_1329_join27 rfl rfl rfl
private theorem moment_6286_1329_join29 :
    blockEstimate 6286 1329 5297 256 = 2557799735680 :=
  block_append moment_6286_1329_part31 moment_6286_1329_part32 rfl rfl rfl
private theorem moment_6286_1329_join30 :
    blockEstimate 6286 1329 5169 384 = 3871700947520 :=
  block_append moment_6286_1329_part30 moment_6286_1329_join29 rfl rfl rfl
private theorem moment_6286_1329_join31 :
    blockEstimate 6286 1329 5553 256 = 2427273322880 :=
  block_append moment_6286_1329_part33 moment_6286_1329_part34 rfl rfl rfl
private theorem moment_6286_1329_join32 :
    blockEstimate 6286 1329 5809 256 = 2252119515520 :=
  block_append moment_6286_1329_part35 moment_6286_1329_part36 rfl rfl rfl
private theorem moment_6286_1329_join33 :
    blockEstimate 6286 1329 5553 512 = 4679392838400 :=
  block_append moment_6286_1329_join31 moment_6286_1329_join32 rfl rfl rfl
private theorem moment_6286_1329_join34 :
    blockEstimate 6286 1329 5169 896 = 8551093785920 :=
  block_append moment_6286_1329_join30 moment_6286_1329_join33 rfl rfl rfl
private theorem moment_6286_1329_join35 :
    blockEstimate 6286 1329 6065 256 = 2032351965637 :=
  block_append moment_6286_1329_part37 moment_6286_1329_part38 rfl rfl rfl
private theorem moment_6286_1329_join36 :
    blockEstimate 6286 1329 6321 256 = 1776070465782 :=
  block_append moment_6286_1329_part39 moment_6286_1329_part40 rfl rfl rfl
private theorem moment_6286_1329_join37 :
    blockEstimate 6286 1329 6065 512 = 3808422431419 :=
  block_append moment_6286_1329_join35 moment_6286_1329_join36 rfl rfl rfl
private theorem moment_6286_1329_join38 :
    blockEstimate 6286 1329 6577 256 = 1508542616132 :=
  block_append moment_6286_1329_part41 moment_6286_1329_part42 rfl rfl rfl
private theorem moment_6286_1329_join39 :
    blockEstimate 6286 1329 6833 256 = 1241742679048 :=
  block_append moment_6286_1329_part43 moment_6286_1329_part44 rfl rfl rfl
private theorem moment_6286_1329_join40 :
    blockEstimate 6286 1329 6577 512 = 2750285295180 :=
  block_append moment_6286_1329_join38 moment_6286_1329_join39 rfl rfl rfl
private theorem moment_6286_1329_join41 :
    blockEstimate 6286 1329 6065 1024 = 6558707726599 :=
  block_append moment_6286_1329_join37 moment_6286_1329_join40 rfl rfl rfl
private theorem moment_6286_1329_join42 :
    blockEstimate 6286 1329 5169 1920 = 15109801512519 :=
  block_append moment_6286_1329_join34 moment_6286_1329_join41 rfl rfl rfl
private theorem moment_6286_1329_join43 :
    blockEstimate 6286 1329 7217 256 = 860976673406 :=
  block_append moment_6286_1329_part46 moment_6286_1329_part47 rfl rfl rfl
private theorem moment_6286_1329_join44 :
    blockEstimate 6286 1329 7089 384 = 1384322288411 :=
  block_append moment_6286_1329_part45 moment_6286_1329_join43 rfl rfl rfl
private theorem moment_6286_1329_join45 :
    blockEstimate 6286 1329 7473 256 = 630812551708 :=
  block_append moment_6286_1329_part48 moment_6286_1329_part49 rfl rfl rfl
private theorem moment_6286_1329_join46 :
    blockEstimate 6286 1329 7729 256 = 426663431872 :=
  block_append moment_6286_1329_part50 moment_6286_1329_part51 rfl rfl rfl
private theorem moment_6286_1329_join47 :
    blockEstimate 6286 1329 7473 512 = 1057475983580 :=
  block_append moment_6286_1329_join45 moment_6286_1329_join46 rfl rfl rfl
private theorem moment_6286_1329_join48 :
    blockEstimate 6286 1329 7089 896 = 2441798271991 :=
  block_append moment_6286_1329_join44 moment_6286_1329_join47 rfl rfl rfl
private theorem moment_6286_1329_join49 :
    blockEstimate 6286 1329 7985 256 = 257453297344 :=
  block_append moment_6286_1329_part52 moment_6286_1329_part53 rfl rfl rfl
private theorem moment_6286_1329_join50 :
    blockEstimate 6286 1329 8241 256 = 127891394240 :=
  block_append moment_6286_1329_part54 moment_6286_1329_part55 rfl rfl rfl
private theorem moment_6286_1329_join51 :
    blockEstimate 6286 1329 7985 512 = 385344691584 :=
  block_append moment_6286_1329_join49 moment_6286_1329_join50 rfl rfl rfl
private theorem moment_6286_1329_join52 :
    blockEstimate 6286 1329 8497 256 = 42004254400 :=
  block_append moment_6286_1329_part56 moment_6286_1329_part57 rfl rfl rfl
private theorem moment_6286_1329_join53 :
    blockEstimate 6286 1329 8753 191 = 3683677456 :=
  block_append moment_6286_1329_part58 moment_6286_1329_part59 rfl rfl rfl
private theorem moment_6286_1329_join54 :
    blockEstimate 6286 1329 8497 447 = 45687931856 :=
  block_append moment_6286_1329_join52 moment_6286_1329_join53 rfl rfl rfl
private theorem moment_6286_1329_join55 :
    blockEstimate 6286 1329 7985 959 = 431032623440 :=
  block_append moment_6286_1329_join51 moment_6286_1329_join54 rfl rfl rfl
private theorem moment_6286_1329_join56 :
    blockEstimate 6286 1329 7089 1855 = 2872830895431 :=
  block_append moment_6286_1329_join48 moment_6286_1329_join55 rfl rfl rfl
private theorem moment_6286_1329_join57 :
    blockEstimate 6286 1329 5169 3775 = 17982632407950 :=
  block_append moment_6286_1329_join42 moment_6286_1329_join56 rfl rfl rfl
private theorem moment_6286_1329_join58 :
    blockEstimate 6286 1329 1329 7615 = 42045879552530 :=
  block_append moment_6286_1329_join28 moment_6286_1329_join57 rfl rfl rfl

private theorem moment_6286_1329 : momentEstimate 6286 1329 = 42045879552530 := moment_6286_1329_join58


theorem bank_checked : P3_7_1.BankOK terminalBank :=
  P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) moment_6286_1329











































































































































































































































































































































































































































































































































































































































































end Lower6960.TerminalReceipts

end ZMerged_R6960TerminalReceipts

end
