import ProximityPrize.SubmissionBinaryLower.JetInterface

/-!
The degree-eight decomposition of g=f/u in the separating coordinate u.
These lemmas are purely algebraic, independent of global degree estimates.
-/
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

/-- Coefficients in a basis of eighth powers times 1,u,...,u^7. -/
structure Coeff (F : Type*) where
  a : F
  b : F
  c : F
  d : F
  e : F
  h : F
  i : F
  j : F

variable (s : Coeff F) (u : F)

def c0 : F := s.a ^ 8 + u ^ 4 * s.e ^ 8
def c1 : F := s.b ^ 8 + u ^ 4 * s.h ^ 8
def c2 : F := s.c ^ 8 + u ^ 4 * s.i ^ 8
def c3 : F := s.d ^ 8 + u ^ 4 * s.j ^ 8

def g : F := c0 s u + u * c1 s u + u ^ 2 * c2 s u + u ^ 3 * c3 s u
def g1 : F := c1 s u + u ^ 2 * c3 s u
def g2 : F := c2 s u + u * c3 s u
def g3 : F := c3 s u
def g4 : F := s.e ^ 8 + u * s.h ^ 8 + u ^ 2 * s.i ^ 8 + u ^ 3 * s.j ^ 8
def g5 : F := s.h ^ 8 + u ^ 2 * s.j ^ 8

def determinant : F := g s u * g3 s u + g1 s u * g2 s u
def detector : F := g s u * g5 s u + g1 s u * g4 s u
def middle : F := s.a * s.j + s.b * s.i + s.c * s.h + s.d * s.e

private theorem add8 (x y : F) : (x+y)^8 = x^8+y^8 := by
  simpa only [show (2 : ℕ)^3 = 8 by decide] using add_pow_char_pow x y 2 3

theorem determinant_eq :
    determinant s u = c0 s u * c3 s u + c1 s u * c2 s u := by
  unfold determinant g g1 g2 g3
  linear_combination CharTwo.two_eq_zero (R := F) *
    (u * c1 s u * c3 s u + u ^ 2 * c2 s u * c3 s u + u ^ 3 * c3 s u ^ 2)

theorem determinant_expansion :
    determinant s u =
      (s.a * s.d + s.b * s.c + u * (s.e * s.j + s.h * s.i)) ^ 8 +
      u ^ 4 * middle s ^ 8 := by
  rw [determinant_eq]
  unfold c0 c1 c2 c3 middle
  simp only [add8, mul_pow]
  ring

theorem detector_expansion :
    detector s u =
      (s.a * s.h + s.b * s.e) ^ 8 + u ^ 2 * middle s ^ 8 +
      u ^ 4 * (s.c * s.j + s.d * s.i) ^ 8 := by
  unfold detector g g1 g4 g5 c0 c1 c2 c3 middle
  simp only [add8, mul_pow]
  linear_combination CharTwo.two_eq_zero (R := F) *
    ((u * s.b^8 + u^3 * s.d^8) * (s.h^8 + u^2 * s.j^8) +
      u^4 * (s.e^8 + u*s.h^8 + u^2*s.i^8 + u^3*s.j^8) *
        (s.h^8 + u^2*s.j^8))

theorem middle_zero_of_three_terms {x m y u : F} (hu : ∀ z : F, z^2 ≠ u)
    (h : x^8 + u^2 * m^8 + u^4 * y^8 = 0) : m = 0 := by
  have hs : (x^4 + u * m^4 + u^2 * y^4)^2 = 0 := by
    rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
    convert h using 1; ring
  have he : x^4 + u * m^4 + u^2 * y^4 = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hs
  by_contra hm
  apply hu ((x^2 + u * y^2) / m^2)
  rw [div_pow, add_pow_char _ _ 2]
  apply (div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hm))).mpr
  linear_combination he - CharTwo.two_eq_zero (R := F) * (u * m^4)

/-- The correct zero case is an eighth-power conclusion on the determinant.
It does not exclude order six at a simple zero of u. -/
theorem determinant_eighth_of_detector_zero
    (hu : ∀ z : F, z^2 ≠ u) (h : detector s u = 0) :
    ∃ z : F, determinant s u = z ^ 8 := by
  have hm : middle s = 0 := middle_zero_of_three_terms hu
    ((detector_expansion s u).symm.trans h)
  refine ⟨s.a * s.d + s.b * s.c + u * (s.e * s.j + s.h * s.i), ?_⟩
  rw [determinant_expansion, hm, zero_pow (by decide : 8 ≠ 0), mul_zero, add_zero]

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

private theorem split4 (u x y : F) : x ^ 8 + u ^ 4 * y ^ 8 = (x ^ 2 + u * y ^ 2)^4 := by
  rw [show (x ^ 2 + u * y ^ 2)^4 = (x ^ 2)^4 + (u * y ^ 2)^4 from
    add_pow_char_pow _ _ 2 2]
  ring

variable (s : Coeff F) (u : F)

/-- If both determinants vanish, the ratio of the even and odd parts of g
is a fourth power. The formula only needs the second determinant. -/
theorem even_over_odd_fourth (hd : determinant s u = 0) (hn : g1 s u ≠ 0) :
    ∃ z : F, (g s u + u * g1 s u) / g1 s u = z ^ 4 := by
  rw [determinant_eq] at hd
  have he : g s u + u * g1 s u = c0 s u + u ^ 2 * c2 s u := by
    unfold g g1
    linear_combination CharTwo.two_eq_zero (R := F) * (u * c1 s u + u ^ 3 * c3 s u)
  rw [he]
  by_cases hb : c1 s u = 0
  · have hj : c3 s u ≠ 0 := by
      intro heq
      apply hn
      simp only [g1, hb, heq, mul_zero, add_zero]
    have ha : c0 s u = 0 := by
      rw [hb, zero_mul, add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hj
    refine ⟨(s.c ^ 2 + u * s.i ^ 2) / (s.d ^ 2 + u * s.j ^ 2), ?_⟩
    rw [div_pow, ← split4, ← split4]
    change _ = c2 s u / c3 s u
    apply (div_eq_div_iff hn hj).mpr
    rw [ha]
    unfold g1
    rw [hb]
    ring
  · refine ⟨(s.a ^ 2 + u * s.e ^ 2) / (s.b ^ 2 + u * s.h ^ 2), ?_⟩
    rw [div_pow, ← split4, ← split4]
    change _ = c0 s u / c1 s u
    apply (div_eq_div_iff hn hb).mpr
    unfold g1
    linear_combination u^2 * hd -
      CharTwo.two_eq_zero (R := F) * (u^2 * c0 s u * c3 s u)

/-- Normalized logarithmic derivative with respect to the coordinate u. -/
theorem log_fourth (hd : determinant s u = 0) (hn : g1 s u ≠ 0) :
    ∃ z : F, (g s u + u * g1 s u) / (u * g s u) = z ^ 4 / (u * (u + z ^ 4)) := by
  obtain ⟨z,hz⟩ := even_over_odd_fourth s u hd hn
  refine ⟨z, ?_⟩
  have eq1 : g s u + u * g1 s u = z ^ 4 * g1 s u := (div_eq_iff hn).mp hz
  have eq2 : u * g s u = (u * (u + z ^ 4)) * g1 s u := by
    linear_combination u * eq1 - CharTwo.two_eq_zero (R := F) * (u ^ 2 * g1 s u)
  rw [eq1, eq2]
  exact mul_div_mul_right _ _ hn

/-- At a simple u-zero, ord(u+z^4)=min(1,4 ord z) since 4 ord z ≠ 1.
An even logarithmic order is at least 2, and the near case gains two more
units beyond the ordinary lower bound 4. -/
theorem log_charge (m L : ℤ)
    (h : L = 4*m - (1 + min 1 (4*m))) :
    (0 ≤ L → 2 ≤ L) ∧ (4 ≤ L → 6 ≤ L) := by
  omega

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

/-- Change from the initial separating coordinate X to any nonsquare u. -/
theorem move_coordinate {x u : F}
    (source : ∀ f : F, ∃ a b : F, f = a^2 + x*b^2)
    (hu : ∀ z : F, z^2 ≠ u) (f : F) :
    ∃ a b : F, f = a^2 + u*b^2 := by
  obtain ⟨a,b,hf⟩ := source f
  obtain ⟨c,d,he⟩ := source u
  have hn : d ≠ 0 := by
    intro h
    apply hu c
    simpa [h] using he.symm
  let z := b/d
  have hz : d*z = b := by unfold z; exact mul_div_cancel₀ _ hn
  refine ⟨a+c*z,z,?_⟩
  rw [hf, he, add_pow_char _ _ 2, ← hz]
  linear_combination -CharTwo.two_eq_zero (R := F) * (c^2 * z^2)

theorem quartic_coordinates {u : F}
    (src : ∀ f : F, ∃ a b : F, f = a^2 + u*b^2) (f : F) :
    ∃ a b c d : F, f = a^4 + u*b^4 + u^2*c^4 + u^3*d^4 := by
  obtain ⟨x,y,h⟩ := src f
  obtain ⟨a,c,hx⟩ := src x
  obtain ⟨b,d,hy⟩ := src y
  refine ⟨a,b,c,d,?_⟩
  rw [h,hx,hy,add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring

theorem eighth_coordinates {u : F}
    (src : ∀ f : F, ∃ a b : F, f = a^2 + u*b^2) (f : F) :
    ∃ s : Coeff F, f = g s u := by
  obtain ⟨x,y,h⟩ := src f
  obtain ⟨a,c,e,i,hx⟩ := quartic_coordinates src x
  obtain ⟨b,d,t,j,hy⟩ := quartic_coordinates src y
  refine ⟨⟨a,b,c,d,e,t,i,j⟩,?_⟩
  rw [h,hx,hy]
  simp only [add_pow_char _ _ 2, g, c0, c1, c2, c3]
  ring

theorem quotient_coordinates {x u : F}
    (source : ∀ f : F, ∃ a b : F, f = a^2 + x*b^2)
    (hu : ∀ z : F, z^2 ≠ u) (f : F) :
    ∃ s : Coeff F, f = u * g s u := by
  have hn : u ≠ 0 := by
    intro h
    apply hu 0
    simp [h]
  obtain ⟨s,hs⟩ := eighth_coordinates (move_coordinate source hu) (f/u)
  exact ⟨s, by rw [← hs, mul_div_cancel₀ _ hn]⟩

/-- Write g as A+u^4 B. At a simple u-zero the orders of A and u^4 B
are in different halves of their residue classes modulo eight. -/
def lowPart (s : Coeff F) (u : F) : F :=
  s.a^8 + u*s.b^8 + u^2*s.c^8 + u^3*s.d^8

def lowOdd (s : Coeff F) (u : F) : F := s.b^8 + u^2*s.d^8

omit [CharP F 2] in
theorem g_split (s : Coeff F) (u : F) :
    g s u = lowPart s u + u^4*g4 s u := by
  unfold g lowPart g4 c0 c1 c2 c3
  ring

omit [CharP F 2] in
theorem g1_split (s : Coeff F) (u : F) :
    g1 s u = lowOdd s u + u^4*g5 s u := by
  unfold g1 lowOdd g5 c1 c3
  ring

theorem detector_split (s : Coeff F) (u : F) :
    detector s u = lowPart s u * g5 s u + lowOdd s u * g4 s u := by
  unfold detector
  rw [g_split, g1_split]
  linear_combination CharTwo.two_eq_zero (R := F) * (u^4 * g4 s u * g5 s u)

theorem detector_square (s : Coeff F) (u : F) : ∃ z : F, detector s u = z ^ 2 := by
  refine ⟨(s.a*s.h+s.b*s.e)^4 + u * middle s ^ 4 +
    u^2 * (s.c*s.j+s.d*s.i)^4, ?_⟩
  rw [detector_expansion, add_pow_char _ _ 2, add_pow_char _ _ 2]
  ring

/-- At a simple u-zero, g=f/u has order b-1. When D is an eighth power,
the valuation d of A^4 D/g² is fixed modulo eight. -/
theorem determinant_charge (b r d : ℤ)
    (hd : d = 8*r - 2*(b-1)) (h : -2 ≤ d) :
    (b%4=0 → 2 ≤ d) ∧ (b%4=1 → 0 ≤ d) ∧ (b%4=2 → -2 ≤ d) ∧
      (b%4=3 → 4 ≤ d) := by
  omega

/-- The two blocks have distinct valuations. Their odd parts lose at most
one degree. The detector is a square, so the final bound is even. -/
theorem simple_detector_charge (b a h r : ℤ)
    (ha : a%8 ≤ 3) (hh : 4 ≤ h%8) (hb : b-1 = min a h)
    (hr : a+h-5-2*(b-1) ≤ 2*r) :
    (b%4=0 → -4 ≤ 2*r) ∧ (b%4=1 → 0 ≤ 2*r) ∧
    (b%4=2 → -2 ≤ 2*r) ∧ (b%4=3 → -2 ≤ 2*r) := by
  omega

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

/-- These fields are the existing finite-place lemmas in NativePlaceDegree6407.
The value assigned to zero is never constrained. -/
structure Place (F : Type*) [Field F] where
  ord : F → ℤ
  mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  pow : ∀ {x : F}, x ≠ 0 → ∀ n : ℕ, ord (x^n) = n * ord x
  div : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord (x/y) = ord x - ord y
  add : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
    min (ord x) (ord y) ≤ ord (x+y)
  lt : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord x < ord y →
    x+y ≠ 0 ∧ ord (x+y) = ord x

variable (p : Place F) (s : Coeff F) (u : F)
omit [CharP F 2] in
theorem Place.distinct {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : p.ord x ≠ p.ord y) : x+y ≠ 0 ∧ p.ord (x+y) = min (p.ord x) (p.ord y) := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le]
    exact p.lt hx hy h
  · rw [min_eq_right h.le, add_comm x y]
    exact p.lt hy hx h

/-- At a simple u-zero the degenerate determinant forces an improved
logarithmic charge. Multiplication by the derivative of u costs nothing. -/
theorem zero_local {du : F}
    (hu : u ≠ 0) (hdu : du ≠ 0) (h1 : p.ord u = 1) (h0 : p.ord du = 0)
    (hg : g s u ≠ 0) (hd : determinant s u = 0)
    (hf : g s u + u * g1 s u ≠ 0) :
    let l := p.ord (du * ((g s u + u * g1 s u) / (u * g s u)))
    (0 ≤ l → 2 ≤ l) ∧ (4 ≤ l → 6 ≤ l) := by
  dsimp only
  rw [p.mul hdu (div_ne_zero hf (mul_ne_zero hu hg)), h0, zero_add]
  by_cases hn : g1 s u = 0
  · rw [hn, mul_zero, add_zero, p.div hg (mul_ne_zero hu hg), p.mul hu hg,h1]
    omega
  obtain ⟨z,hz⟩ := log_fourth s u hd hn
  have zh : z ≠ 0 := by
    intro hz0
    apply div_ne_zero hf (mul_ne_zero hu hg)
    simpa [hz0] using hz
  have pz : p.ord (z^4) = 4 * p.ord z := by simpa using p.pow zh 4
  have diff : p.ord u ≠ p.ord (z^4) := by omega
  have hs := p.distinct hu (pow_ne_zero 4 zh) diff
  rw [hz,p.div (pow_ne_zero 4 zh) (mul_ne_zero hu hs.1), p.mul hu hs.1,
    hs.2, pz, h1]
  exact log_charge (p.ord z) _ rfl

/-- Simple-point bound for the nonzero determinant, with f=u g. -/
theorem determinant_local {A : F}
    (ns : ∀ z : F, z^2 ≠ u) (hu : u ≠ 0) (hA : A ≠ 0)
    (h1 : p.ord u = 1) (h0 : p.ord A = 0) (hg : g s u ≠ 0)
    (he : detector s u = 0) (hd : determinant s u ≠ 0)
    (lower : -3 ≤ p.ord (A^4 * determinant s u / (g s u)^2)) :
    let b := p.ord (u * g s u)
    let d := p.ord (A^4 * determinant s u / (g s u)^2)
    (b%4=0 → 2 ≤ d) ∧ (b%4=1 → 0 ≤ d) ∧ (b%4=2 → -2 ≤ d) ∧
      (b%4=3 → 4 ≤ d) := by
  obtain ⟨z,hz⟩ := determinant_eighth_of_detector_zero s u ns he
  have zh : z ≠ 0 := by
    intro h
    apply hd
    rw [hz,h,zero_pow (by decide : 8 ≠ 0)]
  have heq : p.ord (A^4 * determinant s u / (g s u)^2) =
      8 * p.ord z - 2 * (p.ord (u * g s u) - 1) := by
    rw [p.div (mul_ne_zero (pow_ne_zero 4 hA) hd) (pow_ne_zero 2 hg),
      p.mul (pow_ne_zero 4 hA) hd,p.pow hA,p.pow hg,hz,p.pow zh,p.mul hu hg,h1,h0]
    norm_num
  exact determinant_charge _ _ _ heq (by omega)

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

/-- These four rules coincide with rationalDerivative_add, _mul, _square and
_div in the native field. -/
structure Rules (F : Type*) [Field F] where
  dx : F → F
  add : ∀ a b, dx (a+b) = dx a + dx b
  mul : ∀ a b, dx (a*b) = dx a*b + a*dx b
  sq : ∀ a, dx (a^2) = 0
  div : ∀ a b, b ≠ 0 → dx (a/b) = (dx a*b+a*dx b)/b^2

variable (d : Rules F) (s : Coeff F) (u : F)

omit [CharP F 2] in
theorem Rules.four (x : F) : d.dx (x^4) = 0 := by
  rw [show (4:ℕ)=2*2 by decide, pow_mul,d.sq]
omit [CharP F 2] in
theorem Rules.eight (x : F) : d.dx (x^8) = 0 := by
  rw [show (8:ℕ)=4*2 by decide, pow_mul,d.sq]
omit [CharP F 2] in
theorem Rules.three (x : F) : d.dx (x^3) = x^2 * d.dx x := by
  rw [pow_succ,d.mul,d.sq,zero_mul,zero_add]

omit [CharP F 2] in
theorem Rules.g_derivative :
    d.dx (g s u) = d.dx u * g1 s u := by
  unfold g g1 c0 c1 c2 c3
  simp only [d.add,d.mul,d.three,d.sq,d.four,d.eight]
  ring

omit [CharP F 2] in
theorem Rules.g4_derivative :
    d.dx (g4 s u) = d.dx u * g5 s u := by
  unfold g4 g5
  simp only [d.add,d.mul,d.three,d.sq,d.eight]
  ring

omit [CharP F 2] in
theorem Rules.normalized_log :
    d.dx (u * g s u) / (u * g s u) =
    d.dx u * ((g s u + u * g1 s u) / (u * g s u)) := by
  rw [d.mul,d.g_derivative]
  ring

omit [CharP F 2] in
theorem Rules.detect (hg : g s u ≠ 0) :
    d.dx (g4 s u / g s u) = d.dx u * detector s u / (g s u)^2 := by
  rw [d.div _ _ hg, d.g4_derivative,d.g_derivative]
  unfold detector
  ring

omit [CharP F 2] in
theorem Rules.cleared_detector {A e : F} (hg : g s u ≠ 0) (he : e ≠ 0)
    (du : d.dx u = A/e^2) (dA : d.dx A = 0) :
    e^2 * d.dx (A^7 * (g4 s u / g s u)) =
    A^8 * detector s u / (g s u)^2 := by
  have ha : d.dx (A^7) = 0 := by
    rw [show (7:ℕ)=3*2+1 by decide, pow_succ,pow_mul,d.mul,d.sq,dA]
    ring
  rw [d.mul,ha,zero_mul,zero_add,d.detect _ _ hg,du]
  field_simp

/-- This is the denominator clearing identity used for the determinant.
Here x₁,x₂,x₃ are the first three ordinary Hasse coefficients of g and
U₂,U₃ are those of u. -/
theorem clear_determinant {A e x₁ x₂ x₃ U₂ U₃ : F} (he : e ≠ 0)
    (h1 : x₁ = A/e^2 * g1 s u)
    (h2 : x₂ = U₂ * g1 s u + (A/e^2)^2 * g2 s u)
    (h3 : x₃ = U₃ * g1 s u + (A/e^2)^3 * g3 s u) :
    A^4 * determinant s u = e^6 * A * (g s u * x₃ + x₁ * x₂) +
      e^8 * (U₃ * g s u * x₁ + U₂ * x₁^2) := by
  rw [h1,h2,h3]
  unfold determinant
  have dup : ∀ x : F, x+x=0 := fun x => by
    rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
  have h : e^6 * A * (g s u * (U₃ * g1 s u) + A/e^2 * g1 s u * (U₂ * g1 s u)) =
      e^8 * (U₃ * g s u * (A/e^2 * g1 s u) + U₂ * (A/e^2 * g1 s u)^2) := by
    field_simp
  rw [← h]
  have z := dup (e^6 * A * (g s u * (U₃ * g1 s u) + A/e^2 * g1 s u * (U₂ * g1 s u)))
  have eq : e^6 * A * ((A/e^2)^3 * (g s u * g3 s u + g1 s u * g2 s u)) =
      A^4 * (g s u * g3 s u + g1 s u * g2 s u) := by
    field_simp
  linear_combination -z-eq

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

/-- Multiplied-through consequences of the Hasse chain rule, where
U₁=A/e², U₂=B/e³, U₃=C/e⁴ and U₄=D/e⁵. -/
theorem clear_fourth (s : Coeff F) (u : F)
    {A B C D e x₁ x₂ x₃ x₄ : F}
    (h1 : e^2*x₁ = A*g1 s u)
    (h2 : e^4*x₂ = e*B*g1 s u + A^2*g2 s u)
    (h3 : e^6*x₃ = e^2*C*g1 s u + A^3*g3 s u)
    (h4 : e^8*x₄ = e^3*D*g1 s u + e^2*B^2*g2 s u +
                    e*A^2*B*g3 s u + A^4*g4 s u) :
    A^7*g4 s u =
       A^3*e^8*x₄ + A^2*e^7*B*x₃ + A*e^6*B^2*x₂ +
       e^5*(A^2*D + B^3 + A*B*C)*x₁ := by
  linear_combination -A^3*h4 - A^2*e*B*h3 - A*e^2*B^2*h2 -
    e^3*(A^2*D+B^3+A*B*C)*h1 - CharTwo.two_eq_zero (R := F) *
    (A^5*e*B*g3 s u + A^3*e^2*B^2*g2 s u +
      A*e^3*(A^2*D+B^3+A*B*C)*g1 s u)

/-- Degree arithmetic for the coefficients of A⁷·G₄ and A⁴·D. -/
theorem coefficient_caps (p z : ℤ) (hp : 2*z ≤ p) :
    3*p+8*z ≤ 7*p ∧ 2*p+7*z+(p+z) ≤ 7*p ∧ p+6*z+2*(p+z) ≤ 7*p ∧
    5*z+2*p+(p+3*z) ≤ 7*p ∧ 5*z+3*(p+z) ≤ 7*p ∧
    5*z+p+(p+z)+(p+2*z) ≤ 7*p ∧
    6*z+p ≤ 4*p ∧ 4*z+(p+2*z) ≤ 4*p ∧ 5*z+(p+z) ≤ 4*p := by
  omega

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]

namespace Place

variable (p : Place F)
omit [CharP F 2]

def lb (x : F) (n : ℤ) := x = 0 ∨ n ≤ p.ord x

theorem lb.add {p : Place F} {x y : F} {n : ℤ}
    (a : p.lb x n) (b : p.lb y n) : p.lb (x+y) n := by
  by_cases hx : x=0
  · simpa only [hx,zero_add] using b
  by_cases hy : y=0
  · simpa only [hy,add_zero] using a
  by_cases h : x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min (a.resolve_left hx) (b.resolve_left hy)).trans (p.add hx hy h))

theorem lb.mul {p : Place F} {x y : F} {n m : ℤ}
    (a : p.lb x n) (b : p.lb y m) : p.lb (x*y) (n+m) := by
  by_cases hx : x=0
  · exact Or.inl (by rw [hx,zero_mul])
  by_cases hy : y=0
  · exact Or.inl (by rw [hy,mul_zero])
  exact Or.inr (by rw [p.mul hx hy]; exact add_le_add (a.resolve_left hx) (b.resolve_left hy))

theorem lb.weaken {p : Place F} {x : F} {n m : ℤ} (a : p.lb x n) (le : m ≤ n) : p.lb x m :=
  a.imp_right (le.trans ·)

def pair (u a b : F) : F := a^8 + u^2*b^8
def block (u a b c d : F) : F := pair u a c + u * pair u b d

theorem pair_mod {u : F} (hu : u ≠ 0) (h1 : p.ord u = 1) (a b : F)
    (hn : pair u a b ≠ 0) :
    p.ord (pair u a b) % 8 = 0 ∨ p.ord (pair u a b) % 8 = 2 := by
  unfold pair at *
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 8 ≠ 0),zero_add] at hn ⊢
    have hb : b ≠ 0 := by intro h; simp [h] at hn
    rw [p.mul (pow_ne_zero 2 hu) (pow_ne_zero 8 hb), p.pow hu, p.pow hb,h1]
    omega
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 8 ≠ 0),mul_zero,add_zero,p.pow ha]
    omega
  have xa := p.pow ha 8
  have xb : p.ord (u^2*b^8) = 2+8*p.ord b := by
    rw [p.mul (pow_ne_zero 2 hu) (pow_ne_zero 8 hb),p.pow hu,p.pow hb,h1]
    norm_num
  have ex := p.distinct (pow_ne_zero 8 ha) (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 8 hb))
    (by omega)
  rw [ex.2]
  omega

theorem block_info {u : F} (hu : u ≠ 0) (h1 : p.ord u = 1) (a b c d : F) :
    let v := block u a b c d
    (v=0 ∧ pair u a c=0 ∧ pair u b d=0) ∨
    (v≠0 ∧ p.ord v % 8 ≤ 3 ∧ p.lb (pair u a c) (p.ord v) ∧
       p.lb (pair u b d) (p.ord v - 1)) := by
  dsimp only [block]
  by_cases he : pair u a c = 0
  · by_cases ho : pair u b d = 0
    · exact Or.inl ⟨by rw [he,ho,mul_zero,add_zero],he,ho⟩
    rw [he,zero_add]
    have hm := p.pair_mod hu h1 _ _ ho
    have hw := p.mul hu ho
    exact Or.inr ⟨mul_ne_zero hu ho,by omega,Or.inl rfl,Or.inr (by omega)⟩
  have hem := p.pair_mod hu h1 _ _ he
  by_cases ho : pair u b d = 0
  · rw [ho,mul_zero,add_zero]
    exact Or.inr ⟨he,by omega,Or.inr (le_refl _),Or.inl rfl⟩
  have hom := p.pair_mod hu h1 _ _ ho
  have hw := p.mul hu ho
  have hs := p.distinct he (mul_ne_zero hu ho) (by omega)
  exact Or.inr ⟨hs.1,by omega,Or.inr (by omega),Or.inr (by omega)⟩

end Place

variable (p : Place F) (s : Coeff F) (u : F)

omit [CharP F 2] in
theorem low_block : lowPart s u = Place.block u s.a s.b s.c s.d := by
  unfold lowPart Place.block Place.pair
  ring
omit [CharP F 2] in
theorem high_block : g4 s u = Place.block u s.e s.h s.i s.j := by
  unfold g4 Place.block Place.pair
  ring

theorem detector_blocks (hu : u ≠ 0) (h1 : p.ord u = 1)
    (he : detector s u ≠ 0) :
    let a := p.ord (lowPart s u)
    let h := p.ord (g4 s u)
    a%8 ≤ 3 ∧ h%8 ≤ 3 ∧ p.ord (g s u) = min a (4+h) ∧
      a+h-1 ≤ p.ord (detector s u) := by
  have hl := p.block_info hu h1 s.a s.b s.c s.d
  have hh := p.block_info hu h1 s.e s.h s.i s.j
  dsimp only at hl hh
  rw [← low_block s u] at hl
  rw [← high_block s u] at hh
  rw [detector_split] at he ⊢
  rcases hl with ⟨hl,_,hlo⟩ | ⟨l,ml,_,ol⟩
  · change lowOdd s u = 0 at hlo
    rw [hl,hlo,zero_mul,zero_mul,zero_add] at he
    contradiction
  rcases hh with ⟨hh,_,hho⟩ | ⟨h,mh,_,oh⟩
  · change g5 s u = 0 at hho
    rw [hh,hho,mul_zero,mul_zero,zero_add] at he
    contradiction
  have hp := p.mul (pow_ne_zero 4 hu) h
  rw [p.pow hu,h1] at hp
  have hb := p.distinct l (mul_ne_zero (pow_ne_zero 4 hu) h) (by omega)
  refine ⟨ml,mh,?_,?_⟩
  · rw [g_split,hb.2,hp]
    norm_num
  have xl : p.lb (lowPart s u) (p.ord (lowPart s u)) := Or.inr (le_refl _)
  have xh : p.lb (g4 s u) (p.ord (g4 s u)) := Or.inr (le_refl _)
  have sum : p.lb (lowPart s u * g5 s u + lowOdd s u * g4 s u)
      (p.ord (lowPart s u) + p.ord (g4 s u)-1) :=
    ((xl.mul oh).weaken (by omega)).add ((ol.mul xh).weaken (by omega))
  exact sum.resolve_left he

theorem detector_local {A : F}
    (hu : u ≠ 0) (hA : A ≠ 0) (h1 : p.ord u = 1) (h0 : p.ord A = 0)
    (hg : g s u ≠ 0) (he : detector s u ≠ 0) :
    let b := p.ord (u * g s u)
    let d := p.ord (A^8 * detector s u / (g s u)^2)
    (b%4=0 → -4 ≤ d) ∧ (b%4=1 → 0 ≤ d) ∧
    (b%4=2 → -2 ≤ d) ∧ (b%4=3 → -2 ≤ d) := by
  obtain ⟨ma,mh,hm,hb⟩ := detector_blocks p s u hu h1 he
  obtain ⟨z,hz⟩ := detector_square s u
  have hn : z ≠ 0 := by intro h; rw [hz,h,zero_pow (by decide : 2 ≠ 0)] at he; contradiction
  have hE := p.pow hn 2
  rw [← hz] at hE
  have hD : p.ord (A^8 * detector s u / (g s u)^2) = 2*(p.ord z - p.ord (g s u)) := by
    rw [p.div (mul_ne_zero (pow_ne_zero 8 hA) he) (pow_ne_zero 2 hg),
      p.mul (pow_ne_zero 8 hA) he,p.pow hA,p.pow hg,hE,h0]
    omega
  dsimp only
  rw [hD,p.mul hu hg,h1]
  apply simple_detector_charge _ (p.ord (lowPart s u)) (4+p.ord (g4 s u)) _ ma
  all_goals omega

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)

theorem detector_even_odd :
    detector s u = Place.pair u s.a s.c * g5 s u +
      lowOdd s u * Place.pair u s.e s.i := by
  rw [detector_split,low_block,high_block]
  unfold Place.block
  change (Place.pair u s.a s.c + u * lowOdd s u)*g5 s u +
      lowOdd s u*(Place.pair u s.e s.i + u*g5 s u) = _
  linear_combination CharTwo.two_eq_zero (R := F) * (u * lowOdd s u * g5 s u)

theorem shifted_blocks (hu : u ≠ 0) :
    u*g s u + 1 = u*lowPart s u +
      u^5 * Place.block u s.e s.h s.i (s.j + u⁻¹) := by
  rw [g_split,high_block]
  unfold Place.block Place.pair
  rw [add8]
  field_simp; ring

theorem near_low (hu : u ≠ 0) (h1 : p.ord u = 1)
    (he : detector s u ≠ 0) :
    p.ord (u * g s u + 1) ≤ 1 + p.ord (lowPart s u) := by
  have hm := (detector_blocks p s u hu h1 he).1
  have hl := p.block_info hu h1 s.a s.b s.c s.d
  dsimp only at hl
  rw [← low_block s u] at hl
  have hn : lowPart s u ≠ 0 := by
    rcases hl with ⟨hl,_,hlo⟩ | ⟨l,_⟩
    · change lowOdd s u = 0 at hlo
      rw [detector_split,hl,hlo,zero_mul,zero_mul,zero_add] at he
      contradiction
    exact l
  have hp := p.mul hu hn
  rw [shifted_blocks _ _ hu]
  have hh := p.block_info hu h1 s.e s.h s.i (s.j + u⁻¹)
  dsimp only at hh
  rcases hh with ⟨h,_,_⟩ | ⟨h,mh,_⟩
  · rw [h,mul_zero,add_zero,hp,h1]
  have hw := p.mul (pow_ne_zero 5 hu) h
  rw [p.pow hu,h1] at hw
  have hdistinct := p.distinct (mul_ne_zero hu hn) (mul_ne_zero (pow_ne_zero 5 hu) h) (by omega)
  rw [hdistinct.2,hp,h1]
  exact min_le_left _ _

theorem near_detector_order (hu : u ≠ 0) (h1 : p.ord u = 1)
    (hg : g s u ≠ 0) (he : detector s u ≠ 0) (hf : p.ord (u * g s u) = 0) :
    let ν := p.ord (u * g s u + 1)
    (2 ≤ ν → -4 ≤ p.ord (detector s u)) ∧ (4 ≤ ν → 2 ≤ p.ord (detector s u)) := by
  have hn := near_low p s u hu h1 he
  have hb := (detector_blocks p s u hu h1 he).2.2.1
  rw [p.mul hu hg,h1] at hf
  have hl := p.block_info hu h1 s.a s.b s.c s.d
  have hh := p.block_info hu h1 s.e s.h s.i s.j
  dsimp only at hl hh
  rw [← low_block s u] at hl
  rw [← high_block s u] at hh
  rcases hl with ⟨hl,_,hlo⟩ | ⟨_,_,el,ol⟩
  · change lowOdd s u = 0 at hlo
    rw [detector_split,hl,hlo,zero_mul,zero_mul,zero_add] at he
    contradiction
  rcases hh with ⟨hh,_,hho⟩ | ⟨_,_,eh,oh⟩
  · change g5 s u = 0 at hho
    rw [detector_split,hh,hho,mul_zero,mul_zero,zero_add] at he
    contradiction
  have eh0 : p.lb (Place.pair u s.e s.i) 0 := by
    by_cases h : Place.pair u s.e s.i = 0
    · exact Or.inl h
    have := eh.resolve_left h
    have hx := p.pair_mod hu h1 _ _ h
    exact Or.inr (by omega)
  have oh0 : p.lb (g5 s u) (-6) := oh.weaken (by omega)
  rw [detector_even_odd] at he ⊢
  constructor
  · intro hn2
    have el2 : p.lb (Place.pair u s.a s.c) 2 := by
      by_cases h : Place.pair u s.a s.c = 0
      · exact Or.inl h
      have := el.resolve_left h
      have hx := p.pair_mod hu h1 _ _ h
      exact Or.inr (by omega)
    have hsum : p.lb (Place.pair u s.a s.c * g5 s u + lowOdd s u * Place.pair u s.e s.i) (-4) :=
      ((el2.mul oh0).weaken (by decide)).add ((ol.mul eh0).weaken (by omega))
    exact hsum.resolve_left he
  · intro hn4
    have el8 : p.lb (Place.pair u s.a s.c) 8 := by
      by_cases h : Place.pair u s.a s.c = 0
      · exact Or.inl h
      have := el.resolve_left h
      have hx := p.pair_mod hu h1 _ _ h
      exact Or.inr (by omega)
    have hsum : p.lb (Place.pair u s.a s.c * g5 s u + lowOdd s u * Place.pair u s.e s.i) 2 :=
      ((el8.mul oh0).weaken (by decide)).add ((ol.mul eh0).weaken (by omega))
    exact hsum.resolve_left he

theorem near_detector_local {A : F}
    (hu : u ≠ 0) (hA : A ≠ 0) (h1 : p.ord u = 1) (h0 : p.ord A = 0)
    (hg : g s u ≠ 0) (he : detector s u ≠ 0) (hf : p.ord (u * g s u) = 0) :
    let ν := p.ord (u * g s u + 1)
    let d := p.ord (A^8 * detector s u / (g s u)^2)
    (2 ≤ ν → -2 ≤ d) ∧ (4 ≤ ν → 4 ≤ d) := by
  have hn := near_detector_order p s u hu h1 hg he hf
  rw [p.mul hu hg,h1] at hf
  dsimp only at hn ⊢
  rw [p.div (mul_ne_zero (pow_ne_zero 8 hA) he) (pow_ne_zero 2 hg),
    p.mul (pow_ne_zero 8 hA) he,p.pow hA,p.pow hg,h0]
  omega

end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section

/-- Order-four Hasse product laws with no assumptions about an ambient coordinate. -/
structure Hasse (F : Type*) [CommRing F] where
  d1 : F →+ F
  d2 : F →+ F
  d3 : F →+ F
  d4 : F →+ F
  m1 : ∀ a b, d1 (a*b) = a*d1 b+d1 a*b
  m2 : ∀ a b, d2 (a*b) = a*d2 b+d1 a*d1 b+d2 a*b
  m3 : ∀ a b, d3 (a*b) = a*d3 b+d1 a*d2 b+d2 a*d1 b+d3 a*b
  m4 : ∀ a b, d4 (a*b) = a*d4 b+d1 a*d3 b+d2 a*d2 b+d3 a*d1 b+d4 a*b

namespace Hasse
variable {F : Type*} [CommRing F] [CharP F 2] (d : Hasse F)

theorem sq1 (a : F) : d.d1 (a^2) = 0 := by
  rw [sq,d.m1,mul_comm a (d.d1 a),CharTwo.add_self_eq_zero]
theorem sq2 (a : F) : d.d2 (a^2) = d.d1 a ^ 2 := by
  rw [sq,d.m2]
  linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d2 a)
theorem sq3 (a : F) : d.d3 (a^2) = 0 := by
  rw [sq,d.m3]
  linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d3 a+d.d1 a*d.d2 a)
theorem sq4 (a : F) : d.d4 (a^2) = d.d2 a ^ 2 := by
  rw [sq,d.m4]
  linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d4 a+d.d1 a*d.d3 a)

theorem pow4 (a : F) : d.d1 (a^4) = 0 ∧ d.d2 (a^4) = 0 ∧
    d.d3 (a^4) = 0 ∧ d.d4 (a^4) = d.d1 a ^ 4 := by
  rw [show (4:ℕ)=2*2 by decide]
  simp only [pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,zero_pow (by decide : 2 ≠ 0),and_self]

theorem pow8 (a : F) : d.d1 (a^8) = 0 ∧ d.d2 (a^8) = 0 ∧
    d.d3 (a^8) = 0 ∧ d.d4 (a^8) = 0 := by
  rw [show (8:ℕ)=4*2 by decide]
  simp only [pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,(d.pow4 a).1,(d.pow4 a).2.1,zero_pow (by decide : 2 ≠ 0),and_self]

theorem cu1 (a : F) : d.d1 (a^3) = a^2*d.d1 a := by
  rw [pow_succ,d.m1,d.sq1,zero_mul,add_zero]
theorem cu2 (a : F) : d.d2 (a^3) = a^2*d.d2 a+d.d1 a^2*a := by
  rw [pow_succ,d.m2,d.sq1,d.sq2,zero_mul,add_zero]
theorem cu3 (a : F) : d.d3 (a^3) = a^2*d.d3 a+d.d1 a^3 := by
  rw [pow_succ,d.m3,d.sq1,d.sq2,d.sq3,zero_mul,add_zero,zero_mul,add_zero,pow_succ (d.d1 a) 2]
theorem cu4 (a : F) : d.d4 (a^3) = a^2*d.d4 a+d.d1 a^2*d.d2 a+d.d2 a^2*a := by
  rw [pow_succ,d.m4,d.sq1,d.sq2,d.sq3,d.sq4,zero_mul,add_zero,zero_mul,add_zero]

end Hasse
end
end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
namespace Hasse

def polynomial (F : Type*) [Field F] : Hasse F[X] where
  d1 := (hasseDeriv 1).toAddMonoidHom
  d2 := (hasseDeriv 2).toAddMonoidHom
  d3 := (hasseDeriv 3).toAddMonoidHom
  d4 := (hasseDeriv 4).toAddMonoidHom
  m1 a b := by
    simp only [LinearMap.toAddMonoidHom_coe, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hasseDeriv_zero, LinearMap.id_apply]
  m2 a b := by
    simp only [LinearMap.toAddMonoidHom_coe, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hasseDeriv_zero, LinearMap.id_apply]
    ring
  m3 a b := by
    simp only [LinearMap.toAddMonoidHom_coe, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hasseDeriv_zero, LinearMap.id_apply]
    ring
  m4 a b := by
    simp only [LinearMap.toAddMonoidHom_coe, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hasseDeriv_zero, LinearMap.id_apply]
    ring

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
local notation "φ" => algebraMap R K

omit [CharP R 2] in
theorem eighth_repr (x : K) :
    ∃ a b : R, φ b ≠ 0 ∧ x = φ a / (φ b)^8 := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective R x
  have hn : φ b ≠ 0 := (_root_.map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
    (nonZeroDivisors.ne_zero hb)
  refine ⟨a*b^7,b,hn,?_⟩
  rw [← e,map_mul,map_pow]
  field_simp

omit [CharP R 2] in
theorem lift_exists (D : R →+ R) (law : ∀ a b : R, D (a * b^8) = D a * b^8) :
    ∃ f : K →+ K, ∀ a b : R, φ b ≠ 0 → f (φ a / (φ b)^8) = φ (D a) / (φ b)^8 := by
  choose p q hn he using eighth_repr (R := R) K
  let L : K → K := fun x => φ (D (p x)) / (φ (q x))^8
  have hl (a b : R) (hb : φ b ≠ 0) : L (φ a / (φ b)^8) = φ (D a) / (φ b)^8 := by
    let x := φ a / (φ b)^8
    have eq : p x * b^8 = a * (q x)^8 := by
      apply IsFractionRing.injective R K
      rw [map_mul,map_mul,map_pow,map_pow]
      exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mp (he x).symm
    have deq := congrArg D eq
    rw [law,law] at deq
    have h := congrArg (algebraMap R K) deq
    rw [map_mul,map_mul,map_pow,map_pow] at h
    exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mpr h
  have hz : L 0 = 0 := by
    simpa using hl 0 1 (by simp)
  have ha (x y : K) : L (x+y) = L x + L y := by
    obtain ⟨a,b,hb,rfl⟩ := eighth_repr (R := R) K x
    obtain ⟨c,d,hd,rfl⟩ := eighth_repr (R := R) K y
    have hn' : φ (b*d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
    have sum : φ a / (φ b)^8 + φ c / (φ d)^8 = φ (a*d^8+c*b^8) / (φ (b*d))^8 := by
      rw [map_add,map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
      field_simp
    rw [hl a b hb,hl c d hd,sum,hl _ _ hn',map_add,law,law,map_add,
      map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
    field_simp
  exact ⟨⟨⟨L,hz⟩,ha⟩,hl⟩

variable (d : Hasse R)

omit [IsDomain R] in
theorem eighth1 (a b : R) : d.d1 (a*b^8) = d.d1 a * b^8 := by
  obtain ⟨h1,h2,h3,h4⟩ := d.pow8 b
  simp only [d.m1,h1,mul_zero,zero_add]

omit [IsDomain R] in
theorem eighth2 (a b : R) : d.d2 (a*b^8) = d.d2 a * b^8 := by
  obtain ⟨h1,h2,h3,h4⟩ := d.pow8 b
  simp only [d.m2,h1,h2,mul_zero,add_zero,zero_add]

omit [IsDomain R] in
theorem eighth3 (a b : R) : d.d3 (a*b^8) = d.d3 a * b^8 := by
  obtain ⟨h1,h2,h3,h4⟩ := d.pow8 b
  simp only [d.m3,h1,h2,h3,mul_zero,add_zero,zero_add]

omit [IsDomain R] in
theorem eighth4 (a b : R) : d.d4 (a*b^8) = d.d4 a * b^8 := by
  obtain ⟨h1,h2,h3,h4⟩ := d.pow8 b
  simp only [d.m4,h1,h2,h3,h4,mul_zero,add_zero,zero_add]

theorem extension_exists :
    ∃ h : Hasse K, ∀ a b : R, φ b ≠ 0 →
      h.d1 (φ a / (φ b)^8) = φ (d.d1 a) / (φ b)^8 ∧
      h.d2 (φ a / (φ b)^8) = φ (d.d2 a) / (φ b)^8 ∧
      h.d3 (φ a / (φ b)^8) = φ (d.d3 a) / (φ b)^8 ∧
      h.d4 (φ a / (φ b)^8) = φ (d.d4 a) / (φ b)^8 := by
  obtain ⟨f1,h1⟩ := lift_exists K d.d1 d.eighth1
  obtain ⟨f2,h2⟩ := lift_exists K d.d2 d.eighth2
  obtain ⟨f3,h3⟩ := lift_exists K d.d3 d.eighth3
  obtain ⟨f4,h4⟩ := lift_exists K d.d4 d.eighth4

  refine ⟨⟨f1,f2,f3,f4,?_,?_,?_,?_⟩,fun a b hb => ⟨h1 a b hb,h2 a b hb,h3 a b hb,h4 a b hb⟩⟩
  all_goals
    intro x y
    obtain ⟨a,b,hb,rfl⟩ := eighth_repr (R := R) K x
    obtain ⟨c,e,he,rfl⟩ := eighth_repr (R := R) K y
    have hn : φ (b*e) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb he
    have mul : φ a / (φ b)^8 * (φ c / (φ e)^8) = φ (a*c) / (φ (b*e))^8 := by
      rw [map_mul,map_mul,mul_pow,div_mul_div_comm]
    rw [mul]
  · rw [h1 _ _ hn]
    simp only [d.m1,h1 a b hb,h1 c e he,map_add,map_mul,mul_pow]
    field_simp
  · rw [h2 _ _ hn]
    simp only [d.m2,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,map_add,map_mul,mul_pow]
    field_simp
  · rw [h3 _ _ hn]
    simp only [d.m3,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,map_add,map_mul,mul_pow]
    field_simp
  · rw [h4 _ _ hn]
    simp only [d.m4,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,h4 a b hb,h4 c e he,map_add,map_mul,mul_pow]
    field_simp

end Hasse
end
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] (d : Hasse F) (s : Coeff F) (u : F)
namespace Hasse
theorem chain :
    d.d1 (g s u) = d.d1 u * g1 s u ∧
    d.d2 (g s u) = d.d2 u * g1 s u + d.d1 u^2 * g2 s u ∧
    d.d3 (g s u) = d.d3 u * g1 s u + d.d1 u^3 * g3 s u ∧
    d.d4 (g s u) = d.d4 u * g1 s u + d.d2 u^2 * g2 s u +
                    d.d1 u^2 * d.d2 u * g3 s u + d.d1 u^4 * g4 s u := by
  have law (a b : F) :
      d.d1 (a^8+u^4*b^8) = 0 ∧ d.d2 (a^8+u^4*b^8) = 0 ∧
      d.d3 (a^8+u^4*b^8) = 0 ∧ d.d4 (a^8+u^4*b^8) = d.d1 u^4*b^8 := by
    obtain ⟨a1,a2,a3,a4⟩ := d.pow8 a
    obtain ⟨b1,b2,b3,b4⟩ := d.pow8 b
    obtain ⟨u1,u2,u3,u4⟩ := d.pow4 u
    simp only [map_add,d.m1,d.m2,d.m3,d.m4,a1,a2,a3,a4,b1,b2,b3,b4,u1,u2,u3,u4,
      zero_mul,mul_zero,add_zero,zero_add,and_self]
  obtain ⟨a1,a2,a3,a4⟩ := law s.a s.e
  obtain ⟨b1,b2,b3,b4⟩ := law s.b s.h
  obtain ⟨c1',c2',c3',c4'⟩ := law s.c s.i
  obtain ⟨d1',d2',d3',d4'⟩ := law s.d s.j
  unfold g g1 g2 g3 g4 c0 c1 c2 c3
  simp only [map_add,d.m1,d.m2,d.m3,d.m4,d.cu1,d.cu2,d.cu3,d.cu4,d.sq1,d.sq2,d.sq3,d.sq4,
    a1,a2,a3,a4,b1,b2,b3,b4,c1',c2',c3',c4',d1',d2',d3',d4',zero_mul,mul_zero,add_zero,zero_add]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Hasse
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Place
variable {F : Type*} [Field F] (p : Place F)

def divisible (x : F) (m : ℤ) := x ≠ 0 → p.ord x % m = 0

theorem node {x y u : F} {m n : ℤ} {k : ℕ} (hu : u ≠ 0)
    (huv : p.ord u = 1 ∨ p.ord u = -1)
    (hk : k=1 ∨ k=2 ∨ k=4) (hm : m = (k:ℤ))
    (hx : p.divisible x (2*m)) (hy : p.divisible y (2*m)) :
    p.divisible (x + u^k*y) m ∧
    (p.lb (x + u^k*y) n → p.lb x n ∧ p.lb y (n-m*p.ord u)) := by
  unfold divisible lb at *
  subst m
  have hn := pow_ne_zero k hu
  by_cases z : y = 0
  · rw [z,mul_zero,add_zero]
    constructor
    · intro h
      specialize hx h
      rcases hk with rfl|rfl|rfl <;> omega
    · exact fun h => ⟨h,Or.inl rfl⟩
  have hov := hy z
  have hmul := p.mul hn z
  rw [p.pow hu] at hmul
  by_cases t : x = 0
  · rw [t,zero_add]
    refine ⟨fun _ => ?_, fun h => ⟨Or.inl rfl, Or.inr ?_⟩⟩
    · rcases hk with rfl|rfl|rfl <;> omega
    · have h' := h.resolve_left (mul_ne_zero hn z)
      omega
  specialize hx t
  have diff : p.ord x ≠ p.ord (u^k*y) := by
    rcases hk with rfl|rfl|rfl <;> omega
  have res := p.distinct t (mul_ne_zero hn z) diff
  constructor
  · intro _
    rw [res.2]
    rcases hk with rfl|rfl|rfl <;> omega
  · intro h
    have low := h.resolve_left res.1
    rw [res.2] at low
    exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

theorem eighth_divisible (x : F) : p.divisible (x^8) 8 := by
  intro hn
  have hx : x ≠ 0 := by intro h; simp [h] at hn
  rw [p.pow hx]
  omega

theorem cross_split (u : F) (hu : u ≠ 0)
    (huv : p.ord u = 1 ∨ p.ord u = -1) (a b : F) (n : ℤ) :
    p.divisible (a^8+u^4*b^8) 4 ∧
    (p.lb (a^8+u^4*b^8) n → p.lb (a^8) n ∧ p.lb (b^8) (n-4*p.ord u)) := by
  exact p.node (k:=4) (m:=4) hu huv (Or.inr (Or.inr rfl)) (by decide)
    (p.eighth_divisible a) (p.eighth_divisible b)

theorem weight_lower (s : Coeff F) (u : F) (hu : u ≠ 0)
    (huv : p.ord u = 1 ∨ p.ord u = -1) (n : ℤ) (hg : p.lb (g s u) n) :
    p.lb (s.a^8) n ∧ p.lb (s.b^8) (n-p.ord u) ∧
    p.lb (s.c^8) (n-2*p.ord u) ∧ p.lb (s.d^8) (n-3*p.ord u) ∧
    p.lb (s.e^8) (n-4*p.ord u) ∧ p.lb (s.h^8) (n-5*p.ord u) ∧
    p.lb (s.i^8) (n-6*p.ord u) ∧ p.lb (s.j^8) (n-7*p.ord u) := by
  have a := (p.cross_split u hu huv s.a s.e n).1
  have b := (p.cross_split u hu huv s.b s.h n).1
  have c := (p.cross_split u hu huv s.c s.i n).1
  have d := (p.cross_split u hu huv s.d s.j n).1
  have ac := p.node (k:=2) (m:=2) (n:=n) hu huv (Or.inr (Or.inl rfl)) (by decide) a c
  have bd := p.node (k:=2) (m:=2) (n:=n-p.ord u) hu huv (Or.inr (Or.inl rfl)) (by decide) b d
  have all := p.node (k:=1) (m:=1) (n:=n) hu huv (Or.inl rfl) (by decide) ac.1 bd.1
  have hg' : g s u = (c0 s u + u^2*c2 s u) + u^1*(c1 s u + u^2*c3 s u) := by
    unfold g
    ring
  rw [hg'] at hg
  obtain ⟨ea,ob⟩ := all.2 hg
  obtain ⟨aa,cc⟩ := ac.2 ea
  obtain ⟨bb,dd⟩ := bd.2 (ob.weaken (by omega))
  obtain ⟨a1,e1⟩ := (p.cross_split u hu huv s.a s.e _).2 aa
  obtain ⟨b1,h1⟩ := (p.cross_split u hu huv s.b s.h _).2 bb
  obtain ⟨c1',i1⟩ := (p.cross_split u hu huv s.c s.i _).2 cc
  obtain ⟨d1,j1⟩ := (p.cross_split u hu huv s.d s.j _).2 dd
  exact ⟨a1,b1,c1',d1.weaken (by omega),e1,h1.weaken (by omega),
    i1.weaken (by omega),j1.weaken (by omega)⟩

theorem power_lb {u : F} (hu : u ≠ 0) (k : ℕ) :
    p.lb (u^k) ((k:ℤ)*p.ord u) := Or.inr ((p.pow hu k).symm.le)

theorem coeff_bounds (s : Coeff F) (u : F) (hu : u ≠ 0) (n : ℤ)
    (b : p.lb (s.b^8) (n-p.ord u))
    (c : p.lb (s.c^8) (n-2*p.ord u)) (d : p.lb (s.d^8) (n-3*p.ord u))
    (e : p.lb (s.e^8) (n-4*p.ord u)) (h : p.lb (s.h^8) (n-5*p.ord u))
    (i : p.lb (s.i^8) (n-6*p.ord u)) (j : p.lb (s.j^8) (n-7*p.ord u)) :
    p.lb (g1 s u) (n-p.ord u) ∧ p.lb (g2 s u) (n-2*p.ord u) ∧
    p.lb (g3 s u) (n-3*p.ord u) ∧ p.lb (g4 s u) (n-4*p.ord u) := by
  have hu1 : p.lb u (p.ord u) := Or.inr (le_refl _)
  have hu2 := p.power_lb hu 2
  have hu3 := p.power_lb hu 3
  have hu4 := p.power_lb hu 4
  have bh : p.lb (c1 s u) (n-p.ord u) := b.add ((hu4.mul h).weaken (by omega))
  have ci : p.lb (c2 s u) (n-2*p.ord u) := c.add ((hu4.mul i).weaken (by omega))
  have dj : p.lb (c3 s u) (n-3*p.ord u) := d.add ((hu4.mul j).weaken (by omega))
  exact ⟨bh.add ((hu2.mul dj).weaken (by omega)),ci.add ((hu1.mul dj).weaken (by omega)),
    dj,((e.add ((hu1.mul h).weaken (by omega))).add
      ((hu2.mul i).weaken (by omega))).add ((hu3.mul j).weaken (by omega))⟩

theorem regular_eighth (x : F) (n : ℤ) (low : -7 ≤ n) (h : p.lb (x^8) n) :
    p.lb (x^8) 0 := by
  by_cases z : x^8 = 0
  · exact Or.inl z
  have hd := p.eighth_divisible x z
  have hn := h.resolve_left z
  exact Or.inr (by omega)

theorem regular_coeffs (s : Coeff F) (u : F) (hu : u ≠ 0) (h1 : p.ord u = 1)
    (hg : p.lb (g s u) 0) :
    p.lb (g1 s u) 0 ∧ p.lb (g2 s u) 0 ∧ p.lb (g3 s u) 0 ∧ p.lb (g4 s u) 0 := by
  obtain ⟨_,b,c,d,e,h,i,j⟩ := p.weight_lower s u hu (Or.inl h1) 0 hg
  have hu1 : p.lb u 0 := Or.inr (by omega)
  have hu2 := (p.power_lb hu 2).weaken (m:=0) (by omega)
  have hu3 := (p.power_lb hu 3).weaken (m:=0) (by omega)
  have hu4 := (p.power_lb hu 4).weaken (m:=0) (by omega)
  have hb := p.regular_eighth _ _ (by omega) b
  have hc := p.regular_eighth _ _ (by omega) c
  have hd := p.regular_eighth _ _ (by omega) d
  have he := p.regular_eighth _ _ (by omega) e
  have hh := p.regular_eighth _ _ (by omega) h
  have hi := p.regular_eighth _ _ (by omega) i
  have hj := p.regular_eighth _ _ (by omega) j
  have bh : p.lb (c1 s u) 0 := hb.add ((hu4.mul hh).weaken (by decide))
  have ci : p.lb (c2 s u) 0 := hc.add ((hu4.mul hi).weaken (by decide))
  have dj : p.lb (c3 s u) 0 := hd.add ((hu4.mul hj).weaken (by decide))
  exact ⟨bh.add ((hu2.mul dj).weaken (by decide)),ci.add ((hu1.mul dj).weaken (by decide)),
    dj,((he.add ((hu1.mul hh).weaken (by decide))).add
      ((hu2.mul hi).weaken (by decide))).add ((hu3.mul hj).weaken (by decide))⟩

end Place
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2]

structure Coordinate (d : Hasse F) (t : F) : Prop where
  d1 : d.d1 t = 1
  d2 : d.d2 t = 0
  d3 : d.d3 t = 0
  d4 : d.d4 t = 0
  split : ∀ x : F, ∃ a b : F, x = a^2 + t*b^2

namespace Place
variable (p : Place F) (d : Hasse F)

theorem jet_bounds {t : F} (hc : Coordinate d t) (ht : t ≠ 0)
    (htv : p.ord t = 1 ∨ p.ord t = -1) (x : F) (n : ℤ)
    (h : p.lb x n) :
    p.lb (d.d1 x) (n-p.ord t) ∧ p.lb (d.d2 x) (n-2*p.ord t) ∧
    p.lb (d.d3 x) (n-3*p.ord t) ∧ p.lb (d.d4 x) (n-4*p.ord t) := by
  obtain ⟨s,rfl⟩ := eighth_coordinates hc.split x
  obtain ⟨_,b,c,g',e,h',i,j⟩ := p.weight_lower s t ht htv n h
  obtain ⟨q1,q2,q3,q4⟩ := d.chain s t
  rw [q1,q2,q3,q4,hc.d1,hc.d2,hc.d3,hc.d4]
  simp only [one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add]
  exact p.coeff_bounds s t ht n b c g' e h' i j

theorem regular_jets {t : F} (hc : Coordinate d t) (ht : t ≠ 0)
    (htv : p.ord t = 1) (x : F) (h : p.lb x 0) :
    p.lb (d.d1 x) 0 ∧ p.lb (d.d2 x) 0 ∧ p.lb (d.d3 x) 0 ∧ p.lb (d.d4 x) 0 := by
  obtain ⟨s,rfl⟩ := eighth_coordinates hc.split x
  obtain ⟨q1,q2,q3,q4⟩ := d.chain s t
  rw [q1,q2,q3,q4,hc.d1,hc.d2,hc.d3,hc.d4]
  simp only [one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add]
  exact p.regular_coeffs s t ht htv h
end Place

/-- B,C,D are the cleared second, third and fourth Hasse numerators for
u=J/e. Their degree bounds use only the upstream Dᵢ polynomials. -/
def num2 (d : Hasse F) (J e : F) : F :=
    e * (e*d.d2 J + J*d.d2 e) + d.d1 e * (e*d.d1 J + J*d.d1 e)
def num3 (d : Hasse F) (J e : F) : F :=
    e^2 * (e*d.d3 J + J*d.d3 e) + e*d.d2 e * (e*d.d1 J + J*d.d1 e) +
      d.d1 e * num2 d J e
def num4 (d : Hasse F) (J e : F) : F :=
    e^3 * (e*d.d4 J + J*d.d4 e) + e^2*d.d3 e * (e*d.d1 J + J*d.d1 e) +
      e*d.d2 e * num2 d J e + d.d1 e * num3 d J e

theorem ratio_chain (d : Hasse F) (J e u : F) (hu : e*u=J) :
    e^2*d.d1 u = e*d.d1 J + J*d.d1 e ∧
    e^3*d.d2 u = num2 d J e ∧ e^4*d.d3 u = num3 d J e ∧
      e^5*d.d4 u = num4 d J e := by
  subst J
  have a : e^2 * d.d1 u = e * d.d1 (e*u) + e*u*d.d1 e := by
    rw [d.m1]
    linear_combination -CharTwo.two_eq_zero (R:=F) * (e*u*d.d1 e)
  have b : e^3 * d.d2 u = num2 d (e*u) e := by
    unfold num2
    rw [←a,d.m2]
    linear_combination -CharTwo.two_eq_zero (R:=F) * (e^2*u*d.d2 e+e^2*d.d1 e*d.d1 u)
  have c : e^4 * d.d3 u = num3 d (e*u) e := by
    unfold num3
    rw [←a,←b,d.m3]
    linear_combination -CharTwo.two_eq_zero (R:=F) *
      (e^3*u*d.d3 e+e^3*d.d2 e*d.d1 u+e^3*d.d1 e*d.d2 u)
  refine ⟨a,b,c,?_⟩
  unfold num4
  rw [←a,←b,←c,d.m4]
  linear_combination -CharTwo.two_eq_zero (R:=F) *
    (e^4*u*d.d4 e+e^4*d.d3 e*d.d1 u+e^4*d.d2 e*d.d2 u+e^4*d.d1 e*d.d3 u)

theorem fourth_chain (d : Hasse F) (J e u : F) (hu : e*u=J) (s : Coeff F) :
    let A := e*d.d1 J + J*d.d1 e
    let B := num2 d J e
    let C := num3 d J e
    let D := num4 d J e
    let f := g s u
    A^7*g4 s u =
       A^3*e^8*d.d4 f + A^2*e^7*B*d.d3 f + A*e^6*B^2*d.d2 f +
       e^5*(A^2*D + B^3 + A*B*C)*d.d1 f := by
  dsimp only
  obtain ⟨a,b,c,r⟩ := ratio_chain d J e u hu
  obtain ⟨x1,x2,x3,x4⟩ := d.chain s u
  apply clear_fourth
  · rw [←a,x1]; ring
  · rw [←a,←b,x2]; ring
  · rw [←a,←c,x3]; ring
  · rw [←a,←b,←r,x4]; ring

theorem determinant_chain (d : Hasse F) (J e u : F) (hu : e*u=J) (he : e ≠ 0) (s : Coeff F) :
    let A := e*d.d1 J + J*d.d1 e
    let B := num2 d J e
    let C := num3 d J e
    let f := g s u
    A^4 * determinant s u = e^6 * A * (f * d.d3 f + d.d1 f * d.d2 f) +
      (e^4*C * f * d.d1 f + e^5*B * (d.d1 f)^2) := by
  dsimp only
  obtain ⟨a,b,c,_⟩ := ratio_chain d J e u hu
  obtain ⟨x1,x2,x3,_⟩ := d.chain s u
  have eq : d.d1 u = (e*d.d1 J+J*d.d1 e)/e^2 := by rw [←a]; field_simp
  rw [eq] at x1 x2 x3
  rw [clear_determinant s u he x1 x2 x3,←b,←c]
  ring

end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Place
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (d : Hasse F)

omit [CharP F 2] in
theorem lb.power {p : Place F} {x : F} {m : ℤ} (h : p.lb x m) (k : ℕ) (hk : k ≠ 0) :
    p.lb (x^k) (k*m) := by
  by_cases hn : x = 0
  · exact Or.inl (by rw [hn,zero_pow hk])
  exact Or.inr (by rw [p.pow hn]; exact mul_le_mul_of_nonneg_left (h.resolve_left hn) (by positivity))

omit [CharP F 2] in
theorem coeff_lb {J e : F} {P t : ℤ}
    (ht : p.lb e t) (h1 : p.lb (d.d1 e) t) (h2 : p.lb (d.d2 e) t) (h3 : p.lb (d.d3 e) t)
    (a : p.lb (e*d.d1 J + J*d.d1 e) P) (b : p.lb (e*d.d2 J + J*d.d2 e) P)
    (c : p.lb (e*d.d3 J + J*d.d3 e) P) (f : p.lb (e*d.d4 J + J*d.d4 e) P) :
    p.lb (num2 d J e) (P+t) ∧ p.lb (num3 d J e) (P+2*t) ∧ p.lb (num4 d J e) (P+3*t) := by
  have B : p.lb (num2 d J e) (P+t) :=
    ((ht.mul b).weaken (by omega)).add ((h1.mul a).weaken (by omega))
  have C : p.lb (num3 d J e) (P+2*t) :=
    ((((ht.power 2 (by decide)).mul c).weaken (by omega)).add
      (((ht.mul h2).mul a).weaken (by omega))).add ((h1.mul B).weaken (by omega))
  exact ⟨B,C,(((((ht.power 3 (by decide)).mul f).weaken (by omega)).add
      ((((ht.power 2 (by decide)).mul h3).mul a).weaken (by omega))).add
      (((ht.mul h2).mul B).weaken (by omega))).add ((h1.mul C).weaken (by omega))⟩

theorem fourth_lb (s : Coeff F) (J e u : F) (hu : e*u=J)
    {a b c r t n₁ n₂ n₃ n₄ k : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (hb : p.lb (num2 d J e) b)
    (hc : p.lb (num3 d J e) c) (hr : p.lb (num4 d J e) r) (ht : p.lb e t)
    (h1 : p.lb (d.d1 (g s u)) n₁) (h2 : p.lb (d.d2 (g s u)) n₂)
    (h3 : p.lb (d.d3 (g s u)) n₃) (h4 : p.lb (d.d4 (g s u)) n₄)
    (cap : k ≤ 3*a+8*t+n₄ ∧ k ≤ 2*a+7*t+b+n₃ ∧ k ≤ a+6*t+2*b+n₂ ∧
       k ≤ 5*t+2*a+r+n₁ ∧ k ≤ 5*t+3*b+n₁ ∧ k ≤ 5*t+a+b+c+n₁) :
    p.lb ((e*d.d1 J+J*d.d1 e)^7*g4 s u) k := by
  rw [fourth_chain d J e u hu]
  have low : p.lb ((e*d.d1 J+J*d.d1 e)^2*num4 d J e+(num2 d J e)^3+
      (e*d.d1 J+J*d.d1 e)*num2 d J e*num3 d J e) (k-5*t-n₁) :=
    ((((ha.power 2 (by decide)).mul hr).weaken (by omega)).add
      ((hb.power 3 (by decide)).weaken (by omega))).add (((ha.mul hb).mul hc).weaken (by omega))
  refine lb.add (lb.add (lb.add ?_ ?_) ?_) ?_
  · exact ((((ha.power 3 (by decide)).mul (ht.power 8 (by decide))).mul h4).weaken (by omega))
  · exact (((((ha.power 2 (by decide)).mul (ht.power 7 (by decide))).mul hb).mul h3).weaken (by omega))
  · exact ((((ha.mul (ht.power 6 (by decide))).mul (hb.power 2 (by decide))).mul h2).weaken (by omega))
  · exact ((((ht.power 5 (by decide)).mul low).mul h1).weaken (by omega))

theorem determinant_lb (s : Coeff F) (J e u : F) (hu : e*u=J) (he : e ≠ 0)
    {a b c t n n₁ n₂ n₃ k : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (hb : p.lb (num2 d J e) b)
    (hc : p.lb (num3 d J e) c) (ht : p.lb e t)
    (hg : p.lb (g s u) n) (h1 : p.lb (d.d1 (g s u)) n₁)
    (h2 : p.lb (d.d2 (g s u)) n₂) (h3 : p.lb (d.d3 (g s u)) n₃)
    (cap : k ≤ 6*t+a+n+n₃ ∧ k ≤ 6*t+a+n₁+n₂ ∧ k ≤ 4*t+c+n+n₁ ∧ k ≤ 5*t+b+2*n₁) :
    p.lb ((e*d.d1 J+J*d.d1 e)^4 * determinant s u) k := by
  rw [determinant_chain d J e u hu he]
  have low : p.lb (g s u*d.d3 (g s u)+d.d1 (g s u)*d.d2 (g s u)) (k-6*t-a) :=
    ((hg.mul h3).weaken (by omega)).add ((h1.mul h2).weaken (by omega))
  refine lb.add ?_ (lb.add ?_ ?_)
  · exact ((((ht.power 6 (by decide)).mul ha).mul low).weaken (by omega))
  · exact (((((ht.power 4 (by decide)).mul hc).mul hg).mul h1).weaken (by omega))
  · exact ((((ht.power 5 (by decide)).mul hb).mul (h1.power 2 (by decide))).weaken (by omega))

end Place
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2]

namespace Hasse
variable (d : Hasse F)

def rules : Rules F where
  dx := d.d1
  add := map_add _
  mul := fun a b => by rw [d.m1,add_comm]
  sq := d.sq1
  div := fun a b hb => by
    have h := d.m1 (a/b) b
    rw [div_mul_cancel₀ _ hb] at h
    apply (eq_div_iff (pow_ne_zero 2 hb)).mpr
    rw [h]
    have eq : a/b * d.d1 b * b = a * d.d1 b := by field_simp
    linear_combination -eq - CharTwo.two_eq_zero (R:=F)*(a*d.d1 b)

theorem second_zero {t : F} (hc : Coordinate d t) (x : F) : d.d1 (d.d1 x) = 0 := by
  obtain ⟨a,b,rfl⟩ := hc.split x
  rw [map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add,d.sq1]

theorem normalized {t : F} (hc : Coordinate d t) (J e u : F) (hu : e*u=J)
    (he : e ≠ 0) (s : Coeff F) (hg : g s u ≠ 0) :
    let A := e*d.d1 J+J*d.d1 e
    e^2 * d.d1 ((A^7*g4 s u) / g s u) = A^8 * detector s u / (g s u)^2 := by
  have du : d.d1 u = (e*d.d1 J+J*d.d1 e) / e^2 := by
    rw [← (ratio_chain d J e u hu).1]
    field_simp
  have da : d.d1 (e*d.d1 J+J*d.d1 e) = 0 := by
    have eq : e*d.d1 J+J*d.d1 e = d.d1 (e*J) := by rw [d.m1,mul_comm (d.d1 e)]
    rw [eq,d.second_zero hc]
  dsimp only
  rw [mul_div_assoc]
  exact d.rules.cleared_detector s u hg he du da

end Hasse

namespace Place
variable (p : Place F) (d : Hasse F)
omit [CharP F 2] in
theorem lb.div {p : Place F} {x y : F} {m : ℤ} (h : p.lb x m) (hy : y ≠ 0) :
    p.lb (x/y) (m - p.ord y) := by
  by_cases hx : x=0
  · exact Or.inl (by rw [hx,zero_div])
  right
  rw [p.div hx hy]
  have := h.resolve_left hx
  omega

/-- At infinity take ord = minus spatial degree. The four input bounds
are exactly the upstream degree estimates for e·Jᵢ + J·eᵢ. -/
theorem global_caps {t : F} (hc : Coordinate d t) (ht : t ≠ 0)
    (htv : p.ord t = -1) (s : Coeff F) (J e u : F) (hu : e*u=J)
    (he : e ≠ 0) (hg : g s u ≠ 0) {P z : ℤ} (hz : 2*z ≤ P)
    (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J + J*d.d1 e
    p.lb (A^8 * detector s u / (g s u)^2) (-(8*P)) ∧
    p.lb (A^4 * determinant s u / (g s u)^2) (-(4*P)) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  dsimp only
  constructor
  · rw [← d.normalized hc J e u hu he s hg]
    have n := p.fourth_lb d s J e u hu a B C D den g1' g2' g3' g4'
      (k:=p.ord (g s u)-7*P) (by omega)
    have j1 := (p.jet_bounds d hc ht (Or.inr htv) _ _ (n.div hg)).1
    exact ((den.power 2 (by decide)).mul j1).weaken (by omega)
  · have m := p.determinant_lb d s J e u hu he a B C den g0 g1' g2' g3'
      (k:=2*p.ord (g s u)-4*P) (by omega)
    exact (m.div (pow_ne_zero 2 hg)).weaken (by rw [p.pow hg]; omega)

/-- Universal bounds, with the improved regular and multiple-root cases.
The multiple-root case uses a positive order of the Wronskian A. -/
theorem local_caps {t : F} (hc : Coordinate d t) (ht : t ≠ 0)
    (htv : p.ord t = 1) (s : Coeff F) (J e u : F) (hu : e*u=J)
    (he : e ≠ 0) (hg : g s u ≠ 0) {a z : ℤ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (den : p.lb e z)
    (A0 : p.lb (e*d.d1 J+J*d.d1 e) a) (B : p.lb (num2 d J e) 0)
    (C : p.lb (num3 d J e) 0) (D : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J + J*d.d1 e
    let x := A^8 * detector s u / (g s u)^2
    let y := A^4 * determinant s u / (g s u)^2
    p.lb x (-4) ∧ p.lb y (-3) ∧ (1≤ a → p.lb x (-2)) ∧
    (1≤ z → p.lb x 0 ∧ p.lb y 0) ∧
    (p.ord (g s u)=0 → p.lb x 0 ∧ p.lb y 0) ∧
    (1≤ p.ord (g s u) → p.ord (g s u)≤2 → p.lb x (-2)) := by
  let A := e*d.d1 J + J*d.d1 e
  let f := g s u
  let X := A^8 * detector s u / f^2
  let Y := A^4 * determinant s u / f^2
  have g0 : p.lb f (p.ord f) := Or.inr (le_refl _)
  obtain ⟨h1,h2,h3,h4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ g0
  have lift (k : ℤ) (even : k%2=0) (q : p.lb (A^7*g4 s u/f) (k-2*z)) : p.lb X k := by
    have low := (p.jet_bounds d hc ht (Or.inl htv) _ _ q).1
    have rx : X = e^2 * d.d1 (A^7*g4 s u/f) := (d.normalized hc J e u hu he s hg).symm
    rw [rx]
    by_cases zero : d.d1 (A^7*g4 s u/f)=0
    · exact Or.inl (by rw [zero,mul_zero])
    have ev : p.ord (d.d1 (A^7*g4 s u/f)) % 2 = 0 := by
      obtain ⟨a',b',repr⟩ := hc.split (A^7*g4 s u/f)
      have dd : d.d1 (A^7*g4 s u/f) = b'^2 := by
        rw [repr,map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add]
      have bn : b' ≠ 0 := fun h => zero (by rw [dd,h,zero_pow (by decide : 2≠0)])
      rw [dd,p.pow bn]
      omega
    have := low.resolve_left zero
    exact Or.inr (by rw [p.mul (pow_ne_zero 2 he) zero,p.pow he]; have := den.resolve_left he; omega)
  have xbound (k : ℤ) (even : k%2=0)
      (cap : k≤3*a+10*z-4 ∧ k≤2*a+9*z-3 ∧ k≤ a+8*z-2 ∧ k≤7*z-1) : p.lb X k := by
    apply lift k even
    have n := p.fourth_lb d s J e u hu A0 B C D den h1 h2 h3 h4 (k:=k-2*z+p.ord f) (by omega)
    exact (n.div hg).weaken (by unfold f; omega)
  have ybound (k : ℤ) (cap : k≤6*z+a-3 ∧ k≤4*z-1 ∧ k≤5*z-2) : p.lb Y k := by
    have n := p.determinant_lb d s J e u hu he A0 B C den g0 h1 h2 h3
      (k:=k+2*p.ord f) (by omega)
    exact (n.div (pow_ne_zero 2 hg)).weaken (by rw [p.pow hg]; unfold f; omega)
  change p.lb X (-4) ∧ p.lb Y (-3) ∧ (1≤ a → p.lb X (-2)) ∧
    (1≤ z → p.lb X 0 ∧ p.lb Y 0) ∧
    (p.ord f=0 → p.lb X 0 ∧ p.lb Y 0) ∧ (1≤ p.ord f → p.ord f≤2 → p.lb X (-2))
  refine ⟨xbound _ (by decide) (by omega),ybound _ (by omega),
    fun _ => xbound _ (by decide) (by omega),
    fun _ => ⟨xbound _ (by decide) (by omega),ybound _ (by omega)⟩,?_,?_⟩
  · intro hn
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv f (g0.weaken hn.ge)
    constructor
    · apply lift 0 (by decide)
      have n := p.fourth_lb d s J e u hu A0 B C D den r1 r2 r3 r4 (k:=0) (by omega)
      exact (n.div hg).weaken (by unfold f at hn; omega)
    · have n := p.determinant_lb d s J e u hu he A0 B C den g0 r1 r2 r3 (k:=0) (by omega)
      exact (n.div (pow_ne_zero 2 hg)).weaken (by rw [p.pow hg]; unfold f at hn; omega)
  · intro lo hi
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv f (g0.weaken (by omega))
    apply lift (-2) (by decide)
    have n := p.fourth_lb d s J e u hu A0 B C D den r1 r2 r3 r4 (k:=0) (by omega)
    exact (n.div hg).weaken (by unfold f at hi; omega)

end Place
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E

/-- A rational Hasse jet extending the polynomial one. -/
structure Native (d : Hasse E) : Prop where
  map1 : ∀ a : F[X], d.d1 (φ a) = φ (hasseDeriv 1 a)
  map2 : ∀ a : F[X], d.d2 (φ a) = φ (hasseDeriv 2 a)
  map3 : ∀ a : F[X], d.d3 (φ a) = φ (hasseDeriv 3 a)
  map4 : ∀ a : F[X], d.d4 (φ a) = φ (hasseDeriv 4 a)

theorem native_exists (F : Type*) [Field F] [CharP F 2] :
    ∃ d : Hasse (FractionRing F[X]), Native d := by
  obtain ⟨d,h⟩ := Hasse.extension_exists (FractionRing F[X]) (Hasse.polynomial F)
  refine ⟨d, ?_⟩
  have he (a : F[X]) := h a 1 (by simp)
  simp only [map_one,one_pow,div_one] at he
  exact ⟨fun a => (he a).1,fun a => (he a).2.1,fun a => (he a).2.2.1,
    fun a => (he a).2.2.2⟩

namespace Native
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem translated_coordinate
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2) (x : F) :
    Coordinate d (φ (X-C x)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [N.map1,hasseDeriv_one,derivative_X_sub_C,map_one]
  · rw [N.map2,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
  · rw [N.map3,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
  · rw [N.map4,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
  · apply move_coordinate src
    intro z h
    have hz := congrArg d.d1 h
    rw [d.sq1,N.map1,hasseDeriv_one,derivative_X_sub_C,map_one] at hz
    exact zero_ne_one hz

theorem x_coordinate (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2) :
    Coordinate d (φ X) := by
  simpa only [map_zero,sub_zero] using N.translated_coordinate src 0

theorem d1_eq (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (D : Rules E) (dx : D.dx (φ X) = 1) (f : E) : d.d1 f = D.dx f := by
  obtain ⟨a,b,rfl⟩ := src f
  rw [map_add,d.sq1,d.m1,d.sq1,N.map1,hasseDeriv_one,derivative_X,map_one,
    D.add,D.sq,D.mul,D.sq,dx]
  ring

omit [CharP F 2] in
theorem Wronskian (J e : F[X]) :
    φ e*d.d1 (φ J)+φ J*d.d1 (φ e) = φ ((J*e).derivative) := by
  rw [N.map1,N.map1,hasseDeriv_one,derivative_mul,map_add,map_mul,map_mul]
  ring

theorem ratio_nonzero (J e : F[X]) (he : φ e ≠ 0) (hn : (J*e).derivative ≠ 0) :
    d.d1 (φ J / φ e) ≠ 0 ∧ ∀ z : E, z^2 ≠ φ J / φ e := by
  have ha : φ ((J*e).derivative) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hn
  have hu := (ratio_chain d (φ J) (φ e) (φ J / φ e) (mul_div_cancel₀ _ he)).1
  rw [N.Wronskian J e] at hu
  have hh : d.d1 (φ J / φ e) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hu
    exact ha hu.symm
  exact ⟨hh,fun z eq => hh (by rw [← eq, d.sq1])⟩

theorem global_jet_cap (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (A^8 * detector s u / (g s u)^2) (-(8*P)) ∧
    p.lb (A^4 * determinant s u / (g s u)^2) (-(4*P)) := by
  have xn : φ (X : F[X]) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
  have xt : p.ord (φ X) = -1 := by rw [infty,natDegree_X]; norm_num
  have q (i : ℕ) : p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P) := by
    right
    rw [← map_mul,← map_mul,← map_add,infty]
    exact neg_le_neg (cap i)
  dsimp only
  rw [← N.Wronskian J e]
  apply p.global_caps d (N.x_coordinate src) xn xt s (φ J) (φ e) (φ J / φ e)
    (mul_div_cancel₀ _ he) he hg hz
  · exact Or.inr (infty e).ge
  · rw [N.map1,N.map1]
    exact q 1
  · rw [N.map2,N.map2]
    exact q 2
  · rw [N.map3,N.map3]
    exact q 3
  · rw [N.map4,N.map4]
    exact q 4

end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section

namespace Place
variable {F : Type*} [Field F] [CharP F 2] (p : Place F) (d : Hasse F)

theorem odd_derivative {t x : F} (hc : Coordinate d t) (ht : t ≠ 0)
    (htv : p.ord t = 1) (hx : x ≠ 0) (ho : p.ord x % 2 = 1) :
    d.d1 x ≠ 0 ∧ p.ord (d.d1 x) = p.ord x - 1 := by
  obtain ⟨a,b,rfl⟩ := hc.split x
  have hn : b ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hx ho
    have ha : a ≠ 0 := by intro h; simp [h] at hx
    rw [p.pow ha] at ho
    omega
  rw [map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add]
  have hb := p.pow hn 2
  have ht' := p.mul ht (pow_ne_zero 2 hn)
  refine ⟨pow_ne_zero 2 hn,?_⟩
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 2≠0),zero_add,ht',htv]
    omega
  have hv := p.pow ha 2
  have hm := p.distinct (pow_ne_zero 2 ha) (mul_ne_zero ht (pow_ne_zero 2 hn)) (by omega)
  omega

end Place

variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem finite_jet_cap (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let a := p.ord A
    let z := p.ord (φ e)
    let m := p.ord (φ J)
    let X₅ := A^8 * detector s u / (g s u)^2
    let X₃ := A^4 * determinant s u / (g s u)^2
    p.lb X₅ (-4) ∧ p.lb X₃ (-3) ∧ (2≤ m → p.lb X₅ (-2)) ∧
    (1≤ z → p.lb X₅ 0 ∧ p.lb X₃ 0) ∧
    (m=0 → p.ord (u * g s u)=0 → p.lb X₅ 0 ∧ p.lb X₃ 0) ∧
    (m=0 → 1≤ p.ord (u * g s u) → p.ord (u * g s u)≤2 → p.lb X₅ (-2)) ∧
    (m=1 → z=0 → a=0 ∧ p.ord u=1 ∧ p.ord (d.d1 u)=0) := by
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  have hv := p.local_caps d (N.translated_coordinate src x) xn xt s (φ J) (φ e)
    (φ J / φ e) (mul_div_cancel₀ _ he) he hg (regular _) (regular _) (Or.inr (le_refl _)) az
      (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
  dsimp only at hv ⊢
  rw [N.Wronskian] at hv
  have hz := regular e
  have uord := p.div hJ he
  have uf := p.mul (div_ne_zero hJ he) hg
  have mt := p.mul hJ he
  rw [← map_mul] at mt
  refine ⟨hv.1,hv.2.1,?_,hv.2.2.2.1,?_,?_,?_⟩
  · intro hm
    have hd := (p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
      (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
    rw [N.map1,hasseDeriv_one] at hd
    have := hd.resolve_left ha
    exact hv.2.2.1 (by omega)
  · intro hm hb
    by_cases h : 1 ≤ p.ord (φ e)
    · exact hv.2.2.2.1 h
    exact hv.2.2.2.2.1 (by omega)
  · intro hm hb hc
    by_cases h : 1 ≤ p.ord (φ e)
    · exact (hv.2.2.2.1 h).1.weaken (by decide)
    exact hv.2.2.2.2.2 (by omega) (by omega)
  · intro hm h0
    have mon : φ (J*e) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hJ he
    have dv := (p.odd_derivative d (N.translated_coordinate src x) xn xt mon (by omega)).2
    rw [N.map1,hasseDeriv_one] at dv
    have j1 : p.ord (φ ((J*e).derivative)) = 0 := by omega
    have du := (ratio_chain d (φ J) (φ e) (φ J / φ e) (mul_div_cancel₀ _ he)).1
    rw [N.Wronskian] at du
    have eq : d.d1 (φ J / φ e) = φ ((J*e).derivative) / (φ e)^2 := by rw [←du]; field_simp
    refine ⟨j1,by omega,?_⟩
    rw [eq,p.div ha (pow_ne_zero 2 he),p.pow he,h0,j1]
    ring

end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet


namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem certificate
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (ip : Place E) (infty : ∀ a : F[X], ip.ord (φ a) = -(a.natDegree:ℤ))
    (fp : F → Place E)
    (place : ∀ (x : F) (a : F[X]), (fp x).ord (φ a) = (a.rootMultiplicity x : ℤ))
    (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0) (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (fp x).ord (φ J)=1 → (fp x).ord (φ e)=0)
    (f : E) (fn : f ≠ 0) (fd : d.d1 f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y) :
    ∃ (k : Branch) (w : E), w ≠ 0 ∧ -(H*ip.ord w) ≤ Price k Z Y ∧
      ∀ x : F, Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
        ((fp x).ord (d.d1 f / f)) ((fp x).ord w) := by
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
  have un : u ≠ 0 := div_ne_zero hJ he
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e he ha
  obtain ⟨s,hs⟩ := quotient_coordinates src ns f
  change f = u*g s u at hs
  subst f
  have hg : g s u ≠ 0 := by intro h; apply fn; rw [h,mul_zero]
  let P := (8*Z+Y)/(4*H)
  have hp : 2*(e.natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [hz]
    linarith
  have cap' (i : ℕ) : ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [mul_comm]
    exact cap i
  have cost : P*(4*H) ≤ 8*Z+Y :=
    (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mp (le_refl P)
  obtain ⟨highE,highD⟩ := N.global_jet_cap ip src infty s J e he hg P hp cap'
  have localcap (x : F) := N.finite_jet_cap (fp x) src x (place x) s J e hJ he hn hg
  by_cases ee : detector s u = 0
  · by_cases dd : determinant s u = 0
    · have hperm (p : Place E) : p.ord 1 = 0 := by
        have h := p.mul (one_ne_zero : (1:E) ≠ 0) one_ne_zero
        rw [mul_one] at h
        omega
      refine ⟨.z,1,one_ne_zero,by rw [hperm,mul_zero,neg_zero]; exact le_refl _,?_⟩
      intro x
      refine ⟨hperm _,?_⟩
      intro hm
      obtain ⟨_,us,ds⟩ := (localcap x).2.2.2.2.2.2 hm (cop x hm)
      have hd : g s u + u*g1 s u ≠ 0 := by
        intro h
        have h1 := d.rules.normalized_log s u
        rw [h,zero_div,mul_zero] at h1
        exact div_ne_zero fd fn h1
      have hl := d.rules.normalized_log s u
      change d.d1 (u*g s u)/(u*g s u) = _ at hl
      rw [hl]
      exact zero_local (fp x) s u un du us ds hg dd hd
    · let w := A^4 * determinant s u / (g s u)^2
      have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg)
      refine ⟨.d,w,wn,?_,?_⟩
      · have hd : -(4*P) ≤ ip.ord w := highD.resolve_left wn
        change -(H*ip.ord w) ≤ 8*Z+Y
        linarith only [mul_le_mul_of_nonneg_left hd hh.le,cost]
      intro x
      obtain ⟨_,low,_,_,reg,_,unit⟩ := localcap x
      have ld : -3 ≤ (fp x).ord w := low.resolve_left wn
      obtain ⟨z,hz'⟩ := determinant_eighth_of_detector_zero s u ns ee
      have zn : z ≠ 0 := by intro h; rw [hz',h,zero_pow (by decide : 8 ≠ 0)] at dd; contradiction
      have even : (fp x).ord w % 2 = 0 := by
        unfold w
        rw [(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
          (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
        omega
      refine ⟨by omega,fun hm hb => (reg hm hb).2.resolve_left wn,?_⟩
      intro hm
      obtain ⟨au,us,_⟩ := unit hm (cop x hm)
      obtain ⟨u0,u1,_,u3⟩ := determinant_local (fp x) s u ns un hn us au hg ee dd ld
      exact ⟨u0,u1,u3⟩
  · let w := A^8 * detector s u / (g s u)^2
    have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
    refine ⟨.e,w,wn,?_,?_⟩
    · have he' : -(8*P) ≤ ip.ord w := highE.resolve_left wn
      change -(H*ip.ord w) ≤ 16*Z+2*Y
      linarith only [mul_le_mul_of_nonneg_left he' hh.le,cost]
    intro x
    obtain ⟨low,_,mult,_,reg,reg2,unit⟩ := localcap x
    refine ⟨low.resolve_left wn,fun hm => (mult hm).resolve_left wn,
      fun hm hb => (reg hm hb).1.resolve_left wn,fun hm hb hv => (reg2 hm hb hv).resolve_left wn,?_⟩
    intro hm
    obtain ⟨au,us,_⟩ := unit hm (cop x hm)
    obtain ⟨_,u1,u2,u3⟩ := detector_local (fp x) s u un hn us au hg ee
    exact ⟨u1,u2,u3,fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).1,
      fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).2⟩

end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
