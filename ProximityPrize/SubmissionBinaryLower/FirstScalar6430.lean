import ProximityPrize.SubmissionBinaryLower.FlatProjection6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
set_option Elab.async false

/- The odd-order argument and 3/11 bound are retained from AlphaDiscBreaker6419.
   The second estimate below uses a different combination of the same two payers. -/
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

section GenericOddOrder

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)

/-- In characteristic 2 over a perfect field, if `ord x f` is odd then `rationalOdd f ≠ 0`
and `ord x (rationalOdd f) = ord x f / 2` exactly. -/
theorem alpha_odd_order_exact (x : F) {f : E} (fn : f ≠ 0) (hodd : ord x f % 2 ≠ 0) :
    rationalOdd f ≠ 0 ∧ ord x (rationalOdd f) = ord x f / 2 := by
  let U := rationalOdd f
  let ev := rationalEven f
  have un : U ≠ 0 := by
    intro z
    have hf : f = ev ^ 2 := by
      have h := rational_even_add_odd f
      change f = ev ^ 2 + ι (Polynomial.X : F[X]) * U ^ 2 at h
      rw [z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h
      exact h
    have evn : ev ≠ 0 := fun e => fn (by rw [hf, e, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have ho : ord x f = 2 * ord x ev := by rw [hf, ord_pow x evn 2]; norm_num
    omega
  refine ⟨un, ?_⟩
  let s : F := (frobeniusEquiv F 2).symm x
  have hs : s ^ 2 = x := by
    have h := frobenius_apply_frobeniusEquiv_symm F 2 x
    rw [frobenius_def] at h
    exact h
  let E₁ : E := ev + ι (Polynomial.C s) * U
  let Xx : F[X] := Polynomial.X - Polynomial.C x
  have hXx_ne : Xx ≠ 0 := Polynomial.X_sub_C_ne_zero x
  have hXx_ord : ord x (ι Xx) = 1 := by
    rw [ord_algebraMap]
    change (Polynomial.rootMultiplicity x (Polynomial.X - Polynomial.C x) : ℤ) = 1
    rw [Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hιXx_ne : ι Xx ≠ 0 := fun z => hXx_ne
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  let T₁ : E := ι Xx * U ^ 2
  have hT₁_ne : T₁ ≠ 0 := mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
  have hT₁_ord : ord x T₁ = 1 + 2 * ord x U := by
    rw [ord_mul x hιXx_ne (pow_ne_zero 2 un), hXx_ord, ord_pow x un 2]; norm_num
  have hX_split : (Polynomial.X : F[X]) = Xx + Polynomial.C s ^ 2 := by
    dsimp only [Xx]
    rw [← Polynomial.C_pow, hs]
    ring
  have hf_eq : f = E₁ ^ 2 + T₁ := by
    have h := rational_even_add_odd f
    change f = ev ^ 2 + ι (Polynomial.X : F[X]) * U ^ 2 at h
    rw [hX_split, map_add, map_pow] at h
    have hsq : E₁ ^ 2 = ev ^ 2 + (ι (Polynomial.C s)) ^ 2 * U ^ 2 := by
      dsimp only [E₁]
      rw [add_pow_char _ _ 2, mul_pow]
    dsimp only [T₁]
    linear_combination h - hsq
  change ord x U = ord x f / 2
  by_cases hE : E₁ = 0
  · have hft : f = T₁ := by rw [hf_eq, hE, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    rw [hft, hT₁_ord]
    omega
  · have hE2_ne : E₁ ^ 2 ≠ 0 := pow_ne_zero 2 hE
    have hE2_ord : ord x (E₁ ^ 2) = 2 * ord x E₁ := by rw [ord_pow x hE 2]; norm_num
    rcases lt_or_gt_of_ne (show ord x (E₁ ^ 2) ≠ ord x T₁ by omega) with hlt | hgt
    · have ha := (ord_add_of_lt x hE2_ne hT₁_ne hlt).2
      rw [← hf_eq, hE2_ord] at ha
      omega
    · have ha := (ord_add_of_lt x hT₁_ne hE2_ne hgt).2
      rw [add_comm, ← hf_eq, hT₁_ord] at ha
      omega

/-- Exact characteristic-2 identity `γ² P + yd² Q = U G²` yields
`min (ord x P) (ord x Q) ≤ ord x f / 2 + 2 * ord x G` whenever `ord x f` is odd. -/
theorem alpha_odd_order_min_le (x : F) {f V P Q yn yd nu gamma G : E}
    (fn : f ≠ 0) (pn : P ≠ 0) (qn : Q ≠ 0) (gn : gamma ≠ 0) (Gn : G ≠ 0)
    (g0 : ord x gamma = 0) (dy : 0 ≤ ord x yd)
    (Peq : P = rationalOdd f * yn ^ 2 + V * yd ^ 2)
    (Qeq : Q = gamma ^ 2 * V + nu ^ 2 * rationalOdd f)
    (Geq : G = gamma * yn + nu * yd)
    (hodd : ord x f % 2 ≠ 0) :
    min (ord x P) (ord x Q) ≤ ord x f / 2 + 2 * ord x G := by
  obtain ⟨un, hu⟩ := alpha_odd_order_exact x fn hodd
  have hid : rationalOdd f * G ^ 2 = gamma ^ 2 * P + yd ^ 2 * Q := by
    rw [Peq, Qeq, Geq, add_pow_char _ _ 2, mul_pow, mul_pow]
    linear_combination -(gamma ^ 2 * V * yd ^ 2) * CharTwo.two_eq_zero (R := E)
  have hUG_ne : rationalOdd f * G ^ 2 ≠ 0 := mul_ne_zero un (pow_ne_zero 2 Gn)
  have h1 : gamma ^ 2 * P = 0 ∨ ord x P ≤ ord x (gamma ^ 2 * P) := by
    right
    rw [ord_mul x (pow_ne_zero 2 gn) pn, ord_pow x gn, g0]
    omega
  have h2 : yd ^ 2 * Q = 0 ∨ ord x Q ≤ ord x (yd ^ 2 * Q) := by
    by_cases hyn : yd = 0
    · left; rw [hyn, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    · right
      rw [ord_mul x (pow_ne_zero 2 hyn) qn, ord_pow x hyn]
      omega
  have hlo := general_ord_add_lower x (hid ▸ hUG_ne) h1 h2
  rw [← hid, ord_mul x un (pow_ne_zero 2 Gn), ord_pow x Gn, hu] at hlo
  exact hlo

end GenericOddOrder

section Scalar311

private theorem penalty_bound_311 (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x - h) + 1) / 2 ≤ x := by
  rcases le_total 0 (x - h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega
/-- Upgraded `3/11` local scalar inequality:
`3 * loss ≤ 3 * k + 2 * P + 2 * C + 14 * i`.
Shifting `k ↦ k - 4 * c₀` automatically supplies `-12 * c₀` at `k = 3` sites. -/
theorem alpha_first_discriminant_scalar_3_11 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q) :
    3 * loss ≤ 3 * k + 2 * P + 2 * C + 14 * i := by
  dsimp only at plane pole
  rcases orders with ⟨ho, hg, ha, hh, hah, hy, hy'⟩
  rcases plane with ⟨hm, hm', hk, hl⟩
  rcases payers with ⟨hp, hp', hq, hcp, hcq⟩
  by_cases deep : o + 2 * g < m
  · let sig := m - (o + 2 * g)
    let x := o + 2 * g - (m + 1) / 2
    let e := 2 * ((m + 1) / 2) - m
    obtain ⟨hr, hb, hw⟩ := pole deep
    have hx : 0 ≤ x := by dsimp [x]; clear * - hm hm'; omega
    have he : e = 0 ∨ e = 1 := by dsimp [e]; clear * - m; omega
    have hB := penalty_bound_311 x (h + i) hx (by linarith only [hh])
    rw [show x - (h + i) = x - h - i by ring] at hB
    have hA := penalty_bound_311 x a hx ha
    change g - i - R - (max 0 (x - h - i) + 1) / 2 ≤ P at hb
    change o + g - a - R - (max 0 (x - a) + 1) / 2 ≤ Q at hw
    have ht : o + 2 * g = sig + 2 * x + e := by dsimp [x, sig, e]; ring
    have hr' : 2 * R = -sig - i - a := by dsimp [sig]; linarith only [hr]
    have hP : 2 * sig + a + e - o - i ≤ 2 * P := by linarith only [hr', ht, hB, hb]
    have hQ : 2 * sig + o + e + i - a ≤ 2 * Q := by linarith only [hr', ht, hA, hw]
    have hpos : 0 ≤ 2 * m - (o + 2 * g) := by linarith only [deep, hm]
    rw [max_eq_right hpos] at hl
    have hcore : 3 * sig ≤ 2 * P + 2 * C + 3 * e + 2 * i := by
      have hc : Q + o / 2 - 1 ≤ 2 * C := by omega
      have h1 : o - 1 ≤ 2 * (o / 2) := by omega
      have hmain : 6 * sig + a + 3 * e - i - 3 ≤ 4 * P + 4 * C := by
        linarith only [hP, hQ, hc, h1]
      by_cases hbig : 3 ≤ a + 9 * e + 3 * i
      · omega
      · have hz : e = 0 ∧ i = 0 ∧ (a = 0 ∨ a = 1 ∨ a = 2) := by omega
        rcases hz with ⟨he0, hi0, ha0 | ha1 | ha2⟩
        · have ho_even : o % 2 = 0 := by omega
          have hsig_even : sig % 2 = 0 := by omega
          have hc_exact : sig + o ≤ 2 * C := by
            have hq2 : sig + o / 2 ≤ Q := by omega
            omega
          linarith only [hP, hc_exact, he0, hi0, ha0]
        · by_cases hx0 : x = 0
          · by_cases hodd : o % 2 ≠ 0
            · have hmin := oddMin hodd
              have hP_lo : o + 4 * g + 1 ≤ 2 * P := by omega
              have hQ_lo : 3 * o + 4 * g - 1 ≤ 2 * Q := by omega
              have h1_lo : 1 ≤ o := by omega
              have hbound : 2 * (o / 2 + 2 * g) = o - 1 + 4 * g := by omega
              omega
            · omega
          · have hA1 : (max 0 (x - 1) + 1) / 2 ≤ x - 1 := by omega
            have hQ1 : 2 * sig + o + 1 ≤ 2 * Q := by
              rw [ha1] at hw
              linarith only [hr', ht, hA1, hw, he0, hi0, ha1]
            linarith only [hP, hQ1, hc, h1, he0, hi0, ha1]
        · have hsig_even : sig % 2 = 0 := by omega
          by_cases hodd : o % 2 = 0
          · have h2o : 2 * (o / 2) = o := by omega
            linarith only [hP, hQ, hc, h2o, he0, hi0, ha2]
          · have hQ_par : 2 * sig + o - 1 ≤ 2 * Q := by omega
            have hC_par : sig + o - 2 ≤ 2 * C := by omega
            linarith only [hP, hC_par, he0, hi0, ha2]
    dsimp only [sig, e] at hcore
    linarith only [hcore, hl, hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    rcases site with rfl | rfl <;> omega


private theorem deep6430 (i a o g e sig x P Q C : ℤ)
    (site : i=0 ∨ i=1) (ha : 0≤ a) (ho : -i≤ o) (ab : a≤2*o+1+i) (he : e=0 ∨ e=1)
    (ht : o+2*g=sig+2*x+e) (hx : 0≤ x) (par : ∃ r : ℤ, 2*r= -sig-i-a)
    (hcq : o/2+(Q-o/2)/2≤ C)
    (hP : 2*sig+a+e-o-i≤2*P) (hQ : 2*sig+o+e+i-a≤2*Q)
    (oddMin : o%2≠0 → min P Q ≤ o/2+2*g)
    (extra : i=0 → a=1 → 0< x → 2*sig+o+1≤2*Q) :
    3*sig+o ≤ P+4*C+a-a%2+3*e+2*i := by
  obtain ⟨r,hr⟩ := par
  have c : Q + o/2 - 1 ≤ 2*C := by clear * - hcq; omega
  have base : 6*sig + 3*o - a + 3*e + i - 2*(o%2) - 4 ≤ 2*P + 8*C := by
    clear * - hP hQ c; omega
  have par0 : (o+a+i+e)%2=0 := by clear * - hr ht; omega
  by_cases large : 4+2*(o%2)+2*(a%2) ≤ o+a+9*e+5*i
  · clear * - base large; omega
  have e0 : e=0 := by clear * - large ho ha he site; omega
  have shapes : (i=1 ∧ a=0 ∧ o= -1) ∨ (i=0 ∧ a=0 ∧ o%2=0) ∨
      (i=0 ∧ a=3 ∧ o%2=1) ∨ (i=0 ∧ a=1 ∧ o%2=1) := by
    clear * - large ho ha par0 e0 site ab
    rcases site with site|site <;> omega
  rcases shapes with s|s|s|s
  · obtain ⟨i1,a0,o1⟩ := s
    have lb : sig-1≤2*C := by clear * - c hQ i1 a0 o1 hr e0; omega
    clear * - lb hP i1 a0 o1 e0; omega
  · obtain ⟨i0,a0,oe⟩ := s
    have lb : sig+o≤2*C := by clear * - c hQ i0 a0 oe hr e0; omega
    clear * - lb hP i0 a0 oe e0 ho; omega
  · obtain ⟨i0,a3,oe⟩ := s
    have lb : sig+o-2≤2*C := by clear * - c hQ i0 a3 oe hr e0; omega
    clear * - lb hP i0 a3 oe e0 ho; omega
  · obtain ⟨i0,a1,oe⟩ := s
    by_cases xp : 0< x
    · have q := extra i0 a1 xp
      have lb : sig+o≤2*C := by clear * - c q i0 a1 oe hr; omega
      clear * - lb hP i0 a1 oe e0 ho; omega
    · have h := oddMin (by omega)
      clear * - i0 a1 oe e0 xp hP hQ h ho ht hx
      omega

theorem first_scalar6430 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
    3 * loss ≤ 3 * k + P + 4 * C - o + a - a%2 + 14 * i := by
  dsimp only at plane pole
  rcases orders with ⟨ho, hg, ha, hh, hah, hy, hy'⟩
  rcases plane with ⟨hm, hm', hk, hl⟩
  rcases payers with ⟨hp, hp', hq, hcp, hcq⟩
  by_cases deep : o + 2 * g < m
  · let sig := m - (o + 2 * g)
    let x := o + 2 * g - (m + 1) / 2
    let e := 2 * ((m + 1) / 2) - m
    obtain ⟨hr, hb, hw⟩ := pole deep
    have hx : 0 ≤ x := by dsimp [x]; clear * - hm hm'; omega
    have he : e = 0 ∨ e = 1 := by dsimp [e]; clear * - m; omega
    have hB := penalty_bound_311 x (h + i) hx (by linarith only [hh])
    rw [show x - (h + i) = x - h - i by ring] at hB
    have hA := penalty_bound_311 x a hx ha
    change g - i - R - (max 0 (x - h - i) + 1) / 2 ≤ P at hb
    change o + g - a - R - (max 0 (x - a) + 1) / 2 ≤ Q at hw
    have ht : o + 2 * g = sig + 2 * x + e := by dsimp [x, sig, e]; ring
    have hr' : 2 * R = -sig - i - a := by dsimp [sig]; linarith only [hr]
    have hP : 2 * sig + a + e - o - i ≤ 2 * P := by linarith only [hr', ht, hB, hb]
    have hQ : 2 * sig + o + e + i - a ≤ 2 * Q := by linarith only [hr', ht, hA, hw]
    have hpos : 0 ≤ 2 * m - (o + 2 * g) := by linarith only [deep, hm]
    rw [max_eq_right hpos] at hl
    have extra : i=0 → a=1 → 0< x → 2*sig+o+1≤2*Q := by
      intro hi ha1 hx0
      have hA1 : (max 0 (x - 1) + 1) / 2 ≤ x - 1 := by omega
      rw [ha1] at hw
      have e0 : 0≤ e := by clear * - he; omega
      linarith only [hr', ht, hA1, hw, e0, hi, ha1]
    have core := deep6430 i a o g e sig x P Q C site ha ho (by omega) he ht hx ⟨R,hr'⟩ hcq hP hQ oddMin extra
    dsimp only [sig,e] at core
    linarith only [core,hl,hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    have ab : a≤2*o+1+i := by omega
    clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
    by_contra bad
    have bound : 3*loss ≤ 3*k+12*i := by clear * - hk hl hm deep; omega
    have bound2 : o - o%2 ≤ 2*C := by omega
    have exc : (i=0 ∧ o=1 ∧ a≤1) ∨ (i=1 ∧ o= -1 ∧ a=0) := by
      clear * - hp hc bound ho ha bad site ab
      rcases site with h|h <;> omega
    rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
    · apply pos i0 oo aa
      all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
    · apply neg oo aa
      all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega

end Scalar311

section NativeGlobal311

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom ≠ 0 := nz _ (fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega)

private noncomputable def support311 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset

private theorem sum_extension311 (u : E) (un : u ≠ 0) (s : Finset L) (h : support311 (ext u) ⊆ s) :
    (∑ x ∈ s, ord x (ext u)) = spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- Native odd-order minimum bound on `NativeAlphaData`:
when `ord x (ext A.layer.next)` is odd,
`min (ord x (ext A.P)) (ord x (ext A.Q)) ≤ ord x (ext A.layer.next)/2 + 2 * ord x (ext (planeMap A.G))`. -/
theorem native_odd_order_min_le {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (qn : q ≠ 0) (Cn : A.discriminant ≠ 0) (x : L)
    (hodd : ord x (ext A.layer.next) % 2 ≠ 0) :
    min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
      ord x (ext A.layer.next) / 2 + 2 * ord x (ext (planeMap A.G)) := by
  let V := rationalEven A.layer.next + planeMap (C A.eta) * planeMap (X : K[X]) * rationalOdd A.layer.next
  let f := ext A.layer.next
  let v := ext V
  let γ := ext (planeMap (C A.gamma))
  let y := ext (planeMap A.layer.num)
  let d := ext (planeMap A.layer.den)
  let nu := ext (planeMap A.nu)
  let g := ext (planeMap A.G)
  have fn : f ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  obtain ⟨pn, Qn, _, _, _, _⟩ := A.discriminant_payer_orders Cn x
  have gn : γ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have go : ord x γ = 0 := extended_constant_order x _
  have dy : 0 ≤ ord x d := by rw [extended_polynomial_order]; positivity
  have qN : ext (planeMap q) ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have hGdef : A.G = C A.gamma * A.layer.num + A.nu * A.layer.den := by
    unfold NativeAlphaData.G alphaG; exact add_comm _ _
  have Gn : g ≠ 0 := by
    intro z
    have hq : ext (planeMap q) = f * g ^ 2 := by
      have hw : planeMap q = A.layer.next * (planeMap A.G) ^ 2 := A.layer.wronskian
      simpa only [f, g, map_mul, map_pow] using congrArg ext hw
    rw [z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hq
    exact qN hq
  have Peq : ext A.P = rationalOdd f * y ^ 2 + v * d ^ 2 := by
    have h : A.P = rationalOdd A.layer.next * (planeMap A.layer.num) ^ 2 + V * (planeMap A.layer.den) ^ 2 :=
      odd_mul_alphaY _ _ _ _
    rw [h, map_add, map_mul, map_mul, map_pow, map_pow]
    change ext (rationalOdd A.layer.next) * y ^ 2 + v * d ^ 2 = _
    rw [← rationalOdd_extend]
  have Qeq : ext A.Q = γ ^ 2 * v + nu ^ 2 * rationalOdd f := by
    have h : A.Q = (planeMap (C A.gamma)) ^ 2 * V + (planeMap A.nu) ^ 2 * rationalOdd A.layer.next :=
      alpha_locator_odd A.loc A.layer.next
    rw [h, map_add, map_mul, map_mul, map_pow, map_pow]
    change γ ^ 2 * v + nu ^ 2 * ext (rationalOdd A.layer.next) = _
    rw [← rationalOdd_extend]
  have Geq : g = γ * y + nu * d := by
    simpa only [g, γ, y, nu, d, map_add, map_mul] using congrArg (fun u => ext (planeMap u)) hGdef
  exact alpha_odd_order_min_le x fn pn Qn gn Gn go dy Peq Qeq Geq hodd

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
