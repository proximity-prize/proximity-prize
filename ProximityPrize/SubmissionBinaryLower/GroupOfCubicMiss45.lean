import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders

-- Source unit KerD3Orders6410.lean
section UnitOfKerD3Orders6410
namespace ProximityPrize.SubmissionBinaryLower.B6410KerD3Orders
open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {F : Type*} [Field F] [CharP F 2]

/-- The coefficient of (R^4) in the contact derivative is the (Y)-derivative
of the cubic leading coefficient. -/
theorem derivative_coeff_three {G : ContactPoly F} (hd : G.natDegree ≤ 3)
    (hD : contactDeriv G = 0) : (G.coeff 3).derivative = 0 := by
  have h := congrArg (fun p : ContactPoly F => p.coeff 4) hD
  rw [coeff_contactDeriv, coeff_zero, coeff_eq_zero_of_natDegree_lt (p := G) (by omega)] at h
  have hz : dXBi (0 : BiPoly F) = 0 := by ext j i; simp [coeff_dXBi]
  simpa [hz] using h

theorem even_natDegree_of_derivative_zero {R : Type*} [CommRing R] [CharP R 2]
    {p : Polynomial R} (hp : p ≠ 0) (hd : p.derivative = 0) : Even p.natDegree := by
  let n := p.natDegree
  by_cases hn : n % 2 = 0
  · exact ⟨n / 2, by omega⟩
  · have hn' : n = (n - 1) + 1 := by omega
    have hcast : ((n - 1 : ℕ) : R) = 0 := by
      rw [show n - 1 = 2 * ((n - 1) / 2) by omega, Nat.cast_mul, Nat.cast_ofNat,
        CharTwo.two_eq_zero, zero_mul]
    have h := congrArg (fun q : Polynomial R => q.coeff (n - 1)) hd
    rw [coeff_derivative, coeff_zero, hcast, zero_add, mul_one, ← hn'] at h
    exact (leadingCoeff_ne_zero.mpr hp h).elim

private lemma add_sq_poly (a b : Polynomial F) : (a + b)^2 = a^2 + b^2 := by
  linear_combination (a*b) * (CharTwo.two_eq_zero : (2 : Polynomial F) = 0)

private lemma add_sq_bi (a b : BiPoly F) : (a + b)^2 = a^2 + b^2 := by
  linear_combination (a*b) * (CharTwo.two_eq_zero : (2 : BiPoly F) = 0)

private lemma shift_even_X (c : F) (n : ℕ) :
    ((C c + X : Polynomial F) ^ 2) ^ n =
      ∑ l ∈ Finset.range (n + 1), C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l)) * X ^ (2 * l) := by
  have hsq : (C c + X : Polynomial F) ^ 2 = C (c ^ 2) + X ^ 2 := by
    rw [add_sq_poly, ← map_pow]
  rw [hsq, add_comm, add_pow]
  apply Finset.sum_congr rfl; intro l _
  rw [← pow_mul, ← map_pow, mul_assoc,
    show C ((c ^ 2) ^ (n - l)) * (Nat.choose n l : Polynomial F) =
      C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l)) by simp [mul_comm], mul_comm]

private lemma shift_even_Y (c : F) (n : ℕ) :
    ((C (C c) + X : BiPoly F) ^ 2) ^ n =
      ∑ l ∈ Finset.range (n + 1), C (C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l))) * X ^ (2 * l) := by
  have hsq : (C (C c) + X : BiPoly F) ^ 2 = C (C (c ^ 2)) + X ^ 2 := by
    rw [add_sq_bi, ← map_pow, ← map_pow]
  rw [hsq, add_comm, add_pow]
  apply Finset.sum_congr rfl; intro l _
  rw [← pow_mul, ← map_pow, ← map_pow, mul_assoc,
    show C (C ((c ^ 2) ^ (n - l))) * (Nat.choose n l : BiPoly F) =
      C (C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l))) by simp [mul_comm], mul_comm]

private lemma shiftBi_monom_even (x0 y0 c : F) (a1 b1 : ℕ) (i j : ℕ) :
    ((shiftBi x0 y0 (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1)).coeff j).coeff i =
      if i % 2 = 0 ∧ j % 2 = 0 then
        c * (Nat.choose a1 (i / 2) : F) * (x0 ^ 2) ^ (a1 - i / 2) *
          ((Nat.choose b1 (j / 2) : F) * (y0 ^ 2) ^ (b1 - j / 2))
      else 0 := by
  rw [shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_pow, shiftBi_C, shiftBi_pow, shiftBi_pow, shiftBi_X]
  simp only [C_comp, pow_comp, X_comp, ← map_pow, shift_even_X, shift_even_Y]
  rw [show C (C c) *
      C (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
      (∑ m ∈ Finset.range (b1 + 1), C (C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * m)) =
      ∑ m ∈ Finset.range (b1 + 1),
        C (∑ l ∈ Finset.range (a1 + 1),
          C (c * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
            ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) * X ^ (2 * m) by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
    rw [← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1; congr 1; apply Finset.sum_congr rfl; intro l _
    simp only [map_mul]; ring]
  rw [finset_sum_coeff, finset_sum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with hij
  · rcases hij with ⟨hi, hj⟩
    by_cases hm : j / 2 < b1 + 1
    · rw [Finset.sum_eq_single (j / 2)]
      · rw [if_pos (by omega), finset_sum_coeff]
        by_cases hl : i / 2 < a1 + 1
        · rw [Finset.sum_eq_single (i / 2)]
          · rw [coeff_C_mul_X_pow, if_pos (by omega)]
          · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
          apply Finset.sum_eq_zero; intro l hl'; have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
      · intro m _ hne; rw [if_neg (by omega), coeff_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
      apply Finset.sum_eq_zero; intro m hm'; have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
  · apply Finset.sum_eq_zero; intro m _
    by_cases hmj : j = 2 * m
    · rw [if_pos hmj, finset_sum_coeff]; apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · rw [if_neg hmj, coeff_zero]

private lemma shiftBi_monom_X_mul_even (x0 y0 c : F) (a1 b1 : ℕ) (i j : ℕ) :
    ((shiftBi x0 y0 (C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1)).coeff j).coeff i =
      if i % 2 = 0 ∧ j % 2 = 0 then
        c * x0 * (Nat.choose a1 (i / 2) : F) * (x0 ^ 2) ^ (a1 - i / 2) *
          ((Nat.choose b1 (j / 2) : F) * (y0 ^ 2) ^ (b1 - j / 2))
      else if i % 2 = 1 ∧ j % 2 = 0 then
        c * (Nat.choose a1 (i / 2) : F) * (x0 ^ 2) ^ (a1 - i / 2) *
          ((Nat.choose b1 (j / 2) : F) * (y0 ^ 2) ^ (b1 - j / 2))
      else 0 := by
  have hrew : C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 =
      C X * (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) := by ring
  rw [hrew, shiftBi_mul, shiftBi_C, X_comp, coeff_C_mul, add_mul, coeff_add, coeff_C_mul]
  rw [shiftBi_monom_even x0 y0 c a1 b1 i j]
  cases i with
  | zero =>
      rw [coeff_X_mul_zero]
      simp only [Nat.zero_mod, zero_ne_one, false_and, ↓reduceIte, add_zero, Nat.zero_div, Nat.sub_zero]
      split_ifs <;> ring
  | succ i' =>
      rw [coeff_X_mul, shiftBi_monom_even x0 y0 c a1 b1 i' j]
      by_cases hj : j % 2 = 0
      · by_cases hi : (i' + 1) % 2 = 0
        · have hi' : i' % 2 = 1 := by omega
          simp only [hi, hi', hj, and_self, one_ne_zero, false_and, ↓reduceIte, add_zero]; ring
        · have hi1 : (i' + 1) % 2 = 1 := by omega
          have hi' : i' % 2 = 0 := by omega
          have hd : i' / 2 = (i' + 1) / 2 := by omega
          simp only [hi, hi1, hi', hj, one_ne_zero, and_true, and_self, false_and, ↓reduceIte, mul_zero, zero_add, hd]
      · simp only [hj, and_false, ↓reduceIte, mul_zero, add_zero]

private lemma shiftBi_sum {ι : Type*} (S : Finset ι) (x0 y0 : F) (g : ι → BiPoly F) :
    shiftBi x0 y0 (∑ e ∈ S, g e) = ∑ e ∈ S, shiftBi x0 y0 (g e) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold shiftBi; simp
  | insert a S ha ih => rw [Finset.sum_insert ha, shiftBi_add, ih, Finset.sum_insert ha]

/-- A coefficient in the reduction associated with one of the top cubic
sectors. Normal monomials with slope exponent 2 or 3 have no (t) factor.
Reducing (tR^2) supplies the (w^2) component. -/
private def topIndex (q a b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match a with
  | 0 => (q, 3 - q, 0, b)
  | a + 1 => (q + 2, 1 - q, a, b)

private lemma topIndex_mem {k q a b : ℕ} (hq : q ≤ 1)
    (h : q + a + b + (if a = 0 then 0 else 1) < k) :
    topIndex q a b ∈ localBasisFinset k 3 := by
  cases a <;> simp only [topIndex] <;>
    rw [mem_localBasisFinset_iff] <;> simp_all <;> omega

private lemma red_low {m : ℕ} (Q J A B : ℕ) (hJ : J < 2)
    (i : LocalBasisIdx m 3) :
    reduceMonomialCoords m 3 Q J A B i = if i.1 = (Q,J,A,B) then 1 else 0 := by
  cases A with
  | zero => rfl
  | succ A =>
    by_cases h : m ≤ Q + (A+1) + B
    · have hne : i.1 ≠ (Q,J,A+1,B) := by
        intro hi
        have hm : (Q,J,A+1,B) ∈ localBasisFinset m 3 := hi ▸ i.2
        have := (mem_localBasisFinset_iff m 3 Q J (A+1) B).mp hm
        omega
      rw [reduceMonomialCoords, if_pos h, if_neg hne]
    · simp [reduceMonomialCoords, h, hJ]

private lemma red_top {m q a b : ℕ} (hq : q ≤ 1)
    (h : q + a + b + (if a = 0 then 0 else 1) < m)
    (Q J A B : ℕ) (hQ : Q ≤ 1) (hJ : Q + J ≤ 3) :
    reduceMonomialCoords m 3 Q J A B ⟨topIndex q a b, topIndex_mem hq h⟩ =
      if Q = q ∧ J = 3 - q ∧ A = a ∧ B = b then 1 else 0 := by
  cases A with
  | zero =>
    cases a with
    | zero => simp [reduceMonomialCoords, topIndex, eq_comm]
    | succ a => simp [reduceMonomialCoords, topIndex, show q+2 ≠ Q by omega]
  | succ A =>
    by_cases hout : m ≤ Q + (A+1) + B
    · have hne : ¬ (Q = q ∧ J = 3-q ∧ A+1 = a ∧ B = b) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩
        simp at h
        omega
      rw [reduceMonomialCoords, if_pos hout, if_neg hne]
    · by_cases hsmall : J < 2
      · rw [reduceMonomialCoords, if_neg hout, if_pos hsmall]
        cases a <;> simp [topIndex, show J ≠ 3-q by omega, show q+2 ≠ Q by omega]
      · rw [reduceMonomialCoords, if_neg hout, if_neg hsmall,
          red_low Q (J-2) A (B+1) (by omega), red_low (Q+2) (J-2) A B (by omega)]
        cases a with
        | zero => simp [topIndex, show 3-q ≠ J-2 by omega, show q ≠ Q+2 by omega]
        | succ a =>
          have he : (q+2,1-q,a,b) = (Q+2,J-2,A,B) ↔ Q=q ∧ J=3-q ∧ A+1=a+1 ∧ B=b := by
            simp only [Prod.mk.injEq]
            constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
              exact ⟨by omega, by omega, by omega, by omega⟩
          have hne : (q+2,1-q,a,b) ≠ (Q,J-2,A,B+1) := by
            intro heq
            have hfst := congrArg Prod.fst heq
            change q+2 = Q at hfst
            omega
          simp only [topIndex, he]
          split_ifs <;> simp_all

private def binomialWeight (x y : F) (A B a b : ℕ) : F :=
  (Nat.choose A a : F) * (x ^ 2) ^ (A - a) *
    ((Nat.choose B b : F) * (y ^ 2) ^ (B - b))

private lemma sum_binomialWeight (x y c : F) (A B a b : ℕ) :
    (∑ a' ∈ Finset.range (A + 1), ∑ b' ∈ Finset.range (B + 1),
      binomialWeight x y A B a' b' * (if a' = a ∧ b' = b then c else 0)) =
    binomialWeight x y A B a b * c := by
  by_cases ha : a ≤ A <;> by_cases hb : b ≤ B
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro a' _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · unfold binomialWeight
    rw [Nat.choose_eq_zero_of_lt (n := B) (k := b) (by omega)]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' hb' => by
      have := Finset.mem_range.mp hb'
      simp [show b' ≠ b by omega]
  · unfold binomialWeight
    rw [Nat.choose_eq_zero_of_lt (n := A) (k := a) (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' _ => by
      have := Finset.mem_range.mp ha'
      simp [show a' ≠ a by omega]
  · unfold binomialWeight
    rw [Nat.choose_eq_zero_of_lt (n := A) (k := a) (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' _ => by
      have := Finset.mem_range.mp ha'
      simp [show a' ≠ a by omega]

noncomputable def A3 {w W : ℕ} (x y : F) (c : KerDIdx w W 3 → F) (a b : ℕ) : F :=
  ∑ e : KerDIdx w W 3, c e * binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
    (if e.1.1 = 3 ∧ e.1.2.1 = 0 then 1
     else if e.1.1 = 2 ∧ e.1.2.1 = 1 then x else 0)

noncomputable def C2 {w W : ℕ} (x y : F) (c : KerDIdx w W 3 → F) (a b : ℕ) : F :=
  ∑ e : KerDIdx w W 3, c e * binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
    (if e.1.1 = 2 ∧ e.1.2.1 = 1 then 1 else 0)

private lemma top_nf {w W k q a b : ℕ} (hw : 0 < w) (hq : q ≤ 1)
    (h : q + a + b + (if a = 0 then 0 else 1) < k)
    (x y : F) (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k) :
    (if q = 0 then A3 x y c a b else C2 x y c a b) = 0 := by
  classical
  let nf (i : LocalBasisIdx k 3) : F := ∑ e : KerDIdx w W 3, c e * kerDLocalNF k 3 x y e.1 i
  have hnf : ∀ i, nf i = 0 := by
    apply localBasis_linearIndependent_mod
    have hdiff : twOrdGE ((∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) -
        ∑ idx : LocalBasisIdx k 3, locC (∑ e : KerDIdx w W 3, c e * kerDLocalNF k 3 x y e.1 idx) *
          localBasisElem idx.1) k := by
      have hrew : (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) -
          ∑ idx : LocalBasisIdx k 3, locC (∑ e : KerDIdx w W 3, c e * kerDLocalNF k 3 x y e.1 idx) *
            localBasisElem idx.1 =
          ∑ e : KerDIdx w W 3, locC (c e) *
            (kerDLocalPoly x y e.1 -
              ∑ idx : LocalBasisIdx k 3, locC (kerDLocalNF k 3 x y e.1 idx) * localBasisElem idx.1) := by
        simp_rw [locC, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib (G := LocalPoly F)]
        apply Finset.sum_congr rfl; intro e _
        have hms : ∀ x y z : LocalPoly F, x * (y - z) = x * y - x * z := fun x y z =>
          eq_sub_of_add_eq (G := LocalPoly F) (by rw [← mul_add, sub_add_cancel (G := LocalPoly F)])
        rw [hms]; refine congrArg₂ (· - ·) rfl ?_
        refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
        simp only [map_mul, mul_assoc]
      rw [hrew]
      have hsum_tw : ∀ (S : Finset (KerDIdx w W 3)) (g : KerDIdx w W 3 → LocalPoly F),
          (∀ e ∈ S, twOrdGE (g e) k) → twOrdGE (∑ e ∈ S, g e) k := by
        intro S g hg; classical
        induction S using Finset.induction_on with
        | empty => simp [twOrdGE_of_zero]
        | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact twOrdGE_add (hg a (Finset.mem_insert_self _ _)) (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))
      apply hsum_tw; intro e _
      have hmem := (mem_kerDIdxFinset_iff w W 3 hw e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      simpa using twOrdGE_mul (twOrdGE_zero _)
        (twOrdGE_kerDLocalPoly_sub_NF k 3 x y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
    have hcomb := twOrdGE_sub hv hdiff
    rwa [sub_sub_cancel (G := LocalPoly F)] at hcomb
  let i : LocalBasisIdx k 3 := ⟨topIndex q a b, topIndex_mem hq h⟩
  rw [← hnf i]
  unfold nf
  have term (e : KerDIdx w W 3) :
      kerDLocalNF k 3 x y e.1 i =
        binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
          (if q = 0 then
            (if e.1.1 = 3 ∧ e.1.2.1 = 0 then 1 else if e.1.1 = 2 ∧ e.1.2.1 = 1 then x else 0)
           else if e.1.1 = 2 ∧ e.1.2.1 = 1 then 1 else 0) := by
    rcases e with ⟨⟨j,r,B,A⟩,he⟩
    have hm := (mem_kerDIdxFinset_iff w W 3 hw _ _ _ _).mp he
    dsimp only [kerDLocalNF]
    rw [← sum_binomialWeight x y _ A B a b]
    apply Finset.sum_congr rfl
    intro a' _
    apply Finset.sum_congr rfl
    intro b' _
    unfold binomialWeight
    congr 1
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      dsimp only [i] <;> simp only [↓reduceIte, zero_ne_one, and_false, true_and, and_true] <;>
      simp only [red_top hq h 0 j a' b' (by omega) (by omega)] <;>
      try simp only [red_top hq h 0 (j + 1) a' b' (by omega) (by omega),
        red_top hq h 1 j a' b' (by omega) (by omega)]
    all_goals
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
        split_ifs <;> simp_all <;> try omega <;> ring
  rw [show (∑ e : KerDIdx w W 3, c e * kerDLocalNF k 3 x y e.1 i) =
      ∑ e : KerDIdx w W 3, c e * (binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
        (if q = 0 then
          (if e.1.1 = 3 ∧ e.1.2.1 = 0 then 1 else if e.1.1 = 2 ∧ e.1.2.1 = 1 then x else 0)
         else if e.1.1 = 2 ∧ e.1.2.1 = 1 then 1 else 0)) from
    Finset.sum_congr rfl fun e _ => by rw [term e]]
  split_ifs <;> simp [A3, C2, mul_assoc]

private lemma top_coeff_basis (c : F) (j r b a : ℕ) (h : j + r ≤ 3) (hr : r < 2) :
    (cC c * kerDBasisPoly (j,r,b,a)).coeff 3 =
      if j = 3 ∧ r = 0 then C (C c) * C (X^2)^a * (X^2)^b
      else if j = 2 ∧ r = 1 then C (C c) * C X * C (X^2)^a * (X^2)^b else 0 := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have heq : cC c * kerDBasisPoly (j,0,b,a) =
        C (C (C c) * C (X^2)^a * (X^2)^b) * X^j := by
      simp only [cC, kerDBasisPoly, cR, cX, cY, pow_zero, mul_one, map_mul, map_pow]
      ring
    rw [heq, coeff_C_mul_X_pow]
    simp [eq_comm]
  · have heq : cC c * kerDBasisPoly (j,1,b,a) =
        C (C (C c) * X * C (X^2)^a * (X^2)^b) * X^j +
        C (C (C c) * C X * C (X^2)^a * (X^2)^b) * X^(j+1) := by
      simp only [cC, kerDBasisPoly, cR, cX, cY, pow_one, map_mul, map_pow, pow_succ]
      ring
    have hj : j ≠ 3 := by omega
    rw [heq, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    simp [hj, show 3 ≠ j by omega, show 3 = j+1 ↔ j = 2 by omega]

private lemma shiftBi_zero (x y : F) : shiftBi x y (0 : BiPoly F) = 0 := by
  simp [shiftBi]

theorem shift_coeff_three {w W : ℕ} (hw : 0 < w) (x y : F) (c : KerDIdx w W 3 → F)
    (i j : ℕ) :
    let G : ContactPoly F := ∑ e : KerDIdx w W 3, cC (c e) * kerDBasisPoly e.1
    ((shiftBi x y (G.coeff 3)).coeff j).coeff i =
      if j % 2 = 1 then 0
      else if i % 2 = 0 then A3 x y c (i/2) (j/2) else C2 x y c (i/2) (j/2) := by
  classical
  dsimp only
  rw [finset_sum_coeff, shiftBi_sum, finset_sum_coeff, finset_sum_coeff]
  have hp : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hp with hp | hp
  · have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hi with hi | hi
    · simp only [hp, zero_ne_one, hi, ↓reduceIte, A3]
      apply Finset.sum_congr rfl
      intro ⟨⟨l,r,B,A⟩,he⟩ _
      have hm := (mem_kerDIdxFinset_iff w W 3 hw l r B A).mp he
      rw [top_coeff_basis (c ⟨(l,r,B,A),he⟩) l r B A hm.2.1 (by omega)]
      dsimp only
      split_ifs <;>
        first | rw [shiftBi_monom_even] | rw [shiftBi_monom_X_mul_even] | rw [shiftBi_zero]
      all_goals simp [binomialWeight, hp, hi] <;> first | omega | ring
    · simp only [hp, zero_ne_one, hi, one_ne_zero, ↓reduceIte, C2]
      apply Finset.sum_congr rfl
      intro ⟨⟨l,r,B,A⟩,he⟩ _
      have hm := (mem_kerDIdxFinset_iff w W 3 hw l r B A).mp he
      rw [top_coeff_basis (c ⟨(l,r,B,A),he⟩) l r B A hm.2.1 (by omega)]
      dsimp only
      split_ifs <;>
        first | rw [shiftBi_monom_even] | rw [shiftBi_monom_X_mul_even] | rw [shiftBi_zero]
      all_goals simp [binomialWeight, hp, hi] <;> first | omega | ring
  · simp only [hp, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro ⟨⟨l,r,B,A⟩,he⟩ _
    have hm := (mem_kerDIdxFinset_iff w W 3 hw l r B A).mp he
    rw [top_coeff_basis (c ⟨(l,r,B,A),he⟩) l r B A hm.2.1 (by omega)]
    split_ifs <;>
      first | rw [shiftBi_monom_even] | rw [shiftBi_monom_X_mul_even] | rw [shiftBi_zero]
    all_goals simp [hp]

/-- Orders of the two sectors giving the physical leading coefficient in (R). -/
theorem kerD3_local_ords {w W k : ℕ} (hw : 0 < w) (x y : F)
    (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k) :
    (∀ a b, a + b + (if a = 0 then 0 else 1) < k → A3 x y c a b = 0) ∧
    (∀ a b, 1 + a + b + (if a = 0 then 0 else 1) < k → C2 x y c a b = 0) := by
  constructor
  · intro a b h
    simpa using top_nf hw (q := 0) (by decide) (by simpa using h) x y c hv
  · intro a b h
    simpa using top_nf hw (q := 1) (by decide) h x y c hv

def cubicMultiplicity (k : ℕ) : ℕ := max k (2*k-3)

def leadingMultiplicity (b k : ℕ) : ℕ :=
  min (2 * max (if b < k then 1 else 0) (k - 1 - b))
    (1 + 2 * max (if b + 1 < k then 1 else 0) (k - 2 - b))

theorem cubic_biMultGE {w W k : ℕ} (hw : 0 < w) (x y : F)
    (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k) :
    biMultGE x y ((∑ e : KerDIdx w W 3, cC (c e) * kerDBasisPoly e.1).coeff 3) (cubicMultiplicity k) := by
  obtain ⟨ha,hc⟩ := kerD3_local_ords hw x y c hv
  intro i j hij
  rw [shift_coeff_three hw x y c]
  unfold cubicMultiplicity at hij
  split_ifs with hj hi
  · rfl
  · apply ha
    by_cases hz : i/2 = 0 <;> simp [hz] <;> omega
  · apply hc
    by_cases hz : i/2 = 0 <;> simp [hz] <;> omega

private theorem shift_top_coeff (x y : F) (f : BiPoly F) :
    (shiftBi x y f).coeff f.natDegree = f.leadingCoeff.comp (C x + X) := by
  unfold shiftBi
  have hx : (C x + X : Polynomial F).natDegree = 1 := by rw [add_comm, natDegree_X_add_C]
  have hu : Function.Injective (Polynomial.compRingHom (C x + X : Polynomial F)) := by
    intro p q h
    have hc := congrArg (fun g : Polynomial F => g.comp (X - C x)) h
    change (p.comp (C x + X)).comp (X - C x) = (q.comp (C x + X)).comp (X - C x) at hc
    simpa [comp_assoc, add_comp, show C x + (X - C x) = X by ring] using hc
  let g := f.map (Polynomial.compRingHom (C x + X : Polynomial F))
  have hg : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hu _
  have hy : (C (C y) + X : BiPoly F).natDegree = 1 := by rw [add_comm, natDegree_X_add_C]
  change (g.comp (C (C y) + X)).coeff f.natDegree = _
  rw [← hg, show g.natDegree = (g.comp (C (C y) + X)).natDegree
    by rw [natDegree_comp, hy, mul_one], coeff_natDegree, leadingCoeff_comp (by omega)]
  have hylc : (C (C y) + X : BiPoly F).leadingCoeff = 1 := by
    rw [add_comm, leadingCoeff_X_add_C]
  rw [hylc, one_pow, mul_one, leadingCoeff_map_of_injective hu] <;> rfl

private lemma unshift_pow_dvd (x0 : F) (p : Polynomial F) (m : ℕ)
    (h : X ^ m ∣ p.comp (C x0 + X)) : (X - C x0) ^ m ∣ p := by
  rcases h with ⟨q, hq⟩
  refine ⟨q.comp (X - C x0), ?_⟩
  have hc := congrArg (fun r : Polynomial F => r.comp (X - C x0)) hq
  simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.mul_comp, Polynomial.pow_comp] at hc
  rw [show C x0 + (X - C x0) = X by ring, Polynomial.comp_X] at hc
  exact hc

theorem leadingCoeff_pow_dvd {w W k b : ℕ} (hw : 0 < w) (x y : F)
    (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k)
    {f : BiPoly F} (hf : f = (∑ e : KerDIdx w W 3, cC (c e) * kerDBasisPoly e.1).coeff 3)
    (hd : f.natDegree = 2*b) :
    (X - C x) ^ leadingMultiplicity b k ∣ f.leadingCoeff := by
  apply unshift_pow_dvd
  rw [← shift_top_coeff x y f, hd, hf, X_pow_dvd_iff]
  intro i hi
  rw [shift_coeff_three hw x y c]
  obtain ⟨ha,hc⟩ := kerD3_local_ords hw x y c hv
  have hEven : (2*b) % 2 = 0 := by omega
  simp only [hEven, zero_ne_one, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold leadingMultiplicity at hi
  have hA := lt_of_lt_of_le hi (min_le_left _ _)
  have hC := lt_of_lt_of_le hi (min_le_right _ _)
  split_ifs with h
  · apply ha
    have ha' : i/2 < max (if b < k then 1 else 0) (k-1-b) := by omega
    by_cases hz : i/2 = 0
    · have hb : b < k := by
        by_contra! hbn
        rw [if_neg (by omega), show k-1-b = 0 by omega, max_self] at ha'
        omega
      simp [hz, hb]
    · have hb : i/2 < k-1-b := by
        by_contra! hn
        have hmax : max (if b < k then 1 else 0) (k-1-b) ≤ i/2 :=
          max_le (by split_ifs <;> omega) hn
        omega
      simp only [if_neg hz]
      omega
  · apply hc
    have hc' : i/2 < max (if b+1 < k then 1 else 0) (k-2-b) := by omega
    by_cases hz : i/2 = 0
    · have hb : b+1 < k := by
        by_contra! hbn
        rw [if_neg (by omega), show k-2-b = 0 by omega, max_self] at hc'
        omega
      simp [hz]
      omega
    · have hb : i/2 < k-2-b := by
        by_contra! hn
        have hmax : max (if b+1 < k then 1 else 0) (k-2-b) ≤ i/2 :=
          max_le (by split_ifs <;> omega) hn
        omega
      simp only [if_neg hz]
      omega

theorem killer_theorem_A {w W k b : ℕ} (hw : 0 < w) (x y : F)
    (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k)
    {f : BiPoly F} (hf : f = (∑ e : KerDIdx w W 3, cC (c e) * kerDBasisPoly e.1).coeff 3)
    (hd : f.natDegree = 2*b) (hb : b < k) :
    X - C x ∣ f.leadingCoeff := by
  have hm : 1 ≤ leadingMultiplicity b k := by
    unfold leadingMultiplicity
    apply le_min
    · rw [if_pos hb]
      exact (by decide : 1 ≤ 2).trans (by simpa using Nat.mul_le_mul_left 2 (le_max_left 1 (k-1-b)))
    · omega
  exact (show X - C x ∣ (X - C x)^leadingMultiplicity b k by simpa only [pow_one] using pow_dvd_pow (X - C x) hm).trans
    (leadingCoeff_pow_dvd hw x y c hv hf hd)

end ProximityPrize.SubmissionBinaryLower.B6410KerD3Orders
end UnitOfKerD3Orders6410

-- Source unit CubicMiss45.lean
section UnitOfCubicMiss45
namespace ProximityPrize.SubmissionBinaryLower.B6410KerD3Orders
open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {F : Type*} [Field F] [CharP F 2]

/-- At order greater than half the leading slope's degree, the entire
specialized leading slope is zero on this fibre, including at a missed value. -/
theorem cubicMiss45 {w W k b : ℕ} (hw : 0 < w) (x y v : F)
    (c : KerDIdx w W 3 → F)
    (hv : twOrdGE (∑ e : KerDIdx w W 3, locC (c e) * kerDLocalPoly x y e.1) k)
    {f : BiPoly F} (hf : f = (∑ e : KerDIdx w W 3, cC (c e) * kerDBasisPoly e.1).coeff 3)
    (hd : f.natDegree = 2*b) :
    biMultGE x v f (if b < k then 1 else 0) := by
  classical
  by_cases hk : b < k
  · rw [if_pos hk]
    have hn : (shiftBi x y f).natDegree ≤ 2*b := by
      unfold shiftBi
      rw [natDegree_comp,add_comm (C (C y)),natDegree_X_add_C,mul_one,←hd]
      exact natDegree_map_le
    have van : (shiftBi x y f).map (evalRingHom (0 : F)) = 0 := by
      ext j
      rw [coeff_map,coeff_zero,coe_evalRingHom,← coeff_zero_eq_eval_zero]
      by_cases hj : 2*b < j
      · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj),coeff_zero]
      rw [hf,shift_coeff_three hw]
      split_ifs
      · rfl
      · apply (kerD3_local_ords hw x y c hv).1
        simp
        omega
      · omega
    have shift : shiftBi x v f = (shiftBi x y f).comp (C (C (v-y)) + X) := by
      unfold shiftBi
      rw [comp_assoc,add_comp,C_comp,X_comp]
      congr 1
      simp only [map_sub]
      ring
    intro i j h
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    have v0 : (shiftBi x v f).map (evalRingHom (0 : F)) = 0 := by
      rw [shift,map_comp,van,zero_comp]
    have h0 := congrArg (fun p : F[X] => p.coeff 0) v0
    simpa only [coeff_map,coe_evalRingHom,← coeff_zero_eq_eval_zero,coeff_zero] using h0
  · rw [if_neg hk]
    intro i j h
    omega
end ProximityPrize.SubmissionBinaryLower.B6410KerD3Orders
end UnitOfCubicMiss45
