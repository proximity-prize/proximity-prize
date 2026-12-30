import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.FourthCuts62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open scoped BigOperators Classical
noncomputable section

section RectAndAxis61
variable {F : Type} [Field F] {S : Source F} {P D : ℕ} {h l p : F[X]}

private theorem uCdO {m : ℕ} (hn : h ≠ 0) (v : Fin (m + 1) → F[X])
    (cap : ∀ i, (v i).natDegree < h.natDegree) (z : (∑ i, h ^ i.val * v i) = 0) :
    ∀ i, v i = 0 := by
  intro i
  by_contra hi
  have ne : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, mx⟩ := Finset.exists_max_image _ (fun t => t.val) ne
  have nz : v j ≠ 0 := (Finset.mem_filter.mp hj).2
  have dn := natDegree_mul (pow_ne_zero j.val hn) nz
  rw [natDegree_pow] at dn
  have e := congrArg (fun q : F[X] => q.coeff (h ^ j.val * v j).natDegree) z
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single j] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) nz)) (by
      rwa [coeff_natDegree] at e)
  · intro k _ kj
    by_cases zk : v k = 0
    · rw [zk, mul_zero, coeff_zero]
    have le := mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, zk⟩)
    have lt : k.val + 1 ≤ j.val := by have ne' : k.val ≠ j.val := fun t => kj (Fin.ext t); omega
    have t := Nat.mul_le_mul_right h.natDegree lt
    rw [add_mul, one_mul] at t
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow, dn]
    have := cap k
    omega
  · simp

theorem Frame.u4e (f : Frame S P D h l p) (hd : h.natDegree = D) (_hp : 0 < D) (c : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c) :
    Packed S 1 0 c (1 : F[X]) ∧ Packed S 1 0 c h := by
  have e0 : Packed S 1 0 c (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c h := by
    refine ⟨here S.e * C h - here p, ?_, ?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc
      apply max_le_max _ (here_deg p)
      exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
    intro R _ _ σ x y nil hJ hU he
    rw [f.ej, eval₂_add, eval₂_mul] at hJ
    simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
    change S.e.eval₂ σ x * (h.eval₂ σ (x + y)) = _
    rw [f.high R σ x y]
    linear_combination hJ
  exact ⟨e0, e1⟩

theorem Frame.uDGl (f : Frame S P D h l p) (hd : h.natDegree = D)
    (m n k c r M : ℕ) (cc : max S.e.natDegree p.natDegree ≤ c)
    (dk : k < D) (du : m * D + k < S.U.natDegree)
    (pos : 0 < r) (low : r ≤ P) (high : m * D + n * S.U.natDegree + k < (M + 1) * r)
    (count : (m * c + k + 1) * r < (m + 1) * (n + 1) * (k + 1)) : Cut S M := by
  have hn : h ≠ 0 := by intro z; rw [z, natDegree_zero] at hd; omega
  obtain ⟨e0, e1⟩ := f.u4e hd (by omega) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let v := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin (m + 1) × Fin (k + 1)) : F[X] :=
    h ^ z.2.1.val * Polynomial.X ^ z.2.2.val * S.U ^ z.1.val * v ^ (n - z.1.val)
  have pk (z) : Packed S m (n * S.ℓ) (m * c + k) (B z) := by
    have p1 : Packed S m 0 (m * c) (h ^ z.2.1.val) := by
      have q := (e0.pow (m - z.2.1.val)).mul (e1.pow z.2.1.val)
      have hz : z.2.1.val ≤ m := by omega
      simp only [one_pow, one_mul, mul_one, mul_zero, zero_add] at q
      rw [← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S m 0 (m * c + k) (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by omega)
    have u := (p2.mul (pu.pow z.1.val)).mul (pv.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at u
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at u
    exact u
  have top (z) : (B z).natDegree ≤ m * D + n * S.U.natDegree + k := by
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    have d1 : (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val).natDegree ≤ m * D + k := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, hd, natDegree_X_pow]
      exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
    have d2 : (S.U ^ z.1.val).natDegree + (v ^ (n - z.1.val)).natDegree ≤ n * S.U.natDegree := by
      rw [natDegree_pow, natDegree_pow]
      apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
    omega
  have inj (w : Fin (n + 1) × Fin (m + 1) × Fin (k + 1) → F) (ne : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    let rrow (j : Fin (n + 1)) (i : Fin (m + 1)) : F[X] := row (fun t => w (j, i, t))
    let W (j : Fin (n + 1)) : F[X] := ∑ i : Fin (m + 1), h ^ i.val * rrow j i
    have dW (j) : (W j).natDegree < S.U.natDegree := by
      apply lt_of_le_of_lt _ du
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      rw [natDegree_pow, hd]
      exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (row_deg _)
    have pass (j) (hdv : S.U ∣ W j) : W j = 0 := by
      by_contra hnz
      exact (not_le_of_gt (dW j)) (natDegree_le_of_dvd hdv hnz)
    intro zero
    have rev : (∑ j : Fin (n + 1), W (Fin.rev j) * v ^ j.val * S.U ^ (n - j.val)) =
        ∑ j : Fin (n + 1), W j * S.U ^ j.val * v ^ (n - j.val) := by
      rw [← Equiv.sum_comp (Fin.revPerm)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.add_sub_add_right]
      have hj : j.val ≤ n := by omega
      rw [Nat.sub_sub_self hj]
      ring
    have eq0 : (∑ j : Fin (n + 1), W j * S.U ^ j.val * v ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      unfold W
      rw [Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      unfold rrow row
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold B
      ring
    rw [← rev] at eq0
    have zrev := uk4.layers f.un f.redU n (fun j => W (Fin.rev j))
      (fun j => pass (Fin.rev j)) eq0
    have zW : ∀ j, W j = 0 := fun j => by simpa [Fin.rev_rev] using zrev (Fin.rev j)
    apply ne
    funext ⟨j, i, t⟩
    have zi := uCdO hn (rrow j) (fun a => (row_deg _).trans_lt (by rwa [hd])) (zW j) i
    exact row_zero _ zi t
  have nc : (m * c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin (m + 1) × Fin (k + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := count
    nlinarith
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B m (n * S.ℓ) (m * c + k) r _ pk top inj
    (by rwa [f.len]) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

end RectAndAxis61

namespace uADQ
variable {F : Type} [Field F]

def base61 : List BF64 :=
  [elt 90132330843689587, elt 10350846048616532803, elt 6408802207450598605,
   elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197,
   elt 6610380169721169096, elt 7445710693482303179]

def top61 : List BF64 :=
  [elt 9365273550423700524, elt 12196315139988160447, elt 4351768033929145628,
   elt 13314419174675038603, elt 17020920402517488704, 1]

theorem uAmN [CharP F 2] (η : BF64 →+* F) :
    linear η high6 = linear η base61 + (linear η top61) ^ 256 := by
  have h : high6 = plus base61 (shift 8 top61) := by decide +kernel
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ujc, h]
  unfold linear
  rw [lplus]

section BitHelpers
variable [CharP F 2]

private def LinSup (lo hi : ℕ) (f : F[X]) : Prop :=
  ∀ n : ℕ, f.coeff n ≠ 0 → ∃ k : ℕ, lo ≤ k ∧ k ≤ hi ∧ n = 2 ^ k

private theorem factor {p q : F[X]} {m : ℕ} (h : (p * q).coeff m ≠ 0) :
    ∃ i j : ℕ, i + j = m ∧ p.coeff i ≠ 0 ∧ q.coeff j ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i, j⟩, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, j, Finset.mem_antidiagonal.mp mem, left_ne_zero_of_mul ne, right_ne_zero_of_mul ne⟩

private theorem uA3H (η : BF64 →+* F) (xs : List BF64) :
    (linear η xs).coeff 0 = 0 := by
  have ev0 : ∀ (ys : List BF64) (q : F[X]), q.coeff 0 = 0 →
      (ucw.leval (C.comp η) ys q).coeff 0 = 0 := by
    intro ys
    induction ys with
    | nil => intro q _; simp [ucw.leval]
    | cons a as iha =>
      intro q hq
      rw [ucw.leval, coeff_add, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [RingHom.comp_apply, coeff_C_zero, hq, mul_zero, zero_add]
      exact iha (q ^ 2) (by rw [_root_.sq, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hq, mul_zero])
  exact ev0 xs Polynomial.X (by simp)

private theorem u7f (η : BF64 →+* F) (xs : List BF64) (hi : ℕ) (hl : xs.length ≤ hi + 1) :
    LinSup 0 hi (linear η xs) := by
  intro n hn
  have hdeg : n ≤ 2 ^ hi := (le_natDegree_of_ne_zero hn).trans (ujC η xs hi hl)
  have hpos : 0 < n := by
    by_contra! h0
    have hz : n = 0 := by omega
    subst hz
    exact hn (uA3H η xs)
  obtain ⟨k, hk⟩ := ueW η xs n hpos hn
  have hle : k ≤ hi := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hk ▸ hdeg)
  exact ⟨k, Nat.zero_le k, hle, hk⟩

private theorem linSup_sq {lo hi : ℕ} {f : F[X]} (hf : LinSup lo hi f) :
    LinSup (lo + 1) (hi + 1) (f ^ 2) := by
  intro n hn
  obtain ⟨j, hj, hc⟩ := uiL f 1 n (by simpa using hn)
  obtain ⟨k, hlo, hhi, rfl⟩ := hf j hc
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [pow_succ', Nat.mul_comm]
  simpa using hj

private theorem uAhz {lo hi : ℕ} {f : F[X]} (hf : LinSup lo hi f) :
    LinSup (lo + 2) (hi + 2) (f ^ 4) := by
  have h := linSup_sq (linSup_sq hf)
  rwa [← pow_mul] at h

private theorem uC8a (u : F[X]) (q : ℕ) :
    (u ^ 256).coeff (256 * q) = u.coeff q ^ 256 := by
  have eq : u = ∑ n ∈ u.support, monomial n (u.coeff n) := u.sum_monomial_eq.symm
  conv_lhs => rw [eq]
  rw [show (256 : ℕ) = 2 ^ 8 by decide, sum_pow_char_pow, finsetSum_coeff]
  by_cases hq : q ∈ u.support
  · rw [Finset.sum_eq_single q]
    · simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_pos (Nat.mul_comm q (2 ^ 8))]
    · intro b _ hbq
      simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg (show b * 2 ^ 8 ≠ 2 ^ 8 * q by omega)]
    · intro h; exact absurd hq h
  · rw [Finset.sum_eq_zero]
    · have hz : u.coeff q = 0 := notMem_support_iff.mp hq
      rw [hz, zero_pow (by decide : (2 : ℕ) ^ 8 ≠ 0)]
    · intro b hb
      have hbq : b ≠ q := fun h => hq (h ▸ hb)
      simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg (show b * 2 ^ 8 ≠ 2 ^ 8 * q by omega)]

private theorem uC8b {u v : F[X]} {n : ℕ}
    (hn : (u ^ 256 * v).coeff n ≠ 0) :
    ∃ k j : ℕ, 256 * k + j = n ∧ u.coeff k ≠ 0 ∧ v.coeff j ≠ 0 := by
  obtain ⟨a, j, e, ha, hj⟩ := factor hn
  obtain ⟨k, hk, huk⟩ := uiL u 8 a (by simpa using ha)
  exact ⟨k, j, by norm_num at hk; omega, huk, hj⟩

private theorem uwf {u v P : F[X]} {q r s D : ℕ}
    (dv : v.natDegree ≤ D) (hs : s ≤ D) (hr : r + s < 256)
    (clean : ∀ e d : ℕ, d ≤ D → P.coeff e ≠ 0 → (e + d) % 256 = r + s → e = r ∧ d = s) :
    (u ^ 256 * v * P).coeff (256 * q + (r + s)) = u.coeff q ^ 256 * v.coeff s * P.coeff r := by
  rw [mul_assoc, coeff_mul]
  rw [Finset.sum_eq_single (256 * q, r + s)]
  · rw [uC8a, coeff_mul, Finset.sum_eq_single (s, r)]
    · ring
    · rintro ⟨d, e⟩ mem ne
      have hde : d + e = r + s := Finset.mem_antidiagonal.mp mem
      by_cases hvd : v.coeff d = 0
      · rw [hvd, zero_mul]
      by_cases hpe : P.coeff e = 0
      · rw [hpe, mul_zero]
      have hd : d ≤ D := (le_natDegree_of_ne_zero hvd).trans dv
      obtain ⟨rfl, rfl⟩ := clean e d hd hpe (by rw [add_comm, hde, Nat.mod_eq_of_lt hr])
      exact absurd rfl ne
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_comm s r)) h
  · rintro ⟨a, b⟩ mem ne
    have hab : a + b = 256 * q + (r + s) := Finset.mem_antidiagonal.mp mem
    by_cases ha : (u ^ 256).coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : (v * P).coeff b = 0
    · rw [hb, mul_zero]
    obtain ⟨m, hm, _⟩ := uiL u 8 a (by simpa using ha)
    obtain ⟨d, e, hde, hvd, hpe⟩ := factor hb
    have hd : d ≤ D := (le_natDegree_of_ne_zero hvd).trans dv
    have hmod : (e + d) % 256 = r + s := by
      have ha' : a = 256 * m := by norm_num at hm; omega
      have : b % 256 = (r + s) % 256 := by omega
      rw [Nat.mod_eq_of_lt hr] at this
      rwa [add_comm, hde]
    obtain ⟨her, hds⟩ := clean e d hd hpe hmod
    have hbr : b = r + s := by omega
    have haq : a = 256 * q := by omega
    exact absurd (Prod.ext haq hbr) ne
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 256 * q + (r + s) = 256 * q + (r + s))) h

private theorem uAD9 {u v P : F[X]} {q r s D : ℕ}
    (dv : v.natDegree ≤ D) (hr : r + s < 256)
    (miss : ∀ e d : ℕ, d ≤ D → P.coeff e ≠ 0 → (e + d) % 256 ≠ r + s) :
    (u ^ 256 * v * P).coeff (256 * q + (r + s)) = 0 := by
  rw [mul_assoc]
  by_contra hnz
  obtain ⟨k, b, e, _, hb⟩ := uC8b hnz
  obtain ⟨d, ep, hde, hvd, hpe⟩ := factor hb
  have hd : d ≤ D := (le_natDegree_of_ne_zero hvd).trans dv
  have hmod : (ep + d) % 256 = r + s := by
    have : b % 256 = (r + s) % 256 := by omega
    rw [Nat.mod_eq_of_lt hr] at this
    rwa [add_comm, hde]
  exact miss ep d hd hpe hmod

private theorem uxx {u v : F[X]} {q r s D : ℕ}
    (dv : v.natDegree ≤ D) (hr : r + s < 256) (hlo : D < r + s) :
    (u ^ 256 * v).coeff (256 * q + (r + s)) = 0 := by
  have h := uAD9 (u := u) (v := v) (P := 1) (q := q) (r := r) (s := s)
    (D := D) dv hr (by
      intro e d hd h1
      have he : e = 0 := by
        by_contra hne
        exact h1 (by simp [coeff_one, hne])
      subst he; omega)
  simpa using h

-- Exact evaluation of linearized powers at 2^k
private def cAt (xs : List BF64) (sh : ℕ) (k : ℕ) : BF64 :=
  if k < sh then 0 else FastBF64.fastPow2 (atIndex xs (k - sh)) sh

private theorem uyz (η : BF64 →+* F) (xs : List BF64) (sh k : ℕ) :
    ((linear η xs) ^ (2 ^ sh)).coeff (2 ^ k) = η (cAt xs sh k) := by
  let p := linear η xs
  have eq : p = ∑ n ∈ p.support, monomial n (p.coeff n) := p.sum_monomial_eq.symm
  change (p ^ (2 ^ sh)).coeff (2 ^ k) = _
  conv_lhs => rw [eq]
  rw [sum_pow_char_pow, finsetSum_coeff]
  unfold cAt
  by_cases h : k < sh
  · rw [if_pos h, map_zero]
    apply Finset.sum_eq_zero
    intro n hn
    have hpos : 0 < n := by
      by_contra! h0
      have hz : n = 0 := by omega
      subst hz
      exact (mem_support_iff.mp hn) (uA3H η xs)
    have hlt : 2 ^ k < 2 ^ sh := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    have hge : 2 ^ sh ≤ n * 2 ^ sh := Nat.le_mul_of_pos_left _ hpos
    simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg (show n * 2 ^ sh ≠ 2 ^ k by omega)]
  · rw [if_neg h, FastBF64.fastPow2_eq, map_pow]
    have hpow : 2 ^ (k - sh) * 2 ^ sh = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    by_cases hmem : 2 ^ (k - sh) ∈ p.support
    · rw [Finset.sum_eq_single (2 ^ (k - sh))]
      · simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_pos hpow, p, uek]
      · intro b _ hb
        have hne : b * 2 ^ sh ≠ 2 ^ k := fun heq =>
          hb (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ sh) (heq.trans hpow.symm))
        simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg hne]
      · intro h'; exact absurd hmem h'
    · rw [Finset.sum_eq_zero]
      · have hz : p.coeff (2 ^ (k - sh)) = 0 := notMem_support_iff.mp hmem
        simp only [p, uek] at hz
        rw [hz, zero_pow (by positivity)]
      · intro b hb
        have hne : b * 2 ^ sh ≠ 2 ^ k := fun heq =>
          hmem ((Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ sh) (heq.trans hpow.symm)) ▸ hb)
        simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg hne]

private theorem uDAB {p q r : F[X]} {lo1 hi1 lo2 hi2 lo3 hi3 : ℕ}
    (hp : LinSup lo1 hi1 p) (hq : LinSup lo2 hi2 q) (hr : LinSup lo3 hi3 r)
    {a b c : ℕ} (ha : a < b) (hb : b < c) :
    (p * q * r).coeff (2 ^ a + 2 ^ b + 2 ^ c) =
      (p.coeff (2 ^ a) * q.coeff (2 ^ b) + p.coeff (2 ^ b) * q.coeff (2 ^ a)) * r.coeff (2 ^ c) +
      (p.coeff (2 ^ a) * q.coeff (2 ^ c) + p.coeff (2 ^ c) * q.coeff (2 ^ a)) * r.coeff (2 ^ b) +
      (p.coeff (2 ^ b) * q.coeff (2 ^ c) + p.coeff (2 ^ c) * q.coeff (2 ^ b)) * r.coeff (2 ^ a) := by
  have pair_uniq : ∀ x y u v : ℕ, x < y → 2 ^ u + 2 ^ v = 2 ^ x + 2 ^ y →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro x y u v hxy huv
    have hm : max u v = y := by
      have hge : y ≤ max u v := by
        by_contra! hlt
        have hu : 2 ^ u ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hv : 2 ^ v ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ y = 2 * 2 ^ (y - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ y), pow_succ']
        have : 0 < 2 ^ x := by positivity
        omega
      have hle : max u v ≤ y := by
        by_contra! hgt
        have hbig : 2 ^ (y + 1) ≤ 2 ^ max u v := Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : 2 ^ max u v ≤ 2 ^ u + 2 ^ v := by
          rcases le_total u v with h | h <;> simp [max_eq_left, max_eq_right, h]
        have hx' : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by decide) hxy
        have : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [pow_succ']
        omega
      omega
    rcases le_total u v with h | h
    · rw [max_eq_right h] at hm; subst hm
      have h2u : 2 ^ u = 2 ^ x := by omega
      exact .inl ⟨Nat.pow_right_injective (by decide : 1 < 2) h2u, rfl⟩
    · rw [max_eq_left h] at hm; subst hm
      have h2v : 2 ^ v = 2 ^ x := by omega
      exact .inr ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) h2v⟩
  have pow_uniq : ∀ i j k : ℕ, 2 ^ i + 2 ^ j + 2 ^ k = 2 ^ a + 2 ^ b + 2 ^ c →
      (i = a ∧ j = b ∧ k = c) ∨ (i = b ∧ j = a ∧ k = c) ∨
      (i = a ∧ j = c ∧ k = b) ∨ (i = c ∧ j = a ∧ k = b) ∨
      (i = b ∧ j = c ∧ k = a) ∨ (i = c ∧ j = b ∧ k = a) := by
    intro i j k heq
    have hmax : max i (max j k) = c := by
      have lt2 (x : ℕ) (hx : x < c) : 2 ^ x ≤ 2 ^ (c - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hge : c ≤ max i (max j k) := by
        by_contra! hlt
        have hi1 : i ≤ c - 1 := by omega
        have hj1 : j ≤ c - 1 := by omega
        have hk1 : k ≤ c - 1 := by omega
        have hc : 2 ^ c = 2 * 2 ^ (c - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ c), pow_succ']
        have hcm1 : 2 ^ (c - 1) = 2 * 2 ^ (c - 2) := by
          conv_lhs => rw [show c - 1 = (c - 2) + 1 by omega, pow_succ']
        have noPowEq : ∀ x : ℕ, 2 ^ x ≠ 2 ^ a + 2 ^ b := by
          intro x hx
          have h2a : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) ha
          have hxb : b < x := by
            by_contra! hle
            have : 2 ^ x ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hle
            have : 0 < 2 ^ a := by positivity
            omega
          have : 2 ^ (b + 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
          omega
        by_cases h1 : i = c - 1 ∧ j = c - 1
        · rw [h1.1, h1.2] at heq; exact noPowEq k (by omega)
        by_cases h2 : i = c - 1 ∧ k = c - 1
        · rw [h2.1, h2.2] at heq; exact noPowEq j (by omega)
        by_cases h3 : j = c - 1 ∧ k = c - 1
        · rw [h3.1, h3.2] at heq; exact noPowEq i (by omega)
        -- At most one of i, j, k equals c - 1; the other two are ≤ c - 2
        have hbound : 2 ^ i + 2 ^ j + 2 ^ k ≤ 2 ^ c := by
          have bnd (u v w : ℕ) (hu : u ≤ c - 1) (hv : v ≤ c - 2) (hw : w ≤ c - 2) :
              2 ^ u + 2 ^ v + 2 ^ w ≤ 2 ^ c := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hu
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
            linarith only [hc, hcm1, ‹2 ^ u ≤ 2 ^ (c - 1)›, ‹2 ^ v ≤ 2 ^ (c - 2)›, ‹2 ^ w ≤ 2 ^ (c - 2)›]
          by_cases hic : i = c - 1
          · exact bnd i j k hi1 (by omega) (by omega)
          by_cases hjc : j = c - 1
          · have := bnd j i k hj1 (by omega) (by omega); omega
          · have := bnd k i j hk1 (by omega) (by omega); omega
        have ha_pos : 0 < 2 ^ a := by positivity
        have hb_pos : 0 < 2 ^ b := by positivity
        linarith only [heq, hbound, ha_pos, hb_pos]
      have hle : max i (max j k) ≤ c := by
        by_contra! hgt
        have hbig : 2 ^ (c + 1) ≤ 2 ^ max i (max j k) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hle3 : 2 ^ max i (max j k) ≤ 2 ^ i + 2 ^ j + 2 ^ k := by
          rcases le_total i (max j k) with h1 | h1
          · rw [max_eq_right h1]
            rcases le_total j k with h2 | h2
            · rw [max_eq_right h2]; exact Nat.le_add_left _ _
            · rw [max_eq_left h2]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          · rw [max_eq_left h1]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have ha' : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) ha
        have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ']
        have hba : 2 ^ a + 2 ^ b < 2 ^ c := by
          have : 2 ^ b ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ c = 2 * 2 ^ (c - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ c), pow_succ']
          omega
        omega
      omega
    by_cases hk : k = c
    · subst hk
      rcases pair_uniq a b i j ha (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    by_cases hj : j = c
    · subst hj
      rcases pair_uniq a b i k ha (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hi : i = c := by omega
    subst hi
    rcases pair_uniq a b j k ha (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let S : Finset (ℕ × ℕ) := {(2 ^ a + 2 ^ b, 2 ^ c), (2 ^ a + 2 ^ c, 2 ^ b), (2 ^ b + 2 ^ c, 2 ^ a)}
  have sub : S ⊆ Finset.antidiagonal (2 ^ a + 2 ^ b + 2 ^ c) := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
  have pair2 (x y : ℕ) (hxy : x < y) :
      (p * q).coeff (2 ^ x + 2 ^ y) = p.coeff (2 ^ x) * q.coeff (2 ^ y) + p.coeff (2 ^ y) * q.coeff (2 ^ x) := by
    let T : Finset (ℕ × ℕ) := {(2 ^ x, 2 ^ y), (2 ^ y, 2 ^ x)}
    have subT : T ⊆ Finset.antidiagonal (2 ^ x + 2 ^ y) := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
    rw [coeff_mul, ← Finset.sum_subset subT]
    · have hne : (2 : ℕ) ^ x ≠ 2 ^ y := (Nat.pow_lt_pow_right (by decide) hxy).ne
      simp [T, hne]
    · rintro ⟨u, v⟩ mem out
      have huv : u + v = 2 ^ x + 2 ^ y := Finset.mem_antidiagonal.mp mem
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at out
      by_contra nz
      obtain ⟨i, _, _, rfl⟩ := hp u (left_ne_zero_of_mul nz)
      obtain ⟨j, _, _, rfl⟩ := hq v (right_ne_zero_of_mul nz)
      rcases pair_uniq x y i j hxy huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact out (.inl ⟨rfl, rfl⟩)
      · exact out (.inr ⟨rfl, rfl⟩)
  rw [coeff_mul, ← Finset.sum_subset sub]
  · have h12 : (2 : ℕ) ^ a + 2 ^ b ≠ 2 ^ a + 2 ^ c := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hb; omega
    have h13 : (2 : ℕ) ^ a + 2 ^ b ≠ 2 ^ b + 2 ^ c := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (ha.trans hb); omega
    have h23 : (2 : ℕ) ^ a + 2 ^ c ≠ 2 ^ b + 2 ^ c := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) ha; omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      h12, h13, h23, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [pair2 a b ha, pair2 a c (ha.trans hb), pair2 b c hb]
    ring
  · rintro ⟨u, v⟩ mem out
    have huv : u + v = 2 ^ a + 2 ^ b + 2 ^ c := Finset.mem_antidiagonal.mp mem
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at out
    by_contra nz
    obtain ⟨x, y, hxy, hx, hy⟩ := factor (left_ne_zero_of_mul nz)
    obtain ⟨i, _, _, rfl⟩ := hp x hx
    obtain ⟨j, _, _, rfl⟩ := hq y hy
    obtain ⟨k, _, _, rfl⟩ := hr v (right_ne_zero_of_mul nz)
    have hsum : 2 ^ i + 2 ^ j + 2 ^ k = 2 ^ a + 2 ^ b + 2 ^ c := by omega
    rcases pow_uniq i j k hsum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact out (.inl ⟨by omega, rfl⟩)
    · exact out (.inl ⟨by omega, rfl⟩)
    · exact out (.inr (.inl ⟨by omega, rfl⟩))
    · exact out (.inr (.inl ⟨by omega, rfl⟩))
    · exact out (.inr (.inr ⟨by omega, rfl⟩))
    · exact out (.inr (.inr ⟨by omega, rfl⟩))

private def m3 (xs1 : List BF64) (sh1 : ℕ) (xs2 : List BF64) (sh2 : ℕ)
    (xs3 : List BF64) (sh3 : ℕ) (a b c : ℕ) : BF64 :=
  FastBF64.fastMul (FastBF64.fastMul (cAt xs1 sh1 a) (cAt xs2 sh2 b) + FastBF64.fastMul (cAt xs1 sh1 b) (cAt xs2 sh2 a)) (cAt xs3 sh3 c) +
  FastBF64.fastMul (FastBF64.fastMul (cAt xs1 sh1 a) (cAt xs2 sh2 c) + FastBF64.fastMul (cAt xs1 sh1 c) (cAt xs2 sh2 a)) (cAt xs3 sh3 b) +
  FastBF64.fastMul (FastBF64.fastMul (cAt xs1 sh1 b) (cAt xs2 sh2 c) + FastBF64.fastMul (cAt xs1 sh1 c) (cAt xs2 sh2 b)) (cAt xs3 sh3 a)

private theorem uABe (η : BF64 →+* F)
    (xs1 : List BF64) (sh1 hi1 : ℕ) (hl1 : xs1.length ≤ hi1 + 1)
    (xs2 : List BF64) (sh2 hi2 : ℕ) (hl2 : xs2.length ≤ hi2 + 1)
    (xs3 : List BF64) (sh3 hi3 : ℕ) (hl3 : xs3.length ≤ hi3 + 1)
    (hsh1 : sh1 ≤ 2) (hsh2 : sh2 ≤ 2) (hsh3 : sh3 ≤ 2)
    {a b c : ℕ} (ha : a < b) (hb : b < c) :
    ((linear η xs1) ^ (2 ^ sh1) * (linear η xs2) ^ (2 ^ sh2) * (linear η xs3) ^ (2 ^ sh3)).coeff
      (2 ^ a + 2 ^ b + 2 ^ c) = η (m3 xs1 sh1 xs2 sh2 xs3 sh3 a b c) := by
  have supPow (xs : List BF64) (sh hi : ℕ) (hl : xs.length ≤ hi + 1) (hsh : sh ≤ 2) :
      LinSup sh (hi + sh) ((linear η xs) ^ (2 ^ sh)) := by
    have base := u7f η xs hi hl
    interval_cases sh
    · simpa using base
    · simpa using linSup_sq base
    · simpa using uAhz base
  rw [uDAB (supPow xs1 sh1 hi1 hl1 hsh1) (supPow xs2 sh2 hi2 hl2 hsh2)
    (supPow xs3 sh3 hi3 hl3 hsh3) ha hb]
  simp only [uyz, m3, FastBF64.fastMul_eq, map_add, map_mul]

private def row5 (a b c : ℕ) : List BF64 :=
  [m3 low6 0 base61 1 top61 2 a b c,
   m3 low6 0 base61 1 top61 1 a b c,
   m3 low6 0 base61 0 top61 2 a b c,
   m3 low6 0 base61 0 top61 1 a b c,
   m3 low6 0 top61 0 top61 1 a b c]

private def mat5 : List (List BF64) :=
  [row5 5 6 7, row5 4 6 7, row5 4 5 7, row5 3 6 7, row5 3 5 7]

private def mat5Val : List (List BF64) :=
  [[elt 17981327709310801675, elt 10860746975255001683, elt 2467365657768250588, elt 14245394665647951996, elt 2627256842609167987],
   [elt 8569781839716332905, elt 1923338351089063684, elt 10296696799321740836, elt 16101398541510223878, elt 6786915853112576317],
   [elt 52993721671861217, elt 5490524166086057814, elt 17998204396763348914, elt 16643023753330029467, elt 10553930090156689874],
   [elt 1582620185576901168, elt 1635579004745799451, elt 3180911736771265093, elt 6848429881245020608, elt 6273752858810063653],
   [elt 10648086750315822701, elt 17183855332270087462, elt 13408673982000296204, elt 13076122765716379177, elt 15084765336755889196]]

private theorem mat5_eq : mat5 = mat5Val := by decide +kernel

private def uA0F : List BF64 :=
  [elt 2766782908488194472, elt 4996257441767376419, elt 1497832288131543609, elt 10210815654308734616, elt 3132232426705442836]
private def uA0G : List BF64 :=
  [elt 5844952066999373899, elt 2639307455967139970, elt 4118573422198086002, elt 12845074370936924841, elt 15693949636383653629]
private def uA0H : List BF64 :=
  [elt 4838483714056839030, elt 1902061068131175622, elt 5347996088619925015, elt 8430610341997764968, elt 3508821424207969727]

private def vecMat5ColM (M : List (List BF64)) (v : List BF64) (j : ℕ) : BF64 :=
  FastBF64.fastMul (atIndex v 0) (atIndex (M.getD 0 []) j) +
  FastBF64.fastMul (atIndex v 1) (atIndex (M.getD 1 []) j) +
  FastBF64.fastMul (atIndex v 2) (atIndex (M.getD 2 []) j) +
  FastBF64.fastMul (atIndex v 3) (atIndex (M.getD 3 []) j) +
  FastBF64.fastMul (atIndex v 4) (atIndex (M.getD 4 []) j)

private theorem map_vecMat5ColM (η : BF64 →+* F) (M : List (List BF64)) (v : List BF64) (j : ℕ) :
    ∑ i : Fin 5, η (atIndex v i.val) * η (atIndex (M.getD i.val []) j) =
      η (vecMat5ColM M v j) := by
  simp only [vecMat5ColM, Fin.sum_univ_five, FastBF64.fastMul_eq, map_add, map_mul]
  rfl

private def uACe (v : List BF64) : List BF64 :=
  [vecMat5ColM mat5Val v 0, vecMat5ColM mat5Val v 1, vecMat5ColM mat5Val v 2, vecMat5ColM mat5Val v 3, vecMat5ColM mat5Val v 4]

private theorem uBYq : uACe uA0F = [1, 0, 0, 0, 0] := by decide +kernel
private theorem uBYr : uACe uA0G = [0, 0, 0, 1, 0] := by decide +kernel
private theorem uBYs : uACe uA0H = [0, 0, 0, 0, 1] := by decide +kernel

private theorem solve5 (η : BF64 →+* F) (x0 x1 x2 x3 x4 : F)
    (h : ∀ i : Fin 5,
      x0 * η (atIndex (mat5.getD i.val []) 0) +
      x1 * η (atIndex (mat5.getD i.val []) 1) +
      x2 * η (atIndex (mat5.getD i.val []) 2) +
      x3 * η (atIndex (mat5.getD i.val []) 3) +
      x4 * η (atIndex (mat5.getD i.val []) 4) = 0) :
    x0 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  rw [mat5_eq] at h
  have combine (v : List BF64) (b0 b1 b2 b3 b4 : BF64)
      (hc : uACe v = [b0, b1, b2, b3, b4]) :
      x0 * η b0 + x1 * η b1 + x2 * η b2 + x3 * η b3 + x4 * η b4 = 0 := by
    have comb : ∑ i : Fin 5, η (atIndex v i.val) *
        (x0 * η (atIndex (mat5Val.getD i.val []) 0) +
         x1 * η (atIndex (mat5Val.getD i.val []) 1) +
         x2 * η (atIndex (mat5Val.getD i.val []) 2) +
         x3 * η (atIndex (mat5Val.getD i.val []) 3) +
         x4 * η (atIndex (mat5Val.getD i.val []) 4)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i, mul_zero]
    simp only [uACe, List.cons.injEq, and_true] at hc
    have c0 := (map_vecMat5ColM η mat5Val v 0).trans (congrArg η hc.1)
    have c1 := (map_vecMat5ColM η mat5Val v 1).trans (congrArg η hc.2.1)
    have c2 := (map_vecMat5ColM η mat5Val v 2).trans (congrArg η hc.2.2.1)
    have c3 := (map_vecMat5ColM η mat5Val v 3).trans (congrArg η hc.2.2.2.1)
    have c4 := (map_vecMat5ColM η mat5Val v 4).trans (congrArg η hc.2.2.2.2)
    rw [← c0, ← c1, ← c2, ← c3, ← c4]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ comb
    apply Finset.sum_congr rfl
    intro i _
    change x0 * (η (atIndex v i.val) * η (atIndex (mat5Val.getD i.val []) 0)) +
      x1 * (η (atIndex v i.val) * η (atIndex (mat5Val.getD i.val []) 1)) +
      x2 * (η (atIndex v i.val) * η (atIndex (mat5Val.getD i.val []) 2)) +
      x3 * (η (atIndex v i.val) * η (atIndex (mat5Val.getD i.val []) 3)) +
      x4 * (η (atIndex v i.val) * η (atIndex (mat5Val.getD i.val []) 4)) = _
    ring
  refine ⟨?_, ?_, ?_⟩
  · have := combine uA0F 1 0 0 0 0 uBYq; simpa using this
  · have := combine uA0G 0 0 0 1 0 uBYr; simpa using this
  · have := combine uA0H 0 0 0 0 1 uBYs; simpa using this

-- Decidable collision-freedom checkers for general case (r in {224, 208, 176, 200, 168})
private def rs5 : Fin 5 → ℕ
  | 0 => 224 | 1 => 208 | 2 => 176 | 3 => 200 | 4 => 168

private theorem uAic :
    ∀ i : Fin 9, 2 ^ i.val = 256 ∨ 2 ^ i.val = 128 ∨ 2 ^ i.val = 64 ∨ (1 ≤ 2 ^ i.val ∧ 2 ^ i.val ≤ 32) := by decide

private theorem uA9N :
    ∀ i : Fin 9, 2 ^ i.val = 256 ∨ (1 ≤ 2 ^ i.val ∧ 2 ^ i.val ≤ 4) ∨ (8 ≤ 2 ^ i.val ∧ 2 ^ i.val ≤ 128 ∧ 8 ∣ 2 ^ i.val) := by decide

private theorem uAGY :
    ∀ r : Fin 5, 168 ≤ rs5 r ∧ rs5 r ≤ 224 ∧ (rs5 r ≤ 176 ∨ 200 ≤ rs5 r) ∧ 8 ∣ rs5 r := by decide

/-- A pair can reach the enlarged range only at 192, which lies in the gap. -/
private theorem uA9M (i j : Fin 9) (ri : Fin 5) :
    let n := (2 ^ i.val + 2 ^ j.val) % 256
    n + 6 < rs5 ri ∨ rs5 ri + 5 < n := by
  have hi := uAic i
  have hj := uAic j
  obtain ⟨lo, up, cut, _⟩ := uAGY ri
  dsimp only
  omega

/-- Every summand in a triple hitting the window is a multiple of eight. -/
private theorem uAid (i j k : Fin 9) (ri : Fin 5)
    (lo : rs5 ri ≤ (2 ^ i.val + 2 ^ j.val + 2 ^ k.val) % 256)
    (up : (2 ^ i.val + 2 ^ j.val + 2 ^ k.val) % 256 ≤ rs5 ri + 5) :
    8 ≤ 2 ^ i.val ∧ 2 ^ i.val ≤ 128 ∧ 8 ∣ 2 ^ i.val := by
  have gap := uA9M j k ri
  dsimp only at gap
  have low := (uAGY ri).1
  rcases uA9N i with e|e|e
  · omega
  · omega
  · exact e

private theorem uCZA (i : Fin 8) (j : Fin 9) (k : Fin 8) (ri : Fin 5) :
    let n : ℕ := 2 ^ i.val + 2 ^ j.val + 2 ^ k.val
    rs5 ri ≤ n % 256 → n % 256 ≤ rs5 ri + 5 → n = rs5 ri := by
  dsimp only
  intro lo up
  let a : Fin 9 := ⟨i.val, by omega⟩
  let b : Fin 9 := ⟨k.val, by omega⟩
  have h1 := uAid a j b ri lo up
  have h2 := uAid j a b ri (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
  have h3 := uAid b j a ri (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
  dsimp [a,b] at h1 h2 h3
  have hw := uAGY ri
  omega

private theorem uA9L (ri : Fin 5) (s : Fin 6)
    (i : Fin 8) (j : Fin 9) (k : Fin 8) (d : ℕ) (hd : d ≤ s.val)
    (he : (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d) % 256 = rs5 ri + s.val) :
    2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 ri ∧ d = s.val := by
 have hn := uCZA i j k ri
 dsimp only at hn
 have h := hn (by omega) (by omega)
 exact ⟨h, by omega⟩

private theorem uBc5 :
    ∀ ri : Fin 5, ∀ s : Fin 6, ∀ i : Fin 9, ∀ d : Fin 9,
      (2 ^ i.val + d.val) % 256 ≠ rs5 ri + s.val := by
  intro ri s i d he
  have hcap := uAic i
  have hlow := (uAGY ri).1
  omega

private theorem uBc6 :
    ∀ ri : Fin 5, ∀ s : Fin 6, ∀ i : Fin 9, ∀ j : Fin 9, ∀ d : Fin 7,
      (2 ^ i.val + 2 ^ j.val + d.val) % 256 ≠ rs5 ri + s.val := by
  intro ri s i j d he
  have h := uA9M i j ri
  have hlow := (uAGY ri).1
  dsimp only at h
  omega

private theorem uAad :
    ∀ ri : Fin 5, ∀ s : Fin 6, ∀ i : Fin 8, ∀ j : Fin 9, ∀ k : Fin 8, ∀ d : Fin 5,
      d.val ≤ 2 * (s.val / 2) →
      (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d.val) % 256 = rs5 ri + s.val →
      2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 ri ∧ d.val = s.val := by
  intro ri s i j k d hd he
  exact uA9L ri s i j k d.val (by omega) he

private theorem uBc4 :
    ∀ ri : Fin 5, ∀ s : Fin 6, ∀ i : Fin 8, ∀ j : Fin 6, ∀ k : Fin 7, ∀ d : Fin 6,
      d.val ≤ s.val →
      (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d.val) % 256 = rs5 ri + s.val →
      2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 ri ∧ d.val = s.val := by
  intro ri s i j k d hd he
  exact uA9L ri s i ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ d.val hd he

-- A2 = A1 = 0 subcase certificates: [h4, y2, y, l, h2, h] at [128, 64, 32, 16, 8]
private def row6 (k : ℕ) : List BF64 :=
  [cAt top61 2 k, cAt base61 1 k, cAt base61 0 k, cAt low6 0 k, cAt top61 1 k, cAt top61 0 k]

private def mat56 : List (List BF64) :=
  [row6 7, row6 6, row6 5, row6 4, row6 3]

private def mat56Val : List (List BF64) :=
  [[1, elt 16764069514853605424, elt 7445710693482303179, elt 2627256842609167987, 0, 0],
   [elt 17727181491632236913, elt 8108592117424070881, elt 6610380169721169096, elt 12386826283731707369, 1, 0],
   [elt 17961042017278059423, elt 3163616784797158899, elt 4073375863315135197, elt 9920348466408400594, elt 5720810528518376241, 1],
   [elt 10182419844843396460, elt 6499741950313146293, elt 3108625154537852106, elt 6318006798845402184, elt 11585076597524068211, elt 17020920402517488704],
   [elt 12254737762656960975, elt 12520946048692256141, elt 1394355242559128147, elt 6599959795977431681, elt 6999958194050891920, elt 13314419174675038603]]

private theorem mat56_eq : mat56 = mat56Val := by decide +kernel

private def invA5 : List (List BF64) :=
  [[elt 11505016776773372928, elt 17318444194596744157, elt 7968672016282537728, elt 7602845888783158483, elt 14970473565799850328],
   [elt 11660082982419109909, elt 3145943754223331218, elt 16818345838598588387, elt 10450197977568002544, elt 8718300045226564631],
   [elt 16058703907403370653, elt 13314968869046433339, elt 12464755568145814947, elt 10147079445089888849, elt 7049090694118044215],
   [elt 9277517483453235892, elt 1513320363311812493, elt 9853781809440652911, elt 9311152928785330136, elt 17264336481825457770],
   [elt 17131402051399544219, elt 543872736230188397, elt 17255639088319293823, elt 12888289392710786383, elt 10103485037401142516]]

private def vNull : List BF64 :=
  [elt 17104541956494579945, elt 987040169234610725, elt 17365624989232508239,
   elt 2148142692749721718, elt 4195241168797977147]

private def u5w (v : List BF64) : List BF64 :=
  [vecMat5ColM mat56Val v 0, vecMat5ColM mat56Val v 1, vecMat5ColM mat56Val v 2,
   vecMat5ColM mat56Val v 3, vecMat5ColM mat56Val v 4, vecMat5ColM mat56Val v 5]

private theorem uBYl : u5w (invA5.getD 0 []) = [1, 0, 0, 0, 0, atIndex vNull 0] := by decide +kernel
private theorem uBYm : u5w (invA5.getD 1 []) = [0, 1, 0, 0, 0, atIndex vNull 1] := by decide +kernel
private theorem uBYn : u5w (invA5.getD 2 []) = [0, 0, 1, 0, 0, atIndex vNull 2] := by decide +kernel
private theorem uBYo : u5w (invA5.getD 3 []) = [0, 0, 0, 1, 0, atIndex vNull 3] := by decide +kernel
private theorem uBYp : u5w (invA5.getD 4 []) = [0, 0, 0, 0, 1, atIndex vNull 4] := by decide +kernel

private def syzFastAux (v0 v1 v2 v4 : BF64) : BF64 :=
  let v2_2 := FastBF64.fastSq v2
  let v2_4 := FastBF64.fastSq v2_2
  let v2_6 := FastBF64.fastMul v2_4 v2_2
  let v1_3 := FastBF64.fastMul (FastBF64.fastSq v1) v1
  FastBF64.fastMul (FastBF64.fastMul v1 (FastBF64.fastSq v4)) v2_4 + v1_3 + FastBF64.fastMul v0 v2_6

private theorem syzFastAux_eq (v0 v1 v2 v4 : BF64) :
    v1 * v4 ^ 2 * v2 ^ 4 + v1 ^ 3 * 1 ^ 4 + v0 * v2 ^ 6 = syzFastAux v0 v1 v2 v4 := by
  simp only [syzFastAux, FastBF64.fastMul_eq, FastBF64.fastSq_eq]
  ring

private theorem uBYt :
    atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
    atIndex vNull 1 ^ 3 * 1 ^ 4 +
    atIndex vNull 0 * atIndex vNull 2 ^ 6 ≠ 0 := by
  rw [syzFastAux_eq]
  decide +kernel

private theorem uBYk :
    cAt base61 0 7 * cAt low6 0 6 + cAt base61 0 6 * cAt low6 0 7 ≠ 0 := by
  rw [← FastBF64.fastMul_eq, ← FastBF64.fastMul_eq]
  decide +kernel

private theorem uBN1 (η : BF64 →+* F) (q0 q1 q2 q3 q4 q5 : F)
    (h : ∀ i : Fin 5,
      q0 * η (atIndex (mat56.getD i.val []) 0) +
      q1 * η (atIndex (mat56.getD i.val []) 1) +
      q2 * η (atIndex (mat56.getD i.val []) 2) +
      q3 * η (atIndex (mat56.getD i.val []) 3) +
      q4 * η (atIndex (mat56.getD i.val []) 4) +
      q5 * η (atIndex (mat56.getD i.val []) 5) = 0)
    (syz : q1 * q4 ^ 2 * q2 ^ 4 + q1 ^ 3 * q5 ^ 4 + q0 * q2 ^ 6 = 0) :
    q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 ∧ q4 = 0 ∧ q5 = 0 := by
  rw [mat56_eq] at h
  have combine (v : List BF64) (b0 b1 b2 b3 b4 b5 : BF64)
      (hc : u5w v = [b0, b1, b2, b3, b4, b5]) :
      q0 * η b0 + q1 * η b1 + q2 * η b2 + q3 * η b3 + q4 * η b4 + q5 * η b5 = 0 := by
    have comb : ∑ i : Fin 5, η (atIndex v i.val) *
        (q0 * η (atIndex (mat56Val.getD i.val []) 0) +
         q1 * η (atIndex (mat56Val.getD i.val []) 1) +
         q2 * η (atIndex (mat56Val.getD i.val []) 2) +
         q3 * η (atIndex (mat56Val.getD i.val []) 3) +
         q4 * η (atIndex (mat56Val.getD i.val []) 4) +
         q5 * η (atIndex (mat56Val.getD i.val []) 5)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i, mul_zero]
    simp only [u5w, List.cons.injEq, and_true] at hc
    have c0 := (map_vecMat5ColM η mat56Val v 0).trans (congrArg η hc.1)
    have c1 := (map_vecMat5ColM η mat56Val v 1).trans (congrArg η hc.2.1)
    have c2 := (map_vecMat5ColM η mat56Val v 2).trans (congrArg η hc.2.2.1)
    have c3 := (map_vecMat5ColM η mat56Val v 3).trans (congrArg η hc.2.2.2.1)
    have c4 := (map_vecMat5ColM η mat56Val v 4).trans (congrArg η hc.2.2.2.2.1)
    have c5 := (map_vecMat5ColM η mat56Val v 5).trans (congrArg η hc.2.2.2.2.2)
    rw [← c0, ← c1, ← c2, ← c3, ← c4, ← c5]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ comb
    apply Finset.sum_congr rfl
    intro i _
    change q0 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 0)) +
      q1 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 1)) +
      q2 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 2)) +
      q3 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 3)) +
      q4 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 4)) +
      q5 * (η (atIndex v i.val) * η (atIndex (mat56Val.getD i.val []) 5)) = _
    ring
  have e0 : q0 = η (atIndex vNull 0) * q5 := by
    have := combine (invA5.getD 0 []) 1 0 0 0 0 (atIndex vNull 0) uBYl
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at this
    linear_combination this - (η (atIndex vNull 0) * q5) * CharTwo.two_eq_zero (R := F)
  have e1 : q1 = η (atIndex vNull 1) * q5 := by
    have := combine (invA5.getD 1 []) 0 1 0 0 0 (atIndex vNull 1) uBYm
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at this
    linear_combination this - (η (atIndex vNull 1) * q5) * CharTwo.two_eq_zero (R := F)
  have e2 : q2 = η (atIndex vNull 2) * q5 := by
    have := combine (invA5.getD 2 []) 0 0 1 0 0 (atIndex vNull 2) uBYn
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at this
    linear_combination this - (η (atIndex vNull 2) * q5) * CharTwo.two_eq_zero (R := F)
  have e3 : q3 = η (atIndex vNull 3) * q5 := by
    have := combine (invA5.getD 3 []) 0 0 0 1 0 (atIndex vNull 3) uBYo
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at this
    linear_combination this - (η (atIndex vNull 3) * q5) * CharTwo.two_eq_zero (R := F)
  have e4 : q4 = η (atIndex vNull 4) * q5 := by
    have := combine (invA5.getD 4 []) 0 0 0 0 1 (atIndex vNull 4) uBYp
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at this
    linear_combination this - (η (atIndex vNull 4) * q5) * CharTwo.two_eq_zero (R := F)
  rw [e0, e1, e2, e4] at syz
  have fac : q5 ^ 7 * η (atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
      atIndex vNull 1 ^ 3 * 1 ^ 4 + atIndex vNull 0 * atIndex vNull 2 ^ 6) = 0 := by
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination syz
  have hnz : η (atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
      atIndex vNull 1 ^ 3 * 1 ^ 4 + atIndex vNull 0 * atIndex vNull 2 ^ 6) ≠ 0 :=
    (map_ne_zero η).mpr uBYt
  have hq5 : q5 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac).resolve_right hnz)
  simp [e0, e1, e2, e3, e4, hq5]

private def rs6 : Fin 5 → ℕ
  | 0 => 128 | 1 => 64 | 2 => 32 | 3 => 16 | 4 => 8

private theorem uBc3 :
    ∀ ri : Fin 5, ∀ d : Fin 3, ∀ i : Fin 9, ∀ j : Fin 5,
      j.val ≤ 2 * d.val →
      (2 ^ i.val + j.val) % 256 = rs6 ri + 2 * d.val →
      2 ^ i.val = rs6 ri ∧ j.val = 2 * d.val := by
  have dense : ∀ r : Fin 5, 8 ≤ rs6 r ∧ 8 ∣ rs6 r := by decide
  intro ri d i j hj he
  obtain ⟨low, div⟩ := dense ri
  have hi := uA9N i
  omega

private theorem sq_top61 (u : F[X]) (d : ℕ) (_hd : u.natDegree ≤ d) :
    (u ^ 2).coeff (2 * d) = u.coeff d ^ 2 := by
  have eq : u = ∑ n ∈ u.support, monomial n (u.coeff n) := u.sum_monomial_eq.symm
  conv_lhs => rw [eq]
  rw [show (2 : ℕ) = 2 ^ 1 by decide, sum_pow_char_pow, finsetSum_coeff]
  by_cases hm : d ∈ u.support
  · rw [Finset.sum_eq_single d]
    · simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_pos (Nat.mul_comm d (2 ^ 1))]
    · intro b _ hb
      simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg (show b * 2 ^ 1 ≠ 2 ^ 1 * d by omega)]
    · intro h'; exact absurd hm h'
  · rw [Finset.sum_eq_zero]
    · have hz : u.coeff d = 0 := notMem_support_iff.mp hm
      rw [hz, zero_pow (by decide : (2 : ℕ) ^ 1 ≠ 0)]
    · intro b hb
      have hne : b * 2 ^ 1 ≠ 2 ^ 1 * d := fun heq => hm ((show b = d by omega) ▸ hb)
      simp only [monomial_pow, coeff_monomial, Finsupp.single_apply, if_neg hne]

private theorem deg_drop61 (u : F[X]) (d : ℕ) (hd : u.natDegree ≤ d + 1) (hz : u.coeff (d + 1) = 0) :
    u.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = d + 1
  · rw [he, hz]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem uCIN_expEq {a2 a1 c0 b2 b1 d0 h y l : F[X]}
    (rel :
      (b2 ^ 256 + l * a2 ^ 256) * ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) ^ 2 +
      (b1 ^ 256 + l * a1 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) * ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) +
      (d0 ^ 256 + l * c0 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) ^ 2 = 0) :
    a2 ^ 256 * a2 ^ 2 * (l * y ^ 2 * h ^ 4) +
    a2 ^ 256 * a1 ^ 2 * (l * y ^ 2 * h ^ 2) +
    a1 ^ 256 * a2 ^ 2 * (l * y * h ^ 4) +
    a1 ^ 256 * a1 ^ 2 * (l * y * h ^ 2) +
    a1 ^ 256 * (a2 * b1 + a1 * b2) * (l * h * h ^ 2) +
    (a2 ^ 256 * c0 ^ 2 * (l * y ^ 2) +
     a2 ^ 256 * b2 ^ 2 * (l * h ^ 4) +
     a2 ^ 256 * b1 ^ 2 * (l * h ^ 2) +
     a2 ^ 256 * d0 ^ 2 * l +
     b2 ^ 256 * a2 ^ 2 * (y ^ 2 * h ^ 4) +
     b2 ^ 256 * a1 ^ 2 * (y ^ 2 * h ^ 2) +
     b2 ^ 256 * c0 ^ 2 * y ^ 2 +
     b2 ^ 256 * b2 ^ 2 * h ^ 4 +
     b2 ^ 256 * b1 ^ 2 * h ^ 2 +
     b2 ^ 256 * d0 ^ 2 +
     a1 ^ 256 * c0 ^ 2 * (l * y) +
     a1 ^ 256 * (a2 * b2) * (l * h ^ 4) +
     a1 ^ 256 * (a2 * d0 + a1 * b1 + c0 * b2) * (l * h ^ 2) +
     a1 ^ 256 * (a1 * d0 + c0 * b1) * (l * h) +
     a1 ^ 256 * (c0 * d0) * l +
     b1 ^ 256 * a2 ^ 2 * (y * h ^ 4) +
     b1 ^ 256 * a1 ^ 2 * (y * h ^ 2) +
     b1 ^ 256 * c0 ^ 2 * y +
     b1 ^ 256 * (a2 * b2) * h ^ 4 +
     b1 ^ 256 * (a2 * b1 + a1 * b2) * (h * h ^ 2) +
     b1 ^ 256 * (a2 * d0 + a1 * b1 + c0 * b2) * h ^ 2 +
     b1 ^ 256 * (a1 * d0 + c0 * b1) * h +
     b1 ^ 256 * (c0 * d0) +
     c0 ^ 256 * a2 ^ 2 * (l * h ^ 4) +
     c0 ^ 256 * a1 ^ 2 * (l * h ^ 2) +
     c0 ^ 256 * c0 ^ 2 * l +
     d0 ^ 256 * a2 ^ 2 * h ^ 4 +
     d0 ^ 256 * a1 ^ 2 * h ^ 2 +
     d0 ^ 256 * c0 ^ 2) = 0 := by
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  set E := a2 * h ^ 2 + a1 * h + c0
  set P := b2 * h ^ 2 + b1 * h + d0
  have hsq1 : (P + y * E) ^ 2 = P ^ 2 + y ^ 2 * E ^ 2 := by
    linear_combination (P * y * E) * h2F
  have hsqE : E ^ 2 = a2 ^ 2 * h ^ 4 + a1 ^ 2 * h ^ 2 + c0 ^ 2 := by
    linear_combination (a2 * a1 * h ^ 3 + a2 * c0 * h ^ 2 + a1 * c0 * h) * h2F
  have hsqP : P ^ 2 = b2 ^ 2 * h ^ 4 + b1 ^ 2 * h ^ 2 + d0 ^ 2 := by
    linear_combination (b2 * b1 * h ^ 3 + b2 * d0 * h ^ 2 + b1 * d0 * h) * h2F
  have hmid : (b1 ^ 256 + l * a1 ^ 256) * E * (P + y * E) =
      (b1 ^ 256 + l * a1 ^ 256) * E * P + (b1 ^ 256 + l * a1 ^ 256) * y * E ^ 2 := by ring
  rw [hsq1, hmid, hsqE, hsqP] at rel
  generalize a2 ^ 256 = A2 at rel ⊢; generalize a1 ^ 256 = A1 at rel ⊢
  generalize b2 ^ 256 = B2 at rel ⊢; generalize b1 ^ 256 = B1 at rel ⊢
  generalize c0 ^ 256 = C0 at rel ⊢; generalize d0 ^ 256 = D0 at rel ⊢
  linear_combination rel

-- Main algebraic obstruction 1: a2 ≠ 0 ∨ a1 ≠ 0
theorem uCIN (η : BF64 →+* F)
    {a2 a1 c0 b2 b1 d0 : F[X]}
    (da2 : a2.natDegree ≤ 2) (da1 : a1.natDegree ≤ 2) (dc0 : c0.natDegree ≤ 3)
    (db2 : b2.natDegree ≤ 3) (db1 : b1.natDegree ≤ 3) (dd0 : d0.natDegree ≤ 4)
    (hnz : a2 ≠ 0 ∨ a1 ≠ 0)
    (rel : let h := linear η top61; let y := linear η base61; let l := linear η low6
      let E := a2 * h ^ 2 + a1 * h + c0
      let P := b2 * h ^ 2 + b1 * h + d0
      (b2 ^ 256 + l * a2 ^ 256) * (P + y * E) ^ 2 +
      (b1 ^ 256 + l * a1 ^ 256) * E * (P + y * E) +
      (d0 ^ 256 + l * c0 ^ 256) * E ^ 2 = 0) : False := by
  change (b2 ^ 256 + linear η low6 * a2 ^ 256) * ((b2 * linear η top61 ^ 2 + b1 * linear η top61 + d0) + linear η base61 * (a2 * linear η top61 ^ 2 + a1 * linear η top61 + c0)) ^ 2 +
    (b1 ^ 256 + linear η low6 * a1 ^ 256) * (a2 * linear η top61 ^ 2 + a1 * linear η top61 + c0) * ((b2 * linear η top61 ^ 2 + b1 * linear η top61 + d0) + linear η base61 * (a2 * linear η top61 ^ 2 + a1 * linear η top61 + c0)) +
    (d0 ^ 256 + linear η low6 * c0 ^ 256) * (a2 * linear η top61 ^ 2 + a1 * linear η top61 + c0) ^ 2 = 0 at rel
  generalize hh : linear η top61 = h at rel
  generalize hy : linear η base61 = y at rel
  generalize hl : linear η low6 = l at rel
  have sh1 : LinSup 0 5 h := hh ▸ u7f η top61 5 (by decide)
  have sh2 : LinSup 1 6 (h ^ 2) := linSup_sq sh1
  have sh4 : LinSup 2 7 (h ^ 4) := uAhz sh1
  have sy1 : LinSup 0 7 y := hy ▸ u7f η base61 7 (by decide)
  have sy2 : LinSup 1 8 (y ^ 2) := linSup_sq sy1
  have sl1 : LinSup 0 7 l := hl ▸ u7f η low6 7 (by decide)
  -- Helper: deg of two-factor sum
  have miss1 {u v P0 : F[X]} {lo hi q s D : ℕ} (ri : Fin 5) (hs : s ≤ 5) (hD : D ≤ 8)
      (hhi : hi ≤ 8) (dv : v.natDegree ≤ D) (hP : LinSup lo hi P0) :
      (u ^ 256 * v * P0).coeff (256 * q + (rs5 ri + s)) = 0 := by
    apply uAD9 dv (by fin_cases ri <;> dsimp only [rs5] <;> omega)
    intro e d hd he
    obtain ⟨k, _, hkh, rfl⟩ := hP e he
    exact uBc5 ri ⟨s, by omega⟩ ⟨k, by omega⟩ ⟨d, by omega⟩
  have miss2 {u v P1 P2 : F[X]} {lo1 hi1 lo2 hi2 q s D : ℕ} (ri : Fin 5) (hs : s ≤ 5) (hD : D ≤ 6)
      (h1 : hi1 ≤ 8) (h2 : hi2 ≤ 8) (dv : v.natDegree ≤ D)
      (hP1 : LinSup lo1 hi1 P1) (hP2 : LinSup lo2 hi2 P2) :
      (u ^ 256 * v * (P1 * P2)).coeff (256 * q + (rs5 ri + s)) = 0 := by
    apply uAD9 dv (by fin_cases ri <;> dsimp only [rs5] <;> omega)
    intro e d hd he
    obtain ⟨e1, e2, he12, hp1, hp2⟩ := factor he
    obtain ⟨k1, _, hk1, rfl⟩ := hP1 e1 hp1
    obtain ⟨k2, _, hk2, rfl⟩ := hP2 e2 hp2
    rw [← he12]
    exact uBc6 ri ⟨s, by omega⟩ ⟨k1, by omega⟩ ⟨k2, by omega⟩ ⟨d, by omega⟩
  have expEq := uCIN_expEq rel
  clear rel
  -- Degree bounds for background terms
  have da2_2 : (a2 ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
  have da1_2 : (a1 ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
  have dc0_2 : (c0 ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have db2_2 : (b2 ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have db1_2 : (b1 ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have dd0_2 : (d0 ^ 2).natDegree ≤ 8 := by rw [natDegree_pow]; omega
  have dab2 : (a2 * b2).natDegree ≤ 5 := natDegree_mul_le.trans (by omega)
  have d5_init : (a2 * b1 + a1 * b2).natDegree ≤ 5 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dmid : (a2 * d0 + a1 * b1 + c0 * b2).natDegree ≤ 6 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))
  have dlow : (a1 * d0 + c0 * b1).natDegree ≤ 6 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dcd : (c0 * d0).natDegree ≤ 7 := natDegree_mul_le.trans (by omega)
  -- Step lemma: given current bounds deg(a2), deg(a1) ≤ s/2 and deg(a2*b1+a1*b2) ≤ s, kill coeffs at s!
  have step (s : ℕ) (hs : s ≤ 5) (ha2 : a2.natDegree ≤ s / 2) (ha1 : a1.natDegree ≤ s / 2)
      (h5 : (a2 * b1 + a1 * b2).natDegree ≤ s) (q : ℕ) :
      a2.coeff q ^ 256 * (a2 ^ 2).coeff s = 0 ∧
      a1.coeff q ^ 256 * (a1 ^ 2).coeff s = 0 ∧
      a1.coeff q ^ 256 * (a2 * b1 + a1 * b2).coeff s = 0 := by
    have ha2sq : (a2 ^ 2).natDegree ≤ 2 * (s / 2) := by rw [natDegree_pow]; omega
    have ha1sq : (a1 ^ 2).natDegree ≤ 2 * (s / 2) := by rw [natDegree_pow]; omega
    have hsys (ri : Fin 5) :
        (a2.coeff q ^ 256 * (a2 ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 0) +
        (a2.coeff q ^ 256 * (a1 ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 1) +
        (a1.coeff q ^ 256 * (a2 ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 2) +
        (a1.coeff q ^ 256 * (a1 ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 3) +
        (a1.coeff q ^ 256 * (a2 * b1 + a1 * b2).coeff s) * η (atIndex (mat5.getD ri.val []) 4) = 0 := by
      have hz := congrArg (fun f : F[X] => f.coeff (256 * q + (rs5 ri + s))) expEq
      rw [coeff_zero] at hz
      have hhr : rs5 ri + s < 256 := by fin_cases ri <;> dsimp only [rs5] <;> omega
      have sigEven {u v P1 P2 P3 : F[X]} {lo1 hi1 lo2 hi2 lo3 hi3 : ℕ}
          (dv : v.natDegree ≤ 2 * (s / 2))
          (h1 : hi1 ≤ 7) (h2 : hi2 ≤ 8) (h3 : hi3 ≤ 7)
          (hP1 : LinSup lo1 hi1 P1) (hP2 : LinSup lo2 hi2 P2) (hP3 : LinSup lo3 hi3 P3) :
          (u ^ 256 * v * (P1 * P2 * P3)).coeff (256 * q + (rs5 ri + s)) =
            u.coeff q ^ 256 * v.coeff s * (P1 * P2 * P3).coeff (rs5 ri) := by
        by_cases hev : s ≤ 2 * (s / 2)
        · exact uwf dv hev hhr (by
            intro e d hd he hmod
            obtain ⟨e12, e3, h123, h12, h3⟩ := factor he
            obtain ⟨e1, e2, h12', h1, h2⟩ := factor h12
            obtain ⟨k1, _, hk1, rfl⟩ := hP1 e1 h1
            obtain ⟨k2, _, hk2, rfl⟩ := hP2 e2 h2
            obtain ⟨k3, _, hk3, rfl⟩ := hP3 e3 h3
            rw [← h123, ← h12'] at hmod ⊢
            exact uAad ri ⟨s, by omega⟩ ⟨k1, by omega⟩ ⟨k2, by omega⟩ ⟨k3, by omega⟩ ⟨d, by omega⟩ hd hmod)
        · have hvs : v.coeff s = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hvs, mul_zero, zero_mul]
          apply uAD9 dv hhr
          intro e d hd he hmod
          obtain ⟨e12, e3, h123, h12, h3⟩ := factor he
          obtain ⟨e1, e2, h12', h1, h2⟩ := factor h12
          obtain ⟨k1, _, hk1, rfl⟩ := hP1 e1 h1
          obtain ⟨k2, _, hk2, rfl⟩ := hP2 e2 h2
          obtain ⟨k3, _, hk3, rfl⟩ := hP3 e3 h3
          rw [← h123, ← h12'] at hmod
          have hd_eq := (uAad ri ⟨s, by omega⟩ ⟨k1, by omega⟩ ⟨k2, by omega⟩ ⟨k3, by omega⟩ ⟨d, by omega⟩ hd hmod).2
          dsimp only at hd_eq
          omega
      have s0 := sigEven (u := a2) (v := a2 ^ 2) ha2sq le_rfl le_rfl le_rfl sl1 sy2 sh4
      have s1 := sigEven (u := a2) (v := a1 ^ 2) ha1sq le_rfl le_rfl (by decide) sl1 sy2 sh2
      have s2 := sigEven (u := a1) (v := a2 ^ 2) ha2sq le_rfl (by decide) le_rfl sl1 sy1 sh4
      have s3 := sigEven (u := a1) (v := a1 ^ 2) ha1sq le_rfl (by decide) (by decide) sl1 sy1 sh2
      have s4 := uwf (u := a1) (v := a2 * b1 + a1 * b2) (P := l * h * h ^ 2)
        (q := q) (r := rs5 ri) (s := s) (D := s) h5 le_rfl hhr (by
          intro e d hd he hmod
          obtain ⟨e12, e3, h123, h12, h3⟩ := factor he
          obtain ⟨e1, e2, h12', h1, h2⟩ := factor h12
          obtain ⟨k1, _, hk1, rfl⟩ := sl1 e1 h1
          obtain ⟨k2, _, hk2, rfl⟩ := sh1 e2 h2
          obtain ⟨k3, _, hk3, rfl⟩ := sh2 e3 h3
          rw [← h123, ← h12'] at hmod ⊢
          exact uBc4 ri ⟨s, by omega⟩ ⟨k1, by omega⟩ ⟨k2, by omega⟩ ⟨k3, by omega⟩ ⟨d, by omega⟩ hd hmod)
      have bg0 : (b2 ^ 256 * d0 ^ 2).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx dd0_2 hhr (by fin_cases ri <;> dsimp only [rs5] <;> omega)
      have bg1 : (b1 ^ 256 * (c0 * d0)).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx dcd hhr (by fin_cases ri <;> dsimp only [rs5] <;> omega)
      have bg2 : (d0 ^ 256 * c0 ^ 2).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx dc0_2 hhr (by fin_cases ri <;> dsimp only [rs5] <;> omega)
      simp only [coeff_add] at hz
      rw [s0, s1, s2, s3, s4, bg0, bg1, bg2,
        miss2 ri hs (by decide) (by decide) (by decide) dc0_2 sl1 sy2,
        miss2 ri hs (by decide) (by decide) (by decide) db2_2 sl1 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) db1_2 sl1 sh2,
        miss1 ri hs (by decide) (by decide) dd0_2 sl1,
        miss2 ri hs (by decide) (by decide) (by decide) da2_2 sy2 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) da1_2 sy2 sh2,
        miss1 ri hs (by decide) (by decide) dc0_2 sy2,
        miss1 ri hs (by decide) (by decide) db2_2 sh4,
        miss1 ri hs (by decide) (by decide) db1_2 sh2,
        miss2 ri hs (by decide) (by decide) (by decide) dc0_2 sl1 sy1,
        miss2 ri hs (by decide) (by decide) (by decide) dab2 sl1 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) dmid sl1 sh2,
        miss2 ri hs (by decide) (by decide) (by decide) dlow sl1 sh1,
        miss1 ri hs (by decide) (by decide) dcd sl1,
        miss2 ri hs (by decide) (by decide) (by decide) da2_2 sy1 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) da1_2 sy1 sh2,
        miss1 ri hs (by decide) (by decide) dc0_2 sy1,
        miss1 ri hs (by decide) (by decide) dab2 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) d5_init sh1 sh2,
        miss1 ri hs (by decide) (by decide) dmid sh2,
        miss1 ri hs (by decide) (by decide) dlow sh1,
        miss2 ri hs (by decide) (by decide) (by decide) da2_2 sl1 sh4,
        miss2 ri hs (by decide) (by decide) (by decide) da1_2 sl1 sh2,
        miss1 ri hs (by decide) (by decide) dc0_2 sl1,
        miss1 ri hs (by decide) (by decide) da2_2 sh4,
        miss1 ri hs (by decide) (by decide) da1_2 sh2] at hz
      simp only [add_zero] at hz
      have evalC (a b c : ℕ) (ha : a < b) (hb : b < c) (hr : rs5 ri = 2 ^ a + 2 ^ b + 2 ^ c) :
          (l * y ^ 2 * h ^ 4).coeff (rs5 ri) = η (m3 low6 0 base61 1 top61 2 a b c) ∧
          (l * y ^ 2 * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 base61 1 top61 1 a b c) ∧
          (l * y * h ^ 4).coeff (rs5 ri) = η (m3 low6 0 base61 0 top61 2 a b c) ∧
          (l * y * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 base61 0 top61 1 a b c) ∧
          (l * h * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 top61 0 top61 1 a b c) := by
        rw [hr]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [← hl, ← hy, ← hh]; simpa only [pow_zero, pow_one, Nat.reducePow] using uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · rw [← hl, ← hy, ← hh]; simpa only [pow_zero, pow_one, Nat.reducePow] using uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · rw [← hl, ← hy, ← hh]; simpa only [pow_zero, pow_one, Nat.reducePow] using uABe η low6 0 7 (by decide) base61 0 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · rw [← hl, ← hy, ← hh]; simpa only [pow_zero, pow_one, Nat.reducePow] using uABe η low6 0 7 (by decide) base61 0 7 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · rw [← hl, ← hh]; simpa only [pow_zero, pow_one, Nat.reducePow] using uABe η low6 0 7 (by decide) top61 0 5 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
      fin_cases ri
      · obtain ⟨e0, e1, e2, e3, e4⟩ := evalC 5 6 7 (by decide) (by decide) (by decide)
        rw [e0, e1, e2, e3, e4] at hz; exact hz
      · obtain ⟨e0, e1, e2, e3, e4⟩ := evalC 4 6 7 (by decide) (by decide) (by decide)
        rw [e0, e1, e2, e3, e4] at hz; exact hz
      · obtain ⟨e0, e1, e2, e3, e4⟩ := evalC 4 5 7 (by decide) (by decide) (by decide)
        rw [e0, e1, e2, e3, e4] at hz; exact hz
      · obtain ⟨e0, e1, e2, e3, e4⟩ := evalC 3 6 7 (by decide) (by decide) (by decide)
        rw [e0, e1, e2, e3, e4] at hz; exact hz
      · obtain ⟨e0, e1, e2, e3, e4⟩ := evalC 3 5 7 (by decide) (by decide) (by decide)
        rw [e0, e1, e2, e3, e4] at hz; exact hz
    exact solve5 η _ _ _ _ _ hsys
  have kill_even (s : ℕ) (hs : s ≤ 5) (ha2 : a2.natDegree ≤ s / 2) (ha1 : a1.natDegree ≤ s / 2)
      (h5 : (a2 * b1 + a1 * b2).natDegree ≤ s) (hev : 2 * (s / 2) = s) :
      a2.coeff (s / 2) = 0 ∧ a1.coeff (s / 2) = 0 := by
    constructor
    · have h := (step s hs ha2 ha1 h5 (s / 2)).1
      have hsq := sq_top61 a2 (s / 2) ha2
      rw [hev] at hsq
      rw [hsq, ← pow_add] at h
      exact eq_zero_of_pow_eq_zero h
    · have h := (step s hs ha2 ha1 h5 (s / 2)).2.1
      have hsq := sq_top61 a1 (s / 2) ha1
      rw [hev] at hsq
      rw [hsq, ← pow_add] at h
      exact eq_zero_of_pow_eq_zero h
  -- Handle a1 = 0 vs a1 ≠ 0 (when a1 = 0, a2*b1+a1*b2 term vanishes identically since a1^256 = 0!)
  by_cases ha1z : a1 = 0
  · -- When a1 = 0, a2 ≠ 0! Wait: our step lemma ONLY uses h5 on a1^256 * (a2*b1+a1*b2) = 0!
    -- Even simpler: when a1 = 0, a2 ≠ 0, kill s = 4, 2, 0 directly using h5? Wait when a1 = 0, a2*b1 can still have deg 5!
    -- Check: in expEq, the 5th term is a1^256 * (a2*b1+a1*b2) * (l*h*h^2) = 0 when a1 = 0!
    -- So we just replace a2*b1+a1*b2 by 0, or better: handle a1 = 0 cleanly via a 3-line check!
    subst ha1z
    have ha2nz : a2 ≠ 0 := hnz.resolve_right (not_not.mpr rfl)
    -- With a1 = 0, ONLY T0 = a2^256 * a2^2 * (l*y^2*h^4) survives at r = 224!
    have kill_a2 (d : ℕ) (hd : d ≤ 2) (hdeg : a2.natDegree ≤ d) : a2.coeff d = 0 := by
      have hz := congrArg (fun f : F[X] => f.coeff (256 * d + (rs5 0 + 2 * d))) expEq
      rw [coeff_zero] at hz
      have hhr : rs5 0 + 2 * d < 256 := by simp [rs5]; omega
      have hdsq : (a2 ^ 2).natDegree ≤ 2 * d := by rw [natDegree_pow]; omega
      have s0 := uwf (u := a2) (v := a2 ^ 2) (P := l * y ^ 2 * h ^ 4)
        (q := d) (r := rs5 0) (s := 2 * d) (D := 2 * d) hdsq le_rfl hhr (by
          intro e j hj he hmod
          obtain ⟨e12, e3, h123, h12, h3⟩ := factor he
          obtain ⟨e1, e2, h12', h1, h2⟩ := factor h12
          obtain ⟨k1, _, hk1, rfl⟩ := sl1 e1 h1
          obtain ⟨k2, _, hk2, rfl⟩ := sy2 e2 h2
          obtain ⟨k3, _, hk3, rfl⟩ := sh4 e3 h3
          rw [← h123, ← h12'] at hmod ⊢
          exact uAad 0 ⟨2 * d, by omega⟩ ⟨k1, by omega⟩ ⟨k2, by omega⟩ ⟨k3, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) hmod)
      have bg0 : (b2 ^ 256 * d0 ^ 2).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx dd0_2 hhr (by simp [rs5]; omega)
      have bg1 : (b1 ^ 256 * (c0 * d0)).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx dcd hhr (by simp [rs5]; omega)
      have bg2 : (d0 ^ 256 * c0 ^ 2).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx dc0_2 hhr (by simp [rs5]; omega)
      have d5_0 : (a2 * b1).natDegree ≤ 5 := by simpa only [zero_mul, add_zero] using d5_init
      have dmid_0 : (a2 * d0 + c0 * b2).natDegree ≤ 6 := by simpa only [zero_mul, add_zero] using dmid
      have dlow_0 : (c0 * b1).natDegree ≤ 6 := by simpa only [zero_mul, zero_add] using dlow
      simp only [zero_pow (by decide : (256 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_mul, mul_zero, zero_add, add_zero, coeff_add] at hz
      rw [s0, bg0, bg1, bg2,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) dc0_2 sl1 sy2,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) db2_2 sl1 sh4,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) db1_2 sl1 sh2,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dd0_2 sl1,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) da2_2 sy2 sh4,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dc0_2 sy2,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) db2_2 sh4,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) db1_2 sh2,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) da2_2 sy1 sh4,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dc0_2 sy1,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dab2 sh4,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) d5_0 sh1 sh2,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dmid_0 sh2,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dlow_0 sh1,
        miss2 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) (by decide) da2_2 sl1 sh4,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) dc0_2 sl1,
        miss1 (q := d) (s := 2 * d) 0 (by omega) (by decide) (by decide) da2_2 sh4] at hz
      simp only [add_zero] at hz
      have hc224 : (l * y ^ 2 * h ^ 4).coeff (rs5 0) ≠ 0 := by
        rw [show rs5 0 = 2 ^ 5 + 2 ^ 6 + 2 ^ 7 by decide]
        have := uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) (by decide : 5 < 6) (by decide : 6 < 7)
        rw [show l * y ^ 2 * h ^ 4 = (linear η low6) ^ (2 ^ 0) * (linear η base61) ^ (2 ^ 1) * (linear η top61) ^ (2 ^ 2) by rw [← hl, ← hy, ← hh]; simp only [pow_zero, pow_one, Nat.reducePow], this]
        exact (map_ne_zero η).mpr (by decide +kernel)
      have hsq : a2.coeff d ^ 256 * (a2 ^ 2).coeff (2 * d) = 0 := (mul_eq_zero.mp hz).resolve_right hc224
      rw [sq_top61 a2 d hdeg, ← pow_add] at hsq
      exact eq_zero_of_pow_eq_zero hsq
    have h2 : a2.coeff 2 = 0 := kill_a2 2 (by decide) da2
    have d1 : a2.natDegree ≤ 1 := deg_drop61 a2 1 da2 h2
    have h1 : a2.coeff 1 = 0 := kill_a2 1 (by decide) d1
    have d0' : a2.natDegree ≤ 0 := deg_drop61 a2 0 d1 h1
    have h0 : a2.coeff 0 = 0 := kill_a2 0 (by decide) d0'
    apply ha2nz
    ext n
    rcases n with _ | _ | _ | n
    · exact h0
    · exact h1
    · exact h2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  clear expEq miss1 miss2 sh1 sh2 sh4 sy1 sy2 sl1 hh hy hl da2_2 da1_2 dc0_2 db2_2 db1_2 dd0_2 dab2 dmid dlow dcd
  -- Now a1 ≠ 0! Do exact 6-step descent s = 5, 4, 3, 2, 1, 0!
  have kill_d5 (s : ℕ) (hs : s ≤ 5) (ha2 : a2.natDegree ≤ s / 2) (ha1 : a1.natDegree ≤ s / 2)
      (h5 : (a2 * b1 + a1 * b2).natDegree ≤ s) : (a2 * b1 + a1 * b2).coeff s = 0 := by
    have h := (step s hs ha2 ha1 h5 a1.natDegree).2.2
    have hlc : a1.coeff a1.natDegree ^ 256 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha1z)
    exact (mul_eq_zero.mp h).resolve_left hlc
  -- s = 5
  have k5 := kill_d5 5 (by decide) da2 da1 d5_init
  have d5_4 : (a2 * b1 + a1 * b2).natDegree ≤ 4 := deg_drop61 _ 4 d5_init k5
  -- s = 4
  obtain ⟨a2_2, a1_2⟩ := kill_even 4 (by decide) da2 da1 d5_4 rfl
  have k4 := kill_d5 4 (by decide) da2 da1 d5_4
  have da2_1 : a2.natDegree ≤ 1 := deg_drop61 a2 1 da2 a2_2
  have da1_1 : a1.natDegree ≤ 1 := deg_drop61 a1 1 da1 a1_2
  have d5_3 : (a2 * b1 + a1 * b2).natDegree ≤ 3 := deg_drop61 _ 3 d5_4 k4
  -- s = 3
  have k3 := kill_d5 3 (by decide) da2_1 da1_1 d5_3
  have d5_2 : (a2 * b1 + a1 * b2).natDegree ≤ 2 := deg_drop61 _ 2 d5_3 k3
  -- s = 2
  obtain ⟨a2_1, a1_1⟩ := kill_even 2 (by decide) da2_1 da1_1 d5_2 rfl
  have k2 := kill_d5 2 (by decide) da2_1 da1_1 d5_2
  have da2_0 : a2.natDegree ≤ 0 := deg_drop61 a2 0 da2_1 a2_1
  have da1_0 : a1.natDegree ≤ 0 := deg_drop61 a1 0 da1_1 a1_1
  have d5_1 : (a2 * b1 + a1 * b2).natDegree ≤ 1 := deg_drop61 _ 1 d5_2 k2
  -- s = 1
  have k1 := kill_d5 1 (by decide) da2_0 da1_0 d5_1
  have d5_0 : (a2 * b1 + a1 * b2).natDegree ≤ 0 := deg_drop61 _ 0 d5_1 k1
  -- s = 0
  obtain ⟨_, a1_0⟩ := kill_even 0 (by decide) da2_0 da1_0 d5_0 rfl
  apply ha1z
  ext n
  rcases n with _ | _ | _ | n
  · exact a1_0
  · exact a1_1
  · exact a1_2
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

-- Main algebraic obstruction 2: a2 = a1 = 0, c0 ≠ 0
theorem uBSv (η : BF64 →+* F)
    {c0 b2 b1 d0 : F[X]}
    (dc0 : c0.natDegree ≤ 2) (db2 : b2.natDegree ≤ 2) (db1 : b1.natDegree ≤ 2) (dd0 : d0.natDegree ≤ 3)
    (hc0 : c0 ≠ 0)
    (rel : let h := linear η top61; let y := linear η base61; let l := linear η low6
      let P := b2 * h ^ 2 + b1 * h + d0
      b2 ^ 256 * (P + y * c0) ^ 2 +
      b1 ^ 256 * c0 * (P + y * c0) +
      (d0 ^ 256 + l * c0 ^ 256) * c0 ^ 2 = 0) : False := by
  let h := linear η top61
  let y := linear η base61
  let l := linear η low6
  let P := b2 * h ^ 2 + b1 * h + d0
  have sh1 : LinSup 0 5 h := u7f η top61 5 (by decide)
  have sh2 : LinSup 1 6 (h ^ 2) := linSup_sq sh1
  have sh4 : LinSup 2 7 (h ^ 4) := uAhz sh1
  have sy1 : LinSup 0 7 y := u7f η base61 7 (by decide)
  have sy2 : LinSup 1 8 (y ^ 2) := linSup_sq sy1
  have sl1 : LinSup 0 7 l := u7f η low6 7 (by decide)
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have expEq :
      b2 ^ 256 * b2 ^ 2 * h ^ 4 +
      b2 ^ 256 * c0 ^ 2 * y ^ 2 +
      b1 ^ 256 * c0 ^ 2 * y +
      c0 ^ 256 * c0 ^ 2 * l +
      b2 ^ 256 * b1 ^ 2 * h ^ 2 +
      b1 ^ 256 * (c0 * b2) * h ^ 2 +
      b1 ^ 256 * (c0 * b1) * h +
      (b2 ^ 256 * d0 ^ 2 + b1 ^ 256 * (c0 * d0) + d0 ^ 256 * c0 ^ 2) = 0 := by
    have hsq : (P + y * c0) ^ 2 = b2 ^ 2 * h ^ 4 + b1 ^ 2 * h ^ 2 + d0 ^ 2 + y ^ 2 * c0 ^ 2 := by
      unfold P
      linear_combination (b2 * b1 * h ^ 3 + b2 * d0 * h ^ 2 + b1 * d0 * h + P * y * c0) * h2F
    change b2 ^ 256 * (P + y * c0) ^ 2 + b1 ^ 256 * c0 * (P + y * c0) +
      (d0 ^ 256 + l * c0 ^ 256) * c0 ^ 2 = 0 at rel
    rw [hsq] at rel
    unfold P at rel
    linear_combination rel
  have mul_top (u v : F[X]) (d : ℕ) (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d) :
      (u * v).coeff (2 * d) = u.coeff d * v.coeff d := by
    rw [coeff_mul, Finset.sum_eq_single (d, d)]
    · rintro ⟨a, b⟩ mem ne
      have hab : a + b = 2 * d := Finset.mem_antidiagonal.mp mem
      by_cases ha : a = d
      · have hb : b ≠ d := fun h => ne (Prod.ext ha h)
        omega
      · by_cases ha' : a < d
        · rw [coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)), zero_mul]
    · intro h'; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have sq_top (u : F[X]) (d : ℕ) (hd : u.natDegree ≤ d) : (u ^ 2).coeff (2 * d) = u.coeff d ^ 2 := by
    rw [_root_.sq, _root_.sq]; exact mul_top u u d hd hd
  have deg_drop61 (u : F[X]) (d : ℕ) (hd : u.natDegree ≤ d + 1) (hz : u.coeff (d + 1) = 0) :
      u.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : n = d + 1
    · rw [he, hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have dd0_2 : (d0 ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have dcd : (c0 * d0).natDegree ≤ 5 := natDegree_mul_le.trans (by omega)
  have dc0_2 : (c0 ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
  -- Case 1: b2 = 0 -> 2x2 system on (y, l) at {128, 64} kills c0 immediately!
  by_cases hb2z : b2 = 0
  · subst hb2z
    have dc0b1 : (c0 * b1).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
    have hkill (q s : ℕ) (hs : s ≤ 4) : c0.coeff q ^ 256 * (c0 ^ 2).coeff s = 0 := by
      have eqAt (ri : Fin 2) :
          (b1.coeff q ^ 256 * (c0 ^ 2).coeff s) * y.coeff (if ri = 0 then 128 else 64) +
          (c0.coeff q ^ 256 * (c0 ^ 2).coeff s) * l.coeff (if ri = 0 then 128 else 64) = 0 := by
        let r := if ri = 0 then 128 else 64
        have hhr : r + s < 256 := by fin_cases ri <;> simp [r] <;> omega
        have hz := congrArg (fun f : F[X] => f.coeff (256 * q + (r + s))) expEq
        rw [coeff_zero] at hz
        have hclean {P0 : F[X]} (hP : LinSup 0 7 P0) :
            ∀ e j : ℕ, j ≤ 4 → P0.coeff e ≠ 0 → (e + j) % 256 = r + s → e = r ∧ j = s := by
          intro e j hj he hmod
          obtain ⟨k, _, hk, rfl⟩ := hP e he
          fin_cases ri
          · change (2 ^ k + j) % 256 = 128 + s at hmod
            change 2 ^ k = 128 ∧ j = s
            interval_cases k <;> omega
          · change (2 ^ k + j) % 256 = 64 + s at hmod
            change 2 ^ k = 64 ∧ j = s
            interval_cases k <;> omega
        have sy := uwf (u := b1) (v := c0 ^ 2) (P := y) (q := q) dc0_2 hs hhr (hclean sy1)
        have sl := uwf (u := c0) (v := c0 ^ 2) (P := l) (q := q) dc0_2 hs hhr (hclean sl1)
        have shz : (b1 ^ 256 * (c0 * b1) * h).coeff (256 * q + (r + s)) = 0 := by
          apply uAD9 dc0b1 hhr
          intro e j hj he
          obtain ⟨k, _, hk, rfl⟩ := sh1 e he
          have : 2 ^ k ≤ 32 := Nat.pow_le_pow_right (by decide) hk
          have hlt : 2 ^ k + j < 256 := by omega
          fin_cases ri
          · change (2 ^ k + j) % 256 ≠ 128 + s; rw [Nat.mod_eq_of_lt hlt]; omega
          · change (2 ^ k + j) % 256 ≠ 64 + s; rw [Nat.mod_eq_of_lt hlt]; omega
        have bg1 : (b1 ^ 256 * (c0 * d0)).coeff (256 * q + (r + s)) = 0 :=
          uxx dcd hhr (by fin_cases ri <;> simp [r] <;> omega)
        have bg2 : (d0 ^ 256 * c0 ^ 2).coeff (256 * q + (r + s)) = 0 :=
          uxx dc0_2 hhr (by fin_cases ri <;> simp [r] <;> omega)
        simp only [zero_pow (by decide : (256 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) ≠ 0),
          zero_mul, mul_zero, zero_add, add_zero, coeff_add, sy, sl, shz, bg1, bg2] at hz
        exact hz
      have e7 := eqAt 0
      have e6 := eqAt 1
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at e7 e6
      have hy7 : y.coeff 128 = η (cAt base61 0 7) := by simpa [y] using uyz η base61 0 7
      have hy6 : y.coeff 64 = η (cAt base61 0 6) := by simpa [y] using uyz η base61 0 6
      have hl7 : l.coeff 128 = η (cAt low6 0 7) := by simpa [l] using uyz η low6 0 7
      have hl6 : l.coeff 64 = η (cAt low6 0 6) := by simpa [l] using uyz η low6 0 6
      rw [hy7, hl7] at e7
      rw [hy6, hl6] at e6
      have detEq : (c0.coeff q ^ 256 * (c0 ^ 2).coeff s) *
          η (cAt base61 0 7 * cAt low6 0 6 + cAt base61 0 6 * cAt low6 0 7) = 0 := by
        have h2f : (2 : F) = 0 := CharTwo.two_eq_zero
        simp only [map_add, map_mul]
        linear_combination η (cAt base61 0 7) * e6 - η (cAt base61 0 6) * e7 +
          (c0.coeff q ^ 256 * (c0 ^ 2).coeff s * η (cAt base61 0 6) * η (cAt low6 0 7)) * h2f
      exact (mul_eq_zero.mp detEq).resolve_right ((map_ne_zero η).mpr uBYk)
    have c2 : c0.coeff 2 = 0 := by
      have h := hkill 2 4 (by decide)
      rw [sq_top c0 2 dc0] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 2 ^ 258 = 0 by linear_combination h)
    have dc1 : c0.natDegree ≤ 1 := deg_drop61 c0 1 dc0 c2
    have c1 : c0.coeff 1 = 0 := by
      have h := hkill 1 2 (by decide)
      rw [sq_top c0 1 dc1] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 1 ^ 258 = 0 by linear_combination h)
    have dc0' : c0.natDegree ≤ 0 := deg_drop61 c0 0 dc1 c1
    have c0z : c0.coeff 0 = 0 := by
      have h := hkill 0 0 (by decide)
      rw [sq_top c0 0 dc0'] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 0 ^ 258 = 0 by linear_combination h)
    apply hc0
    ext n
    rcases n with _ | _ | _ | n
    · exact c0z
    · exact c1
    · exact c2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  -- Case 2: b2 ≠ 0! Step down d = 2, 1, 0 via uBN1!
  have stepA (d : ℕ) (hd : d ≤ 2) (hb2 : b2.natDegree ≤ d) (hb1 : b1.natDegree ≤ d)
      (hc : c0.natDegree ≤ d) :
      b2.coeff d = 0 ∧ b1.coeff d = 0 ∧ c0.coeff d = 0 := by
    have atQ (q : ℕ) :
        b2.coeff q ^ 256 * b2.coeff d ^ 2 = 0 ∧
        b2.coeff q ^ 256 * c0.coeff d ^ 2 = 0 ∧
        b1.coeff q ^ 256 * c0.coeff d ^ 2 = 0 ∧
        c0.coeff q ^ 256 * c0.coeff d ^ 2 = 0 ∧
        (b2.coeff q ^ 256 * b1.coeff d ^ 2 + b1.coeff q ^ 256 * (c0.coeff d * b2.coeff d)) = 0 ∧
        b1.coeff q ^ 256 * (c0.coeff d * b1.coeff d) = 0 := by
      have hsys (ri : Fin 5) :
          (b2.coeff q ^ 256 * b2.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 0) +
          (b2.coeff q ^ 256 * c0.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 1) +
          (b1.coeff q ^ 256 * c0.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 2) +
          (c0.coeff q ^ 256 * c0.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 3) +
          (b2.coeff q ^ 256 * b1.coeff d ^ 2 + b1.coeff q ^ 256 * (c0.coeff d * b2.coeff d)) *
            η (atIndex (mat56.getD ri.val []) 4) +
          (b1.coeff q ^ 256 * (c0.coeff d * b1.coeff d)) *
            η (atIndex (mat56.getD ri.val []) 5) = 0 := by
        have hhr : rs6 ri + 2 * d < 256 := by fin_cases ri <;> dsimp only [rs6] <;> omega
        have hz := congrArg (fun f : F[X] => f.coeff (256 * q + (rs6 ri + 2 * d))) expEq
        rw [coeff_zero] at hz
        have cl {lo hi : ℕ} {P0 : F[X]} (hhi : hi ≤ 8) (hP : LinSup lo hi P0) :
            ∀ e j : ℕ, j ≤ 2 * d → P0.coeff e ≠ 0 → (e + j) % 256 = rs6 ri + 2 * d →
              e = rs6 ri ∧ j = 2 * d := by
          intro e j hj he hmod
          obtain ⟨k, _, hk, rfl⟩ := hP e he
          exact uBc3 ri ⟨d, by omega⟩ ⟨k, by omega⟩ ⟨j, by omega⟩ hj hmod
        have db2s : (b2 ^ 2).natDegree ≤ 2 * d := by rw [natDegree_pow]; omega
        have db1s : (b1 ^ 2).natDegree ≤ 2 * d := by rw [natDegree_pow]; omega
        have dc0s : (c0 ^ 2).natDegree ≤ 2 * d := by rw [natDegree_pow]; omega
        have dcb2 : (c0 * b2).natDegree ≤ 2 * d := natDegree_mul_le.trans (by omega)
        have dcb1 : (c0 * b1).natDegree ≤ 2 * d := natDegree_mul_le.trans (by omega)
        have s0 := uwf (u := b2) (v := b2 ^ 2) (P := h ^ 4) (q := q) db2s le_rfl hhr (cl (by decide) sh4)
        have s1 := uwf (u := b2) (v := c0 ^ 2) (P := y ^ 2) (q := q) dc0s le_rfl hhr (cl (by decide) sy2)
        have s2 := uwf (u := b1) (v := c0 ^ 2) (P := y) (q := q) dc0s le_rfl hhr (cl (by decide) sy1)
        have s3 := uwf (u := c0) (v := c0 ^ 2) (P := l) (q := q) dc0s le_rfl hhr (cl (by decide) sl1)
        have s4a := uwf (u := b2) (v := b1 ^ 2) (P := h ^ 2) (q := q) db1s le_rfl hhr (cl (by decide) sh2)
        have s4b := uwf (u := b1) (v := c0 * b2) (P := h ^ 2) (q := q) dcb2 le_rfl hhr (cl (by decide) sh2)
        have s5 := uwf (u := b1) (v := c0 * b1) (P := h) (q := q) dcb1 le_rfl hhr (cl (by decide) sh1)
        have bg0 : (b2 ^ 256 * d0 ^ 2).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx dd0_2 hhr (by fin_cases ri <;> dsimp only [rs6] <;> omega)
        have bg1 : (b1 ^ 256 * (c0 * d0)).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx dcd hhr (by fin_cases ri <;> dsimp only [rs6] <;> omega)
        have bg2 : (d0 ^ 256 * c0 ^ 2).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx dc0_2 hhr (by fin_cases ri <;> dsimp only [rs6] <;> omega)
        simp only [coeff_add] at hz
        rw [s0, s1, s2, s3, s4a, s4b, s5, bg0, bg1, bg2,
          sq_top b2 d hb2, sq_top b1 d hb1, sq_top c0 d hc,
          mul_top c0 b2 d hc hb2, mul_top c0 b1 d hc hb1] at hz
        simp only [add_zero] at hz
        have eval6 (k : ℕ) (hr : rs6 ri = 2 ^ k) :
            (h ^ 4).coeff (rs6 ri) = η (cAt top61 2 k) ∧
            (y ^ 2).coeff (rs6 ri) = η (cAt base61 1 k) ∧
            y.coeff (rs6 ri) = η (cAt base61 0 k) ∧
            l.coeff (rs6 ri) = η (cAt low6 0 k) ∧
            (h ^ 2).coeff (rs6 ri) = η (cAt top61 1 k) ∧
            h.coeff (rs6 ri) = η (cAt top61 0 k) := by
          rw [hr]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [h]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η top61 2 k
          · dsimp only [y]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η base61 1 k
          · dsimp only [y]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η base61 0 k
          · dsimp only [l]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η low6 0 k
          · dsimp only [h]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η top61 1 k
          · dsimp only [h]; simpa only [pow_zero, pow_one, Nat.reducePow] using uyz η top61 0 k
        fin_cases ri
        · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eval6 7 (by decide)
          dsimp only [mat56, row6, atIndex, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [e0, e1, e2, e3, e4, e5] at hz; linear_combination hz
        · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eval6 6 (by decide)
          dsimp only [mat56, row6, atIndex, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [e0, e1, e2, e3, e4, e5] at hz; linear_combination hz
        · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eval6 5 (by decide)
          dsimp only [mat56, row6, atIndex, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [e0, e1, e2, e3, e4, e5] at hz; linear_combination hz
        · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eval6 4 (by decide)
          dsimp only [mat56, row6, atIndex, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [e0, e1, e2, e3, e4, e5] at hz; linear_combination hz
        · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eval6 3 (by decide)
          dsimp only [mat56, row6, atIndex, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [e0, e1, e2, e3, e4, e5] at hz; linear_combination hz
      have syz :
          (b2.coeff q ^ 256 * c0.coeff d ^ 2) *
            (b2.coeff q ^ 256 * b1.coeff d ^ 2 + b1.coeff q ^ 256 * (c0.coeff d * b2.coeff d)) ^ 2 *
            (b1.coeff q ^ 256 * c0.coeff d ^ 2) ^ 4 +
          (b2.coeff q ^ 256 * c0.coeff d ^ 2) ^ 3 *
            (b1.coeff q ^ 256 * (c0.coeff d * b1.coeff d)) ^ 4 +
          (b2.coeff q ^ 256 * b2.coeff d ^ 2) *
            (b1.coeff q ^ 256 * c0.coeff d ^ 2) ^ 6 = 0 := by
        have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
        linear_combination
          (b2.coeff q ^ 256 * b1.coeff d ^ 2 * b1.coeff q ^ 256 * c0.coeff d * b2.coeff d *
            b2.coeff q ^ 256 * c0.coeff d ^ 2 * (b1.coeff q ^ 256 * c0.coeff d ^ 2) ^ 4 +
           b2.coeff q ^ 768 * b1.coeff q ^ 1024 * b1.coeff d ^ 4 * c0.coeff d ^ 10 +
           b2.coeff q ^ 256 * b1.coeff q ^ 1536 * b2.coeff d ^ 2 * c0.coeff d ^ 12) * h2
      exact uBN1 η _ _ _ _ _ _ hsys syz
    have hb2d : b2.coeff d = 0 := by
      have h := (atQ d).1
      rw [← pow_add] at h; exact eq_zero_of_pow_eq_zero h
    have hc0d : c0.coeff d = 0 := by
      have h := (atQ d).2.2.2.1
      rw [← pow_add] at h; exact eq_zero_of_pow_eq_zero h
    have hb1d : b1.coeff d = 0 := by
      have h := (atQ b2.natDegree).2.2.2.2.1
      rw [hb2d, mul_zero, mul_zero, add_zero] at h
      have hlc : b2.coeff b2.natDegree ^ 256 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb2z)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hlc)
    exact ⟨hb2d, hb1d, hc0d⟩
  obtain ⟨b2_2, b1_2, c0_2⟩ := stepA 2 (by decide) db2 db1 dc0
  have db2_1 := deg_drop61 b2 1 db2 b2_2
  have db1_1 := deg_drop61 b1 1 db1 b1_2
  have dc0_1 := deg_drop61 c0 1 dc0 c0_2
  obtain ⟨b2_1, b1_1, c0_1⟩ := stepA 1 (by decide) db2_1 db1_1 dc0_1
  have db2_0 := deg_drop61 b2 0 db2_1 b2_1
  have db1_0 := deg_drop61 b1 0 db1_1 b1_1
  have dc0_0 := deg_drop61 c0 0 dc0_1 c0_1
  obtain ⟨_, _, c0_0⟩ := stepA 0 (by decide) db2_0 db1_0 dc0_0
  apply hc0
  ext n
  rcases n with _ | _ | _ | n
  · exact c0_0
  · exact c0_1
  · exact c0_2
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end BitHelpers
end uADQ


end
end ProximityPrize.SubmissionBinaryLower.ucG
end
