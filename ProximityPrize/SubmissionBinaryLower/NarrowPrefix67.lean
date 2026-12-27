import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
noncomputable section
namespace Narrow61
variable {F : Type} [Field F]

section StratumAndPrice61
variable [CharP F 2]

theorem filterMul256 (i : ℕ) (p q : F[X]) :
    residue 256 i (p * q ^ 256) = residue 256 i p * q ^ 256 := by
  ext n
  rw [coeff_residue, coeff_mul, coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    · rw [z, mul_zero, mul_zero]
    obtain ⟨k, hk, _⟩ := support_pow q 8 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_left (show u % 256 = i by omega)]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    · rw [z, mul_zero]
    obtain ⟨k, hk, _⟩ := support_pow q 8 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_right (show u % 256 ≠ i by omega), zero_mul]

private theorem rootAux256 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp
    obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    by_cases eq : n % 256 = i
    · have h : residue 256 i (monomial n c) = monomial n c := by
        ext j
        by_cases k : n = j
        · subst j; simp [coeff_residue, eq]
        · simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[8]) c
      have d : z ^ 256 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z * Polynomial.X ^ (n / 256), ?_⟩
      rw [h, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, d, ← pow_mul, mul_left_comm, ← pow_add,
        show i + n / 256 * 256 = n by omega]
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      · subst j; simp [coeff_residue, eq]
      · simp [coeff_residue, coeff_monomial, k]

theorem root256 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 ∧ 256 * q.natDegree ≤ p.natDegree := by
  obtain ⟨q, e⟩ := rootAux256 i p
  refine ⟨q, e, ?_⟩
  by_cases zero : q = 0
  · simp [zero]
  have bound : (residue 256 i p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_residue, coeff_eq_zero_of_natDegree_lt hj]
  rw [e, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
    natDegree_X_pow, natDegree_pow] at bound
  omega

private theorem stratum61 {A2 A1 C0 W p h a2 a1 c0 w : F[X]} {i : ℕ}
    (dA1 : A1.natDegree ≤ 800) (dC0 : C0.natDegree ≤ 1060) (dW : W.natDegree ≤ 7075)
    (dh : h.natDegree = 32)
    (e : A2 * (h ^ 2) ^ 256 + A1 * h ^ 256 + C0 = W * p ^ 256)
    (ea2 : residue 256 i A2 = Polynomial.X ^ i * a2 ^ 256)
    (ea1 : residue 256 i A1 = Polynomial.X ^ i * a1 ^ 256)
    (ec0 : residue 256 i C0 = Polynomial.X ^ i * c0 ^ 256)
    (ew : residue 256 i W = Polynomial.X ^ i * w ^ 256)
    (da1 : 256 * a1.natDegree ≤ A1.natDegree)
    (dc0 : 256 * c0.natDegree ≤ C0.natDegree)
    (dw : 256 * w.natDegree ≤ W.natDegree) :
    a2 * h ^ 2 + a1 * h + c0 = w * p ∧
    w ^ 256 * A2 = W * a2 ^ 256 ∧
    w ^ 256 * A1 = W * a1 ^ 256 ∧
    w ^ 256 * C0 = W * c0 ^ 256 := by
  have sm := congrArg (residue 256 i) e
  rw [residue_add, residue_add, filterMul256, filterMul256, filterMul256,
    ea2, ea1, ec0, ew, mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add] at sm
  have s := mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R := F))) sm
  have r : a2 * h ^ 2 + a1 * h + c0 = w * p := by
    have pe : (a2 * h ^ 2 + a1 * h + c0) ^ (2 ^ 8) = (w * p) ^ (2 ^ 8) := by
      rw [add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2, mul_pow, mul_pow, mul_pow]
      exact s
    have z : (a2 * h ^ 2 + a1 * h + c0 - w * p) ^ (2 ^ 8) = 0 := by
      rw [sub_pow_char_pow _ _ 8, pe, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  have id : (w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256 +
      (w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 +
      (w ^ 256 * C0 - W * c0 ^ 256) = 0 := by
    linear_combination w ^ 256 * e - W * s
  have hn : h ≠ 0 := by intro zz; rw [zz, natDegree_zero] at dh; omega
  have dmid : ((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256).natDegree ≤ 16067 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow, dh]
    have d1 : (w ^ 256 * A1 - W * a1 ^ 256).natDegree ≤ 7875 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
      · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
    omega
  have dlo : (w ^ 256 * C0 - W * c0 ^ 256).natDegree ≤ 8135 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
    · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
  have t2 : w ^ 256 * A2 = W * a2 ^ 256 := by
    by_contra hne
    have top : 16384 ≤ ((w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256).natDegree := by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ (pow_ne_zero _ hn)),
        natDegree_pow, natDegree_pow, dh]
      omega
    have eq1 : (w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256 =
        -((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 + (w ^ 256 * C0 - W * c0 ^ 256)) := by
      linear_combination id
    rw [eq1, natDegree_neg] at top
    have ub := (natDegree_add_le _ _).trans (max_le dmid (dlo.trans (by decide)))
    omega
  rw [t2, sub_self, zero_mul, zero_add] at id
  have t1 : w ^ 256 * A1 = W * a1 ^ 256 := by
    by_contra hne
    have top : 8192 ≤ ((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256).natDegree := by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ hn), natDegree_pow, dh]
      omega
    have eq1 : (w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 = -(w ^ 256 * C0 - W * c0 ^ 256) := by
      linear_combination id
    rw [eq1, natDegree_neg] at top
    omega
  rw [t1, sub_self, zero_mul, zero_add] at id
  exact ⟨r, t2, t1, sub_eq_zero.mp id⟩

theorem projected61 [PerfectRing F 2] (η : BF64 →+* F)
    {A2 A1 A0 B2 B1 B0 W p e U : F[X]}
    (dA2 : A2.natDegree ≤ 670) (dA1 : A1.natDegree ≤ 670) (dA0 : A0.natDegree ≤ 670)
    (dB2 : B2.natDegree ≤ 670) (dB1 : B1.natDegree ≤ 670) (dB0 : B0.natDegree ≤ 670)
    (lo : 9984 ≤ U.natDegree) (wn : W ≠ 0) (en : e ≠ 0)
    (e1 : A2 * (linear η high6) ^ 2 + A1 * linear η high6 + A0 = W * e ^ 256)
    (e2 : B2 * (linear η high6) ^ 2 + B1 * linear η high6 + B0 = W * U)
    (eu : U = linear η low6 * e ^ 256 + p ^ 256)
    (mix : B2 * p ^ 2 + B1 * e * p + B0 * e ^ 2 = 0) : False := by
  have un : U ≠ 0 := by intro zu; rw [zu, natDegree_zero] at lo; omega
  have dHi : (linear η high6).natDegree ≤ 8192 := linear_degree_le η high6 13 (by decide)
  have dW : W.natDegree ≤ 7070 := by
    have dl : (B2 * (linear η high6) ^ 2 + B1 * linear η high6 + B0).natDegree ≤ 17054 := by
      apply (natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
      · exact natDegree_mul_le.trans (by omega)
    rw [e2, natDegree_mul wn un] at dl
    omega
  let y := linear η base61
  let h := linear η top61
  let l := linear η low6
  have dy : y.natDegree ≤ 128 := linear_degree_le η base61 7 (by decide)
  have dh : h.natDegree = 32 := linear_degree η top61 5 (by decide) (by decide +kernel)
  have dl : l.natDegree ≤ 128 := linear_degree_le η low6 7 (by decide)
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hHi2 : (linear η high6) ^ 2 = y ^ 2 + (h ^ 2) ^ 256 := by
    rw [split61 η, add_pow_char]; ring
  let C0 := A0 + A1 * y + A2 * y ^ 2
  let B2' := B2 + l * A2
  let B1' := B1 + l * A1
  let D0 := B0 + l * A0 + B1' * y + B2' * y ^ 2
  have dC0 : C0.natDegree ≤ 926 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dB2' : B2'.natDegree ≤ 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dB1' : B1'.natDegree ≤ 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dD0 : D0.natDegree ≤ 1054 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have eq1 : A2 * (h ^ 2) ^ 256 + A1 * h ^ 256 + C0 = W * e ^ 256 := by
    rw [hHi2, split61 η] at e1
    unfold C0; change A2 * (y ^ 2 + (h ^ 2) ^ 256) + A1 * (y + h ^ 256) + A0 = W * e ^ 256 at e1
    linear_combination e1
  have eq2 : B2' * (h ^ 2) ^ 256 + B1' * h ^ 256 + D0 = W * p ^ 256 := by
    rw [hHi2, split61 η, eu] at e2
    change B2 * (y ^ 2 + (h ^ 2) ^ 256) + B1 * (y + h ^ 256) + B0 = W * (l * e ^ 256 + p ^ 256) at e2
    unfold B2' B1' D0
    linear_combination e2 + l * eq1 + (l * W * e ^ 256) * h2F
  by_cases hA : A2 = 0 ∧ A1 = 0
  · -- Subcase A2 = A1 = 0! Then A0 = W * e^256 => A0 ≠ 0!
    obtain ⟨hA2, hA1⟩ := hA
    rw [hA2, hA1, zero_mul, zero_mul, zero_add, zero_add] at e1
    have hA0n : A0 ≠ 0 := by
      intro z; rw [z] at e1
      exact mul_ne_zero wn (pow_ne_zero 256 en) e1.symm
    let i := A0.natDegree % 256
    obtain ⟨c0, ec0, dc0⟩ := root256 i A0
    obtain ⟨b2, eb2, db2⟩ := root256 i B2
    obtain ⟨b1, eb1, db1⟩ := root256 i B1
    obtain ⟨d0, ed0, dd0⟩ := root256 i D0
    obtain ⟨w, ew, dw⟩ := root256 i W
    have hc0n : c0 ≠ 0 := by
      intro z
      have top : A0.coeff A0.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hA0n
      have eqc : (residue 256 i A0).coeff A0.natDegree = A0.coeff A0.natDegree := by
        rw [coeff_residue, ite_eq_left rfl]
      rw [ec0, z, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero, coeff_zero] at eqc
      exact top eqc.symm
    have eq1' : (0 : F[X]) * (h ^ 2) ^ 256 + 0 * h ^ 256 + A0 = W * e ^ 256 := by simpa using e1
    have hres0 : residue 256 i 0 = Polynomial.X ^ i * (0 : F[X]) ^ 256 := by
      ext n; simp [coeff_residue]
    obtain ⟨x1, _, _, x4⟩ := stratum61 (by simp) (by omega) (by omega) dh eq1'
      hres0 hres0 ec0 ew (by simp) dc0 dw
    have hB2' : B2' = B2 := by simp [B2', hA2]
    have hB1' : B1' = B1 := by simp [B1', hA1]
    rw [hB2', hB1'] at eq2
    obtain ⟨y1, y2, y3, y4⟩ := stratum61 (by omega) (by omega) (by omega) dh eq2
      eb2 eb1 ed0 ew db1 dd0 dw
    have hwe : c0 = w * e := by simpa using x1
    have hD0_eq : D0 = B0 + l * A0 + B1 * y + B2 * y ^ 2 := by simp [D0, hB1', hB2']
    have dD0' : D0.natDegree ≤ 926 := by
      rw [hD0_eq]
      apply (natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
      · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have hrel :
        b2 ^ 256 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 +
        b1 ^ 256 * c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) +
        (d0 ^ 256 + l * c0 ^ 256) * c0 ^ 2 = 0 := by
      have hsq : (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 = w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) := by
        rw [y1, hwe, add_pow_char]; ring
      have hce : c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) = w ^ 2 * (e * p + y * e ^ 2) := by
        rw [y1, hwe]; ring
      have hc2 : c0 ^ 2 = w ^ 2 * e ^ 2 := by rw [hwe]; ring
      rw [hsq, mul_assoc (b1 ^ 256), hce, hc2]
      apply mul_left_cancel₀ wn
      linear_combination w ^ 2 * w ^ 256 * mix
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * y2
        - w ^ 2 * (e * p + y * e ^ 2) * y3
        - w ^ 2 * e ^ 2 * y4
        - w ^ 2 * l * e ^ 2 * x4
        + w ^ 2 * e ^ 2 * w ^ 256 * hD0_eq
        + (w ^ 2 * w ^ 256 * (B2 * y ^ 2 * e ^ 2 + B1 * y * e ^ 2 + l * A0 * e ^ 2)) * h2F
    exact a2a1_zero_obstruction η (by omega) (by omega) (by omega) (by omega) hc0n hrel
  · -- General case: A2 ≠ 0 ∨ A1 ≠ 0!
    let T := if A2 = 0 then A1 else A2
    have hTn : T ≠ 0 := by unfold T; split <;> tauto
    let i := T.natDegree % 256
    obtain ⟨a2, ea2, da2⟩ := root256 i A2
    obtain ⟨a1, ea1, da1⟩ := root256 i A1
    obtain ⟨c0, ec0, dc0⟩ := root256 i C0
    obtain ⟨b2, eb2, db2⟩ := root256 i B2'
    obtain ⟨b1, eb1, db1⟩ := root256 i B1'
    obtain ⟨d0, ed0, dd0⟩ := root256 i D0
    obtain ⟨w, ew, dw⟩ := root256 i W
    have hnz : a2 ≠ 0 ∨ a1 ≠ 0 := by
      by_contra! z
      have top : T.coeff T.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hTn
      have eqc : (residue 256 i T).coeff T.natDegree = T.coeff T.natDegree := by
        rw [coeff_residue, ite_eq_left rfl]
      have tr : residue 256 i T = 0 := by
        unfold T; split
        · rw [ea1, z.2, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
        · rw [ea2, z.1, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      rw [tr, coeff_zero] at eqc
      exact top eqc.symm
    obtain ⟨x1, x2, x3, x4⟩ := stratum61 (by omega) (by omega) (by omega) dh eq1
      ea2 ea1 ec0 ew da1 dc0 dw
    obtain ⟨y1, y2, y3, y4⟩ := stratum61 (by omega) (by omega) (by omega) dh eq2
      eb2 eb1 ed0 ew db1 dd0 dw
    have hrel :
        (b2 ^ 256 + l * a2 ^ 256) * ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) ^ 2 +
        (b1 ^ 256 + l * a1 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) *
          ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) +
        (d0 ^ 256 + l * c0 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) ^ 2 = 0 := by
      rw [x1, y1]
      apply mul_left_cancel₀ wn
      have hsq : (w * p + y * (w * e)) ^ 2 = w ^ 2 * p ^ 2 + y ^ 2 * w ^ 2 * e ^ 2 := by
        rw [add_pow_char]; ring
      rw [hsq]
      linear_combination w ^ 2 * w ^ 256 * mix
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * (y2 + l * x2)
        - w ^ 2 * (e * p + y * e ^ 2) * (y3 + l * x3)
        - w ^ 2 * e ^ 2 * (y4 + l * x4)
        + (w ^ 2 * w ^ 256 * (B2 * y ^ 2 * e ^ 2 + B1 * y * e ^ 2 +
            l * A2 * p ^ 2 + 2 * l * A2 * y ^ 2 * e ^ 2 +
            l * A1 * e * p + 2 * l * A1 * y * e ^ 2 + l * A0 * e ^ 2)) * h2F
    exact general_obstruction η (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hnz hrel

variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear

private theorem mix61 (f : Frame S 256 8192 Hi Lo p)
    (de : S.e.natDegree ≤ 67) (dp : p.natDegree ≤ 67) (lo : 9984 ≤ S.U.natDegree)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 670) / 5))
    {B2 B1 B0 W : F[X]} (dB2 : B2.natDegree ≤ 670) (dB1 : B1.natDegree ≤ 670) (dB0 : B0.natDegree ≤ 670)
    (e2 : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U) :
    B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2 = 0 := by
  by_contra n
  apply no
  refine ⟨1, by decide, B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2, n, ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans_lt
    refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_pow]; omega)
    · exact natDegree_mul_le.trans_lt (Nat.add_le_add natDegree_mul_le le_rfl |>.trans_lt (by omega))
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_pow]; omega)
  · intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    have z : B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2 =
        S.J * (B2 * S.J + B1 * S.e) + W * S.e ^ 2 * S.U := by
      rw [f.ej]
      linear_combination S.e ^ 2 * e2 - (B2 * Hi * S.e * p + B2 * Hi ^ 2 * S.e ^ 2 + B1 * Hi * S.e ^ 2) * h2F
    rw [nil, add_zero, z, map_add, map_mul, map_mul]
    have hv : (eval₂RingHom σ x) S.J = 0 := hJ
    have hu : (eval₂RingHom σ x) S.U = 0 := hU
    rw [hv, hu, zero_mul, mul_zero, add_zero]

private theorem narrow61 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 ≤ S.U.natDegree) (de : S.e.natDegree ≤ 67) (dp : p.natDegree ≤ 67)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 670) / 5))
    {A2 A1 A0 B2 B1 B0 : F[X]}
    (dA2 : A2.natDegree ≤ 670) (dA1 : A1.natDegree ≤ 670) (dA0 : A0.natDegree ≤ 670)
    (dB2 : B2.natDegree ≤ 670) (dB1 : B1.natDegree ≤ 670) (dB0 : B0.natDegree ≤ 670)
    (eq : (A2 * Hi ^ 2 + A1 * Hi + A0) * S.U = (B2 * Hi ^ 2 + B1 * Hi + B0) * S.e ^ S.ℓ) :
    A2 = 0 ∧ A1 = 0 ∧ A0 = 0 ∧ B2 = 0 ∧ B1 = 0 ∧ B0 = 0 := by
  have ex : S.e ^ S.ℓ ∣ A2 * Hi ^ 2 + A1 * Hi + A0 :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨B2 * Hi ^ 2 + B1 * Hi + B0, by rw [eq, mul_comm]⟩
  obtain ⟨W, hw⟩ := ex
  rw [mul_comm (S.e ^ S.ℓ)] at hw
  have hx : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U := by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [← eq, hw]; ring
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  by_cases wn : W = 0
  · have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree ≤ 670) (d1 : a1.natDegree ≤ 670) (d0 : a0.natDegree ≤ 670)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
      have ha2 : a2 = 0 := by
        by_contra nz
        have top : 16384 ≤ (a2 * Hi ^ 2).natDegree := by
          rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
        have rest : (a1 * Hi + a0).natDegree ≤ 8862 :=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
        have hlt : (a1 * Hi + a0).natDegree < (a2 * Hi ^ 2).natDegree := by omega
        have d' := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [show a2 * Hi ^ 2 + (a1 * Hi + a0) = 0 by linear_combination he, natDegree_zero] at d'
        omega
      rw [ha2, zero_mul, zero_add] at he
      have ha1 : a1 = 0 := by
        by_contra nz
        have hlt : a0.natDegree < (a1 * Hi).natDegree := by rw [natDegree_mul nz nh, dh]; omega
        have d' := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [he, natDegree_zero, natDegree_mul nz nh, dh] at d'
        omega
      rw [ha1, zero_mul, zero_add] at he
      exact ⟨ha2, ha1, he⟩
    rw [wn, zero_mul] at hw hx
    obtain ⟨a2, a1, a0⟩ := low A2 A1 A0 dA2 dA1 dA0 hw
    obtain ⟨b2, b1, b0⟩ := low B2 B1 B0 dB2 dB1 dB0 hx
    exact ⟨a2, a1, a0, b2, b1, b0⟩
  rw [f.len] at hw
  exact False.elim (projected61 η dA2 dA1 dA0 dB2 dB1 dB0 lo wn f.en hw hx
    (by rw [f.eu, f.len]) (mix61 η f de dp lo no dB2 dB1 dB0 hx))

theorem price61 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 17152) :
    Cut S ((16384 + S.U.natDegree + 670) / 5) := by
  have t := f.top
  have de : S.e.natDegree ≤ 67 := by omega
  have dp : p.natDegree ≤ 67 := by omega
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
  have ax := f.hiAxis61 dh (by decide) 67 (by omega)
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin 671) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * 67 + 670) (B z) := by
    have p1 : Packed S 2 0 (2 * 67) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 16384 + S.U.natDegree + 670 := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin 671 → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let r (i : Fin 3) (j : Bool) : F[X] := row (fun t => w (i, j, t))
    have eq : (∑ z, C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool]
      have mk (i : Fin 3) (j : Bool) :
          (∑ t : Fin 671, C (w (i, j, t)) * B (i, j, t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j := by
        unfold r row
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      simp only [mk, pick, ite_true, Bool.false_eq_true, ite_false,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    intro z
    rw [eq] at z
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 670 := row_deg _
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := narrow61 η f lo de dp no
      (rd 2 true) (rd 1 true) (rd 0 true) (rd 2 false) (rd 1 false) (rd 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h2F)
    have zr : ∀ (i : Fin 3) (j : Bool), r i j = 0 := by
      intro i j
      fin_cases i <;> cases j
      · exact b0
      · exact a0
      · exact b1
      · exact a1
      · exact b2
      · exact a2
    apply hn
    funext ⟨i, j, t⟩
    exact row_zero _ (zr i j) t
  have count : (2 * 67 + 670 + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin 671) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide
  obtain ⟨q, hq, dq, cut⟩ := interpolateWith S B 2 S.ℓ (2 * 67 + 670) 5 _ pk top ind
    (by rw [f.len]; decide) count
  exact no ⟨5, by decide, q, hq, by omega, cut⟩

end StratumAndPrice61
end Narrow61

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
