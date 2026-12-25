import ProximityPrize.SubmissionBinaryLower.Narrow61Base
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option linter.all false

set_option Elab.async false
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

private theorem filterMul256 (i : ℕ) (p q : F[X]) :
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

private theorem root256 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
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
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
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
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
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

private def cert61 : Pole53.Certificate 7 1 high6 :=
  ⟨[elt 2562227299748795566],
   [elt 7162794615518869917], by decide, by decide, by decide +kernel, by decide +kernel⟩

private theorem separate64_61 (y : ℕ) (lo : 3200 ≤ y) (dy : 256 ∣ y) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' ≤ 1) : j ≤ j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v ≤ 2 := by
      by_contra! bad
      have bound : 3 * 3200 ≤ v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 ≤ v := by omega
    interval_cases v <;> omega
  rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
  simp only [Nat.mul_zero, add_zero] at eq
  have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

private theorem special6b61 (f : Frame S 256 8192 Hi Lo p)
    (e : S.e.natDegree = 0) (dy : S.U.natDegree = 8192) : Cut S 4743 := by
  have t := f.top
  have dt : S.U.natDegree = 256 * S.e.natDegree + 8192 := by omega
  have cc : 0 + max 0 p.natDegree ≤ 32 := by omega
  obtain ⟨_, v⟩ := f.axes e (T := 8192) (by omega) cc
  obtain ⟨V, lo, rg, w⟩ := step6big η f e cc (by omega) dt
  by_cases small : V < 256
  · apply Uniform53.relax (u := 4255) _ (by decide)
    apply grid v w (flat S) 1 1 0 63 2 _ (by decide) (by rw [f.len]; decide)
    · rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
      dsimp only at eq
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      have hj' : j'.val = 0 ∨ j'.val = 1 := by omega
      rcases hj with hj | hj <;> rcases hj' with hj' | hj' <;>
        simp only [hj, hj'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  apply grid v w (flat S) 10 1 0 255 19 _ (by decide) (by rw [f.len]; decide)
  · rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
    dsimp only at eq
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    have hj' : j'.val = 0 ∨ j'.val = 1 := by omega
    rcases hj with hj | hj <;> rcases hj' with hj' | hj' <;>
      simp only [hj, hj'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem dualLayers1 (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree ≤ k → A0.natDegree ≤ k →
      S.U ∣ A1 * Hi + A0 → A1 = 0 ∧ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have e0 : Packed S 1 0 c (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c Hi := by
    refine ⟨here S.e * C Hi - here p, ?_, ?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc
      apply max_le_max _ (here_deg p)
      exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C Hi).le)
    intro R _ _ σ x y nil hJ hU he
    rw [f.ej, eval₂_add, eval₂_mul] at hJ
    simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
    change S.e.eval₂ σ x * ((Hi).eval₂ σ (x + y)) = _
    rw [f.high R σ x y]
    linear_combination hJ
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 ∨ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree ≤ k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val ≤ 1 := by omega
    have d2 : z.2.2.val ≤ k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree ≤ z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree ≤ (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) → F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 ∧ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have mk (b : Fin 2) :
          (∑ t : Fin (k + 1), C (w (j, b, t)) * B (j, b, t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val) := by
        unfold rA row
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      rw [mk 0, mk 1]
      unfold W; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
    have z := Pole53.layers f.un f.redU n W hpass hsum
    apply ne
    funext ⟨j, b, t⟩
    obtain ⟨h1, h0⟩ := hW j (by rw [z j]; exact dvd_zero _)
    fin_cases b
    · exact row_zero _ h0 t
    · exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using count
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top inj (by rw [f.len]; exact low) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

private theorem dualLayers1_deg (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (hk : k < 8192)
    (gap : 8192 + k < S.U.natDegree)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1))) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  apply dualLayers1 η f k c n r M cc pos low high count
  intro A1 A0 d1 d0 hd
  have hz : A1 * Hi + A0 = 0 := by
    by_contra hnz
    have hle := natDegree_le_of_dvd hd hnz
    have htop : (A1 * Hi + A0).natDegree ≤ 8192 + k :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
    omega
  have ha1 : A1 = 0 := by
    by_contra hnz
    have hlt : A0.natDegree < (A1 * Hi).natDegree := by rw [natDegree_mul hnz nh, dh]; omega
    have d' := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hz, natDegree_zero, natDegree_mul hnz nh, dh] at d'
    omega
  rw [ha1, zero_mul, zero_add] at hz
  exact ⟨ha1, hz⟩

private theorem res_small {P : F[X]} {i : ℕ} (hi : i < 256) (hP : P.natDegree < 256 + i) :
    residue 256 i P = Polynomial.X ^ i * C (P.coeff i) := by
  ext n
  rw [coeff_residue, coeff_X_pow_mul']
  by_cases hn : n = i
  · subst hn; simp [Nat.mod_eq_of_lt hi]
  · split_ifs with h1 h2
    · have hgt : P.natDegree < n := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_C, ite_eq_right (by omega)]
    · have hgt : P.natDegree < n := by omega
      exact coeff_eq_zero_of_natDegree_lt hgt
    · rw [coeff_C, ite_eq_right (by omega)]
    · rfl

private theorem pass8320 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (hU : S.U.natDegree = 8320) {A1 A0 : F[X]} (d1 : A1.natDegree ≤ 191) (d0 : A0.natDegree ≤ 191)
    (dv : S.U ∣ A1 * Hi + A0) : A1 = 0 ∧ A0 = 0 := by
  have dhHi : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have nhHi : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dhHi; omega
  obtain ⟨Q, hQ⟩ := dv
  rw [mul_comm S.U Q] at hQ
  by_cases hQz : Q = 0
  · rw [hQz, zero_mul] at hQ
    have ha1 : A1 = 0 := by
      by_contra hnz
      have hlt : A0.natDegree < (A1 * Hi).natDegree := by rw [natDegree_mul hnz nhHi, dhHi]; omega
      have d' := natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hQ, natDegree_zero, natDegree_mul hnz nhHi, dhHi] at d'
      omega
    rw [ha1, zero_mul, zero_add] at hQ
    exact ⟨ha1, hQ⟩
  exfalso
  have dQ : Q.natDegree ≤ 63 := by
    have htop : (A1 * Hi + A0).natDegree ≤ 8383 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
    rw [hQ, natDegree_mul hQz f.un, hU] at htop
    omega
  have de32 : S.e.natDegree = 32 := by have := f.top; omega
  let y := linear η base61
  let h := linear η top61
  let l := linear η low6
  have dy : y.natDegree ≤ 128 := linear_degree_le η base61 7 (by decide)
  have dh : h.natDegree = 32 := linear_degree η top61 5 (by decide) (by decide +kernel)
  have dl : l.natDegree = 128 := linear_degree η low6 7 (by decide) (by decide +kernel)
  have nh : h ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  have nl : l ≠ 0 := by intro z; rw [z, natDegree_zero] at dl; omega
  have dQl : (Q * l).natDegree = Q.natDegree + 128 := by rw [natDegree_mul hQz nl, dl]
  have dAY : (A0 + A1 * y).natDegree ≤ 319 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have eq : A1 * h ^ 256 + (A0 + A1 * y) = (Q * l) * S.e ^ 256 + Q * p ^ 256 := by
    rw [split61 η, f.eu, f.len] at hQ
    change A1 * (y + h ^ 256) + A0 = Q * (l * S.e ^ 256 + p ^ 256) at hQ
    linear_combination hQ
  let rt (c : F) : F := ((frobeniusEquiv F 2).symm^[8]) c
  have hrt (c : F) : (rt c) ^ 256 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
  have hCrt (c : F) : C c = (C (rt c)) ^ 256 := by rw [← map_pow, hrt]
  have cancel256 (u v : F[X]) (hp : u ^ 256 = v ^ 256) : u = v := by
    have z : (u - v) ^ (2 ^ 8) = 0 := by
      rw [sub_pow_char_pow _ _ 8]
      exact sub_eq_zero.mpr hp
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  -- Step 1: residue at i = (Q * l).natDegree in [128, 191] -> e = C lam * h + C mu
  let i := (Q * l).natDegree
  have hi_lo : 128 ≤ i := by omega
  have hi_hi : i ≤ 191 := by omega
  have hQ_i : Q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have sm_i := congrArg (residue 256 i) eq
  rw [residue_add] at sm_i
  conv_rhs at sm_i => rw [residue_add]
  rw [filterMul256, filterMul256, filterMul256,
    res_small (by omega) (by omega), res_small (by omega) (by omega),
    res_small (by omega) (by omega), res_small (by omega) (by omega),
    hQ_i, map_zero, mul_zero, zero_mul, add_zero] at sm_i
  rw [mul_assoc, mul_assoc, ← mul_add] at sm_i
  have si := mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R := F))) sm_i
  have he_lin : C (rt (A1.coeff i)) * h + C (rt ((A0 + A1 * y).coeff i)) =
      C (rt ((Q * l).coeff i)) * S.e := by
    apply cancel256
    rw [show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow,
      show (2 ^ 8 : ℕ) = 256 by decide, ← hCrt, ← hCrt, ← hCrt]
    exact si
  have hQl_ne : (Q * l).coeff i ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero hQz nl)
  have hu_ne : rt ((Q * l).coeff i) ≠ 0 := fun hz =>
    hQl_ne (by rw [← hrt ((Q * l).coeff i), hz, zero_pow (by decide : (256 : ℕ) ≠ 0)])
  let lam := rt (A1.coeff i) / rt ((Q * l).coeff i)
  let mu := rt ((A0 + A1 * y).coeff i) / rt ((Q * l).coeff i)
  have he_eq : S.e = C lam * h + C mu := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hu_ne)
    rw [← he_lin, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    simp [lam, mu, mul_div_cancel₀ _ hu_ne]
  have hlam_ne : lam ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul, zero_add] at he_eq
    have : S.e.natDegree = 0 := by rw [he_eq]; exact natDegree_C _
    omega
  -- Step 2: residue at k = Q.natDegree <= 63 -> p = C rho * h + r (deg r <= 1)
  let k := Q.natDegree
  have hk_hi : k ≤ 63 := dQ
  obtain ⟨c0, ec0, dc0⟩ := root256 k (A0 + A1 * y)
  have dc0' : c0.natDegree ≤ 1 := by omega
  have sm_k := congrArg (residue 256 k) eq
  rw [residue_add] at sm_k
  conv_rhs at sm_k => rw [residue_add]
  rw [filterMul256, filterMul256, filterMul256,
    res_small (by omega) (by omega), ec0,
    res_small (by omega) (by omega), res_small (by omega) (by omega)] at sm_k
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add] at sm_k
  have sk := mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := F))) sm_k
  have hp_lin : C (rt (A1.coeff k)) * h + c0 =
      C (rt ((Q * l).coeff k)) * S.e + C (rt (Q.coeff k)) * p := by
    apply cancel256
    rw [show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2,
      mul_pow, mul_pow, mul_pow, show (2 ^ 8 : ℕ) = 256 by decide, ← hCrt, ← hCrt, ← hCrt]
    exact sk
  have hQk_ne : Q.coeff k ≠ 0 := leadingCoeff_ne_zero.mpr hQz
  have hv_ne : rt (Q.coeff k) ≠ 0 := fun hz =>
    hQk_ne (by rw [← hrt (Q.coeff k), hz, zero_pow (by decide : (256 : ℕ) ≠ 0)])
  let rho := (rt (A1.coeff k) - rt ((Q * l).coeff k) * lam) / rt (Q.coeff k)
  let r : F[X] := C ((rt (Q.coeff k))⁻¹) * (c0 - C (rt ((Q * l).coeff k) * mu))
  have dr : r.natDegree ≤ 1 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact (natDegree_sub_le _ _).trans (max_le dc0' (by rw [natDegree_C]; omega)))
  have hp_eq : p = C rho * h + r := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hv_ne)
    have hmul : C (rt (Q.coeff k)) * r = c0 - C (rt ((Q * l).coeff k) * mu) := by
      unfold r
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv_ne, map_one, one_mul]
    rw [mul_add, hmul, ← mul_assoc, ← map_mul]
    simp only [rho, mul_div_cancel₀ _ hv_ne]
    rw [he_eq] at hp_lin
    simp only [map_sub, map_mul]
    linear_combination -hp_lin
  -- Step 3: substitute e and p into eq -> split off h^256 (deg 8192 > 319)
  have he256 : S.e ^ 256 = C (lam ^ 256) * h ^ 256 + C (mu ^ 256) := by
    rw [he_eq, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_pow, ← map_pow, ← map_pow]
  have hp256 : p ^ 256 = C (rho ^ 256) * h ^ 256 + r ^ 256 := by
    rw [hp_eq, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_pow, ← map_pow]
  rw [he256, hp256] at eq
  have hsplit : (A1 - Q * (C (lam ^ 256) * l + C (rho ^ 256))) * h ^ 256 =
      Q * (C (mu ^ 256) * l + r ^ 256) - (A0 + A1 * y) := by
    linear_combination eq
  have drhs : (Q * (C (mu ^ 256) * l + r ^ 256) - (A0 + A1 * y)).natDegree ≤ 319 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) dAY
    have d1' : (C (mu ^ 256) * l + r ^ 256).natDegree ≤ 256 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega))
        (by rw [natDegree_pow]; omega))
    omega
  have hA1_eq : A1 = Q * (C (lam ^ 256) * l + C (rho ^ 256)) := by
    apply sub_eq_zero.mp
    by_contra hne
    have hlhs : 8192 ≤ ((A1 - Q * (C (lam ^ 256) * l + C (rho ^ 256))) * h ^ 256).natDegree := by
      rw [natDegree_mul hne (pow_ne_zero _ nh), natDegree_pow, dh]; omega
    rw [hsplit] at hlhs
    omega
  rw [hA1_eq, sub_self, zero_mul] at hsplit
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  let P : F[X] := C (lam ^ 256) * (l * y) + C (rho ^ 256) * y + C (mu ^ 256) * l + r ^ 256
  have hA0_eq : A0 = Q * P := by
    unfold P
    linear_combination hsplit -
      (Q * (C (lam ^ 256) * l * y + C (rho ^ 256) * y)) * h2F
  have hr192 : (r ^ 256).coeff 192 = 0 := by
    by_contra hnz
    obtain ⟨m, hm, _⟩ := support_pow r 8 192 (by simpa using hnz)
    omega
  have hP192 : P.coeff 192 = lam ^ 256 * (l * y).coeff 192 := by
    unfold P
    rw [coeff_add, coeff_add, coeff_add, hr192, add_zero,
      coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show l.natDegree < 192 by omega), mul_zero, add_zero,
      coeff_eq_zero_of_natDegree_lt (show y.natDegree < 192 by omega), mul_zero, add_zero]
  have hPne192 : P.coeff 192 ≠ 0 := by
    rw [hP192]
    exact mul_ne_zero (pow_ne_zero 256 hlam_ne) (ly_coeff192_ne_zero η)
  have hPn : P ≠ 0 := fun hz => hPne192 (by rw [hz, coeff_zero])
  have hPdeg : 192 ≤ P.natDegree := le_natDegree_of_ne_zero hPne192
  have hA0deg : 192 ≤ A0.natDegree := by
    rw [hA0_eq, natDegree_mul hQz hPn]; omega
  omega

private theorem price61_hi (f : Frame S 256 8192 Hi Lo p)
    (lo : 17280 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 17536) :
    Cut S ((16384 + S.U.natDegree + 710) / 5) := by
  have t := f.top
  have de : S.e.natDegree ≤ 68 := by omega
  have dp : p.natDegree ≤ 68 := by omega
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  have ax := f.hiAxis61 dh (by decide) 68 (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin 711) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * 68 + 710) (B z) := by
    have p1 : Packed S 2 0 (2 * 68) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 16384 + S.U.natDegree + 710 := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree ≤ 710) (d1 : a1.natDegree ≤ 710) (d0 : a0.natDegree ≤ 710)
      (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
    have ha2 : a2 = 0 := by
      by_contra nz
      have top' : 16384 ≤ (a2 * Hi ^ 2).natDegree := by
        rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
      have rest : (a1 * Hi + a0).natDegree ≤ 8902 :=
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
  have ind (w : Fin 3 × Bool × Fin 711 → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let r (i : Fin 3) (j : Bool) : F[X] := row (fun t => w (i, j, t))
    have eq : (∑ z, C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool]
      have mk (i : Fin 3) (j : Bool) :
          (∑ t : Fin 711, C (w (i, j, t)) * B (i, j, t)) =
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
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 710 := row_deg _
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    have eq' : (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U =
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ := by
      linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h2F
    have ex : S.U ∣ r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false :=
      f.redU.dvd_of_dvd_mul_right ⟨r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true, by rw [← eq', mul_comm]⟩
    have hb0 : r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false = 0 := by
      by_contra hnz
      have hle := natDegree_le_of_dvd ex hnz
      have htop : (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false).natDegree ≤ 17094 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans (by rw [natDegree_pow, dh]; have := rd 2 false; omega))
          (natDegree_mul_le.trans (by have := rd 1 false; omega)))) (by have := rd 0 false; omega))
      omega
    rw [hb0, zero_mul] at eq'
    have ha0 : r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true = 0 :=
      (mul_eq_zero.mp eq').resolve_right f.un
    obtain ⟨a2, a1, a0⟩ := low _ _ _ (rd 2 true) (rd 1 true) (rd 0 true) ha0
    obtain ⟨b2, b1, b0⟩ := low _ _ _ (rd 2 false) (rd 1 false) (rd 0 false) hb0
    have zr : ∀ (i : Fin 3) (j : Bool), r i j = 0 := by
      intro i j
      match i, j with
      | ⟨0, _⟩, false => exact b0
      | ⟨0, _⟩, true => exact a0
      | ⟨1, _⟩, false => exact b1
      | ⟨1, _⟩, true => exact a1
      | ⟨2, _⟩, false => exact b2
      | ⟨2, _⟩, true => exact a2
    apply hn
    funext ⟨i, j, t⟩
    exact row_zero _ (zr i j) t
  have count : (2 * 68 + 710 + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin 711) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide
  obtain ⟨q, hq, dq, cut⟩ := interpolateWith S B 2 S.ℓ (2 * 68 + 710) 5 _ pk top ind
    (by rw [f.len]; decide) count
  exact ⟨5, by decide, q, hq, by omega, cut⟩

theorem finish_joint61 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p) {R : Finset F} (rt : B6445Zero.Joint S R) :
    3 * R.card ≤ 7180 + S.U.natDegree := by
  open B6445Zero in
  have d := f.top
  have q := f.jd
  have hd : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  by_cases small : S.U.natDegree < 3200
  · have low : R.card ≤ S.U.natDegree := by
      by_contra! h
      exact f.un (vanish_on S.U R h (fun x hx => (rt _ hx).2.1))
    omega
  by_cases le8192 : S.U.natDegree ≤ 8192
  · by_cases ep : 0 < S.e.natDegree
    · by_cases le7808 : S.U.natDegree ≤ 7808
      · have cut := Frame.poleCut53 η cert61 f hd ep 1 127 30 158 256 ((8319 + 158 * S.U.natDegree) / 256)
          (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
        have c := cut_card cut rt; omega
      · by_cases le8064 : S.U.natDegree ≤ 8064
        · have cut := Frame.poleCut53 η cert61 f hd ep 1 127 31 99 161 ((8319 + 99 * S.U.natDegree) / 161)
            (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
          have c := cut_card cut rt; omega
        · have h8192 : S.U.natDegree = 8192 := by omega
          have cut := Frame.poleCut53 η cert61 f hd ep 1 127 32 146 235 ((8319 + 146 * S.U.natDegree) / 235)
            (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
          have c := cut_card cut rt; omega
    · have e0 : S.e.natDegree = 0 := by omega
      by_cases a : S.U.natDegree = 4096
      · have c := cut_card (Uniform53.price6a η f (by omega) (by omega)) rt; omega
      by_cases b : S.U.natDegree = 8192
      · have c := cut_card (special6b61 η f e0 b) rt; omega
      have cc : 0 + max 0 p.natDegree ≤ 32 := by omega
      obtain ⟨u, v⟩ := f.axes e0 (T := S.U.natDegree) (by omega) cc
      have cut : Cut S ((8447 + 16 * S.U.natDegree) / 29) := by
        apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len]; decide)
        · exact separate64_61 _ (by omega) (by omega) a b
        · omega
        · decide
      have c := cut_card cut rt; omega
  by_cases eq8320 : S.U.natDegree = 8320
  · have cut := dualLayers1 η f 191 32 149 256 4875 (by omega) (by decide) (by decide)
      (by omega) (by decide) (fun A1 A0 d1 d0 hd => pass8320 η f eq8320 d1 d0 hd)
    have c := cut_card cut rt; omega
  by_cases le8960 : S.U.natDegree ≤ 8960
  · have cut := dualLayers1_deg η f 255 35 146 256 ((8447 + 146 * S.U.natDegree) / 256)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c := cut_card cut rt; omega
  by_cases le9856 : S.U.natDegree ≤ 9856
  · have cut := dualLayers1_deg η f 895 38 134 256 ((9087 + 134 * S.U.natDegree) / 256)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c := cut_card cut rt; omega
  by_cases le17152 : S.U.natDegree ≤ 17152
  · have c := cut_card (price61 η f (by omega) le17152) rt; omega
  by_cases le17536 : S.U.natDegree ≤ 17536
  · have c := cut_card (price61_hi η f (by omega) le17536) rt; omega
  have hi : R.card ≤ S.J.natDegree := by
    by_contra! h
    exact f.jn (vanish_on S.J R h (fun x hx => (rt _ hx).1))
  omega

end StratumAndPrice61
end Narrow61

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
