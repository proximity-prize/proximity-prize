import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleNative
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleB2Wronskian6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6411ZeroMiddleWronskian
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem actual_gap {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d) :
    (d.D.W_F:ℚ)-1048574-(d.D.a1:ℚ)-3*d.D.a2-5*d.D.a3+d.D.a0≤22999 := by
  have h := low.gapHi
  rw [gap_native] at h
  push_cast at h
  exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤22999 by linarith only [h])

private theorem tax_bound_a1 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0) :
    3*(tax d.D:ℚ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+d.D.a1) := by
  have h := (native_three_tax d low geom middle).2
  dsimp only at h
  rw [gap_native] at h
  push_cast at h
  exact_mod_cast (show 3*(tax d.D:ℤ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+d.D.a1) by unfold tax; linarith only [h])

private theorem nonneg_int {a : ℤ} (h : 0≤(a:ℚ)) : 0≤a := by exact_mod_cast h
private theorem pos_int {a : ℤ} (h : 0<(a:ℚ)) : 0<a := by exact_mod_cast h

theorem fail13 (a : Profile) (h : ¬LowerPass false a) :
    Failure13_6411 a.wf a.tau a.n0 a.n1 a.n3 a.e2 := by
  by_contra no
  unfold Failure13_6411 at no
  push_neg at no
  apply h
  obtain ⟨s,c,m⟩ := no
  refine ⟨?_,?_,?_⟩
  · apply nonneg_int
    unfold lowerRoomSource
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; linarith only [s]
  · apply nonneg_int
    unfold lowerRoomCofactor
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; linarith only [c]
  · apply pos_int
    unfold lowerMargin
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; linarith only [m]

theorem fail16 (a : Profile) (h : ¬LowerPass true a) :
    Failure16_6411 a.wf a.tau a.n0 a.n1 a.n3 a.e2 := by
  by_contra no
  unfold Failure16_6411 at no
  push_neg at no
  apply h
  obtain ⟨s,c,m⟩ := no
  refine ⟨?_,?_,?_⟩
  · apply nonneg_int
    unfold lowerRoomSource
    simp only [↓reduceIte]
    push_cast; linarith only [s]
  · apply nonneg_int
    unfold lowerRoomCofactor
    simp only [↓reduceIte]
    push_cast; linarith only [c]
  · apply pos_int
    unfold lowerMargin
    simp only [↓reduceIte]
    push_cast; linarith only [m]

private theorem common_wronskian_of_data {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s)
    (hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4)
    (wd : B6407Table4NonK.ZeroMiddleWronskian6411Data d.D s w.e1 w.e2 w.erem w.s2e)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31829)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤89241) :
    CommonWronskian6411 (d.D.W_F:ℚ) (tax d.D:ℚ) (d.D.n0:ℚ) (d.D.n1:ℚ) (d.D.n2:ℚ) (d.D.n3:ℚ)
      (d.D.nt:ℚ) (d.D.a0:ℚ) (d.D.a1:ℚ) (d.D.a2:ℚ) (d.D.a3:ℚ) (s.p.natDegree:ℚ)
      ((d.D.gj 2).natDegree:ℚ) (s.M20.natDegree:ℚ) (w.e1:ℚ) (w.e2:ℚ) (w.erem:ℚ)
      (s.H1.natDegree:ℚ) (s.D1.natDegree:ℚ) (w.s2e:ℚ) (exceptional d.D:ℚ) (finiteOnes d.D:ℚ)
      (wd.SbDeg:ℚ) (wd.HbDeg:ℚ) (wd.WDeg:ℚ) (wd.e2_exc:ℚ) (wd.tax_ext:ℚ) (wd.tax_e2:ℚ) := by
  have finLe := finiteOnes_le d.D
  have hnsum : (d.D.n0:ℚ) + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 := by
    have h := d.D.n_sum_eq_N; change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at h; exact_mod_cast h
  have hale := d.D.a_le_n
  have halo : (1482028:ℚ) ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    have h := d.D.hAz_card; rw [←d.D.a_sum_eq_card] at h; exact_mod_cast h
  have hahi : (d.D.a0:ℚ) + d.D.a1 + d.D.a2 + d.D.a3 ≤ 1482999 := by
    have h := low.shell; rw [←d.D.a_sum_eq_card] at h; exact_mod_cast h
  have hwflo : (5242874:ℚ) ≤ d.D.W_F := by
    have h := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at h
    exact_mod_cast (show 5242874 ≤ d.D.W_F by omega)
  have hwfhi : (d.D.W_F:ℚ) ≤ 5520570 + 2 * d.D.n3 := by
    exact_mod_cast low.weightHi
  have htan : (6:ℚ) * d.D.n0 + 3 * ((d.D.n1:ℚ) - finiteOnes d.D) ≤ 31830 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ) ≤ 31829 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    have tq : (6:ℚ) * d.D.n0 + 3 * ((d.D.n1:ℚ) - finiteOnes d.D) ≤ 31829 := by exact_mod_cast t
    linarith only [tq]
  have halph : (finiteOnes d.D:ℚ) + 2 * exceptional d.D + 6 * d.D.n3 ≤ 89241 := by
    exact_mod_cast alphabet
  have hchg : (exceptional d.D:ℚ) + 3 * d.D.n3 ≤ 44620 := by
    exact_mod_cast native_charge d window low
  have hgap : (d.D.W_F:ℚ) + d.D.a0 - d.D.a1 - 3 * d.D.a2 - 5 * d.D.a3 - 1048574 ≤ 22999 := by
    linarith only [actual_gap low]
  have htax10 : 3 * (tax d.D:ℚ) ≤ (d.D.gj 2).natDegree +
      2 * (d.D.n0 + d.D.n3 + ((d.D.W_F:ℚ) - d.D.a1 - 3 * d.D.a2 - 5 * d.D.a3 - 1048574) + d.D.a1) := by
    linarith only [tax_bound_a1 d low geom middle]
  have hM20 : (d.D.n2:ℚ) + 3 * d.D.n3 + 2 * d.D.nt + w.e1 + w.e2 + w.erem = s.M20.natDegree := by
    exact_mod_cast wd.M20_eq
  have hRes : 8 * (s.M20.natDegree:ℚ) + s.H1.natDegree - (d.D.gj 2).natDegree ≤ 8 * d.D.W_F - 20 * 1048575 + 4 := by
    have h := wd.Res_col1a; change 8 * (s.M20.natDegree:ℤ) + s.H1.natDegree - (d.D.gj 2).natDegree ≤ 8 * d.D.W_F - 20 * 1048575 + 4 at h
    exact_mod_cast h
  have hg2hi : ((d.D.gj 2).natDegree:ℚ) ≤ d.D.W_F - 5 * 1048575 + 1 := by
    have h := d.D.natDegree_gj_le 2; change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at h
    have lo := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at lo
    have ha : (d.D.gj 2).natDegree + 5242874 ≤ d.D.W_F := by omega
    have hq : ((d.D.gj 2).natDegree:ℚ) + 5242874 ≤ d.D.W_F := by exact_mod_cast ha
    linarith only [hq]
  have hpM20 : 2 * (s.p.natDegree:ℚ) + 2 * s.M20.natDegree - (d.D.gj 2).natDegree ≤ d.D.W_F - 1048575 := by
    have h := wd.pM20_g2; change 2 * (s.p.natDegree:ℤ) + 2 * s.M20.natDegree - (d.D.gj 2).natDegree ≤ d.D.W_F - 1048575 at h
    exact_mod_cast h
  have hex_eq := exceptional_eq_g2_zero middle
  have he2exc_ex : (wd.e2_exc:ℚ) ≤ exceptional d.D + d.D.n3 := by
    have h := wd.e2exc_ex; rw [hex_eq] at h; exact_mod_cast h
  have htaxe2_ex : (wd.tax_e2:ℚ) ≤ exceptional d.D := by
    have h := wd.taxe2_ex; rw [hex_eq] at h; exact_mod_cast h
  have htax_new : (tax d.D:ℚ) ≤ w.s2e + d.D.n0 + w.e1 + d.D.n3 + d.D.nt + w.erem + s.D1.natDegree + wd.tax_ext + wd.tax_e2 := by
    have h := wd.tax_new; rw [←tax_eq_odd_sum d.D] at h; exact_mod_cast h
  have hSbHb : 2 * (wd.SbDeg:ℚ) + wd.HbDeg = (d.D.gj 2).natDegree + s.H1.natDegree + d.D.n0 -
      d.D.n1 - 3 * d.D.n2 - 3 * d.D.n3 + 2 * w.e1 + 4 * w.e2 := by
    have hq : 2 * (wd.SbDeg:ℚ) + wd.HbDeg + d.D.n1 + 3 * d.D.n2 + 3 * d.D.n3 =
        (d.D.gj 2).natDegree + s.H1.natDegree + d.D.n0 + 2 * w.e1 + 4 * w.e2 := by exact_mod_cast wd.SbHb_eq
    linarith only [hq]
  have hSbW : 2 * (wd.SbDeg:ℚ) + wd.WDeg = 10 * s.p.natDegree + 2 * d.D.n0 + 4 * d.D.n3 +
      4 * d.D.nt + 4 * w.e1 + 6 * w.e2 + 2 * w.erem := by exact_mod_cast wd.SbW_eq
  have hHb_ltQ : (wd.HbDeg:ℚ) + 16 < 2097152 :=
    HbDeg_lt_N_sub_16_raw (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hnsum hwfhi (by exact_mod_cast finLe)
      htan halph hM20 hRes hg2hi hSbHb
  have hHb_ltN : wd.HbDeg + 16 < N := by
    change wd.HbDeg + 16 < 2097152; exact_mod_cast hHb_ltQ
  have hwr_nat := wd.wronskian_cases hHb_ltN
  have hwrQ :
      (160 * (wd.tax_ext:ℚ) + 64 * wd.tax_e2 ≤ 32 * wd.SbDeg + wd.WDeg) ∨
      ((2097152:ℚ) ≤ wd.WDeg ∧ 8 * s.p.natDegree ≤ 2 * wd.SbDeg + 2 * wd.HbDeg) ∨
      ((2097152:ℚ) ≤ wd.WDeg ∧ 6 * s.p.natDegree ≤ 2 * wd.SbDeg + 2 * wd.HbDeg) ∨
      ((2097152:ℚ) ≤ wd.WDeg ∧ 16 * wd.tax_ext + 8 * wd.tax_e2 + 8 * s.p.natDegree ≤ 8 * wd.SbDeg + 2 * wd.HbDeg) ∨
      ((2097152:ℚ) ≤ wd.WDeg ∧ 32 * wd.tax_ext + 24 * s.p.natDegree ≤ 24 * wd.SbDeg + 6 * wd.HbDeg + 4 * (2 * d.D.n0 + 4 * d.D.n3 + 4 * d.D.nt + 4 * w.e1 + 6 * w.e2 + 2 * w.erem)) ∨
      ((2097152:ℚ) ≤ wd.WDeg ∧ 192 * wd.tax_ext + 128 * wd.tax_e2 + 4 * s.p.natDegree ≤ 52 * wd.SbDeg + 2 * wd.HbDeg + 6 * (2 * d.D.n0 + 4 * d.D.n3 + 4 * d.D.nt + 4 * w.e1 + 6 * w.e2 + 2 * w.erem)) := by
    change _ ∨ (2097152 ≤ wd.WDeg ∧ _) ∨ (2097152 ≤ wd.WDeg ∧ _) ∨ (2097152 ≤ wd.WDeg ∧ _) ∨
      (2097152 ≤ wd.WDeg ∧ _) ∨ (2097152 ≤ wd.WDeg ∧ _) at hwr_nat
    rcases hwr_nat with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩))))
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    hnsum, by exact_mod_cast hale.1, by exact_mod_cast hale.2.1,
    by exact_mod_cast hale.2.2.1, by exact_mod_cast hale.2.2.2,
    halo, hahi, hwflo, hwfhi, by exact_mod_cast finLe,
    by exact_mod_cast finiteOnes_le_e1_erem_D1 w, htan, halph, hchg, hgap, htax10,
    hM20, by exact_mod_cast wd.D1_le, hRes, hg2hi, hpM20,
    by exact_mod_cast wd.e2exc_e2, he2exc_ex, by exact_mod_cast wd.h16_new,
    by exact_mod_cast tax_le_s2e w hb, htax_new, by exact_mod_cast wd.taxe2_e2, htaxe2_ex,
    hSbHb, hSbW, hwrQ⟩

theorem impossible_of_witness_low {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : Remaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31829)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤89241)
    (hfail : Failure13_6411 (d.D.W_F:ℚ) (tax d.D:ℚ) (d.D.n0:ℚ) (d.D.n1:ℚ) (d.D.n3:ℚ) (exceptional d.D:ℚ)) :
    False := by
  have hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4 := by
    rcases rem with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> simp [hc]
  obtain ⟨wd⟩ := w.wronskian6411 hb
  exact impossible_low_6411 (common_wronskian_of_data d window low geom middle s w hb wd tangent alphabet) hfail

theorem impossible_of_witness_hi {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : Remaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31829)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤89241)
    (hgap : (5506159 : ℚ) ≤ (d.D.W_F : ℚ) + 4 * d.D.n0 + 2 * d.D.n1)
    (hfail : Failure16_6411 (d.D.W_F:ℚ) (tax d.D:ℚ) (d.D.n0:ℚ) (d.D.n1:ℚ) (d.D.n3:ℚ) (exceptional d.D:ℚ)) :
    False := by
  have hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4 := by
    rcases rem with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> simp [hc]
  obtain ⟨wd⟩ := w.wronskian6411 hb
  exact impossible_hi_6411 (common_wronskian_of_data d window low geom middle s w hb wd tangent alphabet) hgap hfail

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
