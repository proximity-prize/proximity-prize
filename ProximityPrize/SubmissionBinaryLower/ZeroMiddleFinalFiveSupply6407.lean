import ProximityPrize.SubmissionBinaryLower.ZeroMiddleFinalFiveTable6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def physicalProfile (D : KerD45Data) : RationalProfile :=
  ⟨D.W_F,tax D,D.n0,D.n1,D.n3,exceptional D,finiteOnes D,(D.W_F:ℚ)-5242874⟩

private theorem actual_leading (D : KerD45Data) : ((D.gj 2).natDegree:ℚ)≤(D.W_F:ℚ)-5242874 := by
  have t := D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at t
  have lo := D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  have a : (D.gj 2).natDegree+5242874≤D.W_F := by omega
  have h : ((D.gj 2).natDegree:ℚ)+5242874≤(D.W_F:ℚ) := by exact_mod_cast a
  linarith only [h]

private theorem actual_gap {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d) :
    (d.D.W_F:ℚ)-1048574-(d.D.a1:ℚ)-3*d.D.a2-5*d.D.a3+d.D.a0≤21999 := by
  have h := low.gapHi
  rw [gap_native] at h
  push_cast at h
  exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤21999 by linarith only [h])

private theorem tax_bounds {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0) :
    3*(tax d.D:ℚ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+d.D.a1) ∧
    3*(tax d.D:ℚ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+finiteOnes d.D) := by
  have h := native_three_tax d low geom middle
  dsimp only at h
  rw [gap_native] at h
  push_cast at h
  constructor
  · exact_mod_cast (show 3*(tax d.D:ℤ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+d.D.a1) by unfold tax; linarith only [h.2])
  · exact_mod_cast (show 3*(tax d.D:ℤ)≤(d.D.gj 2).natDegree+2*(d.D.n0+d.D.n3+
      ((d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3)+finiteOnes d.D) by unfold tax finiteOnes; linarith only [h.1])

private theorem hb_of_rem {D : KerD45Data} {s : KerD45Syzygy D} {w : Witness D s} (rem : Remaining w) :
    w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4 := by
  rcases rem with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> simp [hc]

private theorem h16_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : Remaining w) :
    (((-(2097152 : ℚ)) * (w.point (0:Fin 21))) + ((4194304 : ℚ) * (w.point (1:Fin 21))) +
      ((6291456 : ℚ) * (w.point (2:Fin 21))) + ((-(2097152 : ℚ)) * (w.point (3:Fin 21))) +
      ((-(8388608 : ℚ)) * (w.point (4:Fin 21))) + ((2097152 : ℚ) * (w.point (10:Fin 21))) +
      ((-(12582912 : ℚ)) * (w.point (14:Fin 21))) + ((-(16777216 : ℚ)) * (w.point (15:Fin 21))) +
      ((-(6291456 : ℚ)) * (w.point (16:Fin 21))) + ((-(2097152 : ℚ)) * (w.point (17:Fin 21))) +
      ((2097152 : ℚ) * (w.point (18:Fin 21))) + ((3 : ℚ) * (w.s2e : ℚ)) + ((4 : ℚ) * (w.s3e2 : ℚ)) ≤ (0 : ℚ)) := by
  have hZ := w.h16Strong (hb_of_rem rem)
  have hQ : ((D.gj 2).natDegree : ℚ) - (s.H1.natDegree : ℚ) + 2 * (D.n1 : ℚ) + 3 * (D.n2 : ℚ) - (D.n3 : ℚ) -
      4 * (D.nt : ℚ) - (D.n0 : ℚ) - 6 * (w.e1 : ℚ) - 8 * (w.e2 : ℚ) - 3 * (w.erem : ℚ) +
      (s.D1.natDegree : ℚ) + 3 * (w.s2e : ℚ) + 4 * (w.s3e2 : ℚ) ≤ 0 := by exact_mod_cast hZ
  have h0 := w.n0; have h1 := w.n1; have h2 := w.n2; have h3 := w.n3; have h4 := w.nt
  have h10 := w.leading; have h14 := w.fit1; have h15 := w.fit2; have h16 := w.fitRemainder
  have h17 := w.H1; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h10 h14 h15 h16 h17 h18
  linarith only [hQ, h0, h1, h2, h3, h4, h10, h14, h15, h16, h17, h18]

private theorem h35_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : Remaining w) :
    (((3 : ℚ) * (physicalProfile D).tax) ≤
      ((2097152 : ℚ) * (w.point (10:Fin 21))) +
      ((2 : ℚ) * ((w.s2e : ℚ) + (physicalProfile D).n0 + ((2097152 : ℚ) * (w.point (14:Fin 21))) +
        (physicalProfile D).n3 + ((2097152 : ℚ) * (w.point (4:Fin 21))) +
        ((2097152 : ℚ) * (w.point (16:Fin 21))) + ((2097152 : ℚ) * (w.point (18:Fin 21)))))) := by
  have hN := tax_le_s2e w (hb_of_rem rem)
  have hQ : (3 : ℚ) * (tax D : ℚ) ≤ ((D.gj 2).natDegree : ℚ) +
      2 * ((w.s2e : ℚ) + (D.n0 : ℚ) + (w.e1 : ℚ) + (D.n3 : ℚ) + (D.nt : ℚ) + (w.erem : ℚ) + (s.D1.natDegree : ℚ)) := by
    exact_mod_cast hN
  have h4 := w.nt; have h10 := w.leading; have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h4 h10 h14 h16 h18
  dsimp [physicalProfile]
  linarith only [hQ, h4, h10, h14, h16, h18]

private theorem h39_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : Remaining w) :
    (((5 : ℚ) * (physicalProfile D).tax) ≤
      ((2097152 : ℚ) * (w.point (10:Fin 21))) + ((4 : ℚ) * (w.s2e : ℚ)) +
      ((2 : ℚ) * (w.s3ext : ℚ)) + ((2 : ℚ) * (w.s3e2 : ℚ)) +
      ((6 : ℚ) * ((physicalProfile D).n0 + ((2097152 : ℚ) * (w.point (14:Fin 21))) +
        (physicalProfile D).n3 + ((2097152 : ℚ) * (w.point (4:Fin 21))) +
        ((2097152 : ℚ) * (w.point (16:Fin 21))) + ((2097152 : ℚ) * (w.point (18:Fin 21)))))) := by
  have hN := five_tax_le_s3 w (hb_of_rem rem)
  have hQ : (5 : ℚ) * (tax D : ℚ) ≤ ((D.gj 2).natDegree : ℚ) + 4 * (w.s2e : ℚ) + 2 * (w.s3ext : ℚ) + 2 * (w.s3e2 : ℚ) +
      6 * ((D.n0 : ℚ) + (w.e1 : ℚ) + (D.n3 : ℚ) + (D.nt : ℚ) + (w.erem : ℚ) + (s.D1.natDegree : ℚ)) := by
    exact_mod_cast hN
  have h4 := w.nt; have h10 := w.leading; have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h4 h10 h14 h16 h18
  dsimp [physicalProfile]
  linarith only [hQ, h4, h10, h14, h16, h18]

private theorem h41_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : Remaining w) :
    (((2 : ℚ) * (w.s3ext : ℚ)) ≤ ((2097152 : ℚ) * (w.point (9:Fin 21)))) := by
  have hN := w.s3_p_bound (hb_of_rem rem)
  have hQ : (w.s3ext : ℚ) ≤ (s.p.natDegree : ℚ) := by exact_mod_cast hN
  have h9 := w.p
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h9
  linarith only [hQ, h9]

private theorem hwb_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : Remaining w) :
    (((3 : ℚ) * (w.point (9:Fin 21)) - (2 : ℚ) * (w.point (18:Fin 21)) - (2 : ℚ) * (w.point (10:Fin 21)) -
      (2 : ℚ) * (w.point (0:Fin 21)) - (4 : ℚ) * (w.point (14:Fin 21)) - (8 : ℚ) * (w.point (15:Fin 21)) -
      (2 : ℚ) * (w.point (17:Fin 21)) + (2 : ℚ) * (w.point (1:Fin 21)) + (6 : ℚ) * (w.point (2:Fin 21)) + (6 : ℚ) * (w.point (3:Fin 21)) ≤ (0 : ℚ)) ∨
     ((34 : ℚ) * (w.s3ext : ℚ) - (4194304 : ℚ) * (w.point (10:Fin 21)) - (4194304 : ℚ) * (w.point (0:Fin 21)) -
      (12582912 : ℚ) * (w.point (14:Fin 21)) - (29360128 : ℚ) * (w.point (15:Fin 21)) - (8388608 : ℚ) * (w.point (17:Fin 21)) +
      (8388608 : ℚ) * (w.point (1:Fin 21)) + (25165824 : ℚ) * (w.point (2:Fin 21)) + (25165824 : ℚ) * (w.point (3:Fin 21)) ≤ (0 : ℚ)) ∨
     ((16 : ℚ) * (w.s3ext : ℚ) - (2097152 : ℚ) * (w.point (9:Fin 21)) - (4194304 : ℚ) * (w.point (17:Fin 21)) +
      (4194304 : ℚ) * (w.point (1:Fin 21)) + (12582912 : ℚ) * (w.point (2:Fin 21)) + (12582912 : ℚ) * (w.point (3:Fin 21)) -
      (4194304 : ℚ) * (w.point (14:Fin 21)) - (12582912 : ℚ) * (w.point (15:Fin 21)) ≤ (0 : ℚ))) := by
  have h0 := w.n0; have h1 := w.n1; have h2 := w.n2; have h3 := w.n3
  have h9 := w.p; have h10 := w.leading; have h14 := w.fit1; have h15 := w.fit2
  have h17 := w.H1; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h0 h1 h2 h3 h9 h10 h14 h15 h17 h18
  rcases w.wb_elim (hb_of_rem rem) with hd | hd | hd
  · left
    have hQ : 6 * (s.p.natDegree : ℚ) - 2 * (s.D1.natDegree : ℚ) ≤
        2 * (((D.gj 2).natDegree : ℚ) + (D.n0 : ℚ) + (w.e1 : ℚ) + (w.e2 : ℚ) +
          ((s.H1.natDegree : ℚ) - (D.n1 : ℚ) + (w.e1 : ℚ) - 3 * (D.n2 : ℚ) - 3 * (D.n3 : ℚ) + 3 * (w.e2 : ℚ))) := by
      exact_mod_cast hd
    linarith only [hQ, h0, h1, h2, h3, h9, h10, h14, h15, h17, h18]
  · right; left
    have hQ : 34 * (w.s3ext : ℚ) ≤
        4 * ((s.H1.natDegree : ℚ) - (D.n1 : ℚ) + (w.e1 : ℚ) - 3 * (D.n2 : ℚ) - 3 * (D.n3 : ℚ) + 3 * (w.e2 : ℚ)) +
        2 * ((D.gj 2).natDegree : ℚ) + 2 * ((D.n0 : ℚ) + (w.e1 : ℚ) + (w.e2 : ℚ)) := by
      exact_mod_cast hd
    linarith only [hQ, h0, h1, h2, h3, h10, h14, h15, h17]
  · right; right
    have hQ : 16 * (w.s3ext : ℚ) ≤
        2 * ((s.H1.natDegree : ℚ) - (D.n1 : ℚ) + (w.e1 : ℚ) - 3 * (D.n2 : ℚ) - 3 * (D.n3 : ℚ) + 3 * (w.e2 : ℚ)) +
        2 * (s.p.natDegree : ℚ) := by
      exact_mod_cast hd
    linarith only [hQ, h1, h2, h3, h9, h14, h15, h17]

theorem common_of_witness {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : Remaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31865)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤90001) :
    Common (physicalProfile d.D) w.point (w.s2e : ℚ) (w.s3ext : ℚ) (w.s3e2 : ℚ) := by
  have table := table_common w rem
  have g := actual_gap low
  obtain ⟨t₁,t₂⟩ := tax_bounds d low geom middle
  have finLe := finiteOnes_le d.D
  have tan : (6:ℚ)*d.D.n0+3*((d.D.n1:ℚ)-finiteOnes d.D)≤31865 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ)≤31865 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    exact_mod_cast t
  refine ⟨?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,
    table.h12,table.h13,table.h14,table.h15,h16_of_witness w rem,table.h17,table.h18,table.h19,table.h20,
    table.h20b,table.hBranch,
    ?_,?_,?_,?_,?_,w.nonnegative 14,w.nonnegative 16,w.nonnegative 3,w.nonnegative 4,w.nonnegative 5,w.nonnegative 8,
    w.nonnegative 18,w.nonnegative 15,?_,Nat.cast_nonneg _,h35_of_witness w rem,
    Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,
    h39_of_witness w rem,h41_of_witness w rem,hwb_of_witness w rem⟩
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · change (finiteOnes d.D:ℚ)≤(d.D.n1:ℚ)
    exact_mod_cast finLe
  · simpa only [physicalProfile,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (show (d.D.W_F:ℚ)≤(5519570+2*d.D.n3:ℕ) by exact_mod_cast low.weightHi)
  · dsimp [physicalProfile]
    linarith only [tan]
  · have h : (finiteOnes d.D:ℚ)+2*exceptional d.D+6*d.D.n3≤90001 := by exact_mod_cast alphabet
    dsimp [physicalProfile]
    linarith only [h]
  · have ld := actual_leading d.D
    have a0 : 0≤(d.D.a0:ℚ) := Nat.cast_nonneg _
    dsimp [physicalProfile]
    linarith only [t₂,g,ld,a0]
  · rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.shell
    rw [←d.D.a_sum_eq_card] at h
    have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]
  · rw [w.leading,w.a0,w.a1,w.a2,w.a3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat,physicalProfile]
    linarith only [t₁]
  · rw [w.leading,w.a0,w.a1,w.a2,w.a3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat,physicalProfile]
    linarith only [t₂]
  · rw [w.a0,w.a1,w.a2,w.a3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat,physicalProfile]
    linarith only [g]
  · rw [w.n0]
    simp only [physicalProfile,show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · rw [w.n1]
    simp only [physicalProfile,show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · rw [w.n3]
    simp only [physicalProfile,show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · rw [w.weight]
    simp only [physicalProfile,show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · have hb : (finiteOnes d.D : ℚ) ≤ (w.e1 : ℚ) + w.erem + s.D1.natDegree := by
      exact_mod_cast finiteOnes_le_e1_erem_D1 w
    have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
    simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h14 h16 h18
    dsimp [physicalProfile]
    linarith only [hb, h14, h16, h18]

private theorem nonneg_int {a : ℤ} (h : 0≤(a:ℚ)) : 0≤a := by exact_mod_cast h
private theorem pos_int {a : ℤ} (h : 0<(a:ℚ)) : 0<a := by exact_mod_cast h

def rationalize (a : Profile) : RationalProfile :=
  ⟨a.wf,a.tau,a.n0,a.n1,a.n3,a.e2,a.e1,(a.wf:ℚ)-5242874⟩

theorem fail13 (a : Profile) (h : ¬LowerPass false a) : Failure13 (rationalize a) := by
  by_contra no
  unfold Failure13 at no
  push_neg at no
  apply h
  obtain ⟨s,c,m⟩ := no
  refine ⟨?_,?_,?_⟩
  · apply nonneg_int
    unfold lowerRoomSource
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at s
    linarith only [s]
  · apply nonneg_int
    unfold lowerRoomCofactor
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at c
    linarith only [c]
  · apply pos_int
    unfold lowerMargin
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at m
    linarith only [m]

theorem fail16 (a : Profile) (h : ¬LowerPass true a) : Failure16 (rationalize a) := by
  by_contra no
  unfold Failure16 at no
  push_neg at no
  apply h
  obtain ⟨s,c,m⟩ := no
  refine ⟨?_,?_,?_⟩
  · apply nonneg_int
    unfold lowerRoomSource
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at s
    linarith only [s]
  · apply nonneg_int
    unfold lowerRoomCofactor
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at c
    linarith only [c]
  · apply pos_int
    unfold lowerMargin
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    simp only [rationalize] at m
    linarith only [m]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
