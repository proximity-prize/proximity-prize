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
    (d.D.W_F:ℚ)-1048574-(d.D.a1:ℚ)-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by
  have h := low.gapHi
  rw [gap_native] at h
  push_cast at h
  exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])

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

theorem common_of_witness {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : Remaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤20999)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤59999) :
    Common (physicalProfile d.D) w.point := by
  have table := table_common w rem
  have g := actual_gap low
  obtain ⟨t₁,t₂⟩ := tax_bounds d low geom middle
  have finLe := finiteOnes_le d.D
  have tan : (6:ℚ)*d.D.n0+3*((d.D.n1:ℚ)-finiteOnes d.D)≤20999 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ)≤20999 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    exact_mod_cast t
  refine ⟨?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,
    table.h12,table.h13,table.h14,table.h15,table.h16,table.h17,table.h18,table.h19,table.h20,
    ?_,?_,?_,?_,?_,w.nonnegative 14,w.nonnegative 16,w.nonnegative 3,w.nonnegative 4,w.nonnegative 5,w.nonnegative 8⟩
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · change (finiteOnes d.D:ℚ)≤(d.D.n1:ℚ)
    exact_mod_cast finLe
  · simpa only [physicalProfile,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (show (d.D.W_F:ℚ)≤(5518542+2*d.D.n3:ℕ) by exact_mod_cast low.weightHi)
  · dsimp [physicalProfile]
    linarith only [tan]
  · have h : (finiteOnes d.D:ℚ)+2*exceptional d.D+6*d.D.n3≤59999 := by exact_mod_cast alphabet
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
    push_cast
    simp only [rationalize] at s
    linarith only [s]
  · apply nonneg_int
    unfold lowerRoomCofactor
    push_cast
    simp only [rationalize] at c
    linarith only [c]
  · apply pos_int
    unfold lowerMargin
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
    simp only [lowerRoomSource,ite_eq_left rfl]
    push_cast
    simp only [rationalize] at s
    linarith only [s]
  · apply nonneg_int
    simp only [lowerRoomCofactor,ite_eq_left rfl]
    push_cast
    simp only [rationalize] at c
    linarith only [c]
  · apply pos_int
    simp only [lowerMargin,ite_eq_left rfl]
    push_cast
    simp only [rationalize] at m
    linarith only [m]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
