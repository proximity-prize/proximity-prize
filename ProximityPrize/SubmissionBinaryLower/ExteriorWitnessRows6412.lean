import ProximityPrize.SubmissionBinaryLower.ExteriorOddRows6412
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.ExteriorWitnessTable6411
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

abbrev ExteriorProfileRows6412 (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ) : Prop := ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf:ℚ)-5242874) s2e r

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

private theorem h16_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : EvenRemaining w) :
    (((-(2097152 : ℚ)) * (w.point (0:Fin 21))) + ((4194304 : ℚ) * (w.point (1:Fin 21))) +
      ((6291456 : ℚ) * (w.point (2:Fin 21))) + ((-(2097152 : ℚ)) * (w.point (3:Fin 21))) +
      ((-(8388608 : ℚ)) * (w.point (4:Fin 21))) + ((2097152 : ℚ) * (w.point (10:Fin 21))) +
      ((-(12582912 : ℚ)) * (w.point (14:Fin 21))) + ((-(16777216 : ℚ)) * (w.point (15:Fin 21))) +
      ((-(6291456 : ℚ)) * (w.point (16:Fin 21))) + ((-(2097152 : ℚ)) * (w.point (17:Fin 21))) +
      ((2097152 : ℚ) * (w.point (18:Fin 21))) + ((3 : ℚ) * (w.s2e : ℚ)) ≤ (0 : ℚ)) := by
  have hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4 := by
    rcases rem with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> simp [hc]
  have hZ := w.h16Strong hb
  have hQ : ((D.gj 2).natDegree : ℚ) - (s.H1.natDegree : ℚ) + 2 * (D.n1 : ℚ) + 3 * (D.n2 : ℚ) - (D.n3 : ℚ) -
      4 * (D.nt : ℚ) - (D.n0 : ℚ) - 6 * (w.e1 : ℚ) - 8 * (w.e2 : ℚ) - 3 * (w.erem : ℚ) +
      (s.D1.natDegree : ℚ) + 3 * (w.s2e : ℚ) ≤ 0 := by exact_mod_cast hZ
  have h0 := w.n0; have h1 := w.n1; have h2 := w.n2; have h3 := w.n3; have h4 := w.nt
  have h10 := w.leading; have h14 := w.fit1; have h15 := w.fit2; have h16 := w.fitRemainder
  have h17 := w.H1; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h10 h14 h15 h16 h17 h18
  linarith only [hQ, h0, h1, h2, h3, h4, h10, h14, h15, h16, h17, h18]

private theorem h35_of_witness {D : KerD45Data} {s : KerD45Syzygy D}
    (w : Witness D s) (rem : EvenRemaining w) :
    (((3 : ℚ) * (tax D:ℚ)) ≤
      ((2097152 : ℚ) * (w.point (10:Fin 21))) +
      ((2 : ℚ) * ((w.s2e : ℚ) + (D.n0:ℚ) + ((2097152 : ℚ) * (w.point (14:Fin 21))) +
        (D.n3:ℚ) + ((2097152 : ℚ) * (w.point (4:Fin 21))) +
        ((2097152 : ℚ) * (w.point (16:Fin 21))) + ((2097152 : ℚ) * (w.point (18:Fin 21)))))) := by
  have hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4 := by
    rcases rem with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> simp [hc]
  have hN := tax_le_s2e w hb
  have hQ : (3 : ℚ) * (tax D : ℚ) ≤ ((D.gj 2).natDegree : ℚ) +
      2 * ((w.s2e : ℚ) + (D.n0 : ℚ) + (w.e1 : ℚ) + (D.n3 : ℚ) + (D.nt : ℚ) + (w.erem : ℚ) + (s.D1.natDegree : ℚ)) := by
    exact_mod_cast hN
  have h4 := w.nt; have h10 := w.leading; have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h4 h10 h14 h16 h18
  linarith only [hQ, h4, h10, h14, h16, h18]

/-- Count the exterior roots after the native fitted orders have been charged. -/
private theorem signed_supply6411 (D : KerD45Data) (r : ℕ)
    (supply : tax D≤r+D.n0+finiteOnes D+exceptional D+D.n3+
      (D.W_F-wY+1-B6407P0Profile.fitLoad D)) :
    (1048574:ℚ)+D.a1+3*D.a2+5*D.a3-D.W_F+tax D-D.n0-D.n3-exceptional D-finiteOnes D-r≤0 := by
  have sl := B6407P0Profile.fit_slack_le_signed_gap D
  rw [←show D.a0=(D.Az.filter fun i => D.k i=0).card by unfold KerD45Data.a0; rfl,gap_native] at sl
  have room := D.a1_3a2_5a3_le
  change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at room
  have lo := D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  have si : (1048574:ℤ)+D.a1+3*D.a2+5*D.a3-D.W_F+tax D-D.n0-D.n3-exceptional D-finiteOnes D-r≤0 := by
    push_cast at sl
    omega
  exact_mod_cast si

private theorem native_even_exterior_rows6412 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : EvenRemaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤42725)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤119039)
    (r : ℕ) (supply : tax d.D≤r+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+
      (d.D.W_F-wY+1-B6407P0Profile.fitLoad d.D)) :
    ExteriorProfileRows6412 (nativeProfile d (tax d.D)) r w.point w.s2e := by
  have table := ExteriorWitnessTable6411.table6411 w rem
  have g := actual_gap low
  obtain ⟨_,t₂⟩ := tax_bounds d low geom middle
  have finLe := finiteOnes_le d.D
  have tan : (6:ℚ)*d.D.n0+3*((d.D.n1:ℚ)-finiteOnes d.D)≤42725 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ)≤42725 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    exact_mod_cast t
  have alph : (finiteOnes d.D:ℚ)+2*exceptional d.D+6*d.D.n3≤119039 := by exact_mod_cast alphabet
  simp only [ExteriorProfileRows6412,nativeProfile,Int.cast_natCast]
  change ExteriorShapes6412.NativeRows w.point d.D.W_F (tax d.D) d.D.n0 d.D.n1 d.D.n3
      (exceptional d.D) (finiteOnes d.D) ((d.D.W_F:ℚ)-5242874) w.s2e r
  apply ExteriorShapes6412.EvenRows.toNativeRows
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℚ) d.D.n0]
  · linarith only [Nat.cast_nonneg (α:=ℚ) d.D.n3]
  · linarith only [Nat.cast_nonneg (α:=ℚ) (exceptional d.D)]
  · have hf : (finiteOnes d.D:ℚ)≤d.D.n1 := by exact_mod_cast finLe
    linarith only [hf]
  · have hb : (d.D.W_F:ℚ)≤5518542+2*d.D.n3 := by exact_mod_cast low.weightHi
    linarith only [hb]
  · ring
  · linarith only [tan]
  · linarith only [alph]
  · have ld := actual_leading d.D
    have a0 : 0≤(d.D.a0:ℚ) := Nat.cast_nonneg _
    linarith only [t₂,g,ld,a0]
  · linarith only [table.h12]
  · linarith only [table.h13]
  · linarith only [table.h14]
  · linarith only [h16_of_witness w rem]
  · linarith only [table.h17]
  · linarith only [table.h18]
  · linarith only [table.h19]
  · linarith only [table.h20]
  · rw [w.n0]
    norm_num [N,wY] <;> ring
  · rw [w.n1]
    norm_num [N,wY] <;> ring
  · rw [w.n3]
    norm_num [N,wY] <;> ring
  · rw [w.weight]
    norm_num [N,wY] <;> ring
  · linarith only [w.nonnegative 14]
  · linarith only [w.nonnegative 16]
  · linarith only [w.nonnegative 4]
  · linarith only [w.nonnegative 8]
  · have hb : (finiteOnes d.D : ℚ) ≤ (w.e1 : ℚ) + w.erem + s.D1.natDegree := by
      exact_mod_cast finiteOnes_le_e1_erem_D1 w
    have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
    simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h14 h16 h18
    linarith only [hb,h14,h16,h18]
  · linarith only [Nat.cast_nonneg (α:=ℚ) (finiteOnes d.D)]
  · have bound := h35_of_witness w rem
    linarith only [bound]
  · linarith only [Nat.cast_nonneg (α:=ℚ) w.s2e]
  · linarith only [Nat.cast_nonneg (α:=ℚ) r]
  · rw [w.a1,w.a2,w.a3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [signed_supply6411 d.D r supply]
  · exact w.nonnegative 18
  · exact w.nonnegative 5
  · exact Nat.cast_nonneg _
  · rw [w.a0, w.a1, w.a2, w.a3]
    simp only [show N=2097152 from rfl, Nat.cast_ofNat]
    linarith only [g]


private theorem native_odd_exterior_rows6412 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (odd : w.rGt = true ∧ w.r4g4 = true ∧ w.bCase = 3)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤42725)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤119039)
    (r : ℕ) (supply : tax d.D≤r+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+
      (d.D.W_F-wY+1-B6407P0Profile.fitLoad d.D)) :
    ExteriorProfileRows6412 (nativeProfile d (tax d.D)) r w.point w.s2e := by
  have g := actual_gap low
  obtain ⟨_,t₂⟩ := tax_bounds d low geom middle
  have finLe := finiteOnes_le d.D
  have tan : (6:ℚ)*d.D.n0+3*((d.D.n1:ℚ)-finiteOnes d.D)≤42725 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ)≤42725 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    exact_mod_cast t
  have alph : (finiteOnes d.D:ℚ)+2*exceptional d.D+6*d.D.n3≤119039 := by exact_mod_cast alphabet
  simp only [ExteriorProfileRows6412,nativeProfile,Int.cast_natCast]
  change ExteriorShapes6412.NativeRows w.point d.D.W_F (tax d.D) d.D.n0 d.D.n1 d.D.n3
      (exceptional d.D) (finiteOnes d.D) ((d.D.W_F:ℚ)-5242874) w.s2e r
  have ub := w.upper
  have eq := w.equal
  rw [odd.1, odd.2.1, odd.2.2] at ub eq
  apply OddExterior.pay _ _ _ _ _ _ _ _ _ _ _ _ w.nonnegative ub eq
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℚ) (exceptional d.D)]
  · have hf : (finiteOnes d.D:ℚ)≤d.D.n1 := by exact_mod_cast finLe
    linarith only [hf]
  · have hb : (d.D.W_F:ℚ)≤5518542+2*d.D.n3 := by exact_mod_cast low.weightHi
    linarith only [hb]
  · ring
  · linarith only [tan]
  · linarith only [alph]
  · have ld := actual_leading d.D
    have a0 : 0≤(d.D.a0:ℚ) := Nat.cast_nonneg _
    linarith only [t₂,g,ld,a0]
  · rw [w.n0]
    norm_num [N,wY] <;> ring
  · rw [w.n1]
    norm_num [N,wY] <;> ring
  · rw [w.n3]
    norm_num [N,wY] <;> ring
  · rw [w.weight]
    norm_num [N,wY] <;> ring
  · have hb : (finiteOnes d.D : ℚ) ≤ (w.e1 : ℚ) + w.erem + s.D1.natDegree := by
      exact_mod_cast finiteOnes_le_e1_erem_D1 w
    have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
    simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at h14 h16 h18
    linarith only [hb,h14,h16,h18]
  · linarith only [Nat.cast_nonneg (α:=ℚ) r]
  · rw [w.a1,w.a2,w.a3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [signed_supply6411 d.D r supply]
  · rw [w.a0, w.a1, w.a2, w.a3]
    simp only [show N=2097152 from rfl, Nat.cast_ofNat]
    linarith only [g]

theorem native_exterior_rows6412 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (middle : d.D.gj 1=0)
    (s : KerD45Syzygy d.D) (w : Witness d.D s) (rem : Remaining w)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤42725)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤119039)
    (r : ℕ) (supply : tax d.D≤r+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+
      (d.D.W_F-wY+1-B6407P0Profile.fitLoad d.D)) :
    ExteriorProfileRows6412 (nativeProfile d (tax d.D)) r w.point w.s2e := by
  rcases rem with even | odd
  · exact native_even_exterior_rows6412 d low geom middle s w even tangent alphabet r supply
  · exact native_odd_exterior_rows6412 d low geom middle s w odd tangent alphabet r supply

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
