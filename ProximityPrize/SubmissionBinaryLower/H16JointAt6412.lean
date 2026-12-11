import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412JointAt
open B6412JointH16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ)
    (part : n₀+n₁+n₃+nr+ne=2097152) :
    let W := 2*(13606*1481867+236*nr+4600*n₃)-1
    (wY*39284≤W ∧ wY*39279≤W-WF) ↔
      (0≤122200247-472*((n₀:ℤ)+n₁+ne)+8728*n₃ ∧
       0≤127443122-(WF:ℤ)-472*((n₀:ℤ)+n₁+ne)+8728*n₃) := by
  dsimp only
  change (1048575*39284≤_ ∧ 1048575*39279≤_) ↔ _
  omega

theorem failed_at_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (kcap : ∀ i, f.k i≤3) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  obtain ⟨a,b,c,e⟩ := same_counts d kcap
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part : count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
    have p := d.D.n_sum_eq_N
    rw [a,b,c,e] at p
    change count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 at p
    unfold exceptionalCount
    omega
  rw [d.weight,a,b,e,←exceptional_eq_native d]
  intro h
  apply failed
  have room := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (exceptionalCount f) part).mpr ⟨h.1,h.2.1⟩
  exact ⟨room.1,room.2,h.2.2⟩

end ProximityPrize.SubmissionBinaryLower.B6412JointAt
