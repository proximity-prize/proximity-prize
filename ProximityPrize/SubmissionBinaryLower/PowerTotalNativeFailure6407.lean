import ProximityPrize.SubmissionBinaryLower.PowerTotalEligibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6417PowerTotal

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

noncomputable def nativeExceptional (D : KerD45Data) : ℕ :=
  (Finset.univ.filter fun i : I => D.k i=2 ∧
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card

theorem exceptional_eq_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    exceptionalCount f=nativeExceptional d.D := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i=2)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i)=regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  have e : (B.filter (exceptional f)).card=nativeExceptional d.D := by
    unfold nativeExceptional
    apply congrArg Finset.card
    ext i
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
  rw [s,e] at eq
  change B.card-(regular f).card=nativeExceptional d.D
  omega

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0≤295968079-160*(n₀+n₁+nₑ)+1940*n₃ ∧
  0≤301210954-WF-160*(n₀+n₁+nₑ)+1940*n₃ ∧
  (∀ qp : ℕ,qp=1 ∨ qp=2 → ∀ upper : Bool,0<encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ)
    (part : n₀+n₁+n₃+nr+ne=2097152) :
    let W := 2*(3030*1481546+80*nr+1050*n₃)-1
    (wY*8600≤W ∧ wY*8595≤W-WF) ↔
      (0≤295968079-160*((n₀:ℤ)+n₁+ne)+1940*n₃ ∧
       0≤301210954-(WF:ℤ)-160*((n₀:ℤ)+n₁+ne)+1940*n₃) := by
  dsimp only
  change (1048575*8600≤_ ∧ 1048575*8595≤_) ↔ _
  omega

theorem failed_at_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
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

theorem failed_at_native_wide6412 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (kcap : ∀ i,f.k i≤3) (failed : Failed f) :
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

end ProximityPrize.SubmissionBinaryLower.B6417PowerTotal
