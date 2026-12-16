import ProximityPrize.SubmissionBinaryLower.FourthMotionSurplus48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)

noncomputable def high := Finset.univ.filter fun i:I=>f.k i=2

theorem floor (kcap:∀i,f.k i≤3) (sm:count f.k 0+count f.k 1+count f.k 3≤11400) :
    2085700≤(high f).card ∧ (high f).card≤2097152 := by
  refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
  have hp (i:I) : (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
      (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1 := by
    have := kcap i
    interval_cases v:f.k i <;> simp [v]
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
  unfold high
  rw [show N=2097152 by decide] at h
  unfold count at sm
  omega

theorem high_ord (U:Finset I) (i:I) (hi:i∈high f) :
    15392≤ resultantOrder (gate2Depth f U i) (f.k i) 2072 := by
  have h: f.k i=2:=(Finset.mem_filter.mp hi).2
  simp [gate2Depth,resultantOrder,h]
  split_ifs <;> decide

def Toll (dt B:ℕ) : Prop :=
  2072*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+416*count f.k 0+8288*dt+B ≤
    2072*(242643+2*count f.k 3)+138824000

theorem toll (wfLo:5242874≤ f.WF) (kcap:∀i,f.k i≤3) (dt B:ℕ) (tl:Toll f dt B)
    (Az:Finset I) (many:A48≤ Az.card) (forced:three f⊆Az) :
    2072*G_val f.WF f.k Az+416*(count f.k 0:ℤ)+8288*dt+B≤138824000 := by
  let a i:=(Az.filter fun j=>f.k j=i).card
  have cnt (i:ℕ):a i≤ count f.k i:=Finset.card_le_card fun j hj=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  have a3:count f.k 3≤ a 3:=Finset.card_le_card fun i hi=>
    Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
  have x3 : (Az.filter fun j=>3≤ f.k j).card=a 3 := by
    unfold a
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right fun _=>⟨fun h=>le_antisymm (kcap j) h,fun h=>h.ge⟩
  have hpart : a 0+a 1+a 2+a 3=Az.card := by
    have hp (i:I) : (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
        (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1 := by
      have := kcap i
      interval_cases v:f.k i <;> simp [v]
    have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>hp i)
    simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
      Finset.sum_const,smul_eq_mul,mul_one] at h
    exact h
  unfold G_val
  rw [x3]
  have h0:=cnt 0
  have h1:=cnt 1
  unfold Toll at tl
  unfold A48 at many
  unfold a at h0 h1 a3 hpart ⊢
  rw [show wY-1=1048574 by decide]
  omega

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
