import ProximityPrize.SubmissionBinaryLower.G51Offer
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open Fourth47
open B6407Prefix.Sphere47
open B6430StrongFourthGates.Motion48 (Pressure51)
open B6407H16Total (nativeExceptional)

variable {cut t U:K[X]} {ix db du:ℕ} {x:ℕ→ℚ} {z:ℚ}

theorem Move48.ledger51 {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (m:Route48 D t db du ix cut U x z)
    (pr:NativeRates51 D cut t U db du x z) (cu:db=cut.natDegree) (uu:du=U.natDegree) (tn:t≠0):GLedger51 D t db du ix cut U:=by
  have offer:=Move48.offer51 wt l0 l1 l3 m pr cu uu tn
  have act:=Move48.active51 wt l0 l1 l3 m pr cu uu tn
  refine ⟨?_,fun l g lm fail=>(act l g lm fail).1,fun l g lm ge ng=>offer l g lm (.inr (.inr ⟨ge,ng⟩))⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast Move48.Room m
  · exact_mod_cast Move48.Small m
  · have h:=Move48.Few m
    rw [l0] at h
    exact_mod_cast h
  swap
  · intro l g lm win
    apply offer l g lm
    rcases win with h|h|⟨ge,_,ng⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨ge,ng⟩)
  intro loss gap lm fail B o d β pass cost
  have small:=(act loss gap lm fail).2
  have wf:=D.hWF_lo
  norm_num [wY] at wf
  have cardinal:D.n0+D.n1+D.n3+nativeExceptional D≤2097152:=by
    have a:=Move48.Small m
    have b:=Move48.Few m
    rw [l0] at b
    have aa:db+t.natDegree≤2000:=by exact_mod_cast a
    have bb:D.n0+t.natDegree≤4000:=by exact_mod_cast b
    have:=small B o d β pass cost
    omega
  refine ⟨small,?_,?_,?_,?_⟩
  · have h:=Move48.Toll m
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)]
    rw [wt,l0,l1,l3] at h
    linarith only [h,Nat.cast_nonneg (α:=ℚ) D.n0]
  · intro hi
    have ne:=Move48.TollPass m
    rw [wt,l0,l1,l3] at ne
    have h:=(Nat.cast_le (α:=ℚ)).mpr hi
    have u:=(Nat.cast_le (α:=ℚ)).mpr (show 2072*(242163+2*D.n3)+150000000≤((2072*(242163+2*D.n3)+150000000)-(2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree))+(2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree) by omega)
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)] at h u
    specialize ne (by linarith only [h])
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)]
    linarith only [u,ne]
  · have jo:(Tloss47 D t:ℚ)≤ x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
    have h:=Move48.Eff m (by positivity) (by exact_mod_cast Tloss47_t D tn) jo
    rw [wt,l0,l1,l3] at h
    have wf:=D.hWF_lo
    norm_num [wY] at wf
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show D.n0≤2097152 by omega),
      Nat.cast_sub (show D.n1≤2097152-D.n0 by omega),
      Nat.cast_sub (show D.n3≤2097152-D.n0-D.n1 by omega),
      Nat.cast_sub (show nativeExceptional D≤2097152-D.n0-D.n1-D.n3 by omega),
      Nat.cast_sub (show 1048574≤ D.W_F by omega),
      Nat.cast_sub (show 1≤9176*1478821+312*(2097152-D.n0-D.n1-D.n3-nativeExceptional D)+2556*D.n3+
        10346*Tloss47 D t by omega)]
    linarith only [h]
  · have jo:(Tloss47 D t:ℚ)≤ x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
    have h:=Move48.Blend m (by positivity) (by exact_mod_cast Tloss47_t D tn) jo
    rw [wt,l0,l1,l3] at h
    have wf:=D.hWF_lo
    norm_num [wY] at wf
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show D.n0≤2097152 by omega),
      Nat.cast_sub (show D.n1≤2097152-D.n0 by omega),
      Nat.cast_sub (show D.n3≤2097152-D.n0-D.n1 by omega),
      Nat.cast_sub (show nativeExceptional D≤2097152-D.n0-D.n1-D.n3 by omega),
      Nat.cast_sub (show 1048574≤ D.W_F by omega),
      Nat.cast_sub (show 1≤9176*1478821+312*(2097152-D.n0-D.n1-D.n3-nativeExceptional D)+2556*D.n3+
        10346*Tloss47 D t by omega)]
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
