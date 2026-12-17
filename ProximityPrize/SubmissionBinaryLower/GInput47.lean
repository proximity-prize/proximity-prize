import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
  ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
    NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
    3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ) ∧
    1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤302400759+1195*(D.n3:ℤ) ∧
    1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤303738428+1142*(D.n3:ℤ) ∧
    ¬ CrossObjective6430 D


open B6430Wall1R B6430Wall1Cuts BetaKernel.Table

theorem GInput47.rows6451 {D:KerD45Data} {s:KerD45Syzygy D} (unpaid:GInput47 s):
  ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
    NativeInputs A r∧A.secondPhi B=0∧
    Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree : ℚ)∧
    Core48.still (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree : ℚ):=by
  obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp

  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right;right;right;right;right;right;right;right;right;right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨core,ar⟩:=core_leading48 input zero short39 tight42 no
  exact ⟨p,q,r,R,T,A,B,input,zero,core,ar⟩

theorem GInput47.gap6451 {D:KerD45Data} {s:KerD45Syzygy D} (unpaid:GInput47 s):
    2*((D.W_F:ℤ)-5242874)+3*((D.n0:ℤ)+D.n1)≤86400+2*((denominator (D.gj 2)).natDegree:ℤ):=by
  obtain ⟨p,q,r,R,T,A,B,_,_,core,ar⟩:=unpaid.rows6451
  have gap:=core.Peak ar
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at gap
  push_cast at gap ⊢
  exact gap

theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤312197)∧D.n0+D.n1≤9715 ∧
    D.n3≤8197∧256600≤(denominator (D.gj 2)).natDegree:=by
  obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad⟩:=h
  exact (second_objective_or_cap_6430 A B r input odd g i j).resolve_left bad

theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤312197)∧D.n0+D.n1≤16785 ∧
    D.n3≤8197∧256600≤(denominator (D.gj 2)).natDegree:=by
  have:=h.boundStrong
  omega

theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
    D.gj 1≠0:=by
  obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
  exact input.bn
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

