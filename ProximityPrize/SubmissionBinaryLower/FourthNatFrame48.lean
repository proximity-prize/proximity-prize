import ProximityPrize.SubmissionBinaryLower.FourthNatCarry48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s

theorem carry {μ V:K[X]} (vm:c*μ-b=r*V) :
    ∃H K₀ L:K[X][X],pull μ r D.f1=C r^4*H ∧ pull μ r D.f0=C r^4*(C r*K₀+H*L) := by
  obtain ⟨A,M,lm⟩:=s.fit_eps
  have req (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
      (eq:C u*P=C (r^l)*Q) : C r^l∣P :=
    ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw [eq,map_pow];exact dvd_mul_right _ _)
  obtain ⟨H,he⟩:=req 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.carry_h vm)
  obtain ⟨K₀,ke⟩:=req 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
    _ _ (s.carry_f vm lm)
  refine ⟨H,K₀,C A,he,?_⟩
  rw [he] at ke
  linear_combination ke

theorem leading {μ:K[X]} {H:K[X][X]} (he:pull μ r D.f1=C r^4*H) :
    H.natDegree=4 ∧ H.leadingCoeff=D.gj 2 := by
  have nd:(C r*(X:K[X][X])).natDegree=1:=natDegree_C_mul_X _ s.rn
  have hd:(pull μ r D.f1).natDegree=4:=by
    rw [pull,natDegree_comp,nd,natDegree_taylor,D.f1_natDegree_eq,mul_one]
  have rn:C r^4≠(0:K[X][X]):=pow_ne_zero _ (C_ne_zero.mpr s.rn)
  have hn:H≠0:=by
    intro h
    rw [he,h,mul_zero,natDegree_zero] at hd
    contradiction
  have lt:=congrArg (@Polynomial.leadingCoeff K[X] _) he
  rw [pull,leadingCoeff_comp (show (C r*(X:K[X][X])).natDegree≠0 by rw [nd];decide),leadingCoeff_C_mul_X,
    leadingCoeff_taylor,natDegree_taylor,D.f1_natDegree_eq,leadingCoeff_mul,
    leadingCoeff_pow,leadingCoeff_C] at lt
  rw [he,natDegree_mul rn hn,←map_pow,natDegree_C,zero_add] at hd
  refine ⟨hd,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
  have cc:D.f1.leadingCoeff=D.gj 2:=by
    unfold Polynomial.leadingCoeff
    rw [D.f1_natDegree_eq]
    exact D.f1_coeff_even 2
  rw [←lt,cc,mul_comm]

set_option maxHeartbeats 90000 in
theorem frame {A μ V:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime r (D.gj 2))
    (flat:(D.gj 2*A).derivative=0) :
    Nonempty (Pole48.Frame r A μ D.F) := by
  obtain ⟨H,K₀,L,he,fe⟩:=s.carry vm
  obtain ⟨hd,hl⟩:=s.leading he
  have e1 : D.F.coeff 1=D.f1 := by rw [KerD45Data.f1]
  have e0 : D.F.coeff 0=D.f0 := by rw [KerD45Data.f0]
  have a : (D.F.coeff 1).coeff 4=D.gj 2:=by rw [e1];exact D.f1_coeff_even 2
  refine ⟨⟨H,K₀,L,s.rn,s.dr,by rw [e1];exact D.f1_natDegree_eq.le,
    by rw [e0];exact D.f0_natDegree_le,by rw [a];exact cp,by rw [a];exact flat,?_,by rw [hl];exact cp.symm,
    hd,?_,?_⟩⟩
  · rw [a,e0,gj_derivative]
    exact D.f0_coeff_odd 2
  · rw [e1]
    exact he
  · rw [e0]
    exact fe
end Shift
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
