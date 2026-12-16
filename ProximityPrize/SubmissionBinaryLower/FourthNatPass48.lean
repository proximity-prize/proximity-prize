import ProximityPrize.SubmissionBinaryLower.FourthNatClean48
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

omit s in
theorem cscale (R:KerD45Data) (d n t:K[X]) :
    liftC R (d*n) (d*t)=d^6*liftC R n t := by
  rw [liftC,liftC,hscale,fscale,derivative_mul,derivative_mul]
  linear_combination d^5*n*t*liftH R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))

theorem hpass {N T:K[X]} (nt:IsCoprime N T) (ct:liftC R N (T*t)=0) :
    IsCoprime r (liftH R N (T*t)) := by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x r=0
  · have u {V:K[X]} (a:IsCoprime r V) := ((zcop _ _).mp a x).resolve_left (not_not.mpr h)
    refine Or.inr (unramified R x (u s.ra) (u s.rz) ?_ ct)
    refine ((zcop _ _).mp nt x).imp_right ?_
    intro z
    rw [map_mul]
    exact mul_ne_zero z (u s.rt)
  exact Or.inl h

theorem journey {μ V n e d:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime n e)
    (re:r=d*e) (de:c*D.P-b=d*n) (ce:liftC R (c*D.P-b) (r*t)=0) :
    d∣D.P-μ ∧ ∃h:K[X],IsCoprime r h ∧ D.f1.eval D.P=d^4*h := by
  have dn:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw [←re];exact s.rn)
  have strip {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw [re] at cq;exact cq.of_mul_left_left
  have cop:=strip s.rc
  refine ⟨cop.dvd_of_dvd_mul_left ?_,?_⟩
  · exact ⟨n-e*V,by linear_combination de-vm-V*re⟩
  rw [de,re,mul_assoc,cscale] at ce
  have cn:liftC R n (e*t)=0:=(mul_eq_zero.mp ce).resolve_left (pow_ne_zero _ dn)
  have E:=s.herr D.P
  rw [de,re,mul_assoc d e t,hscale] at E
  have dp:IsCoprime (d^4) (J*c^4):=strip (s.rJ.mul_right s.rc.pow_right) |>.pow_left
  obtain ⟨h,hh⟩:=dp.dvd_of_dvd_mul_left (by rw [E,mul_left_comm];exact dvd_mul_right _ _)
  rw [hh,mul_left_comm,mul_left_comm j] at E
  have val:=mul_left_cancel₀ (pow_ne_zero 4 dn) E
  have uv:=s.jcop.mul_right (s.hpass cp cn)
  rw [←val] at uv
  exact ⟨h,uv.of_mul_right_right,hh⟩
end Shift
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
