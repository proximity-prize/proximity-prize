import ProximityPrize.SubmissionBinaryLower.FourthNatCenter48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGClose47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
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
open Family47.LinearJet.Pencil.Reduced.Equiv
theorem cp (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) :
    Span47.Param47 S 84 f.c :=
  (joint_param47 hq win 1 0 S).congr fun z hz=>by
    rw [x.c z hz]
    exact (joint_special47 (x.d z hz) 0).1.symm

def GCD (t h A:K[X]) : Prop :=
  A∣t ∧ A∣h ∧ ∀b:K[X],b∣t → b∣h → b∣A

theorem cohort (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
    {V:Finset K} (sub:V⊆S) (t:K[X]) (tn:t≠0) (large:t.natDegree*84< V.card) :
    ∃U⊆V,V.card≤ U.card+t.natDegree*84 ∧ ∃A:K[X],A.Monic ∧ ∀z∈U,GCD t (f.c z) A := by
  have n (z:K) (h:z∈V): f.c z≠0:=fun e=>f.noRoot z (sub h) 0 1 one_ne_zero (by simp [e])
  obtain ⟨U,us,cc,A,an,at₁,gc⟩:=(cp x hq win).select_gcd sub n t tn large
  refine ⟨U,us,cc,normalize A,monic_normalize an,?_⟩
  intro z hz
  obtain ⟨ca,l⟩:=gc z hz
  exact ⟨normalize_dvd_iff.mpr at₁,normalize_dvd_iff.mpr ca,
    fun b bt bc=>dvd_normalize_iff.mpr (l b bt bc)⟩

namespace GCD
variable {t h A:K[X]} (f0:GCD t h A)
include f0
theorem dual {R:K[X]} (th:t∣R-h) : GCD t R A := by
  refine ⟨f0.1,(dvd_sub_left f0.2.1).mp (f0.1.trans th),?_⟩
  exact fun b bt br=>f0.2.2 b bt ((dvd_sub_right br).mp (bt.trans th))

theorem vanish (x:L₀) (tx:zmap x t=0) (hx:zmap x h=0) : zmap x A=0 := by
  have a : EuclideanDomain.gcd t h∣A:=f0.2.2 _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have e:EuclideanDomain.gcd t h=t*EuclideanDomain.gcdA t h+h*EuclideanDomain.gcdB t h:=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  apply van_dvd _ a
  rw [e,map_add,map_mul,map_mul,tx,hx,zero_mul,zero_mul,zero_add]

theorem split (unit:IsCoprime A h.derivative) :
    ∃L:K[X],h=A*L ∧ IsCoprime t L := by
  obtain ⟨L,eq⟩:=f0.2.1
  refine ⟨L,eq,(zcop _ _).mpr ?_⟩
  intro x
  by_contra! h
  have a := f0.vanish x h.1 (by rw [eq,map_mul,h.2,mul_zero])
  have b:=((zcop _ _).mp unit x).resolve_left (not_not.mpr a)
  apply b
  rw [eq,derivative_mul,map_add,map_mul,map_mul,h.2,a,mul_zero,zero_mul,zero_add]
end GCD
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
