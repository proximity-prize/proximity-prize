import ProximityPrize.SubmissionBinaryLower.FourthNatGerm48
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
namespace Charges
variable {t:K[X]} (c:Charges D t)
theorem hf (D:KerD45Data):D.f0.eval D.P=D.f1.eval D.P*D.P.derivative:=by
  rw [mul_comm]
  exact (eq_neg_of_add_eq_zero_left (at_real47 D)).trans (CharTwo.neg_eq _)

include c
theorem center {z:K} {A B:K[X][X]} {F:ContactPoly (Polynomial K)}
    (ae:A.map (evalRingHom z)=Mi D 0) (be:B.map (evalRingHom z)=(D.gj 0).derivative)
    (fe:evalZContact F z=D.F)
    {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0):
    Mandatory.Center R A B F z D.P:=by
  have he:R∣D.f1.eval D.P:=by
    exact (dvd_sub_left rc).mp (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ D.P)))
  have hc:R∣Mi D 0-(D.gj 0).derivative*D.P:=by
    rw [sub_eq_add_neg,CharTwo.neg_eq]
    exact (dvd_sub_right (by rw [hf];exact dvd_mul_of_dvd_left he _:R∣D.f0.eval D.P)).mp
      (rt.trans (c.fg D.P))
  constructor
  · rw [be];exact c.simple_cop rt rc
  · rw [ae,be];exact hc
  · rw [fe,←KerD45Data.f1];exact he
  · rw [fe,←KerD45Data.f1];exact c.simple_h rt rc _
  · rw [fe,←KerD45Data.f1,←KerD45Data.f0];exact hf D
end Charges

noncomputable def ca (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 0
noncomputable def cb (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 1
theorem coeff_cap (F:ContactPoly (Polynomial K)) (q j:ℕ):
    Mandatory.Cap ((F.coeff 0).coeff j) (mixed q F):=by
  intro i
  by_cases h:((F.coeff 0).coeff j).coeff i=0
  · simp [h]
  exact (Nat.le_add_right _ _).trans ((mixed_le_iff q _ F).mp (le_refl _) 0 j i h)

theorem coords {z:K} (d:NativeAt g z (P z) (Az z)):
    (ca g.F).map (evalRingHom z)=Mi d.D 0 ∧
    (cb g.F).map (evalRingHom z)=(d.D.gj 0).derivative:=by
  have e (k:ℕ):((g.F.coeff 0).coeff k).map (evalRingHom z)=d.D.f0.coeff k:=by
    rw [KerD45Data.f0,d.contact]
    simp only [evalZContact,coeff_map,coe_mapRingHom]
  unfold ca cb
  rw [e,e,Projective47.f0]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_mul_X]
  norm_num

theorem charges (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2)
    {z:K} (h:z∈u.V) (rt:IsCoprime (p.r z) v.t):
    Charges (x.d z (u.good z h).mem).D (normalize v.t):=by
  let hz:=(u.good z h).mem
  obtain ⟨m2,m1,A,B,pa,pb,_⟩:=u.joint_charge47 x h hq rt
  rw [x.m1 z hz] at m1
  rw [x.m2 z hz] at m2
  rw [x.a z hz] at pa
  rw [x.b z hz] at pb
  have n:normalize v.t∣v.t:=(normalize_associated _).dvd
  exact ⟨(pow_dvd_pow_of_dvd n 4).trans ⟨_,pa⟩,(pow_dvd_pow_of_dvd n 2).trans ⟨_,pb⟩,
    n.trans m1,(pow_dvd_pow_of_dvd n 3).trans m2,x.chart z hz,
    ⟨v.t,n,(normalize_associated _).symm.dvd,v.tn,u.joint_jet50 x h hq rt⟩⟩

end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
