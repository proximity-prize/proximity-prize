import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.FourthMotionToll48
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
theorem van_dvd {a b:K[X]} {x:L₀} (xa:zmap x a=0) (ab:a∣b):zmap x b=0:=
  zero_dvd_iff.mp (xa ▸ map_dvd (zmap x) ab)

theorem dsq (a:K[X]):(a^2).derivative=0:=by
  rw [derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]

theorem derivative_flat_dvd (t g:K[X]) (k:ℕ) (h:t^(2*k)∣g):t^(2*k)∣g.derivative:=by
  obtain ⟨b,hb⟩:=h
  rw [hb,derivative_mul,show (t^(2*k)).derivative=0 by
    rw [mul_comm,pow_mul,dsq],zero_mul,zero_add]
  exact dvd_mul_right _ _

structure Charges (D:KerD45Data) (t:K[X]):Prop where
  a:t^4∣D.gj 2
  b:t^2∣D.gj 1
  m1:t∣Mi D 1
  m2:t^3∣Mi D 2
  ct:ChartNative47 D
  jet: ∃u:K[X],t∣u∧u∣t∧u≠0∧Jet50 D u

namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem ad:t^4∣(D.gj 2).derivative:=derivative_flat_dvd t _ 2 c.a
theorem bd:t^2∣(D.gj 1).derivative:=derivative_flat_dvd t _ 1 c.b
theorem simple (x:L₀) (tx:zmap x t=0) (cx:zmap x (D.gj 0)=0):
    zmap x (D.gj 0).derivative≠0:=by
  have v {r:K[X]} {k:ℕ} (h:0< k) (v:t^k∣r):zmap x r=0:=van_dvd tx ((dvd_pow_self _ h.ne').trans v)
  exact primitive_at c.ct x (v (by decide) c.a) (v (by decide) c.b) cx
    (v (by decide) c.ad) (v (by decide) c.bd) (van_dvd tx c.m1) (v (by decide) c.m2)

theorem shape:Pole48.Fixed.Shape t D.F:=by
  have e1:D.F.coeff 1=D.f1:=by rw [KerD45Data.f1]
  have e0:D.F.coeff 0=D.f0:=by rw [KerD45Data.f0]
  have th (k:ℕ):t^(k-0)∣D.f1.coeff k:=by
    rw [h0]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · split_ifs with h
      · subst k;exact c.a
      · exact dvd_zero _
    · split_ifs with h
      · subst k;exact c.b
      · exact dvd_zero _
    split_ifs with h
    · subst k;exact one_dvd _
    · exact dvd_zero _
  constructor
  · rw [e1,e0]
    obtain ⟨u,tu,ut,un,jet⟩:=c.jet
    obtain ⟨pj⟩:=pole_reduce50 un jet (fun x ex=>c.simple x (van_dvd ex ut))
    obtain ⟨H,hp⟩:=pole_expand50 pj
    exact ⟨H,relief_down50 hp tu⟩
  · rw [e1];exact th
  · intro k
    rw [e0,Projective47.f0,show C (D.gj 0).derivative*X=C (D.gj 0).derivative*(X:K[X][X])^1 by simp]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
    · split_ifs with h
      · subst k;exact one_dvd _
      · exact dvd_zero _
    · split_ifs with h
      · subst k;rw [show 2-1=1 by decide,pow_one];exact c.m1
      · exact dvd_zero _
    · split_ifs with h
      · subst k;exact c.m2
      · exact dvd_zero _
    · split_ifs with h
      · subst k;exact one_dvd _
      · exact dvd_zero _
    · split_ifs with h
      · subst k;exact c.bd
      · exact dvd_zero _
    split_ifs with h
    · subst k;exact c.ad
    · exact dvd_zero _
  · intro k hk
    rw [e1]
    by_cases h:k=1
    · subst k;rw [h0];simp only [coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
    · exact (pow_dvd_pow t (show 2≤ k-0 by omega)).trans (th k)
  · intro u ut h du
    have z:(D.F.coeff 1).coeff 0=D.gj 0:=by rw [e1,h0];simp only [coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
    rw [z] at h du
    apply isCoprime_self.mp
    rw [zcop]
    intro x
    left
    intro ux
    exact c.simple x (van_dvd ux ut) (van_dvd ux h) (van_dvd ux du)
end Charges

end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
