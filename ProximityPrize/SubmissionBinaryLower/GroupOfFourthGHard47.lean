import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftPrimalPark47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GatePayments6430
import ProximityPrize.SubmissionBinaryLower.Large0X42Scalar6430

-- Source unit FourthShiftPrimalBlock47.lean
section UnitOfFourthShiftPrimalBlock47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root.Scale
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} {h : Small s b} {y : b.Fuse} (w : Scale h y)

noncomputable def lead (y : b.Fuse) := weight y*p.n*loc (off S)*b.H*b.U
noncomputable def block := (lead y)^4+Ndom*w.l^4

theorem zU : w.z=p.α*w.l+p.β*lead y := by
   rw [w.al,lead,show p.β*(weight y*p.n*loc (off S)*b.H*b.U) =
     weight y*p.n*loc (off S)*b.H*p.β*b.U by ring,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem zlow {j : Jet s} (r : j.Low) :
   w.z=r.u*w.l+p.β*(r.m*w.l+lead y) := by
   rw [w.zU,r.al];ring

theorem z4 :
    w.z^4=a f*w.l^4+p.β^4*w.block := by
  rw [w.zU,show (4 : ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  unfold block a
  linear_combination w.l^4*p.a4

theorem blockd :
    (a f*w.block).derivative=C f.μ*w.z^4 := by
   have d : (a f).derivative=C f.μ*p.β^4 := by
      rw [a,mul_assoc,derivative_mul,derivative_C,zero_mul,zero_add,←f.js,p.jj,←pow_mul]
   have b : w.block.derivative=C f.μ*w.l^4 := by
      rw [block,derivative_add,derivative_fourth,zero_add,derivative_mul,f.md,derivative_fourth,mul_zero,add_zero]
   rw [derivative_mul,d,b,w.z4];ring

namespace Park
variable {w : Scale h y} (r : Park w)
noncomputable def cusp := w.block+r.tensor

theorem cuspd :
    (a f*r.cusp).derivative=0 := by
   rw [cusp,mul_add,derivative_add,w.blockd,r.det,CharTwo.add_self_eq_zero]

theorem cusp_form :
    ∃ G J : K[X], G^2=core47 (a f) ∧ G≠0 ∧ G^2*r.cusp=a f*J^2 := by
   obtain ⟨G,gg⟩ := (derivative_eq_zero_iff_sq _).mp (core47_flat (a f))
   have an : a f≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
   have gn : G≠0 := by intro z;apply core47_nonzero an;rw [gg,z,zero_pow (by decide : 2≠0)]
   obtain ⟨R,hr⟩ := core47_div r.cuspd
   rw [gg] at hr
   have d : (a f)^2*R=G^2*(a f*r.cusp) := by linear_combination -a f*hr
   have dt := congrArg derivative d
   rw [derivative_mul,derivative_square,zero_mul,zero_add,
      derivative_mul (f:=G^2),derivative_square,zero_mul,zero_add,r.cuspd,mul_zero] at dt
   obtain ⟨J,hj⟩ := (derivative_eq_zero_iff_sq _).mp ((mul_eq_zero.mp dt).resolve_left (pow_ne_zero _ an))
   exact ⟨G,J,gg.symm,gn,by rw [hr,hj]⟩

end Park
end Twin.Cool.Link.Root.Scale

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalBlock47

-- Source unit FourthShiftPrimalJet47.lean
section UnitOfFourthShiftPrimalJet47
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
set_option maxHeartbeats 550000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} (y : b.Fuse) (j : Jet s)
theorem Jet.d0 :
  C f.γ*f.E*y.D0=p.α^2*s.V^2+p.β^2*j.ZZ := by
   apply mul_left_cancel₀ (mul_ne_zero p.nn (pow_ne_zero 2 p.an))
   have x := j.top
   unfold T at x
   have e := y.norm
   unfold Uden at e
   have g : C f.γ*C f.γ=C f.μ := by rw [←pow_two,←map_pow,f.mg]
   linear_combination -C f.γ*f.E*e-p.n*p.β^2*x-
     C f.μ*D.gj 2*f.E*s.vnz-p.n*s.V^2*p.a4+
     D.gj 2*f.E^2*loc (low D)*loc (off S)*f.Δ*f.Z0*g

theorem Jet.jhj :
    C f.γ*D.gj 2*j.J^2=f.E*delta S+p.β^2*y.D0 := by
   apply mul_left_cancel₀ (mul_ne_zero (show C f.γ≠0 from f.γn) f.en)
   have g : C f.γ*C f.γ=C f.μ := by rw [←pow_two,←map_pow,f.mg]
   have d := j.adr
   unfold a at d
   linear_combination d-p.β^2*j.d0 y+D.gj 2*f.E*j.J^2*g

theorem hjet (N1 : K[X]) (e : N1^2=(f.E*p.n*loc (low D)).derivative) :
   p.β*y.h=y.g*(f.Δ*N1+C y.θ*b.H*j.J) := by
  have t : D.gj 2*N1^2=f.E*b.H^2+p.β^4*p.n*loc (low D) := by
    have d := f.js
    rw [p.jj,←pow_mul] at d
    change p.β^4=(D.gj 2*f.E).derivative at d
    rw [e,b.HH,d]
    simp only [derivative_mul]
    linear_combination -f.E*(D.gj 2).derivative*p.n*loc (low D)*CharTwo.two_eq_zero (R:=K[X])
  apply sq_inj47
  apply mul_left_cancel₀ D.g2_ne_zero
  rw [mul_pow,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow (C y.θ),y.ht,f.dd]
  linear_combination p.β^2*y.ah-y.g^2*delta S*t-y.g^2*b.H^2*j.jhj y-
    y.g^2*f.E*b.H^2*delta S*CharTwo.two_eq_zero (R:=K[X])
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalJet47

-- Source unit FourthShiftPrimalPair47.lean
section UnitOfFourthShiftPrimalPair47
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
set_option maxHeartbeats 440000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} {j : Jet s} (y : b.Fuse) (r : j.Low)
structure Pair (r : j.Low) where
   N1 : K[X]
   N0 : K[X]
   n1 : N1^2=(f.E*p.n*loc (low D)).derivative
   n0 : N0^2=(r.m0*(f.E*p.n*loc (low D))).derivative

theorem pair : Nonempty (Pair r) := by
   obtain ⟨N1,n1⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (f.E*p.n*loc (low D)))
   obtain ⟨N0,n0⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (r.m0*(f.E*p.n*loc (low D))))
   exact ⟨⟨N1,N0,n1.symm,n0.symm⟩⟩

noncomputable def corner := r.m*f.E*y.h+y.g*delta S*b.U

namespace Pair
variable {r : j.Low} (q : Pair r)
theorem hlow (b : Bridge v) :
   C f.γ*f.E*b.H=r.u^2*q.N1+p.β^2*q.N0 := by
   have e : C f.μ*f.E^2*(D.gj 2*(p.n*loc (low D))) =
    r.u^4*(f.E*p.n*loc (low D))+p.β^4*(r.m0*(f.E*p.n*loc (low D))) := by
     have w := r.lowA
     unfold a at w
     linear_combination f.E*p.n*loc (low D)*w
   have t := congrArg derivative e
   rw [derivative_mul,derivative_mul,derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,
      zero_add,←b.HH,derivative_add,derivative_mul (f:=r.u^4),derivative_fourth,zero_mul,zero_add,
      derivative_mul (f:=p.β^4),derivative_fourth,zero_mul,zero_add,←q.n1,←q.n0] at t
   apply sq_inj47
   rw [mul_pow,mul_pow,←map_pow,f.mg,add_pow_char _ _ 2]
   linear_combination t

theorem hh :
   C y.θ*f.E*y.h=y.g*(p.β*j.J*q.N0+(p.β*r.t+r.u*s.V)*q.N1) := by
   have et : C y.θ*f.E*f.Δ=p.β^2*r.t+p.β*r.u*s.V+r.u^2*j.J := by
      have m := sq_inj47 (y.ht.trans j.ht.symm)
      rw [m];exact r.lowDelta
   apply mul_left_cancel₀ p.bn
   linear_combination C y.θ*f.E*hjet y j q.N1 q.n1+y.g*q.N1*et+
     y.g*f.E*b.H*j.J*y.ht+y.g*j.J*q.hlow b+
     y.g*r.u^2*q.N1*j.J*CharTwo.two_eq_zero (R:=K[X])

theorem klow :
    C y.θ*corner y r = y.g*((r.u*j.J+p.β*s.V)*q.N0+r.u*r.t*q.N1) := by
   have e : y.g*(C y.θ*f.E*b.H*s.V+p.β*delta S*b.U)=f.E*p.α*y.h := by
     apply mul_left_cancel₀ p.nn
     have g := y.lh
     rw [Bridge.Fdual,s.vw] at g
     linear_combination g
   rw [r.al] at e
   apply mul_left_cancel₀ p.bn
   unfold corner
   linear_combination C y.θ*e+r.u*q.hh y-y.g*s.V*q.hlow b-
     y.g*f.E*b.H*s.V*y.ht-
     y.g*s.V*p.β^2*q.N0*CharTwo.two_eq_zero (R:=K[X])+
     C y.θ*f.E*r.m*p.β*y.h*CharTwo.two_eq_zero (R:=K[X])
end Pair
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalPair47

-- Source unit FourthShiftPrimalTally47.lean
section UnitOfFourthShiftPrimalTally47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem boundF :
    s.F.natDegree+4*(loc (off S)).natDegree+2097176+16*D.n3 ≤
       9*cost D+12*(loc (low D)).natDegree+f.E.natDegree := by
   have h := s.boundRho
   norm_num [wY] at h
   have d : s.F.natDegree ≤ f.E.natDegree+(loc (low D)).natDegree+
        (loc (off S)).natDegree+s.ρ.natDegree := by
      unfold F
      rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr f.mn)]
      exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)
   have ss := f.cap.syz
   have l : (loc (low D)).natDegree+(loc (off S)).natDegree+(loc (highPlaneSites S)).natDegree=2097152 :=
    by rw [loc_deg,loc_deg,loc_deg];exact loc_sum S
   omega

variable {s : Root v} (j : Jet s)
theorem Jet.boundJ :
  4*j.J.natDegree≤ max s.F.natDegree (4*s.V.natDegree) := by
  have t := congrArg (hasseDeriv 2) j.zs
  rw [hasse2_square,j.zd,map_add,hasse2_mul,derivative_fourth,hasse2_fourth,
     f.mh,f.md] at t
  simp only [mul_zero,add_zero] at t
  have m := natDegree_add_le (hasseDeriv 2 s.F) (f.κ*C f.μ*s.V^4)
  rw [←t,natDegree_pow,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr f.mn),natDegree_pow] at m
  have h := Polynomial.natDegree_hasseDeriv_le s.F 2
  have c := natDegree_mul_le (p:=f.κ*C f.μ) (q:=s.V^4)
  rw [natDegree_pow] at c
  have e := natDegree_mul_le (p:=f.κ) (q:=C f.μ)
  rw [natDegree_C] at e
  have d := f.kd
  omega

variable {j : Jet s} (r : j.Low)
theorem Jet.Low.tBound :
   4*r.t.natDegree≤6+max s.F.natDegree (4*s.V.natDegree) := by
  have e : r.t^4=s.F+(r.m0*s.V^4+r.m0^2*j.J^4) := by
    rw [r.lowF,add_assoc (r.t^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h := natDegree_add_le s.F (r.m0*s.V^4+r.m0^2*j.J^4)
  rw [←e,natDegree_pow] at h
  have c := natDegree_add_le (r.m0*s.V^4) (r.m0^2*j.J^4)
  have v0 := natDegree_mul_le (p:=r.m0) (q:=s.V^4)
  have j0 := natDegree_mul_le (p:=r.m0^2) (q:=j.J^4)
  rw [natDegree_pow] at v0
  rw [natDegree_pow,natDegree_pow] at j0
  have k := r.m0d
  have jy := j.boundJ
  omega

theorem Jet.Low.uBound :
   4*r.u.natDegree ≤ 3+(D.gj 2).natDegree+f.E.natDegree := by
   have q : r.u^4=a f+r.m0*p.β^4 := by rw [r.lowA,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   have h := natDegree_add_le (a f) (r.m0*p.β^4)
   rw [←q,natDegree_pow] at h
   have a0 := natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.E)
   rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr f.mn)] at a0
   have b := natDegree_mul_le (p:=r.m0) (q:=p.β^4)
   rw [natDegree_pow] at b
   have e := r.m0d
   have z := (boundA (p:=p)).2
   unfold a at h;omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalTally47

-- Source unit FourthShiftPrimalTallyB47.lean
section UnitOfFourthShiftPrimalTallyB47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} {j : Jet s}
theorem smallJet (r : j.Low) (unpaid : ¬ FourthRow47 D) :
   p.β.natDegree≤75597 ∧ r.u.natDegree≤75597 ∧
   s.V.natDegree≤151000 ∧ j.J.natDegree≤151000 ∧ r.t.natDegree≤151002 := by
   obtain ⟨_,_,e,l,w,t,_,_,_⟩ := f.guard47 unpaid
   have a := (degABC D).1
   have sh := f.cap.short
   have h := f.cap.high
   have vv := s.boundV
   have ff := s.boundF
   have vu : s.V.natDegree≤151000 := by
      linarith only [vv,e,l,sh,h, Nat.zero_le D.n3,Nat.zero_le (loc (off S)).natDegree]
   have ft : s.F.natDegree≤604000 := by
      linarith only [ff,e,l,sh,h, Nat.zero_le D.n3,Nat.zero_le (loc (off S)).natDegree]
   have u := r.uBound
   have bn := (boundA (p:=p)).2
   have jq := j.boundJ
   have td := r.tBound
   omega

variable {r : j.Low} (q : Pair r)
theorem Pair.smallN :
   2*q.N0.natDegree ≤ f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree+3 ∧
   2*q.N1.natDegree ≤ f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree := by
  have n := natDegree_mul_le (p:=f.E) (q:=p.n)
  have f1 := prodD47 (f.E*p.n) (loc (low D))
  rw [←q.n1,natDegree_pow] at f1
  have f0 := prodD47 r.m0 (f.E*p.n*loc (low D))
  rw [←q.n0,natDegree_pow] at f0
  have v0 := natDegree_mul_le (p:=f.E*p.n) (q:=loc (low D))
  have := r.m0d
  omega

variable (y : b.Fuse)
theorem θn : C y.θ≠0 := by
  intro z
  have x := y.ht
  rw [z,zero_pow (by decide : 2≠0)] at x
  exact f.γn x.symm

include q in
theorem Pair.boundHh (unpaid : ¬ FourthRow47 D) :
    2*(f.E.natDegree+y.h.natDegree) ≤
       2*y.g.natDegree+f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree+453202 := by
   obtain ⟨B,U,V,J,T0⟩ := smallJet r unpaid
   obtain ⟨N0,N1⟩ := q.smallN
   have hh := natDegree_mul_le (p:=y.g) (q:=p.β*j.J*q.N0+(p.β*r.t+r.u*s.V)*q.N1)
   rw [←q.hh y,mul_assoc (C y.θ),natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (θn y)))] at hh
   have hd := natDegree_add_le (p.β*j.J*q.N0) ((p.β*r.t+r.u*s.V)*q.N1)
   have h1 := natDegree_mul_le (p:=p.β*j.J) (q:=q.N0)
   have h2 := natDegree_mul_le (p:=p.β) (q:=j.J)
   have h3 := natDegree_mul_le (p:=p.β*r.t+r.u*s.V) (q:=q.N1)
   have h4 := natDegree_add_le (p.β*r.t) (r.u*s.V)
   have h5 := natDegree_mul_le (p:=p.β) (q:=r.t)
   have h6 := natDegree_mul_le (p:=r.u) (q:=s.V)
   by_cases zn : y.h=0
   · have := (f.guard47 unpaid).2.2.1
     rw [zn,natDegree_zero];omega
   rw [natDegree_mul f.en zn] at hh
   omega

include q in
theorem Pair.boundK (unpaid : ¬ FourthRow47 D) :
    2*(corner y r).natDegree ≤
       2*y.g.natDegree+f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree+453202 := by
   obtain ⟨B,U,V,J,T0⟩ := smallJet r unpaid
   obtain ⟨N0,N1⟩ := q.smallN
   have hh := natDegree_mul_le (p:=y.g) (q:=(r.u*j.J+p.β*s.V)*q.N0+r.u*r.t*q.N1)
   rw [←q.klow y,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (θn y)))] at hh
   have hd := natDegree_add_le ((r.u*j.J+p.β*s.V)*q.N0) (r.u*r.t*q.N1)
   have h1 := natDegree_mul_le (p:=r.u*r.t) (q:=q.N1)
   have h2 := natDegree_mul_le (p:=r.u) (q:=r.t)
   have h3 := natDegree_mul_le (p:=r.u*j.J+p.β*s.V) (q:=q.N0)
   have h4 := natDegree_add_le (r.u*j.J) (p.β*s.V)
   have h5 := natDegree_mul_le (p:=r.u) (q:=j.J)
   have h6 := natDegree_mul_le (p:=p.β) (q:=s.V)
   omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalTallyB47

-- Source unit FourthAbChi47.lean
section UnitOfFourthAbChi47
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

namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

include f in
theorem tall_delta47 (unpaid : ¬ FourthRow47 D) (sm : (D.gj 1).natDegree<2097152+185000) :
    592000≤(delta S).natDegree := by
  let J := Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
  have od := op_degree (D.gj 2) f.κ J (cost D) J.natDegree (degABC D).1 f.kd le_rfl
  change (OpSite S f.κ).natDegree ≤ _ at od
  rw [f.oe,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) f.en,natDegree_pow] at od
  have dj : J.natDegree≤2097152+
      max ((D.gj 1).natDegree+2*S.R.natDegree) ((D.gj 0).natDegree+2*(delta S).natDegree) := by
    refine natDegree_mul_le.trans ?_
    rw [locator_degree]
    apply Nat.add_le_add_left
    apply (natDegree_add_le _ _).trans
    apply max_le_max
    · exact natDegree_mul_le.trans (by rw [natDegree_pow])
    · exact natDegree_mul_le.trans (by rw [natDegree_pow])
  obtain ⟨_,_,e,l,_,t,_⟩ := f.guard47 unpaid
  have hoff := f.off_bound
  have cs := (degABC D).2.2
  have sy := f.cap.syz
  have hs : (loc (low D)).natDegree+(loc (off S)).natDegree+
      (loc (highPlaneSites S)).natDegree=2097152 := by rw [loc_deg,loc_deg,loc_deg];exact loc_sum S
  unfold over47 at sy
  have wy : wY=1048575 := by decide
  rw [wy] at cs sy
  omega

namespace Cool.Link.Root
variable {f} {p:f.Cool} {v:p.Link} (s:v.Root) {b:v.Bridge} (y:b.Fuse)

theorem small_core47 (unpaid : ¬ FourthRow47 D) : y.g.natDegree≤1478 := by
  have h := (f.guard47 unpaid).2.1
  rw [←y.gs,natDegree_pow] at h
  omega

include s in
theorem chi_nonzero47 (unpaid : ¬ FourthRow47 D) (tall:592000≤(delta S).natDegree) :
    chi y≠0 := by
  intro z
  have eq := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
  have e := f.guard47 unpaid
  have g := small_core47 y unpaid
  have t := θn y
  have l := loc_nonzero (low D)
  have q := mul_ne_zero (mul_ne_zero (mul_ne_zero t f.en) l) y.gn
  have hz : loc (off S)*b.H*y.h≠0 := eq ▸ q
  have hh := right_ne_zero_of_mul hz
  have H := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have d := congrArg natDegree eq
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero t f.en) l) y.gn,
      natDegree_mul (mul_ne_zero t f.en) l,natDegree_mul t f.en,natDegree_C,
      natDegree_mul (left_ne_zero_of_mul hz) hh,natDegree_mul (loc_nonzero _) H] at d
  have h : b.H.natDegree+y.h.natDegree≤4700 := by omega
  have dual : y.g*(C y.θ*f.E*b.H*s.V+p.β*delta S*b.U)=f.E*p.α*y.h := by
    apply mul_left_cancel₀ p.nn
    have r := y.lh
    rw [Bridge.Fdual,s.vw] at r
    linear_combination r
  have dv := s.boundV
  have da := (boundA (p:=p)).1
  have dn := natDegree_mul_le (p:=C y.θ*f.E*b.H) (q:=s.V)
  have ll := natDegree_mul_le (p:=C y.θ*f.E) (q:=b.H)
  rw [natDegree_mul t f.en,natDegree_C] at ll
  have low : (C y.θ*f.E*b.H*s.V).natDegree≤200000 := by omega
  have deg := congrArg natDegree dual
  rw [natDegree_mul (mul_ne_zero f.en p.an) hh,natDegree_mul f.en p.an] at deg
  by_cases un : b.U=0
  · rw [un,mul_zero,add_zero] at deg
    have a := natDegree_mul_le (p:=y.g) (q:=C y.θ*f.E*b.H*s.V)
    omega
  have d0 := mul_ne_zero p.bn (delta_nonzero S)
  have ud : (p.β*delta S*b.U).natDegree=p.β.natDegree+(delta S).natDegree+b.U.natDegree := by
    rw [natDegree_mul d0 un,natDegree_mul p.bn (delta_nonzero S)]
  have lt : (C y.θ*f.E*b.H*s.V).natDegree<(p.β*delta S*b.U).natDegree := by omega
  have nn : C y.θ*f.E*b.H*s.V+p.β*delta S*b.U≠0 := by
    intro w
    have d1 := natDegree_add_eq_right_of_natDegree_lt lt
    rw [w,natDegree_zero] at d1
    omega
  rw [natDegree_mul y.gn nn,natDegree_add_eq_right_of_natDegree_lt lt] at deg
  omega
end Cool.Link.Root
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbChi47

-- Source unit FourthAbMiddle47.lean
section UnitOfFourthAbMiddle47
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

namespace Twin
open Cool.Link.Root
variable {S : KerD45Syzygy D} (f : Twin S)
theorem ab_middle47 (flat:f.C0.derivative=0) (unpaid:¬FourthRow47 D)
    (small:(tags47 D).card≤11199) : 2097152+185000≤(D.gj 1).natDegree := by
  by_contra! sm
  have tall := f.tall_delta47 unpaid sm
  obtain ⟨p⟩ := f.cool flat
  obtain ⟨v⟩ := p.link
  obtain ⟨s⟩ := v.root
  obtain ⟨b⟩ := v.bridge
  obtain ⟨h⟩ := s.small b
  obtain ⟨y⟩ := b.fuse
  obtain ⟨j⟩ := s.jet
  obtain ⟨r⟩ := j.ready
  obtain ⟨q⟩ := pair r
  have hn := s.chi_nonzero47 y unpaid tall
  have nd := natDegree_le_of_dvd (pull_chi h y)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (nod_nz S) f.en) p.nn) hn)
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero (nod_nz S) f.en) p.nn) hn,
      natDegree_mul (mul_ne_zero (nod_nz S) f.en) p.nn,natDegree_mul (nod_nz S) f.en] at nd
  have g := small_core47 y unpaid
  have n := nod_degree S
  have cd : (chi y).natDegree≤ max (f.E.natDegree+(loc (low D)).natDegree+y.g.natDegree)
      ((loc (off S)).natDegree+b.H.natDegree+y.h.natDegree) := by
    apply (natDegree_add_le _ _).trans
    apply max_le_max
    · rw [natDegree_mul (mul_ne_zero (mul_ne_zero (θn y) f.en) (loc_nonzero _)) y.gn,
        natDegree_mul (mul_ne_zero (θn y) f.en) (loc_nonzero _),
        natDegree_mul (θn y) f.en,natDegree_C,zero_add]
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add_right natDegree_mul_le _
  have md := natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
  rw [f.mm,natDegree_mul ndomN f.m0,locator_degree,natDegree_pow] at md
  have n2 := congrArg natDegree p.m2
  rw [natDegree_pow,natDegree_mul f.m0 f.en] at n2
  have hd := prodD47 (D.gj 2) (p.n*loc (low D))
  rw [←b.HH,natDegree_pow,natDegree_mul p.nn (loc_nonzero _)] at hd
  have hh := q.boundHh y unpaid
  obtain ⟨_,_,e,l,_,t,_⟩ := f.guard47 unpaid
  have o := f.off_bound
  have a := (degABC D).1
  omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbMiddle47

-- Source unit FourthGMiddle47.lean
section UnitOfFourthGMiddle47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 42000000

theorem g_middle47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) : 286000 ≤ x 9 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

theorem g_mid_cap47 (unpaid : GInput47 s) : 2097152+286000≤(D.gj 1).natDegree := by
  obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_middle47 rows hz hshort htight ri cor le proof cheap
  simp only [terminalCoordinates] at d
  have cap : (286000:ℤ) ≤ ((D.gj 1).natDegree:ℤ)-2097152 := by
    apply (Int.cast_le (R:=ℚ)).mp
    push_cast at d ⊢
    exact d
  omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6407Table4Common
theorem GInput47.middle {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s) :
    2097152+286000 ≤ (D.gj 1).natDegree := AlphaTerminalLog6430.g_mid_cap47 h
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfFourthGMiddle47

-- Source unit FourthParam47.lean
section UnitOfFourthParam47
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
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

def Param47 (S : Finset K) (m : ℕ) (u : K→K[X]) : Prop :=
  ∀ n : ℕ, ∃ p : K[X], p.natDegree≤ m ∧ ∀z∈S,(u z).coeff n=p.eval z

namespace Param47
variable {u v : K→K[X]} {i j : ℕ}
theorem mono (hu : Param47 S i u) (k : i≤ j) : Param47 S j u := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  exact ⟨p,h.trans k,e⟩
theorem congr (hu : Param47 S i u) (k : ∀z∈S,u z=v z) : Param47 S i v := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  exact ⟨p,h,fun z hz => by rw [←k z hz,e z hz]⟩
theorem const (a : K[X]) : Param47 S 0 (fun _ => a) := by
  intro n
  exact ⟨C (a.coeff n),by simp,fun _ _ => (eval_C).symm⟩
theorem scalar (m : ℕ) : Param47 S m (fun z => C (z^m)) := by
  intro n
  by_cases e : n=0
  · exact ⟨X^m,by simp,fun z _ => by rw [coeff_C];simp [e]⟩
  exact ⟨0,by simp,fun z _ => by rw [coeff_C];simp [e]⟩
theorem add (hu : Param47 S i u) (hv : Param47 S j v) :
    Param47 S (max i j) (fun z => u z+v z) := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  obtain ⟨r,h',e'⟩ := hv n
  refine ⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
  intro z hz
  simp only [coeff_add,eval_add,e z hz,e' z hz]
theorem mul (hu : Param47 S i u) (hv : Param47 S j v) :
    Param47 S (i+j) (fun z => u z*v z) := by
  intro n
  choose p h e using hu
  choose r h' e' using hv
  refine ⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun a _ => natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
  · intro z hz
    simp only [coeff_mul,eval_finsetSum,eval_mul,e _ z hz,e' _ z hz]
theorem deriv (hu : Param47 S i u) : Param47 S i (fun z => (u z).derivative) := by
  intro n
  obtain ⟨p,h,e⟩ := hu (n+1)
  refine ⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
  intro z hz
  simp [coeff_derivative,e z hz,mul_comm]
theorem pow (hu : Param47 S i u) (m : ℕ) : Param47 S (m*i) (fun z => (u z)^m) := by
  induction m with
  | zero => simpa only [zero_mul,pow_zero] using (const (S:=S) 1)
  | succ m ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hu

theorem interpolate (hu : Param47 S i u) {T : Finset K} (sub : T⊆S) (many : i< T.card)
    (t : K) (ht : t∈S) :
    u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z) := by
  apply Polynomial.ext
  intro n
  obtain ⟨p,pd,pe⟩ := hu n
  have intp := Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt many))
  have h := congrArg (fun p:K[X] => p.eval t) intp
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
  simp only [finsetSum_coeff,coeff_C_mul,pe t ht]
  rw [h]
  exact Finset.sum_congr rfl fun z hz => by rw [pe z (sub hz),mul_comm]
end Param47

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthParam47

-- Source unit FourthMatrixRoot47.lean
section UnitOfFourthMatrixRoot47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

open Span47
private theorem root_degree {a b c H n t p : K[X]}
    (an : a≠0) (ad : a.natDegree+2*t.natDegree≤306000)
    (bd : b.natDegree≤306000) (cd : c.natDegree≤4501000) (hd : H.natDegree≤2097152)
    (pd : p.natDegree≤1048575) (e : a*n^4+H*b*n^2+c*t^2=0) :
    (a*(t*p+n)).natDegree<1471989 := by
  have cap : a.natDegree+n.natDegree<1471989 := by
    by_cases nn : n=0
    · rw [nn,natDegree_zero];omega
    have d : a*n^4= -(H*b*n^2+c*t^2) := by linear_combination e
    have m := congrArg natDegree d
    rw [natDegree_mul an (pow_ne_zero _ nn),natDegree_pow,natDegree_neg] at m
    have b1 := natDegree_add_le (H*b*n^2) (c*t^2)
    have b2 := natDegree_mul_le (p:=H*b) (q:=n^2)
    have b3 := natDegree_mul_le (p:=H) (q:=b)
    have b4 := natDegree_mul_le (p:=c) (q:=t^2)
    rw [natDegree_pow] at b2 b4
    omega
  have h1 := natDegree_mul_le (p:=a) (q:=t*p+n)
  have h2 := natDegree_add_le (t*p) n
  have h3 := natDegree_mul_le (p:=t) (q:=p)
  omega

theorem no_root47 {a b c H J p : K[X]} (an : a≠0)
    (ad : a.natDegree≤306000) (bd : b.natDegree≤306000) (cd : c.natDegree≤4501000)
    (hd : H.natDegree≤2097152) (hs : Squarefree H) (pd : p.natDegree≤1048575)
    (jd : 1471989≤ J.natDegree) (jh : J∣H)
    (fp : J^3∣a*p^4+H*b*p^2+c) (fn : a*p^4+H*b*p^2+c≠0)
    (N T : K[X]) (tn : T≠0) (eq : a*N^4+H*b*T^2*N^2+c*T^4=0) : False := by
  obtain ⟨g,n,t,gn,cop,e,e'⟩ := split_pair (A:=N) (B:=T) (Or.inr tn)
  have t0 : t≠0 := by intro h;rw [e',h,mul_zero] at tn; exact tn rfl
  have r : a*n^4+H*b*t^2*n^2+c*t^4=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 gn)
    rw [e,e'] at eq
    linear_combination eq
  have dv : t^2∣a*n^4 := ⟨-(H*b*n^2+c*t^2),by linear_combination r⟩
  obtain ⟨A,hA⟩ := (cop.symm.pow).dvd_of_dvd_mul_right dv
  have A0 : A≠0 := by intro h;rw [hA,h,mul_zero] at an;exact an rfl
  have eA : A*n^4+H*b*n^2+c*t^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 t0)
    rw [hA] at r
    linear_combination r
  have dA : A.natDegree+2*t.natDegree≤306000 := by
    rw [hA,natDegree_mul (pow_ne_zero _ t0) A0,natDegree_pow] at ad
    omega
  let W := t*p+n
  have E : t^2*(a*p^4+H*b*p^2+c)=A*W^4+H*b*W^2 := by
    unfold W
    rw [hA,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    linear_combination -eA+c*t^2*CharTwo.two_eq_zero (R:=K[X])
  have wn : W≠0 := by
    intro h
    apply (mul_ne_zero (pow_ne_zero 2 t0) fn)
    rw [E,h];ring
  have dJ : J∣A*W^4 := by
    have eJ : J∣A*W^4+H*b*W^2 := E ▸ dvd_mul_of_dvd_right
      ((dvd_pow_self J (by decide : 3≠0)).trans fp) (t^2)
    have h := dvd_sub eJ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left jh b) (W^2))
    rw [show A*W^4+H*b*W^2-H*b*W^2=A*W^4 by ring] at h
    exact h
  have y : J∣(A*W)^4 := dJ.trans ⟨A^3,by ring⟩
  have z := ((hs.squarefree_of_dvd jh).dvd_pow_iff_dvd (by decide : 4≠0)).mp y
  exact not_lt_of_ge (jd.trans (natDegree_le_of_dvd z (mul_ne_zero A0 wn)))
      (root_degree A0 dA bd cd hd pd eA)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRoot47

-- Source unit FourthMatrixPack47.lean
section UnitOfFourthMatrixPack47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem jet_pack47 (D : KerD45Data) (A : Finset I) (Yp : K[X])
   (high : A=nativeHighSites D) (fit : ∀i∈A, Yp.eval (BinaryIRSProfile.domain i)=D.y i) :
    loc A∣D.gj 1 ∧
    loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
    loc A^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
    loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
        ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative := by
  have h (i : I) (hi : i∈A) : 2≤ D.k i := (Finset.mem_filter.mp (high ▸ hi : i∈nativeHighSites D)).2
  have jet (i : I) (hi : i∈A) := jet_at47 D i (h i hi) Yp (fit i hi)
  refine ⟨?_,loc_dvd_pow _ _ (fun i hi => (jet i hi).1),
    loc_dvd_pow _ _ (fun i hi => (jet i hi).2.1),loc_dvd_pow _ _ (fun i hi => (jet i hi).2.2)⟩
  rw [←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact dvd_iff_isRoot.mpr (native_middle_root_of_high_site i (h i hi))

theorem jet_agree47 (D : KerD45Data) (A : Finset I) (Yp : K[X]) (hd : 2090000≤ A.card)
   (high : A=nativeHighSites D) (fit : ∀i∈A, Yp.eval (BinaryIRSProfile.domain i)=D.y i) :
   let J := loc (A∩D.Az)
   1471989≤ J.natDegree ∧ J∣loc A ∧ J∣D.P+Yp ∧ J^3∣D.f1.eval D.P := by
  intro J
  have sites (i : I) (hi : i∈A∩D.Az) : i∈nativeHighSites D :=
    high ▸ (Finset.mem_inter.mp hi).1
  refine ⟨?_,?_,?_,?_⟩
  · have u := Finset.card_union_add_card_inter A D.Az
    have m : (A∪D.Az).card≤2097152 :=
      (Finset.card_le_univ _).trans (by rw [BinaryLargeGap.index_card];decide)
    have k : 1479141≤ D.Az.card := D.hAz_card
    unfold J;rw [loc_deg];omega
  · rw [←pow_one J]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact loc_factor i A (Finset.mem_inter.mp hi).1
  · rw [←pow_one J]
    apply loc_dvd_pow
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
    rw [pow_one,dvd_iff_isRoot,IsRoot,eval_add,fit i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
  · apply loc_dvd_pow
    intro i hi
    have h : 2≤ D.k i := (Finset.mem_filter.mp (sites i hi)).2
    exact (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans
        (D.pow_dvd_f1_eval_P i (Finset.mem_inter.mp hi).2)

theorem jet_degrees47 (D : KerD45Data) (A : Finset I) (b : K[X]) (hb : D.gj 1=loc A*b)
    (high : A=nativeHighSites D) (cap : cost D + (D.n0+D.n1)≤306000) :
    (D.gj 2).natDegree≤306000 ∧ b.natDegree≤306000 ∧ (D.gj 0).natDegree≤4501000 ∧
    (Mi D 0).natDegree≤5548874 ∧ (Mi D 1).natDegree≤3451724 ∧ (Mi D 2).natDegree≤1354574 := by
  obtain ⟨a,d,c⟩ := degABC D
  have h : b.natDegree≤306000 := by
    by_cases bn : b=0
    · simp [bn]
    have s := D.n_sum_eq_N
    rw [hb,natDegree_mul (loc_nonzero _) bn,loc_deg,high,nativeHighSites_card] at d
    norm_num [wY,N] at s d
    omega
  have d0 := D.two_mul_natDegree_Pj_le 0
  have d1 := D.two_mul_natDegree_Pj_le 1
  have d2 := D.two_mul_natDegree_Pj_le 2
  unfold cost at *
  norm_num [Mi,natDegree_comp_X_sq,wY] at a c cap d0 d1 d2 ⊢
  omega

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixPack47

-- Source unit FourthGMake47.lean
section UnitOfFourthGMake47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem makeG47 (S : Finset K) (q : ℕ) (D : K→KerD45Data) (A : Finset I)
    (Y0 Y1 : K[X]) (hd : 2090000≤ A.card)
    (high : ∀z∈S,A=nativeHighSites (D z))
    (fit : ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
    (cap : ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤306000) :
    ∃ f : Family47 S q, ∃ r : f.Rich, f.H=loc A ∧
      (∀z∈S,r.M0 z=Mi (D z) 0 ∧ r.M1 z=Mi (D z) 1 ∧ r.M2 z=Mi (D z) 2 ∧ r.P z=(D z).P) ∧
      ∀z∈S,f.a z=(D z).gj 2 ∧ f.H*f.b z=(D z).gj 1 ∧ f.c z=(D z).gj 0 := by
  classical
  let b := fun z => (D z).gj 1 / loc A
  let Yz := fun z => Y0+C (z^q)*Y1
  let J := fun z => loc (A∩(D z).Az)
  have pack (z : K) (hz : z∈S) := jet_pack47 (D z) A (Yz z) (high z hz) (fit z hz)
  have agree (z : K) (hz : z∈S) := jet_agree47 (D z) A (Yz z) hd (high z hz) (fit z hz)
  have hb (z : K) (hz : z∈S) : (D z).gj 1=loc A*b z :=
    (EuclideanDomain.mul_div_cancel' (loc_nonzero _) (pack z hz).1).symm
  have deg (z : K) (hz : z∈S) := jet_degrees47 (D z) A (b z) (hb z hz) (high z hz) (cap z hz)
  have ub : (loc A).natDegree≤2097152 := by
    rw [loc_deg]
    exact (Finset.card_le_univ A).trans (by rw [BinaryLargeGap.index_card];decide)
  have fp (z : K) (hz : z∈S) :
      J z^3∣(D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0 := by
    rw [←hb z hz,←fp_eq]
    exact (agree z hz).2.2.2
  have fn (z : K) (hz : z∈S) :
      (D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0≠0 := by
    rw [←hb z hz,←fp_eq]
    exact (D z).f1_eval_P_ne_zero
  let f : Family47 S q :=
    ⟨fun z => (D z).gj 2,b,fun z => (D z).gj 0,loc A,Y0,Y1,loc_nonzero _,
     by rw [loc_deg];exact hd,ub,loc_squarefree47 _,fun z _ => (D z).g2_ne_zero,
     fun z hz => (deg z hz).1,fun z hz => (deg z hz).2.1,fun z hz => (deg z hz).2.2.1,
     fun z hz => by rw [←hb z hz];exact (pack z hz).2.1,
     fun z hz => no_root47 (D z).g2_ne_zero (deg z hz).1 (deg z hz).2.1 (deg z hz).2.2.1
       ub (loc_squarefree47 _) (D z).hPdeg (agree z hz).1 (agree z hz).2.1
       (fp z hz) (fn z hz)⟩
  let r : f.Rich :=
    ⟨loc (Finset.univ \ A),?_,?_,fun z => (D z).P,J,
    fun z _ => (D z).hPdeg,fun z hz => (agree z hz).1,
    fun z hz => (agree z hz).2.1,fun z hz => (agree z hz).2.2.1,fp,fn,
    fun z => Mi (D z) 0,fun z => Mi (D z) 1,fun z => Mi (D z) 2,
    fun z hz => (deg z hz).2.2.2.1,fun z hz => (deg z hz).2.2.2.2.1,
    fun z hz => (deg z hz).2.2.2.2.2,
    fun z _ => derivative_comp_square _,fun z _ => derivative_comp_square _,
    fun z _ => derivative_comp_square _,?_,?_⟩
  · exact ⟨f,r,rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun z hz => ⟨rfl,(hb z hz).symm,rfl⟩⟩
  · rw [show Ndom=loc Finset.univ by unfold Ndom; rfl]
    change loc A*loc (Finset.univ \ A)=loc Finset.univ
    unfold loc
    rw [←Finset.prod_union (Finset.disjoint_left.mpr fun i hi hu => (Finset.mem_sdiff.mp hu).2 hi),Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · rw [loc_deg,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
       BinaryLargeGap.index_card]
    unfold N
    omega
  · intro z hz
    change loc A^2∣Mi (D z) 1+(loc A*b z*Yz z).derivative
    rw [←hb z hz]
    exact (pack z hz).2.2.1
  · intro z hz
    change loc A^4∣Mi (D z) 0+Mi (D z) 1*Yz z^2+Mi (D z) 2*Yz z^4+
        (((D z).gj 2*Yz z^4+loc A*b z*Yz z^2+(D z).gj 0)*Yz z).derivative
    rw [←hb z hz]
    exact (pack z hz).2.2.2

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGMake47

-- Source unit FourthAbHard47.lean
section UnitOfFourthAbHard47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def AbHard47 : Prop :=
  Span47.Param47 S 82 f.a ∧ Span47.Param47 S 82 (fun z => f.H*f.b z) ∧
  ∃ r : f.Rich, ∀z∈S,∃D : KerD45Data,∃s : KerD45Syzygy D,
    AbInput47 s ∧ f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧
      r.M1 z=Mi D 1 ∧ r.l.natDegree=D.n0+D.n1 ∧
      r.M0 z=Mi D 0 ∧ r.M2 z=Mi D 2 ∧ r.P z=D.P ∧ f.H=loc (nativeHighSites D)
theorem AbHard47.restrict {f : Family47 S q} (h : f.AbHard47) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).AbHard47 := by
  obtain ⟨pa,pb,r,h⟩ := h
  refine ⟨?_,?_,r.restrict sub,fun z hz => h z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pa n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pb n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩


private theorem leadingAb47 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

private theorem middleAb47 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem nativeHardAb47 {u₀ u₁ : I→K} {g : Model u₀ u₁ q} {P : K→K[X]} {Az : K→Finset I}
    (hq : q=1∨q=2) (height : mixed q g.F≤41*q) (hs : S.Nonempty)
    (route : KerD45Data → Prop)
    (native : ∀z∈S, ∃ d:NativeAt g z (P z) (Az z), ∃ s:KerD45Syzygy d.D,
      AbInput47 s ∧ route d.D) :
    ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ f.AbHard47 ∧ ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      route d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
  classical
  obtain ⟨z,hz⟩ := hs
  choose w s giv keep using native
  have cap (x : K) (h : x∈S) :
      cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤306000 := by
    have e := (giv x h).bound
    have d := e.1
    have n := e.2.1
    unfold cost wY
    omega
  have small := fun x h => (giv x h).bound.2.1
  have big := fun x h => (giv x h).bound.2.2.2
  have mid := fun x h => (giv x h).nonzero
  let d := w z hz
  let D := fun x => if h : x∈S then (w x h).D else d.D
  have ed (x : K) (h : x∈S) : D x=(w x h).D := dite_eq_left h
  have same (x : K) (h : x∈S) : (D x).k=d.D.k := by rw [ed _ h,(w x h).orders,d.orders]
  let A := nativeHighSites d.D
  have hd : 2090000≤ A.card := by
    have m : d.D.n0+d.D.n1≤7152 := small z hz
    have := d.D.n_sum_eq_N
    unfold A
    rw [nativeHighSites_card]
    unfold N at *
    omega
  have high (x : K) (h : x∈S) : A=nativeHighSites (D x) := by
    unfold A nativeHighSites
    rw [same _ h]
  let Y0 := Lagrange.interpolate A BinaryIRSProfile.domain u₀
  let Y1 := Lagrange.interpolate A BinaryIRSProfile.domain u₁
  have fit (x : K) (h : x∈S) (i : I) (hi : i∈A) :
      (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i := by
    have e0 : Y0.eval (BinaryIRSProfile.domain i)=u₀ i :=
      Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
    have e1 : Y1.eval (BinaryIRSProfile.domain i)=u₁ i :=
      Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
    rw [eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
  have bd (x : K) (h : x∈S) : cost (D x)+((D x).n0+(D x).n1)≤306000 := by
    rw [ed _ h];exact cap x h
  obtain ⟨f,r,hA,Mc,rp⟩ := makeG47 S q D A Y0 Y1 hd high fit bd
  have wide : f.Wider := by
    intro x h
    rw [(rp x h).1,ed _ h]
    exact big x h
  have pa : Span47.Param47 S 82 f.a := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 4).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (41*q) g.F).mp height 1 4 k zero
      omega
    · intro x h
      rw [(rp x h).1,ed _ h,leadingAb47 (w x h),Polynomial.coeff_map]
      rfl
  have pb : Span47.Param47 S 82 (fun z => f.H*f.b z) := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 2).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (41*q) g.F).mp height 1 2 k zero
      omega
    · intro x h
      dsimp only
      rw [(rp x h).2.1,ed _ h,middleAb47 (w x h),Polynomial.coeff_map]
      rfl
  refine ⟨f,⟨fun x h => le_trans (by decide : 250000≤286000) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,?_⟩,r,?_⟩
  · intro T sub many B all x h
    rw [pa.interpolate sub (by omega) x h]
    exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right (all y hy) _
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw [hA,l],cap x h,small x h,b.1,b.2.1,b.2.2.1⟩
    intro n
    exact mid x h (by rw [←a.2.1,n,mul_zero])


  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨(w x h).D,s x h,giv x h,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
    have e := congrArg natDegree r.hl
    have ln : r.l≠0 := by intro hl;exact ndomN (by rw [←r.hl,hl,mul_zero])
    rw [natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
    have s := (w x h).D.n_sum_eq_N
    unfold N at s
    omega
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbHard47

-- Source unit FourthGHard47.lean
section UnitOfFourthGHard47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def GHard47 : Prop :=
  Span47.Param47 S 82 f.a ∧ Span47.Param47 S 82 (fun z => f.H*f.b z) ∧
  ∃ r : f.Rich, ∀z∈S,∃D : KerD45Data,∃s : KerD45Syzygy D,
    GInput47 s ∧ f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧
      r.M1 z=Mi D 1 ∧ r.l.natDegree=D.n0+D.n1 ∧
      r.M0 z=Mi D 0 ∧ r.M2 z=Mi D 2 ∧ r.P z=D.P
theorem GHard47.restrict {f : Family47 S q} (h : f.GHard47) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).GHard47 := by
  obtain ⟨pa,pb,r,h⟩ := h
  refine ⟨?_,?_,r.restrict sub,fun z hz => h z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pa n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pb n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩


private theorem leadingG47 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

private theorem middleG47 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem nativeHardG47 {u₀ u₁ : I→K} {g : Model u₀ u₁ q} {P : K→K[X]} {Az : K→Finset I}
    (hq : q=1∨q=2) (height : mixed q g.F≤41*q) (hs : S.Nonempty)
    (route : KerD45Data → Prop)
    (native : ∀z∈S, ∃ d:NativeAt g z (P z) (Az z), ∃ s:KerD45Syzygy d.D,
      GInput47 s ∧ route d.D) :
    ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ f.GHard47 ∧ ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      route d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
  classical
  obtain ⟨z,hz⟩ := hs
  choose w s giv keep using native
  have cap (x : K) (h : x∈S) :
      cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤306000 := by
    have e := (giv x h).bound
    have d := e.1
    have n := e.2.1
    unfold cost wY
    omega
  have small := fun x h => (giv x h).bound.2.1
  have big := fun x h => (giv x h).bound.2.2.2
  have mid := fun x h => (giv x h).nonzero
  let d := w z hz
  let D := fun x => if h : x∈S then (w x h).D else d.D
  have ed (x : K) (h : x∈S) : D x=(w x h).D := dite_eq_left h
  have same (x : K) (h : x∈S) : (D x).k=d.D.k := by rw [ed _ h,(w x h).orders,d.orders]
  let A := nativeHighSites d.D
  have hd : 2090000≤ A.card := by
    have m : d.D.n0+d.D.n1≤7152 := small z hz
    have := d.D.n_sum_eq_N
    unfold A
    rw [nativeHighSites_card]
    unfold N at *
    omega
  have high (x : K) (h : x∈S) : A=nativeHighSites (D x) := by
    unfold A nativeHighSites
    rw [same _ h]
  let Y0 := Lagrange.interpolate A BinaryIRSProfile.domain u₀
  let Y1 := Lagrange.interpolate A BinaryIRSProfile.domain u₁
  have fit (x : K) (h : x∈S) (i : I) (hi : i∈A) :
      (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i := by
    have e0 : Y0.eval (BinaryIRSProfile.domain i)=u₀ i :=
      Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
    have e1 : Y1.eval (BinaryIRSProfile.domain i)=u₁ i :=
      Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
    rw [eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
  have bd (x : K) (h : x∈S) : cost (D x)+((D x).n0+(D x).n1)≤306000 := by
    rw [ed _ h];exact cap x h
  obtain ⟨f,r,hA,Mc,rp⟩ := makeG47 S q D A Y0 Y1 hd high fit bd
  have wide : f.Wider := by
    intro x h
    rw [(rp x h).1,ed _ h]
    exact big x h
  have pa : Span47.Param47 S 82 f.a := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 4).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (41*q) g.F).mp height 1 4 k zero
      omega
    · intro x h
      rw [(rp x h).1,ed _ h,leadingG47 (w x h),Polynomial.coeff_map]
      rfl
  have pb : Span47.Param47 S 82 (fun z => f.H*f.b z) := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 2).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (41*q) g.F).mp height 1 2 k zero
      omega
    · intro x h
      dsimp only
      rw [(rp x h).2.1,ed _ h,middleG47 (w x h),Polynomial.coeff_map]
      rfl
  refine ⟨f,⟨fun x h => le_trans (by decide : 250000≤286000) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,?_⟩,r,?_⟩
  · intro T sub many B all x h
    rw [pa.interpolate sub (by omega) x h]
    exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right (all y hy) _
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw [hA,l],cap x h,small x h,b.1,b.2.1,b.2.2.1⟩
    intro n
    exact mid x h (by rw [←a.2.1,n,mul_zero])


  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨(w x h).D,s x h,giv x h,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2⟩
    have e := congrArg natDegree r.hl
    have ln : r.l≠0 := by intro hl;exact ndomN (by rw [←r.hl,hl,mul_zero])
    rw [natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
    have s := (w x h).D.n_sum_eq_N
    unfold N at s
    omega
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGHard47
