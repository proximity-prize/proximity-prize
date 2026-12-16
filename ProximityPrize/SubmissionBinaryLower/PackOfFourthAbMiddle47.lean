import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftPrimalPark47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
import ProximityPrize.SubmissionBinaryLower.FourthAb47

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
   p.β.natDegree≤77554 ∧ r.u.natDegree≤77554 ∧
   s.V.natDegree≤155000 ∧ j.J.natDegree≤155000 ∧ r.t.natDegree≤155002 := by
   obtain ⟨_,_,e,l,w,t,_,_,_⟩ := f.guard47 unpaid
   have a := (degABC D).1
   have sh := f.cap.short
   have h := f.cap.high
   have vv := s.boundV
   have ff := s.boundF
   have vu : s.V.natDegree≤155000 := by
      linarith only [vv,e,l,sh,h, Nat.zero_le D.n3,Nat.zero_le (loc (off S)).natDegree]
   have ft : s.F.natDegree≤620000 := by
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
theorem Pair.priceHh48 (unpaid : ¬ FourthRow47 D) :
    4*y.h.natDegree+2097176+16*D.n3+4*(loc (off S)).natDegree ≤
       4*y.g.natDegree+2*p.n.natDegree+14*(loc (low D)).natDegree+(D.gj 2).natDegree+9*cost D+15 := by
   have B := (boundA (p:=p)).2
   have U := r.uBound
   have V := s.boundV
   have J := j.boundJ
   have T0 := r.tBound
   have F := s.boundF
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
   · have low := f.guard47 unpaid
     have := Twin.deggcd47 _ D.g2_ne_zero
     rw [zn,natDegree_zero];omega
   rw [natDegree_mul f.en zn] at hh
   omega

include q in
theorem Pair.boundHh (unpaid : ¬ FourthRow47 D) :
    2*(f.E.natDegree+y.h.natDegree) ≤
       2*y.g.natDegree+f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree+465118 := by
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
       2*y.g.natDegree+f.E.natDegree+p.n.natDegree+(loc (low D)).natDegree+465118 := by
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
theorem tall_delta47 (unpaid : ¬ FourthRow47 D) (sm : (D.gj 1).natDegree<2097152+173000) :
    560000≤(delta S).natDegree ∧
    2097156+f.E.natDegree≤2*(delta S).natDegree+4*(loc (low D)).natDegree+
      4*(loc (off S)).natDegree+2*(D.gj 2).natDegree+cost D := by
  let J := Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
  have od := op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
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
  have a := (degABC D).1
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

theorem small_core47 (unpaid : ¬ FourthRow47 D) : y.g.natDegree≤5742 := by
  have h := (f.guard47 unpaid).2.1
  rw [←y.gs,natDegree_pow] at h
  omega

include s in
theorem chi_nonzero47 (unpaid : ¬ FourthRow47 D) (tall:560000≤(delta S).natDegree) :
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
  have h : b.H.natDegree+y.h.natDegree≤18000 := by omega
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
    (small:abTail48 D) : 2097152+173000≤(D.gj 1).natDegree := by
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
  have hn := s.chi_nonzero47 y unpaid tall.1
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
  have hh := q.priceHh48 y unpaid
  obtain ⟨_,_,e,l,_,t,_⟩ := f.guard47 unpaid
  have o := f.off_bound
  have a := (degABC D).1
  have v := f.cap.syz
  have h := f.cap.high
  have sh := f.cap.short
  have se := f.slack
  have g2 := congrArg natDegree y.gs
  rw [natDegree_pow] at g2
  have gc := deggcd47 _ D.g2_ne_zero
  have cost_eq : (cost D:ℤ)=(D.W_F:ℤ)-5242874 := by
    have low := D.hWF_lo
    change 5242875≤ D.W_F+1 at low
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    omega
  have loc_eq : (loc (low D)).natDegree=D.n0+D.n1 := by rw [loc_deg,low_card]
  unfold FourthRow47 at unpaid
  unfold abTail48 at small
  rcases le_max_iff.mp cd with cd | cd <;> lia
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbMiddle47
