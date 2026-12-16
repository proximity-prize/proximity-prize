import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPanel47

-- Source unit FourthPanelDeg47.lean
section UnitOfFourthPanelDeg47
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


theorem ndomN : Ndom ≠ 0 := by
  intro h; have n := locator_degree; rw [h,natDegree_zero] at n;omega

theorem prodD47 (p q : K[X]) :
    (p*q).derivative.natDegree ≤ p.natDegree+q.natDegree :=
  (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)

namespace Panel
variable {S : KerD45Syzygy D} {f : Frame S} (p : Panel f)
include p

theorem nQ : f.Q≠0 := mul_ne_zero p.qn (loc_nonzero _)

theorem deg_m : p.m.natDegree+2 ≤ cost D + 2*(loc (low D)).natDegree := by
  have d := congrArg natDegree p.mm
  have h := (degABC D).2.1
  norm_num [wY] at h
  have v := natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
  rw [natDegree_pow] at v
  rw [natDegree_mul ndomN p.mn,locator_degree] at d
  omega

theorem deg_Q : f.Q.natDegree=1048576+p.g.natDegree := by
  have ad := (degABC D).1
  have md := p.deg_m
  have less : cost D + (loc (low D)).natDegree < 1000000 := by
    have e := f.cap
    rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
    omega
  have e := congrArg natDegree p.qq
  have q : (C f.μ*D.gj 2*p.m).natDegree < (Ndom*p.g^2).natDegree := by
    rw [natDegree_mul ndomN (pow_ne_zero _ p.gn),locator_degree,natDegree_pow]
    refine natDegree_mul_le.trans_lt ?_
    have d := natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
    rw [natDegree_C] at d
    omega
  rw [natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
     natDegree_mul ndomN (pow_ne_zero _ p.gn),locator_degree,natDegree_pow] at e
  omega

theorem deg_g : p.g.natDegree+2*over47 S≤ cost D+(loc (low D)).natDegree := by
  by_cases z : over47 S=0
  · have v := prodD47 (D.gj 2) p.m
    rw [←p.gg,natDegree_pow] at v
    have a := (degABC D).1
    have b := p.deg_m
    omega
  have rn : S.R≠0 := by intro rn;apply z; unfold over47;rw [rn,natDegree_zero];omega
  have rz := congrArg natDegree f.rz
  rw [natDegree_mul p.qn (pow_ne_zero _ rn),natDegree_pow] at rz
  have d := natDegree_mul_le (p:=f.r) (q:=(delta S)^2)
  rw [natDegree_pow] at d
  have r := prodD47 (D.gj 1) (D.gj 0)
  rw [← f.r2, natDegree_pow] at r
  have a := degABC D
  have dg := p.deg_Q
  rw [Frame.Q,natDegree_mul p.qn (loc_nonzero _)] at dg
  unfold over47 at *
  norm_num [wY] at *
  omega

theorem boundT : 2*(over47 S:ℤ) ≤ cost D+((loc (low D)).natDegree:ℤ) := by
  have h := p.deg_g
  omega

theorem deg_H : f.H.natDegree≤(delta S).natDegree+2*((loc (low D)).natDegree+(loc (off S)).natDegree)+2*cost D := by
  have h := prodD47 (D.gj 2 * loc (low D)) f.B
  have l := natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
  have a := (degABC D).1
  have b := f.bh
  unfold Frame.H flatH
  refine natDegree_mul_le.trans ?_
  rw [natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow]
  omega

theorem deg_J (jn : p.J≠0) : p.J.natDegree+1048576≤(delta S).natDegree+2*((loc (low D)).natDegree+(loc (off S)).natDegree)+2*cost D := by
  have e := congrArg natDegree p.jy
  rw [natDegree_mul (pow_ne_zero 2 p.nQ) jn,natDegree_pow] at e
  have h := prodD47 (D.gj 2 * loc (low D) * f.B * p.g) f.Q
  have l := natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
  have l₁ := natDegree_mul_le (p:=D.gj 2 * loc (low D)) (q:=f.B)
  have l₂ := natDegree_mul_le (p:=D.gj 2 * loc (low D) * f.B) (q:=p.g)
  have a := (degABC D).1
  have b := f.bh
  have w := p.deg_Q
  have v : (f.Yj p.g).natDegree ≤ (delta S).natDegree+2*(loc (off S)).natDegree+
      (D.gj 2 * loc (low D) * f.B * p.g * f.Q).derivative.natDegree := by
    unfold Frame.Yj flatJ
    refine natDegree_mul_le.trans ?_
    rw [natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow]
  omega

end Panel

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthPanelDeg47

-- Source unit FourthTwinZero47.lean
section UnitOfFourthTwinZero47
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
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)
include f

theorem deg_m : f.m.natDegree+2 ≤ cost D + 2*(loc (low D)).natDegree := by
  have d := congrArg natDegree f.mm
  have h := (degABC D).2.1
  norm_num [wY] at h
  have v := natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
  rw [natDegree_pow] at v
  rw [natDegree_mul ndomN f.m0,locator_degree] at d
  omega

theorem deg_Q (gn : f.g≠0) : f.Q.natDegree=1048576+f.g.natDegree := by
  have ad := (degABC D).1
  have md := f.deg_m
  have less : cost D + (loc (low D)).natDegree < 1000000 := by
    have e := f.cap
    rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
    omega
  have e := congrArg natDegree f.Qsq
  have q : (C f.μ*D.gj 2*f.m).natDegree < (Ndom*f.g^2).natDegree := by
    rw [natDegree_mul ndomN (pow_ne_zero _ gn),locator_degree,natDegree_pow]
    refine natDegree_mul_le.trans_lt ?_
    have d := natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
    rw [natDegree_C] at d
    omega
  rw [natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
     natDegree_mul ndomN (pow_ne_zero _ gn),locator_degree,natDegree_pow] at e
  omega


theorem deg_g : f.g.natDegree≤ cost D+(loc (low D)).natDegree := by
  have v := prodD47 (D.gj 2) f.m
  rw [←f.gg,natDegree_pow] at v
  have a := (degABC D).1
  have b := f.deg_m
  omega

theorem degK0 : f.K0.natDegree≤ f.g.natDegree+cost D+(loc (low D)).natDegree := by
  have main : f.K0^2 = hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2) + f.κ*C f.μ*f.g^4 := by
    rw [K0,←hasse2_square,mul_pow,f.Qsq,
      show f.g^2*(C f.μ*D.gj 2*f.m + Ndom*f.g^2) =
        C f.μ*D.gj 2*f.m*f.g^2 + Ndom*f.g^4 by ring,
      map_add,hasse2_mul Ndom,derivative_fourth,hasse2_fourth,f.mh,f.md]
    ring
  have eq := congrArg natDegree main
  rw [natDegree_pow] at eq
  have v := natDegree_add_le (hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)) (f.κ*C f.μ*f.g^4)
  have s := Polynomial.natDegree_hasseDeriv_le (C f.μ*D.gj 2*f.m*f.g^2) 2
  have s1 := natDegree_mul_le (p:=C f.μ*D.gj 2*f.m) (q:=f.g^2)
  have s2 := natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
  have s3 := natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  have s4 := natDegree_mul_le (p:=f.κ*C f.μ) (q:=f.g^4)
  have s5 := natDegree_mul_le (p:=f.κ) (q:=C f.μ)
  have kd := f.kd
  have dg := f.deg_g
  have dm := f.deg_m
  have da := (degABC D).1
  rw [natDegree_pow] at s1 s4
  rw [natDegree_C] at s3 s5
  omega

theorem nY : f.Y≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn

theorem degY : f.Y.natDegree+cost D+(loc (low D)).natDegree < 1048576 := by
  rw [«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn,
    natDegree_mul (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _),natDegree_mul f.dn (loc_nonzero _)]
  have d := congrArg natDegree f.dd
  rw [natDegree_pow] at d
  have z := f.zd
  have c := f.cap
  rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem flatK (h : f.C0.derivative=0) : f.K0=0 := by
  by_cases gz : f.g=0
  · rw [K0,gz,zero_mul,map_zero]
  have r := f.YK
  rw [f.YQ,h,mul_zero,mul_zero] at r
  have x : f.K0*f.Y = f.Q*f.L0 := by
    linear_combination r - f.Q*f.L0*CharTwo.two_eq_zero (R:=K[X])
  by_contra kn
  have ln : f.L0≠0 := by
    intro w
    rw [w,mul_zero] at x
    exact mul_ne_zero kn f.nY x
  have d := congrArg natDegree x
  rw [natDegree_mul kn f.nY,natDegree_mul f.nQ ln] at d
  have q := f.deg_Q gz
  have k := f.degK0
  have y := f.degY
  omega

theorem flatP (h : f.C0.derivative=0) : f.P=0 := by
  apply (mul_eq_zero.mp _).resolve_left f.nQ
  rw [f.PQ,h,f.flatK h,mul_zero,mul_zero,zero_add]

end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinZero47

-- Source unit FourthTwinNonzero47.lean
section UnitOfFourthTwinNonzero47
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
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)
include f

theorem aElarge : 3*f.E.natDegree<(D.gj 2).natDegree := by
  have v := f.slack
  have c := f.cap
  rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem Hn : f.H≠0 := by
  have eq := f.Hsq
  have nn := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
  intro h
  rw [h,zero_pow (by decide : (2:ℕ)≠0),zero_add] at eq
  have jn : f.J≠0 := by
    intro w
    rw [w,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at eq
    exact nn eq
  have d := congrArg natDegree eq
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
    natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,
    natDegree_mul ndomN (pow_ne_zero _ jn),locator_degree] at d
  have ad := (degABC D).1
  have c := f.cap
  rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem Jn : f.J≠0 := by
  intro jz
  let V := f.Δ*loc (low D)*loc (off S)^2*f.B
  have hv : f.H=(D.gj 2*V).derivative := by
    rw [H,show D.gj 2*V=loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B) by unfold V;ring]
    conv_rhs => rw [derivative_mul,derivative_square]
    ring
  have z := f.js
  rw [jz,zero_pow (by decide : (2:ℕ)≠0),derivative_mul] at z
  have v : f.E*f.H = D.gj 2*(f.E*V).derivative := by
    rw [hv,derivative_mul]
    conv_rhs => rw [derivative_mul]
    linear_combination -V*z-D.gj 2*f.E.derivative*V*CharTwo.two_eq_zero (R:=K[X])
  have d := natDegree_le_of_dvd (show D.gj 2∣f.E*f.H from ⟨_,v⟩) (mul_ne_zero f.en f.Hn)
  rw [natDegree_mul f.en f.Hn] at d
  have e := congrArg natDegree f.Hsq
  rw [jz,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
    natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,natDegree_pow] at e
  have h := f.aElarge
  omega

theorem flatGn (h : f.C0.derivative=0) : f.g≠0 := by
  intro gz
  have v := f.flatP h
  rw [P,gz,zero_mul,zero_add] at v
  exact mul_ne_zero f.nQ f.Jn v

theorem gH (h : f.C0.derivative=0) : f.g*f.H=f.Q*f.J := by
  have v := f.flatP h
  rw [P] at v
  exact (eq_neg_of_add_eq_zero_left v).trans (CharTwo.neg_eq _)

theorem mJ (h : f.C0.derivative=0) : f.m*f.J^2=f.g^2*f.E := by
  have q := congrArg (·^2) (f.gH h)
  simp only [mul_pow] at q
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero)
  linear_combination -q - f.g^2*f.Hsq - f.J^2*f.Qsq-f.J^2*f.g^2*Ndom*CharTwo.two_eq_zero (R:=K[X])

theorem mH (h : f.C0.derivative=0) : f.m*f.H^2=f.Q^2*f.E := by
  linear_combination -f.m*f.Hsq-f.E*f.Qsq-Ndom*f.mJ h-Ndom*f.E*f.g^2*CharTwo.two_eq_zero (R:=K[X])

theorem mflat (h : f.C0.derivative=0) : (f.m*f.E).derivative=0 := by
  apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (C_ne_zero.mpr f.mn) (pow_ne_zero 2 D.g2_ne_zero))
  rw [←f.Psq,f.flatP h,zero_pow (by decide : (2:ℕ)≠0)]

end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinNonzero47

-- Source unit FourthTwinG47.lean
section UnitOfFourthTwinG47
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
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)
include f

theorem qsmall (gz : f.g=0) : f.Q.natDegree≤ cost D+(loc (low D)).natDegree := by
  have v := congrArg natDegree f.Qsq
  rw [gz,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,natDegree_pow] at v
  have u := natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
  have w := natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  rw [natDegree_C] at w
  have d := f.deg_m
  have a := (degABC D).1
  omega

theorem Cdagger (nz : f.C0.derivative≠0) :
    3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree ≤
    f.Q.natDegree+f.Y.natDegree := by
  have v := prodD47 f.Q f.Y
  have d := pow_ne_zero 3 (delta_nonzero S)
  have l := pow_ne_zero 2 (loc_nonzero (low D))
  have o := pow_ne_zero 4 (loc_nonzero (off S))
  rw [f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) nz,natDegree_mul (mul_ne_zero d l) o,
    natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
  omega

theorem za_deg :
     f.Δ.natDegree+2*(loc (highPlaneSites S)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree ≤
       max (f.r.natDegree+2*(delta S).natDegree) (f.q.natDegree+2*S.R.natDegree) := by
  have a := natDegree_add_le (f.r*(delta S)^2) (f.q*S.R^2)
  have g := pow_ne_zero 2 (loc_nonzero (highPlaneSites S))
  have o := loc_nonzero (off S)
  rw [f.za,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn g) o) f.zn,
      natDegree_mul (mul_ne_zero f.dn g) o,natDegree_mul f.dn g,natDegree_pow] at a
  refine a.trans (max_le_max ?_ ?_)
  · have vv := (natDegree_mul_le (p:=f.r) (q:=(delta S)^2))
    rw [natDegree_pow] at vv
    exact vv
  · have vv := (natDegree_mul_le (p:=f.q) (q:=S.R^2))
    rw [natDegree_pow] at vv
    exact vv

theorem gn : f.g≠0 := by
  intro gz
  have nz : f.C0.derivative≠0 := fun h => f.flatGn h gz
  have q := f.qsmall gz
  have w := f.Cdagger nz
  have y := f.degY
  have d := congrArg natDegree f.dd
  rw [natDegree_pow] at d
  have r := prodD47 (D.gj 1) (D.gj 0)
  rw [←f.r2,natDegree_pow] at r
  have a := (degABC D).2
  have ll := f.za_deg
  have L := loc_sum S
  rw [loc_deg,loc_deg] at ll
  have s := f.cap
  rcases s with ⟨_,_,_,_,_,_,_,_,_,_⟩
  have ql : f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree := by
    rw [Q,natDegree_mul f.qn (loc_nonzero _)]
  simp only [loc_deg,over47,wY] at *
  omega

end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinG47

-- Source unit FourthTwinPrice47.lean
section UnitOfFourthTwinPrice47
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
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

theorem Bn : f.B≠0 := by
  intro b
  apply f.Hn
  rw [H,b,mul_zero,derivative_zero,mul_zero]

theorem q1n : f.q1≠0 := by intro z;apply f.qn;rw [f.qd,z,mul_zero]

theorem γn : C f.γ≠0 := by
  apply C_ne_zero.mpr
  intro z;apply f.mn
  rw [←f.mg,z,zero_pow (by decide : 2≠0)]

theorem Pd : D.gj 2∣f.P := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [f.Psq]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

noncomputable def W := Classical.choose f.Pd

theorem PW : f.P=D.gj 2*f.W := Classical.choose_spec f.Pd

theorem Wq :
    f.q1*f.W=loc (off S)^2*f.B*f.K0+C f.γ*D.gj 2*f.Δ^3*loc (low D)*loc (off S)^4*f.C0.derivative := by
  have v := f.PQ
  rw [Q,f.qd,f.PW,←f.dd] at v
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g2_ne_zero f.dn) (loc_nonzero (low D)))
  linear_combination v

noncomputable def V :=
    f.Δ*f.C0*f.K0+C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative

theorem price :
    f.Δ^3*loc (off S)^4*f.V=f.q1*(f.B*f.W+loc (off S)*f.Z0*f.K0) := by
  have u := f.bz
  rw [←f.dd] at u
  unfold V
  linear_combination -f.B*f.Wq-loc (off S)*f.K0*u -
    loc (off S)*f.q1*f.Z0*f.K0*CharTwo.two_eq_zero (R:=K[X])
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinPrice47

-- Source unit FourthWr47.lean
section UnitOfFourthWr47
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


namespace Panel
variable {S : KerD45Syzygy D} {f : Frame S} (p : Panel f)

private theorem upper_wr {g e m j l t w d c : ℕ} {u : ℤ}
    (vd : 2*w ≤ t+d) (wd : c ≤ 2*g+e) (dd : d ≤ max c (m+2*j))
    (dm : m+2 ≤ t+2*l) (dj2 : (j:ℤ) ≤ u) :
    2*(w:ℤ) ≤ max ((t:ℤ)+2*(g:ℤ)+e) (2*(t:ℤ)+2*(l:ℤ)+2*u) := by
  omega

noncomputable def wr := p.g*f.H+f.Q*p.J

theorem wr_eq : p.wr^2=C f.μ*D.gj 2*(p.g^2*f.E+p.m*p.J^2) := by
  unfold wr
  rw [add_pow_char _ _ 2,mul_pow,mul_pow,p.qq]
  linear_combination -p.g^2*p.hj

theorem wr_small (wn : p.wr≠0) :
    p.wr.natDegree+2*f.E.natDegree<(delta S).natDegree+2*(loc (off S)).natDegree := by
  have v := congrArg natDegree p.wr_eq
  rw [natDegree_pow] at v
  have vd : 2*p.wr.natDegree ≤ cost D+(p.g^2*f.E+p.m*p.J^2).natDegree := by
    rw [v]
    apply natDegree_mul_le.trans
    have := (degABC D).1
    rw [natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C]
    omega
  have gd := p.deg_g
  have wd : (p.g^2*f.E).natDegree ≤ 2*p.g.natDegree+f.E.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ p.gn) f.en,natDegree_pow]
  let dj : ℤ := (delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+
    2*(cost D:ℤ)-1048576
  have key := f.cap.smallWr p.boundT (g:=(p.g.natDegree:ℤ)) (j:=dj) (p:=(p.wr.natDegree:ℤ))
    (by omega) le_rfl
  suffices hh : 2*(p.wr.natDegree:ℤ) ≤ max ((cost D:ℤ)+2*(p.g.natDegree:ℤ)+f.E.natDegree)
      (2*(cost D:ℤ)+2*((loc (low D)).natDegree:ℤ)+2*dj) by
    have := key hh;omega
  by_cases z : p.J=0
  · rw [z,zero_pow (by decide),mul_zero,add_zero] at vd;omega
  have dj1 := p.deg_J z
  have dm := p.deg_m
  have dd := natDegree_add_le (p.g^2*f.E) (p.m*p.J^2)
  rw [natDegree_mul p.mn (pow_ne_zero 2 z),natDegree_pow] at dd
  have dj2 : (p.J.natDegree:ℤ) ≤ dj := by unfold dj; clear * - dj1; omega
  exact upper_wr vd wd dd dm dj2

theorem wr_consequence (z : p.wr=0) :
    f.H≠0 ∧ p.J≠0 ∧ f.Q^2*f.E=p.m*f.H^2 := by
  have eq : p.g*f.H=f.Q*p.J :=
    (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
  have hn : f.H≠0 := by
    intro hz
    rw [hz,mul_zero] at eq
    have jz := (mul_eq_zero.mp eq.symm).resolve_left p.nQ
    have ee := p.hj
    rw [hz,jz,zero_pow (by decide),mul_zero,add_zero] at ee
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en ee
  have jn : p.J≠0 := by intro h;rw [h,mul_zero] at eq; exact mul_ne_zero p.gn hn eq
  refine ⟨hn,jn,?_⟩
  have vv := congrArg (fun x : K[X] => x^2) eq
  rw [mul_pow,mul_pow] at vv
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero)
  linear_combination f.Q^2*p.hj+f.H^2*p.qq+Ndom*vv+(Ndom*f.Q^2*p.J^2)*CharTwo.two_eq_zero (R:=K[X])

end Panel

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthWr47
