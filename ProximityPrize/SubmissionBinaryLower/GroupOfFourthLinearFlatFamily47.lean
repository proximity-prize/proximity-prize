import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGClose47

-- Source unit FourthLinearShort47.lean
section UnitOfFourthLinearShort47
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

theorem short47 (z : K) (hz : z∈S) (N T : K[X]) (tn : T≠0)
    (nd : N.natDegree≤1480000) (td : T.natDegree≤436000)
    (hit : f.H^2∣N^2+T^2*(f.msg z)^2) : False := by
  obtain ⟨J,e⟩ := hit
  have E : N^2=T^2*(f.msg z)^2+f.H^2*J := by
    rw [←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have F : N^4=T^4*(f.msg z)^4+f.H^4*J^2 := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2]
    ring
  obtain ⟨m,me⟩ := f.fit z hz
  change f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*m at me
  let W := f.a z*N^4+f.H*f.b z*T^2*N^2+f.c z*T^4
  have dvd : f.H^3∣W := by
    refine ⟨T^4*m+f.a z*f.H*J^2+f.b z*T^2*J,?_⟩
    unfold W
    rw [F,E]
    linear_combination T^4*me
  have n : W≠0 := f.noRoot z hz N T tn
  have top := natDegree_le_of_dvd dvd n
  rw [natDegree_pow] at top
  have a : (f.a z*N^4).natDegree≤6228000 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := f.ad _ hz
    omega
  have b : (f.H*f.b z*T^2*N^2).natDegree≤6237152 := by
    have d := natDegree_mul_le (p:=f.H*f.b z*T^2) (q:=N^2)
    have h := natDegree_mul_le (p:=f.H*f.b z) (q:=T^2)
    have e := natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd _ hz))
    rw [natDegree_pow] at d h
    omega
  have c : (f.c z*T^4).natDegree≤6246300 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := f.cd _ hz
    omega
  have d : W.natDegree≤6246300 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) c)
  have := f.hd
  omega

namespace LinearJet
variable {f} (j : f.LinearJet)
theorem flat_of_many (hs : 1≤ S.card) : (j.B₀*j.B₁).derivative=0 := by
  by_contra n
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hs
  obtain ⟨T,te⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (j.B₀*j.B₁))
  let B := j.B₀+zc47 q z*j.B₁
  obtain ⟨N,ne⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (B*j.P))
  have tn : T≠0 := by intro h;rw [h,zero_pow (by decide : 2≠0)] at te;exact n te
  have td : T.natDegree≤436000 := by
    have m := ((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
        (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
    rw [te,natDegree_pow] at m
    omega
  have nd : N.natDegree≤1480000 := by
    have b : B.natDegree≤308000 := by
      exact (natDegree_add_le _ _).trans (max_le j.b0d
        (natDegree_mul_le.trans (by rw [zc47_deg,zero_add];exact j.b1d)))
    have m := ((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
    rw [ne,natDegree_pow] at m
    omega
  apply f.short47 z hz N T tn nd td
  obtain ⟨v,e⟩ := j.j2
  have g : B*j.P+(j.B₀^2*f.Y1^2+zc47 q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
      f.H^2*(B*v) := by
    rw [msg,add_pow_char _ _ 2]
    unfold B zc47
    linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
  have r := congrArg derivative g
  rw [derivative_add,ne,derivative_add,derivative_add,derivative_mul,derivative_square,
      derivative_square,zero_mul,mul_zero,zero_add,derivative_mul,derivative_square,
      derivative_mul,zc47,derivative_square,derivative_square,zero_mul,mul_zero,zero_add,mul_zero,
      add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,derivative_square,mul_zero,add_zero,
      zero_mul,zero_add,derivative_mul (f:=f.H^2),derivative_square,zero_mul,zero_add] at r
  exact ⟨_,r⟩
end LinearJet

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearShort47

-- Source unit FourthLinearFactor47.lean
section UnitOfFourthLinearFactor47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

def x (q : ℕ) (z : K) : K[X] := C (z^q)
def B (z : K) := j.B₀+zc47 q z*j.B₁
def Pz (z : K) := j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁
theorem hn (z : K) (hz : z∈S) : j.h z≠0 := by
  intro e
  apply f.an z hz
  rw [j.ea _ hz,e,zero_mul]
theorem local_eq (z : K) : f.H^3∣j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z := by
  let t := zc47 q z
  have m := mul_dvd_mul_left f.H j.j2
  rw [←pow_succ' f.H 2] at m
  have h := dvd_add (dvd_add j.j0 (dvd_mul_of_dvd_right j.j1 (t^2)))
    (dvd_mul_of_dvd_right m t)
  convert h using 1
  unfold msg Pz B t zc47
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring

theorem hdeg (r : f.Rich) (z : K) (hz : z∈S) :
    (j.h z).natDegree≤92810 := by
  let p := r.P z
  let v := j.A*p^4+f.H*j.B z*p^2+j.Pz z
  have fit : r.J z^3∣v := by
    have jh := r.jh z hz
    have jp := r.jy z hz
    let u := p+f.msg z
    have h : p=f.msg z+u := by
      unfold u
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    have dsp : r.J z^3∣j.A*u^4 := dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
    have dp : r.J z^3∣f.H*j.B z*u^2 := by
      rw [pow_succ' _ 2]
      exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
    have m := dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
    convert m using 1
    unfold v
    rw [h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    ring
  have eq : f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v := by
    rw [j.ea z hz,j.eb z hz,j.ec z hz]
    unfold v B Pz
    ring
  have n : j.h z*v≠0 := by rw [←eq];exact r.fn z hz
  have d := natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
  rw [natDegree_pow] at d
  have a : (f.a z*p^4).natDegree≤4502300 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := f.ad z hz
    have : p.natDegree≤1048575 := r.pd z hz
    omega
  have b : (f.H*f.b z*p^2).natDegree≤4502302 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd z hz))
    have : p.natDegree≤1048575 := r.pd z hz
    omega
  have c := (natDegree_add_le _ _).trans
    (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) (f.cd z hz))
  rw [eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
  have := f.hd
  have := r.jd z hz
  omega

structure Pencil where
  g : K[X]
  r₀ : K[X]
  r₁ : K[X]
  gn : g≠0
  cop : IsCoprime r₀ r₁
  e0 : j.B₀=g*r₀^2
  e1 : j.B₁=g*r₁^2
  L : K[X]
  lp : g*j.P=L^2
  hit : f.H∣g*(r₁*f.Y0+r₀*f.Y1)+L

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearFactor47

-- Source unit FourthLinearPencil47.lean
section UnitOfFourthLinearPencil47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

private theorem sq_pair {a b : K[X]} (cop : IsCoprime a b)
    (flat : (a*b).derivative=0) : ∃ v : K[X],a=v^2 := by
  apply (derivative_eq_zero_iff_sq _).mp
  rw [derivative_mul] at flat
  have d : a∣a.derivative :=
    cop.dvd_of_dvd_mul_right (show a∣a.derivative*b by
      rw [(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
      exact dvd_mul_right _ _)
  by_cases h : a.natDegree=0
  · exact derivative_of_natDegree_zero h
  by_contra n
  exact (not_lt_of_ge (natDegree_le_of_dvd d n)) (natDegree_derivative_lt h)

theorem pencil (hard : f.Hard) (sz : 1≤ S.card) : Nonempty j.Pencil := by
  have active : j.B₀≠0 ∨ j.B₁≠0 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp sz
    obtain ⟨_,_,_,h⟩ := hard
    by_contra! h0
    exact (h z hz).1 (by rw [j.eb _ hz,h0.1,h0.2,mul_zero,zero_add,mul_zero])
  obtain ⟨g,u,v,gn,cop,e,e'⟩ := Span47.split_pair active
  have flat := j.flat_of_many sz
  rw [e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
       derivative_square,zero_mul,zero_add] at flat
  have uv := (mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ gn)
  obtain ⟨r₀,e0⟩ := sq_pair cop uv
  obtain ⟨r₁,e1⟩ := sq_pair cop.symm (by rw [mul_comm];exact uv)
  rw [e0,e1] at cop
  rw [e0] at e
  rw [e1] at e'
  have cp : IsCoprime r₀ r₁ := IsCoprime.mono
      (dvd_pow_self _ (by decide : 2≠0)) (dvd_pow_self _ (by decide : 2≠0)) cop
  have gd : g.natDegree≤308000 := by
    rcases active with n|n
    · exact (natDegree_le_of_dvd ⟨_,e⟩ n).trans j.b0d
    · exact (natDegree_le_of_dvd ⟨_,e'⟩ n).trans j.b1d
  let W := g*(r₁*f.Y0+r₀*f.Y1)
  obtain ⟨w,ew⟩ := j.j2
  have E : g*j.P+W^2=f.H^2*(g*w) := by
    unfold W
    rw [mul_pow,add_pow_char _ _ 2]
    rw [e,e'] at ew
    linear_combination g*ew
  have dz : (g*j.P).derivative=0 := by
    have d := congrArg derivative E
    rw [derivative_add,derivative_square,add_zero,derivative_mul (f:=f.H^2),
        derivative_square,zero_mul,zero_add] at d
    by_contra n
    have lb := natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
    rw [natDegree_pow] at lb
    have := natDegree_derivative_le (g*j.P)
    have := natDegree_mul_le.trans (Nat.add_le_add gd j.pd)
    have := f.hd
    omega
  obtain ⟨L,hL⟩ := (derivative_eq_zero_iff_sq _).mp dz
  refine ⟨g,r₀,r₁,gn,cp,e,e',L,hL,?_⟩
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [add_pow_char _ _ 2,add_comm,←hL]
  exact ⟨_,E⟩

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearPencil47

-- Source unit FourthLinearIdentity47.lean
section UnitOfFourthLinearIdentity47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

theorem polar : j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=0 := by
  obtain ⟨u0,e0⟩ := j.j0
  obtain ⟨u1,e1⟩ := j.j1
  obtain ⟨u2,e2⟩ := j.j2
  have E : j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=
      f.H^3*(j.B₁^2*u0+j.B₀^2*u1+j.A*f.H*u2^2+j.B₀*j.B₁*u2) := by
    have d := congrArg (fun x : K[X] => x^2) e2
    change (j.P+_)^2=(f.H^2*u2)^2 at d
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2] at d
    linear_combination j.B₁^2*e0+j.B₀^2*e1+j.A*d+f.H*j.B₀*j.B₁*e2-
      (j.A*(j.B₁^2*f.Y0^4+j.B₀^2*f.Y1^4)+
        f.H*j.B₀*j.B₁*(j.B₁*f.Y0^2+j.B₀*f.Y1^2))*CharTwo.two_eq_zero (R:=K[X])
  let W := j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P
  by_contra n
  have lb := natDegree_le_of_dvd (show f.H^3∣W from ⟨_,E⟩) n
  rw [natDegree_pow] at lb
  have a := (natDegree_mul_le (p:=j.B₁^2) (q:=j.C₀))
  have b := (natDegree_mul_le (p:=j.B₀^2) (q:=j.C₁))
  have c := (natDegree_mul_le (p:=j.A) (q:=j.P^2))
  rw [natDegree_pow] at a b c
  have h := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu j.b0d)) j.b1d)) j.pd)
  have := j.ad
  have := j.b0d
  have := j.b1d
  have := j.c0d
  have := j.c1d
  have := j.pd
  have := f.hd
  have w : W.natDegree≤5200000 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))) (by omega))
  omega

namespace Pencil
variable {j} (p : j.Pencil)
def r (z : K) := p.r₀+x q z*p.r₁
theorem r2 (z : K) : j.B z=p.g*(p.r z)^2 := by
  rw [B,p.e0,p.e1,r,add_pow_char _ _ 2,zc47,x];ring
theorem br (z : K) (hz : z∈S) : f.b z=j.h z*p.g*(p.r z)^2 := by
  rw [j.eb _ hz]
  change j.h z*j.B z=_
  rw [p.r2];ring

theorem cr (z : K) :
    p.g^2*p.r₁^4*j.Pz z+p.g^2*(p.r z)^4*j.C₁+
      j.A*j.P^2+f.H*p.g^2*(p.r z)^2*p.r₁^2*j.P=0 := by
  have h := j.polar
  rw [p.e0,p.e1] at h
  unfold Pz r x zc47
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination h + (p.g^2*p.r₁^4*(C (z^q)^4*j.C₁+C (z^q)^2*f.H*j.P))*
      CharTwo.two_eq_zero (R:=K[X])
end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearIdentity47

-- Source unit FourthLinearInvar47.lean
section UnitOfFourthLinearInvar47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

def discr (a b c : K[X]) := (a*c).derivative^2+(a*b).derivative*(b*c).derivative

theorem deal (A G g U V P Q C D : K[X])
    (gn : g≠0) (cp : IsCoprime U V) (gp : g*P=Q^2)
    (e : g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0) :
    U^8∣discr A (G*g*U^2) C := by
  have pm : g*(A*G*P).derivative=P*(A*G*g).derivative := by
    have d := congrArg derivative gp
    rw [derivative_square,derivative_mul] at d
    rw [derivative_mul,derivative_mul (f:=A*G) (g:=g)]
    linear_combination A*G*d - A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
  have ec : g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2 := by
    linear_combination A*e - (A*P)^2*CharTwo.two_eq_zero (R:=K[X])
  have dc := congrArg derivative ec
  rw [derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
    zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
    derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
    zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
  have cd := (mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
  have ed : g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
      (G*g*U*V)^2*Q^2 := by
    rw [←gp]
    linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
  have dd := congrArg derivative ed
  simp only [derivative_add,derivative_mul,derivative_square,derivative_fourth,
     zero_mul,mul_zero,zero_add,add_zero] at dd
  have dd' : g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
      P^2*(A*G*g).derivative=0 := by
    simpa only [derivative_mul] using dd
  have ee : V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative := by
    linear_combination cd-(U^4*(A*D).derivative+
      U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
  apply (cp.pow_right).pow_left.dvd_of_dvd_mul_left (y:=V^8)
  refine ⟨discr A (G*g*V^2) D,?_⟩
  have norm (X₁ X₂ : K[X]) :
      discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
        X₁^4*(A*G*g).derivative*(G*g*X₂).derivative := by
    unfold discr
    rw [show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
        show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
        derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
        derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
    ring
  rw [norm,norm]
  have e2 := congrArg (fun t:K[X] => t^2) ee
  change (_ : K[X])^2=(_+_)^2 at e2
  rw [add_pow_char _ _ 2] at e2
  have p2 := congrArg (fun t:K[X] => t^2) pm
  change (_ : K[X])^2=_^2 at p2
  apply mul_left_cancel₀ (pow_ne_zero 2 gn)
  linear_combination g^2*e2 + U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
    (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearInvar47

-- Source unit FourthLinearCount47.lean
section UnitOfFourthLinearCount47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

def q0 := (j.A*f.H*p.g).derivative
theorem deal_z (z : K) (hz : z∈S) :
    (j.h z*(p.r z)^2)^4∣discr (f.a z) (f.H*f.b z) (f.c z) := by
  have cop : IsCoprime (p.r z) p.r₁ := p.cop.add_mul_right_left _
  have d := deal _ _ _ _ _ _ _ _ _ p.gn cop p.lp (p.cr z)
  have e : discr (f.a z) (f.H*f.b z) (f.c z) =
      (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z) := by
    rw [j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
    have rule (h u v : K[X]) : (h*u*(h*v)).derivative=h^2*(u*v).derivative := by
      rw [show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
        derivative_square,zero_mul,zero_add]
    rw [show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
    unfold discr
    rw [rule,rule,rule]
    ring
  rw [e,mul_pow,←pow_mul]
  exact mul_dvd_mul_left _ d

theorem plane_z (z : K) (hz : z∈S) {D : KerD45Data} (s : KerD45Syzygy D)
    (a : f.a z=D.gj 2) (b : f.H*f.b z=D.gj 1) :
    delta s∣j.h z*(p.r z)^2*p.q0*s.R := by
  let m := j.h z*s.R
  have ea := syzygy_derivative s 2
  have eb := syzygy_derivative s 1
  rw [←a,j.ea z hz,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
  rw [←b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
    (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
    derivative_mul,derivative_square,zero_mul,zero_add] at eb
  refine ⟨f.H*p.g*(p.r z)^2*((D.Pj 2).comp (X^2))+j.A*((D.Pj 1).comp (X^2)),?_⟩
  have id : j.h z*(p.r z)^2*p.q0*s.R=
      f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative) := by
    rw [q0,mul_assoc j.A f.H p.g,derivative_mul,
       derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
    change _ = _ + _
    linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
  rw [id,ea,eb]
  unfold delta
  ring

theorem k_cover {K0 u Q B D R E : K[X]} (kn : K0≠0) (n : u≠0)
    (rel : (K0*u)^2∣D*B) (low : D∣K0*u*Q*R)
    (cu : IsCoprime u Q) :
    u∣(D*E+R)*B := by
  have a : u∣D*B := (dvd_mul_left _ _).trans ((dvd_pow_self _ (by decide : 2≠0)).trans rel)
  have b : u∣R*B := by
    apply cu.dvd_of_dvd_mul_left
    have d := rel.trans (mul_dvd_mul_right low B)
    rw [sq,mul_assoc (K0*u) Q R,mul_assoc (K0*u)] at d
    rw [mul_assoc Q] at d
    exact (dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left (mul_ne_zero kn n)).mp d)
  rw [add_mul,mul_right_comm]
  exact dvd_add (dvd_mul_of_dvd_left a _) b

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearCount47

-- Source unit FourthLinearBounds47.lean
section UnitOfFourthLinearBounds47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)
theorem hdeg2 (r : f.Rich) (z : K) (hz : z∈S) (D : KerD45Data)
    (a₀ : f.a z=D.gj 2) (b₀ : f.H*f.b z=D.gj 1) (c₀ : f.c z=D.gj 0) :
    (j.h z).natDegree+3*f.H.natDegree≤ cost D+6048813 := by
  let p := r.P z
  let v := j.A*p^4+f.H*j.B z*p^2+j.Pz z
  have fit : r.J z^3∣v := by
    have jh := r.jh z hz
    have jp := r.jy z hz
    let u := p+f.msg z
    have h : p=f.msg z+u := by
      unfold u
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    have dsp : r.J z^3∣j.A*u^4 := dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
    have dp : r.J z^3∣f.H*j.B z*u^2 := by
      rw [pow_succ' _ 2]
      exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
    have m := dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
    convert m using 1
    unfold v
    rw [h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    ring
  have eq : f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v := by
    rw [j.ea z hz,j.eb z hz,j.ec z hz]
    unfold v B Pz
    ring
  have n : j.h z*v≠0 := by rw [←eq];exact r.fn z hz
  have d := natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
  rw [natDegree_pow] at d

  obtain ⟨ax,bx,cx⟩ := degABC D
  rw [←a₀] at ax
  rw [←b₀] at bx
  rw [←c₀] at cx
  have b1 := natDegree_mul_le (p:=f.a z) (q:=p^4)
  have b2 := natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
  rw [natDegree_pow] at b1 b2
  have c := (natDegree_add_le _ _).trans
    (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
  rw [eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
  have : p.natDegree≤1048575 := r.pd z hz
  have := r.jd z hz
  norm_num [wY] at c ax bx
  omega

namespace Pencil
variable {j} (p : j.Pencil)
theorem site_dvd {D : KerD45Data} (s : KerD45Syzygy D) (A : Finset I)
    (sub : A⊆nativeHighSites D) : loc A∣loc (nativeHighSites D) := by
  rw [←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact loc_factor i _ (sub hi)
theorem r_bounds (hard : f.Hard) (z : K) (hz : z∈S)
    (gr : IsCoprime (p.r z) (f.H*p.q0)) :
    2*(p.r z).natDegree≤188661 ∧ 3*(p.r z).natDegree+(j.h z).natDegree≤360412 ∧ (j.h z).natDegree≤84573 := by
  obtain ⟨_,_,rich,rt⟩ := hard
  obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩ := rt z hz
  have rn : p.r z≠0 := by intro n;apply bn;rw [p.br z hz,n,zero_pow (by decide : 2≠0),mul_zero]
  have cn := gr.of_mul_right_right
  have cp := gr.of_mul_right_left
  obtain ⟨u,eu⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 0))
  obtain ⟨v,ev⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 1))
  obtain ⟨w,ew⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 1*D.gj 0))
  obtain ⟨C0,nc,ic,deg⟩ := split_Q47 s u v w eu.symm ev.symm ew.symm
  obtain ⟨t⟩ := shift47 s
  have eq : discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2 := by
    rw [discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
  let m := loc (highPlaneSites s)^2*loc (off s)^4*C0
  have dm : (j.h z*p.r z^2)^2∣delta s*m := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [←pow_mul,show delta s*m=u^2+v*w by unfold m;rw [ic];ring,←eq]
    exact p.deal_z z hz
  have uprod : p.r z^2∣s.UP*m := k_cover (j.hn z hz) (pow_ne_zero _ rn) dm
     (p.plane_z z hz s a b) cn.pow_left
  rw [h] at cp
  have cg : IsCoprime (p.r z) (loc (highPlaneSites s)) :=
    cp.of_isCoprime_of_dvd_right (site_dvd s _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have co : IsCoprime (p.r z) (loc (off s)) :=
    cp.of_isCoprime_of_dvd_right (site_dvd s _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
  have cf : IsCoprime (p.r z) (loc (fits47 s)) :=
    cp.of_isCoprime_of_dvd_right (site_dvd s _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2⟩))
  have hit : p.r z^2∣t.L0*C0 := by
    apply ((cf.mul_right (cg.pow_right.mul_right co.pow_right)).pow_left).dvd_of_dvd_mul_left
      (y:=loc (fits47 s)*(loc (highPlaneSites s)^2*loc (off s)^4))
    convert uprod using 1
    unfold m
    rw [t.lu]
    ring
  have d := natDegree_le_of_dvd hit (mul_ne_zero t.ln nc)
  rw [natDegree_pow,natDegree_mul t.ln nc] at d
  have load := fits47_size s
  have tc := t.ld
  have hj := j.hdeg2 rich z hz D a b c
  rw [loc_deg (low D),low_card] at load deg
  unfold wY at tc
  have hh : f.H.natDegree+(D.n0+D.n1)=2097152 := by
    rw [h,loc_deg,nativeHighSites_card]
    have := D.n_sum_eq_N
    unfold N at *
    omega
  have strong := cap.2
  exact ⟨by omega,by omega,by omega⟩

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearBounds47

-- Source unit FourthLinearGood47.lean
section UnitOfFourthLinearGood47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

structure Good (z : K) : Prop where
  mem : z∈S
  cop : IsCoprime (p.r z) f.H
  rn : p.r z≠0
  rg : 2*(p.r z).natDegree≤188661
  hr : 3*(p.r z).natDegree+(j.h z).natDegree≤360412
  hw : (j.h z).natDegree≤84573
  pp : 2*(f.a z).natDegree+5670000 ≤ 3*f.H.natDegree
  bg : (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤308000
  pw : j.P.natDegree+(j.h z).natDegree≤2414298
theorem gd : p.g.natDegree≤308000 := by
  by_cases n : j.B₀=0
  · have u : p.r₀=0 := sq_eq_zero_iff.mp
         ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
    have v : j.B₁≠0 := by
      intro h
      have m := sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
      have := p.cop
      rw [u,m] at this
      exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
    exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
  exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn : p.q0≠0 := by
  intro e
  obtain ⟨T,te⟩ := (derivative_eq_zero_iff_sq _).mp e
  have d : f.H∣T^2 := by rw [←te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have div : f.H∣j.A*p.g := by
    apply (mul_dvd_mul_iff_left f.hn).mp
    rw [show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,←sq]
    exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp d) 2
  have cap := (natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
    (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
  have := f.hd
  omega

theorem pair_r (hq : q=1∨q=2) {y z : K} (h : y≠z) : IsCoprime (p.r y) (p.r z) := by
  have unit := zc47_unit hq h
  have en : IsUnit (x q y - x q z) := by
    have e : (x q y - x q z)^2=zc47 q y-zc47 q z := by
      rw [sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
      rfl
    rw [←e,sq] at unit
    exact isUnit_of_mul_isUnit_left unit
  exact Span47.coprime_labels p.cop en

theorem clean (hq : q=1∨q=2) (T : Finset K) (u : K[X]) (un : u≠0) :
    ∃ U⊆T,T.card≤ U.card+u.natDegree ∧ ∀ z∈U,IsCoprime (p.r z) u := by
  have good {z y : K} (h : z≠y) {X₀ : K[X]} (_d : X₀∣u)
      (z0 : X₀∣p.r z) (y0 : X₀∣p.r y) := (p.pair_r hq h).isUnit_of_dvd' z0 y0
  obtain ⟨U,sub,sz,e⟩ := Span47.generic_labels un p.r T good
  exact ⟨U,sub,sz,fun z hz => (e z hz).symm⟩

theorem p_count (hq:q=1∨q=2) :
    (S.filter fun z => 2414298< j.P.natDegree+(j.h z).natDegree).card≤3 := by
  let T := S.filter fun z => 2414298< j.P.natDegree+(j.h z).natDegree
  by_contra! h
  change 3< T.card at h
  obtain ⟨z,hz,maxh⟩ := Finset.exists_min_image T (fun x => (j.h x).natDegree)
    (Finset.card_pos.mp (by omega : 0< T.card))
  have n : j.P≠0 := by
    intro e
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hz
    rw [e,natDegree_zero] at v
    have w := f.ad z u
    rw [j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
    omega
  have cap (y : K) (hy : y∈T) :
      (cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤4502300-(j.h z).natDegree := by
    have u := (Finset.mem_filter.mp hy).1
    have c := f.cd y u
    have eq : cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y := by unfold cubic47 Pz;ring
    rw [eq]
    by_cases v : j.Pz y=0
    · simp [v]
    rw [show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
    have := maxh y hy
    omega
  have d := (cubic47_deg hq (by omega : 4≤ T.card) cap).2.1
  rw [natDegree_mul f.hn n] at d
  have := f.hd
  have := (Finset.mem_filter.mp hz).2
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearGood47

-- Source unit FourthLinearMany47.lean
section UnitOfFourthLinearMany47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

theorem good_many (hard : f.Hard) (hq:q=1∨q=2) (hs : 70000000≤ S.card) :
    ∃ U:Finset K,S.card≤ U.card+10000000 ∧ ∀z∈U,p.Good z := by
  obtain ⟨U,sub,sz,gr⟩ := p.clean hq S _ (mul_ne_zero f.hn p.qn)
  let B := S.filter fun z => 2414298< j.P.natDegree+(j.h z).natDegree
  refine ⟨U \ B,?_,?_⟩
  · have bc : B.card≤3 := p_count (j:=j) hq
    have gh : U.card≤(U \ B).card+B.card := Finset.card_le_card_sdiff_add_card
    have qd : p.q0.natDegree≤_ := ((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add j.ad f.hu)) p.gd))
    have cap := (natDegree_mul_le (p:=f.H) (q:=p.q0)).trans (Nat.add_le_add f.hu qd)
    omega
  intro z hz
  obtain ⟨u,v⟩ := Finset.mem_sdiff.mp hz
  have t := sub u
  obtain ⟨rg,hr,hw⟩ := p.r_bounds hard z t (gr z u)
  obtain ⟨_,_,rich,rt⟩ := hard
  obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩ := rt z t
  have rn : p.r z≠0 := by intro n;apply bn;rw [p.br z t,n,zero_pow (by decide : 2≠0),mul_zero]
  have bd := f.bd z t
  rw [p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
    natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
  have pp : 2*(f.a z).natDegree+5670000 ≤ 3*f.H.natDegree := by
    have hh : f.H.natDegree+(D.n0+D.n1)=2097152 := by
      rw [h,loc_deg,nativeHighSites_card]
      have := D.n_sum_eq_N
      unfold N at *
      omega
    rw [a]
    have := cap.2
    have := (degABC D).1
    omega
  refine ⟨t,(gr z u).of_mul_right_left,rn,rg,hr,hw,pp,bd,?_⟩
  by_contra! h
  exact v (Finset.mem_filter.mpr ⟨t,h⟩)

def xh (z : K) := j.h z * p.r z
def d (z y : K) := (p.xh z * p.xh y).derivative
def wt (z y : K) := (p.r z)^2 * (p.r y)^2 * p.d z y
def w (z y t : K) := j.h z*p.d y t
theorem dflat (z y : K) : (p.d z y).derivative=0 := derivative_twice_zero _
theorem wtflat (z y : K) : (p.wt z y).derivative=0 := by
  simp [wt,derivative_mul,p.dflat,derivative_square]
theorem dd (z y : K) : (p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
    ((j.h y).natDegree+(p.r y).natDegree) :=
  ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z : K} (hz:p.Good z) : (p.xh z).natDegree≤195286 := by
  have := hz.bg
  have := hz.hw
  have := hz.rg
  apply natDegree_mul_le.trans
  omega
theorem wtd {z y : K} (hz:p.Good z) (hy:p.Good y) : (p.wt z y).natDegree≤720824 := by
  apply natDegree_mul_le.trans
  have d := (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
  rw [natDegree_pow,natDegree_pow] at d
  have := hz.hr
  have := hy.hr
  have := p.dd z y
  omega
theorem wd (z y t:K) : (p.w z y t).natDegree≤(j.h z).natDegree+
    ((j.h y).natDegree+(p.r y).natDegree+((j.h t).natDegree+(p.r t).natDegree)) :=
  natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.dd y t))
theorem Ld {z:K} (hz:p.Good z) : p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1361150 := by
  have d := (natDegree_mul_le (p:=p.g) (q:=j.P))
  rw [p.lp,natDegree_pow] at d
  have := hz.pw
  have := hz.bg
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearMany47

-- Source unit FourthLinearTriple47.lean
section UnitOfFourthLinearTriple47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

def eTri (z y t : K) := p.w z y t+p.w y t z+p.w t z y
def fTri (z y t : K) := x q z*p.w z y t+x q y*p.w y t z+x q t*p.w t z y
def rTri (z y t : K) := (p.r z)^2*(p.r y)^2*(p.r t)^2
theorem rTriFlat (z y t : K) : (p.rTri z y t).derivative=0 := by
  simp [rTri,derivative_mul,derivative_square]
theorem pencil_relation (z y t : K) :
    p.r₀*p.eTri z y t+p.r₁*p.fTri z y t=0 := by
  have r : p.xh z*p.d y t+p.xh y*p.d t z+p.xh t*p.d z y=0 := by
    rw [d,d,d,derivative_mul,derivative_mul,derivative_mul]
    linear_combination (p.xh z*p.xh y*(p.xh t).derivative+
      p.xh y*p.xh t*(p.xh z).derivative+p.xh t*p.xh z*(p.xh y).derivative)*
      CharTwo.two_eq_zero (R:=K[X])
  unfold eTri fTri w
  unfold xh Pencil.r at r
  linear_combination r
theorem tri_b (z y t : K) : ∃B : K[X],
    p.eTri z y t=p.r₁*B ∧ p.fTri z y t=p.r₀*B := by
  obtain ⟨u,v,c⟩ := p.cop
  refine ⟨u*p.fTri z y t+v*p.eTri z y t,?_,?_⟩
  · have h := p.pencil_relation z y t
    rw [show p.r₁*(u*p.fTri z y t+v*p.eTri z y t)=
      u*(p.r₁*p.fTri z y t)+v*p.r₁*p.eTri z y t by ring,
      (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
    linear_combination -p.eTri z y t*c
  · have h := p.pencil_relation z y t
    rw [show p.r₀*(u*p.fTri z y t+v*p.eTri z y t)=
      v*(p.r₀*p.eTri z y t)+u*p.r₀*p.fTri z y t by ring,
      (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
    linear_combination -p.fTri z y t*c

theorem tri_hit (z y t : K) {B:K[X]}
    (e : p.eTri z y t=p.r₁*B) (b : p.fTri z y t=p.r₀*B) :
    f.H∣ p.g*(p.w z y t*f.msg z+p.w y t z*f.msg y+p.w t z y*f.msg t)+B*p.L := by
  convert dvd_mul_of_dvd_right p.hit B using 1
  have h : p.w z y t*f.msg z+p.w y t z*f.msg y+p.w t z y*f.msg t =
      p.eTri z y t*f.Y0+p.fTri z y t*f.Y1 := by
    unfold msg eTri fTri x
    ring
  rw [h,e,b]
  ring

theorem tri_degree (z y t : K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t) {B:K[X]}
    (e : p.eTri z y t=p.r₁*B) (b : p.fTri z y t=p.r₀*B) :
    (p.rTri z y t*(f.H*B*p.L).derivative).natDegree<2*f.H.natDegree := by
  have hd := f.hd
  by_cases n:B=0
  · rw [n,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
    omega
  let k := max (max (p.w z y t).natDegree (p.w y t z).natDegree) (p.w t z y).natDegree
  have ed : (p.eTri z y t).natDegree≤ k :=
    (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
  have xd (a:K) (W:K[X]) : (x q a*W).natDegree≤ W.natDegree := by
    apply natDegree_mul_le.trans
    rw [x,natDegree_C,zero_add]
  have fd : (p.fTri z y t).natDegree≤ k :=
    (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
      (max_le_max (xd _ _) (xd _ _))) (xd _ _))
  have rd (a:K) (ha:p.Good a) : (p.r a).natDegree+B.natDegree≤ k := by
    rw [←natDegree_mul ha.rn n,Pencil.r,add_mul,mul_assoc,←e,←b]
    exact (natDegree_add_le _ _).trans (max_le fd ((xd _ _).trans ed))
  have td := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
        (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*B*p.L)).trans
        ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (le_refl _))))))
  rw [natDegree_pow,natDegree_pow,natDegree_pow] at td
  apply lt_of_le_of_lt td
  have := p.Ld hz
  have := p.Ld hy
  have := p.Ld ht
  have := hz.hr
  have := hy.hr
  have := ht.hr
  have := p.wd z y t
  have := p.wd y t z
  have := p.wd t z y
  have dz := rd z hz
  have dy := rd y hy
  have dt := rd t ht
  unfold k at dz dy dt
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearTriple47

-- Source unit FourthLinearTriM47.lean
section UnitOfFourthLinearTriM47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

theorem hsq (V U:K[X]) (h : f.H∣V) : f.H^2∣(f.H*U*V).derivative := by
  obtain ⟨W,e⟩ := h
  rw [e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
       derivative_square,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem tri_eq (r:f.Rich) (z y t : K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t) {B:K[X]}
    (e : p.eTri z y t=p.r₁*B) (b : p.fTri z y t=p.r₀*B) :
    p.wt y t*r.M1 z+p.wt t z*r.M1 y+p.wt z y*r.M1 t+
    p.rTri z y t*(f.H*B*p.L).derivative=0 := by
  let R := p.rTri z y t
  let m := p.w z y t*f.msg z+p.w y t z*f.msg y+p.w t z y*f.msg t
  have v := hsq (f:=f) _ R (p.tri_hit z y t e b)
  have f1 : f.H*R*(p.g*m+B*p.L)=p.wt y t*(f.H*f.b z*f.msg z)+
      p.wt t z*(f.H*f.b y*f.msg y)+p.wt z y*(f.H*f.b t*f.msg t)+R*(f.H*B*p.L) := by
    rw [p.br z hz.mem,p.br y hy.mem,p.br t ht.mem]
    unfold wt R m w rTri
    ring
  change f.H^2 ∣ (f.H*R*(p.g*m+B*p.L)).derivative at v
  have rf : R.derivative=0 := p.rTriFlat _ _ _
  rw [f1,derivative_add,derivative_add,derivative_add,
      derivative_mul (f:=p.wt y t),derivative_mul (f:=p.wt t z),derivative_mul (f:=p.wt z y),
      p.wtflat,p.wtflat,p.wtflat,derivative_mul (f:=R),rf] at v
  simp only [zero_mul,zero_add] at v
  have d := dvd_add (dvd_add (dvd_mul_of_dvd_right (r.m1 z hz.mem) (p.wt y t))
     (dvd_mul_of_dvd_right (r.m1 y hy.mem) (p.wt t z)))
     (dvd_mul_of_dvd_right (r.m1 t ht.mem) (p.wt z y))
  have dd : f.H^2∣p.wt y t*r.M1 z+p.wt t z*r.M1 y+p.wt z y*r.M1 t+
       R*(f.H*B*p.L).derivative := by
    convert dvd_sub v d using 1
    rw [sub_eq_add_neg,CharTwo.neg_eq]
    linear_combination -(p.wt y t*(f.H*f.b z*f.msg z).derivative+
      p.wt t z*(f.H*f.b y*f.msg y).derivative+
      p.wt z y*(f.H*f.b t*f.msg t).derivative)*CharTwo.two_eq_zero (R:=K[X])
  by_contra n
  have d2 := natDegree_le_of_dvd dd n
  rw [natDegree_pow] at d2
  have hd := f.hd
  have step {a b c:K} (ha:p.Good a) (hb:p.Good b) (hc:p.Good c) :
      (p.wt a b*r.M1 c).natDegree<2*f.H.natDegree := by
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (p.wtd ha hb)
      (r.md1 c hc.mem))) (by omega)
  have h (u v:K[X]) (hu:u.natDegree<2*f.H.natDegree) (hv:v.natDegree<2*f.H.natDegree) :
      (u+v).natDegree<2*f.H.natDegree := lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
  exact (not_lt_of_ge d2) (h _ _ (h _ _ (h _ _ (step hy ht hz) (step ht hz hy))
      (step hz hy ht)) (p.tri_degree z y t hz hy ht e b))

theorem tri_dvd (r:f.Rich) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
    (cop : IsCoprime (p.r z) (p.wt y t)) : (p.r z)^2∣r.M1 z := by
  obtain ⟨B,e,b⟩ := p.tri_b z y t
  have eq := p.tri_eq r z y t hz hy ht e b
  rw [add_assoc,add_assoc] at eq
  apply cop.pow_left.dvd_of_dvd_mul_left
  rw [(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
       (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearTriM47

-- Source unit FourthLinearPairM47.lean
section UnitOfFourthLinearPairM47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

structure Kept (z:K) where
  good : p.Good z
  M : K[X]
  md : M.natDegree+2*(p.r z).natDegree≤3453724
  hit : f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative

theorem keep (r:f.Rich) (z : K) (hz:p.Good z) (dvd : (p.r z)^2∣r.M1 z) :
    Nonempty (p.Kept z) := by
  obtain ⟨M,eq⟩ := dvd
  refine ⟨hz,M,?_,?_⟩
  · by_cases n:M=0
    · rw [n,natDegree_zero]
      have := hz.rg
      omega
    have d := r.md1 z hz.mem
    rw [eq,natDegree_mul (pow_ne_zero _ hz.rn) n,natDegree_pow] at d
    omega
  · have e := r.m1 z hz.mem
    rw [eq,p.br z hz.mem,show f.H*(j.h z*p.g*p.r z^2)*f.msg z=
        (p.r z)^2*(f.H*p.g*j.h z*f.msg z) by ring,derivative_mul,
        derivative_square,zero_mul,zero_add,←mul_add] at e
    exact (hz.cop.symm.pow).dvd_of_dvd_mul_left e

def ofs (z y:K) := (x q z+x q y)*p.L
theorem ofs_deg (z y:K) : (p.ofs z y).natDegree≤ p.L.natDegree := by
  unfold ofs x
  apply natDegree_mul_le.trans
  rw [←map_add,natDegree_C,zero_add]
theorem ofs_hit (z y:K) :
    f.H∣ p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y := by
  convert dvd_mul_of_dvd_right p.hit (x q z+x q y) using 1
  unfold ofs Pencil.r msg x
  linear_combination p.g*(p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
    CharTwo.two_eq_zero (R:=K[X])

def pair {z y:K} (a : p.Kept z) (b : p.Kept y) :=
  p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative

theorem pair_congr {z y:K} (a:p.Kept z) (b:p.Kept y) :
    f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
      (p.xh z).derivative*j.h y*f.msg y)) := by
  have v := hsq (f:=f) _ (j.h z*j.h y) (p.ofs_hit z y)
  rw [show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
        p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
        by unfold xh;ring,derivative_add,derivative_add,
        derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
  have d := dvd_add (dvd_mul_of_dvd_right a.hit (p.xh y))
     (dvd_mul_of_dvd_right b.hit (p.xh z))
  convert dvd_sub v d using 1
  unfold pair
  linear_combination  (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])

theorem pair_solve {z y:K} (a:p.Kept z) (b:p.Kept y) :
    ∃Q:K[X],p.pair a b=f.H*Q ∧
      f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z := by
  have e := p.pair_congr a b
  obtain ⟨Q,eq⟩ := (dvd_add_left (dvd_mul_right f.H _)).mp
    ((dvd_pow_self _ (by decide : 2≠0)).trans e)
  rw [eq,←mul_add,sq] at e
  have d := (mul_dvd_mul_iff_left f.hn).mp e
  refine ⟨Q,eq,?_⟩
  convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
     (dvd_mul_of_dvd_right (p.ofs_hit z y) ((p.xh z).derivative*j.h y)) using 1
  rw [Pencil.d,derivative_mul]
  have h : p.xh z=j.h z*p.r z := rfl
  have h2 : p.xh y=j.h y*p.r y := rfl
  unfold xh
  linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
     CharTwo.two_eq_zero (R:=K[X])

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearPairM47

-- Source unit FourthLinearPairKill47.lean
section UnitOfFourthLinearPairKill47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

theorem pair_kill {z y:K} (a:p.Kept z) (b:p.Kept y) (same:(p.r z).natDegree=(p.r y).natDegree) :
    p.d z y=0 := by
  by_contra ng
  obtain ⟨Q,eq,hit⟩ := p.pair_solve a b
  let V := p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
  let W := p.g*p.d z y
  have hd := f.hd
  have hw := a.good.hw
  have kw := b.good.hw
  have bg := a.good.bg
  have rg := a.good.rg
  have ld := p.Ld a.good
  have od := p.ofs_deg z y
  have wd : W.natDegree≤436000 := by
    apply (natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))).trans
    omega
  have vd : V.natDegree≤1480000 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · by_cases n:Q=0
      · simp [n]
      have h := (natDegree_add_le _ _).trans (max_le_max
        ((natDegree_add_le _ _).trans (max_le_max
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h y) (q:=p.r y)) (le_refl a.M.natDegree)))
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z) (q:=p.r z)) (le_refl b.M.natDegree)))))
        ((natDegree_derivative_le (f.H*j.h z*j.h y*p.ofs z y)).trans ((Nat.sub_le _ _).trans
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
           (Nat.add_le_add natDegree_mul_le (le_refl _))) od)))))
      change (p.pair a b).natDegree≤_ at h
      rw [eq,natDegree_mul f.hn n] at h
      have := a.md
      have := b.md
      apply natDegree_mul_le.trans
      omega
    · apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add ((natDegree_derivative_le (p.xh z)).trans
          ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=j.h z) (q:=p.r z)))) (le_refl _))) od)).trans
      omega
  have dv := pow_dvd_pow_of_dvd hit 2
  rw [add_pow_char _ _ 2,mul_pow W] at dv
  exact f.short47 z a.good.mem V W (mul_ne_zero p.gn ng) vd wd dv

theorem select_generic (hq:q=1∨q=2) (U:Finset K) :
    ∃V⊆U,U.card≤ V.card+1 ∧ ∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree := by
  rcases U.eq_empty_or_nonempty with h|h
  · exact ⟨U,Finset.Subset.rfl,by omega,by simp [h]⟩
  obtain ⟨v,hv,m⟩ := Finset.exists_min_image U (fun z => (p.r z).natDegree) h
  refine ⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
  · rw [Finset.card_erase_of_mem hv];omega
  have cap (z:K) (hz:z∈U.erase v) (y:K) : (p.r y).natDegree≤(p.r z).natDegree := by
    obtain ⟨n,w⟩ := Finset.mem_erase.mp hz
    have unit : IsUnit (x q z - x q v) := by
      have e : (x q z - x q v)^2=zc47 q z-zc47 q v := by
        rw [sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
        rfl
      have u := zc47_unit hq n
      rw [←e,sq] at u
      exact isUnit_of_mul_isUnit_left u
    have d : p.r₁.natDegree≤(p.r z).natDegree := by
      have h1 : p.r z-p.r v=(x q z-x q v)*p.r₁ := by unfold Pencil.r;ring
      by_cases fn:p.r₁=0
      · simp [fn]
      have eq := natDegree_sub_le (p.r z) (p.r v)
      rw [h1,natDegree_mul unit.ne_zero fn] at eq
      have := m z w
      omega
    rw [show p.r y=p.r z+(x q y-x q z)*p.r₁ by unfold Pencil.r;ring]
    apply (natDegree_add_le _ _).trans
    apply max_le (le_refl _)
    apply natDegree_mul_le.trans
    rwa [x,x,←map_sub,natDegree_C,zero_add]
  exact fun z hz y hy => le_antisymm (cap y hy z) (cap z hz y)

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearPairKill47

-- Source unit FourthLinearFlatFamily47.lean
section UnitOfFourthLinearFlatFamily47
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

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

structure FlatFamily where
  U : Finset K
  size : 50000000≤ U.card
  loss : S.card≤ U.card+20000000
  good : ∀z∈U,p.Good z
  same : ∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
  flat : ∀z∈U,∀y∈U,p.d z y=0

theorem flatFamily (hard:f.Hard) (hq:q=1∨q=2) (sz:70000000≤ S.card) :
    Nonempty p.FlatFamily := by
  obtain ⟨U,szU,good⟩ := p.good_many hard hq sz
  obtain ⟨V,sub,szV,same⟩ := p.select_generic hq U
  have g : ∀ z∈V,p.Good z := fun z hz => good z (sub hz)
  by_cases flat : ∀z∈V,∀y∈V,p.d z y=0
  · exact ⟨V,by omega,by omega,g,same,flat⟩
  push Not at flat
  obtain ⟨y,hy,t,ht,n⟩ := flat
  have e : p.wt y t≠0 := mul_ne_zero (mul_ne_zero
     (pow_ne_zero _ (g _ hy).rn) (pow_ne_zero _ (g _ ht).rn)) n
  obtain ⟨W,sub',szW,cp⟩ := p.clean hq V _ e
  have := p.wtd (g _ hy) (g _ ht)
  refine ⟨W,by omega,by omega,fun z hz => g z (sub' hz),
    fun z hz w hw => same z (sub' hz) w (sub' hw),?_⟩
  obtain ⟨_,_,rich,_⟩ := hard
  have kept (z:K) (hz:z∈W) : Nonempty (p.Kept z) :=
    p.keep rich z (g _ (sub' hz)) (p.tri_dvd rich z y t (g _ (sub' hz)) (g _ hy) (g _ ht) (cp _ hz))
  intro z hz w hw
  obtain ⟨a⟩ := kept z hz
  obtain ⟨b⟩ := kept w hw
  exact p.pair_kill a b (same _ (sub' hz) _ (sub' hw))

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearFlatFamily47
