import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearFlatFamily47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftRatio47

-- Source unit FourthLinearReduced47.lean
section UnitOfFourthLinearReduced47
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

open Twin
structure Reduced where
  t : K[X]
  V : K[X]
  tn : t≠0
  cop : IsCoprime t V
  gv : p.g*V=p.L*t
  tp : t^2*j.P=p.g*V^2
  at4 : t^4∣j.A

theorem reduced : Nonempty p.Reduced := by
  obtain ⟨u,t,V,un,cop,hg,hl⟩ := Span47.split_pair (B:=p.L) (Or.inl p.gn)
  have tn : t≠0 := right_ne_zero_of_mul (hg ▸ p.gn : u*t≠0)
  have gv : p.g*V=p.L*t := by rw [hg,hl];ring
  have tp : t^2*j.P=p.g*V^2 := by
    apply mul_left_cancel₀ p.gn
    rw [show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring, p.lp,←mul_pow,←gv,mul_pow]
    ring
  refine ⟨t,V,tn,cop,gv,tp,?_⟩
  apply (show IsCoprime (t^4) (V^4) from cop.pow).dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
  have h := j.polar
  rw [p.e0,p.e1] at h
  refine ⟨-(p.r₁^4*j.C₀+p.r₀^4*j.C₁+f.H*p.r₀^2*p.r₁^2*j.P),?_⟩
  have e := congrArg (fun x:K[X] => x^2) tp
  change (t^2*j.P)^2=(p.g*V^2)^2 at e
  linear_combination t^4*h-j.A*e

theorem core_factor {F:Type*} [Field F] {a b:F[X]} (x : b∣a) (y : b∣a.derivative) :
    b∣core47 a := EuclideanDomain.dvd_gcd x y
theorem core_dvd {F:Type*} [Field F] (a:F[X]) : core47 a∣a :=
    EuclideanDomain.gcd_dvd_left _ _
def pi (z:K) := core47 (f.a z)
theorem pi_degree (wide:f.Wider) {z:K} (hz:p.Good z) : (pi (f:=f) z).natDegree≤35000 := by
  have := deggcd47 _ (f.an z hz.mem)
  have := wide z hz.mem
  have := f.ad z hz.mem
  unfold pi
  omega

namespace Reduced
variable {p} (v:p.Reduced)
def u (z y:K) := (x q z + x q y)*v.V
theorem gu (z y:K) : p.g*v.u z y=v.t*p.ofs z y := by
  unfold u ofs
  rw [mul_left_comm,v.gv]
  ring
theorem td (wide:f.Wider) {z:K} (hz:p.Good z) : v.t.natDegree≤8750 := by
  have a : v.t^4∣f.a z := by rw [j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  have b : v.t^4∣(f.a z).derivative := by
    obtain ⟨q0,eq⟩ := a
    rw [eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have n : pi (f:=f) z≠0 := by
    intro h
    have d : pi (f:=f) z∣f.a z := core_dvd _
    rw [h] at d
    exact f.an z hz.mem (zero_dvd_iff.mp d)
  have d := (natDegree_le_of_dvd (core_factor a b) n).trans
    (p.pi_degree wide hz)
  rw [natDegree_pow] at d
  omega

theorem pair_p (z y:K) :
    p.g^2*p.r y^4*j.Pz z+p.g^2*p.r z^4*j.Pz y+
      j.A*j.P^2*(x q z+x q y)^4+
      f.H*p.g^2*p.r z^2*p.r y^2*j.P*(x q z+x q y)^2=0 := by
  have h := p.cr z
  have e : j.Pz y=j.Pz z+(x q z+x q y)^2*f.H*j.P+(x q z+x q y)^4*j.C₁ := by
    unfold Pz x zc47
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    linear_combination -(C (z^q)^2*f.H*j.P+C (z^q)^4*j.C₁)*CharTwo.two_eq_zero (R:=K[X])
  have d : p.r y=p.r z+(x q z+x q y)*p.r₁ := by
    unfold Pencil.r
    linear_combination -(x q z*p.r₁)*CharTwo.two_eq_zero (R:=K[X])
  rw [e,d,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,
      add_pow_char (p.r z) _ 2]
  linear_combination (x q z+x q y)^4*h+
    p.g^2*p.r z^4*(j.Pz z+f.H*j.P*(x q z+x q y)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem pol (z y:K) :
    p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
      j.A*(v.u z y)^4+f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 p.gn)
  have e := congrArg (fun x:K[X] => x^2) v.tp
  change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
  unfold u
  linear_combination v.t^4 * pair_p (p:=p) z y - j.A*(x q z+x q y)^4*e -
    f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearReduced47

-- Source unit FourthLinearEta47.lean
section UnitOfFourthLinearEta47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

def eta (z y:K) := v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y

theorem eta2 (z y:K) : f.H^2∣p.g*v.eta z y^2 := by
  have e : p.r y*f.msg z+p.r z*f.msg y =
     (x q z+x q y)*(p.r₁*f.Y0+p.r₀*f.Y1) := by
    unfold Pencil.r msg x
    linear_combination (p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
       CharTwo.two_eq_zero (R:=K[X])
  convert dvd_mul_of_dvd_right j.j2 (v.t^2*(x q z+x q y)^2) using 1
  rw [eta,e,add_pow_char _ _ 2,mul_pow,mul_pow,add_pow_char (p.r₁*f.Y0) _ 2,p.e0,p.e1,u]
  linear_combination -(x q z+x q y)^2*v.tp

theorem eta3 (z y:K) : f.H^3∣j.A*v.eta z y^4 := by
  have u := j.local_eq z
  have w := j.local_eq y
  rw [p.r2] at u w
  have a := dvd_add (dvd_mul_of_dvd_right u (p.r y^4*v.t^4))
      (dvd_mul_of_dvd_right w (p.r z^4*v.t^4))
  have b := mul_dvd_mul_left f.H (v.eta2 z y)
  rw [←pow_succ' _ 2] at b
  convert dvd_sub (dvd_add a (dvd_mul_of_dvd_right b (p.r z^2*p.r y^2*v.t^2)))
      (show f.H^3∣0 from dvd_zero _) using 1
  rw [sub_zero,eta,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,
      add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2,mul_pow (v.t) _ 2,
      add_pow_char _ _ 2]
  linear_combination -v.pol z y+j.A*(v.u z y)^4*CharTwo.two_eq_zero (R:=K[X])-
    f.H*p.g*p.r z^2*p.r y^2*v.t^4*((p.r y*f.msg z)^2+(p.r z*f.msg y)^2)*
    CharTwo.two_eq_zero (R:=K[X])


end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearEta47

-- Source unit FourthLinearContact47.lean
section UnitOfFourthLinearContact47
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

def form (z:K) (P Q:K[X]) :=
  j.A*P^4+f.H*p.g*(p.r z)^2*P^2*Q^2+j.Pz z*Q^4
def con (w:f.Rich) (z:K) (P Q:K[X]) :=
  Q^6*w.M0 z+Q^4*w.M1 z*P^2+Q^2*w.M2 z*P^4+(j.h z*Q*P*p.form z P Q).derivative
theorem con_mul (w:f.Rich) (z:K) (P Q l:K[X]) :
    p.con w z (l*P) (l*Q)=l^6*p.con w z P Q := by
  have e : (l^6).derivative=0 := by rw [show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
  rw [con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
    show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
    derivative_mul (f:=l^6),e,zero_mul,zero_add]
  ring

theorem con_hit (w:f.Rich) (z:K) (hz:z∈S) (P Q:K[X])
    (hit : f.H∣P+Q*f.msg z) : f.H^4∣p.con w z P Q := by
  let a := Q*f.a z
  let b := Q^3*(f.H*f.b z)
  let c := Q^5*f.c z
  have e : a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c =
      Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2) := by
    unfold a b c msg
    ring
  have f1 : f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c := by
    rw [e];exact dvd_mul_of_dvd_right (f.fit z hz) _
  have mid : f.H∣b := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have small : f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative := by
    rw [show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
       derivative_fourth,zero_mul,zero_add,←mul_add]
    exact dvd_mul_of_dvd_right (w.m1 z hz) _
  have big : f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
      ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative := by
    have d : (Q^6).derivative=0 := by rw [show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
    rw [show (a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)=
      Q^6*((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z)
      by unfold a b c;ring,derivative_mul (f:=Q^6),d,zero_mul,zero_add]
    convert dvd_mul_of_dvd_right (w.m0 z hz) (Q^6) using 1
    ring
  have h := (lift47 (x:=f.H) (Yp:=P) (y:=Q*f.msg z) (a:=a) (b:=b) (c:=c) (p0:=Q^6*w.M0 z) (p1:=Q^4*w.M1 z) (p2:=Q^2*w.M2 z) (by rw [sub_eq_add_neg,CharTwo.neg_eq];exact hit)
    f1 mid small big).2.2
  rw [con,show j.h z*Q*P*p.form z P Q=(a*P^4+b*P^2+c)*P by
    unfold a b c form
    rw [j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec z hz]
    ring]
  exact h

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

theorem form_pull (z y:K) (P Q:K[X]) :
    p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)=(p.r y)^4*v.t^4*p.form z P Q := by
  unfold form
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination Q^4*v.pol z y-
    (p.r y)^4*v.t^4*j.Pz z*Q^4*CharTwo.two_eq_zero (R:=K[X])

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearContact47

-- Source unit FourthLinearCG47.lean
section UnitOfFourthLinearCG47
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

def cG (w:f.Rich) (z y:K) :=
  (j.h z)^2*(p.r z)^4*w.M1 y+p.xh z*p.xh y*(p.r y)^2*w.M1 z+
  (j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative

theorem cg_div (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) : f.H^2∣p.cG w z y := by
  let m := (j.h z)^2*(p.r z)^4
  let n := p.xh z*p.xh y*(p.r y)^2
  let u := (j.h z)^2*(p.r z)^2*(p.r y)^2
  have mf : m.derivative=0 := by simp [m,derivative_mul,derivative_square,derivative_fourth]
  have nf : n.derivative=0 := by
    unfold n
    rw [derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,derivative_square]
    ring
  have uf : u.derivative=0 := by simp [u,derivative_mul,derivative_square]
  have v := hsq (f:=f) _ (u*j.h y*p.r z) (p.ofs_hit z y)
  have e : f.H*(u*j.h y*p.r z)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
      m*(f.H*f.b y*f.msg y)+n*(f.H*f.b z*f.msg z)+u*(f.H*j.h y*p.r z*p.ofs z y) := by
    rw [p.br z hz.mem,p.br y hy.mem]
    unfold m n u xh
    ring
  rw [e,derivative_add,derivative_add,derivative_mul (f:=m),derivative_mul (f:=n),
    derivative_mul (f:=u),mf,nf,uf] at v
  simp only [zero_mul,zero_add] at v
  change f.H^2∣m*w.M1 y+n*w.M1 z+u*(f.H*j.h y*p.r z*p.ofs z y).derivative
  convert dvd_sub v (dvd_add (dvd_mul_of_dvd_right (w.m1 y hy.mem) m)
      (dvd_mul_of_dvd_right (w.m1 z hz.mem) n)) using 1
  linear_combination (m*w.M1 y+n*w.M1 z)*CharTwo.two_eq_zero (R:=K[X])

theorem cg_eq (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) : p.cG w z y=0 := by
  by_contra n
  have d := natDegree_le_of_dvd (p.cg_div w z y hz hy flat) n
  rw [natDegree_pow] at d
  have rd (a:K) (ha:p.Good a) : (p.r a).natDegree≤94330 := by have := ha.rg;omega
  have md : ((j.h z)^2*(p.r z)^4*w.M1 y).natDegree≤4001000 := by
    apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (w.md1 y hy.mem))).trans
    rw [natDegree_pow,natDegree_pow]
    have := hz.hw
    have := rd z hz
    omega
  have nd : (p.xh z*p.xh y*(p.r y)^2*w.M1 z).natDegree≤4034000 := by
    apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
       (natDegree_mul_le.trans (Nat.add_le_add (p.xhd hz) (p.xhd hy))) (le_refl _)))
       (w.md1 z hz.mem))).trans
    rw [natDegree_pow]
    have := rd y hy
    omega
  have gd : (f.H*j.h y*p.r z*p.ofs z y).natDegree≤3543000 := by
    apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu hy.hw))
       (le_refl _))) (p.ofs_deg z y))).trans
    have := p.Ld hz
    omega
  have ud : ((j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree≤4100000 := by
    apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans gd)))).trans
    rw [natDegree_pow,natDegree_pow,natDegree_pow]
    have := hz.hw
    have := rd z hz
    have := rd y hy
    omega
  have x : (p.cG w z y).natDegree≤4100000 :=
    (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max md nd)) ud)
  have := f.hd
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearCG47

-- Source unit FourthLinearConst47.lean
section UnitOfFourthLinearConst47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

def pc (z y:K) := j.h y*p.r z*v.t*v.u z y
def cE (w:f.Rich) (z y:K) :=
  p.xh z^2*v.t^2*w.M2 y+p.xh z*p.xh y*v.t^2*w.M2 z+
    j.h z^2*(v.pc z y*j.A).derivative
def cD (w:f.Rich) (z y:K) := v.t^4*p.r y^4*v.cE w z y
def cA (w:f.Rich) (z y:K) :=
  j.h z^2*p.r z^6*v.t^6*w.M0 y+p.xh z*p.xh y*p.r y^4*v.t^6*w.M0 z+
  j.h z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
  j.h z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
  j.h z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative

theorem sixth (x:K[X]) : (x^6).derivative=0 := by
  rw [show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
theorem flatA (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) : (v.cA w z y).derivative=0 := by
  change (p.xh z*p.xh y).derivative=0 at flat
  simp only [cA,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
    derivative_fourth,sixth,w.flat0 y hy.mem,w.flat0 z hz.mem,w.flat1 y hy.mem,
    w.flat2 y hy.mem,zero_mul,mul_zero,zero_add,add_zero]
  rw [derivative_mul] at flat
  rw [flat]
  linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem flatE (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) : (v.cE w z y).derivative=0 := by
  change (p.xh z*p.xh y).derivative=0 at flat
  simp only [cE,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
    w.flat2 y hy.mem,w.flat2 z hz.mem,zero_mul,mul_zero,zero_add,add_zero]
  rw [derivative_mul] at flat
  rw [flat]
  linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])

theorem derivative_pull (z y:K) (flat:p.d z y=0) (P Q:K[X]) :
    j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
      p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
    p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
      j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative := by
  let m := p.xh z*p.xh y*p.r y^4*v.t^6
  let n := j.h z^2*p.r y^4*v.t^4*Q^2
  have mf : m.derivative=0 := by
    rw [show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
      derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,
      derivative_fourth,sixth]
    ring
  have nf : n.derivative=0 := by simp [n,derivative_mul,derivative_fourth,derivative_square]
  rw [v.form_pull]
  let Z0 := j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
  have e : j.h z^2*Z0 = m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q) := by
    unfold Z0 m n pc xh
    ring
  have d := congrArg derivative e
  rw [derivative_mul (f:=j.h z^2),derivative_square,derivative_add,derivative_mul (f:=m),
     derivative_mul (f:=n),mf,nf,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
  exact d

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearConst47

-- Source unit FourthLinearPull47.lean
section UnitOfFourthLinearPull47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

theorem pc_pull (z y:K) (P Q:K[X]) :
    (v.pc z y*p.form z P Q).derivative =
      (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
      (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4 := by
  have b : v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
      (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y) := by
    unfold pc
    linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
  have flat : (p.r z^2*P^2*Q^2*v.t^2).derivative=0 := by
    simp [derivative_mul,derivative_square]
  rw [form,mul_add,mul_add,b,←mul_assoc (v.pc z y) j.A,
      ←mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
      derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
      derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),flat,derivative_fourth,derivative_fourth]
  ring

theorem pull (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) (P Q:K[X]) :
  j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
    p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q =
    v.cA w z y*Q^6+v.cD w z y*P^4*Q^2 := by
  have d := v.derivative_pull z y flat P Q
  rw [v.pc_pull] at d
  have e := p.cg_eq w z y hz hy flat
  unfold cG at e
  unfold con cA cD cE
  rw [show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw [xh,mul_pow]]
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
      add_pow_char (p.r y*v.t*P) _ 2]
  linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
    p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
    CharTwo.two_eq_zero (R:=K[X])
theorem eta_half (z y:K) (hz:p.Good z) {a:K[X]} 
    (eq : pi (f:=f) z=a^2) : f.H∣a*v.eta z y := by
  have b : f.H^2∣f.a z*(v.eta z y^2)^2 := by
    rw [j.ea _ hz.mem,mul_assoc,←pow_mul]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 2≤3)).trans (v.eta3 z y)) _
  have c := core47_square eq.symm b
  apply (f.hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [mul_pow]
  exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) dvd_rfl)

theorem pull_hit (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
    (flat:p.d z y=0) :
    f.H^4∣(pi (f:=f) z)^4*(v.cA w z y+v.cD w z y*(f.msg z)^4) := by
  obtain ⟨a,eq⟩ := (derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))
  let P := p.r y*v.t*f.msg z+v.u z y
  let Q := p.r z*v.t
  have h : f.H∣a*P+(a*Q)*f.msg y := by
    convert v.eta_half z y hz eq using 1
    unfold P Q eta
    ring
  have h1 := p.con_hit w y hy.mem (a*P) (a*Q) h
  rw [p.con_mul] at h1
  have h2' : f.H^4∣p.con w z (f.msg z) 1 :=
    p.con_hit w z hz.mem _ _ (by rw [one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
  have e := v.pull w z y hz hy flat (f.msg z) 1
  simp only [one_pow,mul_one] at e
  rw [←e,mul_add]
  apply dvd_add
  · rw [mul_left_comm]
    apply dvd_mul_of_dvd_right
    rw [pi,eq,←pow_mul]
    exact h1.trans (mul_dvd_mul (pow_dvd_pow a (by decide : 6≤2*4)) dvd_rfl)
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2' _) _

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearPull47

-- Source unit FourthLinearOffset47.lean
section UnitOfFourthLinearOffset47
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

def hcap (z:K) := min 84573 (360412-3*(p.r z).natDegree)
theorem cap1 (z:K) : p.hcap z≤84573 := min_le_left _ _
theorem cap2 {z:K} (hz:p.Good z) : p.hcap z+3*(p.r z).natDegree≤360412 := by
  have := hz.hr
  unfold hcap
  omega
theorem cap {z:K} (hz:p.Good z) : (j.h z).natDegree≤ p.hcap z :=
  le_min hz.hw (Nat.le_sub_of_add_le (by have := hz.hr;omega))
theorem cap_y {z y:K} (hy:p.Good y) (same:(p.r z).natDegree=(p.r y).natDegree) :
    (j.h y).natDegree≤ p.hcap z := by
  unfold hcap
  rw [same]
  exact p.cap hy

theorem a_upper {z:K} (hz:p.Good z) :
    j.A.natDegree+(j.h z).natDegree≤308000 := by
  have e := f.ad z hz.mem
  rw [j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an,add_comm] at e
  exact e
theorem a_lower (wide:f.Wider) {z:K} (hz:p.Good z) :
    273000≤ j.A.natDegree+(j.h z).natDegree := by
  have d := Twin.deggcd47 _ (f.an z hz.mem)
  rw [j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  have e := wide z hz.mem
  rw [j.ea _ hz.mem] at e
  omega
theorem c_upper {z:K} (hz:p.Good z) :
    (j.Pz z).natDegree+(j.h z).natDegree≤4502300 := by
  by_cases n:j.Pz z=0
  · rw [n,natDegree_zero]
    have := hz.hw
    omega
  have e := f.cd z hz.mem
  rw [show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
      natDegree_mul (j.hn z hz.mem) n,add_comm] at e
  exact e
theorem rr (z:K) (hz:p.Good z) : (p.r z).natDegree≤94330 := by have := hz.rg; omega

open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem ud (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) :
    (v.u z y).natDegree≤ v.t.natDegree+(p.r z).natDegree+1066076 := by
  by_cases n:v.u z y=0
  · rw [n,natDegree_zero];omega
  have d : j.A*(v.u z y)^4 =
      p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
      f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2 := by
    have e := v.pol z y
    rw [add_right_comm] at e
    exact (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  have a := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
     (p:=p.r y^4) (q:=v.t^4)) (le_refl (j.Pz z).natDegree))
  have b := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
     (p:=p.r z^4) (q:=v.t^4)) (le_refl (j.Pz y).natDegree))
  have c := natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=p.g))
          (le_refl (p.r z^2).natDegree))) (le_refl (p.r y^2).natDegree)))
          (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^2).natDegree))
  have g := (natDegree_add_le _ _).trans
    (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)
  rw [←d,natDegree_mul j.an (pow_ne_zero _ n)] at g
  simp only [natDegree_pow] at g
  have := p.a_lower wide hz
  have := p.a_lower wide hy
  have := p.c_upper hz
  have := p.c_upper hy
  have := f.hu
  have := hz.bg
  omega

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearOffset47

-- Source unit FourthLinearCDeg47.lean
section UnitOfFourthLinearCDeg47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

theorem pcd (z y:K) : (v.pc z y).natDegree≤(j.h y).natDegree+(p.r z).natDegree+
      v.t.natDegree+(v.u z y).natDegree :=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
theorem degC (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) :
    (v.cA w z y).natDegree≤5626378+p.hcap z+(j.h z).natDegree+
      6*(p.r z).natDegree+6*v.t.natDegree := by
  have a := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
  have b := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.xh z) (q:=p.xh y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
  have c := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
  have d := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
  have e := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
  have w0 := ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))

  have := (natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
  have := p.c_upper hz
  have := w.md0 z hz.mem
  have := w.md0 y hy.mem
  have := w.md1 y hy.mem

  have := v.ud wide hz hy same
  have := p.cap hz
  have := p.cap_y hy same
  have : (p.xh z).natDegree≤(j.h z).natDegree+(p.r z).natDegree := natDegree_mul_le
  have : (p.xh y).natDegree≤(j.h y).natDegree+(p.r y).natDegree := natDegree_mul_le
  have := v.pcd z y
  have := w.md2 y hy.mem
  simp only [natDegree_pow] at w0
  apply w0.trans
  omega

theorem degE (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) :
    (v.cE w z y).natDegree≤1374076+p.hcap z+(j.h z).natDegree+
      2*(p.r z).natDegree+2*v.t.natDegree := by
  have a := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.xh z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
  have b := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.xh z) (q:=p.xh y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
  have c := (natDegree_mul_le.trans (Nat.add_le_add (le_refl (j.h z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
  have w0 := ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))

  have := (natDegree_mul_le (p:=v.pc z y) (q:=j.A))
  have := p.a_upper hz
  have := w.md2 z hz.mem

  have := v.ud wide hz hy same
  have := p.cap hz
  have := p.cap_y hy same
  have : (p.xh z).natDegree≤(j.h z).natDegree+(p.r z).natDegree := natDegree_mul_le
  have : (p.xh y).natDegree≤(j.h y).natDegree+(p.r y).natDegree := natDegree_mul_le
  have := v.pcd z y
  have := w.md2 y hy.mem
  simp only [natDegree_pow] at w0
  apply w0.trans
  omega

theorem degD (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) :
    (v.cD w z y).natDegree≤1374076+p.hcap z+(j.h z).natDegree+
      6*(p.r z).natDegree+6*v.t.natDegree := by
  apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (v.degE w wide hz hy same))).trans
  rw [natDegree_pow,natDegree_pow]
  omega

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearCDeg47

-- Source unit FourthLinearCDiv47.lean
section UnitOfFourthLinearCDiv47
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

def regular (z:K) := p.r z∣j.h z*(p.r z).derivative
theorem regular_of (z y:K) (flat:p.d z y=0) (cop:IsCoprime (p.r z) (p.xh y)) :
    p.regular z := by
  have e : p.r z∣p.xh z := dvd_mul_left _ _
  have g : p.r z∣(p.xh z).derivative := by
    apply cop.dvd_of_dvd_mul_right
    rw [d,derivative_mul] at flat
    rw [(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
    exact dvd_mul_of_dvd_left e _
  rw [xh,derivative_mul] at g
  exact (dvd_add_right (dvd_mul_left _ _)).mp g

namespace Reduced
variable {p} (v:p.Reduced)
theorem pc_div {z:K} (reg:p.regular z) (y:K) (U:K[X]) :
    p.r z ∣ j.h z^2*(v.pc z y*U).derivative := by
  let V := j.h y*v.t*v.u z y*U
  have e : v.pc z y*U=p.r z*V := by unfold pc V;ring
  rw [e,derivative_mul,mul_add,sq,mul_assoc (j.h z),←mul_assoc (j.h z) (p.r z).derivative]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
     (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem e_div (w:f.Rich) {z:K} (reg:p.regular z) (y:K) :
    p.r z∣v.cE w z y := by
  have e : p.r z∣p.xh z := dvd_mul_left _ _
  exact dvd_add
    (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (e.trans (dvd_pow_self _ (by decide : 2≠0))) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
    (v.pc_div reg y _)

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearCDiv47

-- Source unit FourthLinearRatio47.lean
section UnitOfFourthLinearRatio47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

structure Ratio (w:f.Rich) (z y:K) where
  hz : p.Good z
  hy : p.Good y
  same : (p.r z).natDegree=(p.r y).natDegree
  c : K[X]
  d : K[X]
  c2 : v.cA w z y=c^2
  d2 : v.cD w z y=d^2
  hit : f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
  sd : (p.r y)^2∣d

theorem ratio (w:f.Rich) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) :
    Nonempty (v.Ratio w z y) := by
  obtain ⟨c,ce⟩ := (derivative_eq_zero_iff_sq _).mp (v.flatA w z y hz hy flat)
  obtain ⟨e,ee⟩ := (derivative_eq_zero_iff_sq _).mp (v.flatE w z y hz hy flat)
  let d := p.r y^2*(v.t^2*e)
  have de : v.cD w z y=d^2 := by rw [cD,ee];unfold d;ring
  refine ⟨hz,hy,same,c,d,ce,de,?_,dvd_mul_right _ _⟩
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  have h := v.pull_hit w z y hz hy flat
  rw [ce,de,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
      ←mul_pow,←add_pow_char c (d*(f.msg z)^2) 2] at h
  rw [←pow_mul,mul_pow,←pow_mul]
  exact h

namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a : v.Ratio w z y)
theorem dc (wide:f.Wider) :
    2*a.c.natDegree≤5626378+p.hcap z+(j.h z).natDegree+
      6*(p.r z).natDegree+6*v.t.natDegree := by
  have b := v.degC w wide a.hz a.hy a.same
  rw [a.c2,natDegree_pow] at b
  exact b
theorem dd (wide:f.Wider) :
    2*a.d.natDegree≤1374076+p.hcap z+(j.h z).natDegree+
      6*(p.r z).natDegree+6*v.t.natDegree := by
  have b := v.degD w wide a.hz a.hy a.same
  rw [a.d2,natDegree_pow] at b
  exact b
theorem dsmall (wide:f.Wider) : a.d.natDegree≤1100000 := by
  have := a.dd wide
  have := p.cap1 z
  have := a.hz.hw
  have := a.hz.rg
  have := v.td wide a.hz
  omega
theorem dn (en:v.cE w z y≠0) : a.d≠0 := by
  intro n
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
    (by rw [show v.t^4*p.r y^4*v.cE w z y=v.cD w z y from rfl,a.d2,n,zero_pow (by decide : 2≠0)])
theorem cross_dvd {x:K} (b:v.Ratio w z x) :
    f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d) := by
  convert dvd_sub (dvd_mul_of_dvd_left a.hit b.d) (dvd_mul_of_dvd_left b.hit a.d) using 1
  linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])

end Ratio

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearRatio47

-- Source unit FourthLinearCross47.lean
section UnitOfFourthLinearCross47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a : v.Ratio w z y)


private theorem charge49 {s u : K[X]} (dvd : f.H^2 ∣ s^11*u) :
    f.H^2 ∣ s^2*u := by
  obtain ⟨g,d,t,_,cp,eH,es⟩ := Span47.split_pair (B:=s) (Or.inl f.hn)
  have gs : g ∣ s := ⟨t,es⟩
  have cop : IsCoprime d g :=
    isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
  have cs : IsCoprime d s := by rw [es]; exact cop.mul_right cp
  have d0 : d^2 ∣ s^11*u :=
    (pow_dvd_pow_of_dvd (show d∣f.H by rw [eH]; exact dvd_mul_left _ _) 2).trans dvd
  have du : d^2 ∣ u := (show IsCoprime (d^2) (s^11) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
  rw [eH,mul_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd gs 2) du

private theorem pole49 {P t R V : K[X]} (square : ∃s : K[X], P=s^2)
    (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^2∣P^2*V) (paid:R*t^3∣V) :
    f.H^2*R*t^5∣P*V := by
  obtain ⟨s,e⟩:=square
  obtain ⟨m,hm⟩ : t^2∣s := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [←pow_mul,←e];exact cut
  obtain ⟨Q,hQ⟩:=paid
  rw [hm] at e
  have h : f.H^2 ∣ (t*m)^11*Q := by
    apply (show IsCoprime (f.H^2) R from cop.symm.pow_left).dvd_of_dvd_mul_left
    rw [e,hQ] at hit
    convert dvd_mul_of_dvd_left hit (m^7) using 1
    ring
  obtain ⟨u,hu⟩:=charge49 h
  refine ⟨u,?_⟩
  rw [e,hQ]
  calc
    _ = R*t^5*((t*m)^2*Q) := by ring
    _ = _ := by rw [hu];ring

private theorem cA49 {x:K} (b:v.Ratio w z x) (reg:p.regular z) :
    p.r z*v.t^2 ∣ b.c^2 := by
  rw [←b.c2,cA]
  have e : p.r z∣p.xh z := dvd_mul_left _ _
  have d (k:ℕ) (h:k≠0) : p.r z ∣ j.h z^2*p.r z^k :=
    dvd_mul_of_dvd_right (dvd_pow_self _ h) _
  apply dvd_add
  · apply dvd_add
    · apply dvd_add
      · apply dvd_add
        · exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide : 2≤6))) _
        exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
          (pow_dvd_pow _ (by decide : 2≤6))) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
        (pow_dvd_pow _ (by decide : 2≤4))) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
  rw [show j.h z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
    (j.h z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (v.pc_div reg x _) _) (pow_dvd_pow _ (by decide : 2≤4))

private theorem share49 {x:K} (b:v.Ratio w z x) (reg:p.regular z) :
    p.r z*v.t^3 ∣ a.c*b.d := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  have h : p.r z * v.t^4∣b.d^2 := by
    rw [←b.d2,cD,mul_comm (v.t^4*p.r x^4)]
    exact mul_dvd_mul (v.e_div w reg x) (dvd_mul_right _ _)
  rw [mul_pow a.c, show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
  exact mul_dvd_mul (cA49 a reg) h

theorem cross {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z) :
    a.c*b.d=b.c*a.d := by
  let V := a.c*b.d+b.c*a.d
  have cut : v.t^4∣pi (f:=f) z := by
    have d : v.t^4∣f.a z := by rw [j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
    apply core_factor d
    obtain ⟨q0,eq⟩ := d
    rw [eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have d0 : f.H^2*p.r z*v.t^5∣pi (f:=f) z*V :=
    pole49 ((derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))) cut a.hz.cop (a.cross_dvd b)
      (dvd_add (a.share49 b reg) (b.share49 a reg))
  have vn : V=0 := by
    by_contra n
    have d := natDegree_le_of_dvd d0 (mul_ne_zero
       (core47_nonzero (f.an _ a.hz.mem)) n)
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) a.hz.rn) (pow_ne_zero _ v.tn),
      natDegree_mul (pow_ne_zero _ f.hn) a.hz.rn,natDegree_pow,natDegree_pow] at d
    have b0 := d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_add_le _ _).trans
      (max_le_max natDegree_mul_le natDegree_mul_le))))
    have := a.dc wide
    have := a.dd wide
    have := b.dc wide
    have := b.dd wide
    have := p.cap a.hz
    have := p.cap1 z
    have := p.cap2 a.hz
    have := v.td wide a.hz
    have := p.pi_degree wide a.hz
    have := f.hd
    omega
  exact (eq_neg_of_add_eq_zero_left vn).trans (CharTwo.neg_eq _)

theorem c_dvd {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
    (cop:IsCoprime (p.r y) b.d) : (p.r y)^2∣a.c := by
  apply cop.pow_left.dvd_of_dvd_mul_right
  rw [a.cross b wide reg]
  exact dvd_mul_of_dvd_right a.sd _

theorem cd_flat (wide:f.Wider) :
    (a.c*a.d).derivative=0 := by
  have deriv {A:K[X]} (d : f.H^2∣A) : f.H^2∣A.derivative := by
    obtain ⟨B,h⟩ := d
    rw [h,derivative_mul,derivative_square,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have h := deriv
     (dvd_mul_of_dvd_left a.hit a.d)
  rw [show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
      pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
      derivative_mul,derivative_square,derivative_add,derivative_square,
      zero_mul,zero_add,add_zero] at h
  obtain ⟨e,eq⟩ := a.sd
  have de : a.c*a.d=p.r y^2*(a.c*e) := by rw [eq];ring
  rw [de,derivative_mul,derivative_square,zero_mul,zero_add,mul_left_comm] at h
  rw [de,derivative_mul,derivative_square,zero_mul,zero_add]
  have h1 := (a.hy.cop.symm.pow).dvd_of_dvd_mul_left h
  by_cases n:e=0
  · rw [n,mul_zero,map_zero,mul_zero]
  have de0 := a.dd wide
  rw [eq,natDegree_mul (pow_ne_zero _ a.hy.rn) n,natDegree_pow,←a.same] at de0
  suffices (a.c*e).derivative=0 by rw [this,mul_zero]
  by_contra bad
  have d := natDegree_le_of_dvd h1 (mul_ne_zero
     (pow_ne_zero _ (core47_nonzero (f.an _ a.hz.mem))) bad)
  rw [natDegree_pow] at d
  have qx := d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans natDegree_mul_le))))
  rw [natDegree_pow] at qx
  have := a.dc wide
  have := p.cap a.hz
  have := p.cap1 z
  have := p.cap2 a.hz
  have := v.td wide a.hz
  have := p.pi_degree wide a.hz
  have := f.hd
  omega

end Ratio

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearCross47

-- Source unit FourthLinearNorm47.lean
section UnitOfFourthLinearNorm47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a : v.Ratio w z y)

def norm := j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2

theorem norm_ne (wide:f.Wider) (n:a.d≠0) : a.norm≠0 := by
  intro h
  obtain ⟨B,e⟩ := (derivative_eq_zero_iff_sq _).mp (a.cd_flat wide)
  apply f.noRoot z a.hz.mem B a.d n
  rw [j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
     show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
     show B^4=(B^2)^2 by ring,←e]
  unfold norm at h
  linear_combination j.h z*a.d^2*h

theorem norm_h : f.H^3∣pi (f:=f) z^3*a.norm := by
  have high : f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4) := by
    have d := pow_dvd_pow_of_dvd a.hit 2
    rw [←pow_mul,mul_pow,←pow_mul,add_pow_char _ _ 2,mul_pow,←pow_mul] at d
    exact d
  have lower : f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4) := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4≠0)).mp
    rw [←pow_mul,mul_pow,←pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
    exact (pow_dvd_pow_of_dvd high 3).trans
      (by rw [mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide : 3≤4)))
  have mid := mul_dvd_mul_left f.H a.hit
  rw [←pow_succ' _ 2] at mid
  have base := j.local_eq z
  convert dvd_sub (dvd_add (dvd_mul_of_dvd_left lower j.A)
      (dvd_mul_of_dvd_left mid (pi (f:=f) z*j.B z*a.d)))
        (dvd_mul_of_dvd_left base (pi (f:=f) z^3*a.d^2)) using 1
  unfold norm
  linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])

theorem norm_s (c:(p.r y)^2∣a.c) : (p.r y)^4∣a.norm := by
  have d := a.sd
  have cd := mul_dvd_mul c d
  have cc := mul_dvd_mul c c
  have dd := mul_dvd_mul d d
  rw [←pow_add] at cd cc dd
  unfold norm
  rw [sq a.c,sq a.d]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_right cd _))
     (dvd_mul_of_dvd_right dd _)

end Ratio

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearNorm47

-- Source unit FourthLinearOne47.lean
section UnitOfFourthLinearOne47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a : v.Ratio w z y)

theorem norm_degree (wide:f.Wider) :
    a.norm.natDegree≤5934378+p.hcap z+6*(p.r z).natDegree+6*v.t.natDegree := by
  have b : (j.B z).natDegree+(j.h z).natDegree≤308000 := by
    rw [p.r2]
    have := a.hz.bg
    have d := natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
    rw [natDegree_pow] at d
    omega
  have := p.a_upper a.hz
  have := p.c_upper a.hz
  have := a.dc wide
  have := a.dd wide
  have := f.hu
  have l := natDegree_mul_le (p:=j.A) (q:=a.c^2)
  have m := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
      (natDegree_mul_le (p:=a.c) (q:=a.d)))
  have u := natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
  rw [natDegree_pow] at l u
  unfold norm
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    omega
  omega
private theorem norm_charge49 {s u : K[X]} (dvd : f.H^3 ∣ s^14*u) :
    f.H^3 ∣ s^4*u := by
  obtain ⟨g,d,t,_,cp,eH,es⟩ := Span47.split_pair (B:=s) (Or.inl f.hn)
  have gs : g ∣ s := ⟨t,es⟩
  have cop : IsCoprime d g :=
    isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
  have cs : IsCoprime d s := by rw [es]; exact cop.mul_right cp
  have d0 : d^3 ∣ s^14*u :=
    (pow_dvd_pow_of_dvd (show d∣f.H by rw [eH]; exact dvd_mul_left _ _) 3).trans dvd
  have du : d^3 ∣ u := (show IsCoprime (d^3) (s^14) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
  rw [eH,mul_pow]
  exact mul_dvd_mul ((pow_dvd_pow_of_dvd gs 3).trans (pow_dvd_pow _ (by decide : 3≤4))) du

private theorem norm_pole49 {P t R V : K[X]} (square : ∃s : K[X], P=s^2)
    (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^3∣P^3*V) (paid:R^4*t^2∣V) :
    f.H^3*R^4*t^6∣P^2*V := by
  obtain ⟨s,e⟩:=square
  obtain ⟨m,hm⟩ : t^2∣s := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [←pow_mul,←e];exact cut
  obtain ⟨Q,hQ⟩:=paid
  rw [hm] at e
  have h : f.H^3 ∣ (t*m)^14*Q := by
    apply (show IsCoprime (f.H^3) (R^4) from cop.symm.pow).dvd_of_dvd_mul_left
    rw [e,hQ] at hit
    convert dvd_mul_of_dvd_left hit (m^8) using 1
    ring
  obtain ⟨u,hu⟩:=norm_charge49 h
  refine ⟨u,?_⟩
  rw [e,hQ]
  calc
    _ = R^4*t^6*((t*m)^4*Q) := by ring
    _ = _ := by rw [hu];ring

private theorem pole_d49 : v.t^2 ∣ a.d := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [←pow_mul,←a.d2,cD]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem pole_norm49 : v.t^2 ∣ a.norm := by
  unfold norm
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 2≤4)).trans v.at4) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right a.pole_d49 _) _))
    (dvd_mul_of_dvd_right (a.pole_d49.trans (dvd_pow_self _ (by decide : 2≠0))) _)

include a in
theorem not_two {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
    (cop:IsCoprime (p.r y) b.d) (en:v.cE w z y≠0) : False := by
  have cut : v.t^4∣pi (f:=f) z := by
    have d : v.t^4∣f.a z := by rw [j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
    apply core_factor d
    obtain ⟨q0,eq⟩ := d
    rw [eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have ct : IsCoprime (p.r y) (v.t^2) := cop.of_isCoprime_of_dvd_right b.pole_d49
  have div : f.H^3*(p.r y)^4*v.t^6∣pi (f:=f) z^2*a.norm :=
    norm_pole49 ((derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))) cut a.hy.cop a.norm_h
      (ct.pow_left.mul_dvd (a.norm_s (a.c_dvd b wide reg cop)) a.pole_norm49)
  have n := mul_ne_zero (pow_ne_zero 2 (core47_nonzero (f.an z a.hz.mem)))
    (a.norm_ne wide (a.dn en))
  have k := natDegree_le_of_dvd div n
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) (pow_ne_zero _ a.hy.rn)) (pow_ne_zero _ v.tn),
    natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) (pow_ne_zero _ a.hy.rn),
    natDegree_pow,natDegree_pow,←a.same] at k
  have m := k.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (a.norm_degree wide)))
  rw [natDegree_pow] at m
  have hh : 2*(pi (f:=f) z).natDegree+6216000 ≤ 3*f.H.natDegree := by
    have := a.hz.pp
    have := deggcd47 _ (f.an z a.hz.mem)
    have := wide z a.hz.mem
    unfold pi
    omega
  have := p.pi_degree wide a.hz
  have := v.td wide a.hz
  have := p.cap1 z
  have := p.cap2 a.hz
  have := f.hd
  omega

end Ratio

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearOne47

-- Source unit FourthLinearEquiv47.lean
section UnitOfFourthLinearEquiv47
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

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

theorem azero (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
    (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0)
    (e:v.cE w z y=0) : v.cA w z y=0 := by
  have div := v.pull_hit w z y hz hy flat
  rw [cD,e,mul_zero,zero_mul,add_zero] at div
  by_contra n
  have nn := mul_ne_zero (pow_ne_zero 4 (core47_nonzero (f.an z hz.mem))) n
  have d := (natDegree_le_of_dvd div nn).trans
    (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (v.degC w wide hz hy same)))
  rw [natDegree_pow,natDegree_pow] at d
  have := p.cap1 z
  have := hz.hw
  have := hz.rg
  have := v.td wide hz
  have := p.pi_degree wide hz
  have := f.hd
  omega

structure Equiv (w:f.Rich) where
  z : K
  V : Finset K
  size : 48000000≤ V.card
  loss : S.card≤ V.card+22000000
  hz : p.Good z
  reg : p.regular z
  good : ∀y∈V,p.Good y
  same : ∀y∈V,(p.r z).natDegree=(p.r y).natDegree
  flat : ∀y∈V,p.d z y=0
  ce : ∀y∈V,v.cE w z y=0
  ca : ∀y∈V,v.cA w z y=0

theorem equiv (w:f.Rich) (wide:f.Wider) (hq:q=1∨q=2) (u:p.FlatFamily) :
    Nonempty (v.Equiv w) := by
  have sz := u.size
  have cost := u.loss
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0< u.U.card)
  have nx : p.xh x≠0 := mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
  obtain ⟨W,sub,szW,cop⟩ := p.clean hq u.U _ nx
  have := p.xhd (u.good x hx)
  obtain ⟨z,hz'⟩ := Finset.card_pos.mp (by omega : 0< W.card)
  have hz := sub hz'
  have zg := u.good z hz
  have reg := p.regular_of z x (u.flat z hz x hx) (cop z hz')
  have solve (T:Finset K) (sub:T⊆u.U) (sz:48000000≤ T.card) (loss:S.card≤ T.card+22000000)
      (ce:∀y∈T,v.cE w z y=0) : Nonempty (v.Equiv w) :=
    ⟨z,T,sz,loss,zg,reg,fun y hy => u.good y (sub hy),fun y hy => u.same z hz y (sub hy),
      fun y hy => u.flat z hz y (sub hy),ce,fun y hy => v.azero w wide zg
       (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (ce y hy)⟩
  by_cases all : ∀y∈u.U,v.cE w z y=0
  · exact solve u.U Finset.Subset.rfl (by omega) (by omega) all
  push Not at all
  obtain ⟨t,ht,et⟩ := all
  obtain ⟨a⟩ := v.ratio w zg (u.good t ht) (u.same z hz t ht) (u.flat z hz t ht)
  obtain ⟨T,st,szT,ct⟩ := p.clean hq u.U _ (a.dn et)
  have := a.dsmall wide
  apply solve T st (by omega) (by omega)
  intro y hy
  obtain ⟨b⟩ := v.ratio w zg (u.good y (st hy)) (u.same z hz y (st hy)) (u.flat z hz y (st hy))
  by_contra n
  exact b.not_two a wide reg (ct y hy) n

namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)
theorem pull (y:K) (hy:y∈u.V) (P Q:K[X]) :
  j.h u.z^2*p.con w y (p.r y*v.t*P+v.u u.z y*Q) (p.r u.z*v.t*Q)=
    p.xh u.z*p.xh y*p.r y^4*v.t^6*p.con w u.z P Q := by
  have e := v.pull w u.z y u.hz (u.good y hy) (u.flat y hy) P Q
  rw [u.ca y hy,cD,u.ce y hy,mul_zero,zero_mul,zero_mul,zero_mul,add_zero] at e
  exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
end Equiv

end Reduced

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearEquiv47
