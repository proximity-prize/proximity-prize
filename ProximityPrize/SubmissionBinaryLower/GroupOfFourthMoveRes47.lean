import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
import ProximityPrize.SubmissionBinaryLower.FourthAb47

-- Source unit FourthConPin47.lean
section UnitOfFourthConPin47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

def liftH (D:KerD45Data) (B C:K[X]) :=
  D.gj 2*B^4+D.gj 1*B^2*C^2+D.gj 0*C^4

def liftF (D:KerD45Data) (B C:K[X]) :=
  Mi D 0*C^5+Mi D 1*B^2*C^3+Mi D 2*B^4*C+
    (D.gj 0).derivative*B*C^4+(D.gj 1).derivative*B^3*C^2+(D.gj 2).derivative*B^5

def liftC (D:KerD45Data) (B C:K[X]) :=
  C*liftF D B C + (B.derivative*C+B*C.derivative)*liftH D B C

theorem hOne (D:KerD45Data) (B:K[X]) : liftH D B 1=D.f1.eval B := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  norm_num [liftH]
  ring

theorem fOne (D:KerD45Data) (B:K[X]) : liftF D B 1=D.f0.eval B := by
  rw [D.f0_eq_sum,Fin.sum_univ_three]
  norm_num [liftF,Mi,gj_derivative]
  ring

theorem cOne (D:KerD45Data) (B:K[X]) :
    liftC D B 1=D.f0.eval B+B.derivative*D.f1.eval B := by
  simp [liftC,fOne,hOne]

namespace Pin
variable (x:Pin f w g P Az)
include x

theorem hform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]) :
    j.h z*p.form z B C = liftH (x.d z h).D B C := by
  rw [liftH,←x.a z h,←x.b z h,←x.c z h,j.ea z h,p.br z h,
    show f.c z=j.h z*j.Pz z from j.ec z h,LinearJet.Pencil.form]
  ring

theorem cform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]) :
    p.con w z B C = liftC (x.d z h).D B C := by
  rw [LinearJet.Pencil.con,x.m0 z h,x.m1 z h,x.m2 z h,
    show j.h z*C*B*p.form z B C=C*B*(j.h z*p.form z B C) by ring,x.hform p z h]
  simp only [liftC,liftF,liftH,derivative_mul,derivative_add,derivative_square,derivative_fourth]
  ring

theorem conmsg (p:j.Pencil) (z:K) (h:z∈S) : p.con w z (w.P z) 1=0 := by
  rw [x.cform p z h,cOne,x.msg z h]
  let d:=x.d z h
  have hv : evalContact d.D.F d.D.P = 0 := by
    unfold KerD45Data.F
    exact d.D.hFvan
  rw [N47.shape47 d] at hv
  simp only [evalContact, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, Polynomial.coe_evalRingHom] at hv
  simpa [d,mul_comm] using hv

end Pin

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem down (y:K) (B:K[X]) :
    p.r y*v.t*(p.r u.z*v.t*B+v.u u.z y)+v.u u.z y*u.denom y=u.denom u.z*u.denom y*B := by
  unfold denom
  linear_combination p.r y*v.t*v.u u.z y*CharTwo.two_eq_zero (R:=K[X])

theorem imagecon (x:Pin f w g P Az) {y:K} (hy:y∈u.V) :
    p.con w u.z (u.numer y) (u.denom y)=0 := by
  have E:=u.pull y hy (u.numer y) (u.denom y)
  rw [show p.r y*v.t*u.numer y+v.u u.z y*u.denom y=u.denom u.z*u.denom y*w.P y from
    u.down y (w.P y),show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw [mul_one];rfl,
    p.con_mul,x.conmsg p y (u.good y hy).mem,mul_zero,mul_zero] at E
  have xn (a:K) (h:p.Good a) : p.xh a ≠ 0 := mul_ne_zero (j.hn a h.mem) h.rn
  exact (mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (xn _ u.hz) (xn _ (u.good y hy)))
      (pow_ne_zero 4 (u.good y hy).rn)) (pow_ne_zero 6 v.tn))
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthConPin47

-- Source unit FourthLinearPlane47.lean
section UnitOfFourthLinearPlane47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


structure Agree (w:f.Rich) (z:K) {D:KerD45Data} (σ:KerD45Syzygy D) : Prop where
  a : f.a z=D.gj 2
  b : f.H*f.b z=D.gj 1
  c : f.c z=D.gj 0
  m1 : w.M1 z=Mi D 1
  m2 : w.M2 z=Mi D 2

def net (p:j.Pencil) (w:f.Rich) (z:K) :=
  j.A*w.M1 z + f.H*p.g*(p.r z)^2*w.M2 z

theorem cramer (p:j.Pencil) {z:K} (hz:z∈S) {σ:KerD45Syzygy D} (ok:Agree w z σ) :
    delta σ*net p w z=j.h z*(p.r z)^2*p.q0*σ.R := by
  let m := j.h z*σ.R
  have ea := syzygy_derivative σ 2
  have eb := syzygy_derivative σ 1
  rw [←ok.a,j.ea z hz,show j.h z*j.A*σ.R=j.A*m by unfold m;ring] at ea
  rw [←ok.b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*σ.R=
    (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
    derivative_mul,derivative_square,zero_mul,zero_add] at eb
  have id : j.h z*(p.r z)^2*p.q0*σ.R=
      f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative) := by
    rw [q0,mul_assoc j.A f.H p.g,derivative_mul,
       derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
    linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
  rw [id,ea,eb,net,ok.m1,ok.m2]
  unfold delta Mi
  ring

theorem dcore (v:p.Reduced) (z y:K) :
    j.A*v.t^2*(f.H*j.h y*p.r z*p.ofs z y).derivative+
    f.H*p.g*(v.pc z y*j.A).derivative=p.q0*v.pc z y := by
  have e: f.H*p.g*v.pc z y=v.t^2*(f.H*j.h y*p.r z*p.ofs z y) := by
    unfold pc
    linear_combination f.H*j.h y*p.r z*v.t*v.gu z y
  have d:=congrArg derivative e
  rw [derivative_mul (f:=v.t^2),derivative_square,zero_mul,zero_add] at d
  rw [mul_assoc j.A (v.t^2),←d,q0]
  simp only [derivative_mul]
  linear_combination j.A*f.H*p.g*(v.pc z y).derivative*CharTwo.two_eq_zero (R:=K[X])

theorem motion {y:K} (hy:y∈u.V) :
    j.h u.z^2*p.r u.z^4*v.t^2*net p w y+
    p.xh u.z*p.xh y*p.r y^2*v.t^2*net p w u.z+
    j.h u.z^2*p.r u.z^2*p.r y^2*p.q0*v.pc u.z y=0 := by
  have a:=u.ce y hy
  have b:=p.cg_eq w _ _ u.hz (u.good y hy) (u.flat y hy)
  unfold cE xh at a
  unfold cG xh at b
  unfold net xh
  linear_combination j.A*v.t^2*b+f.H*p.g*p.r u.z^2*p.r y^2*a-
    j.h u.z^2*p.r u.z^2*p.r y^2*dcore v u.z y

theorem move_plane {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ) :
    delta σ₀*(p.r u.z*v.t*σ.R+delta σ*v.u u.z y)=delta σ*p.r y*v.t*σ₀.R := by
  have A:=cramer p u.hz.mem a
  have B:=cramer p (u.good y hy).mem b
  have eq:=u.motion hy
  unfold xh pc at eq
  have m:=j.hn u.z u.hz.mem
  have n:=j.hn y (u.good y hy).mem
  have unit:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 m) (pow_ne_zero 3 u.hz.rn)) n) (pow_ne_zero 2 (u.good y hy).rn)) v.tn) p.qn
  apply mul_left_cancel₀ unit
  linear_combination delta σ*delta σ₀*eq-
    j.h u.z^2*p.r u.z^4*v.t^2*delta σ₀*B-
    (j.h u.z*p.r u.z)*(j.h y*p.r y)*p.r y^2*v.t^2*delta σ*A-
    j.h u.z^2*p.r u.z^3*j.h y*p.r y^3*v.t^2*p.q0*delta σ*σ₀.R*CharTwo.two_eq_zero (R:=K[X])
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearPlane47

-- Source unit FourthLinearMove47.lean
section UnitOfFourthLinearMove47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


theorem form_scale (p:j.Pencil) (y:K) (b c d:K[X]) :
    p.form y (d*b) (d*c)=d^4*p.form y b c := by unfold form;ring

theorem form_ph (p:j.Pencil) {σ:KerD45Syzygy D} {y:K} (hy:y∈S) (b:Agree w y σ) :
    ph σ=j.h y*p.form y σ.R (delta σ) := by
  rw [ph,polyF,←b.a,←b.b,←b.c,j.ea _ hy,p.br _ hy,
    show f.c y=j.h y*j.Pz y from j.ec y hy,form]
  ring

theorem move_ph {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ) :
    (delta σ₀*p.r u.z*v.t)^4*ph σ=
      (p.r y*v.t*delta σ)^4*(j.h y*p.form u.z σ₀.R (delta σ₀)) := by
  have pm:=u.move_plane a hy b
  have v0:=v.form_pull u.z y (delta σ*σ₀.R) (delta σ*delta σ₀)
  have ex:p.r y*v.t*(delta σ*σ₀.R)+v.u u.z y*(delta σ*delta σ₀)=
      (delta σ₀*p.r u.z*v.t)*σ.R := by
    linear_combination -pm+v.u u.z y*delta σ*delta σ₀*CharTwo.two_eq_zero (R:=K[X])
  rw [ex,show p.r u.z*v.t*(delta σ*delta σ₀)=delta σ₀*p.r u.z*v.t*delta σ by ring,
      form_scale,form_scale] at v0
  rw [form_ph p (u.good y hy).mem b]
  linear_combination j.h y*v0

theorem ph_op (σ:KerD45Syzygy D) (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) :
    op (D.gj 2) κ (Ndom*ph σ)=delta σ^2*OpSite σ κ := by
  have e:Ndom*ph σ=σ.R^4*(D.gj 2*Ndom)+
      delta σ^2*(Ndom*(D.gj 1*σ.R^2+D.gj 0*(delta σ)^2)) := by
    unfold ph polyF;ring
  have dh:hasseDeriv 2 (delta σ^2)=0 := by
    rw [hasse2_square,show (delta σ).derivative=0 from derivative_comp_square _]
    simp
  rw [e,op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_mul_flat _ _ _ _ (derivative_square _) dh,op_aM _ _ _ mh,mul_zero,zero_add]
  rfl

theorem op_move {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (cop:IsCoprime (p.r y) (delta σ₀*p.r u.z*v.t)) :
    p.r y^4∣OpSite σ κ := by
  have e:=congrArg (fun Q:K[X]=>op (D.gj 2) κ (Ndom*Q)) (u.move_ph a hy b)
  rw [mul_left_comm Ndom,mul_left_comm Ndom ((p.r y*v.t*delta σ)^4),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),ph_op σ _ mh] at e
  apply (show IsCoprime (p.r y^4) ((delta σ₀*p.r u.z*v.t)^4) from cop.pow).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (delta_nonzero σ))).mp
  refine ⟨v.t^4*delta σ^2*op (D.gj 2) κ (Ndom*(j.h y*p.form u.z σ₀.R (delta σ₀))),?_⟩
  linear_combination e
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearMove47

-- Source unit FourthLinearAb47.lean
section UnitOfFourthLinearAb47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


theorem op_power (t A κ M:K[X]) : op (t^4*A) κ M=t^8*op A κ M := by
  unfold op
  simp only [hasse2_mul,derivative_mul,derivative_fourth,hasse2_fourth]
  ring

theorem op_t (v:p.Reduced) {σ:KerD45Syzygy D} {y:K} (hy:y∈S) (b:Agree w y σ)
    (κ:K[X]) : v.t^8∣OpSite σ κ := by
  obtain ⟨A,eq⟩:=v.at4
  have e:D.gj 2=v.t^4*(j.h y*A) := by rw [←b.a,j.ea _ hy,eq];ring
  rw [OpSite,e,op_power]
  exact dvd_mul_right _ _

theorem loc_trim (σ:KerD45Syzygy D) {t E:K[X]} (tn:t≠0) (en:E≠0)
    (div:t^8∣loc (highPlaneSites σ)^4*E) : t^4∣E := by
  let i:=algebraMap K (AlgebraicClosure K)
  apply (Polynomial.map_dvd_map' i).mp
  apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots
    (mapN i (pow_ne_zero 4 tn)) (mapN i en)).mpr
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  have n:=loc_nonzero (highPlaneSites σ)
  have e:=vdvd i y (mul_ne_zero (pow_ne_zero 4 n) en) div
  rw [vmul i y (pow_ne_zero 4 n) en,vpow i y n,vpow i y tn] at e
  have h:=vsplit i y σ
  have m:=vnode i y
  have a:=vnn i y (loc (low D))
  have b:=vnn i y (loc (off σ))
  have c:=vnn i y E
  have r:v4 i y (t^4)≤ v4 i y E := by rw [vpow i y tn];omega
  unfold v4 mult at r
  omega

theorem move_t {σ:KerD45Syzygy D} {y:K} (hy:y∈S) (b:Agree w y σ)
    (v:p.Reduced) (t:Twin σ) : v.t^4∣t.E := by
  apply loc_trim σ v.tn t.en
  rw [←t.oe]
  exact op_t v hy b t.κ

theorem move_deg {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (t:Twin σ) (h:f.H=loc (nativeHighSites D))
    (cop:IsCoprime (p.r y) (delta σ₀*p.r u.z*v.t)) :
    4*((p.r u.z).natDegree+v.t.natDegree)≤ t.E.natDegree := by
  have g:=u.good y hy
  have c:=g.cop
  rw [h] at c
  have cg : IsCoprime (p.r y) (loc (highPlaneSites σ)) :=
    c.of_isCoprime_of_dvd_right (site_dvd σ _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have d:(p.r y)^4∣t.E := by
    apply (show IsCoprime (p.r y^4) (loc (highPlaneSites σ)^4) from cg.pow).dvd_of_dvd_mul_left
    rw [←t.oe]
    exact u.op_move a hy b t.κ t.mh cop
  have ct:IsCoprime ((p.r y)^4) (v.t^4):=cop.of_mul_right_right.pow
  have eq:=natDegree_le_of_dvd (ct.mul_dvd d (move_t g.mem b v t)) t.en
  rw [natDegree_mul (pow_ne_zero _ g.rn) (pow_ne_zero _ v.tn),natDegree_pow,natDegree_pow] at eq
  rw [u.same y hy]
  omega
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearAb47

-- Source unit FourthLinearAbT47.lean
section UnitOfFourthLinearAbT47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


theorem g_dvd (v:p.Reduced) : v.t^2∣p.g := by
  apply (show IsCoprime (v.t^2) (v.V^2) from v.cop.pow).dvd_of_dvd_mul_right
  exact ⟨j.P,v.tp.symm⟩

theorem node_gain (v:p.Reduced) {σ:KerD45Syzygy D} {y:K} (hy:y∈S) (b:Agree w y σ)
    (h:f.H=loc (nativeHighSites D)) {d:K[X]} (dt:d∣v.t) (dc:d∣loc (highPlaneSites σ))
    (κ:K[X]) : v.t^8*d^4∣OpSite σ κ := by
  have dh:d∣f.H := by
    rw [h]
    exact dc.trans (site_dvd σ _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have da:d^3∣f.a y := by
    rw [j.ea _ hy]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 3≤4)).trans
      ((pow_dvd_pow_of_dvd dt 4).trans v.at4)) _
  have db:d^3∣f.H*f.b y := by
    rw [p.br _ hy,pow_succ']
    exact mul_dvd_mul dh (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd dt 2).trans (g_dvd v)) _) _)
  have dz:d^3∣f.c y := by
    have e:=(pow_dvd_pow_of_dvd dh 3).trans (f.fit y hy)
    exact (dvd_add_left (dvd_mul_of_dvd_left da _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left db _)).mp e)
  have dn:d∣Ndom := by rw [loc_split σ];exact dvd_mul_of_dvd_right dc _
  have c:d^4∣Ndom*(D.gj 1*σ.R^2+D.gj 0*(delta σ)^2) := by
    rw [pow_succ',←b.b,←b.c]
    exact mul_dvd_mul dn (dvd_add (dvd_mul_of_dvd_left db _) (dvd_mul_of_dvd_left dz _))
  obtain ⟨B,e⟩:=c
  obtain ⟨A,eq⟩:=v.at4
  have e0:D.gj 2=v.t^4*(j.h y*A) := by rw [←b.a,j.ea _ hy,eq];ring
  have opi:OpSite σ κ=op (D.gj 2) κ (Ndom*(D.gj 1*σ.R^2+D.gj 0*(delta σ)^2)) := rfl
  rw [opi,e0,op_power,e,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
    ←mul_assoc]
  exact dvd_mul_right _ _

theorem move_t8 {σ:KerD45Syzygy D} {y:K} (hy:y∈S) (b:Agree w y σ)
    (v:p.Reduced) (t:Twin σ) (h:f.H=loc (nativeHighSites D)) : v.t^8∣t.E := by
  let G:=loc (highPlaneSites σ)
  let d:=EuclideanDomain.gcd v.t G
  have dt:d∣v.t := EuclideanDomain.gcd_dvd_left _ _
  have dg:d∣G := EuclideanDomain.gcd_dvd_right _ _
  have dn:d≠0 := by intro z;rw [z] at dt;exact v.tn (zero_dvd_iff.mp dt)
  obtain ⟨l,e⟩:=dg
  have cop:IsCoprime v.t l := by
    apply IsRelPrime.isCoprime
    intro x a b
    have s:G∣f.H := by
      rw [h]
      exact site_dvd σ _ (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
    have z:x∣G:=by rw [e];exact dvd_mul_of_dvd_right b _
    have c:x∣d:=EuclideanDomain.dvd_gcd a z
    apply f.hs x
    apply dvd_trans _ s
    rw [e]
    exact mul_dvd_mul c b
  have r:=node_gain v hy b h dt (show d∣loc (highPlaneSites σ) from EuclideanDomain.gcd_dvd_right _ _) t.κ
  rw [t.oe] at r
  change v.t^8*d^4∣G^4*t.E at r
  rw [e,mul_pow,mul_assoc,mul_comm (v.t^8),mul_dvd_mul_iff_left (pow_ne_zero 4 dn)] at r
  exact (show IsCoprime (v.t^8) (l^4) from cop.pow).dvd_of_dvd_mul_left r

theorem move_deg8 {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (t:Twin σ) (h:f.H=loc (nativeHighSites D))
    (cop:IsCoprime (p.r y) (delta σ₀*p.r u.z*v.t)) :
    4*((p.r u.z).natDegree+2*v.t.natDegree)≤ t.E.natDegree := by
  have g:=u.good y hy
  have c:=g.cop
  rw [h] at c
  have cg : IsCoprime (p.r y) (loc (highPlaneSites σ)) :=
    c.of_isCoprime_of_dvd_right (site_dvd σ _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have d:(p.r y)^4∣t.E := by
    apply (show IsCoprime (p.r y^4) (loc (highPlaneSites σ)^4) from cg.pow).dvd_of_dvd_mul_left
    rw [←t.oe]
    exact u.op_move a hy b t.κ t.mh cop
  have ct:IsCoprime ((p.r y)^4) (v.t^8):=cop.of_mul_right_right.pow
  have eq:=natDegree_le_of_dvd (ct.mul_dvd d (move_t8 g.mem b v t h)) t.en
  rw [natDegree_mul (pow_ne_zero _ g.rn) (pow_ne_zero _ v.tn),natDegree_pow,natDegree_pow] at eq
  rw [u.same y hy]
  omega
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearAbT47

-- Source unit FourthLinearHead47.lean
section UnitOfFourthLinearHead47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


abbrev Agree47 (_u:v.Equiv w) (y:K) {D:KerD45Data} (σ:KerD45Syzygy D) := Agree w y σ

structure Head (p:j.Pencil) (z:K) (k:ℕ) : Prop where
  mid : f.H.natDegree+p.g.natDegree+2*(p.r z).natDegree≤ j.A.natDegree+2*wY+2*k+1
  low : (j.Pz z).natDegree≤ j.A.natDegree+4*wY+2*k+1

theorem head_of_cost {y:K} (hy:p.Good y) {σ:KerD45Syzygy D} (ok:Agree w y σ)
    {k:ℕ} (a:cost D≤(D.gj 2).natDegree+2*k+1) : Head p y k := by
  obtain ⟨_,b,c⟩:=degABC D
  rw [←ok.a,j.ea _ hy.mem,natDegree_mul (j.hn _ hy.mem) j.an] at a
  rw [←ok.b,p.br _ hy.mem,natDegree_mul f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ hy.mem) p.gn) (pow_ne_zero _ hy.rn)),
    natDegree_mul (mul_ne_zero (j.hn _ hy.mem) p.gn) (pow_ne_zero _ hy.rn),
    natDegree_mul (j.hn _ hy.mem) p.gn,natDegree_pow] at b
  refine ⟨by omega,?_⟩
  by_cases z:j.Pz y=0
  · rw [z,natDegree_zero];omega
  rw [←ok.c,show f.c y=j.h y*j.Pz y from j.ec _ hy.mem,
    natDegree_mul (j.hn _ hy.mem) z] at c
  omega

theorem head_u (v:p.Reduced) {z y:K} {k:ℕ} (hz:Head p z k) (hy:Head p y k)
    (same:(p.r z).natDegree=(p.r y).natDegree) :
    (v.u z y).natDegree≤ v.t.natDegree+(p.r z).natDegree+wY+k := by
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

  have :=hz.mid
  have :=hz.low
  have :=hy.low
  omega

theorem head_V (v:p.Reduced) (hq:q=1∨q=2) {z y:K} {k:ℕ} (hz:Head p z k) (hy:Head p y k)
    (ne:z≠y) (same:(p.r z).natDegree=(p.r y).natDegree) :
    v.V.natDegree≤ v.t.natDegree+(p.r z).natDegree+wY+k := by
  have m:=zc47_unit hq ne
  have qn:x q z+x q y≠0 := by
    intro e
    have d:=congrArg (fun p:K[X]=>p^2) e
    rw [add_pow_char _ _ 2,zero_pow (by decide : 2≠0)] at d
    apply m.ne_zero
    rw [sub_eq_add_neg,CharTwo.neg_eq]
    exact d
  by_cases n:v.V=0
  · rw [n,natDegree_zero];omega
  exact (natDegree_le_of_dvd (dvd_mul_left _ (x q z+x q y)) (mul_ne_zero qn
    n)).trans (head_u v hz hy same)
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearHead47

-- Source unit FourthLinearAbHeight47.lean
section UnitOfFourthLinearAbHeight47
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
set_option maxHeartbeats 2150000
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


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)


theorem ab_eff {σ:KerD45Syzygy D} {n:ℕ} (a:AbInput47 σ) (en:n≤ D.n0)
    (v:ℕ) (paid:∀t:Twin σ, v≤ t.E.natDegree) :
    v+2*cost D+10*n≤1831+2*(D.gj 2).natDegree := by
  obtain ⟨t,_,bad,_,s,_⟩:=a
  have nr : ¬ FourthRow47 D := by
    intro h
    apply bad
    unfold CrossObjective6430
    right;right;right;right;right;right;right;right
    exact h
  have e:=paid t
  have r:=(t.guard47 nr).2.2.2.2.1
  have sl:=t.slack
  have sy:=t.cap.syz
  rw [loc_deg (low D),low_card] at sl sy
  omega

theorem ab_clean_bound {σ:KerD45Syzygy D} (ok:Agree w u.z σ) (a:AbInput47 σ)
    (h:f.H=loc (nativeHighSites D)) :
    (delta σ*p.r u.z*v.t).natDegree≤1000000 := by
  obtain ⟨t,_,bad,_⟩:=a
  have nr : ¬ FourthRow47 D := by
    intro h
    apply bad
    unfold CrossObjective6430
    right;right;right;right;right;right;right;right
    exact h
  have e:=natDegree_le_of_dvd (move_t8 u.hz.mem ok v t h) t.en
  rw [natDegree_pow] at e
  have a:=natDegree_mul_le (p:=delta σ*p.r u.z) (q:=v.t)
  have b:=natDegree_mul_le (p:=delta σ) (q:=p.r u.z)
  have c:=p.rr _ u.hz
  have r:=t.guard47 nr
  have s:=t.cap.syz
  omega

theorem ab_height_n0 (hq:q=1∨q=2) (n:ℕ)
    (all:∀y∈S,∃D:KerD45Data,∃σ:KerD45Syzygy D,u.Agree47 y σ ∧ AbInput47 σ ∧
      f.H=loc (nativeHighSites D) ∧ n≤ D.n0) :
    (p.r u.z).natDegree+2*v.t.natDegree+2*n≤457 ∧
      v.V.natDegree+v.t.natDegree+2*n≤1048575+457 := by
  obtain ⟨D₀,σ₀,a,ab,h,_⟩:=all u.z u.hz.mem
  obtain ⟨U,sub,loss,cop⟩:=p.clean hq u.V _
    (mul_ne_zero (mul_ne_zero (delta_nonzero σ₀) u.hz.rn) v.tn)
  have size:1< U.card := by
    have :=u.size
    have :=u.ab_clean_bound a ab h
    omega
  let d:=(p.r u.z).natDegree+2*v.t.natDegree+2*n
  have lemma1:∀y∈U,d≤457 ∧ Head p y (457-d) := by
    intro y hy
    have gy:=u.good y (sub hy)
    obtain ⟨D,σ,b,e,H,nn⟩:=all y gy.mem
    have m:=ab_eff e nn _ (fun t=>u.move_deg8 a (sub hy) b t H (cop y hy))
    have s:=(degABC D).1
    unfold d
    exact ⟨by omega,head_of_cost gy b (by omega)⟩
  obtain ⟨y,hy,z,hz,ne⟩:=Finset.one_lt_card.mp size
  have yb:=lemma1 y hy
  have same:=(u.same y (sub hy)).symm.trans (u.same z (sub hz))
  have g:=head_V v hq yb.2 (lemma1 z hz).2 ne same
  rw [←u.same y (sub hy)] at g
  have m:=yb.1
  unfold d at m g
  rw [show wY=1048575 from rfl] at g
  omega

theorem ab_height (hq:q=1∨q=2)
    (all:∀y∈S,∃D:KerD45Data,∃σ:KerD45Syzygy D,u.Agree47 y σ ∧ AbInput47 σ ∧
      f.H=loc (nativeHighSites D)) :
    (p.r u.z).natDegree+2*v.t.natDegree≤457 ∧ v.V.natDegree+v.t.natDegree≤1048575+457 := by
  have v:=u.ab_height_n0 hq 0 (fun y hy=>by
    obtain ⟨D,σ,b,e,H⟩:=all y hy
    exact ⟨D,σ,b,e,H,Nat.zero_le _⟩)
  simpa only [Nat.mul_zero,Nat.add_zero] using v
end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearAbHeight47

-- Source unit FourthFibreWitness47.lean
section UnitOfFourthFibreWitness47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

namespace Fibre47

def val (D:KerD45Data) (i:I) (b:K) : Prop :=
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0 ∧
  (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0

theorem few {z:K} {B:K[X]} {A:Finset I} (d:NativeAt g z B A) (i:I) :
    ∃R:Finset K,R.card≤5∧∀b:K,val d.D i b → b∈R := by
  let e:=evalRingHom (BinaryIRSProfile.domain i)
  rcases d.primitiveFibre i with hn|hn
  · exact ⟨(d.D.f0.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_map_le).trans d.D.f0_natDegree_le)),
      fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.1)⟩
  · exact ⟨(d.D.f1.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_map_le).trans (d.D.f1_natDegree_eq.le.trans (by decide)))),
      fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.2)⟩

theorem evalbi (F:BiPoly K) (B:K[X]) (a:K) :
    (F.eval B).eval a = (F.map (evalRingHom a)).eval (B.eval a) :=
    (Polynomial.eval_map_apply (f:=evalRingHom a) (p:=F) B).symm

theorem receiver (D:KerD45Data) (i:I) (hk:1≤ D.k i) : val D i (D.y i) := by
  let a:=BinaryIRSProfile.domain i
  let b:=D.y i
  have eq (F:BiPoly K) (m:biMultGE a b F (2*D.k i-1)) :
      (F.map (evalRingHom a)).eval b=0 := by
    have e : (F.eval (C b)).comp (C a+X)=(shiftBi a b F).coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      unfold shiftBi
      rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
      have h := (Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
      simpa only [coe_compRingHom,C_comp] using h
    have t:=m 0 0 (by omega)
    rw [←e,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,evalbi,eval_C] at t
    exact t
  exact ⟨eq _ (D.local_biMult_f0_f1 i).1,eq _ (D.local_biMult_f0_f1 i).2⟩

theorem characterize (D:KerD45Data) (i:I) (b:K) :
    val D i b ↔ ∀B:K[X], B.eval (BinaryIRSProfile.domain i)=b →
      (liftC D B 1).eval (BinaryIRSProfile.domain i)=0 := by
  let a:=BinaryIRSProfile.domain i
  constructor
  · intro r B h
    rw [cOne,eval_add,eval_mul,evalbi,evalbi,h,r.1,r.2,mul_zero,add_zero]
  · intro h
    have e:=h (C b) (eval_C)
    have t : (C b+(X-C a)).eval (BinaryIRSProfile.domain i)=b := by simp [a]
    have w:=h _ t
    rw [cOne,eval_add,evalbi,eval_C,derivative_C,zero_mul,eval_zero,add_zero] at e
    rw [cOne,eval_add,evalbi,t,e,zero_add,eval_mul,evalbi,t,derivative_add,derivative_C,
      derivative_sub,derivative_X,derivative_C,sub_zero,zero_add,eval_one,one_mul] at w
    exact ⟨e,w⟩

theorem witness {z:K} {B:K[X]} {A:Finset I} (d:NativeAt g z B A) (i:I) (T:Finset K) (sz:6≤ T.card) :
    ∃R:K[X],(liftC d.D R 1).eval (BinaryIRSProfile.domain i)≠0 := by
  by_contra! h
  obtain ⟨R,k,l⟩:=few d i
  have t : T⊆R := fun b _ => l b ((characterize _ _ _).mpr (fun B _=>h B))
  have := Finset.card_le_card t
  omega

end Fibre47

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthFibreWitness47

-- Source unit FourthFibreTransport47.lean
section UnitOfFourthFibreTransport47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace Fibre47

theorem homog47 {D:KerD45Data} {i:I} {b:K} (r:val D i b)
    (B Q:K[X]) (e:B.eval (BinaryIRSProfile.domain i)=b*Q.eval (BinaryIRSProfile.domain i)) :
    (liftC D B Q).eval (BinaryIRSProfile.domain i)=0 := by
  let a:=BinaryIRSProfile.domain i
  have t : (liftH D (C b) 1).eval a = 0 := by rw [hOne,evalbi,eval_C];exact r.2
  have s : (liftF D (C b) 1).eval a = 0 := by rw [fOne,evalbi,eval_C];exact r.1
  have h : (liftH D B Q).eval a=(Q.eval a)^4*(liftH D (C b) 1).eval a := by
    change B.eval a=b*Q.eval a at e
    simp only [liftH,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
    ring
  have f : (liftF D B Q).eval a=(Q.eval a)^5*(liftF D (C b) 1).eval a := by
    change B.eval a=b*Q.eval a at e
    simp only [liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
    ring
  change (liftC D B Q).eval a=0
  rw [liftC,eval_add,eval_mul,eval_mul,f,h,t,s]
  ring

end Fibre47

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem tilt {y:K} (hy:y∈u.V) (B T:K[X]) :
    p.con w u.z B 1*((u.denom u.z*u.denom y)^6*p.con w y T 1) =
    p.con w u.z (p.r u.z*v.t*T+v.u u.z y) (u.denom y)*
      p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z) := by
  have E:=u.pull y hy (p.r u.z*v.t*T+v.u u.z y) (u.denom y)
  rw [u.down,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw [mul_one];rfl,
    p.con_mul] at E
  have F:=u.pull y hy B 1
  rw [mul_one,mul_one] at F
  apply mul_left_cancel₀ (pow_ne_zero 2 (j.hn u.z u.hz.mem))
  rw [mul_left_comm _ (p.con w u.z B 1),E,mul_left_comm _ (p.con w u.z _ _), show
    u.denom u.z=p.r u.z*v.t from rfl, F]
  ring

open Fibre47
theorem transfer (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I)
    (hk:1≤ g.k i) (yn:(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
    (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0) (b:K)
    (hit:(u.denom y).eval (BinaryIRSProfile.domain i)*b+(v.u u.z y).eval (BinaryIRSProfile.domain i)=
      (u₀ i+y^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)) :
    val (x.d u.z u.hz.mem).D i b := by
  let a:=BinaryIRSProfile.domain i
  have yh:=(u.good y hy).mem
  let d:=x.d y yh
  obtain ⟨T,tn⟩:=witness d i u.V (by have:=u.size;omega)
  have kt : 1≤ d.D.k i := by rw [d.orders];exact hk
  apply (characterize _ _ _).mpr
  intro B eb
  have e:=congrArg (fun r:K[X]=>r.eval a) (u.tilt hy B T)

  have eh : (p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z)).eval a=0 := by
    rw [x.cform p y yh]
    apply homog47 (receiver d.D i kt)
    rw [d.received,eval_add,eval_mul,eb]
    exact hit
  rw [eval_mul,eval_mul,eval_pow,eval_mul,eval_mul,eh,mul_zero,
     x.cform p y yh, x.cform p u.z u.hz.mem] at e
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero 6 (mul_ne_zero zn yn)) tn)
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthFibreTransport47

-- Source unit FourthFibreRigidity47.lean
section UnitOfFourthFibreRigidity47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
private theorem two_units (hq:q=1∨q=2) {y r:K} (ne:y≠r)
    (A B T:K) (s:A+y^q*B=0) (t:A+r^q*B=0) : A+T^q*B=0 := by
  have n : y^q-r^q≠0 := by
    intro e
    have d:=(zc47_unit hq ne).ne_zero
    apply d
    unfold zc47
    rw [sub_eq_zero.mp e,sub_self]
  have e:(y^q-r^q)*B=0 := by linear_combination s-t
  have b:=(mul_eq_zero.mp e).resolve_left n
  simpa [b] using s

open Fibre47
theorem rigid (x:Pin f w g P Az) (hq:q=1∨q=2)
    {U:Finset K} (sub:U⊆u.V) (large:6≤ U.card)
    (i:I) (hk:1≤ g.k i) (yn:∀y∈U,(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
    (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0) (y₀:K) :
    (u.denom y₀).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)+
      (v.u u.z y₀).eval (BinaryIRSProfile.domain i)=
      (u₀ i+y₀^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i) := by
  let a:=BinaryIRSProfile.domain i
  let b:=fun y:K=>((u₀ i+y^q*u₁ i)*(u.denom u.z).eval a-(v.u u.z y).eval a)/(u.denom y).eval a
  have e (y:K) (h:y∈U) : (u.denom y).eval a*b y+(v.u u.z y).eval a=
      (u₀ i+y^q*u₁ i)*(u.denom u.z).eval a := by
    unfold b
    rw [mul_div_cancel₀ _ (yn y h),sub_add_cancel]
  obtain ⟨R,k,l⟩:=few (x.d u.z u.hz.mem) i
  have sm : U.image b⊆R := by
    intro w h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
    exact l _ (u.transfer x (sub hy) i hk (yn y hy) zn (b y) (e y hy))
  obtain ⟨y,hy,r,hr,ne,m⟩ : ∃y∈U,∃r∈U, y≠r∧b y=b r := by
    by_contra! h
    have inj : Set.InjOn b U := fun y cy r cr m=> Classical.byContradiction fun ne=>h y cy r cr ne m
    have card:=Finset.card_le_card sm
    rw [Finset.card_image_of_injOn inj] at card
    omega
  let c:=b y
  let A:=p.r₀.eval a*v.t.eval a*c+u.z^q*v.V.eval a-u₀ i*(u.denom u.z).eval a
  let B:=p.r₁.eval a*v.t.eval a*c+v.V.eval a-u₁ i*(u.denom u.z).eval a
  have id (t:K) : (u.denom t).eval a*c+(v.u u.z t).eval a=(u₀ i+t^q*u₁ i)*(u.denom u.z).eval a ↔
      A+t^q*B=0 := by
    rw [←sub_eq_zero]
    apply iff_of_eq
    apply congrArg (·=(0:K))
    unfold A B
    change ((p.r₀+C (t^q)*p.r₁)*v.t).eval a*c+((C (u.z^q)+C (t^q))*v.V).eval a-_=_
    simp only [eval_add,eval_mul,eval_C]
    ring
  have t (w:K):=(id w).mpr (two_units hq ne A B w ((id y).mp (e y hy))
    ((id r).mp (by rw [show c=b r from m];exact e r hr)))
  have d:=t u.z
  have vz:v.u u.z u.z=0 := by
    unfold LinearJet.Pencil.Reduced.u
    rw [CharTwo.add_self_eq_zero,zero_mul]
  rw [vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at d
  have zc:=mul_left_cancel₀ zn d
  rw [←zc]
  exact t y₀
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthFibreRigidity47

-- Source unit FourthDetPin47.lean
section UnitOfFourthDetPin47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
def det47 (a b:K) :=
  w.P a*u.denom b+w.P b*u.denom a+v.u a b

def tag47 (a:K) : RatK :=
  (algebraMap K[X] RatK) (u.numer a)/(algebraMap K[X] RatK) (u.denom a)

theorem detspec (a b:K) :
    u.numer a*u.denom b+u.numer b*u.denom a=u.denom u.z*u.det47 a b := by
  let c:=fun r:K=>C (r^q)
  change ((p.r₀+c u.z*p.r₁)*v.t*w.P a+(c u.z+c a)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
      ((p.r₀+c u.z*p.r₁)*v.t*w.P b+(c u.z+c b)*v.V)*((p.r₀+c a*p.r₁)*v.t)=
      (p.r₀+c u.z*p.r₁)*v.t*(w.P a*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c a*p.r₁)*v.t)+(c a+c b)*v.V)
  linear_combination (p.r₀*c u.z+p.r₁*c a*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])

theorem tags {a b:K} (ha:a∈u.V) (hb:b∈u.V) :
    u.tag47 a=u.tag47 b ↔ u.numer a*u.denom b=u.numer b*u.denom a := by
  let i:=algebraMap K[X] RatK
  have inj:Function.Injective i := IsFractionRing.injective K[X] RatK
  unfold tag47
  rw [div_eq_div_iff ((map_ne_zero_iff i inj).mpr (u.dn ha)) ((map_ne_zero_iff i inj).mpr (u.dn hb)),
    ←map_mul,←map_mul]
  exact inj.eq_iff

theorem detne {a b:K} (ha:a∈u.V) (hb:b∈u.V) (e:u.tag47 a≠u.tag47 b) : u.det47 a b≠0 := by
  intro eq
  have t:=u.detspec a b
  rw [eq,mul_zero] at t
  exact e ((u.tags ha hb).mpr ((eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)))

theorem height47 {a:K} (ha:a∈u.V) :
    (u.denom a).natDegree=(p.r u.z).natDegree+v.t.natDegree := by
  rw [denom,natDegree_mul (u.good a ha).rn v.tn,u.same a ha]

theorem detdeg {a b:K} (ha:a∈u.V) (hb:b∈u.V) {D:ℕ}
    (ht:(p.r u.z).natDegree+v.t.natDegree≤ D) (hv:v.V.natDegree≤1048575+D) :
    (u.det47 a b).natDegree≤1048575+D := by
  have e : (v.u a b).natDegree≤1048575+D := by
    change ((C (a^q)+C (b^q))*v.V).natDegree≤_
    rw [←map_add]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact hv)
  unfold det47
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) e
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good a ha).mem) ((u.height47 hb).le.trans ht))
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good b hb).mem) ((u.height47 ha).le.trans ht))
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthDetPin47

-- Source unit FourthScaleResult47.lean
section UnitOfFourthScaleResult47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

namespace S47

def sc (p:K[X][X]) (a:K[X]) (d:ℕ) : K[X][X] := C (a^(d-p.natDegree))*p.scaleRoots a

theorem hsc (D:KerD45Data) (a:K[X]) : sc D.f1 a 4 = D.f1.scaleRoots a := by
  simp [sc,D.f1_natDegree_eq]

theorem unique (p q:K[X][X]) (a:K[X]) (n:a≠0) (d:ℕ) (k:p.natDegree≤ d)
    (e:∀b:K[X],q.eval (a*b)=a^d*p.eval b) : sc p a d=q := by
  apply eq_of_infinite_eval_eq
  have inj:Function.Injective (fun b:K[X]=>a*b):=fun _ _ h=>mul_left_cancel₀ n h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨b,rfl⟩
  change (sc p a d).eval (a*b)=q.eval (a*b)
  rw [e,sc,eval_mul,eval_C,scaleRoots_eval_mul,←mul_assoc,←pow_add,Nat.sub_add_cancel k]

theorem scaled (D:KerD45Data) (a b:K[X]) :
    resultant (taylor b (sc D.f0 a 5)) (taylor b (sc D.f1 a 4)) 5 4 =
      a^20*resultant D.f0 D.f1 5 4 := by
  let k:=5-D.f0.natDegree
  have kx : D.f0.natDegree+k=5 := Nat.add_sub_of_le D.f0_natDegree_le
  rw [hsc,sc,show C (a^(5-D.f0.natDegree))*(D.f0.scaleRoots a)=
    C (a^k)*D.f0.scaleRoots a from rfl,show taylor b (C (a^k)*D.f0.scaleRoots a)=
    C (a^k)*taylor b (D.f0.scaleRoots a) by rw [taylor_mul,taylor_C],resultant_C_mul_left]
  have e:=resultant_taylor (D.f0.scaleRoots a) (D.f1.scaleRoots a) b
  rw [natDegree_taylor,natDegree_taylor,natDegree_scaleRoots,natDegree_scaleRoots,D.f1_natDegree_eq] at e
  have t:=resultant_scaleRoots D.f0 D.f1 a
  rw [natDegree_scaleRoots,natDegree_scaleRoots,D.f1_natDegree_eq] at t
  have c : (taylor b (D.f1.scaleRoots a)).coeff 4=D.f1.coeff 4 := by
    have d:=leadingCoeff_taylor (r:=b) (f:=D.f1.scaleRoots a)
    rw [leadingCoeff_scaleRoots,leadingCoeff,leadingCoeff,natDegree_taylor,natDegree_scaleRoots,
      D.f1_natDegree_eq] at d
    exact d
  rw [←kx,resultant_add_left_deg _ _ _ _ _ (by rw [natDegree_taylor,natDegree_scaleRoots]),
      resultant_add_left_deg D.f0 D.f1 _ _ _ le_rfl,c,e,t,←pow_mul]
  have z : a^(k*4)*a^(D.f0.natDegree*4)=a^20 := by rw [←pow_add];congr 1;omega
  rw [←z]
  ring

end S47

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthScaleResult47

-- Source unit FourthMoveForm47.lean
section UnitOfFourthMoveForm47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace S47
theorem hval (D:KerD45Data) {a:K[X]} (n:a≠0) (b:K[X]) :
    (sc D.f1 a 4).eval b=liftH D b a := by
  let L : K[X][X] := C (D.gj 2)*X^4+C (D.gj 1*a^2)*X^2+C (D.gj 0*a^4)
  have e (x:K[X]) : L.eval x = liftH D x a := by
    simp [L,liftH]
    <;> ring
  rw [unique _ L a n 4 D.f1_natDegree_eq.le (fun x=>by rw [e,←hOne];unfold liftH;ring),e]

theorem fval (D:KerD45Data) {a:K[X]} (n:a≠0) (b:K[X]) :
    (sc D.f0 a 5).eval b=liftF D b a := by
  let L : K[X][X] := C (Mi D 0*a^5)+C (Mi D 1*a^3)*X^2+C (Mi D 2*a)*X^4+
    C ((D.gj 0).derivative*a^4)*X+C ((D.gj 1).derivative*a^2)*X^3+C ((D.gj 2).derivative)*X^5
  have e (x:K[X]) : L.eval x = liftF D x a := by
    simp [L,liftF]
    <;> ring
  rw [unique _ L a n 5 D.f0_natDegree_le (fun x=>by rw [e,←fOne];unfold liftF;ring),e]
end S47

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem homshift {y:K} (hy:y∈u.V) (B:K[X]) :
    j.h u.z*u.denom y*p.con w y (B+v.u u.z y) (u.denom u.z)=
      j.h y*u.denom u.z*p.con w u.z B (u.denom y) := by
  let a:=u.denom y
  let c:=u.denom u.z
  have E:=u.pull y hy B a
  rw [show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_= _;ring,
    show p.r u.z*v.t*a=a*c by change c*a=a*c;ring,p.con_mul,
    show p.xh u.z*p.xh y*p.r y^4*v.t^6=j.h u.z*j.h y*c*a^5 by
      unfold c a LinearJet.Pencil.xh denom;ring] at E
  have n:=mul_ne_zero (j.hn u.z u.hz.mem) (pow_ne_zero 5 (u.dn hy))
  apply mul_left_cancel₀ n
  change j.h u.z*a^5*(j.h u.z*a*_)=j.h u.z*a^5*(j.h y*c*_)
  linear_combination E

theorem hshift {y:K} (hy:y∈u.V) (B:K[X]) :
    p.form y (B+v.u u.z y) (u.denom u.z)=p.form u.z B (u.denom y) := by
  let a:=u.denom y
  have E:=v.form_pull u.z y B a
  rw [show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_= _;ring,
    show p.r u.z*v.t*a=a*u.denom u.z by rw [mul_comm];rfl,
    show p.form y (a*(B+v.u u.z y)) (a*u.denom u.z)=a^4*p.form y (B+v.u u.z y) (u.denom u.z)
      by unfold LinearJet.Pencil.form;ring,←mul_pow] at E
  exact mul_left_cancel₀ (pow_ne_zero 4 (u.dn hy)) E

theorem hbridge (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]) :
    j.h u.z*liftH (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
      j.h y*liftH (x.d u.z u.hz.mem).D B (u.denom y) := by
  rw [←x.hform p,←x.hform p,u.hshift hy]
  ring

def error47 (a b c:K[X]) : K[X][X] :=
  X*C (a.derivative*c)-C (a*b.derivative*c)-C (a*c.derivative)*(X+C b)
theorem fbridge (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]) :
    j.h u.z*(u.denom y*u.denom u.z)*liftF (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
      j.h y*(u.denom y*u.denom u.z)*liftF (x.d u.z u.hz.mem).D B (u.denom y)+
      j.h y*liftH (x.d u.z u.hz.mem).D B (u.denom y)*
        (error47 (u.denom y) (v.u u.z y) (u.denom u.z)).eval B := by
  have E:=u.homshift hy B
  rw [x.cform p y (u.good y hy).mem,x.cform p u.z u.hz.mem,liftC,liftC,derivative_add] at E
  simp only [error47,eval_add,eval_sub,eval_mul,eval_C,eval_X]
  linear_combination E-u.denom y*((B.derivative+(v.u u.z y).derivative)*u.denom u.z+
    (B+v.u u.z y)*(u.denom u.z).derivative)*u.hbridge x hy B
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveForm47

-- Source unit FourthMoveRes47.lean
section UnitOfFourthMoveRes47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open S47

private theorem errd (a b c:K[X]) : (error47 a b c).natDegree≤1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X,add_zero])) ((natDegree_C _).le.trans (by decide))
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_add_le _ _).trans (by simp)

theorem resmove (x:Pin f w g P Az) {y:K} (hy:y∈u.V) :
    (j.h u.z)^9*(p.r u.z)^20*(x.d y (u.good y hy).mem).D.ResY =
      (j.h y)^9*(p.r y)^20*(x.d u.z u.hz.mem).D.ResY := by
  let a:=u.denom y
  let b:=v.u u.z y
  let c:=u.denom u.z
  let J:=j.h u.z
  let I₁:=j.h y
  let T:=a*c
  let d:=(x.d y (u.good y hy).mem).D
  let e:=(x.d u.z u.hz.mem).D
  let f₁:=taylor b (sc d.f0 c 5)
  let h₁:=taylor b (sc d.f1 c 4)
  let f₂:=taylor (0:K[X]) (sc e.f0 a 5)
  let h₂:=taylor (0:K[X]) (sc e.f1 a 4)
  have H : C J*h₁=C I₁*h₂ := by
    apply Polynomial.funext
    intro W
    unfold h₁ h₂
    rw [eval_mul,eval_C,taylor_eval,eval_mul,eval_C,taylor_eval,add_zero,hval _ u.dn0,hval _ (u.dn hy)]
    exact u.hbridge x hy W
  have E : C (J*T)*f₁=C (I₁*T)*f₂+(C I₁*h₂)*error47 a b c := by
    apply Polynomial.funext
    intro W
    unfold f₁ f₂ h₂
    simp only [eval_add,eval_mul,eval_C,taylor_eval,add_zero]
    rw [fval _ u.dn0,fval _ (u.dn hy),hval _ (u.dn hy)]
    exact u.fbridge x hy W
  have hdeg : (C I₁*h₂).natDegree≤4 := by
    unfold h₂
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,natDegree_taylor,hsc,natDegree_scaleRoots,e.f1_natDegree_eq]
  have R : (J*T)^4*J^5*(c^20*d.ResY)=(I₁*T)^4*I₁^5*(a^20*e.ResY) := by
    calc
      _ = resultant (C (J*T)*f₁) (C J*h₁) 5 4 := by
        rw [resultant_C_mul_left,resultant_C_mul_right]
        unfold f₁ h₁ KerD45Data.ResY
        rw [scaled,mul_assoc]
      _ = resultant (C (I₁*T)*f₂) (C I₁*h₂) 5 4 := by
        rw [H,E,resultant_add_mul_left _ _ _ _ _ (Nat.add_le_add_right (errd a b c) 4) hdeg]
      _ = _ := by
        rw [resultant_C_mul_left,resultant_C_mul_right]
        unfold f₂ h₂ KerD45Data.ResY
        rw [scaled,mul_assoc]
  have tn : T≠0:=mul_ne_zero (u.dn hy) u.dn0
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 tn) (pow_ne_zero 20 v.tn))
  change T^4*v.t^20*(J^9*p.r u.z^20*d.ResY)=T^4*v.t^20*(I₁^9*p.r y^20*e.ResY)
  unfold a c denom at R
  linear_combination R

theorem movdiv (x:Pin f w g P Az) {y:K} (hy:y∈u.V)
    (cop:IsCoprime (p.r u.z) (p.xh y)) : p.r u.z^20 ∣ (x.d u.z u.hz.mem).D.ResY := by
  have ct : IsCoprime (p.r u.z^20) ((j.h y)^9*(p.r y)^20) :=
    (cop.of_mul_right_left.pow).mul_right cop.of_mul_right_right.pow
  apply ct.dvd_of_dvd_mul_left
  rw [←u.resmove x hy]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveRes47
