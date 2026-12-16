import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGClose47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGQuot47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftRatio47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftPrimalPark47

-- Source unit FourthGBothFlat47.lean
section UnitOfFourthGBothFlat47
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
theorem bothFlat (hard : f.Hard) (wider : f.Wider) (gready : f.GHard47)
    (hq : q=1∨q=2) (hs : 10000000000≤ S.card) (flat : ∀i,s.T i=0) :
    ∃U : Finset K,∃sub:U⊆S,500000000≤ U.card ∧ (f.restrict sub).Dependent := by
  rcases s.normalizeSquare hq (by omega) flat with ⟨U,sub,large,dep⟩|⟨t,P,n,k⟩
  · exact ⟨U,sub,by omega,dep⟩
  obtain ⟨g⟩ := t.square_of_flat P n k
  obtain ⟨r,⟨l⟩⟩ := g.prepared hard.1 gready hq (by omega)
  obtain ⟨j⟩ := Square.frame l (Finset.card_pos.mp (by omega))
  obtain ⟨U,us,cap,A,an,ad,cut⟩ := j.pick gready hq hs wider
  refine ⟨U,us,cap,?_⟩
  by_contra nd
  obtain ⟨D,dn,dd,dv,du⟩ := t.trimmed_cramer47 us nd A cut
  exact j.close D A dn an dd ad dv du

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGBothFlat47

-- Source unit FourthGReduction47.lean
section UnitOfFourthGReduction47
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

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem gReduction47 (hard : f.Hard) (wider : f.Wider) (gready : f.GHard47)
    (hq : q=1∨q=2) (hs : 10000000000≤ S.card) :
    ∃U : Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Dependent := by
  apply f.spanReduce47 hard hq hs
  intro s flat
  obtain ⟨U,sub,sz,dep⟩:=s.bothFlat hard wider gready hq hs flat
  exact ⟨U,sub,by omega,dep⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGReduction47

-- Source unit FourthAbOp47.lean
section UnitOfFourthAbOp47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

theorem op_L47 (a κ J : K[X]) :
    op a κ J=a*L κ (a*J)+a.derivative^2*J := by
  rw [delta_product]
  unfold L op
  ring

theorem op_scale47 (a κ J E : K[X]) :
    op (a*E) κ (E*J)=E^3*op a κ J := by
  have sq : L κ (E^2)=E.derivative^2 := by rw [L,hasse2_square,derivative_square,mul_zero,add_zero]
  rw [op_L47,op_L47,show a*E*(E*J)=E^2*(a*J) by ring,delta_product,
    sq,derivative_square,zero_mul,add_zero,derivative_mul,add_pow_char _ _ 2]
  linear_combination a^2*E*J*E.derivative^2*CharTwo.two_eq_zero (R:=K[X])

theorem op_square47 (a κ J : K[X]) (flat : L κ a=0) :
    op a κ (J^2)=(a*J).derivative^2 := by
  have sq : L κ (J^2)=J.derivative^2 := by rw [L,hasse2_square,derivative_square,mul_zero,add_zero]
  rw [op_L47,delta_product,flat,sq,derivative_square,zero_mul,mul_zero,derivative_mul,add_pow_char _ _ 2]
  ring

theorem op_H47 (a κ b E l m : K[X]) (en : E≠0) (ln : l≠0)
    (flat : L κ (a*E)=0) (mm : m^2=b*l*E) :
    E*l^2*op a κ (l*b^3)=b^2*(a*l*m).derivative^2 := by
  have rel : E*(l*b^3)=(m*b)^2 := by rw [mul_pow,mm];ring
  have id : l^2*((a*E)*(m*b))=m^2*(a*l*m) := by
    linear_combination - (a*l*m)*mm
  have d := congrArg derivative id
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=m^2),
    derivative_square,zero_mul,zero_add] at d
  have o := op_scale47 a κ (l*b^3) E
  rw [rel,op_square47 _ _ _ flat] at o
  have op := congrArg (fun x : K[X] => x^2) d
  rw [mul_pow,mul_pow,mm,o] at op
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero en ln))
  linear_combination op

theorem op_rel47 (a κ b E l m H G t δ n R : K[X])
    (en : E≠0) (ln : l≠0) (bn : b≠0) (tn : t≠0)
    (flat : L κ (a*E)=0) (mm : m^2=b*l*E)
    (opq : (b*t)^4*(G^4*E)=(H*b*t*(R*t+δ*n))^2*op a κ (l*b^3)) :
    H*(R*t+δ*n)*(a*l*m).derivative = t*E*l*G^2 := by
  have d := op_H47 _ _ _ _ _ _ en ln flat mm
  apply Twin.sq_inj47
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 bn) (pow_ne_zero 2 tn))
  linear_combination -E*l^2*opq - (H*b*t*(R*t+δ*n))^2*d

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbOp47

-- Source unit FourthAbDual47.lean
section UnitOfFourthAbDual47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

theorem dual_factor47 (A β Fp d M γ m h t:K[X]) :
    (A^2*Fp^2+M*β^2*d^2+γ*m*h*t)^2+M*(A*d+β*Fp)^4=
    (A^4+M*β^4)*(Fp^4+M*d^4)+γ^2*m^2*h^2*t^2 := by
  rw [add_pow_char _ _ 2,add_pow_char _ _ 2,
      show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  ring

theorem dual_charge47 (x y M t J:K[X]) (md:IsUnit M.derivative)
    (eq:x^2+M*y^4=t^4*J) : t∣y ∧ t^2∣x := by
  have d0 := congrArg derivative eq
  rw [derivative_add,derivative_square,zero_add,derivative_mul,derivative_fourth,
    mul_zero,add_zero,derivative_mul (f:=t^4),derivative_fourth,zero_mul,zero_add] at d0
  have dl : t^4∣y^4 := md.dvd_mul_left.mp ⟨_,d0⟩
  have dL : t^4∣x^2 := by
    refine ⟨J-M*(Classical.choose dl),?_⟩
    linear_combination eq - M*Classical.choose_spec dl
  rw [show t^4=(t^2)^2 by ring] at dL
  exact ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4≠0)).mp dl,
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp dL⟩

theorem local_congr47 (a b E l m A β γ M t v h Fp d : K[X])
    (md : IsUnit M.derivative)
    (ae : γ^2*a*E=A^4+M*β^4) (be : m^2=b*l*E)
    (jet : t^2*(l*v)=Fp^4+M*d^4)
    (row : t^2 ∣ a*v+b*h^2) :
    t^2∣d^4 ∧ t ∣ A*d+β*Fp ∧ t^2 ∣ A^2*Fp^2+M*β^2*d^2+γ*m*h*t := by
  obtain ⟨P,ep⟩ := row
  have dj := congrArg derivative jet
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_fourth,zero_add,derivative_mul (f:=M),derivative_fourth,mul_zero,add_zero] at dj
  have dd : t^2∣d^4 := md.dvd_mul_left.mp ⟨_,dj.symm⟩
  refine ⟨dd,dual_charge47 (A^2*Fp^2+M*β^2*d^2+γ*m*h*t) (A*d+β*Fp) M t (γ^2*E*l*P) md ?_⟩
  rw [dual_factor47,←ae,←jet,be]
  linear_combination γ^2*E*l*t^2*ep

namespace Parts
variable (p : Parts (s:=s) r)
def FF (z : K) := part p.A (C (z^q))
def BB (z : K) := part p.B (C (z^q))
def dd (z : K) := g.hz z + p.BB z

theorem zw (z : K) :
    r.l*s.wz z=p.FF z^4+Ndom*p.BB z^4 := by
  unfold FF BB wz part zc47
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
  linear_combination p.eq 0+C (z^q)^4*p.eq 1

theorem jet (z : K) :
    g.t^2*(r.l*s.vz z)=p.FF z^4+Ndom*(p.dd g z)^4 := by
  have e := p.zw z
  rw [g.wz_formula] at e
  unfold dd
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,←r.hl] at *
  linear_combination e-r.l*f.H*(g.hz z)^4*CharTwo.two_eq_zero (R:=K[X])

end Parts

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbDual47

-- Source unit FourthAbData47.lean
section UnitOfFourthAbData47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

theorem split_native47 (σ : KerD45Syzygy D) :
    loc (nativeHighSites D)=loc (off σ)*loc (highPlaneSites σ) := by
  have hd : Disjoint (off σ) (highPlaneSites σ) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h g
    exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
  have e : nativeHighSites D=off σ∪highPlaneSites σ := by
    ext x;by_cases g : x∈planeIndices σ <;> simp [nativeHighSites,off,highPlaneSites,g]
  rw [e,loc,Finset.prod_union hd]
  rfl

structure AbRow (g:s.Square) (p:Parts (s:=s) r) (z:K) where
  hz : z∈S
  wide : f.Wide
  D : KerD45Data
  σ : KerD45Syzygy D
  w : Twin σ
  c : Twin.Cool w
  unpaid : ¬ FourthRow47 D
  a : f.a z=D.gj 2
  b : f.H*f.b z=D.gj 1
  q0 : f.c z=D.gj 0
  lh : r.l=loc (low D)
  hh : f.H=loc (off σ)*loc (highPlaneSites σ)
  mh1 : r.M1 z=Mi D 1

theorem abRows47 (wide:f.Wide) (h:f.AbHard47) :
    ∃ r : f.Rich,∀ t : Parts (s:=s) r,∀z∈S,Nonempty (AbRow g t z) := by
  obtain ⟨_,_,u,_,h⟩:=h
  refine ⟨u,?_⟩
  intro t z hz
  obtain ⟨D,σ,⟨w,flat,nop,_,_,_⟩,_,a,b,c,h1,_,_,_,_,hh⟩ := h z hz
  obtain ⟨e⟩:=w.cool flat
  have hq : ¬FourthRow47 D := by
    intro o;apply nop;unfold CrossObjective6430
    right;right;right;right;right;right;right;right;exact o
  have ho := hh.trans (split_native47 σ)
  have lh : u.l=loc (low D) := by
    apply mul_left_cancel₀ f.hn
    rw [u.hl,loc_split σ,ho]
    ring
  exact ⟨⟨hz,wide,D,σ,w,e,hq,a,b,c,lh,ho,h1⟩⟩

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

def A := y.c.α
def β := y.c.β
def m := C y.w.γ*y.c.n
def E := y.w.E
def Q := y.w.q
def Δ := y.w.Δ
def J := loc (off y.σ)^2*(f.a z*r.l*y.c.n).derivative

theorem an : y.A≠0 := y.c.an
theorem bn : y.β≠0 := y.c.bn
theorem mn : y.m≠0 := mul_ne_zero y.w.γn y.c.nn
theorem en : y.E≠0 := y.w.en
theorem qn : y.Q≠0 := y.w.qn
theorem dn : y.Δ≠0 := y.w.dn
theorem dn' : delta y.σ≠0 := delta_nonzero _
theorem low : r.l≠0 := by intro n;exact ndomN (by rw [←r.hl,n,mul_zero])
include y in
theorem b_ne : f.b z≠0 := by
  intro h;apply y.w.m0
  apply mul_left_cancel₀ ndomN
  rw [←y.w.mm,←y.b,h,mul_zero,zero_mul,mul_zero]

theorem mm : y.c.n^2=f.b z*r.l*y.E := by
  rw [y.c.m2,E]
  congr 1
  apply mul_left_cancel₀ ndomN
  rw [←y.w.mm,←y.b,←y.lh,←r.hl]
  ring

theorem aeq : Ndom.derivative*f.a z*y.E=y.A^4+Ndom*y.β^4 := by
  rw [A,β,y.c.a4,E,y.a,y.w.md,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem beq : y.m^2=Ndom.derivative*(f.b z*r.l*y.E) := by
  rw [m,mul_pow,←map_pow,y.w.mg,←y.w.md,y.mm]
theorem qeq : y.Q^2=(f.a z*(f.H*f.b z)).derivative := by rw [y.a,y.b];exact y.w.q2
theorem qmu : y.Q*r.l*y.E=y.c.n*y.A^2 := by rw [y.lh];exact y.c.qh
theorem qd : y.Δ∣y.Q := ⟨_,y.w.qd⟩
theorem dd2 : y.Δ^2=delta y.σ := y.w.dd

theorem first : g.t ∣ y.A*(p.dd g z)+y.β*p.FF z ∧
    g.t^2 ∣ y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+y.m*g.hz z*g.t := by
  have md : IsUnit Ndom.derivative := by
    rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have ae : (C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4 := by
    rw [←map_pow,y.w.mg,←y.w.md,y.aeq]
  have e := s.vz_dvd z y.hz
  rw [g.dn,g.uz_sq] at e
  exact (local_congr47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ md ae y.mm (p.jet g z) e).2
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbData47

-- Source unit FourthAbShift47.lean
section UnitOfFourthAbShift47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

theorem flat_product47 (M a β α κ : K[X]) (μ:K) (mn : μ≠0)
    (mh : hasseDeriv 2 M=κ*M.derivative) (e : C μ*a=α^4+M*β^4) :
    L κ a=0 := by
  apply mul_left_cancel₀ (C_ne_zero.mpr mn)
  rw [mul_zero]
  have z := congrArg (L κ) e
  unfold L at *
  simp only [map_add,hasse2_mul,hasse2_fourth,derivative_mul,derivative_fourth,
    derivative_C,show hasseDeriv 2 (C μ)=0 by simp [hasseDeriv_C],mh,zero_mul,mul_zero,zero_add,add_zero] at z
  linear_combination z + κ*M.derivative*β^4*CharTwo.two_eq_zero (R:=K[X])

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

theorem phase :
    y.J*(y.σ.R*g.t+delta y.σ*g.nz z)=g.t*y.E*Ndom := by
  have d : Ndom.derivative≠0 := by rw [y.w.md];exact C_ne_zero.mpr y.w.mn
  have k : g.κ=y.w.κ := mul_right_cancel₀ d (g.mh.symm.trans y.w.mh)
  have f0 : L g.κ (f.a z*y.E)=0 := by
    apply flat_product47 Ndom _ y.β y.A _ y.w.μ y.w.mn g.mh
    rw [←mul_assoc,←y.w.md,y.aeq]
  have eq := g.op_eq r y.wide z y.hz y.b_ne y.σ y.a y.b y.q0 y.mh1
  rw [k,y.w.oe,←k,twist] at eq
  have d := op_rel47 (f.a z) g.κ _ y.E _ _ _ _ _ _ _ _ y.en
    (low (r:=r)) y.b_ne g.tn f0 y.mm eq
  apply mul_left_cancel₀ f.hn
  rw [J,←r.hl]
  rw [y.hh] at d ⊢
  linear_combination loc (off y.σ)^2*d

theorem jn : y.J≠0 := by
  intro e
  have n := y.phase
  rw [e,zero_mul] at n
  exact (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) n.symm

theorem jd : y.J.derivative=0 := by rw [J,derivative_mul,derivative_square,
    derivative_twice_zero,mul_zero,zero_mul,zero_add]

theorem local_phase :
    delta y.σ*y.J*f.H*g.hz z = g.t*(y.E*Ndom+y.J*(y.σ.R+delta y.σ*f.msg z)) := by
  have e := y.phase
  rw [nz] at e
  linear_combination e - (g.t*y.J*(y.σ.R+delta y.σ*f.msg z))*CharTwo.two_eq_zero (R:=K[X])

def V := part s.V (C (z^q)^4)

theorem vder :
    g.t^2*r.l^4*(part s.V (C (z^q)^4)).derivative=
      Ndom^2*Ndom.derivative*p.FF z^4 := by
  have eq : Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
      (r.l*g.nz z)^4+g.t^2*r.l^4*part s.V (C (z^q)^4) := by
    rw [←p.zw,←r.hl]
    linear_combination r.l^4*g.wz_main z
  rw [show Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
      (Ndom^2*Ndom)*p.FF z^4+(Ndom*p.BB z)^4 by ring] at eq
  have e := congrArg derivative eq
  rw [derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
    add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_fourth,zero_add,derivative_mul (f:=g.t^2*r.l^4),
    derivative_mul (f:=g.t^2),derivative_square,derivative_fourth,mul_zero,zero_mul,
    zero_add,zero_mul,zero_add] at e
  exact e.symm

theorem residue :
    delta y.σ*(Mi y.D 2*part s.V (C (z^q)^4)+Mi y.D 1*(g.nz z)^2+g.t^2*Mi y.D 0)=
    f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative := by
  have e : y.D.gj 2*y.σ.R*part s.V (C (z^q)^4)+y.D.gj 1*y.σ.R*(g.nz z)^2 =
       g.t^2*(y.D.gj 0*y.σ.R) := by
    rw [←y.a,←y.b,←y.q0]
    linear_combination y.σ.R*g.row_actual_v z y.hz
  have de := congrArg derivative e
  rw [derivative_add,derivative_mul,syzygy_derivative,derivative_mul (f:=y.D.gj 1*y.σ.R),
    syzygy_derivative,derivative_square,mul_zero,add_zero,derivative_mul (f:=g.t^2),
    derivative_square,zero_mul,zero_add,syzygy_derivative] at de
  rw [y.a]
  unfold Mi delta
  linear_combination -de+(y.σ.p.comp (X^2)*((y.D.Pj 2).comp (X^2)*part s.V (C (z^q)^4)+(y.D.Pj 1).comp (X^2)*(g.nz z)^2))*CharTwo.two_eq_zero (R:=K[X])
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbShift47

-- Source unit FourthAbCost47.lean
section UnitOfFourthAbCost47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

structure Root4 where
  l : K[X]
  m : K[X]
  ln : l.natDegree<4
  eq : Ndom=l+m^4
theorem root4 : Nonempty Root4 := by
  obtain ⟨l,m,_,ln,_,eq⟩:=native_locator_power_split 2 (by decide)
  exact ⟨⟨l,m,ln,eq⟩⟩

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

def u (k : Root4) := y.A+k.m*y.β
theorem lo (k : Root4) :
    Ndom.derivative*f.a z*y.E=y.u k^4+k.l*y.β^4 := by
  rw [y.aeq,u,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,k.eq];ring

theorem acaps :
    (f.a z).natDegree≤305940 ∧ r.l.natDegree≤9094 ∧ y.E.natDegree≤12113 ∧
    (Twin.core47 (f.a z)).natDegree≤20009 ∧
    (Twin.core47 (f.a z)).natDegree+2*y.E.natDegree≤25933 ∧ cost y.D≤305940 := by
  obtain ⟨_,c,e,l,_,t,_,g,_⟩:=y.w.guard47 y.unpaid
  rw [y.a,y.lh]
  exact ⟨(degABC _).1.trans t,l,e,c,g,t⟩

theorem mcaps :
    y.m.natDegree≤160336 ∧ y.J.natDegree≤ y.m.natDegree+330167 ∧
    2*y.Δ.natDegree+over47 y.σ≤616952 := by
  obtain ⟨a,l,e,_,_,t⟩:=y.acaps
  have sm := y.w.deg_m
  have m := congrArg natDegree y.c.m2
  rw [natDegree_pow,natDegree_mul y.w.m0 y.w.en] at m
  have mn : y.m.natDegree=y.c.n.natDegree := by rw [AbRow.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
  have o := y.w.off_bound
  have j := natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
  change y.J.natDegree≤_ at j
  rw [natDegree_pow] at j
  have s := natDegree_derivative_le (f.a z*r.l*y.c.n)
  have x := natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
  have x2 := natDegree_mul_le (p:=f.a z) (q:=r.l)
  have d := y.w.cap.syz
  rw [←y.lh,←y.dd2,natDegree_pow] at d
  rw [←y.lh] at sm
  have hh := y.w.cap.high
  have hr := y.w.cap.raw
  have hs := y.w.cap.short
  rw [←y.lh,←y.dd2,natDegree_pow] at hr
  rw [←y.lh] at hs
  have aa := (degABC y.D).1
  rw [←y.a] at aa
  unfold E at e
  omega

theorem bcaps (k : Root4) :
    (y.u k).natDegree≤79514 ∧ y.β.natDegree≤79514 ∧
    4*y.A.natDegree=2097152+4*y.β.natDegree := by
  obtain ⟨a,_,e,_⟩:=y.acaps
  have b : y.β^4=(f.a z*y.E).derivative := by
    rw [y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
  have bd : 4*y.β.natDegree≤318053 := by
    rw [←natDegree_pow,b]
    exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add a e))
  have dn : Ndom.derivative.natDegree=0 := by rw [y.w.md,natDegree_C]
  have s : (Ndom.derivative*f.a z*y.E).natDegree≤318053 := by
    refine natDegree_mul_le.trans (Nat.add_le_add (show (Ndom.derivative*f.a z).natDegree≤305940 from ?_) e)
    exact natDegree_mul_le.trans (by rw [dn,zero_add];exact a)
  have v := ab_small _ _ _ y.aeq (s.trans (by decide)) y.bn
  have lo : y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4 := by
    rw [y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have u := natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
  rw [←lo,natDegree_pow] at u
  have h := natDegree_mul_le (p:=k.l) (q:=y.β^4)
  rw [natDegree_pow] at h
  have l := k.ln
  exact ⟨by omega,by omega,v.2⟩

theorem cgdiv {F:Type*} [Field F] {a b e:F[X]} (d0:e∣a*b) (d1:e∣a.derivative*b) :
    e∣Twin.core47 a*b := by
  rw [Twin.core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm a,
        mul_right_comm a.derivative]
  exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
theorem cgdvd {F:Type*} [Field F] (a:F[X]) : Twin.core47 a∣a := EuclideanDomain.gcd_dvd_left _ _
theorem cgne {F:Type*} [Field F] {a:F[X]} (an:a≠0) : Twin.core47 a≠0 := by
  intro n
  exact an (zero_dvd_iff.mp (n ▸ cgdvd a))

theorem ldiv (k : Root4) (e:K[X]) (da:e∣y.u k) (db:e∣y.β) : e.natDegree≤6483 := by
  obtain ⟨_,_,_,_,cap,_⟩:=y.acaps
  have u : IsUnit Ndom.derivative := by rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have d : e^4∣f.a z*y.E := u.dvd_mul_left.mp (by
    rw [←mul_assoc,y.lo k];exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _))
  have dd : e^4∣(f.a z*y.E).derivative := by
    obtain ⟨a,ea⟩:=d
    rw [ea,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have s0 : e^4∣(f.a z).derivative*y.E^2 := by
    have := dvd_sub (dvd_mul_of_dvd_right dd y.E) (dvd_mul_of_dvd_left d y.E.derivative)
    rw [derivative_mul,show y.E*((f.a z).derivative*y.E+f.a z*y.E.derivative)-
      f.a z*y.E*y.E.derivative=(f.a z).derivative*y.E^2 by ring] at this
    exact this
  have s1 : e^4∣f.a z*y.E^2 := by rw [pow_two,←mul_assoc];exact dvd_mul_of_dvd_left d _
  have t := cgdiv s1 s0
  have cn := cgne (f.an z y.hz)
  have h := natDegree_le_of_dvd t (mul_ne_zero cn (pow_ne_zero _ y.en))
  rw [natDegree_mul cn (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow] at h
  omega
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbCost47

-- Source unit FourthAbOver47.lean
section UnitOfFourthAbOver47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

theorem rd :
    y.σ.R.natDegree≤2*y.Δ.natDegree+1048575+over47 y.σ := by
  have e := congrArg natDegree y.dd2
  rw [natDegree_pow] at e
  unfold over47
  norm_num [wY] at *
  omega

theorem qbound (k : Root4) :
    2*y.m.natDegree+4*y.β.natDegree+over47 y.σ≤2*(cost y.D+r.l.natDegree+y.E.natDegree) := by
  obtain ⟨a,l,e,_,_,t⟩:=y.acaps
  obtain ⟨_,_,u⟩:=y.bcaps k
  have q := congrArg natDegree y.qmu
  rw [natDegree_mul (mul_ne_zero y.qn (low (r:=r))) y.en,natDegree_mul y.qn (low (r:=r)),
    natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
  have mn : y.m.natDegree=y.c.n.natDegree := by rw [m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
  have cb : 2*y.Q.natDegree+over47 y.σ≤2097152+2*cost y.D := by
    obtain ⟨a,b,c⟩:=degABC y.D
    by_cases h : over47 y.σ=0
    · have hq := natDegree_derivative_le (y.D.gj 2*y.D.gj 1)
      rw [←y.w.q2,natDegree_pow] at hq
      have g := natDegree_mul_le (p:=y.D.gj 2) (q:=y.D.gj 1)
      unfold Q
      norm_num [wY] at b
      omega
    have rr : y.σ.R≠0 := by intro n;apply h;rw [over47,n,natDegree_zero];omega
    have r0 : y.σ.R.natDegree=(delta y.σ).natDegree+1048575+over47 y.σ := by
      unfold over47 at *
      norm_num [wY] at *
      omega
    have op : y.Q^2*y.σ.R=delta y.σ*(y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2) := by
      rw [Q,y.w.q2,derivative_mul]
      have h1 := syzygy_derivative y.σ 1
      have h2 := syzygy_derivative y.σ 2
      rw [derivative_mul] at h1 h2
      unfold delta Mi
      linear_combination y.D.gj 2*h1+y.D.gj 1*h2-y.D.gj 2*y.D.gj 1*y.σ.R.derivative*CharTwo.two_eq_zero (R:=K[X])
    have db := natDegree_mul_le (p:=delta y.σ) (q:=y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2)
    rw [←op,natDegree_mul (pow_ne_zero _ y.qn) rr,natDegree_pow] at db
    have d := natDegree_add_le (y.D.gj 2*Mi y.D 1) (y.D.gj 1*Mi y.D 2)
    have d1 := natDegree_mul_le (p:=y.D.gj 2) (q:=Mi y.D 1)
    have d2 := natDegree_mul_le (p:=y.D.gj 1) (q:=Mi y.D 2)
    have b1:=y.D.two_mul_natDegree_Pj_le 1
    have b2:=y.D.two_mul_natDegree_Pj_le 2
    norm_num [Mi,natDegree_comp_X_sq,wY,cost] at db d1 d2 d a b t b1 b2 ⊢
    omega
  omega

theorem joint (k : Root4) :
    2*y.Δ.natDegree+over47 y.σ≤602225 ∧
    2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree≤
    2415209+2*y.E.natDegree := by
  have short := y.w.cap.short
  have v := (y.w.guard47 y.unpaid).2.2.2.2.1
  have l := y.w.cap.syz
  rw [←y.lh,←y.dd2,natDegree_pow] at l
  rw [←y.lh] at short
  have a := (degABC y.D).1
  rw [←y.a] at a
  have m := y.qbound k
  have mn : y.m.natDegree=y.c.n.natDegree := by rw [AbRow.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
  have j := natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
  change y.J.natDegree≤_ at j
  rw [natDegree_pow] at j
  have s := natDegree_derivative_le (f.a z*r.l*y.c.n)
  have x := natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
  have x2 := natDegree_mul_le (p:=f.a z) (q:=r.l)
  constructor <;> omega

theorem big {B : ℕ} (k : Root4) (ud : 2*(g.nz z).natDegree+B+2*r.l.natDegree≤3320908) :
    (1048577+y.E.natDegree≤ y.J.natDegree+2*y.Δ.natDegree+over47 y.σ ∧
       4*y.β.natDegree+over47 y.σ≤318056) ∨
    (873396+2*(g.t.natDegree+r.l.natDegree)+B+2*y.E.natDegree≤2*y.J.natDegree+4*y.Δ.natDegree) := by
  have d := natDegree_mul_le (p:=y.J) (q:=y.σ.R*g.t+delta y.σ*g.nz z)
  rw [y.phase,natDegree_mul (mul_ne_zero g.tn y.en) ndomN,
    natDegree_mul g.tn y.en,locator_degree] at d
  have a := natDegree_add_le (y.σ.R*g.t) (delta y.σ*g.nz z)
  have b := natDegree_mul_le (p:=y.σ.R) (q:=g.t)
  have c := natDegree_mul_le (p:=delta y.σ) (q:=g.nz z)
  rw [←y.dd2,natDegree_pow] at c
  rw [←y.dd2] at a d
  have r:=y.rd
  have w:=y.joint k
  omega
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbOver47

-- Source unit FourthAbNumeric47.lean
section UnitOfFourthAbNumeric47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

structure Measure (t B j d o β m w : ℤ) : Prop where
  nn : 0≤ o ∧ 0≤ B ∧ 0≤ w ∧ 0≤ m
  tcap : 2*t+B≤1223760
  bcap : B≤194000
  dcap : 2*d+o≤602225
  bdcap : β≤79514
  wcap : 4*w+873396+B≤2*t
  lower : (1048577+m≤ j+2*d+o ∧ 4*β+o≤318056) ∨ 873396+2*t+B+2*m≤2*j+4*d

theorem measure_stage1 {t B j d o β m w : ℤ} (h : Measure t B j d o β m w) :
    2*(2*79514+2*β)+B+4*w+62093< j+2*d := by
  obtain ⟨_,_,_,_,_,_,_⟩:=h
  omega

theorem measure_stage2 {t B j d o β m w : ℤ} (h : Measure t B j d o β m w) :
    4*(79514+β)+3*B+4*w+315000+2*m<2*j+2*d := by
  obtain ⟨_,_,_,_,_,_,_⟩:=h
  omega

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbNumeric47

-- Source unit FourthAbRoot47.lean
section UnitOfFourthAbRoot47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

theorem local_scale47 (a b l t d Fp M h v L0 : K[X]) (tn:t≠0)
    (jet : t^2*(l*v)=Fp^4+M*d^4) (row : t^2∣a*v+b*h^2)
    (fdiv : t∣L0*Fp) (ddiv : t∣L0*d) : t^2∣l*b*L0^4*h^2 := by
  have dv : t^2∣l*v*L0^4 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
    rw [←mul_assoc,jet,show t^2*t^2=t^4 by ring,
      show (Fp^4+M*d^4)*L0^4=(L0*Fp)^4+M*(L0*d)^4 by ring]
    exact dvd_add (pow_dvd_pow_of_dvd fdiv _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ddiv _) _)
  have := dvd_sub (dvd_mul_of_dvd_left row (l*L0^4)) (dvd_mul_of_dvd_left dv a)
  rw [show (a*v+b*h^2)*(l*L0^4)-l*v*L0^4*a=l*b*L0^4*h^2 by ring] at this
  exact this

variable {F:Type*} [Field F] (i : K →+* F) (x : F)

theorem high_charge47 (x1 x2 z1 z2 w:K[X]) (x1n:x1≠0) (z1n:z1≠0)
    (eq : x1*x2=z1*(z2+w)) (z2n:z2≠0)
    (wx : At4 i x w (v4 i x z2+1)) :
    x2≠0 ∧ v4 i x x1+v4 i x x2=v4 i x z1+v4 i x z2 := by
  have u : z2+w≠0 := by
    intro e
    have d := (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
    rw [d] at wx
    exact (by have := wx z2n;omega)
  have n : x2≠0 := right_ne_zero_of_mul (eq.symm ▸ mul_ne_zero z1n u)
  have v : v4 i x (z2+w)=v4 i x z2 := by
    by_cases wn : w=0
    · rw [wn,add_zero]
    have b := wx wn
    rw [(vtri i x u z2n wn rfl).2 (by omega)]
    omega
  rw [←vmul i x x1n n,eq,vmul i x z1n u,v]
  exact ⟨n,rfl⟩

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

theorem j_even : v4 i x y.J%2=0 := by
  obtain ⟨a,b⟩:=(derivative_eq_zero_iff_sq _).mp y.jd
  have n : a≠0 := fun h=>y.jn (by rw [b,h,zero_pow (by decide : 2≠0)])
  rw [b,vpow i x n]
  omega

theorem hcharge (high : v4 i x Ndom+v4 i x y.E< v4 i x y.J) :
    g.hz z≠0 ∧ v4 i x g.t+v4 i x y.E+v4 i x r.l=
      2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z) := by
  have e := y.local_phase
  have a : At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1) := by
    rw [vmul i x y.en ndomN]
    exact ((a4 i x y.J).mul (a40 i x _)).weaken (by omega)
  obtain ⟨n,b⟩ := high_charge47 i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
    g.tn e (mul_ne_zero y.en ndomN) a
  rw [vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
    ←y.dd2,vpow i x y.dn,vmul i x y.en ndomN,←r.hl,vmul i x f.hn (low (r:=r))] at b
  exact ⟨n,by omega⟩

theorem high (high : v4 i x Ndom+v4 i x y.E< v4 i x y.J)
    {L0:K[X]} (ln:L0≠0)
    (fd:g.t∣L0*p.FF z) (dd:g.t∣L0*p.dd g z) :
    2*v4 i x y.J + 4*v4 i x y.Δ ≤
      4*v4 i x L0 + v4 i x (f.b z) + 2*v4 i x y.E + 3*v4 i x r.l := by
  obtain ⟨hn,hc⟩:=y.hcharge i x high
  have e := s.vz_dvd z y.hz
  rw [g.dn,g.uz_sq] at e
  have div := local_scale47 _ _ _ _ _ _ _ _ _ _ g.tn (p.jet g z) e fd dd
  have l := low (r:=r)
  have d := vdvd i x (mul_ne_zero (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln))
    (pow_ne_zero _ hn)) div
  rw [vpow i x g.tn,vmul i x (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln)) (pow_ne_zero _ hn),
    vmul i x (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln),vmul i x l y.b_ne,vpow i x ln,vpow i x hn] at d
  omega
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbRoot47

-- Source unit FourthAbMove47.lean
section UnitOfFourthAbMove47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

variable {F:Type*} [Field F] (i : K →+* F) (x : F)

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

theorem vmn : v4 i x y.m=v4 i x y.c.n := by rw [m,vmul i x y.w.γn y.c.nn,vconst,zero_add]

theorem vmb : 2*v4 i x y.m=v4 i x (f.b z)+v4 i x r.l+v4 i x y.E := by
  have e := congrArg (v4 i x) y.mm
  rw [vpow i x y.c.nn,vmul i x (mul_ne_zero y.b_ne (low (r:=r))) y.en,
    vmul i x y.b_ne (low (r:=r)),←y.vmn i x] at e
  exact e

theorem vqa : 4*v4 i x y.A+v4 i x (f.b z) =
    v4 i x (f.a z*(f.H*f.b z)).derivative+v4 i x r.l+v4 i x y.E := by
  have e := congrArg (v4 i x) y.qmu
  rw [vmul i x (mul_ne_zero y.qn (low (r:=r))) y.en,vmul i x y.qn (low (r:=r)),
    vmul i x y.c.nn (pow_ne_zero _ y.an),vpow i x y.an,←y.vmn i x] at e
  rw [←y.qeq,vpow i x y.qn]
  have := y.vmb i x
  omega

theorem va : v4 i x (f.a z) + v4 i x y.m ≤ v4 i x y.J + 1 := by
  have u := ((a40 i x (loc (off y.σ)^2)).mul
    (((a4 i x (f.a z)).mul (a40 i x r.l)).mul (a4 i x y.c.n)).deriv)
  rw [y.vmn i x];have h := u y.jn;unfold J;omega

theorem vj : v4 i x y.J≤ v4 i x g.t+v4 i x y.E+v4 i x Ndom := by
  have dv : y.J∣g.t*y.E*Ndom := ⟨_,y.phase.symm⟩
  have h := vdvd i x (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) dv
  rw [vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at h;exact h

theorem moving_defect (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ) :
    v4 i x (f.a z)+v4 i x y.σ.R≤3*v4 i x y.E := by
  have d2 : 0< v4 i x (delta y.σ) := by rw [←y.dd2,vpow i x y.dn];omega
  obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
  have ar := vparity i x y.σ d2
  rw [←y.a] at ar
  have a:= y.va i x
  have j:= y.vj i x
  have m:=vnn i x y.m
  have n:=vnn i x (f.a z)
  have e:=vnn i x y.E
  by_cases ep : 0< v4 i x y.E
  · omega
  by_contra! h
  have ss : v4 i x (f.a z)=1 ∧ v4 i x y.m=0 := by omega
  have f0 := congrArg (v4 i x) r.hl
  rw [vmul i x f.hn (low (r:=r))] at f0
  have mv := y.vmb i x
  have f1 := vnn i x f.H
  have l := vnn i x r.l
  have pn : f.a z*(f.H*f.b z)≠0 := mul_ne_zero (f.an z y.hz) (mul_ne_zero f.hn y.b_ne)
  have one : v4 i x (f.a z*(f.H*f.b z))=1 := by
    rw [vmul i x (f.an z y.hz) (mul_ne_zero f.hn y.b_ne),vmul i x f.hn y.b_ne]
    omega
  have qv := vdvd i x y.qn y.qd
  have qe : (f.a z*(f.H*f.b z)).derivative≠0 := by rw [←y.qeq];exact pow_ne_zero _ y.qn
  have op : 0< v4 i x (f.a z*(f.H*f.b z)).derivative := by rw [←y.qeq,vpow i x y.qn];omega
  have more := (vtwo i x pn).mpr ⟨(vroot i x pn).mp (by omega),(vroot i x qe).mp op⟩
  omega

theorem move_div : delta y.σ∣f.a z*y.σ.R*(Ndom^2*p.FF z^4) := by
  have un : IsUnit Ndom.derivative := by rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  apply un.dvd_mul_left.mp
  rw [show Ndom.derivative*(f.a z*y.σ.R*(Ndom^2*p.FF z^4))=
    g.t^2*r.l^4*(f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative) by
      linear_combination -(f.a z*y.σ.R)*(vder (g:=g) (p:=p) (z:=z))]
  rw [←y.residue]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem moving (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0) :
    2*v4 i x y.Δ ≤ 4*v4 i x (p.FF z)+3*v4 i x y.E := by
  by_cases d : 0< v4 i x y.Δ
  case neg => have := vnn i x (p.FF z);have h := vnn i x y.E;omega
  have r := (dR_mul i x y.σ (by rw [←y.dd2,vpow i x y.dn];omega)).1
  have an := f.an z y.hz
  have mn := pow_ne_zero 2 ndomN
  have ff := pow_ne_zero 4 fn
  have a := vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.move_div
  rw [←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
      vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
  have h := y.moving_defect i x nt nm d
  omega
end AbRow

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbMove47

-- Source unit FourthAbInvariant47.lean
section UnitOfFourthAbInvariant47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

theorem inv_row47 (a b c t n v P Q R : K[X])
    (row : a*v+b*n^2=t^2*c)
    (p : P^2=(a*c).derivative)
    (q : Q^2=(a*b).derivative)
    (r : R^2=(b*c).derivative) :
    t^4*(P^2+Q*R)^2=Q^4*(n^4+t^2*v)+Q^2*a*b*t^2*v.derivative+a^4*v.derivative^2 := by
  have E1 : (a*b)*n^2+a^2*v=t^2*(a*c) := by linear_combination a*row
  have E2 : (a*b)*v+b^2*n^2=t^2*(b*c) := by linear_combination b*row
  have e1 := congrArg derivative E1
  have e2 := congrArg derivative E2
  rw [derivative_add,derivative_mul (f:=a*b),←q,derivative_square,mul_zero,add_zero,
    derivative_mul (f:=a^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,←p] at e1
  rw [derivative_add,derivative_mul (f:=a*b),←q,derivative_mul (f:=b^2),
    derivative_square,derivative_square,zero_mul,mul_zero,zero_add,add_zero,
    derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,←r] at e2
  have E := congrArg (fun x:K[X]=>x^2) e1
  change (Q^2*n^2+a^2*v.derivative)^2=(t^2*P^2)^2 at E
  rw [add_pow_char _ _ 2] at E
  rw [add_pow_char _ _ 2]
  linear_combination -E-Q^2*t^2*e2

theorem inv_pure47 (a b t N W V Fp A G μ q l H : K[X]) (nn:N≠0)
    (hl : H*l=N) (Wf : l*W=Fp^4)
    (jet : t^2*l^4*V=N^2*μ*Fp^4)
    (id : t^4*(H^2*A)^2=q^4*(H^3*W)+q^2*a*(H*b)*t^2*V+a^4*V^2)
    (qq : (q*l)^2=μ*a*(b*l)+N*G^2) :
    (t^4*l^2*A)^2=(q*l*G*Fp^2*t^2)^2+μ^2*a^4*Fp^8 := by
  have x : t^4*l^8*(H^3*W)=t^4*l^4*N^3*Fp^4 := by rw [←hl,←Wf];ring
  have y : t^4*l^8*(q^2*a*(H*b)*t^2*V)=t^4*l^3*q^2*a*b*N^3*μ*Fp^4 := by
    rw [←hl] at jet ⊢
    linear_combination t^4*l^4*q^2*a*(H*b)*jet
  have y2 : t^4*l^8*V^2=N^4*μ^2*Fp^8 := by
    rw [show t^4*l^8*V^2=(t^2*l^4*V)^2 by ring,jet];ring
  have e : (q*l)^2+μ*a*(b*l)=N*G^2 := by
    rw [qq,add_comm (μ*a*(b*l)),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z : l^8*H^4=l^4*N^4 := by rw [←hl];ring
  apply mul_left_cancel₀ (pow_ne_zero 4 nn)
  linear_combination t^4*l^8*id+q^4*x+y+a^4*y2-t^8*A^2*z+
    (q*l)^2*t^4*N^3*Fp^4*e

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbInvariant47

-- Source unit FourthAbParts47.lean
section UnitOfFourthAbParts47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

include g in
theorem wz_ne47 (z:K) (hz:z∈S) : s.wz z≠0 := by
  intro n
  apply f.noRoot z hz (g.nz z) _ g.tn
  rw [g.row_actual z hz,n,mul_zero]
namespace Parts

theorem zw_small (z:K) : (r.l*s.wz z).natDegree≤421740 := by
  have b := part_deg s.W_deg (z^q) 4
  have h : s.wz z=part s.W (C (z^q)^4) := by
    rw [wz,zc47,←pow_mul]
  rw [h];exact natDegree_mul_le.trans (Nat.add_le_add r.ld b)

include g in
theorem fn (z:K) (hz:z∈S) : p.FF z≠0 := by
  by_cases n:p.BB z=0
  · intro a
    have d : r.l*s.wz z≠0 := mul_ne_zero (AbRow.low (r:=r)) (wz_ne47 (g:=g) z hz)
    apply d;rw [p.zw,n,a];simp
  · exact (ab_small _ _ _ (p.zw z) (zw_small z) n).1

theorem fd (z:K) : g.t∣(p.FF z)^2 := by
  rw [FF,part,add_pow_char _ _ 2,mul_pow]
  exact dvd_add (p.adiv g _) (dvd_mul_of_dvd_right (p.adiv g _) _)

include g in
theorem pair (z y:K) : p.FF z*p.BB y=p.FF y*p.BB z := by
  unfold FF BB part
  linear_combination (C (y^q)-C (z^q))*p.pair_AB g 0 1

end Parts
theorem pure_impossible47 (T A0 l Fq μ a G Q:K[X])
    (tn:T≠0) (gn:G≠0) (qn:Q≠0) (fn:Fq≠0) (vd:T∣Fq^2)
    (fd:4*Fq.natDegree≤421740) (ad:a.natDegree≤305940) (ld:l.natDegree≤9094)
    (cap:A0.natDegree≤616952) (md:μ.natDegree=0)
    (qd:Q.natDegree=1048576+G.natDegree)
    (e:(T^4*l^2*A0)^2=(Q*G*Fq^2*T^2)^2+μ^2*a^4*Fq^8) : False := by
  have eq : (Q*G*Fq^2*T^2)^2=(T^4*l^2*A0)^2+μ^2*a^4*Fq^8 := by
    rw [e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have v := natDegree_add_le ((T^4*l^2*A0)^2) (μ^2*a^4*Fq^8)
  rw [←eq,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero qn gn) (pow_ne_zero _ fn))
    (pow_ne_zero _ tn),natDegree_mul (mul_ne_zero qn gn) (pow_ne_zero _ fn),
    natDegree_mul qn gn,natDegree_pow,natDegree_pow,natDegree_pow] at v
  have t := natDegree_le_of_dvd vd (pow_ne_zero _ fn)
  have h := natDegree_mul_le (p:=T^4*l^2) (q:=A0)
  have h0 := natDegree_mul_le (p:=T^4) (q:=l^2)
  have h1 := natDegree_mul_le (p:=μ^2*a^4) (q:=Fq^8)
  have h2 := natDegree_mul_le (p:=μ^2) (q:=a^4)
  simp only [natDegree_pow] at t h0 h1 h2
  omega

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbParts47

-- Source unit FourthAbFibre47.lean
section UnitOfFourthAbFibre47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace AbRow
variable {g : s.Square} {p : Parts (s:=s) r} {z : K}
variable (y : AbRow g p z)

def orig := delta y.σ*loc (off y.σ)^2*y.w.C0
theorem opcap : y.orig.natDegree≤616952 := by
  obtain ⟨_,l,_,_,_,t⟩:=y.acaps
  have sh := y.w.cap.short
  rw [←y.lh] at sh
  have v := (y.w.guard47 y.unpaid).2.2.2.2.1
  have b:=y.w.cd
  rw [←y.lh] at b
  have a:=natDegree_mul_le (p:=delta y.σ*loc (off y.σ)^2) (q:=y.w.C0)
  have c:=natDegree_mul_le (p:=delta y.σ) (q:=loc (off y.σ)^2)
  rw [natDegree_pow] at c
  unfold orig
  omega

include y in
theorem bb : p.BB z≠0 := by
  intro b
  have fn:=p.fn g z y.hz
  have w : r.l*s.wz z=p.FF z^4 := by rw [p.zw,b,zero_pow (by decide : 4≠0),mul_zero,add_zero]
  have fd:=Parts.zw_small (s:=s) (r:=r) z
  rw [w,natDegree_pow] at fd
  have eq := inv_row47 (f.a z) (f.H*f.b z) (f.c z) g.t (g.nz z)
    (part s.V (C (z^q)^4)) y.w.p y.w.q y.w.r (g.row_actual_v z y.hz)
    (by rw [y.a,y.q0];exact y.w.p2) (by rw [y.a,y.b];exact y.w.q2)
    (by rw [y.b,y.q0];exact y.w.r2)
  have ck : y.w.p^2+y.w.q*y.w.r=f.H^2*y.orig := by rw [y.w.ck,y.hh,orig];ring
  rw [ck,←g.wz_main z] at eq
  have mb : y.w.m=f.b z*r.l := by
    apply mul_right_cancel₀ y.w.en
    rw [←y.c.m2,y.mm,E]
  have qq : (y.w.q*r.l)^2=Ndom.derivative*f.a z*(f.b z*r.l)+Ndom*y.w.g^2 := by
    rw [y.w.md,y.a,←mb,y.lh,y.w.qq]
  have iv:=inv_pure47 _ _ _ _ _ _ _ _ _ _ _ _ _ ndomN r.hl w
    (vder (g:=g) (p:=p) (z:=z)) eq qq
  obtain ⟨a,l,_⟩:=y.acaps
  exact pure_impossible47 g.t y.orig r.l (p.FF z) Ndom.derivative (f.a z) y.w.g y.w.Q
    g.tn y.w.gn y.w.nQ fn (p.fd g z) fd a l y.opcap (by rw [y.w.md,natDegree_C])
    (y.w.deg_Q y.w.gn) (by rw [Twin.Q,←y.lh];exact iv)
end AbRow
namespace Parts
include g
theorem tmin {z:K} (y:AbRow g p z) : 828556≤2*g.t.natDegree := by
  by_contra! h
  have b (j:Fin 2) : p.B j=0 := by by_contra n;have:=p.degree_B g j n;omega
  apply y.bb
  simp [BB,part,b]
theorem bd {z:K} (y:AbRow g p z) (j:Fin 2) :
    4*(p.B j).natDegree+828556≤2*g.t.natDegree := by
  by_cases n:p.B j=0
  · rw [n,natDegree_zero];exact p.tmin g y
  · exact p.degree_B g _ n
theorem bdz {z:K} (y:AbRow g p z) :
    4*(p.BB z).natDegree+828556≤2*g.t.natDegree := by
  have b := natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
  have t := natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
  rw [natDegree_C] at t
  have b0:=p.bd g y 0
  have b1:=p.bd g y 1
  unfold BB part
  omega
theorem fdz {z:K} (y:AbRow g p z) : (p.FF z).natDegree≤626884 := by
  have a := (ab_small _ _ _ (p.zw z) (zw_small z) y.bb).2
  have b := p.bdz g y
  have t := g.td
  omega
end Parts

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbFibre47
