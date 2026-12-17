import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxBrightAll51
import ProximityPrize.SubmissionBinaryLower.FourthJetAxis49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

structure Scene (v:Curve K) (cap:ℕ) (h f:BiPoly K) where
  y:K
  plane:Plane51 h f
  root:∀a:K[X],a.derivative=0→∃z,a=z^2
  qf:bcut (v.f-f.comp (C (C y)+X)) (8*cap+100)
  qh:bcut (v.h-h.comp (C (C y)+X)) (8*cap+100)

namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)

def point:=C a.y+s.P

theorem ref {y0:K} (p:K[X]) (k:ℕ) (A B:BiPoly K) (w:ℕ)
    (e:bcut (A-B.comp (C (C y0)+X)) w):
    bcut (A.comp (C p+C (X^k)*X)-chart (C y0+p) k B) w:=by
  have eq:=e.comp (C p+C (X^k)*X)
  rw [sub_comp,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,←map_add] at eq
  exact eq

omit [CharP K 2] in
theorem keep {A:BiPoly K} (e:bcut (A-chart P k B) m) (x:bcut A m):
    order P k m B:=by
  rw [order,map_pow]
  exact (dvd_sub_right x).mp e

theorem gauge (j:ℕ) (jp:0< j) (jb:j≤ cap+1):
    Gauge h f (a.point s) j (s.M j):=by
  let z:BiPoly K:=C ((X:K[X])^j)*X
  have sz:bcut z j:=by unfold bcut z;rw [map_pow];exact dvd_mul_right _ _
  have top:s.M j≤ cap:=le_trans (s.leR j) s.rc
  have dh:=ref s.P j v.h h _ a.qh
  have df:=ref s.P j v.f f _ a.qf
  refine ⟨jp,keep (dh.down (by omega)) (s.h_j j z sz),?_⟩
  apply keep _ (s.f_j j z sz)
  apply bcut.down (n:=8*cap+100) _ (by omega)
  rw [drift,map_add,chartMul,chartApply _ _ (C _),C_comp,point,derivative_add,derivative_C,zero_add]
  have ok:bcut ((v.h.comp (C s.P+C (X^j)*X)-chart (C a.y+s.P) j h)*C s.P.derivative)
      (8*cap+100):=dvd_mul_of_dvd_left dh _
  convert df.add ok using 1
  unfold z
  ring

def atLevel (j:ℕ) (jp:0< j) (jb:j≤ cap+1):Patch h f where
  P:=a.point s
  depth:=j
  height:=s.M j
  W:=(fix a.plane (a.point s) a.root).choose
  good:=a.gauge s j jp jb
  fix:=(fix a.plane (a.point s) a.root).choose_spec
end Scene

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Sect
variable (s t:g.Sect B)

theorem short51 (q:s.marked51) (a:s.m 1=1):
    s.r=4∧b g B=1∧s.M 2=4:=by
  obtain ⟨eq,d⟩:=q
  have eq':s.M 1= min s.r (min (Sect.a g B+4*1) (min (b g B+2*1)
    (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
  have eq'':s.M 2= min s.r (min (Sect.a g B+4*2) (min (b g B+2*2)
    (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
  have st:s.M 1+s.m 1=s.M 2:=s.step 1
  omega

theorem unique51 (q:s.marked51) (h:s.key 0=t.key 0)
    (v:0< s.m 1) (w:0< t.m 1):s.key 1=t.key 1:=by
  by_contra z
  have e:Exact (s.P+t.P) 1:=⟨(s.keyeq t 0).mp h,fun x=>z ((s.keyeq t 1).mpr x)⟩
  have:=s.active t (show 0<1 by decide) e v w
  have:=q.1
  omega

theorem finish51 (a:s.m 1=1) (q:s.marked51) (h:s.key 0=t.key 0)
    (j:ℕ) (k:0< j) (pos:0< t.m j):
    j=1∧s.key 1=t.key 1∧t.M 2=4:=by
  have mono {k j:ℕ} (le:k≤ j):t.m j≤ t.m k:=by
    induction j,le using Nat.le_induction with
    | base=>rfl
    | succ i _ ih=>
      have z:=t.conc (i+1) (by omega)
      rw [Nat.add_sub_cancel] at z
      exact z.trans ih
  have eq:=s.unique51 t q h (by omega) (pos.trans_le (mono k))
  have ⟨r,_,e⟩:=t.short51 (q.stable h) ((t.same_m s eq.symm).trans a)
  have v:t.M 2+t.m 2=t.M 3:=t.step 2
  have:=t.leR 3
  by_cases u:j=1
  · exact ⟨u,eq,e⟩
  have:=mono (show 2≤ j by omega)
  omega
end Curve.Sect

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)
theorem cover {c:K[X]} (q:s.marked51) (t:X*c=v.h.eval s.P):
    order (a.point s) 2 5 (h+C (X*c)):=by
  let z:BiPoly K:=C ((X:K[X])^2)*X
  have sz:bcut z 2:=by unfold bcut z;rw [map_pow];exact dvd_mul_right _ _
  have dh:=ref s.P 2 v.h h _ a.qh
  have b1:cut v.b 1:=(cutB _ cap).down q.bds.2.1
  apply keep (A:=v.h.comp (C s.P+z)+C (X*c))
  · rw [map_add,chartApply _ _ (C _),C_comp,add_sub_add_right_eq_sub]
    exact dh.down (by omega)
  have e:=congrArg (fun p:BiPoly K=>p.comp z) s.shift_h
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at e
  have drop (A B C:BiPoly K):A+B+C+A=B+C:=by rw [add_assoc A B C,add_comm _ A,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [e,t,drop]
  have a0:cut v.a 0:=by simp [cut]
  have ua:bcut (C v.a*z^4) 5:=(a0.lift.mul (sz.pow 4)).down (by decide)
  have ub:bcut (C v.b*z^2) 5:=(b1.lift.mul (sz.pow 2)).down (by decide)
  exact ua.add ub

omit [CharP K 2] in
theorem axis {c:K[X]} (sz:(X:K[X])^3∣c):high (K:=K) 3 (φ c):=by
  obtain ⟨q,rfl⟩:=sz
  rw [map_mul]
  exact ((high.axis (K:=K) 3).mul (high.basic q)).down (by decide)

theorem cExist (q:s.marked51) (t:s.m 1=1):
    ∃ c:K[X],X^3∣c∧X*c=v.h.eval s.P:=by
  have cc:=s.cutR
  rw [(s.short51 q t).1] at cc
  obtain ⟨z,e⟩:=cc
  exact ⟨X^3*z,dvd_mul_right _ _,by rw [e];ring⟩

theorem share (t:v.Sect cap) (j:ℕ) (e:s.key j=t.key j):
    X^(j+1)∣a.point s-a.point t:=by
  rw [point,point,add_sub_add_left_eq_sub,CharTwo.sub_eq_add]
  exact (s.keyeq t j).mp e
end Scene

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

def earned (plan hit:Bool) (x t:ℕ):ℕ:=
  if plan then (if hit then 21 else 0)+6*x+t else (if hit then 20 else 0)+8*x

def rising (plan hit mode:Bool) (x j y:ℕ):ℕ:=
  fee (earned plan hit x (tStep mode j x)) (tStep mode j x) (rRate j x)
      (earned plan hit (x+y) (tStep mode (j+1) (x+y))) (tStep mode (j+1) (x+y)) (rRate (j+1) (x+y))

def stepDue (plan:Bool) (x t r:ℕ):ℕ:=
  fee 0 0 0 (earned plan false x t) t r

theorem stepBand (mode:Bool) (x j y:ℕ) (jy:j≤ x):
    let t:=tStep mode j x
    let r:=rRate j x
    let t':=tStep mode (j+1) (x+y)
    let r':=rRate (j+1) (x+y)
    t≤2*x∧r≤ x∧y≤2*(r'-r)∧2*(r'-r)≤ y+2 ∧
      3*y≤2*(t'-t)+1∧2*(t'-t)≤3*y+3:=by
  simp only [tStep,tRate,rRate]
  cases mode <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> split_ifs <;> omega

theorem fixedBand (mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y):
    tStep mode j x≤ tStep mode (j+1) (x+y)∧rRate j x≤ rRate (j+1) (x+y):=by
  have:=stepBand mode x j y jy;dsimp only at this
  omega

theorem deltaFee (a b t r t' r':ℕ) (ok:3*t+r≤ a):
    fee a t r (a+b) (t+t') (r+r')=fee 0 0 0 b t' r':=by
  unfold fee
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  unfold need
  rw [mul_add,mul_add]
  have lt:=Nat.mul_le_mul_right t (show i.val≤3 from by omega)
  have lr:=Nat.mul_le_mul_right r (show k.val≤1 from by omega)
  omega

theorem changeFee (plan hit mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y):
    rising plan hit mode x j y =
      stepDue plan y (tStep mode (j+1) (x+y)-tStep mode j x) (rRate (j+1) (x+y)-rRate j x):=by
  obtain ⟨le,lr⟩:=fixedBand mode x j y jy yp
  obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le le
  obtain ⟨c,d⟩:=Nat.exists_eq_add_of_le lr
  have tight:=stepBand mode x j y jy;dsimp only at tight
  have eh:earned plan hit (x+y) (tStep mode j x+b)=
      earned plan hit x (tStep mode j x)+earned plan false y b:=by
    simp only [earned,Bool.false_eq_true,ite_false];split_ifs<;> omega
  rw [rising,stepDue,e,d,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,eh]
  apply deltaFee
  unfold earned;split_ifs<;> omega

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

theorem extraDue (x t r:ℕ) (xp:0< x) (x5:x≤5)
    (rl:x≤2*r) (ru:2*r≤ x+2) (tl:3*x≤2*t+1) (tu:2*t≤3*x+3):
    145*stepDue false x t r+263*stepDue true x t r≤58752*x^2:=by
  interval_cases x
  · have u:1≤ t:=by omega
    have v:t≤3:=by omega
    have a:1≤ r:=by omega
    have b:r≤1:=by omega
    interval_cases r <;> interval_cases t <;> decide +kernel
  · have u:3≤ t:=by omega
    have v:t≤4:=by omega
    have a:1≤ r:=by omega
    have b:r≤2:=by omega
    interval_cases r <;> interval_cases t <;> decide +kernel
  · have u:4≤ t:=by omega
    have v:t≤6:=by omega
    have a:2≤ r:=by omega
    have b:r≤2:=by omega
    interval_cases r <;> interval_cases t <;> decide +kernel
  · have u:6≤ t:=by omega
    have v:t≤7:=by omega
    have a:2≤ r:=by omega
    have b:r≤3:=by omega
    interval_cases r <;> interval_cases t <;> decide +kernel
  · have u:7≤ t:=by omega
    have v:t≤9:=by omega
    have a:3≤ r:=by omega
    have b:r≤3:=by omega
    interval_cases r <;> interval_cases t <;> decide +kernel

theorem extraPrice (hit mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y) (y5:y≤5):
    145*rising false hit mode x j y+263*rising true hit mode x j y ≤58752*y^2:=by
  rw [changeFee _ _ _ _ _ _ jy yp,changeFee _ _ _ _ _ _ jy yp]
  have:=stepBand mode x j y jy;dsimp only at this
  exact extraDue _ _ _ yp y5 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
