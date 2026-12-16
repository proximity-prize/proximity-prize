import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMatrixJets47

-- Source unit FourthAbSecond47.lean
section UnitOfFourthAbSecond47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

theorem ln {z:K} (h:z∈l.V) : l.L z≠0 := by
  intro e
  apply b.βn (l.sub h)
  rw [l.ce z h,e,zero_mul]

def d (g:s.Square) (p:Parts (s:=s) r) (j:Fin 2) := g.h j+p.B j
def u0 := l.a0^2*p.A 0^2+Ndom*l.c0^2*(d g p 0)^2
def u1 := l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
   Ndom*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2 := l.a1^2*p.A 1^2+Ndom*l.c1^2*(d g p 1)^2

theorem de (z:K) : p.dd g z=d g p 0+C (z^q)*d g p 1 := by
  unfold Parts.dd d hz Parts.BB part;ring

theorem second (z:K) (h:z∈l.V) :
    g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
       (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z) := by
  have hz:=l.sub h
  have e:=(b.row _ hz).first.2
  rw [←b.ae hz,←b.βe hz,←b.me hz,l.ae z h,l.ce z h,de] at e
  convert e using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only [mul_pow,add_pow_char _ _ 2]
  ring

def μ (u v w a:Fin 4→ K[X]) :=
    (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det

theorem μd (u v w a:Fin 4→ K[X])
    (ud:∀j,(u j).natDegree≤7444) (vd:∀j,(v j).natDegree≤7444)
    (wd:∀j,(w j).natDegree≤7444) (ad:∀j,(a j).natDegree≤160336) :
    (μ u v w a).natDegree≤182668 := by
  apply (det_degree _ ![160336,7444,7444,7444] ?_).trans (by decide)
  intro j k
  fin_cases k <;> simp
  · exact ad j
  · exact ud j
  · exact vd j
  · exact wd j

theorem μlin (u v w a a':Fin 4→ K[X]) (A B Cx E G t:K[X])
    (tn:t≠0)
    (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j) :
    t∣μ u v w a*E+μ u v w a'*G := by
  choose h eq using e
  let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
  have mm (y:Fin 4→ K[X]) : (R.updateCol 0 y).det=μ u v w y := by
    unfold μ
    congr 1;ext j k : 1
    fin_cases k <;> simp [R]
  have q: A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
      +(t*E) • a+(t*G) • a' = t^2 • h := funext eq
  have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
  simp only [Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
    Matrix.det_updateCol_eq_zero (M:=R) (by decide : (1:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide : (2:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide : (3:Fin 4)≠0),mul_zero,zero_add] at q1
  rw [mm a,mm a'] at q1
  refine ⟨(R.updateCol 0 h).det,?_⟩
  apply mul_left_cancel₀ tn
  linear_combination q1
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbSecond47

-- Source unit FourthAbOrth47.lean
section UnitOfFourthAbOrth47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

structure Orth (g:s.Square) (p:Parts (s:=s) r) (m n:K[X]) : Prop where
  hh : g.t∣m*g.h 0+n*g.h 1
  bb : m*p.B 0+n*p.B 1=0
  ff : m*p.A 0+n*p.A 1=0

def X0 (w:Fin 4→ K) (j:Fin 4) := l.L (w j)^2
def X1 (w:Fin 4→ K) (j:Fin 4) := C ((w j)^q)^2*l.L (w j)^2
def X2 (w:Fin 4→ K) (j:Fin 4) := C ((w j)^q)^4*l.L (w j)^2
def P0 (w:Fin 4→ K) (j:Fin 4) := b.m (w j)
def P1 (w:Fin 4→ K) (j:Fin 4) := C ((w j)^q)*b.m (w j)

def m0 (w:Fin 4→ K) (c:Fin 4→ K[X]) := μ (l.X0 w) (l.X1 w) c (P0 (b:=b) w)
def m1 (w:Fin 4→ K) (c:Fin 4→ K[X]) := μ (l.X0 w) (l.X1 w) c (P1 (b:=b) w)

theorem orth (w:Fin 4→ K) (hw:∀j,w j∈l.V) (c:Fin 4→ K[X])
    (cd:∀j,(c j).natDegree≤7444) (ci:∀j,l.u2*c j=l.u2*l.X2 w j) :
    Orth g p (l.m0 w c) (l.m1 w c) := by
  have x0 (j:Fin 4) : (l.X0 w j).natDegree≤7444 := by
    unfold X0;rw [natDegree_pow];have :=l.ld _ (hw j);omega
  have x1 (j:Fin 4) : (l.X1 w j).natDegree≤7444 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_C,natDegree_pow];have:=l.ld _ (hw j);omega
  have p0 (j:Fin 4) : (P0 (b:=b) w j).natDegree≤160336 := b.mdg (l.sub (hw j))
  have p1 (j:Fin 4) : (P1 (b:=b) w j).natDegree≤160336 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add];exact p0 j
  have md:=μd _ _ c _ x0 x1 cd p0
  have nd:=μd _ _ c _ x0 x1 cd p1
  have h : g.t∣l.m0 w c*g.h 0+l.m1 w c*g.h 1 := by
    refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ g.tn ?_
    intro j
    rw [ci j]
    exact l.second _ (hw j)
  have e:=p.vanish g (b.row _ (l.sub (hw 0))) _ _ md nd h
  exact ⟨h,e.1,e.2⟩

theorem orth_std (w:Fin 4→ K) (hw:∀j,w j∈l.V) :
    Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) := by
  refine l.orth w hw _ ?_ (fun _=>rfl)
  intro j
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_C,natDegree_pow];have:=l.ld _ (hw j);omega
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbOrth47

-- Source unit FourthAbInterpolate47.lean
section UnitOfFourthAbInterpolate47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

def mask : Fin 4→ K[X] := ![0,0,0,1]

theorem minor (u v a:Fin 4→ K[X]) :
    μ u v mask a =
    a 0*(u 1*v 2-u 2*v 1)+a 1*(u 2*v 0-u 0*v 2)+a 2*(u 0*v 1-u 1*v 0) := by
  let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,mask j]
  change R.det=_
  rw [Matrix.det_succ_column R 3,Fin.sum_univ_four]
  have e0 : R 0 3=0 := rfl
  have e1 : R 1 3=0 := rfl
  have e2 : R 2 3=0 := rfl
  have e3 : R 3 3=1 := rfl
  rw [e0,e1,e2,e3]
  simp only [mul_zero,zero_mul,zero_add,mul_one]
  rw [Matrix.det_fin_three]
  change (-1:K[X])^(3+3:ℕ)*(a 0*u 1*v 2-a 0*v 1*u 2-u 0*a 1*v 2+u 0*v 1*a 2
    +v 0*a 1*u 2-v 0*u 1*a 2)=_
  ring

def weight (y z:K) := l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz (z:K) := b.m z*p.BB z

theorem interpolate3 (k:l.a1=0 ∧ l.c1=0)
   {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V) :
   Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0 := by
  let w:Fin 4→ K:=![z,y,v,z]
  have hw (j:Fin 4) : w j∈l.V := by fin_cases j <;> simp [w,hz,hy,hv]
  have md (j:Fin 4) : (mask j).natDegree≤7444 := by fin_cases j <;> simp [mask]
  have zero : l.u2=0 := by simp [u2,k.1,k.2]
  have eq:=(l.orth w hw mask md (by simp [zero])).bb
  rw [m0,m1,minor,minor] at eq
  simp [X0,X1,P0,P1,w,Rz,weight,Parts.BB,part,-map_pow] at eq ⊢
  linear_combination eq

theorem interpolation (hq:q=1∨q=2) (k:l.a1=0 ∧ l.c1=0) :
   ∃R X0p X1p:K[X],R≠0 ∧ ∀z∈l.V,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p) := by
  have sz:=l.size
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega : 0< l.V.card)
  have :=Finset.card_erase_of_mem hy
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega : 0<(l.V.erase y).card)
  obtain ⟨ne,hv⟩:=Finset.mem_erase.mp hv
  have nz : l.weight y v≠0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln hy)) (pow_ne_zero _ (l.ln hv))) ?_
    exact (zc47_unit hq ne).ne_zero
  let d:=b.m y*p.BB y*l.L v^2
  let e:=b.m v*p.BB v*l.L y^2
  refine ⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,nz,?_⟩
  intro z hz
  have q0:=l.interpolate3 k hz hy hv
  unfold d e weight
  unfold Rz weight at q0
  linear_combination q0
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbInterpolate47

-- Source unit FourthAbTransfer47.lean
section UnitOfFourthAbTransfer47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

def cross (z y:K) := b.A z*b.β y-b.A y*b.β z

theorem cross_degree {z y:K} (hz:z∈b.W) (hy:y∈b.W)
    (le:(b.β y).natDegree≤(b.β z).natDegree) :
    (b.cross z y).natDegree ≤ 77554+(b.β z).natDegree := by
  have e : b.cross z y=b.u z*b.β y-b.u y*b.β z := by
    rw [cross,b.au hz,b.au hy];ring
  rw [e]
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (b.udg hz) le))
    (natDegree_mul_le.trans (Nat.add_le_add (b.udg hy) le_rfl))

theorem cross_inside {z y:K} (hz:z∈b.W) (hy:y∈b.W)
    (dn:b.cross z y≠0) (x:F) (ht:0< v4 i x b.T) :
    2*v4 i x (b.row z hz).Δ ≤ 4*v4 i x (b.cross z y)+v4 i x b.B := by
  let n:ℤ:=(2*v4 i x (b.row z hz).Δ-v4 i x b.B+3)/4
  have c (w:K) (h:w∈b.W) (Q:K[X]) : At4 i x (b.A w*Q) n := by
    apply ((a4 _ _ _).mul (a40 i x Q)).weaken
    have := b.inside hz h x ht
    unfold n
    omega
  have e : At4 i x (b.cross z y) n := by
    rw [cross,sub_eq_add_neg,CharTwo.neg_eq]
    exact (c _ hz _).add (c _ hy _)
  have := e dn
  unfold n at this
  omega

theorem fd0 {z:K} (hz:z∈b.W) :
    g.t∣b.A z*p.dd g z+b.β z*p.FF z := by
  rw [b.ae hz,b.βe hz]
  exact (b.row z hz).first.1

namespace Pen
variable {b : Batch g p i} (l : Pen b)

theorem cross_formula {z y:K} (hz:z∈l.V) (hy:y∈l.V) :
    b.cross z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0) := by
  rw [cross,l.ae z hz,l.ae y hy,l.ce y hy,l.ce z hz]
  rw [←show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw [sub_eq_add_neg,CharTwo.neg_eq]]
  ring

theorem cross_ne (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
    {z y:K} (hz:z∈l.V) (hy:y∈l.V) (n:y≠z) : b.cross z y≠0 := by
  rw [l.cross_formula hz hy]
  exact mul_ne_zero (mul_ne_zero (Mob47.unit_diff hq n).ne_zero
    (mul_ne_zero (l.ln hz) (l.ln hy))) ok

namespace Orth
variable {m n:K[X]} (o:Orth g p m n)

include o
theorem shift (z y:K) :
    g.t∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y ∧
    (n-C (y^q)*m)*p.FF z=(n-C (z^q)*m)*p.FF y := by
  have hh : g.t∣m*d g p 0+n*d g p 1 := by
    rw [show m*d g p 0+n*d g p 1=m*g.h 0+n*g.h 1+(m*p.B 0+n*p.B 1) by unfold d;ring,
      o.bb,add_zero]
    exact o.hh
  constructor
  · convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
    rw [de,de];ring
  · unfold Parts.FF part
    linear_combination (C (z^q)-C (y^q))*o.ff

theorem apply_row {z y:K} (hy:y∈b.W) :
    g.t∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z) := by
  obtain ⟨ds,fs⟩:=o.shift z y
  convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
    (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
  linear_combination b.β y*fs

theorem carry {z y:K} (hz:z∈b.W) (hy:y∈b.W) :
    g.t∣(n+C (y^q)*m)*b.cross z y*p.FF z ∧
    g.t∣(n+C (y^q)*m)*b.cross z y*p.dd g z := by
  have h:=o.apply_row (z:=z) hy
  rw [sub_eq_add_neg,CharTwo.neg_eq] at h
  have r0:=dvd_mul_of_dvd_right (b.fd0 hz) (n+C (y^q)*m)
  constructor
  · convert dvd_sub (dvd_mul_of_dvd_right h (b.A z)) (dvd_mul_of_dvd_right r0 (b.A y)) using 1
    unfold cross;ring
  · convert dvd_sub (dvd_mul_of_dvd_right r0 (b.β y)) (dvd_mul_of_dvd_right h (b.β z)) using 1
    unfold cross;ring

end Orth
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbTransfer47

-- Source unit FourthAbSixBase47.lean
section UnitOfFourthAbSixBase47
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
namespace Six47
variable {n:ℕ}

theorem unit_vander (x : Fin n→ K[X]) (dist:∀i j,i≠j → IsUnit (x i-x j)) :
    IsUnit (vandermonde x).det := by
  rw [det_vandermonde]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  apply IsUnit.prod_iff.mpr
  intro j hj
  exact dist j i (ne_of_gt (Finset.mem_Ioi.mp hj))

theorem vander_dvd {x : Fin n→ K[X]} (dist:∀i j,i≠j → IsUnit (x i-x j))
    (p:Fin n→ K[X]) (T G:K[X])
    (h:∀i,T∣G*((vandermonde x) i ⬝ᵥ p)) (j:Fin n) : T∣G*p j := by
  choose b e using h
  let V (k:Fin n) := G*p k
  let M := vandermonde x
  have v : M *ᵥ V=T • b := by
    funext i
    change M i ⬝ᵥ V=T*b i
    rw [←e i]
    unfold M V dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have w := congrArg (fun t => M.adjugate *ᵥ t) v
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_smul] at w
  have dvd : T∣M.det*(G*p j) := ⟨_,congrFun w j⟩
  exact (unit_vander x dist).dvd_mul_left.mp dvd

def pick (i:Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def sq (x:Fin 6→ K[X]) (i:Fin 3) := x (pick i)^2
def mass (l:Fin 6→ K[X]) := ∏i:Fin 3,l (pick i)^2
def pivot (x l:Fin 6→ K[X]) := mass l*(vandermonde (sq x)).det

def vec (x l m:Fin 6→ K[X]) (i:Fin 6) : Fin 4 → K[X] :=
  ![m i,l i^2,x i^2*l i^2,x i^4*l i^2]

def table (x l m:Fin 6→ K[X]) : Matrix (Fin 4) (Fin 4) K[X] :=
  Matrix.of ![![1,0,0,0],vec x l m 0,vec x l m 1,vec x l m 2]

def co (x l m:Fin 6→ K[X]) := (table x l m).transpose.adjugate 0

private theorem update_eq (A : Matrix (Fin 4) (Fin 4) K[X]) (i : Fin 4) (r : Fin 4 → K[X]) :
    (A.updateRow i r).det = (A.transpose.adjugate i) ⬝ᵥ r := by
  rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
  rfl

theorem pivot_eq (x l m:Fin 6→ K[X]) : co x l m 0=pivot x l := by
  let A := table x l m
  have a : A.det=co x l m 0 := by
    have e := update_eq A 0 (A 0)
    rw [Matrix.updateRow_eq_self] at e
    change A.det=co x l m ⬝ᵥ ![1,0,0,0] at e
    simpa [dotProduct,Fin.sum_univ_four] using e
  rw [←a]
  have s : A.submatrix Fin.succ ((0:Fin 4).succAbove) =
      diagonal (fun i:Fin 3=>l (pick i)^2)*vandermonde (sq x) := by
    ext i j : 2
    rw [Matrix.diagonal_mul,vandermonde_apply]
    fin_cases i <;> fin_cases j <;> simp [A,table,vec,pick,sq,Matrix.submatrix_apply] <;> ring
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  have e0 : A 0 0=1 := rfl
  have e1 : A 0 1=0 := rfl
  have e2 : A 0 2=0 := rfl
  have e3 : A 0 3=0 := rfl
  rw [e0,e1,e2,e3,s,Matrix.det_mul,Matrix.det_diagonal]
  simp [pivot,mass]

def trial (i:Fin 6) : Fin 4→ Fin 6 := ![i,0,1,2]
def eval3 (c:Fin 4→ K[X]) (x:K[X]) := c 1+c 2*x^2+c 3*x^4
def value (x l m:Fin 6→ K[X]) (i:Fin 6) :=
  pivot x l*m i+l i^2*eval3 (co x l m) (x i)

theorem value_eq (x l m:Fin 6→ K[X]) (i:Fin 6) :
    (Matrix.of fun k:Fin 4=>vec x l m (trial i k)).det=value x l m i := by
  have eq : (Matrix.of fun k:Fin 4=>vec x l m (trial i k))=
      (table x l m).updateRow 0 (vec x l m i) := by
    ext k j : 2
    fin_cases k <;> simp [trial,table]
  rw [eq,update_eq]
  change co x l m ⬝ᵥ vec x l m i=_
  simp [dotProduct,Fin.sum_univ_four,vec,value,eval3,pivot_eq]
  ring

theorem value_zero (x l m:Fin 6→ K[X]) (i:Fin 6) (h:i.val<3) :
    value x l m i=0 := by
  rw [←value_eq]
  fin_cases i <;> norm_num at h
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=2) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=3) (by decide) rfl
end Six47

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbSixBase47

-- Source unit FourthAbSix47.lean
section UnitOfFourthAbSix47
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
namespace Six47

def tail (l:Fin 6→ K[X]) := l 3^2*l 4^2*l 5^2
def poly (x l m:Fin 6→ K[X]) : Fin 6 → K[X] :=
  let a:=co x l m
  let b:=co x l (fun i=>x i*m i)
  ![-b 1,a 1,-b 2,a 2,-b 3,a 3]

theorem combine (x l m:Fin 6→ K[X]) (i:Fin 6) :
    (l i)^2*((vandermonde x) i ⬝ᵥ poly x l m)=
      x i*value x l m i - value x l (fun k=>x k*m k) i := by
  simp [poly,vandermonde_apply,dotProduct,Fin.sum_univ_succ,value,eval3]
  ring

theorem tail_dvd (l:Fin 6→ K[X]) (i:Fin 6) (h:¬i.val<3) :
    (l i)^2∣tail l := by
  fin_cases i <;> norm_num at h
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

theorem mass_tail (l:Fin 6→ K[X]) :
    (∏i,l i)^2=mass l*tail l := by
  simp [Fin.prod_univ_succ,mass,tail,pick]
  ring

theorem interpolate (x l m:Fin 6→ K[X]) (T G:K[X])
    (dist:∀i j,i≠j → IsUnit (x i-x j)) (ln:∀i,l i≠0)
    (h0:∀i,T∣G*value x l m i)
    (h1:∀i,T∣G*value x l (fun k=>x k*m k) i) :
    T∣G*tail l*(pivot x l*m 0) := by
  have pay : ∀i,T∣G*tail l*((vandermonde x) i ⬝ᵥ poly x l m) := by
    intro i
    by_cases h : i.val<3
    · have e := combine x l m i
      rw [value_zero x l m i h,value_zero x l (fun k=>x k*m k) i h,mul_zero,sub_zero] at e
      rw [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (ln i)),mul_zero]
      exact dvd_zero _
    · obtain ⟨b,hb⟩:=tail_dvd l i h
      rw [hb,show G*(l i^2*b)*((vandermonde x) i ⬝ᵥ poly x l m)=
        G*(l i^2*((vandermonde x) i ⬝ᵥ poly x l m))*b by ring,combine]
      apply dvd_mul_of_dvd_left
      rw [mul_sub,mul_left_comm G (x i)]
      exact dvd_sub (dvd_mul_of_dvd_right (h0 i) _) (h1 i)
  have d:=vander_dvd dist (poly x l m) T (G*tail l) pay
  have d1 : T∣G*tail l*co x l m 1 :=d 1
  have d2 : T∣G*tail l*co x l m 2 :=d 3
  have d3 : T∣G*tail l*co x l m 3 :=d 5
  have e : T∣G*tail l*eval3 (co x l m) (x 0) := by
    rw [eval3,mul_add,mul_add,←mul_assoc (G*tail l) (co x l m 2),
      ←mul_assoc (G*tail l) (co x l m 3)]
    exact dvd_add (dvd_add d1 (dvd_mul_of_dvd_left d2 _)) (dvd_mul_of_dvd_left d3 _)
  have z:=value_zero x l m 0 (by decide)
  unfold value at z
  rw [eq_neg_of_add_eq_zero_left z,mul_neg,dvd_neg,mul_left_comm (G*tail l) (l 0^2)]
  exact dvd_mul_of_dvd_right e _
end Six47
open Six47

theorem ab_six47 (hq:q=1∨q=2) (z:Fin 6→ K) (inj:Function.Injective z)
    (m l:Fin 6→ K[X]) (T G:K[X])
    (d0:∀w:Fin 4→ Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
      ![m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,C ((z (w i))^q)^4*l (w i)^2]).det)
    (d1:∀w:Fin 4→ Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
      ![C ((z (w i))^q)*m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,
      C ((z (w i))^q)^4*l (w i)^2]).det) :
    T∣G*m 0*(∏i:Fin 6,l i)^2 := by
  let x (i:Fin 6) := C ((z i)^q)
  by_cases n:(∏i:Fin 6,l i)=0
  · rw [n,zero_pow (by decide : 2≠0),mul_zero]
    exact dvd_zero _
  have ln : ∀i,l i≠0 := by
    intro i hi
    exact n (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have dist : ∀i j,i≠j → IsUnit (x i-x j) := by
    intro i j ne
    exact Mob47.unit_diff hq (inj.ne ne)
  have dists : ∀i j,i≠j → IsUnit (sq x i-sq x j) := by
    intro i j ne
    have ij : pick i≠pick j := fun e=>ne (Fin.ext (congrArg (fun z:Fin 6 => z.val) e))
    exact zc47_unit hq (inj.ne ij)
  have h0 : ∀i,T∣G*value x l m i := by
    intro i
    rw [←value_eq]
    exact d0 (trial i)
  have h1 : ∀i,T∣G*value x l (fun k=>x k*m k) i := by
    intro i
    rw [←value_eq]
    exact d1 (trial i)
  apply (unit_vander (sq x) dists).dvd_mul_left.mp
  rw [mass_tail,show (vandermonde (sq x)).det*(G*m 0*(mass l*tail l))=
    G*tail l*(pivot x l*m 0) by unfold pivot; ring]
  exact interpolate x l m T G dist ln h0 h1

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbSix47

-- Source unit FourthAbPierce47.lean
section UnitOfFourthAbPierce47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

theorem pierce (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
    (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
    (m n:K[X]) (o:Orth g p m n) :
    g.t∣b.cross z y*l.L v^2*Q*n ∧ g.t∣b.cross z y*l.L v^2*Q*m := by
  have c (w:K) (h:w∈l.V) : g.t∣(n+C (w^q)*m)*b.cross z w*Q := by
    have e:=o.carry (l.sub hz) (l.sub h)
    rcases ok with rfl|rfl
    · exact e.1
    · exact e.2
  apply Mob47.two_points _ _ _ _ _ (Mob47.unit_diff hq vy)
  · convert dvd_mul_of_dvd_right (c _ hy) (l.L v^2) using 1
    ring
  · apply (Mob47.unit_diff hq vz).dvd_mul_left.mp
    convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*l.L y*l.L v) using 1
    rw [l.cross_formula hz hy,l.cross_formula hz hv]
    ring

theorem six (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
    (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
    (w:Fin 6→ K) (hw:∀j,w j∈l.V) (inj:Function.Injective w) :
    g.t∣b.cross z y*b.m (w 0)*(l.L v*(∏j:Fin 6,l.L (w j)))^2*Q := by
  let G:=b.cross z y*l.L v^2*Q
  have e (k:Fin 4→ Fin 6) := l.pierce hq hz hy hv vy vz Q ok _ _
    (l.orth_std (fun j=>w (k j)) (fun j=>hw _))
  have s:=ab_six47 hq w inj (fun j=>b.m (w j)) (fun j=>l.L (w j)) g.t G
    (fun k=>(e k).2) (fun k=>(e k).1)
  convert s using 1
  unfold G;ring

theorem nonconstant (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0) : False := by
  have size := l.size
  obtain ⟨z,hz,maxb⟩:=Finset.exists_max_image l.V (fun z=>(b.β z).natDegree)
    (Finset.card_pos.mp (by omega))
  have hcard : Fintype.card (Fin 6)≤ Fintype.card ↥(l.V.erase z) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_erase_of_mem hz]
    omega
  obtain ⟨j⟩:=Function.Embedding.nonempty_of_card_le hcard
  let w (a:Fin 6) := (j a).val
  have inj : Function.Injective w := Subtype.val_injective.comp j.injective
  have hw (a:Fin 6) : w a∈l.V := (Finset.mem_erase.mp (j a).prop).2
  have ne (a:Fin 6) : w a≠z := (Finset.mem_erase.mp (j a).prop).1
  have dn:=l.cross_ne hq ok hz (hw 0) (ne 0)
  have pd : (∏a:Fin 6,l.L (w a)).natDegree ≤ 22332 := by
    refine (natDegree_prod_le _ _).trans ?_
    have e:=Finset.sum_le_sum (s:=Finset.univ) (fun (a:Fin 6) _=>l.ld _ (hw a))
    simpa using e
  have pn : (∏a:Fin 6,l.L (w a))≠0 := Finset.prod_ne_zero_iff.mpr (fun a _=>l.ln (hw a))
  have dr:=b.cross_degree (l.sub hz) (l.sub (hw 0)) (maxb _ (hw 0))
  have ab:=b.cross_inside (l.sub hz) (l.sub (hw 0)) dn
  have e:=l.six hq hz (hw 0) (hw 1) (inj.ne (by decide)) (ne 1)
  exact b.lose2 (l.sub hz) (l.sub (hw 0)) _ _ dn (mul_ne_zero (l.ln (hw 1)) pn) dr
    (natDegree_mul_le.trans (Nat.add_le_add (l.ld _ (hw 1)) pd))
    (e _ (Or.inl rfl) w hw inj) (e _ (Or.inr rfl) w hw inj) ab
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbPierce47

-- Source unit FourthAbConstant47.lean
section UnitOfFourthAbConstant47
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

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

def cost := (l.a0^4+Ndom*l.c0^4)*r.l

theorem fee (k:l.a1=0 ∧ l.c1=0) {z:K} (hz:z∈l.V) :
    f.a z*b.m z^2=f.b z*l.L z^4*l.cost := by
  have ae:=(b.row _ (l.sub hz)).aeq
  have be:=(b.row _ (l.sub hz)).beq
  rw [←b.ae (l.sub hz),←b.βe (l.sub hz),l.ae z hz,l.ce z hz,k.1,k.2,mul_zero,
    add_zero,add_zero] at ae
  rw [←b.me (l.sub hz)] at be
  unfold cost
  linear_combination f.b z*r.l*ae+f.a z*be

theorem dependent (hq:q=1∨q=2) : (f.restrict (l.sub.trans b.sub)).Dependent := by
  rcases l.kind with k|non
  case inr => exact (l.nonconstant hq non).elim
  obtain ⟨R,U,V,rn,eq⟩:=l.interpolation hq k
  refine ⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
  · have :=l.size
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0< l.V.card)
    have nz:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub hz)) (b.row z (l.sub hz)).bb)
    by_cases u:U=0
    · have v:V≠0 := by
        intro e
        apply nz
        rw [eq z hz,e,u,mul_zero,add_zero,mul_zero]
      exact Or.inr (Or.inl (pow_ne_zero _ v))
    · exact Or.inl (pow_ne_zero _ u)
  · intro z hz
    change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
    have e:=congrArg (fun x:K[X]=>x^2) (eq z hz)
    change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
    rw [mul_pow (l.L z^2),add_pow_char _ _ 2] at e
    have dd:=l.fee k hz
    apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln hz))
    unfold Parts.BB part at e
    rw [mul_pow,mul_pow,add_pow_char _ _ 2] at e
    linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*dd
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbConstant47

-- Source unit FourthAbBoth47.lean
section UnitOfFourthAbBoth47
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

end Square
theorem abBothFlat (s:f.Span47) (hard:f.Hard) (ab:f.AbHard47)
    (hq:q=1∨q=2) (hs:10000000000≤ S.card) (flat:∀j,s.T j=0) :
    ∃U:Finset K,∃sub:U⊆S,500000000≤ U.card ∧ (f.restrict sub).Dependent := by
  rcases s.primitiveSquare hq hs flat with dep|⟨t,g,U,sub,sz,det⟩
  · exact dep
  by_cases e:(f.restrict sub).Dependent
  · exact ⟨U,sub,by omega,e⟩
  obtain ⟨r,h⟩:=g.abRows47 hard.1 ab
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
  obtain ⟨wide,_,_,rows⟩:=hard
  have bn (z:K) (hz:z∈S) := (rows z hz).1
  obtain ⟨p⟩:=g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
  let data (z:K) (hz:z∈S) : Square.AbRow g p z := Classical.choice (h p z hz)
  obtain ⟨b⟩:=g.batch47 p (algebraMap K (AlgebraicClosure K)) U sub sz det e ab.1 ab.2.1 data
  obtain ⟨l⟩:=b.pencil hq
  have :=l.size
  exact ⟨l.V,l.sub.trans b.sub,by omega,l.dependent hq⟩
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbBoth47

-- Source unit FourthAbReduction47.lean
section UnitOfFourthAbReduction47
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

theorem abReduction47 (hard : f.Hard) (_wider : f.Wider) (ab : f.AbHard47)
    (hq : q=1∨q=2) (hs : 10000000000≤ S.card) :
    ∃U : Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Dependent := by
  apply f.spanReduce47 hard hq hs
  intro s flat
  obtain ⟨U,sub,sz,dep⟩:=s.abBothFlat hard ab hq hs flat
  exact ⟨U,sub,by omega,dep⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbReduction47

-- Source unit FourthExtend47.lean
section UnitOfFourthExtend47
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



namespace Family47
open Span47
variable {S : Finset K} {q : ℕ} (f:Family47 S q)

theorem extend_eq47 {u v:K→ K[X]} {i j:ℕ} (hu:Param47 S i u) (hv:Param47 S j v)
    {U:Finset K} (sub:U⊆S) (su:i< U.card) (sv:j< U.card)
    (e:∀z∈U,u z=v z) : ∀z∈S,u z=v z := by
  intro z hz
  rw [hu.interpolate sub su z hz,hv.interpolate sub sv z hz]
  exact Finset.sum_congr rfl fun y hy=>by rw [e _ hy]

theorem extendDependent47 (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
    (dep:(f.restrict sub).Dependent) : f.Dependent := by
  obtain ⟨A,B,C0,D0,n,e⟩:=dep
  have x:=Param47.scalar (S:=S) q
  have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
     ((x.pow 4).mul (Param47.const B))))
  have v:=pb.mul ((Param47.const C0).add ((x.pow 2).mul (Param47.const D0)))
  refine ⟨A,B,C0,D0,n,?_⟩
  have r:=extend_eq47 u v sub (by omega) (by omega)
  intro z hz
  apply mul_left_cancel₀ f.hn
  rw [←mul_assoc f.H (f.b z)]
  apply r _ z hz
  intro y hy
  rw [mul_assoc f.H (f.b y)]
  exact congrArg (fun x:K[X]=>f.H*x) (e y hy)

theorem extendLinear47 (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
    (lin:(f.restrict sub).Linear) : f.Linear := by
  obtain ⟨A,B,C0,n,e⟩:=lin
  have x:=Param47.scalar (S:=S) q
  have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
     ((x.pow 2).mul (Param47.const B))))
  have v:=pb.mul (Param47.const C0)
  refine ⟨A,B,C0,n,?_⟩
  have r:=extend_eq47 u v sub (by omega) (by omega)
  intro z hz
  apply mul_left_cancel₀ f.hn
  rw [←mul_assoc f.H (f.b z)]
  apply r _ z hz
  intro y hy
  rw [mul_assoc f.H (f.b y)]
  exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthExtend47

-- Source unit FourthAllLinear47.lean
section UnitOfFourthAllLinear47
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
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
theorem fullLinear47 (hard:f.Hard) (wide:f.Wider) (ready:f.GHard47 ∨ f.AbHard47)
    (hq:q=1∨q=2) (hs : 10000000000≤ S.card) : f.Linear := by
  have data : Span47.Param47 S 84 f.a ∧ Span47.Param47 S 84 (fun z=>f.H*f.b z) :=
    ready.elim (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  have part := ready.elim (fun g => f.gReduction47 hard wide g hq hs)
    (fun ab => f.abReduction47 hard wide ab hq hs)
  obtain ⟨U,sub,sz,dep⟩ := part
  have d := f.extendDependent47 data.1 data.2 hq sub (by omega) dep
  obtain ⟨J,k,s,_,_,_,lin⟩ := f.lower47 hq (by omega) d hard wide ready
  exact f.extendLinear47 data.1 data.2 hq k (by omega) lin
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAllLinear47

-- Source unit FourthLinear47.lean
section UnitOfFourthLinear47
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
set_option maxHeartbeats 850000

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem normLinear (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear) :
    ∃ U⊆S, S.card ≤ U.card + 30000000 ∧ ∃ A B0 B1 C0 C1 C2 C3 : K[X],
      A≠0 ∧ A.natDegree≤306000 ∧ B0.natDegree≤306000 ∧ B1.natDegree≤306000 ∧
      C0.natDegree≤4501000 ∧ C1.natDegree≤4501000 ∧ C2.natDegree≤4501000 ∧ C3.natDegree≤4501000 ∧
      ∀ z∈U, (∃ h : K[X], f.a z=h*A ∧ f.b z=h*(B0+zc47 q z*B1) ∧
        f.c z=h*cubic47 (zc47 q z) C0 C1 C2 C3) ∧
        f.H^3 ∣ cubic47 (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
        f.H*(B0+zc47 q z*B1)*(f.Y0+C (z^q)*f.Y1)^2 := by
  obtain ⟨u,v,r,rn,h⟩ := lin
  have pair : Pair47 f True r 0 u v 0 := by
    refine ⟨?_,?_,fun _ => ⟨rfl,rfl⟩,fun n => (n trivial).elim⟩
    · intro z hz;simpa only [ax47,mul_zero,add_zero] using rn
    · intro z hz;simpa only [ax47,bx47,mul_zero,add_zero,zc47] using h z hz
  obtain ⟨p⟩ := pair.pack hq hs
  obtain ⟨t,w⟩ := p.low trivial
  have sz := p.card
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< p.I₀.card)
  refine ⟨p.I₀,p.sub,by omega,p.R,p.U,p.V,p.c₀,p.c₁,p.c₂,p.c₃,?_,p.rd,p.ud,p.vd,
    p.c0d,p.c1d,p.c2d,p.c3d,?_⟩
  · simpa only [ax47,t,mul_zero,add_zero] using p.active i hi
  intro z hz
  simpa only [ax47,bx47,t,w,mul_zero,add_zero] using And.intro (p.factor z hz) (p.contact z)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinear47

-- Source unit FourthLinearJet47.lean
section UnitOfFourthLinearJet47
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

structure LinearJet where
  A : K[X]
  B₀ : K[X]
  B₁ : K[X]
  C₀ : K[X]
  C₁ : K[X]
  P : K[X]
  h : K → K[X]
  an : A≠0
  ad : A.natDegree≤306000
  b0d : B₀.natDegree≤306000
  b1d : B₁.natDegree≤306000
  c0d : C₀.natDegree≤4501000
  c1d : C₁.natDegree≤4501000
  pd : P.natDegree≤2411000
  ea : ∀z∈S,f.a z=h z*A
  eb : ∀z∈S,f.b z=h z*(B₀+zc47 q z*B₁)
  ec : ∀z∈S,f.c z=h z*(C₀+zc47 q z*f.H*P+zc47 q z^2*C₁)
  j0 : f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
  j1 : f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
  j2 : f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)

theorem linearJet (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear) :
    ∃ U : Finset K,∃sub:U⊆S,70000000≤ U.card ∧ S.card≤ U.card+30000000 ∧ Nonempty (f.restrict sub).LinearJet := by
  obtain ⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩ :=
    f.normLinear hq hs lin
  let D0 := C0+A*f.Y0^4+f.H*B0*f.Y0^2
  let D1 := C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
  let D2 := C2+A*f.Y1^4+f.H*B1*f.Y1^2
  have div (z : K) (hz : z∈U) : f.H^3∣cubic47 (zc47 q z) D0 D1 D2 C3 := by
    convert (h z hz).2 using 1
    unfold cubic47 D0 D1 D2 zc47
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    ring
  obtain ⟨j0,j2,j1,h3⟩ := cubic47_dvd hq (by omega : 4≤ U.card) div
  have z3 : C3=0 := by
    by_contra n
    have := natDegree_le_of_dvd h3 n
    rw [natDegree_pow] at this
    have := f.hd
    omega
  have hp : f.H∣C1 := by
    have v := (dvd_pow_self f.H (by decide : 3≠0)).trans j2
    have dv := dvd_sub v (dvd_mul_right f.H (B0*f.Y1^2+B1*f.Y0^2))
    rw [show D1-f.H*(B0*f.Y1^2+B1*f.Y0^2)=C1 by unfold D1;ring] at dv
    exact dv
  obtain ⟨P,ep⟩ := hp
  have pd : P.natDegree≤2411000 := by
    by_cases pn : P=0
    · simp [pn]
    rw [ep,natDegree_mul f.hn pn] at e1
    have := f.hd
    omega
  have jP : f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2) := by
    unfold D1 at j2
    rw [ep,←mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
    exact j2
  choose! g ga gb gc using fun z hz => (h z hz).1
  refine ⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,pd,ga,gb,?_,j0,j1,jP⟩
  intro z hz
  change f.c z=g z*(C0+zc47 q z*f.H*P+zc47 q z^2*C2)
  rw [gc z hz,cubic47,z3,ep]
  ring

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearJet47
