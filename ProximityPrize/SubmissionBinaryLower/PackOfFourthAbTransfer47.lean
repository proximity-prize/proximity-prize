import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
set_option autoImplicit false
section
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)

namespace Pen
variable {b:Batch g p i} (l:Pen b)

section
theorem ln {z:K} (h:z∈l.V):l.L z≠0:=by
  intro e
  apply b.βn (l.sub h)
  rw [l.ce z h,e,zero_mul]

def d (g:s.Square) (p:Parts (s:=s) r) (j:Fin 2):=g.h j+p.B j
def u0:=l.a0^2*p.A 0^2+Ndom*l.c0^2*(d g p 0)^2
def u1:=l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
   Ndom*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2:=l.a1^2*p.A 1^2+Ndom*l.c1^2*(d g p 1)^2

theorem de (z:K):p.dd g z=d g p 0+C (z^q)*d g p 1:=by
  unfold Parts.dd d hz Parts.BB part;ring

theorem second (z:K) (h:z∈l.V):
    g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
       (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z):=by
  have hz:=l.sub h
  have e:=(b.row _ hz).first.2
  rw [←b.ae hz,←b.βe hz,←b.me hz,l.ae z h,l.ce z h,de] at e
  convert e using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only [mul_pow,add_pow_char _ _ 2]
  ring

def μ (u v w a:Fin 4→ K[X]):=
    (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det

theorem μd (u v w a:Fin 4→ K[X])
    {m d t:ℕ} (ud:∀j,(u j).natDegree≤ d) (vd:∀j,(v j).natDegree≤ d)
    (wd:∀j,(w j).natDegree≤ t) (ad:∀j,(a j).natDegree≤ m):
    (μ u v w a).natDegree≤ m+d+d+t:=by
  apply (det_degree _ ![m,d,d,t] ?_).trans (by simp [Fin.sum_univ_succ];omega)
  intro j k
  fin_cases k <;> simp
  · exact ad j
  · exact ud j
  · exact vd j
  · exact wd j

theorem μlin (u v w a a':Fin 4→ K[X]) (A B Cx E G t:K[X])
    (tn:t≠0)
    (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
    t∣μ u v w a*E+μ u v w a'*G:=by
  choose h eq using e
  let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
  have mm (y:Fin 4→ K[X]):(R.updateCol 0 y).det=μ u v w y:=by
    unfold μ
    congr 1;ext j k:1
    fin_cases k <;> simp [R]
  have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
      +(t*E) • a+(t*G) • a'=t^2 • h:=funext eq
  have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
  simp only [Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at q1
  rw [mm a,mm a'] at q1
  refine ⟨(R.updateCol 0 h).det,?_⟩
  apply mul_left_cancel₀ tn
  linear_combination q1
end
section
structure Orth (g:s.Square) (p:Parts (s:=s) r) (m n:K[X]):Prop where
  hh:g.t∣m*g.h 0+n*g.h 1
  bb:m*p.B 0+n*p.B 1=0
  ff:m*p.A 0+n*p.A 1=0

def X0 (w:Fin 4→ K) (j:Fin 4):=l.L (w j)^2
def X1 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)^2*l.L (w j)^2
def X2 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)^4*l.L (w j)^2
def P0 (w:Fin 4→ K) (j:Fin 4):=b.m (w j)
def P1 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)*b.m (w j)

def m0 (w:Fin 4→ K) (c:Fin 4→ K[X]):=μ (l.X0 w) (l.X1 w) c (P0 (b:=b) w)
def m1 (w:Fin 4→ K) (c:Fin 4→ K[X]):=μ (l.X0 w) (l.X1 w) c (P1 (b:=b) w)

theorem tripleB51 {z:K} (hz:z∈b.W) : 2*(b.row z hz).D.n3≤b.B.natDegree:=by
  let a:=b.row z hz
  let D:=loc (Twin.triple49 a.D)
  have nz:D≠0:=loc_nonzero _
  have d:D^2∣b.B:=by
    apply at4_dvd47 i (pow_ne_zero _ nz)
    intro x _
    rw [vpow i x nz]
    by_cases h:0<v4 i x D
    · have t:=Twin.vtriple49 i x h
      have lo:=(a.w.v_bound49 i x h).2.1
      rw [←a.b,vmul i x f.hn a.b_ne] at lo
      have s0:=congrArg (v4 i x) r.hl
      rw [vmul i x f.hn (AbRow.low (r:=r))] at s0
      have s1:=vnn i x r.l
      have ht:0<v4 i x b.T:=by
        rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
        have:=vnn i x g.t
        have:=vnn i x (p.FF b.y)
        omega
      have gl:=b.bv _ hz x ht
      unfold D at *
      omega
    have:=vnn i x b.B
    omega
  have lim:=natDegree_le_of_dvd d b.bn
  rw [natDegree_pow] at lim
  unfold D at lim
  rw [Twin.triple_degree49] at lim
  exact lim

theorem payMu51 {z:K} (hz:z∈l.V) :
    4*(b.m z).natDegree+24*(l.L z).natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree:=by
  let a:=b.row z (l.sub hz)
  have dA:l.L z∣a.A:=by unfold a;rw [←b.ae (l.sub hz),l.ae z hz];exact dvd_mul_right _ _
  have dB:l.L z∣a.β:=by unfold a;rw [←b.βe (l.sub hz),l.ce z hz];exact dvd_mul_right _ _
  have dd:l.L z∣a.u b.k:=dvd_add dA (dvd_mul_of_dvd_right dB _)
  have cap:=(a.ldiv b.k (l.L z) dd dB).2
  have bd:=tripleB51 (b:=b) (l.sub hz)
  have st:cost a.D+r.l.natDegree=b.κ:=b.sameκ _ (l.sub hz)
  have cn : (cost a.D:ℤ)=(a.D.W_F:ℤ)-5242874:=by
    have low:=a.D.hWF_lo
    change 5242875≤a.D.W_F+1 at low
    change ((a.D.W_F+1-5242875:ℕ):ℤ)=(a.D.W_F:ℤ)-5242874
    omega
  have fee : 924463*cost a.D+1205709*r.l.natDegree+75537*(Twin.core47 (a.D.gj 2)).natDegree≤
      279665000000+1110330*a.D.n3:=by
    have card:r.l.natDegree=a.D.n0+a.D.n1:=by rw [a.lh,loc_deg,low_card]
    have pay:=a.unpaid
    unfold FourthRow47 at pay
    have deg:=Twin.deggcd47 _ a.D.g2_ne_zero
    have d:=(degABC a.D).1
    omega
  have m : 2*(b.m z).natDegree≤b.κ+r.l.natDegree+a.E.natDegree:=by
    rw [b.me (l.sub hz)]
    change 2*a.m.natDegree≤_
    have sm:=a.w.deg_m
    rw [←a.lh] at sm
    have me:=congrArg natDegree a.c.m2
    rw [natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
    rw [AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
    unfold AbRow.E
    omega
  have m0:=b.meas _ (l.sub hz)
  have h:=m0.caps.2.2.2
  have w:=m0.wid
  have j:=m0.joint
  unfold a at *
  linarith only [fee,st,cap,bd,m,w,j,h,Nat.zero_le r.l.natDegree]

theorem orth (w:Fin 4→ K) (hw:∀j,w j∈l.V) (c:Fin 4→ K[X]) {d t m:ℕ}
    (ld:∀j,2*(l.L (w j)).natDegree≤ d) (md:∀j,(b.m (w j)).natDegree≤ m)
    (cd:∀j,(c j).natDegree≤ t) (ci:∀j,l.u2*c j=l.u2*l.X2 w j)
    (charge:4*(m+d+d+t)+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree):
    Orth g p (l.m0 w c) (l.m1 w c):=by
  have x0 (j:Fin 4):(l.X0 w j).natDegree≤ d:=by
    unfold X0;rw [natDegree_pow];exact ld j
  have x1 (j:Fin 4):(l.X1 w j).natDegree≤ d:=by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_C,natDegree_pow];have:=ld j;omega
  have p0 (j:Fin 4):(P0 (b:=b) w j).natDegree≤ m:=md j
  have p1 (j:Fin 4):(P1 (b:=b) w j).natDegree≤ m:=by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add];exact p0 j
  have md0:=μd _ _ c _ x0 x1 cd p0
  have nd:=μd _ _ c _ x0 x1 cd p1
  have h:g.t∣l.m0 w c*g.h 0+l.m1 w c*g.h 1:=by
    refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ g.tn ?_
    intro j
    rw [ci j]
    exact l.second _ (hw j)
  have e:=p.vanish g (b.row _ (l.sub (hw 0))) _ _ md0 nd b.B b.bn b.κ b.vd charge h
  exact ⟨h,e.1,e.2⟩

theorem orth_std (w:Fin 4→ K) (hw:∀j,w j∈l.V)
    (same:∀j k,(b.m (w j)).natDegree=(b.m (w k)).natDegree):
    Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)):=by
  obtain ⟨j,_,lim⟩:=Finset.exists_max_image Finset.univ (fun a:Fin 4=>(l.L (w a)).natDegree)
    Finset.univ_nonempty
  have ld (a:Fin 4):2*(l.L (w a)).natDegree≤2*(l.L (w j)).natDegree:=
    Nat.mul_le_mul_left _ (lim a (Finset.mem_univ _))
  refine l.orth w hw _ ld (fun a=>(same a j).le) (t:=2*(l.L (w j)).natDegree) ?_ (fun _=>rfl) ?_
  · intro a
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_C,natDegree_pow];have:=ld a;omega
  · have:=l.payMu51 (hw j)
    omega
end
section
def mask:Fin 4→ K[X]:= ![0,0,0,1]

theorem minor (u v a:Fin 4→ K[X]):
    μ u v mask a =
    a 0*(u 1*v 2-u 2*v 1)+a 1*(u 2*v 0-u 0*v 2)+a 2*(u 0*v 1-u 1*v 0):=by
  let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,mask j]
  change R.det=_
  rw [Matrix.det_succ_column R 3,Fin.sum_univ_four]
  have e0:R 0 3=0:=rfl
  have e1:R 1 3=0:=rfl
  have e2:R 2 3=0:=rfl
  have e3:R 3 3=1:=rfl
  rw [e0,e1,e2,e3]
  simp only [mul_zero,zero_mul,zero_add,mul_one]
  rw [Matrix.det_fin_three]
  change (-1:K[X])^(3+3:ℕ)*(a 0*u 1*v 2-a 0*v 1*u 2-u 0*a 1*v 2+u 0*v 1*a 2
    +v 0*a 1*u 2-v 0*u 1*a 2)=_
  ring

def weight (y z:K):=l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz (z:K):=b.m z*p.BB z

theorem interpolate3 (k:l.a1=0∧l.c1=0)
   {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V):
   Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
  let w:Fin 4→ K:=![z,y,v,z]
  have hw (j:Fin 4):w j∈l.V:=by fin_cases j <;> simp [w,hz,hy,hv]
  have md (j:Fin 4):(mask j).natDegree≤0:=by fin_cases j <;> simp [mask]
  have zero:l.u2=0:=by simp [u2,k.1,k.2]
  have ld (j:Fin 4):2*(l.L (w j)).natDegree≤20370:=by have:=l.ld _ (hw j);omega
  have mc (j:Fin 4):(b.m (w j)).natDegree≤166830:=by have:=b.mdg (l.sub (hw j));omega
  have eq:=(l.orth w hw mask ld mc md (by simp [zero]) (by
    have wt:=(b.row _ (l.sub hz)).w.weight50
    have st:=b.sameκ _ (l.sub hz)
    rw [←(b.row _ (l.sub hz)).lh] at wt
    omega)).bb
  rw [m0,m1,minor,minor] at eq
  simp [X0,X1,P0,P1,w,Rz,weight,Parts.BB,part,-map_pow] at eq ⊢
  linear_combination eq

theorem interpolation (hq:q=1∨q=2) (k:l.a1=0∧l.c1=0):
   ∃R X0p X1p:K[X],R≠0 ∧ ∀z∈l.V,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
  have sz:=l.size
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< l.V.card)
  have:=Finset.card_erase_of_mem hy
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(l.V.erase y).card)
  obtain ⟨ne,hv⟩:=Finset.mem_erase.mp hv
  have nz:l.weight y v≠0:=by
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
end
end Pen
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)

def cross (z y:K):=b.A z*b.β y-b.A y*b.β z

theorem cross_degree {z y:K} (hz:z∈b.W) (hy:y∈b.W)
    (le:(b.β y).natDegree≤(b.β z).natDegree):
    (b.cross z y).natDegree≤83420+(b.β z).natDegree:=by
  have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
    rw [cross,b.au hz,b.au hy];ring
  rw [e]
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤83420 by have:=b.udg hz;omega) le))
    (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤83420 by have:=b.udg hy;omega) le_rfl))

theorem cross_inside {z y:K} (hz:z∈b.W) (hy:y∈b.W)
    (dn:b.cross z y≠0) (x:F) (ht:0< v4 i x b.T):
    2*v4 i x (b.row z hz).Δ≤4*v4 i x (b.cross z y)+v4 i x b.B:=by
  let n:ℤ:=(2*v4 i x (b.row z hz).Δ-v4 i x b.B+3)/4
  have c (w:K) (h:w∈b.W) (Q:K[X]):At4 i x (b.A w*Q) n:=by
    apply ((a4 _ _ _).mul (a40 i x Q)).weaken
    have:=b.inside hz h x ht
    unfold n
    omega
  have e:At4 i x (b.cross z y) n:=by
    rw [cross,sub_eq_add_neg,CharTwo.neg_eq]
    exact (c _ hz _).add (c _ hy _)
  have:=e dn
  unfold n at this
  omega

theorem fd0 {z:K} (hz:z∈b.W):
    g.t∣b.A z*p.dd g z+b.β z*p.FF z:=by
  rw [b.ae hz,b.βe hz]
  exact (b.row z hz).first.1

namespace Pen
variable {b:Batch g p i} (l:Pen b)

theorem cross_formula {z y:K} (hz:z∈l.V) (hy:y∈l.V):
    b.cross z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0):=by
  rw [cross,l.ae z hz,l.ae y hy,l.ce y hy,l.ce z hz]
  rw [←show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw [sub_eq_add_neg,CharTwo.neg_eq]]
  ring

theorem cross_ne (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
    {z y:K} (hz:z∈l.V) (hy:y∈l.V) (n:y≠z):b.cross z y≠0:=by
  rw [l.cross_formula hz hy]
  exact mul_ne_zero (mul_ne_zero (Mob47.unit_diff hq n).ne_zero
    (mul_ne_zero (l.ln hz) (l.ln hy))) ok

namespace Orth
variable {m n:K[X]} (o:Orth g p m n)

include o
theorem shift (z y:K):
    g.t∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y ∧
    (n-C (y^q)*m)*p.FF z=(n-C (z^q)*m)*p.FF y:=by
  have hh:g.t∣m*d g p 0+n*d g p 1:=by
    rw [show m*d g p 0+n*d g p 1=m*g.h 0+n*g.h 1+(m*p.B 0+n*p.B 1) by unfold d;ring,
      o.bb,add_zero]
    exact o.hh
  constructor
  · convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
    rw [de,de];ring
  · unfold Parts.FF part
    linear_combination (C (z^q)-C (y^q))*o.ff

theorem apply_row {z y:K} (hy:y∈b.W):
    g.t∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
  obtain ⟨ds,fs⟩:=o.shift z y
  convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
    (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
  linear_combination b.β y*fs

theorem carry {z y:K} (hz:z∈b.W) (hy:y∈b.W):
    g.t∣(n+C (y^q)*m)*b.cross z y*p.FF z ∧
    g.t∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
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
end
