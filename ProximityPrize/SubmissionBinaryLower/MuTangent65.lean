import ProximityPrize.SubmissionBinaryLower.MuLine65
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem vander65 (x:F) {n:ℤ} (z:Fin 6→K[X]) (dist:∀j k,j≠k→IsUnit (z j-z k))
 (c:Fin 6→K[X]) (h:∀j,At4 i x ((vandermonde z) j ⬝ᵥ c) n) (a:Fin 6):
 At4 i x (c a) n:=by
 let M:=vandermonde z
 have hu:IsUnit M.det:=Six47.unit_vander z dist
 have hn:=hu.ne_zero
 have hv:v4 i x M.det=0:=by
  have w:=vdvd i x (one_ne_zero: (1:K[X])≠0) (show M.det∣(1:K[X]) from hu.dvd)
  rw[vunit i x (by simp: ((1:K[X]).map i).eval x≠0)] at w
  exact le_antisymm w (vnn ..)
 have f:At4 i x ((M.adjugate *ᵥ (M *ᵥ c)) a) n:=by
  change At4 i x (∑j,M.adjugate a j*(M *ᵥ c) j) n
  exact Batch.sumA x _ _ _ (fun j _=>((a40 i x _).mul (h j)).weaken (by omega))
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at f
 change At4 i x (M.det*c a) n at f
 intro ca
 have u:=f (mul_ne_zero hn ca)
 rwa [vmul i x hn ca,hv,zero_add] at u
theorem lineExtract65 (x:F) {n:ℤ} (z:Fin 6→K[X]) (dist:∀j k,j≠k→IsUnit (z j-z k))
 (a d c u v w M N H J t G:K[X])
 (h:∀j,At4 i x (t*arc65 a d c (z j)*base65 H J (z j)+G*base65 M N (z j)*arc65 u v w (z j)) n)
 (y:K[X]):
 At4 i x (t*arc65 a d c y*(N*H+M*J)) n:=by
 let W:Fin 6→K[X]:=![t*a*H+G*M*u,t*a*J+G*N*u,t*d*H+G*M*v,t*d*J+G*N*v,t*c*H+G*M*w,t*c*J+G*N*w]
 have h0 (j:Fin 6):At4 i x ((vandermonde z) j ⬝ᵥ W) n:=by
  convert h j using 1
  simp only [dotProduct,Fin.sum_univ_succ,vandermonde_apply,W,arc65,base65]
  simp
  ring
 have f:=vander65 x z dist W h0
 have aux (j k t:Fin 6):At4 i x (W j+y^2*W k+y^4*W t) n:=
  ((f j).add (((a40 i x _).mul (f k)).weaken (by omega))).add (((a40 i x _).mul (f t)).weaken (by omega))
 have q:At4 i x (N*(W 0+y^2*W 2+y^4*W 4)+M*(W 1+y^2*W 3+y^4*W 5)) n:=
   (((a40 i x _).mul (aux 0 2 4)).weaken (by omega)).add (((a40 i x _).mul (aux 1 3 5)).weaken (by omega))
 convert q using 1
 simp [W,arc65]
 linear_combination -(G*M*N*(u+y^2*v+y^4*w))*CharTwo.two_eq_zero (R:=K[X])
variable {V:Finset K} {G M N a d c:K[X]} (sub:V⊆l.V)
theorem resid65 (fit:l.fits65 V G M N a d c)
 {z y:K} (hz:z∈V) (hy:y∈V) (x:F) (ht:0<v4 i x b.T):
 At4 i x (g.t*arc65 a d c (C (y^q))*base65 (g.h 0) (g.h 1) (C (y^q))+
    G*base65 M N (C (y^q))*arc65 l.u0 l.u1 l.u2 (C (y^q)))
    (2*v4 i x g.t+v4 i x G-v4 i x (core60 (f:=f) z)-v4 i x (b.row z (l.sub (sub hz))).E):=by
 let P:=arc65 a d c (C (y^q))
 let Z0:=base65 M N (C (y^q))
 let D:=arc65 l.u0 l.u1 l.u2 (C (y^q))
 obtain ⟨R,r⟩:=l.second _ (sub hy)
 have eq:G*Z0*b.m y=l.L y^2*P:=fit.2.2.2.2 _ hy
 have k:l.L y^2*(g.t*P*g.hz y+G*Z0*D)=g.t^2*(G*Z0*R):=by
  rw[show g.t^2*(G*Z0*R)=G*Z0*(g.t^2*R) by ring,←r]
  unfold D arc65 Square.hz part
  linear_combination -(g.t*(g.h 0+C (y^q)*g.h 1))*eq
 have v:=l.second62 (sub hy) R r x
 have u:=((a4 i x g.t).pow 2).mul (((a4 i x G).mul (a40 i x Z0)).mul v)
 rw[←k] at u
 intro ne
 change g.t*P*g.hz y+G*Z0*D≠0 at ne
 have w:=u (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) ne)
 rw[vmul i x (pow_ne_zero _ (l.ln (sub hy))) ne,vpow i x (l.ln (sub hy))] at w
 have e0:=l.mv60 (sub hz) x
 have e1:=l.mv60 (sub hy) x
 have ua:=l.L60 (sub hy) x
 rw[b.sameA _ (l.sub (sub hy)) _ (l.sub (sub hz)) x ht] at ua
 rw[(b.same _ (l.sub (sub hy)) _ (l.sub (sub hz)) x ht).1] at e1
 obtain ⟨c0,c1⟩:=l.coreOrd60 (sub hz) x
 have en:=vnn i x (b.row z (l.sub (sub hz))).E
 have cn:=vnn i x (core60 (f:=f) z)
 have nn:=vnn i x Ndom
 change _≤v4 i x (g.t*P*g.hz y+G*Z0*D)
 by_cases h:v4 i x (b.row z (l.sub (sub hz))).E=0<;>omega
theorem exUnit65 (hq:q=1∨q=2) (fit:l.fits65 V G M N a d c)
 (x:F) {z y:K} (ne:z≠y):
 ∃j,(j=z∨j=y)∧((base65 M N (C (j^q))).map i).eval x≠0:=by
 by_contra! h
 let W:=EuclideanDomain.gcd (base65 M N (C (z^q))) (base65 M N (C (y^q)))
 have dv:=twoDvd65 (h:=W) hq fit.2.1 ne (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
 obtain ⟨P,e⟩:=dv
 have e0:=congrArg (fun f:K[X]=>(f.map i).eval x) e
 dsimp only[W] at e0
 rw[EuclideanDomain.gcd_eq_gcd_ab] at e0
 simp only [Polynomial.map_one,eval_one,Polynomial.map_mul,Polynomial.map_add,eval_mul,eval_add,
  h z (.inl rfl),h y (.inr rfl),zero_mul,zero_add] at e0
 exact one_ne_zero e0

def obstruction65 (p:Parts (s:=s) r) (M N:K[X]):=N*p.B 0+M*p.B 1
theorem ddCoef65 (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) (x:F)
 (hq:q=1∨q=2) (j:Fin 2):
 At4 i x (Pen.d g p j) ((v4 i x g.t+1)/2):=by
 have h0:=dd60 g p i x 0
 have h1:=dd60 g p i x 1
 have nq:q≠0:=by omega
 rw[de,zero_pow nq,map_zero,zero_mul,add_zero] at h0
 rw[de,one_pow,map_one,one_mul] at h1
 fin_cases j
 ·exact h0
 have h:=h0.add h1
 rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
 exact h
theorem payUnit65 (hq:q=1∨q=2) (fit:l.fits65 V G M N a d c) (size:6≤V.card)
 {z y:K} (hz:z∈V) (hy:y∈V) (x:F) (ht:0<v4 i x b.T)
 (unit:((base65 M N (C (y^q))).map i).eval x≠0) (nz:obstruction65 p M N≠0):
 2*v4 i x g.t≤4*v4 i x (obstruction65 p M N)+v4 i x b.B+v4 i x r.l+
  v4 i x (b.row y (l.sub (sub hy))).E+2*v4 i x (core60 (f:=f) z)+2*v4 i x (b.row z (l.sub (sub hz))).E:=by
 obtain ⟨w,inj,hw⟩:=labels65 size
 have h:=lineExtract65 x (fun j=>C ((w j)^q)) (fun j k h=>Mob47.unit_diff hq (inj.ne h))
   a d c l.u0 l.u1 l.u2 M N (g.h 0) (g.h 1) g.t G
   (fun j=>l.resid65 sub fit hz (hw j) x ht) (C (y^q))
 let Z0:=base65 M N (C (y^q))
 let H:=N*g.h 0+M*g.h 1
 let Q:=v4 i x (core60 (f:=f) z)+v4 i x (b.row z (l.sub (sub hz))).E
 let T:=v4 i x g.t
 have zn:Z0≠0:=by intro he;change (Z0.map i).eval x≠0 at unit;simp[he] at unit
 have zm:v4 i x Z0=0:=vunit i x unit
 have gn:=fit.1
 have mn:=b.mn (l.sub (sub hy))
 have k:At4 i x H (T-Q-v4 i x (b.m y)):=by
  intro hn
  have t:=((a4 i x (l.L y)).pow 2).mul h
  have eq:=fit.2.2.2.2 _ hy
  rw[show l.L y^2*(g.t*arc65 a d c (C (y^q))*H)=g.t*(G*Z0*b.m y)*H by rw[show G*Z0*b.m y=_ from eq];ring] at t
  have q0:=t (mul_ne_zero (mul_ne_zero g.tn (mul_ne_zero (mul_ne_zero gn zn) mn)) hn)
  rw[vmul i x (mul_ne_zero g.tn (mul_ne_zero (mul_ne_zero gn zn) mn)) hn,
     vmul i x g.tn (mul_ne_zero (mul_ne_zero gn zn) mn),vmul i x (mul_ne_zero gn zn) mn,
     vmul i x gn zn] at q0
  have:=vnn i x (l.L y)
  unfold T Q;omega
 have dv:At4 i x (N*Pen.d g p 0+M*Pen.d g p 1) ((T+1)/2):=by
  exact (((a40 i x N).mul (ddCoef65 g p i x hq 0)).weaken (by unfold T;omega)).add
    (((a40 i x M).mul (ddCoef65 g p i x hq 1)).weaken (by unfold T;omega))
 have vv:At4 i x (obstruction65 p M N) (min ((T+1)/2) (T-Q-v4 i x (b.m y))):=by
  rw[show obstruction65 p M N=N*Pen.d g p 0+M*Pen.d g p 1+H by
   unfold H Pen.d obstruction65
   linear_combination -(N*g.h 0+M*g.h 1)*CharTwo.two_eq_zero (R:=K[X])]
  exact (dv.weaken (min_le_left ..)).add (k.weaken (min_le_right ..))
 have vp:=vv nz
 have mb:=l.mv60 (sub hy) x
 have bv:=b.bv y (l.sub (sub hy)) x ht
 have q0:=vnn i x (core60 (f:=f) z)
 have ez:=vnn i x (b.row z (l.sub (sub hz))).E
 have m0:=vnn i x (b.m y)
 have no:=vnn i x (obstruction65 p M N)
 unfold T Q at vp;omega
theorem fitPrice65 {z y:K} (hz:z∈l.V) (hy:y∈l.V):
 let v:=(b.row y (l.sub hy)).D.n3
 4*b.κ+3*r.l.natDegree+4*(b.row y (l.sub hy)).E.natDegree+
  2*(core60 (f:=f) z).natDegree+4*70962<2097156:=by
 intro v
 have eq:(b.row z (l.sub hz)).D.n3=v:=by
  unfold v KerD45Data.n3
  rw[b.orders z (l.sub hz) y (l.sub hy)]
 obtain ⟨low,fee⟩:=b.cheap60 (l.sub hz)
 obtain ⟨even63,mu63⟩:=b.cheap64 (l.sub hz)
 rw[eq] at fee even63 mu63
 have h:=b.meas y (l.sub hy)
 have a (k l v e c:ℤ)
  (p:921067*(k-l)+1189100*l+78933*c≤286338000000+1098466*v)
  (ev:c+2097166+8*v≤7*k+l)
  (mu:903520*(k-l)+1146645*l+96480*c≤281108000000+1113552*v)
  (q:1000*k+289*l≤310550346+1210*v) (h:e+2097166+8*v≤7*k+l)
  (r:3*v≤e) (cn:0≤c) (ln:0≤l) (vn:0≤v) (el:e≤87491) (kl:k≤345424) (ll:l≤68768):
  4*k+3*l+4*e+2*c+4*70962<2097156:=by linarith
 have h0:=a b.κ r.l.natDegree v (b.row y (l.sub hy)).E.natDegree (core60 (f:=f) z).natDegree
  (by unfold core60;omega) (by unfold core60;omega) (by unfold core60;omega) h.wid h.joint h.caps.2.2.2
  (by positivity) (by positivity) (by positivity) h.caps.2.2.1 h.caps.1 h.caps.2.1
 omega

include sub in
theorem fitZero65 (hq:q=1∨q=2) (fit:l.fits65 V G M N a d c) (size:6≤V.card):
 obstruction65 p M N=0:=by
 by_contra nz
 obtain ⟨w,inj,hw⟩:=labels65 (show 2≤V.card by omega)
 let z:=w 0
 let y:=w 1
 have hz:z∈V:=hw 0
 have hy:y∈V:=hw 1
 let Xs:=(g.t.map i).roots.toFinset
 let Ez:=(b.row z (l.sub (sub hz))).E
 let Ey:=(b.row y (l.sub (sub hy))).E
 let Cz:=core60 (f:=f) z
 let T:=obstruction65 p M N
 have cost (x:F) (_:x∈Xs):
   2*v4 i x g.t≤4*v4 i x T+v4 i x b.B+v4 i x r.l+
    3*v4 i x Ez+v4 i x Ey+2*v4 i x Cz:=by
  have ez:=vnn i x Ez;have ey:=vnn i x Ey
  by_cases h:0<v4 i x b.T
  ·obtain ⟨u,h0,h1⟩:=l.exUnit65 hq fit x (inj.ne (show (0:Fin 2)≠1 by decide))
   change u=z∨u=y at h0
   rcases h0 with rfl|rfl
   ·have s:=l.payUnit65 sub hq fit size hz hz x h h1 nz
    change _≤4*v4 i x T+v4 i x b.B+v4 i x r.l+v4 i x Ez+2*v4 i x Cz+2*v4 i x Ez at s
    omega
   have s:=l.payUnit65 sub hq fit size hz hy x h h1 nz
   change _≤4*v4 i x T+v4 i x b.B+v4 i x r.l+v4 i x Ey+2*v4 i x Cz+2*v4 i x Ez at s
   omega
  have t:=(b.external60 (l.sub (sub hz)) x (le_antisymm (not_lt.mp h) (vnn ..))).2.1
  have:=vnn i x T;have:=vnn i x b.B;have:=vnn i x r.l;have:=vnn i x Cz
  omega
 have p0:=Finset.sum_le_sum cost
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at p0
 have tt:=vFull i g.t Xs Finset.Subset.rfl
 have t0:=vSum i T Xs
 have b0:=vSum i b.B Xs
 have l0:=vSum i r.l Xs
 have e0:=vSum i Ez Xs
 have e1:=vSum i Ey Xs
 have c0:=vSum i Cz Xs
 have t1:T.natDegree≤70962+max (p.B 0).natDegree (p.B 1).natDegree:=by
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add fit.2.2.2.1 (le_max_left ..)))
    (natDegree_mul_le.trans (Nat.add_le_add fit.2.2.1 (le_max_right ..)))
 have bw:=(b.W60 (l.sub (sub hz))).2
 have p1:=l.fitPrice65 (sub hz) (sub hz)
 have p2:=l.fitPrice65 (sub hz) (sub hy)
 unfold Ez Ey Cz at *
 omega
include sub in
theorem fitHit65 (hq:q=1∨q=2) (fit:l.fits65 V G M N a d c) (size:6≤V.card)
 (w:Fin 4→K) (hw:∀j,w j∈V):
 l.hit60 w (fun j=>C ((w j)^q)^4)=0:=by
 have obs:=l.fitZero65 sub hq fit size
 unfold obstruction65 at obs
 have row (j:Fin 4):a*l.X0 w j+d*l.X1 w j+c*l.X2 w j+
   (1*(G*M))*P0 (b:=b) w j+(1*(G*N))*P1 (b:=b) w j=0:=by
  have eq:=fit.2.2.2.2 _ (hw j)
  unfold X0 X1 X2 P0 P1
  unfold base65 arc65 at eq
  linear_combination eq + (l.L (w j)^2*(a+C ((w j)^q)^2*d+C ((w j)^q)^4*c))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨h,hh,eq⟩:=μlinQ60 (l.X0 w) (l.X1 w) (l.X2 w) (P0 (b:=b) w) (P1 (b:=b) w)
   a d c (G*M) (G*N) 1 one_ne_zero (fun _=>by rw[row];exact dvd_zero _)
 have z:h=0:=by funext j;have:=hh j;rw[row,one_pow,one_mul] at this;exact this.symm
 have dz:μ (l.X0 w) (l.X1 w) (l.X2 w) h=0:=by
  rw[z];exact Matrix.det_eq_zero_of_column_eq_zero 0 (fun _=>rfl)
 rw[dz,mul_zero] at eq
 let m0:=l.m0 w (l.X2 w)
 let m1:=l.m1 w (l.X2 w)
 have eq':m0*M+m1*N=0:=by
  apply mul_left_cancel₀ fit.1
  change m0*(G*M)+m1*(G*N)=0 at eq
  linear_combination eq
 change m0*p.B 0+m1*p.B 1=0
 by_cases hn:N=0
 ·have mn:M≠0:=by intro he;obtain ⟨u,v,e⟩:=fit.2.1;simp[hn,he] at e
  apply mul_left_cancel₀ mn
  linear_combination (p.B 0)*eq'+m1*obs-m1*N*p.B 0*CharTwo.two_eq_zero (R:=K[X])
 apply mul_left_cancel₀ hn
 linear_combination (p.B 1)*eq'+m0*obs-m0*M*p.B 1*CharTwo.two_eq_zero (R:=K[X])
