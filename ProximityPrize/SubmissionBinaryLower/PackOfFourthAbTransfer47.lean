import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
theorem μlin (u v w a a':Fin 4→ K[X]) (A B Cx E G t:K[X])
  (tn:t≠0)
  (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
  t∣μ u v w a*E+μ u v w a'*G:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4→ K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp [R]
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
theorem tripleB51 {z:K} (hz:z∈b.W):2*(b.row z hz).D.n3≤b.B.natDegree:=by
 let a:=b.row z hz
 let D:=loc (Twin.triple49 a.D)
 have nz:D≠0:=loc_nonzero _
 have d:D^2∣b.B:=by
  apply at4_dvd47 i (pow_ne_zero _ nz)
  intro x _
  rw [vpow i x nz]
  by_cases h:0<v4 i x D
  ·have t:=Twin.vtriple49 i x h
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
private theorem val54 (a e n c c0 h g r u:ℤ)
  (an:0≤a) (en:3*r≤e) (nn:2*r+e≤2*n) (cn:0≤c0) (cv:a≤2*c0+1) (ce:c=2*c0)
  (hn:0≤h) (gv:min (2*u+r) (h+n)≤g) (rn:0≤r) (un:0≤u) (ua:4*u≤a+e)
  (split:a≤2*h+1∨(r=0∧a+n≤e+1)):
  8*u+2*r≤2*g+c+2*e∧24*u+9*r≤6*g+4*c+5*e:=by
 by_cases gg:2*u+r≤g
 ·by_cases u0:u=0<;>constructor<;>omega
 have hm:= (min_le_iff.mp gv).resolve_left gg
 rcases split with fix|⟨zero,mov⟩
 ·omega
 by_cases hi:6≤e
 ·constructor<;>omega
 have low:0≤e:=by omega
 interval_cases e<;>constructor<;>omega
private theorem half54 (a:K[X]) (an:a≠0):
  ∃H:K[X],H≠0∧Twin.core47 a=H^2∧∀x:F,v4 i x a≤2*v4 i x H+1:=by
 obtain ⟨H,h⟩:=(derivative_eq_zero_iff_sq _).mp (Twin.core47_flat a)
 have cn:=AbRow.cgne an
 have hn:H≠0:=by intro z;rw [h,z,sq,zero_mul] at cn;contradiction
 refine ⟨H,hn,h,?_⟩
 intro x
 have c:v4 i x a-1≤v4 i x (Twin.core47 a):=by
  apply (show At4 i x (Twin.core47 a) (v4 i x a-1) from ?_) cn
  obtain ⟨u,v,j⟩:=AbRow.cgbez53 a
  rw [j]
  exact At4.add (((a4 i x a).mul (a40 i x u)).weaken (by omega))
   (((a4 i x a).deriv.mul (a40 i x v)).weaken (by omega))
 rw [h,vpow i x hn] at c
 omega
private theorem lower_gcd54 (x:F) (A B:K[X]) (n:EuclideanDomain.gcd A B≠0):
  min (v4 i x A) (v4 i x B)≤v4 i x (EuclideanDomain.gcd A B):=by
 apply (show At4 i x (EuclideanDomain.gcd A B) (min (v4 i x A) (v4 i x B)) from ?_) n
 rw [EuclideanDomain.gcd_eq_gcd_ab]
 exact At4.add (((a4 i x A).mul (a40 i x _)).weaken (by omega))
  (((a4 i x B).mul (a40 i x _)).weaken (by omega))
private theorem row54 {z:K} (hz:z∈l.V) (H:K[X]) (hn:H≠0)
  (hx:∀x:F,0<v4 i x b.T→v4 i x (f.a z)≤2*v4 i x H+1):
  let y:=b.row z (l.sub hz)
  let D:=loc (Twin.triple49 y.D)
  let C0:=(Twin.core47 (f.a z)).natDegree
  ∃G:K[X],G≠0∧G∣l.L z^2∧G*D∣H*b.m z∧D∣H*b.m z ∧
   8*(l.L z).natDegree≤2*G.natDegree+C0+2*y.E.natDegree ∧
   24*(l.L z).natDegree+3*y.D.n3≤6*G.natDegree+4*C0+5*y.E.natDegree:=by
 intro y D C0
 have dn:D≠0:=loc_nonzero _
 have mn:=b.mn (l.sub hz)
 have ln:=l.ln hz
 have an:=f.an _ y.hz
 have dc:l.L z^4∣f.a z*y.E:=by
  have u:IsUnit Ndom.derivative:=by rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have da:l.L z∣y.A:=by unfold y;rw [←b.ae (l.sub hz),l.ae _ hz];exact dvd_mul_right _ _
  have db:l.L z∣y.β:=by unfold y;rw [←b.βe (l.sub hz),l.ce _ hz];exact dvd_mul_right _ _
  apply u.dvd_mul_left.mp
  rw [←mul_assoc,y.aeq]
  exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)
 have tr (x:F):3*v4 i x D≤v4 i x y.E:=(b.triple_score50 (l.sub hz) x).2
 have ms (x:F):2*v4 i x D+v4 i x y.E≤2*v4 i x (b.m z):=by
  rw [b.me (l.sub hz)]
  change _≤2*v4 i x y.m
  rw [y.vmb i x]
  have l0:=vnn i x r.l
  by_cases d:0<v4 i x D
  ·have h:0<v4 i x b.T:=by
    have r:=Twin.vtriple49 i x d
    rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=vnn i x g.t
    have:=vnn i x (p.FF b.y)
    omega
   have g0:=(b.triple_b52 (l.sub hz) x h d).1
   have z0:v4 i x D≤1:=(triple_score50 b (l.sub hz) x).1.trans (vnode i x)
   omega
  have:=vnn i x (f.b z);omega
 have dvd:D∣H*b.m z:=by
  apply dvd_mul_of_dvd_right
  apply at4_dvd47 i dn
  intro x _
  have:=ms x
  have:=vnn i x y.E
  omega
 let Zq:=EuclideanDomain.gcd (D*l.L z^2) (H*b.m z)
 have az:Zq∣D*l.L z^2:=EuclideanDomain.gcd_dvd_left _ _
 have bz:Zq∣H*b.m z:=EuclideanDomain.gcd_dvd_right _ _
 have zn:Zq≠0:=ne_zero_of_dvd_ne_zero (mul_ne_zero hn mn) bz
 obtain ⟨G,eq⟩:D∣Zq:=EuclideanDomain.dvd_gcd (dvd_mul_right _ _) dvd
 have gn:G≠0:=right_ne_zero_of_mul (show D*G≠0 by rw [←eq];exact zn)
 rw [eq] at az bz
 refine ⟨G,gn,(mul_dvd_mul_iff_left dn).mp az,by rw [mul_comm];exact bz,dvd,?_⟩
 obtain ⟨R,rn,cr,vr⟩:=half54 (i:=i) _ an
 have localP (x:F):
    8*v4 i x (l.L z)≤2*v4 i x G+v4 i x (Twin.core47 (f.a z))+2*v4 i x y.E ∧
    24*v4 i x (l.L z)+3*v4 i x D≤6*v4 i x G+4*v4 i x (Twin.core47 (f.a z))+5*v4 i x y.E:=by
  have h:=lower_gcd54 (i:=i) x _ _ zn
  change min _ _≤v4 i x Zq at h
  rw [eq,vmul i x dn gn,vmul i x dn (pow_ne_zero _ ln),vpow i x ln,vmul i x hn mn] at h
  have hu:=vdvd i x (mul_ne_zero an y.en) dc
  rw [vpow i x ln,vmul i x an y.en] at hu
  have un:4*v4 i x (l.L z)≤v4 i x (f.a z)+v4 i x y.E:=by omega
  have cs:v4 i x (Twin.core47 (f.a z))=2*v4 i x R:=by rw [cr,vpow i x rn];norm_num
  have fix:v4 i x (f.a z)≤2*v4 i x H+1 ∨
    (v4 i x D=0∧v4 i x (f.a z)+v4 i x (b.m z)≤v4 i x y.E+1):=by
   by_cases ht:0<v4 i x b.T
   ·exact .inl (hx x ht)
   right
   rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at ht
   have va:=y.va i x
   have vj:=y.vj i x
   have vv:v4 i x D≤v4 i x Ndom:=(b.triple_score50 (l.sub hz) x).1
   have:=vnn i x D
   have:=vnn i x g.t
   have:=vnn i x (p.FF b.y)
   rw [b.me (l.sub hz)]
   change _∧_+v4 i x y.m≤_
   omega
  have e:=val54 _ _ _ _ _ _ (v4 i x D+v4 i x G) _ _ (vnn i x _) (tr x) (ms x) (vnn i x _) (vr x) cs
   (vnn i x H) (by omega) (vnn i x D) (vnn i x _) un fix
  omega
 let S0:=((l.L z).map i).roots.toFinset ∪ (D.map i).roots.toFinset
 have u:=Finset.sum_le_sum (s:=S0) (fun x _=>(localP x).1)
 have v:=Finset.sum_le_sum (s:=S0) (fun x _=>(localP x).2)
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at u v
 have e:=vFull i (l.L z) S0 Finset.subset_union_left
 have d:=vFull i D S0 Finset.subset_union_right
 have:=vSum i (Twin.core47 (f.a z)) S0
 have:=vSum i G S0
 have:=vSum i y.E S0
 have td:D.natDegree=y.D.n3:=Twin.triple_degree49
 unfold C0
 omega

private theorem payMu54 {z:K} (hz:z∈l.V) (H:K[X]) (hn:H≠0)
  (hx:∀x:F,0<v4 i x b.T→v4 i x (f.a z)≤2*v4 i x H+1)
  (hc:2*H.natDegree≤(Twin.core47 (f.a z)).natDegree):
  let y:=b.row z (l.sub hz)
  let D:=loc (Twin.triple49 y.D)
  ∃G:K[X],G≠0∧G∣l.L z^2∧G*D∣H*b.m z∧D∣H*b.m z ∧
   4*(b.m z).natDegree+6*(4*(l.L z).natDegree)+2*H.natDegree+4*b.κ+2*r.l.natDegree≤
    2097155+b.B.natDegree+2*D.natDegree+6*G.natDegree ∧
   4*178367+4*(4*(l.L z).natDegree)+2*H.natDegree+4*b.κ+2*r.l.natDegree≤
    2097155+b.B.natDegree+2*D.natDegree+4*G.natDegree:=by
 dsimp only
 let a:=b.row z (l.sub hz)
 obtain ⟨G,gn,gl,gd,dd,cu,cv⟩:=l.row54 hz H hn hx
 refine ⟨G,gn,gl,gd,dd,?_⟩
 rw [Twin.triple_degree49]
 rw [a.a] at cu cv hc
 have bd:=tripleB51 (b:=b) (l.sub hz)
 have st:cost a.D+r.l.natDegree=b.κ:=b.sameκ _ (l.sub hz)
 have cn:(cost a.D:ℤ)=(a.D.W_F:ℤ)-5242874:=by
  have low:=a.D.hWF_lo
  change 5242875≤a.D.W_F+1 at low
  change ((a.D.W_F+1-5242875:ℕ):ℤ)=(a.D.W_F:ℤ)-5242874
  omega
 have fee:924463*cost a.D+1205709*r.l.natDegree+75537*(Twin.core47 (a.D.gj 2)).natDegree≤
   281289000000+1110330*a.D.n3:=by
  have card:r.l.natDegree=a.D.n0+a.D.n1:=by rw [a.lh,loc_deg,low_card]
  have pay:=a.unpaid
  unfold FourthRow47 at pay
  have deg:=Twin.deggcd47 _ a.D.g2_ne_zero
  have d:=(degABC a.D).1
  omega
 have m:2*(b.m z).natDegree≤b.κ+r.l.natDegree+a.E.natDegree:=by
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
 have ll:=l.ld z hz
 unfold a at *
 constructor<;>linarith only [fee,st,cu,cv,hc,bd,m,w,j,h,ll,Nat.zero_le r.l.natDegree,Nat.zero_le (b.row _ (l.sub hz)).D.n3,Nat.zero_le (b.row _ (l.sub hz)).E.natDegree,Nat.zero_le (Twin.core47 ((b.row _ (l.sub hz)).D.gj 2)).natDegree]

private theorem det54 (A:Matrix (Fin 4) (Fin 4) K[X]) (G:Fin 4→K[X])
  (gn:∀j,G j≠0) (H D:K[X]) (a:Fin 4→ℕ)
  (bound:∀j k,2*(A j k).natDegree≤(G j).natDegree+a k)
  (d:∀j k,G j * (![D,1,1,1]:Fin 4→K[X]) k∣(![H,1,1,1]:Fin 4→K[X]) k * A j k):
  (∏j,G j)*D∣H*A.det∧2*A.det.natDegree≤(∏j,G j).natDegree+∑j,a j:=by
 rw [Matrix.det_apply']
 constructor
 ·rw [Finset.mul_sum]
  refine Finset.dvd_sum ?_
  intro σ _
  rw [mul_left_comm]
  apply dvd_mul_of_dvd_right
  have dv:=Finset.prod_dvd_prod_of_dvd (s:=Finset.univ)
   (fun j=>G (σ j) * (![D,1,1,1]:Fin 4→K[X]) j) (fun j=>(![H,1,1,1]:Fin 4→K[X]) j * A (σ j) j)
   (fun j _=>d (σ j) j)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp σ G] at dv
  simpa [Fin.prod_univ_four] using dv
 ·have sumG:(∏j,G j).natDegree=∑j,(G j).natDegree:=natDegree_prod _ _ (fun j _=>gn j)
  rw [sumG]
  let N:=(∑j,(G j).natDegree)+(∑j,a j)
  suffices (∑σ:Equiv.Perm (Fin 4),(↑(↑(Equiv.Perm.sign σ):ℤ):K[X]) * ∏j,A (σ j) j).natDegree≤
    N/2 by unfold N at *;omega
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
   rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp [h]
  rw [h,zero_add]
  apply (natDegree_prod_le _ _).trans
  have row:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bound (σ j) j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp σ (fun j=>(G j).natDegree)] at row
  unfold N;omega

private theorem fund54 (w:Fin 4→K) (hw:∀j,w j∈l.V) (M:ℕ) (mode:Bool)
  (fix:(mode=true∧∀j,(b.m (w j)).natDegree=M)∨(mode=false∧M=178367)):
  ∃(H D:K[X]) (U:ℕ),H≠0∧D≠0 ∧
   4*M+4*U+2*(if mode then U else 0)+2*H.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*D.natDegree ∧
   ∀j,∃G:K[X],G≠0∧G∣l.L (w j)^2∧G*D∣H*b.m (w j)∧D∣H*b.m (w j) ∧
    4*(l.L (w j)).natDegree≤G.natDegree+U:=by
 obtain ⟨t,_,hm⟩:=Finset.exists_min_image Finset.univ
   (fun j=>(Twin.core47 (f.a (w j))).natDegree) Finset.univ_nonempty
 obtain ⟨H,hn,eq,half⟩:=half54 (i:=i) (f.a (w t)) (f.an _ (b.row _ (l.sub (hw t))).hz)
 let D:=loc (Twin.triple49 (b.row _ (l.sub (hw t))).D)
 let U:=(2097155+b.B.natDegree+2*D.natDegree-(4*M+2*H.natDegree+4*b.κ+2*r.l.natDegree))/(if mode then 6 else 4)
 have rows (j:Fin 4):
   ∃G:K[X],G≠0∧G∣l.L (w j)^2∧G*D∣H*b.m (w j)∧D∣H*b.m (w j) ∧
    4*M+(if mode then 6 else 4)*(4*(l.L (w j)).natDegree)+2*H.natDegree+4*b.κ+2*r.l.natDegree≤
     2097155+b.B.natDegree+2*D.natDegree+(if mode then 6 else 4)*G.natDegree:=by
  have hc:=hm j (Finset.mem_univ j)
  rw [eq,natDegree_pow] at hc
  have hx (x:F) (ht:0<v4 i x b.T):v4 i x (f.a (w j))≤2*v4 i x H+1:=by
   rw [b.sameA _ (l.sub (hw j)) _ (l.sub (hw t)) x ht]
   exact half x
  have dh:loc (Twin.triple49 (b.row _ (l.sub (hw j))).D)=D:=by
   unfold D Twin.triple49
   rw [b.orders _ (l.sub (hw j)) _ (l.sub (hw t))]
  have h:=l.payMu54 (hw j) H hn hx hc
  dsimp only at h
  rw [dh] at h
  obtain ⟨G,gn,gl,gd,dd,h1,h2⟩:=h
  refine ⟨G,gn,gl,gd,dd,?_⟩
  rcases fix with ⟨rfl,he⟩|⟨rfl,rfl⟩
  ·rw [he j] at h1
   exact h1
  ·exact h2
 refine ⟨H,D,U,hn,loc_nonzero _,?_,?_⟩
 ·obtain ⟨G,_,gl,_,_,pay⟩:=rows 0
  have hd:=natDegree_le_of_dvd gl (pow_ne_zero _ (l.ln (hw 0)))
  rw [natDegree_pow] at hd
  unfold U
  cases mode<;>simp only [ite_true,Bool.false_eq_true,ite_false] at pay ⊢<;>omega
 ·intro j
  obtain ⟨G,gn,gl,gd,dd,pay⟩:=rows j
  refine ⟨G,gn,gl,gd,dd,?_⟩
  unfold U
  cases mode<;>simp only [ite_true,Bool.false_eq_true,ite_false] at pay ⊢<;>omega

omit [CharP F 2] [IsAlgClosed F] in
private theorem vanish52 {z:K} (y:AbRow g p z)
  (m n G Ξ:K[X]) (gn:G≠0) (yn:Ξ≠0) (gm:G∣Ξ*m) (gn':G∣Ξ*n)
  (md:4*m.natDegree+2*Ξ.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*G.natDegree)
  (nd:4*n.natDegree+2*Ξ.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*G.natDegree)
  (dvd:g.t∣m*g.h 0+n*g.h 1):m*p.B 0+n*p.B 1=0∧m*p.A 0+n*p.A 1=0:=by
 obtain ⟨v,e⟩:=dvd
 have d0:=congrArg derivative (p.Wlin g m n v e)
 rw [derivative_add,derivative_fourth,zero_add,derivative_mul,derivative_fourth,
  mul_zero,add_zero,derivative_mul (f:=g.t^2),derivative_square,zero_mul,zero_add] at d0
 have mu:IsUnit Ndom.derivative:=by
  rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have dvd52:G^2*g.t^2∣Ξ^2*(m*p.B 0+n*p.B 1)^4:=by
  apply mu.dvd_mul_left.mp
  rw [mul_left_comm,d0,mul_left_comm,mul_comm (G^2)]
  apply mul_dvd_mul_left
  have ev:G∣Ξ*(g.t*v):=by
   rw [←e,mul_add,←mul_assoc,←mul_assoc Ξ]
   exact dvd_add (dvd_mul_of_dvd_left gm _) (dvd_mul_of_dvd_left gn' _)
  rw [show Ndom*g.t^2*v^4+r.l*(m^4*s.v 0+n^4*s.v 1)=
    (g.t*v)^2*(Ndom*v^2)+m^2*(r.l*m^2*s.v 0)+n^2*(r.l*n^2*s.v 1) by ring,
    derivative_add,derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_mul (f:=m^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=n^2),derivative_square,zero_mul,zero_add,mul_add,mul_add,
    ←mul_assoc,←mul_assoc (Ξ^2) _ _,←mul_assoc (Ξ^2) _ _]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (by rw [←mul_pow];exact pow_dvd_pow_of_dvd ev _) _)
    (dvd_mul_of_dvd_left (by rw [←mul_pow];exact pow_dvd_pow_of_dvd gm _) _))
    (dvd_mul_of_dvd_left (by rw [←mul_pow];exact pow_dvd_pow_of_dvd gn' _) _)
 have vz:m*p.B 0+n*p.B 1=0:=by
  by_contra nz
  have deg:=natDegree_le_of_dvd dvd52 (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ nz))
  rw [natDegree_mul (pow_ne_zero _ gn) (pow_ne_zero _ g.tn),natDegree_mul (pow_ne_zero _ yn)
   (pow_ne_zero _ nz),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at deg
  have d0 (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree≤
    2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
   by_cases vv:p.B j=0
   ·rw [vv,natDegree_zero]
    have bz:=p.bz48 g b.B b.κ b.bn b.vd y
    omega
   exact p.bdegree48 g b.B b.κ b.bn b.vd j vv
  have e0:=d0 0
  have e1:=d0 1
  have f0:=natDegree_mul_le (p:=m) (q:=p.B 0)
  have f1:=natDegree_mul_le (p:=n) (q:=p.B 1)
  have c:=natDegree_add_le (m*p.B 0) (n*p.B 1)
  omega
 refine ⟨vz,?_⟩
 apply mul_right_cancel₀ y.bb
 rw [zero_mul,Parts.BB,part]
 linear_combination (p.A 0+C (z^q)*p.A 1)*vz+(m*C (z^q)-n)*p.pair_AB g 0 1
private theorem μ_charge54 (w:Fin 4→K) (hw:∀j,w j∈l.V)
  (M U V:ℕ) (H D:K[X]) (hn:H≠0) (dn:D≠0)
  (pay:4*M+4*U+2*V+2*H.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*D.natDegree)
  (rows:∀j,∃G:K[X],G≠0∧G∣l.L (w j)^2∧G*D∣H*b.m (w j)∧D∣H*b.m (w j) ∧
    4*(l.L (w j)).natDegree≤G.natDegree+U)
  (mm:∀j,(b.m (w j)).natDegree≤M)
  (u v c:Fin 4→K[X])
  (shape:∀j,(u j=0∧v j=0∧(c j).natDegree=0) ∨
   (l.L (w j)^2∣u j∧l.L (w j)^2∣v j∧l.L (w j)^2∣c j ∧
    (u j).natDegree≤2*(l.L (w j)).natDegree∧(v j).natDegree≤2*(l.L (w j)).natDegree ∧
    ((c j).natDegree=0∨((c j).natDegree≤2*(l.L (w j)).natDegree∧V=U)))) :
  ∃G Ξ:K[X],G≠0∧Ξ≠0∧∀a:Fin 4→K[X],(∀j,(a j).natDegree≤(b.m (w j)).natDegree) →
   (∀j,b.m (w j)∣a j) → G∣Ξ*μ u v c a ∧
   4*(μ u v c a).natDegree+2*Ξ.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*G.natDegree:=by
 have local54 (j:Fin 4):∃G:K[X],G≠0 ∧
   ∀p:K[X],p.natDegree≤M→b.m (w j)∣p→
   ∀k:Fin 4,G * (![D,1,1,1]:Fin 4→K[X]) k∣(![H,1,1,1]:Fin 4→K[X]) k * ![p,u j,v j,c j] k ∧
   2*(![p,u j,v j,c j] k).natDegree≤G.natDegree+(![2*M,U,U,V]:Fin 4→ℕ) k:=by
  obtain ⟨G,gn,gl,gd,de,gdg⟩:=rows j
  rcases shape j with ⟨u0,v0,c0⟩|⟨uu,vv,cc,ud,vd,cd⟩
  ·refine ⟨1,one_ne_zero,?_⟩
   intro p mp hp k
   have dt:D∣H*p:=de.trans (mul_dvd_mul_left H hp)
   fin_cases k<;>simp [u0,v0,c0,dt]<;>omega
  refine ⟨G,gn,?_⟩
  intro p mp hp k
  have dg:G*D∣H*p:=gd.trans (mul_dvd_mul_left H hp)
  have a:=gl.trans uu
  have d:=gl.trans vv
  have e:=gl.trans cc
  fin_cases k<;>simp [a,d,e,dg]<;>omega
 choose G gn hh using local54
 have non:(∏j,G j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>gn j
 refine ⟨(∏j,G j)*D,H,mul_ne_zero non dn,hn,?_⟩
 intro a ad am
 let R:=Matrix.of (fun j:Fin 4=> ![a j,u j,v j,c j])
 obtain ⟨dv,dd⟩:=det54 R G gn H D ![2*M,U,U,V]
  (fun j k=>(hh j (a j) ((ad j).trans (mm j)) (am j) k).2)
  (fun j k=>(hh j (a j) ((ad j).trans (mm j)) (am j) k).1)
 refine ⟨dv,?_⟩
 change 4*R.det.natDegree+_+_+_≤_
 rw [natDegree_mul non dn]
 simp [Fin.sum_univ_succ] at dd
 omega

theorem orth_std (w:Fin 4→ K) (hw:∀j,w j∈l.V)
  (same:∀j k,(b.m (w j)).natDegree=(b.m (w k)).natDegree):
  Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)):=by
 let M:=(b.m (w 0)).natDegree
 obtain ⟨H,D,U,hn,dn,fit,rows⟩:=l.fund54 w hw M true (Or.inl ⟨rfl,fun j=>same j 0⟩)
 obtain ⟨G,Ξ,gn,yn,price⟩:=l.μ_charge54 w hw M U U H D hn dn fit rows (fun j=>(same j 0).le) (l.X0 w) (l.X1 w) (l.X2 w) (fun j=>by
   right
   refine ⟨dvd_refl _,dvd_mul_left _ _,dvd_mul_left _ _,(natDegree_pow _ _).le,?_,Or.inr ⟨?_,rfl⟩⟩
   all_goals simp only [X1,X2]<;>apply natDegree_mul_le.trans<;>rw [natDegree_pow,natDegree_C,natDegree_pow,mul_zero,zero_add])
 obtain ⟨d0,dd0⟩:=price (P0 (b:=b) w) (fun j=>le_rfl) (fun _=>dvd_refl _)
 obtain ⟨d1,dd1⟩:=price (P1 (b:=b) w) (fun j=>by
  unfold P1;apply natDegree_mul_le.trans;rw [natDegree_C,zero_add]) (fun j=>dvd_mul_left _ _)
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ g.tn ?_
  exact fun j=>l.second _ (hw j)
 have e:=vanish52 (b:=b) (b.row _ (l.sub (hw 0))) _ _ _ _ gn yn d0 d1 dd0 dd1 h
 exact ⟨h,e.1,e.2⟩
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
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp [w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree≤0:=by fin_cases j<;>simp [mask]
 have zero:l.u2=0:=by simp [u2,k.1,k.2]
 obtain ⟨H,D,U,hn,dn,fit,rows⟩:=l.fund54 w hw 178367 false (Or.inr ⟨rfl,rfl⟩)
 let u:Fin 4→K[X]:=fun j=>if j=3 then 0 else l.X0 w j
 let v':Fin 4→K[X]:=fun j=>if j=3 then 0 else l.X1 w j
 obtain ⟨G,Ξ,gn,yn,price⟩:=l.μ_charge54 w hw 178367 U 0 H D hn dn fit rows (fun j=>b.mdg (l.sub (hw j))) u v' mask (fun j=>by
   by_cases hj:j=3
   ·subst j
    simp [u,v',mask]
   have z0:mask j=0:=by fin_cases j<;>first | rfl | exact (hj rfl).elim
   right
   simp only [u,v',if_neg hj,z0,X0,X1]
   refine ⟨dvd_refl _,dvd_mul_left _ _,dvd_zero _,(natDegree_pow _ _).le,?_,Or.inl natDegree_zero⟩
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_C,natDegree_pow,mul_zero,zero_add])
 obtain ⟨d0,dd0⟩:=price (P0 (b:=b) w) (fun j=>le_rfl) (fun _=>dvd_refl _)
 obtain ⟨d1,dd1⟩:=price (P1 (b:=b) w) (fun j=>by
  unfold P1;apply natDegree_mul_le.trans;rw [natDegree_C,zero_add]) (fun j=>dvd_mul_left _ _)
 have hh:g.t∣μ u v' mask (P0 (b:=b) w)*g.h 0+μ u v' mask (P1 (b:=b) w)*g.h 1:=by
  have eq (a:Fin 4→K[X]):μ u v' mask a=μ (l.X0 w) (l.X1 w) mask a:=by
   rw [minor,minor]
   simp [u,v']
  rw [eq,eq]
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ g.tn ?_
  intro j
  have h:=l.second _ (hw j)
  change g.t^2∣l.u0*l.X0 w j+l.u1*l.X1 w j+l.u2*l.X2 w j+
    (g.t*g.h 0)*P0 (b:=b) w j+(g.t*g.h 1)*P1 (b:=b) w j at h
  simpa only [zero,zero_mul] using h
 have eq:=(vanish52 (b:=b) (b.row _ (l.sub (hw 0))) _ _ _ _ gn yn d0 d1 dd0 dd1 hh).1
 rw [minor,minor] at eq
 simp [u,v',X0,X1,P0,P1,w,Rz,weight,Parts.BB,part,-map_pow] at eq ⊢
 linear_combination eq
theorem interpolation (hq:q=1∨q=2) (k:l.a1=0∧l.c1=0):
  ∃R X0p X1p:K[X],R≠0∧∀z∈l.V,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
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
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
  (b.cross z y).natDegree≤89184+(b.β z).natDegree:=by
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw [cross,b.au hz,b.au hy];ring
 rw [e]
 apply (natDegree_sub_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤89184 by have:=b.udg hz;omega) le))
  (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤89184 by have:=b.udg hy;omega) le_rfl))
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
theorem common54 {z w:K} (hz:z∈b.W) (hw:w∈b.W):
  loc (Twin.triple49 (b.row z hz).D)∣b.A w∧loc (Twin.triple49 (b.row z hz).D)∣b.β w:=by
 constructor
 ·apply at4_dvd47 i (loc_nonzero _)
  intro x _
  by_cases ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))
  ·exact (Twin.vtriple49 i x ht).2.le.trans (b.triple_row53 hz hw x ht).2.1
  exact (le_of_not_gt ht).trans (vnn i x _)
 apply at4_dvd47 i (loc_nonzero _)
 intro x _
 by_cases ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))
 ·exact (Twin.vtriple49 i x ht).2.le.trans (b.triple_row53 hz hw x ht).2.2
 exact (le_of_not_gt ht).trans (vnn i x _)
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
 ·convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
  rw [de,de];ring
 ·unfold Parts.FF part
  linear_combination (C (z^q)-C (y^q))*o.ff
theorem apply_row {z y:K} (hy:y∈b.W):
  g.t∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
 obtain ⟨ds,fs⟩:=o.shift z y
 convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
  (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
 linear_combination b.β y*fs
theorem carry {z y:K} (hz:z∈b.W) (hy:y∈b.W):
  g.t*loc (Twin.triple49 (b.row z hz).D)∣(n+C (y^q)*m)*b.cross z y*p.FF z ∧
  g.t*loc (Twin.triple49 (b.row z hz).D)∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 have h:=o.apply_row (z:=z) hy
 rw [sub_eq_add_neg,CharTwo.neg_eq] at h
 have r0:=dvd_mul_of_dvd_right (b.fd0 hz) (n+C (y^q)*m)
 constructor
 ·convert dvd_sub (mul_dvd_mul h (b.common54 hz hz).1) (mul_dvd_mul r0 (b.common54 hz hy).1) using 1
  unfold cross;ring
 ·convert dvd_sub (mul_dvd_mul r0 (b.common54 hz hy).2) (mul_dvd_mul h (b.common54 hz hz).2) using 1
  unfold cross;ring
