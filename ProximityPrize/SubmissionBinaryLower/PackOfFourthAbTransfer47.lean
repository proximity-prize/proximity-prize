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

private theorem div_core52 {a e M q:K[X]} (an:a≠0) (en:e≠0) (mn:M≠0)
    (ha:e^4∣a*M) (pq:M∣q^2 ∨ e∣q) :
    e^4∣Twin.core47 a*M*q:=by
  rw [mul_assoc]
  refine AbRow.cgdiv ?_ ?_
  · rw [←mul_assoc];exact dvd_mul_of_dvd_left ha _
  have dd:e^4∣(a*M).derivative:=by
    obtain ⟨u,hu⟩:=ha
    rw [hu,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have s0:e^4∣a.derivative*M^2:=by
    have:=dvd_sub (dvd_mul_of_dvd_right dd M) (dvd_mul_of_dvd_left ha M.derivative)
    rw [derivative_mul,show M*(a.derivative*M+a*M.derivative)-a*M*M.derivative=a.derivative*M^2 by ring] at this
    exact this
  let φ:=algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 φ (pow_ne_zero _ en)
  intro x nz
  have ad:=left_ne_zero_of_mul nz
  have qn:=right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  have base:=vdvd φ x (mul_ne_zero an mn) ha
  have sq:=vdvd φ x (mul_ne_zero ad (pow_ne_zero _ mn)) s0
  rw [vpow φ x en,vmul φ x an mn] at base
  rw [vpow φ x en,vmul φ x ad (pow_ne_zero _ mn),vpow φ x mn] at sq
  rw [vpow φ x en,vmul φ x ad (mul_ne_zero mn qn),vmul φ x mn qn]
  have dn:=(a4 φ x a).deriv ad
  have em:=vnn φ x M
  have ql:=vnn φ x q
  have ddn:=vnn φ x a.derivative
  rcases pq with hp|hp
  · have q2:=vdvd φ x (pow_ne_zero _ qn) hp
    rw [vpow φ x qn] at q2
    omega
  · have h:=vdvd φ x qn hp
    omega

private theorem div_cut52 {G Ξ q:K[X]} (h:G∣Ξ*q):
    G∣EuclideanDomain.gcd G Ξ*q:=by
  rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul]
  apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left h _

private theorem det52 (A:Matrix (Fin 4) (Fin 4) K[X]) (G Ξ:Fin 4→K[X])
    (gn:∀j,G j≠0) (yn:∀j,Ξ j≠0) (a:Fin 4→ℕ)
    (bound:∀j k,2*(A j k).natDegree+(Ξ j).natDegree≤(G j).natDegree+a k)
    (d:∀j k,G j∣Ξ j*A j k) :
    (∏j,G j)∣(∏j,Ξ j)*A.det ∧ 2*A.det.natDegree+(∏j,Ξ j).natDegree≤(∏j,G j).natDegree+∑j,a j:=by
  rw [Matrix.det_apply']
  constructor
  · rw [Finset.mul_sum]
    refine Finset.dvd_sum ?_
    intro σ _
    rw [mul_left_comm]
    apply dvd_mul_of_dvd_right
    rw [←Equiv.prod_comp σ Ξ,←Equiv.prod_comp σ G,←Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _=> d (σ j) j)
  · have sumG:(∏j,G j).natDegree=∑j,(G j).natDegree:=natDegree_prod _ _ (fun j _=>gn j)
    have sumY:(∏j,Ξ j).natDegree=∑j,(Ξ j).natDegree:=natDegree_prod _ _ (fun j _=>yn j)
    rw [sumG,sumY]
    let N:=(∑j,(G j).natDegree)+(∑j,a j)
    have e:∑j,(Ξ j).natDegree≤N:=by
      unfold N
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _=> (Nat.le_add_left _ _).trans (bound j j))
    suffices (∑σ:Equiv.Perm (Fin 4),(↑(↑(Equiv.Perm.sign σ):ℤ):K[X]) * ∏j,A (σ j) j).natDegree≤
        (N-(∑j,(Ξ j).natDegree))/2 by unfold N at *;omega
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine natDegree_mul_le.trans ?_
    have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [h,zero_add]
    apply (natDegree_prod_le _ _).trans
    have row:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bound (σ j) j)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      Equiv.sum_comp σ (fun j=>(Ξ j).natDegree),Equiv.sum_comp σ (fun j=>(G j).natDegree)] at row
    unfold N;omega

theorem payMu52 {z:K} (hz:z∈l.V) :
    4*(b.m z).natDegree+6*((Twin.core47 ((b.row z (l.sub hz)).D.gj 2)).natDegree+
      (b.row z (l.sub hz)).E.natDegree)+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree ∧
    4*170898+16*(l.L z).natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree:=by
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
      280229000000+1110330*a.D.n3:=by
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
  have ll:=l.ld z hz
  unfold a at *
  constructor <;> linarith only [fee,st,cap,bd,m,w,j,h,ll,Nat.zero_le r.l.natDegree]


omit [CharP F 2] [IsAlgClosed F] in
private theorem vanish52 {z:K} (y:AbRow g p z)
    (m n G Ξ:K[X]) (gn:G≠0) (yn:Ξ≠0) (gm:G∣Ξ*m) (gn':G∣Ξ*n)
    (md:4*m.natDegree+2*Ξ.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*G.natDegree)
    (nd:4*n.natDegree+2*Ξ.natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*G.natDegree)
    (dvd:g.t∣m*g.h 0+n*g.h 1) : m*p.B 0+n*p.B 1=0 ∧ m*p.A 0+n*p.A 1=0:=by
  obtain ⟨v,e⟩:=dvd
  have d0:=congrArg derivative (p.Wlin g m n v e)
  rw [derivative_add,derivative_fourth,zero_add,derivative_mul,derivative_fourth,
    mul_zero,add_zero,derivative_mul (f:=g.t^2),derivative_square,zero_mul,zero_add] at d0
  have mu : IsUnit Ndom.derivative := by
    rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have dvd52 : G^2*g.t^2∣Ξ^2*(m*p.B 0+n*p.B 1)^4 := by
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
  have vz : m*p.B 0+n*p.B 1=0 := by
    by_contra nz
    have deg:=natDegree_le_of_dvd dvd52 (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ nz))
    rw [natDegree_mul (pow_ne_zero _ gn) (pow_ne_zero _ g.tn),natDegree_mul (pow_ne_zero _ yn)
      (pow_ne_zero _ nz),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at deg
    have d0 (j:Fin 2) : 4*(p.B j).natDegree+2097156+b.B.natDegree≤
        2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
      by_cases vv:p.B j=0
      · rw [vv,natDegree_zero]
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

private theorem μ_charge52 (w:Fin 4→K) (hw:∀j,w j∈l.V)
    (same:∀j k,(b.m (w j)).natDegree=(b.m (w k)).natDegree)
    (a:Fin 4→K[X]) (ad:∀j,(a j).natDegree≤(b.m (w j)).natDegree) (am:∀j,b.m (w j)∣a j):
    let G:=fun j=>l.L (w j)^4
    let Ξ:=fun j=>EuclideanDomain.gcd (G j)
       (Twin.core47 (f.a (w j))*(b.row (w j) (l.sub (hw j))).E)
    let Δ:=μ (l.X0 w) (l.X1 w) (l.X2 w) a
    (∏j,G j)≠0 ∧ (∏j,Ξ j)≠0 ∧ (∏j,G j)∣(∏j,Ξ j)*Δ ∧
    4*Δ.natDegree+2*(∏j,Ξ j).natDegree+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree+2*(∏j,G j).natDegree:=by
  intro G Ξ Δ
  let M:=(b.m (w 0)).natDegree
  let U:=(2097155+b.B.natDegree-(4*M+4*b.κ+2*r.l.natDegree))/6
  let R:=Matrix.of (fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,l.X2 w j])
  have gn (j):G j≠0:=pow_ne_zero _ (l.ln (hw j))
  have yn (j):Ξ j≠0:=by
    intro h
    exact gn j (zero_dvd_iff.mp (h ▸ (show Ξ j∣G j from EuclideanDomain.gcd_dvd_left _ _)))
  have u (j): (Ξ j).natDegree≤U ∧ 4*M+4*b.κ+2*r.l.natDegree≤2097155+b.B.natDegree:=by
    let y:=b.row (w j) (l.sub (hw j))
    have cn:=AbRow.cgne (f.an _ y.hz)
    have h:=natDegree_le_of_dvd (show Ξ j∣Twin.core47 (f.a (w j))*y.E from EuclideanDomain.gcd_dvd_right _ _)
      (mul_ne_zero cn y.en)
    have pay:=(l.payMu52 (hw j)).1
    rw [natDegree_mul cn y.en,y.a] at h
    rw [same j 0] at pay
    unfold U M y at *
    omega
  have d (j k:Fin 4):G j∣Ξ j*R j k:=by
    let y:=b.row (w j) (l.sub (hw j))
    have dc:l.L (w j)^4∣f.a (w j)*y.E:=by
      have u:IsUnit Ndom.derivative:=by rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
      have da:l.L (w j)∣y.A:=by unfold y;rw [←b.ae (l.sub (hw j)),l.ae _ (hw j)];exact dvd_mul_right _ _
      have db:l.L (w j)∣y.β:=by unfold y;rw [←b.βe (l.sub (hw j)),l.ce _ (hw j)];exact dvd_mul_right _ _
      apply u.dvd_mul_left.mp
      rw [←mul_assoc,y.aeq]
      exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)
    have mm:y.E∣(a j)^2:=by
      apply dvd_trans _ (pow_dvd_pow_of_dvd (am j) 2)
      rw [b.me (l.sub (hw j)),y.beq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have cap (k:Fin 4):k≠0→l.L (w j)∣R j k:=by
      intro ne
      fin_cases k
      · exact False.elim (ne rfl)
      · exact dvd_pow_self _ (by decide:2≠0)
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) _
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) _
    apply div_cut52
    exact div_core52 (f.an _ y.hz) (l.ln (hw j)) y.en dc
      (by by_cases e:k=0;exact Or.inl (e.symm ▸ mm);exact Or.inr (cap k e))
  have bd (j k:Fin 4):2*(R j k).natDegree+(Ξ j).natDegree≤(G j).natDegree+(![2*M,U,U,U]:Fin 4→ℕ) k:=by
    have h0:=natDegree_le_of_dvd (show Ξ j∣G j from EuclideanDomain.gcd_dvd_left _ _) (gn j)
    have h1:=(u j).1
    have h2:(a j).natDegree≤M:=(ad j).trans (same _ _).le
    have h3 (d:ℕ):(C ((w j)^q)^d*l.L (w j)^2).natDegree≤2*(l.L (w j)).natDegree:=by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_C,natDegree_pow];omega
    fin_cases k <;> simp [R,G,X0,X1,X2,natDegree_pow,-map_pow]
    all_goals have h4:=h3 2; have h5:=h3 4; unfold G at h0;rw [natDegree_pow] at h0;omega
  obtain ⟨dv,dd⟩:=det52 R G Ξ gn yn ![2*M,U,U,U] bd d
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j _=>gn j,Finset.prod_ne_zero_iff.mpr fun j _=>yn j,dv,?_⟩
  change 4*R.det.natDegree+_+_+_≤_
  simp [Fin.sum_univ_succ] at dd
  have h:=(u 0).2
  unfold U at dd
  omega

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
  obtain ⟨gn,yn,d0,dd0⟩:=l.μ_charge52 w hw same (P0 (b:=b) w) (fun j=>le_rfl) (fun _=>dvd_refl _)
  obtain ⟨_,_,d1,dd1⟩:=l.μ_charge52 w hw same (P1 (b:=b) w) (fun j=>by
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
  have hw (j:Fin 4):w j∈l.V:=by fin_cases j <;> simp [w,hz,hy,hv]
  have md (j:Fin 4):(mask j).natDegree≤0:=by fin_cases j <;> simp [mask]
  have zero:l.u2=0:=by simp [u2,k.1,k.2]
  obtain ⟨j,_,lim⟩:=Finset.exists_max_image Finset.univ (fun a:Fin 4=>(l.L (w a)).natDegree)
    Finset.univ_nonempty
  have ld (a:Fin 4):2*(l.L (w a)).natDegree≤2*(l.L (w j)).natDegree:=
    Nat.mul_le_mul_left _ (lim a (Finset.mem_univ _))
  have mc (k:Fin 4):(b.m (w k)).natDegree≤170898:=b.mdg (l.sub (hw k))
  have eq:=(l.orth w hw mask ld mc md (by simp [zero]) (by
    have pay:=(l.payMu52 (hw j)).2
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
    (b.cross z y).natDegree≤85450+(b.β z).natDegree:=by
  have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
    rw [cross,b.au hz,b.au hy];ring
  rw [e]
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤85450 by have:=b.udg hz;omega) le))
    (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤85450 by have:=b.udg hy;omega) le_rfl))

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
