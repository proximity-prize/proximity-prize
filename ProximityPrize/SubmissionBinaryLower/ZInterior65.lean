import ProximityPrize.SubmissionBinaryLower.ZGlobal60
set_option Elab.async false

set_option linter.all false

section UnitZNative65
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

section
variable {F:Type*} [Field F] [CharP F 2]
/-- In a positive Hasse derivative of a product, every summand which
differentiates a linearized factor loses its entire degree. -/
private theorem low65 (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
    (i:ℕ):
    ∃ R:F[X],R.natDegree≤p.natDegree ∧
      hasseDeriv i (M*p) = M*hasseDeriv i p+R:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 refine ⟨_,?_,rfl⟩
 apply natDegree_sum_le_of_forall_le
 intro k _
 exact natDegree_mul_le.trans (by
  have a:=hasseDeriv_linearized_natDegree_le_zero M lin (k+1) (by omega)
  have b:=natDegree_hasseDeriv_le (i-(k+1)) p
  omega)
private theorem tower65 (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
    (md:M.natDegree=2097152):
    ∃ R:F[X],R.natDegree≤4194304+p.natDegree∧
      hasseDeriv 4 (M^3*p)=M^3*hasseDeriv 4 p+R:=by
 obtain ⟨R,r,eq⟩:=low65 M p lin 4
 obtain ⟨S,s,eq2⟩:=low65 M (M*p) lin 4
 obtain ⟨T,t,eq3⟩:=low65 M (M*(M*p)) lin 4
 refine ⟨M*(M*R+S)+T,?_,?_⟩
 ·have c1:(M*p).natDegree≤2097152+p.natDegree:=natDegree_mul_le.trans (by omega)
  have c2:(M*(M*p)).natDegree≤4194304+p.natDegree:=natDegree_mul_le.trans (by omega)
  have b:(M*R+S).natDegree≤2097152+p.natDegree:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·rw[show M^3*p=M*(M*(M*p) ) by ring,eq3,eq2,eq]
  ring
theorem ceiling65 (M p U a c:F[X]) (μ:F) (mn:μ≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (hd:3*a.natDegree+c.natDegree<6291456)
    (pd:p.natDegree<2097152) (ud:4*U.derivative.natDegree<6291456)
    (eq:C μ*U^4=C μ*(a^3*c)+M^3*p):
    4*U.derivative.natDegree≤max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
 obtain ⟨R,r,hm⟩:=tower65 M p lin md
 have h:=congrArg (hasseDeriv 4) eq
 have scale (f:F[X]):hasseDeriv 4 (C μ*f)=C μ*hasseDeriv 4 f:=by
  rw[← smul_eq_C_mul,map_smul,smul_eq_C_mul]
 have fourth:hasseDeriv 4 (U^4)=U.derivative^4:=by
  simpa only[hasseDeriv_one,show (2:ℕ)^2=4 by decide,one_mul] using hasseDeriv_pow_two_pow_mul 2 1 U
 rw[scale,fourth,map_add,scale,hm,add_left_comm] at h
 have low:(C μ*hasseDeriv 4 (a^3*c)+R).natDegree≤
      max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  apply (natDegree_add_le _ _).trans
  refine max_le_max ?_ r
  rw[natDegree_C_mul mn]
  exact (B6430Wall1Hasse2.natDegree_hasseDeriv_le _ _).trans (natDegree_mul_le.trans (by rw[natDegree_pow]))
 have d:=congrArg natDegree h
 rw[natDegree_C_mul mn,natDegree_pow] at d
 by_cases zero:hasseDeriv 4 p=0
 ·rw[zero,mul_zero,zero_add] at d
  omega
 have non:M≠0:=by intro z;rw[z,natDegree_zero] at md;omega
 have high:=natDegree_mul (pow_ne_zero 3 non) zero
 rw[natDegree_pow] at high
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
 omega
private theorem flat_arith65 (a c w p u r v t x y b:ℕ)
    (cap:t≤418626) (atop:a≤t) (wt:w≤a+c)
    (cd:c≤4194300+t)
    (grad:2*a+20971520+b=5*w+12*x+8*y)
    (fac:2*a+w=4194304+p)
    (deg:4*r=6291456+p)
    (row:w+r=a+v)
    (source:v≤max (a+5242874+t) (c+u))
    (ub:4*u≤max (3*a+c) (4194304+p)):
    2097172≤3*a+5*t+12*x+8*y:=by
 rcases le_max_iff.mp source with g|g<;>rcases le_max_iff.mp ub with h|h<;>omega
theorem flat_degree65 (a c W M p U V u l:F[X]) (μ:F) (t x y b:ℕ)
    (mn:μ≠0) (an:a≠0) (wn:W≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (cap:t≤418626) (atop:a.natDegree≤t) (wt:W.natDegree≤a.natDegree+c.natDegree)
    (cd:c.natDegree≤4194300+t)
    (ud:u.natDegree≤1048575+t) (ld:l.natDegree≤5242874+t)
    (grad:2*a.natDegree+20971520+b=5*W.natDegree+12*x+8*y)
    (fac:a^2*W=M^2*p)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
    (row:a*V+W*U=0) (vp:V=a*l+c*u) (der:u+U.derivative=0):
    2097172≤3*a.natDegree+5*t+12*x+8*y:=by
 have mo:M≠0:=by intro z;rw[z,natDegree_zero] at md;omega
 have pn:p≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 2 an) wn
  rw[fac,e,mul_zero]
 have dp:=congrArg natDegree fac
 rw[natDegree_mul (pow_ne_zero 2 an) wn,natDegree_mul (pow_ne_zero 2 mo) pn,
   natDegree_pow,natDegree_pow,md] at dp
 have eq:C μ*U^4=C μ*(a^3*c)+M^3*p:=by
  rw[form]
  linear_combination M*fac
 have du:U.derivative=u:=by
  rw[add_comm] at der
  exact (eq_neg_of_add_eq_zero_left der).trans (by simp[CharTwo.neg_eq])
 have hi:3*a.natDegree+c.natDegree<6291456:=by omega
 have top:4*u.natDegree≤max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  rw[←du]
  exact ceiling65 M p U a c μ mn lin md hi (by omega) (by rw[du];omega) eq
 have dlo:(C μ*(a^3*c)).natDegree<6291456:=by
  rw[natDegree_C_mul mn]
  exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
 have dh:=natDegree_mul (pow_ne_zero 3 mo) pn
 rw[natDegree_pow,md] at dh
 have dk:=congrArg natDegree eq
 rw[natDegree_C_mul mn,natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by omega)] at dk
 have nn:U≠0:=by intro e;rw[e,natDegree_zero] at dk;omega
 have pay:a*V=W*U:=(eq_neg_of_add_eq_zero_left row).trans (by simp[CharTwo.neg_eq])
 have vn:V≠0:=by intro z;apply mul_ne_zero wn nn;rw[←pay,z,mul_zero]
 have q:=congrArg natDegree pay
 rw[natDegree_mul an vn,natDegree_mul wn nn] at q
 have src:V.natDegree≤max (a.natDegree+5242874+t) (c.natDegree+u.natDegree):=by
  rw[vp]
  exact (natDegree_add_le _ _).trans
    (max_le_max (natDegree_mul_le.trans (by omega)) natDegree_mul_le)
 exact flat_arith65 _ _ _ _ _ _ _ t x y b cap atop wt cd grad (by omega) (by omega) q.symm src top

end
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 480000
set_option maxRecDepth 1520
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

theorem root_bound65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (fac:z43_rhs D=z43_lhs D*H) (x:L):
  ((D.gj 2).map ι).rootMultiplicity x≤
    (z43J D H).rootMultiplicity x+(z43_poly (z43_sites D 0)).rootMultiplicity x ∧
  2*(Ndom.map ι).rootMultiplicity x ≤ 2*((D.gj 2).map ι).rootMultiplicity x+
     (z43W D).rootMultiplicity x:=by
 have rel:=(z43_gradient_native S mid fac).2 x
 by_cases hx:∃ i:I,z43_node i=x
 ·obtain ⟨i,rfl⟩:=hx
  have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
  dsimp only at hu
  have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
  have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
  have hC_dvd:(X-C (z43_node i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
   have hrec:=native_receiver_power D mid i
   have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
    rw[← map_pow]; ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[hnode]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
   hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
  have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (z43_node i) :=
   (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
  rw[hM] at hu
  obtain ⟨par,lo,_⟩:=hu
  simp only[z43_site,hM,z43W,z43_poly_ord] at rel ⊢
  clear * - par lo rel hCge
  by_cases a:D.k i=0
  ·simp only [a,↓reduceIte,Nat.zero_ne_one] at rel ⊢
   omega
  by_cases b:D.k i=1
  ·simp only [b,↓reduceIte,Nat.one_ne_zero] at rel ⊢
   omega
  simp only [a,b,↓reduceIte] at rel ⊢
  omega
 push Not at hx
 have hM:=rootMultiplicity_Ndom_outside x hx
 have nz (k:ℕ):x∉z43_sites D k:=by
  intro h
  obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
  exact hx i he
 have hu:=z43_normal S mid R T normal 0 x
 dsimp only at hu
 obtain ⟨par,lo,_⟩:=hu
 simp only[nz,↓reduceIte,hM,z43W,z43_poly_ord] at rel ⊢
 rw[hM] at par
 clear * - par lo rel
 by_cases ha:((D.gj 2).map ι).rootMultiplicity x≤2
 ·interval_cases e:((D.gj 2).map ι).rootMultiplicity x<;> omega
 omega
theorem degree_bound65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (fac:z43_rhs D=z43_lhs D*H) (wn:z43W D≠0):
  ((D.gj 2).map ι).natDegree ≤ (z43J D H).natDegree+D.n0 ∧
  (Ndom.map ι)^2 ∣ ((D.gj 2).map ι)^2*z43W D:=by
 have loc:=root_bound65 S mid R T normal fac
 have jn:=(z43_gradient_native S mid fac).1
 have nn:=mul_ne_zero jn (z43_poly_n (z43_sites D 0))
 have div:((D.gj 2).map ι)∣z43J D H*z43_poly (z43_sites D 0):=by
  apply z43_dvd (z43_an D) nn
  intro x
  rw[rootMultiplicity_mul nn]
  exact (loc x).1
 have deg:=natDegree_le_of_dvd div nn
 rw[natDegree_mul jn (z43_poly_n _),z43_poly_deg,z43_zero] at deg
 refine ⟨deg,?_⟩
 have n:=mul_ne_zero (pow_ne_zero 2 (z43_an D)) wn
 apply z43_dvd (pow_ne_zero 2 z43_mn) n
 intro x
 rw[rootMultiplicity_mul n,rootMultiplicity_pow_eq _ z43_mn,rootMultiplicity_pow_eq _ (z43_an D)]
 exact (loc x).2

theorem auxdeg65 (D:KerD45Data):
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 c.natDegree≤4194300+(D.W_F-5242874) ∧
 u.natDegree≤1048575+(D.W_F-5242874) ∧
 l.natDegree≤5242874+(D.W_F-5242874):=by
 intro c u l
 constructor
 ·have h:=D.natDegree_gj_le 0
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at h
  simp only[c,zero_pow (by decide:4≠0),map_zero,mul_zero,add_zero,natDegree_map_eq_of_injective ι.injective]
  clear * - h
  omega
 ·constructor
  ·have h:=D.two_mul_natDegree_Pj_le 2
   change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at h
   have e2:D.A0sh 0 2=D.Pj 2:=by
    change D.Pj 2+C 0*D.Bsh 0 2=D.Pj 2
    simp
   rw[show u=((D.A0sh 0 2).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e2,natDegree_comp_X_sq]
   clear * - h
   omega
  ·have h:=D.two_mul_natDegree_Pj_le 0
   change 2*(D.Pj 0).natDegree≤D.W_F-0 at h
   have e0:D.A0sh 0 0=D.Pj 0:=by
    change D.Pj 0+C ((0:K)^2)*D.Pj 1+C ((0:K)^4)*D.Pj 2+C 0*D.Bsh 0 0=D.Pj 0
    simp
   rw[show l=((D.A0sh 0 0).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e0,natDegree_comp_X_sq]
   clear * - h
   omega
theorem flat_native65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (cap:D.W_F-5242874≤418626)
  (flat:(H*z43_poly (z43_sites D 1)).derivative=0):
  ((D.gj 2).map ι).natDegree≤D.n0+(H*z43_poly (z43_sites D 1)).natDegree ∧
  2097172≤3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=z43_poly (z43_sites D 0)
 let m:=z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have mm:m≠0:=z43_poly_n _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[z43_poly_ord];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]

 have w0:W≠0:=hmap_ne _ wn
 obtain ⟨U,mu,up⟩:=short_clear60 a c M W (d.map ι) (v.map ι) (ι μ) m0 w0 (hmap_ne _ dn) gg ff
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W (D.ResY.map ι) (a*l+c*u) n m H U (ι μ)
   m0 z43_mn mu rr gg eq up
 have z:A=0:=by
  rw[flat,mul_zero] at ae
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ae).resolve_left (C_ne_zero.mpr m0))
 have dz:=short_derive60 a c M W (a*l+c*u) n m U A u l rel gg rfl du dl
 rw[z,mul_zero,derivative_zero,mul_zero] at dz
 have kill:u+U.derivative=0:=(mul_eq_zero.mp dz.symm).resolve_left
   (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm)) w0)
 rw[z,mul_zero] at rel
 have pay:a*(a*l+c*u)+W*U=0:=(mul_eq_zero.mp rel.symm).resolve_left
   (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm))
 obtain ⟨ad,p,fac⟩:=degree_bound65 S mid R T normal eq w0
 have hb:(z43J D H).natDegree=(H*z43_poly (z43_sites D 1)).natDegree:=by
  unfold z43J
  rw[derivative_mul,flat,mul_zero,add_zero,show (Ndom.map ι).derivative=C (ι μ) from mu,natDegree_C_mul m0]
 rw[hb,Nat.add_comm] at ad
 refine ⟨ad,?_⟩
 have grad:=z43_gradient a c M W (D.ResY.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*z43J D H=W^5*n^12*m^8 at grad
 have e:=congrArg natDegree grad
 have an:a≠0:=z43_an D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ z43_mn)) (z43_gradient_native S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ z43_mn),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    z43_M,z43_poly_deg,z43_poly_deg,z43_zero,z43_first] at e
 have ge:2*a.natDegree+20971520+(z43J D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=auxdeg65 D
 change a^2*W=M^2*p at fac
 have wt:W.natDegree≤a.natDegree+c.natDegree:=by
  rw[←gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 exact flat_degree65 a c W (Ndom.map ι) p U (a*l+c*u) u l (ι μ) (D.W_F-5242874) D.n0 D.n1 (z43J D H).natDegree
   m0 an w0 z43_linear z43_M cap (z43_t D) wt cd ud ld ge fac up pay rfl kill
theorem steep_native65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (small:(H*z43_poly (z43_sites D 1)).natDegree<2097152)
  (nflat:(H*z43_poly (z43_sites D 1)).derivative≠0):
  2097172≤3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=z43_poly (z43_sites D 0)
 let m:=z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have mm:m≠0:=z43_poly_n _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[z43_poly_ord];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have w0:W≠0:=hmap_ne _ wn
 have jl:2097152≤(z43J D H).natDegree:=by
  obtain ⟨md0,nn0,_⟩:=B6407ExteriorNative.locator_structure
  have sm:((Ndom.map ι).derivative*(H*z43_poly (z43_sites D 1))).natDegree<2097152:=by
   rw[derivative_map,md0,Polynomial.map_C]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_C];omega)
  have big:2097152≤(Ndom.map ι*(H*z43_poly (z43_sites D 1)).derivative).natDegree:=by
   rw[natDegree_mul z43_mn nflat,z43_M];omega
  unfold z43J
  rw[derivative_mul,natDegree_add_eq_right_of_natDegree_lt (lt_of_lt_of_le sm big)]
  exact big
 have grad:=z43_gradient a c M W (D.ResY.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*z43J D H=W^5*n^12*m^8 at grad
 have e:=congrArg natDegree grad
 have an:a≠0:=z43_an D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ z43_mn)) (z43_gradient_native S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ z43_mn),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    z43_M,z43_poly_deg,z43_poly_deg,z43_zero,z43_first] at e
 have ge:2*a.natDegree+20971520+(z43J D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=auxdeg65 D
 have wt:W.natDegree≤a.natDegree+c.natDegree:=by
  rw[←gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 change c.natDegree≤4194300+(D.W_F-5242874) at cd
 change 2097172≤3*a.natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1
 clear * - ge jl wt cd
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end UnitZNative65

section UnitZInterior65
section EarlierProof
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open Polynomial B6445Zero B6430ZeroMiddleDirect
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]

def location65 (M n m q l:ℕ):Prop:=
 (M=0∧n=0∧m=0∧q=0∧l=0)∨
 (M=1∧n=1∧m=0∧q=0∧l=0)∨
 (M=1∧n=0∧m=1∧q=1∧l=2)∨
 (M=1∧n=0∧m=0∧q=3∧l=4)

private theorem count65 (a c M n m w f b j A r s q l:ℕ)
    (site:location65 M n m q l)
    (cq:q≤c) (lo:a+c-1≤w) (one:a+c=1→w=0)
    (par:w%4=(2*a+2*M)%4)
    (pr:f+12*n+8*m=a+11*M+b)
    (gr:2*a+10*M+j=5*w+12*n+8*m)
    (ao:a+n≤A)
    (units:2*M+A+j=b+(4*n+2*m+w+s))
    (ro:2*a+min (a+c) (w+M)≤4*r)
    (fr:min (a+4*min (a+l) (c+min s (r-1))) (c+4*w)≤f):
    a≤n+b:=by
 by_contra! h
 rcases site with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
 ·by_cases e:a+c=1
  ·have:=one e;omega
  omega
 ·omega
 ·omega
 ·omega

private theorem sumord65 {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^min i j∣p+q:=
 dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans e) ((pow_dvd_pow _ (min_le_right i j)).trans f)
private theorem prodord65 {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^(i+j)∣p*q:=by rw[pow_add];exact mul_dvd_mul e f
private theorem poword65 {x:F} {p:F[X]} {i:ℕ} (e:(X-C x)^i∣p) (k:ℕ):
    (X-C x)^(k*i)∣p^k:=by rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd e k

private theorem uint65 (a c W M U:F[X]) (x:F) (μ:F) (mn:μ≠0)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
    ∃ r:ℕ,2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x)≤4*r ∧ (X-C x)^(r-1)∣U.derivative:=by
 by_cases uz:U=0
 ·refine ⟨2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x),by omega,?_⟩
  rw[uz,derivative_zero];exact dvd_zero _
 have dvd:=prodord65 (poword65 (pow_rootMultiplicity_dvd a x) 2)
   (sumord65 (dvd_mul_of_dvd_right (prodord65 (pow_rootMultiplicity_dvd a x) (pow_rootMultiplicity_dvd c x)) (C μ))
    (prodord65 (pow_rootMultiplicity_dvd W x) (pow_rootMultiplicity_dvd M x)))
 rw[←form,←le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   rootMultiplicity_C_ne_zero _ mn,zero_add,rootMultiplicity_pow_eq _ uz] at dvd
 refine ⟨U.rootMultiplicity x,dvd,?_⟩
 by_cases zd:U.derivative=0
 ·rw[zd];exact dvd_zero _
 exact (le_rootMultiplicity_iff zd).mp (der_order48 U x zd)

theorem order65 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (bd:(H*m).derivative≠0)
  (q ell:ℕ) (site:location65 (M.rootMultiplicity x) (n.rootMultiplicity x) (m.rootMultiplicity x) q ell)
  (cq:q≤c.rootMultiplicity x) (lp:(X-C x)^ell∣l)
  (lo:a.rootMultiplicity x+c.rootMultiplicity x-1≤W.rootMultiplicity x)
  (one:a.rootMultiplicity x+c.rootMultiplicity x=1→W.rootMultiplicity x=0)
  (par:W.rootMultiplicity x%4=(2*a.rootMultiplicity x+2*M.rootMultiplicity x)%4):
  a.rootMultiplicity x≤n.rootMultiplicity x+(H*m).rootMultiplicity x:=by
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have rn:u+U.derivative≠0:=by
  intro h
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn
  rw[ev,h,mul_zero,mul_zero]
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  rootMultiplicity_C_ne_zero _ mn,rootMultiplicity_pow_eq _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at jo

 have pr:=congrArg (fun p:F[X]=>p.rootMultiplicity x) factor
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero pn (pow_ne_zero 12 nn)) (pow_ne_zero 7 mm)),
   rootMultiplicity_mul (mul_ne_zero pn (pow_ne_zero 12 nn)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero 11 M0)) hn),
   rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero 11 M0)),
   rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,rootMultiplicity_pow_eq _ M0] at pr
 have pb:P.rootMultiplicity x+12*n.rootMultiplicity x+8*m.rootMultiplicity x=
    a.rootMultiplicity x+11*M.rootMultiplicity x+B.rootMultiplicity x:=by
  rw[show B=H*m from rfl,rootMultiplicity_mul b0]
  clear * - pr;omega
 obtain ⟨r,ro,rd⟩:=uint65 a c W M U x μ mn form
 have pu:(X-C x)^min ((u+U.derivative).rootMultiplicity x) (r-1)∣u:=by
  have h:=sumord65 (pow_rootMultiplicity_dvd (u+U.derivative) x) rd
  rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
 have pv:=sumord65 (prodord65 (pow_rootMultiplicity_dvd a x) lp) (prodord65 (pow_rootMultiplicity_dvd c x) pu)
 rw[←vp] at pv
 have pf:=sumord65 (prodord65 (pow_rootMultiplicity_dvd a x) (poword65 pv 4))
   (prodord65 (pow_rootMultiplicity_dvd c x) (poword65 (pow_rootMultiplicity_dvd W x) 4))
 rw[←fr,←le_rootMultiplicity_iff pn] at pf
 exact count65 _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cq lo one par pb jo (by clear * - ao;omega) eq ro pf
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem location_native65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤422222) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (bd:(H*z43_poly (z43_sites D 1)).derivative≠0)
  (x:L) (y:K) (q ell:ℕ)
  (site:location65 ((Ndom.map ι).rootMultiplicity x) ((z43_poly (z43_sites D 0)).rootMultiplicity x)
      ((z43_poly (z43_sites D 1)).rootMultiplicity x) q ell)
  (cq:q≤((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x)
  (lp:(X-C x)^ell∣((D.A0sh y 0).comp (X^2)).map ι):
  ((D.gj 2).map ι).rootMultiplicity x≤(z43_poly (z43_sites D 0)).rootMultiplicity x+
   (H*z43_poly (z43_sites D 1)).rootMultiplicity x:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal y x
 dsimp only at hu
 obtain ⟨par,lo,one,_⟩:=hu
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform y
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid y
 let c:=(D.gj 0+D.gj 2*C (y^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh y 2).comp (X^2)).map ι
 let l:=((D.A0sh y 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=z43_poly (z43_sites D 0)
 let m:=z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have mm:m≠0:=z43_poly_n _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[z43_poly_ord];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,z43_poly_deg,z43_first,z43_M]
  have ff:=z43_factor_deg D hn eq
  omega
 have hits (x:L) (hx:x∈z43_sites D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 exact order65 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space bd q ell site cq lp lo one par

theorem steep_divides65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤422222) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (bd:(H*z43_poly (z43_sites D 1)).derivative≠0):
  ((D.gj 2).map ι).natDegree≤D.n0+(H*z43_poly (z43_sites D 1)).natDegree:=by
 have loc:=location_native65 S mid R T normal hn eq h upper small room triples hit bd
 let n:=z43_poly (z43_sites D 0)
 let B:=H*z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have dv:(D.gj 2).map ι∣n*B:=by
  apply z43_dvd (z43_an D) (mul_ne_zero nn bn)
  intro x
  rw[rootMultiplicity_mul (mul_ne_zero nn bn)]
  by_cases hx:∃ i:I,z43_node i=x
  ·obtain ⟨i,rfl⟩:=hx
   have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
   have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
   have hm0:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
   have hL:(X-C (z43_node i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
    rw[hnode]
    simpa only [Fin.val_zero,Nat.sub_zero] using
     pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
   have hC_dvd:(X-C (z43_node i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
    have hrec:=native_receiver_power D mid i
    have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
     rw[← map_pow]; ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw[hnode]
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
    hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
   have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (z43_node i) :=
    (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
   by_cases hh:D.k i=0
   ·refine loc (z43_node i) (D.y i) 0 0 ?_ ?_ ?_
    ·rw[hm0,z43_order0,z43_order0,hh]
     exact Or.inr (Or.inl (by decide))
    ·omega
    ·rw[pow_zero];exact one_dvd _
   by_cases ht:D.k i=1
   ·refine loc (z43_node i) (D.y i) 1 2 ?_ ?_ ?_
    ·rw[hm0,z43_order0,z43_order0,ht]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    ·omega
    ·exact (pow_dvd_pow _ (by omega)).trans hL
   refine loc (z43_node i) (D.y i) 3 4 ?_ ?_ ?_
   ·rw[hm0,z43_order0,z43_order0,ite_eq_right hh,ite_eq_right ht]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   ·omega
   ·exact (pow_dvd_pow _ (by omega)).trans hL
  push Not at hx
  have nz (k:ℕ):x∉z43_sites D k:=by
   intro h
   obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
   exact hx i he
  refine loc x 0 0 0 ?_ ?_ ?_
  ·rw[rootMultiplicity_Ndom_outside x hx,z43_poly_ord,z43_poly_ord,ite_eq_right (nz 0),ite_eq_right (nz 1)]
   exact Or.inl (by decide)
  ·omega
  ·rw[pow_zero];exact one_dvd _
 have de:=natDegree_le_of_dvd dv (mul_ne_zero nn bn)
 rw[natDegree_mul nn bn,show n=z43_poly (z43_sites D 0) from rfl,z43_poly_deg,z43_zero] at de
 exact de

theorem interior65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (bound:D.W_F-5242874≤418626)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤422222)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  ((D.gj 2).map ι).natDegree≤D.n0+D.n1+h ∧
  3*(D.W_F-5242874)≤3*D.n0+4*(D.n1+h)+4:=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega
 have triples:(z43_sites D 3).card=D.n3:=by
  rw[z43_sites,Finset.card_map]
  unfold KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (z43_sites D 1) (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(z43_site D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈z43_sites D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  simp[z43bonus,h3] at hl hh
  omega
 have bb:(H*z43_poly (z43_sites D 1)).natDegree≤D.n1+h:=by
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first];omega
 by_cases flat:(H*z43_poly (z43_sites D 1)).derivative=0
 ·obtain ⟨ad,low⟩:=flat_native65 S mid R T normal hn eq bound flat
  clear * - bb ad low upper;omega
 have low:=steep_native65 S mid R T normal hn eq (by clear * - bb small;omega) flat
 have ad:=steep_divides65 S mid R T normal hn eq h upper small space triples ht flat
 clear * - bb ad low upper;omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end UnitZInterior65
