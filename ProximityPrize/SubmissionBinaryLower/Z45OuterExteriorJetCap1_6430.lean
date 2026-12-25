import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.le (.add (.add (.add (.add (.mul 1040 (.v 0)) (.mul 12974 (.v 2))) (.mul 31246 (.v 3))) (.mul 8 (.v 4))) (.mul 4 (.v 5))) (.add (.add (.add (.sub (.mul 31246 (.k 1477460)) (.k 1)) (.mul 1040 (.v 0))) (.mul 2 (.sub (.k 238080) (.sub (.v 1) (.k 5242874))))) (.mul 12978 (.v 2)))
private noncomputable def fz1:FQC.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.v 1) (.k 1048574)) (.v 4)) (.v 5)) (.mul 3 (.v 6))) (.mul 5 (.v 2)))
private noncomputable def fz2:FQC.R:=.le (.k 1477460) (.v 3)
private noncomputable def fz3:FQC.R:=.eq (.add (.add (.add (.v 4) (.v 5)) (.v 6)) (.v 2)) (.v 3)
private noncomputable def fz4:FQC.R:=.lt (.k 344696199) (.add (.sub (.v 1) (.v 2)) (.mul 6176 (.sub (.v 3) (.v 0))))
private noncomputable def fz5:FQC.R:=.le (.add (.v 1) (.mul 1614 (.v 4))) (.add (.sub (.mul 2 (.add (.add (.add (.add (.mul 3088 (.v 0)) (.mul 807 (.v 4))) (.mul 100 (.v 5))) (.mul 291 (.v 6))) (.mul 807 (.v 7)))) (.k 1)) (.mul 1918 (.sub (.v 8) (.k 1048574))))
private noncomputable def fz6:FQC.R:=.le (.add (.add (.mul 6176 (.v 3)) (.mul 1614 (.v 7))) (.mul 1918 (.v 9))) (.v 2)
private noncomputable def fz7:FQC.R:=.eq (.v 10) (.sub (.sub (.v 8) (.k 1048574)) (.v 9))
private noncomputable def fz8:FQC.R:=.le (.v 10) (.k 75500)
private noncomputable def fz9:FQC.R:=.le (.v 6) (.k 255600)
private noncomputable def fz10:FQC.R:=.le (.v 5) (.k 255130)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3],[1,2,31252,(-6)]⟩]
private theorem fzk0:FQC.allOk 7 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz4,fz5,fz6,fz7,fz8,fz9,fz10],[1,1,1,(-1918),1918,582,200]⟩]
private theorem fzk1:FQC.allOk 11 fzc1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68ZInterior65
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
    (cap:t≤408626) (atop:a≤t) (wt:w≤a+c)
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
    (cap:t≤408626) (atop:a.natDegree≤t) (wt:W.natDegree≤a.natDegree+c.natDegree)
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
  (cap:D.W_F-5242874≤408626)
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
  (small:D.n1+h≤390000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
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
  (small:D.n1+h≤390000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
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
  (bound:D.W_F-5242874≤408626)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤390000)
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
end Batch68ZInterior65

section Batch68ZFlat64
set_option linter.all false

set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Flat64
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation (priority := high) "X" => Polynomial.X
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
private def vec:List BF64:=[elt 13236086554595669924,elt 16074664927088864708,
 elt 3101288186067323443,elt 7712670178082088654,elt 17559111414312254341]

/-- Detect the high term independently of the four Frobenius powers of the lower one. -/
private theorem readHigh:readVec η 3 vec Hi=1:=by
 rw[read_linear,show dot 3 vec high6=1 by decide +kernel,map_one]
private theorem readLow (k:ℕ) (hk:k≤3):readVec η 3 vec (Lo^(2^k))=0:=by
 rw[linear_shift,read_linear]
 have z:dot 3 vec (shift k low6)=0:=by interval_cases k<;>decide +kernel
 rw[z,map_zero]

private theorem normalise {a b c:ℕ} {q:F[X]} (pk:Packed S a b c q)
 (ed:S.e.natDegree=0) (en:S.e≠0) : Packed S 0 0 c q:=by
 let u:=S.e.coeff 0
 have ec:S.e=C u:=eq_C_of_natDegree_eq_zero ed
 have un:u≠0:=by intro z;apply en;rw[ec,z,C_0]
 obtain ⟨W,dw,h⟩:=pk
 refine ⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have eq:=h R σ x y nil hJ hU he
 rw[ec,eval₂_C] at eq
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow, mul_assoc,←eq]
 rw[←mul_assoc,←map_pow σ u a,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ un),map_one,one_mul]

private def Clean (q:F[X]) : Prop :=
 ∀ i,128< i → ¬256∣i → q.coeff i=0
private theorem Clean.addScaled {x y:F[X]} (a:Clean x) (b:Clean y) (z:F):
 Clean (x+C z*y):=by
 intro i hi ni
 rw[coeff_add,coeff_C_mul,a i hi ni,b i hi ni,mul_zero,add_zero]
private theorem Clean.multiple {q:F[X]} (c:Clean q) (hi:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra ne
 have nz:q≠0:=by intro z;rw[z,natDegree_zero] at hi;omega
 exact leadingCoeff_ne_zero.mpr nz (c _ hi ne)
private theorem cleanLinear (xs:List BF64):Clean (linear η xs):=by
 intro i hi ni
 by_contra ne
 obtain ⟨j,rfl⟩:=linear_shape η xs i ne
 have j8:8≤j:=by
  by_contra! lo
  interval_cases j <;> norm_num at hi
 exact ni (pow_dvd_pow 2 j8)

private theorem basis (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) :
 Packed S 0 0 4 S.J ∧ Clean S.J ∧ readVec η 3 vec S.J≠0 ∧
 Packed S 0 0 0 S.U ∧
 (∀ k:ℕ,k≤3 → Clean (S.U^(2^k)) ∧ readVec η 3 vec (S.U^(2^k))=0) :=by
 have h:=f.top
 have pd:p.natDegree≤4:=by omega
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack cc
 refine ⟨normalise pj ed f.en,?_,?_,normalise pu ed f.en,?_⟩
 · intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,coeff_add,coeff_C_mul,
     cleanLinear η high6 i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 · have small:readVec η 3 vec p=0:=by
    rw[←read_zero η 3 vec]
    apply read_agree
    intro j lo hi
    have b:8≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,read_add,read_scale,readHigh,small,mul_one,add_zero]
   intro z
   exact f.en (by rw[eq_C_of_natDegree_eq_zero ed,z,C_0])
 · intro k hk
   let u:=S.e.coeff 0
   have form:S.U^(2^k)=C ((u^256)^(2^k))*Lo^(2^k)+(p^(2^k))^(2^8):=by
    rw[f.eu,f.len,show S.e=C u from eq_C_of_natDegree_eq_zero ed,←map_pow (C:F →+* F[X]) u 256,mul_comm Lo,
     add_pow_char_pow _ _ 2,mul_pow,←map_pow (C:F →+* F[X]) (u^256),←pow_mul p 256,←pow_mul p (2^k),Nat.mul_comm 256]
    try rfl
   rw[form]
   constructor
   ·intro i hi ni
    rw[coeff_add,coeff_C_mul,pure_coeff _ 8 i ni,linear_shift,cleanLinear η _ i hi ni,mul_zero,add_zero]
   ·rw[read_add,read_scale,readLow η k hk,mul_zero,zero_add,←read_zero η 3 vec]
    apply read_agree
    intro j lo hi
    have h:j<8:=hi
    rw[coeff_zero,pure_coeff _ 8 _ (by interval_cases j<;>decide)]

private theorem lower {q:F[X]} (r:readVec η 3 vec q≠0):8≤q.natDegree:=by
 by_contra! h
 apply r
 rw[←read_zero η 3 vec]
 apply read_agree
 intro j lo hi
 have b:8≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem cutTop (x y:F[X]) (d:ℕ) (hx:x.natDegree=d) (hy:y.natDegree=d) (pos:0<d):
 ∃ z:F,z≠0 ∧ (x+C z*y).natDegree<d:=by
 have xn:x≠0:=by intro n;rw[n,natDegree_zero] at hx;omega
 have yn:y≠0:=by intro n;rw[n,natDegree_zero] at hy;omega
 refine ⟨-x.leadingCoeff/y.leadingCoeff,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr xn))
   (leadingCoeff_ne_zero.mpr yn),?_⟩
 let z:= -x.leadingCoeff/y.leadingCoeff
 have le:(x+C z*y).natDegree≤d:=
  (natDegree_add_le ..).trans (max_le hx.le ((natDegree_C_mul_le ..).trans hy.le))
 change (x+C z*y).natDegree<d
 by_contra! h
 have eq:=le_antisymm le h
 have nz:x+C z*y≠0:=by intro u;rw[u,natDegree_zero] at eq;omega
 apply leadingCoeff_ne_zero.mpr nz
 rw[leadingCoeff,eq,coeff_add,coeff_C_mul,show x.coeff d=x.leadingCoeff by rw[←hx];rfl,
   show y.coeff d=y.leadingCoeff by rw[←hy];rfl]
 exact (congrArg (x.leadingCoeff+·) (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr yn))).trans (add_neg_cancel _)

private theorem cube (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=1024)
 (x:F[X]) (cx:Clean x) (dx:x.natDegree=3072):
 ∃ z:F,2176≤(x+C z*S.U^3).natDegree ∧ (x+C z*S.U^3).natDegree≤2816:=by
 obtain ⟨z,nz,dz⟩:=cutTop x (S.U^3) 3072 dx (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have yl:y.natDegree=128:=by
  have dl:(Lo).natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  have ln:Lo≠0:=by intro h;rw[h,natDegree_zero] at dl;omega
  unfold y
  rw[natDegree_mul ln (pow_ne_zero _ f.en),natDegree_pow,ed,dl]
 have yt:y≠0:=by intro h;rw[h,natDegree_zero] at yl;omega
 have d:(S.U^2*y).natDegree=2176:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) yt,natDegree_pow,dy,yl]
 have dc:(y^2*p^256).natDegree≤1280:=by
  apply natDegree_mul_le.trans
  have:=f.top
  rw[natDegree_pow,natDegree_pow,yl]
  omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have cub:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc]
  congr 1
  rw[u,add_pow_char _ _ 2,add_mul]
  rw[←pow_mul p 256 2,←pow_add,←pow_mul p 3]
  try rfl
 have kill (i:ℕ) (hi:2176≤ i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,cx i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   pure_coeff _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 · by_contra! small
   have g:=kill 2176 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,←d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) yt)) g.symm
 · by_contra! high
   have g:=kill (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have nn:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr nn g


private def sep64 (d:ℕ) : Prop := ∀ i:ℕ, d+32≤1024*i ∨ 1024*i+32≤d

private theorem priceAxis (u:Axis S 0 0 0 0 1024) (len:S.ℓ=256)
 {x:F[X]} (pk:Packed S 0 0 4 x) (dx:8≤x.natDegree)
 (lim:x.natDegree≤8192) (sep:x.natDegree<128 ∨ sep64 x.natDegree):
 Cut S 768:=by
 have nz:x≠0:=by intro n;rw[n,natDegree_zero] at dx;omega
 have a:Axis S 0 0 4 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,nz,by rw[zero_add],pk⟩
 rcases sep with small|big
 · apply grid u a (flat S) 1 1 0 7 2 _ (by decide) (by rw[len];decide)
   · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have hj:j.val=0∨j.val=1:=by omega
     have hj':j'.val=0∨j'.val=1:=by omega
     rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
      simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
   · omega
   · decide
 apply grid u a (flat S) 142 1 0 31 254 _ (by decide) (by rw[len];decide)
 · rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   have s:=big (i.val-i'.val)
   have s':=big (i'.val-i.val)
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 · omega
 · decide

private theorem dyadic (xs:List BF64) (i:ℕ) (big:1024< i) (miss:¬2048∣i):
 (linear η xs).coeff i=0:=by
 by_contra ne
 obtain ⟨j,rfl⟩:=linear_shape η xs i ne
 have b:11≤j:=by
  by_contra! hj
  interval_cases j <;>norm_num at big
 exact miss (pow_dvd_pow 2 b)

private theorem topSplit (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (z:F) (x:F[X]) (eq:x=S.J+C z*S.U^8) (big:1024<x.natDegree):
 2048∣x.natDegree:=by
 by_contra miss
 have nz:x≠0:=by intro w;rw[w,natDegree_zero] at big;omega
 apply leadingCoeff_ne_zero.mpr nz
 let i:=x.natDegree
 have d:p.natDegree< i:=by have:=f.top;omega
 have hd:(Lo*S.e^256).natDegree≤128:=by
  apply natDegree_mul_le.trans
  have ld:(Lo).natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  rw[ld,natDegree_pow,ed]
 have dy8:((Lo*S.e^256)^8).natDegree< i:=by rw[natDegree_pow];omega
 change x.coeff i=0
 rw[eq,coeff_add,coeff_C_mul,f.eu,f.len,show (8:ℕ)=2^3 from rfl,add_pow_char_pow _ _ 2,
    coeff_add,show (2^3:ℕ)=8 by decide,coeff_eq_zero_of_natDegree_lt dy8,←pow_mul,show (256*8:ℕ)=2^11 by decide,pure_coeff _ 11 _ miss,
    f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm Hi,coeff_add,coeff_C_mul,
    dyadic η high6 i big miss,coeff_eq_zero_of_natDegree_lt d]
 ring

private def pivot:List BF64:=[elt 5149165486786560771,elt 9750926821521175300]

/-- Project to the coefficients of degrees 64 and 128. This projection
separates the square of the lower polynomial from the lower polynomial
itself, even after deletion of the coefficient of degree 256. -/
private theorem diagonal (u z w:F) (un:u≠0) (zn:z≠0) :
 ∃ l:F,64≤(C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree ∧
   (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256).natDegree<256:=by
 let y:=C u*Lo
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un]
  exact linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
 have d:(C z*y^2+C w*y).natDegree=256:=by
  have l:(C z*y^2).natDegree=256:=by rw[natDegree_C_mul zn,natDegree_pow,yd]
  have r:(C w*y).natDegree≤128:=(natDegree_C_mul_le ..).trans yd.le
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega),l]
 obtain ⟨l,_,e⟩:=cutTop _ (X^256) 256 d (natDegree_X_pow _) (by decide)
 refine ⟨l,?_,e⟩
 have a:readVec η 6 pivot Lo=0:=by
  rw[read_linear,show dot 6 pivot low6=0 by decide +kernel,map_zero]
 have b:readVec η 6 pivot (Lo^2)=1:=by
  rw[show Lo^2=Lo^(2^1) from rfl,linear_shift,read_linear,
    show dot 6 pivot (shift 1 low6)=1 by decide +kernel,map_one]
 have c:readVec η 6 pivot (X^256)=0:=by
  rw[←read_zero η 6 pivot]
  apply read_agree
  intro j hj jk
  have jk':j<8:=jk
  interval_cases j<;>norm_num[coeff_X_pow]
 by_contra! g
 have p0:readVec η 6 pivot (C z*(C u*Lo)^2+C w*(C u*Lo)+C l*X^256)=0:=by
  rw[←read_zero η 6 pivot]
  apply read_agree
  intro j hj _
  have b0:64≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) hj
  rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
 rw[read_add,read_add,read_scale,read_scale,read_scale,mul_pow,←map_pow,read_scale,
    read_scale,a,b,c,mul_zero,mul_zero,mul_zero,mul_one,add_zero,add_zero] at p0
 exact mul_ne_zero zn (pow_ne_zero 2 un) p0

private theorem sixth (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (x:F[X]) (cx:Clean x) (z w:F) (nz:z≠0):
 let r:=x+C z*S.U^6+C w*S.U^5
 4160≤r.natDegree ∧ (r.natDegree≤4351 ∨ 256∣r.natDegree):=by
 let u:=(S.e.coeff 0)^256
 have un:u≠0:=by
  apply pow_ne_zero
  intro n;apply f.en;rw[eq_C_of_natDegree_eq_zero ed,n,C_0]
 let y:=C u*Lo
 have d:p.natDegree=4:=by have:=f.top;omega
 have pn:p≠0:=by intro n;rw[n,natDegree_zero] at d;omega
 have yd:y.natDegree=128:=by
  rw[show y=C u*Lo from rfl,natDegree_C_mul un]
  exact linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
 have he:S.U=y+p^256:=by
  rw[f.eu,f.len,eq_C_of_natDegree_eq_zero ed,←map_pow,mul_comm Lo]
 have u4:S.U^4=y^4+p^1024:=by
  rw[he,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2,←pow_mul,show (256*2^2:ℕ)=1024 by decide]
 have u2:S.U^2=y^2+p^512:=by
  rw[he,add_pow_char _ _ 2,←pow_mul]
 obtain ⟨l,lo,hi⟩:=diagonal η u z w un nz
 let g:=C z*y^2+C w*y+C l*X^256
 change 64≤g.natDegree at lo
 change g.natDegree<256 at hi
 have gn:g≠0:=by intro n;rw[n,natDegree_zero] at lo;omega
 let main:=p^1024*g
 have dg:main.natDegree=4096+g.natDegree:=by
  unfold main;rw[natDegree_mul (pow_ne_zero _ pn) gn,natDegree_pow,d]
 have tr:(y^4*S.U^2).natDegree≤2560:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,natDegree_pow,yd,dy]
 have sr:(y^4*S.U).natDegree≤1536:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow,yd,dy]
 let r:=x+C z*S.U^6+C w*S.U^5
 have f6:S.U^6=y^4*S.U^2+p^1024*y^2+(p^6)^(2^8):=by
  calc
   _ = S.U^4*S.U^2:=by ring
   _ = y^4*S.U^2+p^1024*S.U^2:=by rw[u4,add_mul]
   _ = _:=by rw[u2];ring
 have f5:S.U^5=y^4*S.U+p^1024*y+(p^5)^(2^8):=by
  calc
   _ = S.U^4*S.U:=by ring
   _ = y^4*S.U+p^1024*S.U:=by rw[u4,add_mul]
   _ = _:=by rw[he];ring
 have eq:r=x+C z*(y^4*S.U^2)+C w*(y^4*S.U)+main+
    C z*(p^6)^(2^8)+C w*(p^5)^(2^8)-C l*(p^4*X)^(2^8):=by
  unfold r main g
  rw[f6,f5,mul_pow (p^4) X]
  ring
 have keep (i:ℕ) (big:4160≤ i) (miss:¬256∣i):r.coeff i=main.coeff i:=by
  rw[eq]
  simp only [coeff_sub,coeff_add,coeff_C_mul,cx i (by omega) miss,
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U^2).natDegree< i by omega),
    coeff_eq_zero_of_natDegree_lt (show (y^4*S.U).natDegree< i by omega),
    pure_coeff (p^6) 8 i miss,pure_coeff (p^5) 8 i miss,pure_coeff (p^4*X) 8 i miss,
    mul_zero,add_zero,zero_add,sub_zero]
 have nz0:main≠0:=mul_ne_zero (pow_ne_zero _ pn) gn
 have large:main.natDegree≤r.natDegree:=by
  by_contra! n
  have e:=keep main.natDegree (by omega) (by omega)
  rw[coeff_eq_zero_of_natDegree_lt n] at e
  exact leadingCoeff_ne_zero.mpr nz0 e.symm
 refine ⟨le_trans (by omega : 4160≤main.natDegree) large,?_⟩
 by_cases b:r.natDegree≤4351
 · exact Or.inl b
 right
 by_contra miss
 have k:=keep r.natDegree (by omega) miss
 rw[coeff_eq_zero_of_natDegree_lt (show main.natDegree<r.natDegree by omega)] at k
 have rn:r≠0:=by intro n;rw[n,natDegree_zero] at b;omega
 exact leadingCoeff_ne_zero.mpr rn k

private theorem sixthPrice (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=1024) (u:Axis S 0 0 0 0 1024) (pu:Packed S 0 0 0 S.U)
 (x:F[X]) (cx:Clean x) (px:Packed S 0 0 4 x) (dx:x.natDegree=6144):
 Cut S 768:=by
 obtain ⟨z,nz,dd⟩:=cutTop x (S.U^6) 6144 dx (by rw[natDegree_pow,dy]) (by decide)
 let g:=x+C z*S.U^6
 have v:Packed S 0 0 0 (S.U^6):=pu.pow 6
 have pk:Packed S 0 0 4 g:=px.add ((v.scale z).raise (by decide))
 change g.natDegree<6144 at dd
 by_cases hit:g.natDegree=5120
 · obtain ⟨w,_,dw⟩:=cutTop g (S.U^5) 5120 hit (by rw[natDegree_pow,dy]) (by decide)
   have r:Packed S 0 0 0 (S.U^5):=pu.pow 5
   obtain ⟨lb,st⟩:=sixth η f ed dy x cx z w nz
   change 4160≤(g+C w*S.U^5).natDegree at lb
   change (g+C w*S.U^5).natDegree≤4351 ∨ 256∣(g+C w*S.U^5).natDegree at st
   apply priceAxis u f.len (pk.add ((r.scale w).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 have six:=sixth η f ed dy x cx z 0 nz
 simp only [map_zero,zero_mul,add_zero] at six
 change 4160≤g.natDegree ∧ (g.natDegree≤4351 ∨ 256∣g.natDegree) at six
 apply priceAxis u f.len pk (by omega) (by omega)
 right;intro i;omega

/-- With constant denominator and lower degree 1024, subtract powers of
the lower polynomial from the higher polynomial. At degree 6144 the
sixth power can leave a degree 5120 term, removed by the fifth power.
The two-coordinate projection controls the remainder in either case. -/
theorem price (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=1024):
 Cut S 768:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f ed dy
 have u:Axis S 0 0 0 0 1024:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:Packed S 0 0 4 x) (cx:Clean x) (rx:readVec η 3 vec x≠0)
   (k:ℕ) (hk:k≤3) (dx:x.natDegree=2^k*1024):
   ∃ z:F, ∃ y:F[X], y=x+C z*S.U^(2^k) ∧ Packed S 0 0 4 y ∧ Clean y ∧
     readVec η 3 vec y≠0 ∧ y.natDegree<2^k*1024:=by
  obtain ⟨z,_,dz⟩:=cutTop x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk
  have pk:Packed S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨z,_,rfl,px.add ((pk.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[read_add,read_scale,r,mul_zero,add_zero];exact rx
 obtain ⟨a,x,eq,px,cx,rx,dx⟩:=go S.J pj cj rj 3 (by decide) (by rw[f.jd,ed];decide)
 have bx:x.natDegree≤1024 ∨ 2048∣x.natDegree:=by
  by_cases hi:1024<x.natDegree
  ·exact Or.inr (topSplit η f ed dy a x eq hi)
  exact Or.inl (by omega)
 by_cases six:x.natDegree=6144
 ·exact sixthPrice η f ed dy u pu x cx px six
 obtain ⟨y,py,cy,ry,iy⟩:∃ y:F[X],Packed S 0 0 4 y ∧ Clean y ∧
   readVec η 3 vec y≠0 ∧ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  ·obtain ⟨_,y,_,py,cy,ry,dy'⟩:=go x px cx rx 2 (by decide) d
   exact ⟨y,py,cy,ry,dy'⟩
  exact ⟨x,px,cx,rx,by norm_num at dx;omega⟩
 have interval (q:F[X]) (c:Clean q):q.natDegree≤128 ∨ 256∣q.natDegree:=by
  by_cases b:128<q.natDegree
  ·exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have hy:=interval y cy
 by_cases big:y.natDegree=3072
 · obtain ⟨z,l,r⟩:=cube η f ed dy y cy big
   have v:Packed S 0 0 0 (S.U^3):=pu.pow 3
   apply priceAxis u f.len (py.add ((v.scale z).raise (by decide))) (by omega) (by omega)
   right;intro i;omega
 by_cases mid:y.natDegree>2048
 ·apply priceAxis u f.len py (by omega) (by omega)
  right;intro i;omega
 obtain ⟨z,pz,cz,rz,iz⟩:∃ z:F[X],Packed S 0 0 4 z ∧ Clean z ∧
   readVec η 3 vec z≠0 ∧ z.natDegree<2048:=by
  by_cases d:y.natDegree=2048
  ·obtain ⟨_,z,_,pz,cz,rz,dz⟩:=go y py cy ry 1 (by decide) d
   exact ⟨z,pz,cz,rz,dz⟩
  exact ⟨y,py,cy,ry,by omega⟩
 have endcase (v:F[X]) (pv:Packed S 0 0 4 v) (cv:Clean v) (rv:readVec η 3 vec v≠0)
    (iv:v.natDegree<2048) (ne:v.natDegree≠1024):Cut S 768:=by
  have hv:=interval v cv
  apply priceAxis u f.len pv (lower η rv) (by omega)
  by_cases sm:v.natDegree<128
  ·exact Or.inl sm
  right;intro i;omega
 by_cases hit:z.natDegree=1024
 ·obtain ⟨_,v,_,pv,cv,rv,dv⟩:=go z pz cz rz 0 (by decide) hit
  exact endcase v pv cv rv (by norm_num at dv;omega) (by norm_num at dv;omega)
 exact endcase z pz cz rz iz hit
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Flat64
end Batch68ZFlat64

section Batch68Z45OuterExteriorJetCap1_6430
set_option linter.all false

section UnitGroupOfStrongFourthGates6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Peak42
private theorem g2_src_early:
  affineMoments 1048575 1380 45590 1381 =
   ![954271,877929320,0,920574297754340,953024541750180485,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_mid:
  affineMoments 1048575 1380 45590 45589 =
   ![61983415,1434116872640,0,1503779057194665740,45716982068821414559525,0,0,0]:=by
 apply extendPairReceipt 1048575 1380 45590 1381 22104 0 1380 0 1381 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 1380 45590 45590 =
   ![61984795,1434179785460,0,1503845026003945730,45719989520867680023635,0,0,0]:=by
 rw[show (45590:ℕ)=45589+1 by decide,momentsNext,g2_src_mid]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 1380 45590 =
   (61984795,1434179785460,1503845026003945730,45719989520867680023635):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 1379 45585 1380 =
   ![952890,876023540,0,918575945443730,950266815561538685,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_mid:
  affineMoments 1048575 1379 45585 45584 =
   ![61932308,1432764238358,0,1502360718768158698,45668836674249077331623,0,0,0]:=by
 apply extendPairReceipt 1048575 1379 45585 1380 22102 0 1379 0 1380 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 1379 45585 45585 =
   ![61933687,1432827098694,0,1502426632544029767,45671841287808384140919,0,0,0]:=by
 rw[show (45585:ℕ)=45584+1 by decide,momentsNext,g2_cof_mid]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 1379 45585 =
   (61933687,1432827098694,1502426632544029767,45671841287808384140919):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 15627 1380=322691192398∧localMoment 15627 1380=3512307138716067:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 15627 1379=322467587392∧localMoment 15627 1379=3509762571903043:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3596_1550:
  rankKerD 15625 1380=322606808645∧localMoment 15625 1380=3510958819711015:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 15624 1379=322341105520∧localMoment 15624 1379=3507741687761745:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 16143 1380=344831191756∧localMoment 16143 1380=3871832330303603:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 16141 1379=344504733699∧localMoment 16141 1379=3867589537032655:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3000_1550:
  rankKerD 15623 1380=322522435936∧localMoment 15623 1380=3509610845830963:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 15621 1379=322214648479∧localMoment 15621 1379=3505721579539535:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 22110 1380=654260460775∧localMoment 22110 1380=9947613119601095:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 22107 1379=653621005192∧localMoment 22107 1379=9936361289394883:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 31246*A6430+1040*(regular f).card+2*238080+12978*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 15627
 else if f.k i=1 then 15625
 else if f.k i=2 then (if i∈regular f then 16143 else 15623)
 else 22110
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 520 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1380:ℤ)*(T+1)-q*localMoment m 1380 -
  ((rankKerD (m-k) 1379:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1379)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 15627 0 +
 (n₁:ℤ)*gate2LocalCost q T H 15625 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 15623 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 16143 2 +
 (n₃:ℤ)*gate2LocalCost q T H 22110 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1312036359*q
 ((W+1)*(((T:ℤ)+1)*61984795-q*1434179785460) -
  (((T:ℤ)+1)*1503845026003945730-q*45719989520867680023635)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*61933687-q*1432827098694) -
  (((T:ℤ)-H+1)*1502426632544029767-q*45671841287808384140919)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 16143 1380 520 45589:ℤ)*((T:ℤ)+1380*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -33105140899033807554154+81123708022560398*t+220898883513157512*n₀+110431703012216324*n₁ -76428295736060*n₃+699740277600*nₑ
  else
   -33105107600196738563542+81123700218915836*t+220898945782514340*n₀+110431775906050400*n₁ -70424347099220*n₃+783256503120*nₑ
 else
  if upper=false then
   -66210281772841046492728+162247415983289325*t+441797766857950122*n₀+220863405940263984*n₁ -152856591415492*n₃+1399480555200*nₑ
  else
   -66210215175166908511504+162247400376000201*t+441797891396663778*n₀+220863551727932136*n₁ -140848694141812*n₃+1566513006240*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (31246*A6430-1+1040*(nᵣ:ℤ)+2*(238080-t)+12978*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_4192_1550.1,g2_loc_4192_1550.2,g2_loc_4192_1549.1,g2_loc_4192_1549.2,
   g2_loc_3596_1550.1,g2_loc_3596_1550.2,g2_loc_3595_1549.1,g2_loc_3595_1549.2,
   g2_loc_3060_1550.1,g2_loc_3060_1550.2,g2_loc_3058_1549.1,g2_loc_3058_1549.2,
   g2_loc_3000_1550.1,g2_loc_3000_1550.2,g2_loc_2998_1549.1,g2_loc_2998_1549.2,
   g2_loc_3850_1550.1,g2_loc_3850_1550.2,g2_loc_3847_1549.1,g2_loc_3847_1549.2,part] <;>
  ring
private theorem gate2_endpoint_positive (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate2Pass (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
 0<gate2EncodedMargin q true t n₀ n₁ n₃ nₑ
theorem gate2_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤85200) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1334*(n₀+n₁)≤408626000:=by
 have result:1000*t+1334*(n₀+n₁)≤408626000:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤51109 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤1312094319*q) ∧
  weightedSupportDegree Q wY≤53649697547 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(15626:ℤ)*((Az z).card-(A6430:ℤ))≤115063000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*45589≤ W) (r:q*45589≤ T+1):
  (linearDimension 1048575 W 1380 q T 45589 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*61984795-q*1434179785460) -
    (((T:ℤ)+1)*1503845026003945730-q*45719989520867680023635):=by
 have ss:=dimension_eq_moments 1048575 W 1380 q T 45589 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*45584≤ W-WF) (r:q*45584≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1379 q (T-H) 45584 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*61933687-q*1432827098694) -
    (((T:ℤ)-H+1)*1502426632544029767-q*45671841287808384140919):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 1379 q (T-H) 45584 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 exact cleared_from_solution hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 15627 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 15625 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 15623 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 16143 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 22110 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671500)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (1040:ℤ) else 0) +
    (if i∈three f then (12974:ℤ) else 0) +
    (if i∈Az then (31246:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   1040*((regular f).card:ℤ)+12974*((three f).card:ℤ)+31246*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(gate2Weight f:ℤ) =
   31246*A6430-1+1040*((regular f).card:ℤ) +
    2*(238080-((f.WF-5242874:ℕ):ℤ))+12978*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1477460:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1477460:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 exact Int.not_le.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f7 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,gapLo,hA,hpartZ,trivial⟩
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5671500)
  (hnr:2097152-265000-255599≤ nr):
  let W:=31246*1477460+1040*nr+2*238080+12978*n₃-2*(wf-5242874)-1
  1048575*45589≤ W∧1048575*45584≤ W-wf∧wf≤ W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5671500)
  (hn₃:n₃≤85200)
  (hwt:Wq+1040*nr ≤
   (31246*1477460+1040*nr+2*238080+12978*n₃-2*(wf-5242874)-1) +
    1380*(wf-1048574)):
  Wq≤53649697547:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤265000)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤255599)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤83500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤408626000):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:Gate2Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=1312036359*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    31246*A6430-1+1040*((regular f).card:ℤ) +
    2*(238080-((f.WF-5242874:ℕ):ℤ))+12978*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤255599:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-265000-255599≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*45589≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*45584≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 1380 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 1379 q (T-H)):=by
   have hd:gate2Depth f i≤22110:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(1380+2*gate2Depth f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1379+2*(gate2Depth f i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 1380 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 1379 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 1380 q T 45589 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 1379 q (T-H) 45584 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=16143:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1380 520 45589 (T+1380*H))) =
     (regular f).card*(feeRows 16143 1380 520 45589*(T+1380*H+1)):=by
   exact fixed_tests_sum48 16143 1380 520 45589 (T+1380*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 1380 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1380 520 45589 (T+1380*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1379 q (T-H) 45584) <
    Fintype.card (TotalSlots wY W 1380 q T 45589) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i-f.k i) 1379 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 1379 q (T-H) 45584 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 16143 1380 520 45589:ℤ)*((T:ℤ)+1380*H+1)) <
     (linearDimension wY W 1380 q T 45589 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1379 q (T-H) 45584 2:ℤ)+_ <
     (linearDimension 1048575 W 1380 q T 45589 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 16143 1380 520 45589*(T+1380*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 16143 1380 520 45589:ℤ)*((T:ℤ)+1380*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1380) (q:=q) (T:=T) (H:=H) (J:=45589)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 520) (regular f) 520
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤1312094319*q:=by
   intro j a
   have:T+1380*H≤1312094319*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤53649697547:=by
   have h1:weightedSupportDegree Q wY+1040*(regular f).card ≤
     W+1380*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(15626:ℤ)*((Az z).card-(A6430:ℤ))≤115063000:=by
   intro z hz
   have hsite (i:I):
     (31252:ℤ)+1378*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (12978:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+1040*((regular f).card:ℤ) ≤
     (31246*A6430-1+1040*((regular f).card:ℤ) +
      2*(238080-((f.WF-5242874:ℕ):ℤ))+12978*((three f).card:ℤ)) +
     1380*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(115063000:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Peak42
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
section
end
end UnitGroupOfStrongFourthGates6430

section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
section
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![17506313,96647979115,1176885759,101342637916331916,692491128484391874780,12443263789379181633,11866834019677,1128928354561]
private theorem srcPrefix1759:
  affineMoments 1048575 1918 9124 1919 = ![1842240,2355610880,0,2470033500690560,3553760699118543200,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1918 9124 9125 = ![15666951,78688754468,0,82511046284035088,508228422641936434475,0,0,0]:=by
 apply extendPairReceipt 1048575 1918 9124 1919 3603 0 1918 0 1919 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1918 9124 11043=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1918 9124 9125 959 1 1917 2 1917 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![17489518,96511534323,1175046397,101199565343407482,691203261470875523850,12418271577543259827,11842999563045,1126576422405]
private theorem cofPrefix1758:
  affineMoments 1048575 1917 9120 1918 = ![1840321,2351930238,0,2466174073345731,3546358317471161178,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1917 9120 9120 = ![15650156,78561506486,0,82377617254317042,507128823320827451223,0,0,0]:=by
 apply extendPairReceipt 1048575 1917 9120 1918 3601 0 1917 0 1918 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1917 9120 9121 = ![15652073,78578989526,0,82395949531148556,507296013685530858903,0,0,0]:=by
 rw[show (9121:ℕ)=9120+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1917 9120 11037 = ![17489517,96511523286,1175044480,101199553770287124,691203133738346132604,12418249391871533541,11842978405116,1126572747516]:=by
 apply extendPairReceipt 1048575 1917 9120 9121 958 1 1917 2 1915 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1917 9120 11038=cofactorMoments6430:=by
 rw[show (11038:ℕ)=11037+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430 (t n₀ n₁ v E z r B F:ℤ) (hf:0≤F) (hle:F≤n₁)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤408626) (hzt:z≤t) (supply:z≤r+n₀+v+E+F+B)
  (band:(20971520+780*v≤103*n₀+190*n₁+103*(8*t+12*n₀+7*n₁-2097176)∨8388608+160*v≤12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -2154311634507085260637+7675406211269073*t+17558274719862062*n₀+8777508909929000*n₁-8615262913677320*v+604333764785062*E-807210015844127*z+806000959389612*r+46397268574600*F ∧
  0 < -2154521879633702162869+7675405564156907*t+17558383203730194*n₀+8777618134098830*n₁-8614797030620356*v+604024520220736*E-807253492560816*z+805086502300444*r+46279585020400*F ∧
  0 < -2154676468713587529016+7675362087440218*t+17558493046750110*n₀+8777727977118746*n₁-8614797030620356*v+604094754419344*E-807166471071044*z+804955970136752*r+46265973741600*F ∧
  0 < -4308623264105996219174+15350812405048628*t+35116549399715486*n₀+17555017799857516*n₁-17230525807723362*v+1208667528193112*E-1614420029848892*z+1612001916941780*r+92794537043400*F ∧
  0 < -4309043754359230023638+15350811110824296*t+35116766367451750*n₀+17555236248197176*n₁-17229594041609434*v+1208049039064460*E-1614506983282270*z+1610173002763444*r+92559169935000*F ∧
  0 < -4309352932519000755932+15350724157390918*t+35116986053491582*n₀+17555455934237008*n₁-17229594041609434*v+1208189507461676*E-1614332940302726*z+1609911938436060*r+92531947377400*F :=by
 rcases band with b|b<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Part 1: Plan Constants, `64.51` P64 Allowance Receipt, and Moment Receipts -/
abbrev plan6430:Plan:=⟨3895,1918,807,9124,0,438863026,0,100,291,0⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1314,11617886536,100,96,428789,13505866545,(if q=1 then 25121655929 else 43491461785),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 3088 16796 18153092227 344696199 q (438943582*q)
   (5929000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_3087_1917:
  rankKerD 3087 1917=13777844535∧localMoment 3087 1917=38173512500466:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3088_1917:
  rankKerD 3088 1917=13787848612∧localMoment 3088 1917=38210072074629:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3088_1918:
  rankKerD 3088 1918=13793303063∧localMoment 3088 1918=38230883040385:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3187_1917:
  rankKerD 3187 1917=14797235485∧localMoment 3187 1917=41947950707766:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3188_1918:
  rankKerD 3188 1918=14813513413∧localMoment 3188 1918=42009697477385:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3377_1917:
  rankKerD 3377 1917=16839732540∧localMoment 3377 1917=49799162746136:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3379_1918:
  rankKerD 3379 1918=16868747330∧localMoment 3379 1918=49913588647900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3892_1917:
  rankKerD 3892 1917=23072170870∧localMoment 3892 1917=75933032015981:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3893_1917:
  rankKerD 3893 1917=23085262122∧localMoment 3893 1917=75991140071644:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3895_1918:
  rankKerD 3895 1918=23120998844∧localMoment 3895 1918=76148021458216:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(5454451,13787848612,-20810965756),
  (15458528,13777844535,-57370539919),
  (16277928,14797235485,-61746769619),
  (35736722,23085262122,-156881386572),
  (29014790,16839732540,-114425901764),
  (48827974,23072170870,-214989442235)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3275613,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,807200,0,642819,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,2319879150,0,7682544627,0]
def exteriorUnits6430:ℕ:=15187683
theorem exteriorUnits_eq6430:
  (∑ i:Fin 959,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 959,(a+2*i.val+1))=959*(a+1)+2*(959*958/2):=by
  have eq (i:Fin 959):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 959,if h:i<959 then (⟨i,h⟩:Fin 959).val else 0) =
    ∑ i∈Finset.range 959,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_257:
  (∑ i∈Finset.range 291,(((((1918:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=642819:=by
 have h:=sum_range_quad6430 291 1919 2 0
 have eq:(∑ i∈Finset.range 291,(((((1918:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 291,((1919:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 291,((1919:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 291,
   (((((1918:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((9124+1918:ℕ):ℤ)+5*i+1)))) =
   7682544627:=by
 have h:=sum_range_quad6430 291 21191517 33600 12
 have eq:(∑ i∈Finset.range 291,
   (((((1918:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((9124+1918:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 291,((21191517:ℤ)+(33600:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 291,((21191517:ℤ)+(33600:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_col_finite63:
  (∑ i∈Finset.range 100,(((((1918:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=807200:=by
 have h:=sum_range_quad6430 100 7676 8 0
 have eq:(∑ i∈Finset.range 100,(((((1918:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 100,((7676:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 100,((7676:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_finite63:
  (∑ i∈Finset.range 100,
   (((((1918:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((9124+1918:ℕ):ℤ)+5*i+1)))) =
   2319879150:=by
 have h:=sum_range_quad6430 100 21191517 39357 18
 have eq:(∑ i∈Finset.range 100,
   (((((1918:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((9124+1918:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 100,((21191517:ℤ)+(39357:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 100,((21191517:ℤ)+(39357:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def debtFormula6430 (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 ∑ c,n c*((primaryCoeff6430 c).1*(T+1)+(primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q +
  regularUnits6430 c*(T+(plan6430.s:ℤ)*H+1) +
  tailColumns6430 c*(T+1)+tailSpectral6430 c*H)
theorem debt_formula_eq6430 (q H:ℕ) (n:Fin 6→ℕ):
  classDebtZ50 plan6430 q H n=debtFormula6430 q H (fun c=> n c):=by
 unfold classDebtZ50 debtFormula6430
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt plan6430 q H c =
   (primaryCoeff6430 c).1*(q*plan6430.seed+1) +
   (primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_3087_1917.1,loc_3087_1917.2,
    loc_3088_1917.1,loc_3088_1917.2,
    loc_3088_1918.1,loc_3088_1918.2,
    loc_3187_1917.1,loc_3187_1917.2,
    loc_3188_1918.1,loc_3188_1918.2,
    loc_3377_1917.1,loc_3377_1917.2,
    loc_3379_1918.1,loc_3379_1918.2,
    loc_3892_1917.1,loc_3892_1917.2,
    loc_3893_1917.1,loc_3893_1917.2,
    loc_3895_1918.1,loc_3895_1918.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3895 1918 807 9124
    (q*438863026+1918*H)):ℤ)=3275613*((q:ℤ)*438863026+1918*H+1)
   rw[B6402RegularSystem.card_tests 3895 1918 807 9124 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1918 (9124+1918) (q*438863026) H 100 4 =
    807200*((q:ℤ)*438863026+1)+2319879150*H
   rw[tailBill_linear6430,tail_col_finite63,tail_spec_finite63]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1918 (9124+1918) (q*438863026) H 291 1 =
    642819*((q:ℤ)*438863026+1)+7682544627*H
   rw[tailBill_linear6430,tail_col_257,tail_spec_257]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (n:Fin 6→ℤ):ℤ:=
 2*((plan6430.base:ℤ)*A6430+(∑ c,n c*classMiss plan6430 c) +
  ((plan6430.b:ℤ)+plan6430.boost)*n 5)-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430 W T q h a.tau 1 -
  momentFormula cofactorMoments6430 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 1918*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+1918*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5651500)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤510260)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<325960001+1053*a.n3)
  (band:(20971520+780*a.n3≤103*a.n0+190*a.n1+103*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)∨8388608+160*a.n3≤12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))))
  (hEv:a.e2+3*a.n3≤255600):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:planWidth6430 a.counts =
   12509596287-1614*(a.n0+a.n1)-1032*a.e2+200*a.e1:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((9124:ℤ)+1918)+a.tau*1918≤_
  omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((9124:ℤ)+1918-5)+a.tau*(1918-1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -2154311634507085260637+7675406211269073*t+17558274719862062*a.n0+8777508909929000*a.n1-8615262913677320*a.n3+604333764785062*a.e2-807210015844127*a.tau+806000959389612*r+46397268574600*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw[hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -2154521879633702162869+7675405564156907*t+17558383203730194*a.n0+8777618134098830*a.n1-8614797030620356*a.n3+604024520220736*a.e2-807253492560816*a.tau+805086502300444*r+46279585020400*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw[hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -2154676468713587529016+7675362087440218*t+17558493046750110*a.n0+8777727977118746*a.n1-8614797030620356*a.n3+604094754419344*a.e2-807166471071044*a.tau+804955970136752*r+46265973741600*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw[hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -4308623264105996219174+15350812405048628*t+35116549399715486*a.n0+17555017799857516*a.n1-17230525807723362*a.n3+1208667528193112*a.e2-1614420029848892*a.tau+1612001916941780*r+92794537043400*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw[hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -4309043754359230023638+15350811110824296*t+35116766367451750*a.n0+17555236248197176*a.n1-17229594041609434*a.n3+1208049039064460*a.e2-1614506983282270*a.tau+1610173002763444*r+92559169935000*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw[hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -4309352932519000755932+15350724157390918*t+35116986053491582*a.n0+17555455934237008*a.n1-17229594041609434*a.n3+1208189507461676*a.e2-1614332940302726*a.tau+1609911938436060*r+92531947377400*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end
section
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(plan6430.base*A6430+(∑ i,missed plan6430 f i) +
  (plan6430.b+plan6430.boost)*(three f).card)-1
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+1918*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 959 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*959*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 959 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*959))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ)-H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ)-H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430 q H h (planWidth6430 a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430 q H h (planWidth6430 a.counts-a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ)-H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ)-5*q-h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ)-H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem width_native6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3):
  (spatialCap6430 f:ℤ)=planWidth6430 (fun c=> classCount f c):=by
 exact width_gen49 plan6430 (by decide) (missed plan6430 f) (pointClass f) (classCount f) (three f)
  (fun i=> (classify_site plan6430 f i (cap i)).2.1) (sum_class f (classMiss plan6430))
  (class_counts f cap).2.2.2.2.2.symm
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+1918*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+1918*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1918 q (q*438863026) 9124 tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*438863026) q h tau 1
  have ht:((q*438863026:ℕ):ℤ)=(q:ℤ)*438863026:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 1918 q (q*438863026) 9124 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*438863026:ℕ) q h tau 1) source6430_receipt)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1917 q (q*438863026-H) 9120 tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*438863026-H) q h tau 2
  have ht:((q*438863026-H:ℕ):ℤ)=(q:ℤ)*438863026-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 1917 q (q*438863026-H) 9120 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*438863026-H:ℕ) q h tau 2) cofactor6430_receipt)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 959 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[NativeExteriorSurplus6430]
 rw[gradedCount_card wY (spatialCap6430 f+1918*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+1918*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤16796 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤438943582*q) ∧
  weightedSupportDegree Q wY≤18153092227 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3088:ℤ)*((Az z).card-(A6430:ℤ))≤344696199)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1614*reg ≤
    2*(3088*(A6430:ℤ)+807*reg+100*ex1+291*ex2 +
     807*ex3)-1+1918*(wf-1048574))
  (hord:(2*3088)*c+2*807*ex3+1918*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤75500) (he:ex2≤255600) (hu:ex1≤255130):
  w-lineSum+2*3088*(c-(A6430:ℤ))≤344696199:=by
 exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk1 0 ⟨ζ,hwt,hord,charge,hg,he,hu,trivial⟩
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=807*r+100*u+291*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf≤5651500)
  (hev:ex2+3*ex3≤255600) (hv:ex3≤85200) (hu:ex1≤255130)
  (h:w+2*807*reg ≤
   2*(3088*1477460+(807*reg+100*ex1+291*ex2)+(807+0)*ex3)-1 +
   1918*(wf-1048574)):w≤18153092227:=by
 have h1:wf-1048574≤4602926:=by omega
 have hx:1≤2*(3088*1477460+(807*reg+100*ex1+291*ex2)+(807+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hu,Nat.zero_le ex3]
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*807*reg ≤
   2*(3088*1477460+(807*reg+100*ex1+291*ex2)+(807+0)*ex3)-1 +
   1918*(wf-1048574)):
  (w:ℤ)+1614*(reg:ℤ) ≤
   2*(3088*(1477460:ℤ)+807*(reg:ℤ)+100*(ex1:ℤ)+291*(ex2:ℤ)+807*(ex3:ℤ))-1 +
   1918*((wf:ℤ)-1048574):=by
 have hx:1≤2*(3088*1477460+(807*reg+100*ex1+291*ex2)+(807+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-- Use depth 100 on the finite first-order sites. The exterior supply
    involves the count of exactly these sites, so we retain that count in
    every corner. In the final degree bound we charge their full cost. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤510260)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤255600)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<75501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+780*(d.D.n3:ℤ)≤103*(d.D.n0:ℤ)+190*(d.D.n1:ℤ)+103*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤510260:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤255600:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤510260:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 959
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*959=1918 by decide];exact hsurp)
 have qd':Q.natDegree≤16796:=qd.trans (by decide:plan6430.J+4*plan6430.s≤16796)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤438943582*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤438943582*q:=by
   change q*438863026+1918*mixed q f.F≤438943582*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hU:(ex1 f).card≤255130:=by
  have cnt:(ex1 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have hms:(∑ i,missed plan6430 f i)=807*(regular f).card+100*(ex1 f).card+291*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=3088:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤18153092227:=by
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤255600:=by rw[hEx2Eq];exact evCap
  exact jetcap1_wmax_aux _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3088:ℤ)*((Az t).card-(A6430:ℤ))≤344696199:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤75500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1614*((regular f).card:ℤ) ≤
    2*(3088*(A6430:ℤ)+807*((regular f).card:ℤ)+100*((ex1 f).card:ℤ)+291*((ex2 f).card:ℤ) +
     807*((three f).card:ℤ))-1+1918*((f.WF:ℤ)-1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤255600:=by rw[hEx2Eq];omega
  change (2*(3088:ℤ))*((Az t).card:ℤ)+2*(807:ℤ)*((three f).card:ℤ) +
   (1918:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤510260)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤255600)
  (vCap:(three f).card≤85200)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<75501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+780*(d.D.n3:ℤ)≤103*(d.D.n0:ℤ)+190*(d.D.n1:ℤ)+103*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤408626:=by omega
 have cm:rho.natDegree*mixed q f.F≤408626*(42*q):=Nat.mul_le_mul dr height
 have reserve:408626*(42*q)≤10000000000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*959*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 959
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6445Outer
end UnitZ45OuterExteriorJetCap1_6430
end Batch68Z45OuterExteriorJetCap1_6430
