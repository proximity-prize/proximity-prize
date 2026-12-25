import ProximityPrize.SubmissionBinaryLower.ZGlobal60
set_option Elab.async false

section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6443Zero
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem mul3 (a b c:F[X]):(a*b*c).natDegree≤a.natDegree+b.natDegree+c.natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
private theorem tri (a b c:F[X]): (a*b.derivative*c+a.derivative*b*c-a*b*c.derivative).natDegree≤a.natDegree+b.natDegree+c.natDegree:=by
 have p:=natDegree_derivative_le a
 have q:=natDegree_derivative_le b
 have r:=natDegree_derivative_le c
 exact (natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ((mul3 ..).trans (by omega)) ((mul3 ..).trans (by omega))))
   ((mul3 ..).trans (by omega)))
theorem splitBarrier65 (M H L A B U D E:F[X]) (μ:F) (mn:μ≠0)
 (xd:A≠0) (yd:B≠0) (dn:D≠0) (un:U≠0)
 (split:M=H^4+L) (md:M.derivative=C μ) (cap:L.natDegree≤128)
 (hi:H.natDegree=524288) (flat:H.derivative.natDegree=0)
 (eq:U=A^4+M*B^4) (div:U*D=A*E)
 (big:4*B.natDegree≤U.natDegree) (lo:4*2097152+5*U.natDegree+128<20*A.natDegree)
 (val:4*A.natDegree=2097152+4*B.natDegree)
 (small:4*B.natDegree+2*D.natDegree<524288):False:=by
 have en:E≠0:=right_ne_zero_of_mul (show A*E≠0 by rw[← div];exact mul_ne_zero un dn)
 have size:=congrArg natDegree div
 rw[natDegree_mul un dn,natDegree_mul xd en] at size
 let pol:=A+H*B
 have ze:pol^4=U+L*B^4:=by
  unfold pol
  rw[show (A+H*B)^4=A^4+(H*B)^4 from add_pow_char_pow _ _ 2 2,mul_pow,eq,split,add_mul,
    add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have zd:=congrArg natDegree ze
 rw[natDegree_pow] at zd
 have z:=zd.le.trans ((natDegree_add_le _ _).trans (max_le_max (le_refl _) natDegree_mul_le))
 rw[natDegree_pow] at z
 have ud:U.derivative=C μ*B^4:=by
  rw[eq,derivative_add,derivative_mul,B6430ZeroMiddleDirect.char2_derivative_pow4,B6430ZeroMiddleDirect.char2_derivative_pow4,md]
  ring
 let R:=fun A:F[X]=> A*E.derivative*D+A.derivative*E*D-A*E*D.derivative
 let W:=R pol-H.derivative*B*E*D
 have bound:W.natDegree<4*B.natDegree+2*D.natDegree:=by
  have a:(H.derivative*B*E*D).natDegree≤B.natDegree+E.natDegree+D.natDegree:=by
   have b:=natDegree_mul_le (p:=H.derivative) (q:=B)
   exact (mul3 ..).trans (by omega)
  unfold W R
  apply (natDegree_sub_le _ _).trans_lt
  exact max_lt_iff.mpr ⟨ ((tri ..).trans_lt (by omega)), (a.trans_lt (by omega))⟩
 have der:=congrArg derivative div
 rw[derivative_mul,derivative_mul,ud] at der
 have rel:C μ*B^4*D^2-W= -H*R B:=by
  unfold W R pol
  rw[derivative_add,derivative_mul]
  linear_combination D*der-D.derivative*div
 have eqn:(C μ*B^4*D^2).natDegree=4*B.natDegree+2*D.natDegree:=by
  rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero _ yd)) (pow_ne_zero _ dn),natDegree_C_mul mn,natDegree_pow,natDegree_pow]
 have a:=congrArg natDegree rel
 rw[natDegree_sub_eq_left_of_natDegree_lt (by omega),eqn,neg_mul,natDegree_neg] at a
 by_cases h:R B=0
 ·rw[h,mul_zero,natDegree_zero] at a
  omega
 have hn:H≠0:=by intro he;rw[he,natDegree_zero] at hi;omega
 rw[natDegree_mul hn h] at a
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
set_option maxHeartbeats 2300000
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6443Zero
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem cut65 (M H L A B U D E:F[X]) (μ:F) (mn:μ≠0)
 (xd:A≠0) (dn:D≠0) (un:U≠0) (nd:M.natDegree=2097152)
 (split:M=H^4+L) (md:M.derivative=C μ) (cap:L.natDegree≤128)
 (hi:H.natDegree=524288) (flat:H.derivative.natDegree=0)
 (eq:U=A^4+M*B^4) (div:U*D=A*E)
 (lo:4*2097152+5*U.natDegree+128<20*A.natDegree)
 (small:4*A.natDegree+2*D.natDegree<2621440):False:=by
 have yd:B≠0:=by
  intro h;rw[h,zero_pow (by decide:4≠0),mul_zero,add_zero] at eq
  rw[eq,natDegree_pow] at lo;omega
 have mm:M≠0:=by intro he;rw[he,natDegree_zero] at nd;omega
 have sz:(M*B^4).natDegree=2097152+4*B.natDegree:=by
  rw[natDegree_mul mm (pow_ne_zero _ yd),nd,natDegree_pow]
 have val:4*A.natDegree=2097152+4*B.natDegree:=by
  rcases lt_trichotomy (A^4).natDegree (M*B^4).natDegree with l|l|l
  ·rw[eq,natDegree_add_eq_right_of_natDegree_lt l] at lo
   rw[natDegree_pow] at l;omega
  ·rw[natDegree_pow,sz] at l;exact l
  ·rw[eq,natDegree_add_eq_left_of_natDegree_lt l,natDegree_pow] at lo;omega
 have ud:U.derivative=C μ*B^4:=by
  rw[eq,derivative_add,derivative_mul,B6430ZeroMiddleDirect.char2_derivative_pow4,B6430ZeroMiddleDirect.char2_derivative_pow4,md]
  ring
 have de:=natDegree_derivative_le U
 rw[ud,natDegree_C_mul mn,natDegree_pow] at de
 exact splitBarrier65 M H L A B U D E μ mn xd yd dn un split md cap hi flat eq div (by omega) lo val (by omega)
theorem dec65 (a b:F[X]) (an:a≠0):∃ g A B:F[X],g≠0∧A≠0∧a=g*A∧b=g*B∧
 ∀x:F,A.eval x=0→B.eval x≠0:=by
 let g:=EuclideanDomain.gcd a b
 obtain ⟨A,hA⟩:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 obtain ⟨B,hB⟩:g∣b:=EuclideanDomain.gcd_dvd_right _ _
 have n:g*A≠0:=by rw[←hA];exact an
 have gn:=left_ne_zero_of_mul n
 refine ⟨g,A,B,gn,right_ne_zero_of_mul n,hA,hB,?_⟩
 intro x p q
 have d:g*(Polynomial.X-C x)∣g:=by
  apply EuclideanDomain.dvd_gcd
  ·rw[hA];exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr p)
  ·rw[hB];exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr q)
 have l:=natDegree_le_of_dvd d gn
 rw[natDegree_mul gn (X_sub_C_ne_zero _),natDegree_X_sub_C] at l;omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
set_option maxHeartbeats 1300000
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6443Zero B6430ZeroMiddleDirect
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem form65 (M W a c f P d r d₀ v:F[X]) (μ:F) (mn:μ≠0)
 (dn:d≠0) (dn₀:d₀≠0) (wn:W≠0) (wg:(a*c).derivative=W)
 (q:W*d^4=C μ*a^2*M^2*r^4)
 (p:C μ*(a*c*d₀^4)=W*M*d₀^4+C μ*(a^2*v^4)) (fe:f=a*P^4+c):
 ∃ A B:F[X], M.derivative=C μ ∧ C μ*A^4=a^2*M^2*W ∧ A^4+M*B^4=M*a^3*f:=by
 obtain ⟨U,md,u⟩:=short_clear60 a c M W d₀ v μ mn wn dn₀ wg p
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*M*r)^4=d^4*(a^2*M^2*W):=by
  linear_combination -(a^2*M^2)*q
 have dv:d∣a*M*r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*M^2*W),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*M*r)^4)*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 have aa:C μ*A^4=a^2*M^2*W:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 dn)
  linear_combination eq
 refine ⟨A,U+a*P,md,aa,?_⟩
 apply mul_left_cancel₀ (C_ne_zero.mpr mn)
 rw[show (U+a*P)^4=U^4+(a*P)^4 from add_pow_char_pow _ _ 2 2,fe]
 linear_combination aa+M*u+(a^2*M^2*W)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
set_option maxHeartbeats 1300000
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6443Zero B6430ZeroMiddleDirect
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem os65 (A B M U D E V g a f W:F[X]) (μ:F) (mn:μ≠0)
 (an:a≠0) (fn:f≠0) (mm:M≠0) (wn:W≠0) (gn:g≠0)
 (vn:V≠0) (dn:D≠0) (un:U≠0) (na:A≠0)
 (md:M.derivative=C μ) (form:U=A^4+M*B^4)
 (cop:∀x:F,A.eval x=0→B.eval x≠0) (cop₂:∀x:F,D.eval x=0→E.eval x≠0)
 (p:A=V*D) (q:U=V*E) (r:C μ*(g*A)^4=a^2*M^2*W) (s:g^4*U=M*a^3*f)
 (x:F) (j loss miss:ℕ)
 (grad:2*a.rootMultiplicity x+10*M.rootMultiplicity x+j=5*W.rootMultiplicity x+loss)
 (site:M.rootMultiplicity x=1→miss=0→12≤loss+5*f.rootMultiplicity x ∨ 12≤loss):
  12*A.rootMultiplicity x+6*D.rootMultiplicity x≤j+12*miss:=by
 have ad:=congrArg (rootMultiplicity x) p
 rw[rootMultiplicity_mul (mul_ne_zero vn dn)] at ad
 by_cases t:A.rootMultiplicity x=0
 ·omega
 have ax:A.eval x=0:=(rootMultiplicity_pos na).mp (Nat.pos_of_ne_zero t)
 have bx:=cop x ax
 have dv:M.rootMultiplicity x≤1:=by
  have zz:=rootMultiplicity_derivative_ge M x (by rw[md];exact C_ne_zero.mpr mn)
  rw[md,rootMultiplicity_C] at zz;omega
 have ux:U.derivative.eval x≠0:=by
  rw[form,derivative_add,derivative_mul,char2_derivative_pow4,char2_derivative_pow4,md,
    zero_add,mul_zero,add_zero,eval_mul,eval_C,eval_pow]
  exact mul_ne_zero mn (pow_ne_zero _ bx)
 have dx:U.rootMultiplicity x≤M.rootMultiplicity x:=by
  by_cases z:M.rootMultiplicity x=0
  ·have mx:M.eval x≠0:=fun v=>by have:=(rootMultiplicity_pos mm).mpr v;omega
   have n:U.eval x≠0:=by
    rw[form,eval_add,eval_pow,ax,zero_pow (by decide:4≠0),zero_add,eval_mul,eval_pow]
    exact mul_ne_zero mx (pow_ne_zero _ bx)
   rw[rootMultiplicity_eq_zero n];omega
  have h:=rootMultiplicity_derivative_ge U x (fun y=>ux (by rw[y,eval_zero]))
  rw[rootMultiplicity_eq_zero ux] at h;omega
 have vv:M.rootMultiplicity x=1→0<V.rootMultiplicity x:=by
  intro o
  have mx:=(rootMultiplicity_pos mm).mp (by omega:0<M.rootMultiplicity x)
  have uz:U.eval x=0:=by
   rw[form,eval_add,eval_pow,ax,zero_pow (by decide:4≠0),eval_mul,mx,zero_mul,zero_add]
  rw[p,eval_mul] at ax
  rw[q,eval_mul] at uz
  apply (rootMultiplicity_pos vn).mpr
  by_contra v;exact cop₂ x ((mul_eq_zero.mp ax).resolve_left v) ((mul_eq_zero.mp uz).resolve_left v)
 have rr:=congrArg (rootMultiplicity x) r
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero _ (mul_ne_zero gn na))),
   rootMultiplicity_C, rootMultiplicity_pow_eq _ (mul_ne_zero gn na),rootMultiplicity_mul (mul_ne_zero gn na),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ mm)) wn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ mm)), rootMultiplicity_pow_eq _ an,
   rootMultiplicity_pow_eq _ mm] at rr
 have ss:=congrArg (rootMultiplicity x) s
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ gn) un), rootMultiplicity_pow_eq _ gn,
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero mm (pow_ne_zero _ an)) fn),
   rootMultiplicity_mul (mul_ne_zero mm (pow_ne_zero _ an)), rootMultiplicity_pow_eq _ an] at ss
 by_cases mo:M.rootMultiplicity x=1
 ·have:=vv mo
  by_cases hit:miss=0
  ·have:=site mo hit;omega
  omega
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6443Zero B6430ZeroMiddleDirect
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
theorem sum65 (M H L W J a f A₀ B₀:F[X]) (μ:F) (mn:μ≠0)
 (an:a≠0) (fn:f≠0) (mm:M≠0) (wn:W≠0)
 (nd:M.natDegree=2097152)
 (split:M=H^4+L) (md:M.derivative=C μ) (cap:L.natDegree≤128)
 (hi:H.natDegree=524288) (flat:H.derivative.natDegree=0)
 (r:C μ*A₀^4=a^2*M^2*W) (s:A₀^4+M*B₀^4=M*a^3*f)
 (loss:F→ℕ) (miss:Finset F)
 (grad:∀x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=5*W.rootMultiplicity x+loss x)
 (site:∀x,M.rootMultiplicity x=1→x∉miss→12≤loss x+5*f.rootMultiplicity x)
 (low:J.natDegree+12*miss.card<7864320)
 (big:5*a.natDegree+5*f.natDegree+128<2097152+5*W.natDegree):False:=by
 have na₀:A₀≠0:=by
  intro z;rw[z,zero_pow (by decide:4≠0),mul_zero] at r
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ mm)) wn r.symm
 obtain ⟨g,A,B,gn,na,p₀,q₀,cop⟩:=dec65 _ B₀ na₀
 rw[p₀] at r
 rw[p₀,q₀,mul_pow,mul_pow] at s
 let U:=A^4+M*B^4
 have su:g^4*U=M*a^3*f:=by unfold U;linear_combination s
 have un:U≠0:=by
  intro z;rw[z,mul_zero] at su
  exact mul_ne_zero (mul_ne_zero mm (pow_ne_zero _ an)) fn su.symm
 obtain ⟨V,D,E,vn,dn,p,q,cop₂⟩:=dec65 _ U na
 have d:U*D=A*E:=by rw[p,q];ring
 apply cut65 M H L A B U D E μ mn na dn un nd split md cap hi flat rfl d
 ·have rr:=congrArg natDegree r
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul gn na,
   natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ mm)) wn,
   natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ mm),natDegree_pow,natDegree_pow] at rr
  have ss:=congrArg natDegree su
  rw[natDegree_mul (pow_ne_zero _ gn) un,natDegree_pow,
   natDegree_mul (mul_ne_zero mm (pow_ne_zero _ an)) fn,
   natDegree_mul mm (pow_ne_zero _ an),natDegree_pow] at ss
  omega
 let T:=A.roots.toFinset ∪ D.roots.toFinset
 have pt (x:F) (_:x∈T):12*A.rootMultiplicity x+6*D.rootMultiplicity x≤
    J.rootMultiplicity x+12*(if x∈miss then 1 else 0):=by
  refine os65 A B M U D E V g a f W μ mn an fn mm wn gn vn dn un na md rfl cop cop₂ p q r su x _ (loss x) _ (grad x) ?_
  intro m z
  exact .inl (site x m (by intro v;rw[ite_eq_left v] at z;omega))
 have b:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
  sum_multiplicities_eq_degree A T Finset.subset_union_left,
  sum_multiplicities_eq_degree D T Finset.subset_union_right,←Finset.sum_filter,Finset.sum_const,
  smul_eq_mul,mul_one] at b
 have y:(T.filter fun x=>x∈miss).card≤miss.card:=Finset.card_le_card fun _ h=>(Finset.mem_filter.mp h).2
 have j:=sum_multiplicities_le_degree J T
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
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
theorem wLower65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (eq:z43_rhs D=z43_lhs D*H):
  4*((D.gj 2).map ι).natDegree+8*2097152≤4*(z43W D).natDegree+(z43J D H).natDegree+12*D.n0+8*D.n1:=by
 let a:=(D.gj 2).map ι
 let M:=Ndom.map ι
 let roots:=a.roots.toFinset ∪ M.roots.toFinset
 let num (k:ℕ) (x:L):ℕ:=if x∈z43_sites D k then 1 else 0
 have pt (x:L) (_:x∈roots):4*a.rootMultiplicity x+8*M.rootMultiplicity x≤
    4*(z43W D).rootMultiplicity x+(z43J D H).rootMultiplicity x+12*num 0 x+8*num 1 x:=by
  unfold a M num z43W
  by_cases ex:∃i,z43_node i=x
  ·obtain ⟨i,rfl⟩:=ex
   have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
   have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
    fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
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
   have hh:=(z43_normal S mid R T normal (D.y i) (z43_node i)).2.1
   simp only [show (Ndom.map ι).rootMultiplicity (z43_node i)=1 from rootMultiplicity_Ndom_node i,z43_site]
   split_ifs<;>omega
  push Not at ex
  have g:=(z43_gradient_native S mid eq).2 x
  have no:=rootMultiplicity_Ndom_outside x ex
  have n0:=z43_away_not_mem ex D 0
  have n1:=z43_away_not_mem ex D 1
  unfold z43W at g
  rw[no,ite_eq_right n0,ite_eq_right n1] at g ⊢
  obtain ⟨m,hh,_⟩:=z43_normal S mid R T normal 0 x
  rw[no] at m
  omega
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 have cnt (k:ℕ):(∑ x∈roots,num k x)≤(z43_sites D k).card:=by
  unfold num
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_le_card fun _ h=>(Finset.mem_filter.mp h).2
 rw[sum_multiplicities_eq_degree a roots Finset.subset_union_left,
    sum_multiplicities_eq_degree M roots Finset.subset_union_right] at h
 unfold a M at h
 rw[z43_M] at h
 have c:=cnt 0
 have d:=cnt 1
 rw[z43_zero] at c
 rw[z43_first] at d
 have w:=sum_multiplicities_le_degree (z43W D) roots
 have j:=sum_multiplicities_le_degree (z43J D H) roots
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end

section
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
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
theorem sharp65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (eq:z43_rhs D=z43_lhs D*H)
  (low:(z43J D H).natDegree<430896)
  (small:4*(D.W_F-5242874)+12*D.n0+8*D.n1+(z43J D H).natDegree≤1677635):False:=by
 obtain ⟨μ,d,r,mn,dn,_,q,cf⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d₀,v,dn₀,p⟩:=cf 0
 simp only [zero_pow (by decide:4≠0),map_zero,mul_zero,add_zero] at p
 have wn: (D.gj 2*D.gj 0).derivative≠0:=(zero_middle_resultant_identity S mid 0).2.2.1
 have fe:D.f1.eval D.P=D.gj 2*D.P^4+D.gj 0:=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  norm_num[eval_add,eval_mul,eval_C,eval_X,mid]
  ring
 obtain ⟨A,B,md,x,y⟩:=form65 Ndom _ _ _ _ _ _ _ _ _ μ mn dn dn₀ wn rfl q p fe
 let a:=(D.gj 2).map ι
 let f:=(D.f1.eval D.P).map ι
 let M:=Ndom.map ι
 let η:=ι.comp (algebraMap BF64 K)
 let miss:=(Finset.univ \ D.Az).map z43_node
 let loss:=fun x:L=>(if x∈z43_sites D 0 then 12 else 0)+(if x∈z43_sites D 1 then 8 else 0)
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have fn:f≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.f1_eval_P_ne_zero
 have we:z43W D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 refine sum65 M ((linear η high6)^64) (linear η low6) (z43W D) (z43J D H) a f (A.map ι)
  (B.map ι) (ι μ) m0 (z43_an D) fn z43_mn we z43_M ?_ ?_ ?_ ?_ ?_ ?_ ?_ loss miss ?_ ?_ ?_ ?_
 ·rw[←pow_mul,add_comm]
  exact split60
 ·rw[show M=Ndom.map ι from rfl,derivative_map,md,Polynomial.map_C]
 ·exact linear_degree_le η low6 7 (by decide)
 ·have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  rw[natDegree_pow,hd]
 ·rw[show (64:ℕ)=16*4 by decide,pow_mul,char2_derivative_pow4,natDegree_zero]
 ·simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,z43W,a,M] using congrArg (Polynomial.map ι) x
 ·simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,f,a,M] using congrArg (Polynomial.map ι) y
 ·intro u
  unfold loss
  rw[←add_assoc]
  exact (z43_gradient_native S mid eq).2 u
 ·intro u h hh
  obtain ⟨i,rfl⟩:∃i,z43_node i=u:=by
   by_contra! no
   have h0:=rootMultiplicity_Ndom_outside u no
   exact Nat.zero_ne_one (h0.symm.trans h)
  have he:i∈D.Az:=by
   by_contra ne
   exact hh (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩)
  have ge:2*D.k i-1≤f.rootMultiplicity (z43_node i):=by
   apply (le_rootMultiplicity_iff fn).mpr
   have dv:=_root_.map_dvd (Polynomial.mapRingHom ι) (D.pow_dvd_f1_eval_P i he)
   rw[show z43_node i=ι (BinaryIRSProfile.domain i) from rfl]
   simpa only [f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
     Polynomial.map_C] using dv
  simp only [loss,z43_site]
  split_ifs<;>omega
 ·have card:1477700≤D.Az.card:=D.hAz_card
  have n:(Finset.univ:Finset I).card=2097152:=BinaryIRSProfile.card_index
  unfold miss
  rw[Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  omega
 ·have w:=wLower65 S mid R T normal eq
  have h:=D.natDegree_f1_eval_P_le
  change (D.f1.eval D.P).natDegree≤D.W_F-1048575+1 at h
  have b:=D.hWF_lo
  change 5*1048575≤D.W_F+1 at b
  unfold a f
  rw[show ((D.f1.eval D.P).map ι).natDegree=(D.f1.eval D.P).natDegree from natDegree_map_eq_of_injective ι.injective _]
  omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
