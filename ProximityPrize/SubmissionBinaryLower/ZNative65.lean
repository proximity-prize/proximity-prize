import ProximityPrize.SubmissionBinaryLower.ZInfinity65
set_option linter.all false
set_option Elab.async false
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
  (cap:D.W_F-5242874≤404076)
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
