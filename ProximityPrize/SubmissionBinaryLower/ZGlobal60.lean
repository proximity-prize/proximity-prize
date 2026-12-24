import ProximityPrize.SubmissionBinaryLower.ZSimple60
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem short_native60 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤317000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (i:I)
  (case1:(D.k i=1∧H.rootMultiplicity (z43_node i)=0)∨
    (D.k i=2∧H.rootMultiplicity (z43_node i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (z43_node i)≤1 ∧
    (D.k i=2→((D.gj 2).map ι).rootMultiplicity (z43_node i)=0):=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (z43_node i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
 have hB:(X-C (z43_node i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
 have hord:=ord_ResY_lower_bound S mid (D.y i) (z43_node i) (2*D.k i) (2*(D.k i-2)) hL hB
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
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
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
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+128*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 have r:=z43_eqnode D hn eq i
 have nz:n.rootMultiplicity (z43_node i)=0:=by
  unfold n
  rw[z43_order0,ite_eq_right (by omega)]
 have bz:H.rootMultiplicity (z43_node i)+m.rootMultiplicity (z43_node i)=1:=by
  unfold m;rw[z43_order0];split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (z43_node i)=3:=by
  unfold m;rw[z43_order0];split<;>omega
 have pp:(D.ResY.map ι).rootMultiplicity (z43_node i)=a.rootMultiplicity (z43_node i)+4*(2*D.k i-1):=by
  unfold a;split_ifs at r<;>omega
 have aa:=simple60 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (z43_node i) m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space hM nz bz _ kt hCge
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;omega) pp
 refine ⟨aa,?_⟩
 intro hk
 unfold a at aa pp
 rw[hk] at hord pp hCge
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6443Zero
private theorem bad60 (j k:ℕ) (lo:5≤k) (hi:k<8) (dj:2^k∣j) (cl:z43clean 1 j):2^k+64≤j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
theorem jet60 [IsAlgClosed F] (price:JointPrice62 F)
  (M a H W:F[X]) (μ:F) (s₀ s:Finset F) (t h:ℕ)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h) (ad:a.natDegree≤ t)
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*z43_poly s).rootMultiplicity x)
  (split:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (small:s.card+h≤317000)
  (room:5*t+16*s₀.card+33*s.card+16*h<2*M.natDegree+156*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off≤2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0→
   3*s.card+2*ex+16*v+4*off≤3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (outside:Finset F) (count:outside.card=off) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4:∀ x∈outside,4≤H.rootMultiplicity x)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*z43_poly s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (ones:∀ x∈s,H.rootMultiplicity x=0→a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<(M*(H*z43_poly s)).derivative.rootMultiplicity x→a.rootMultiplicity x=0)
  (hit: ∀ x∈R,M.eval x=0∧(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (first: ∀ x∈s ∪ exc,x∉R→(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x=0)
  (jn:(M*(H*z43_poly s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   z43clean (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   z43other (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x)):
  2*s.card+2*ex+16*v+4*off≤4550+h∨93*s.card+32*(2*ex+16*v+4*off)≤35*h:=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*z43_poly s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=order43_cap M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,z43_unit1 B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,z43_poly_ord,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off≤2*clean.card+h at two
 by_cases emp:clean.card=0
 ·left;clear * - emp two;omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
 have db:B.derivative≠0:=fun z=> (good x hx).2 (by rw[z,eval_zero])
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F) (hx:x∈outside):4≤B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8∧hasseD (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain ⟨hi,nz⟩:k<8∧hasseD (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ) (lt:i<k):hasseD (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have cut:=small_hasse60 a M J B H W μ s₀ s triples hn bn jn db nn eq (twice_der47 _) rfl
    grad hit3 (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   clear * - room cut jl d dep ad hd cnt
   omega
  right
  have pay (y:F) (hy:y∈clean):64≤(hasseD (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=order43_div y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain ⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=bad60 _ k (by omega) hi dv cl
   have r:=order43_R y J B.derivative _ nz
   clear * - c r;omega
  have mass:=(Finset.sum_le_sum pay).trans ((B6407NativePlace.sum_multiplicities_le_degree _ clean).trans (cap _))
  rw[Finset.sum_const,smul_eq_mul] at mass
  have gold:=strong (van 1 (by omega))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  clear * - gold dep mass
  omega
 push Not at some
 have disAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=finish_jet60 price η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (twice_der47 B) eq some hit (dirty (some 1 (by decide))) first
 rcases paid with none|paid
 ·have nx:x∈R:=by
   by_contra hh
   exact (good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
  exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none)
 left
 rwa [count,eCount,cnt] at paid
set_option maxHeartbeats 3200000 in
theorem jet63 [IsAlgClosed F] (price:JointPrice62 F)
  (M a H W:F[X]) (μ:F) (s₀ s:Finset F) (t h:ℕ)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h) (ad:a.natDegree≤ t)
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*z43_poly s).rootMultiplicity x)
  (split:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (small:s.card+h≤317000)
  (room:5*t+16*s₀.card+33*s.card+16*h<2*M.natDegree+156*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off≤2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0→
   3*s.card+2*ex+16*v+4*off≤3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (outside:Finset F) (count:outside.card=off) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4:∀ x∈outside,4≤H.rootMultiplicity x)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*z43_poly s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (ones:∀ x∈s,H.rootMultiplicity x=0→a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<(M*(H*z43_poly s)).derivative.rootMultiplicity x→a.rootMultiplicity x=0)
  (sub:R ⊆ s)
  (hit: ∀ x∈R,M.eval x=0∧(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (first: ∀ x∈s ∪ exc,x∉R→(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x=0)
  (jn:(M*(H*z43_poly s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   z43clean (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   z43other (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x)):
  (2*s.card+2*ex+16*v+4*off≤2090+h∨93*s.card+32*(2*ex+16*v+4*off)≤35*h) ∨
  JetWindow63 (H*z43_poly s) (M*(H*z43_poly s)).derivative
    (H*z43_poly s).derivative R s.card ex v off h:=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*z43_poly s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=order43_cap M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,z43_unit1 B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,z43_poly_ord,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off≤2*clean.card+h at two
 by_cases emp:clean.card=0
 ·left;left;clear * - emp two;omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
 have db:B.derivative≠0:=fun z=> (good x hx).2 (by rw[z,eval_zero])
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F) (hx:x∈outside):4≤B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8∧hasseD (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain ⟨hi,nz⟩:k<8∧hasseD (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ) (lt:i<k):hasseD (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have cut:=small_hasse60 a M J B H W μ s₀ s triples hn bn jn db nn eq (twice_der47 _) rfl
    grad hit3 (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   clear * - room cut jl d dep ad hd cnt
   omega
  left;right
  have pay (y:F) (hy:y∈clean):64≤(hasseD (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=order43_div y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain ⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=bad60 _ k (by omega) hi dv cl
   have r:=order43_R y J B.derivative _ nz
   clear * - c r;omega
  have mass:=(Finset.sum_le_sum pay).trans ((B6407NativePlace.sum_multiplicities_le_degree _ clean).trans (cap _))
  rw[Finset.sum_const,smul_eq_mul] at mass
  have gold:=strong (van 1 (by omega))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  clear * - gold dep mass
  omega
 push Not at some
 have disAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=finish_jet63 price η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (twice_der47 B) eq some sub hit (dirty (some 1 (by decide))) first
 rcases paid with none|paid|frame
 ·have nx:x∈R:=by
   by_contra hh
   exact (good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
  exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none)
 ·left;left
  rwa [count,eCount,cnt] at paid
 ·right
  rwa [count,eCount,cnt] at frame
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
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
section
noncomputable def simple_sites (D:KerD45Data) (H:L[X]):Finset L:=
 let B:=H*z43_poly (z43_sites D 1)
 (Finset.univ.map z43_node).filter (fun x=> B.eval x=0∧B.derivative.eval x≠0)
theorem z46_off_domain {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (z43_node i))+4*outside.card≤ H.natDegree) ∧
  (∀ x∈outside,4≤H.rootMultiplicity x):=by
 let nodes:=Finset.univ.map z43_node
 have dis:Disjoint nodes outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have credit (x:L) (hx:x∈outside):4≤ H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have away': ∀ i,z43_node i≠x:=away
  have e:=z43_eqord D hn eq x
  rw[rootMultiplicity_Ndom_outside x away,ite_eq_right (z43_away_not_mem away' D 0),
    ite_eq_right (z43_away_not_mem away' D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=z43_normal S mid R T normal 0 x
  dsimp only at u
  have l:=ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (zero_middle_resultant_identity S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine ⟨?_,credit⟩
 have hits:=Finset.sum_le_sum credit
 rw[Finset.sum_const,smul_eq_mul] at hits
 have d:=sum_multiplicities_le_degree H (nodes ∪ outside)
 rw[Finset.sum_union dis] at d
 unfold nodes at d
 rw[Finset.sum_map] at d
 omega
private theorem derivative_odd48 {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem no_single48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (z43_node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=native_receiver_power D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[← map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (z43_node i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*z43_poly (z43_sites D 1))).rootMultiplicity (z43_node i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,z43_order0,hk,small]
  decide
 have j:=(derivative_odd48 _ (z43_node i) hz (by rw[q])).2
 rw[q] at j
 change (z43J D H).rootMultiplicity (z43_node i)+1=3 at j
 have g:=(z43_gradient_native S mid eq).2 (z43_node i)
 simp only[z43_site,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
private theorem order_four52 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,order43_frob _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=order43_step x D U dn hu 1 (by omega) z
 omega
private theorem no_double52 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (hz:hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have ord:(H*z43_poly (z43_sites D 1)).rootMultiplicity (z43_node i)=3:=by
  rw[rootMultiplicity_mul hb,h,z43_order0,hk]
  decide
 obtain ⟨dn,t⟩:=derivative_odd48 _ (z43_node i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=z43_gradient_native S mid eq
 have u:=g (z43_node i)
 have c:=(z43_normal S mid R T normal (D.y i) (z43_node i)).1
 simp only[z43_site,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact order_four52 (x:=z43_node i) jn dn (by omega) hz (by omega)
theorem doubled48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (k:ℕ) (ck:k≤3) (strong:k=3→hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (z43_node i))+4*off≤ H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off ≤
   k*((z43_sites D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let clean:=(z43_sites D 1).filter fun x=> H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (z43_node i) else 0)+(if 3≤ D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i ≤
   k*(if z43_node i∈clean then 1 else 0)+H.rootMultiplicity (z43_node i):=by
  intro i _
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  by_cases hk:D.k i=1
  ·have nb:cost i=0:=by simp[cost,hk]
   have no:=no_single48 S mid cap R T normal hn eq i hk
   have no2 (h3:k=3):=no_double52 S mid R T normal hn eq (strong h3) i hk
   simp only[clean,Finset.mem_filter,z43_site,hk,true_and,nb,↓reduceIte]
   split_ifs<;>simp only[mul_one,mul_zero]<;>omega
  ·rw[ite_eq_right hk,mul_zero]
   unfold cost z43bonus at *
   split_ifs at hl ⊢<;>omega
 have hb: ∑ i,cost i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost exc KerD45Data.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,← Finset.sum_filter,← Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,hb,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
 have hc: ∑ i,(if z43_node i∈clean then (1:ℕ) else 0)≤ clean.card:=by
  have f: ∑ x∈Finset.univ.map z43_node,(if x∈clean then (1:ℕ) else 0)≤ clean.card:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold KerD45Data.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off≤k*clean.card+_
 rw[c1] at h
 have cut:=Nat.mul_le_mul_left k hc
 omega
end
section
theorem split60:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low6+(linear (ι.comp (algebraMap BF64 K)) high6)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[split6,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem z45_global (price:JointPrice62 L) {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤317000)
  (room:5*(D.W_F-5242874)+16*D.n0+33*D.n1+16*h<2*2097152+156*D.n3)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3):
  2*D.n1+2*nativeExceptional D+16*D.n3+4*outside.card≤4550+h ∨
   93*D.n1+32*(2*nativeExceptional D+16*D.n3+4*outside.card)≤35*h:=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega
 obtain ⟨loss,pay4⟩:=z46_off_domain S mid R T normal hn eq outside common
 have jn:=(z43_gradient_native S mid eq).1
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*z43_poly (z43_sites D 1)
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have hit: ∀ x∈simple_sites D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[rootMultiplicity_Ndom_node i];decide)
 have doubled:=doubled48 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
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
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
 have count:exc.card=nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i mem.2,map_zero]
  ·have hl:=(z43_local S mid cap R T normal i).1
   have hh:=z43_eqnode D hn eq i
   have hb:1≤ z43bonus D i:=by rw[z43bonus,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (z43_sites D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(z43_site D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((z43_sites D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(z43_site D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈z43_sites D 1 ∪ exc,x∉simple_sites D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map z43_node:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,z43_poly_ord]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈z43_sites D 1) (miss:x∉simple_sites D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=no_single48 S mid cap R T normal hn eq i hk
  have no2:=no_double52 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((z43_site D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (z43_node i)≠1:=fun h=>z43_unit1 B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,z43_order0,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=short_native60 S mid R T normal hn eq h upper low space triples ht
 have payExc:2*nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
   obtain ⟨a,b⟩:=hx x hh
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
   have ki:=(Finset.mem_filter.mp hi).2.1
   by_contra! small
   have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
   exact (Nat.ne_of_gt a) z
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L) (h1:x∈z43_sites D 1) (hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(z43_good S mid cap R T normal hn eq x h1 hz).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L) (h0:x∉z43_sites D 0) (h1:x∉z43_sites D 1)
   (hh:H.rootMultiplicity x=1) (hj:0<(z43J D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,z43_poly_ord,ite_eq_right h1,add_zero,hh]
  have z:(z43J D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (Ndom.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (z43_unit1 B x bn o)
  have pos:=(rootMultiplicity_pos z43_mn).mpr nz
  obtain ⟨i,rfl⟩:∃i,z43_node i=x:=by
   by_contra! none
   have m:=rootMultiplicity_Ndom_outside x none
   exact (Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((z43_site D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((z43_site D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((z43_site D 3 i).mpr v)
   clear * - c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear * - k0 k1 k3 u;omega
  exact (top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((z43_sites D 1 ∪ exc) ∪ z43_sites D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact z43_away_not_mem none D 1 mem
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact z43_away_not_mem none D 3 mem
 have bd:=jet60 price (Ndom.map ι) ((D.gj 2).map ι) H (z43W D) (ι (Ndom.coeff 1))
  (z43_sites D 0) (z43_sites D 1) (D.W_F-5242874) h z43_mn hn nn' z43_linear md' deg (z43_t D)
  _ (simple_sites D H) (nativeExceptional D) D.n3 outside.card dirty split60 z43_M
  (by rw[z43_first];exact low) (by rw[z43_zero,z43_first,z43_M];exact room)
  exc count (by rw[z43_first];clear * - payExc weighted;omega) (by
   intro hz
   rw[z43_first]
   have r:=(doubled48 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear * - payExc r;omega)
  (z43_sites D 3) triples sep ht outside rfl away pay4 (z43_gradient_native S mid eq).2 ones slim
  hit sepExc sepTriple first jn (z43_good S mid cap R T normal hn eq) (z43_rest S mid R T normal hn eq)
 simp only[z43_first] at bd
 exact bd

def NativeJetWindow63 (D:KerD45Data) (h off:ℕ):Prop:=
 ∃ H:L[X], H≠0 ∧ z43_rhs D=z43_lhs D*H ∧ H.natDegree≤h ∧
  JetWindow63 (H*z43_poly (z43_sites D 1)) (z43J D H)
    (H*z43_poly (z43_sites D 1)).derivative
    ((z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0))
    D.n1 (nativeExceptional D) D.n3 off h
set_option maxHeartbeats 3800000 in
theorem z45_global63 (price:JointPrice62 L) {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤317000)
  (room:5*(D.W_F-5242874)+16*D.n0+33*D.n1+16*h<2*2097152+156*D.n3)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3):
  (2*D.n1+2*nativeExceptional D+16*D.n3+4*outside.card≤2090+h ∨
   93*D.n1+32*(2*nativeExceptional D+16*D.n3+4*outside.card)≤35*h) ∨ NativeJetWindow63 D h outside.card:=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega
 obtain ⟨loss,pay4⟩:=z46_off_domain S mid R T normal hn eq outside common
 have jn:=(z43_gradient_native S mid eq).1
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*z43_poly (z43_sites D 1)
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have hit: ∀ x∈simple_sites D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[rootMultiplicity_Ndom_node i];decide)
 have doubled:=doubled48 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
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
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
 have count:exc.card=nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i mem.2,map_zero]
  ·have hl:=(z43_local S mid cap R T normal i).1
   have hh:=z43_eqnode D hn eq i
   have hb:1≤ z43bonus D i:=by rw[z43bonus,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (z43_sites D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(z43_site D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((z43_sites D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(z43_site D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈z43_sites D 1 ∪ exc,x∉simple_sites D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map z43_node:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,z43_poly_ord]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈z43_sites D 1) (miss:x∉simple_sites D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=no_single48 S mid cap R T normal hn eq i hk
  have no2:=no_double52 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((z43_site D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (z43_node i)≠1:=fun h=>z43_unit1 B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,z43_order0,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=short_native60 S mid R T normal hn eq h upper low space triples ht
 have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
  obtain ⟨a,b⟩:=hx x hh
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
  have ki:=(Finset.mem_filter.mp hi).2.1
  by_contra! small
  have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
  exact (Nat.ne_of_gt a) z
 have payExc:2*nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L) (h1:x∈z43_sites D 1) (hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(z43_good S mid cap R T normal hn eq x h1 hz).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L) (h0:x∉z43_sites D 0) (h1:x∉z43_sites D 1)
   (hh:H.rootMultiplicity x=1) (hj:0<(z43J D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,z43_poly_ord,ite_eq_right h1,add_zero,hh]
  have z:(z43J D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (Ndom.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (z43_unit1 B x bn o)
  have pos:=(rootMultiplicity_pos z43_mn).mpr nz
  obtain ⟨i,rfl⟩:∃i,z43_node i=x:=by
   by_contra! none
   have m:=rootMultiplicity_Ndom_outside x none
   exact (Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((z43_site D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((z43_site D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((z43_site D 3 i).mpr v)
   clear * - c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear * - k0 k1 k3 u;omega
  exact (top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((z43_sites D 1 ∪ exc) ∪ z43_sites D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact z43_away_not_mem none D 1 mem
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact z43_away_not_mem none D 3 mem
 let clean:=(z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0)
 have sub:clean ⊆ z43_sites D 1:=Finset.filter_subset _ _
 have clean_simple (x:L) (xc:x∈clean):x∈simple_sites D H:=by
  obtain ⟨xs,z⟩:=Finset.mem_filter.mp xc
  have m:B.rootMultiplicity x=1:=by
   unfold B
   rw[rootMultiplicity_mul bn,z,z43_poly_ord,ite_eq_left xs]
  have dom:x∈Finset.univ.map z43_node:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp xs
   exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact Finset.mem_filter.mpr ⟨dom,(rootMultiplicity_pos bn).mp (by omega),z43_unit1 B _ bn m⟩
 have missed (x:L) (mem:x∈z43_sites D 1 ∪ exc) (out:x∉clean):x∉simple_sites D H:=by
  intro simple
  have nz:B.derivative.eval x≠0:=(hit x simple).2.2
  have dn:B.derivative≠0:=by intro e;apply nz;rw[e,eval_zero]
  have dm:B.derivative.rootMultiplicity x=0:=rootMultiplicity_eq_zero nz
  have ord:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero B x dn
  rw[dm] at ord
  unfold B at ord
  rw[rootMultiplicity_mul bn,z43_poly_ord] at ord
  rcases Finset.mem_union.mp mem with xs|xe
  ·rw[ite_eq_left xs] at ord
   exact out (Finset.mem_filter.mpr ⟨xs,by omega⟩)
  ·have:=pt x xe
   omega
 have bd:=jet63 price (Ndom.map ι) ((D.gj 2).map ι) H (z43W D) (ι (Ndom.coeff 1))
  (z43_sites D 0) (z43_sites D 1) (D.W_F-5242874) h z43_mn hn nn' z43_linear md' deg (z43_t D)
  _ clean (nativeExceptional D) D.n3 outside.card
  (fun hz x xs out=>dirty hz x xs (missed x (Finset.mem_union_left _ xs) out)) split60 z43_M
  (by rw[z43_first];exact low) (by rw[z43_zero,z43_first,z43_M];exact room)
  exc count (by rw[z43_first];clear * - payExc weighted;omega) (by
   intro hz
   rw[z43_first]
   have r:=(doubled48 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear * - payExc r;omega)
  (z43_sites D 3) triples sep ht outside rfl away pay4 (z43_gradient_native S mid eq).2 ones slim
  sub (fun x xc=>hit x (clean_simple x xc)) sepExc sepTriple
  (fun x mem out=>first x mem (missed x mem out)) jn (z43_good S mid cap R T normal hn eq) (z43_rest S mid R T normal hn eq)
 simp only[z43_first] at bd
 rcases bd with good | frame
 ·exact Or.inl good
 exact Or.inr ⟨H,hn,eq,deg,frame⟩
