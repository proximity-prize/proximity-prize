import ProximityPrize.SubmissionBinaryLower.ExteriorPayment63
set_option autoImplicit false
set_option Elab.async false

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

/- A zero of B away from the domain with matching orders of J and B'
   has derivative order at least four. The fourth power gives divisibility
   by four. At order zero the short identity would force A to vanish. -/
theorem off_order63 {F:Type} [Field F] (M B A a n J W V:F[X]) (μ x:F)
    (mn:μ≠0) (an:a≠0) (nn:n≠0) (mnz:M≠0) (jn:J≠0) (dn:B.derivative≠0)
    (m0:M.rootMultiplicity x=0) (n0:n.rootMultiplicity x=0)
    (hit:B.eval x=0) (same:J.rootMultiplicity x=B.derivative.rootMultiplicity x)
    (grad:2*a.rootMultiplicity x+J.rootMultiplicity x=5*W.rootMultiplicity x)
    (slope:a.rootMultiplicity x≤W.rootMultiplicity x+1)
    (ae:C μ*A^4=(a*n)^4*B.derivative) (pay:M^2*A*J=B*V):
    4≤B.derivative.rootMultiplicity x:=by
 have nz:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) dn
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 nz)),
   rootMultiplicity_C_ne_zero _ mn,rootMultiplicity_pow_eq _ nz,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) dn),
   rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have left:=mul_ne_zero (pow_ne_zero 2 mnz) nz
 have pos:0<(M^2*A*J).rootMultiplicity x:=by
  apply (rootMultiplicity_pos (mul_ne_zero left jn)).mpr
  change (M^2*A*J).eval x=0
  rw[pay,eval_mul,hit,zero_mul]
 rw[rootMultiplicity_mul (mul_ne_zero left jn),rootMultiplicity_mul left,
   rootMultiplicity_pow_eq _ mnz] at pos
 clear * - ao pos grad slope same m0 n0
 omega

/- Specialize the promoted short identities with the fixed shift zero.
   This uses the same H as the native detailed window. -/
theorem off_order_native63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤317000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (x:L) (away:∀ i,z43_node i≠x)
  (van:(H*z43_poly (z43_sites D 1)).eval x=0)
  (bd:(H*z43_poly (z43_sites D 1)).derivative≠0)
  (same:(z43J D H).rootMultiplicity x=(H*z43_poly (z43_sites D 1)).derivative.rootMultiplicity x):
  4≤(H*z43_poly (z43_sites D 1)).derivative.rootMultiplicity x:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (0:K)
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid (0:K)
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (0:K) 2).comp (X^2)).map ι
 let l:=((D.A0sh (0:K) 0).comp (X^2)).map ι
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
 let B:=H*m
 let J:=z43J D H
 have wn':W≠0:=hmap_ne _ wn
 obtain ⟨U,md',form'⟩:=short_clear60 a c M W (d.map ι) (v.map ι) (ι μ) m0 wn' (hmap_ne d dn) gg ff
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W (D.ResY.map ι) (a*l+c*u) n m H U (ι μ)
   m0 z43_mn md' rr gg eq form'
 have der:=short_derive60 a c M W (a*l+c*u) n m U A u l rel gg rfl du dl
 have jg:a^2*M^10*J=W^5*n^12*m^8:=
   z43_gradient a c M W (D.ResY.map ι) (a*l+c*u) n m H rr gg eq
 obtain ⟨jn,orders⟩:=z43_gradient_native S mid eq
 have pay:=short_zero60 M B A a n m J W (u+U.derivative) (ι μ) m0 md' rfl jn wn' z43_mn
   (z43_an D) nn mm md ae der jg (z43_sites D 3) hits bz0 space
 have mz:M.rootMultiplicity x=0:=rootMultiplicity_Ndom_outside x away
 have nz:n.rootMultiplicity x=0:=by
  unfold n
  rw[z43_poly_ord,ite_eq_right (z43_away_not_mem away D 0)]
 have gr:=orders x
 rw[rootMultiplicity_Ndom_outside x away,ite_eq_right (z43_away_not_mem away D 0),
   ite_eq_right (z43_away_not_mem away D 1),mul_zero,add_zero,add_zero,add_zero] at gr
 have lo:a.rootMultiplicity x≤W.rootMultiplicity x+1:=by
  have bound:=(z43_normal S mid R T normal 0 x).2.1
  unfold a W
  clear * - bound
  omega
 exact off_order63 M B A a n J W _ (ι μ) x m0 (z43_an D) nn z43_mn jn bd mz nz van same gr lo ae pay

end ProximityPrize.SubmissionBinaryLower.B6443Zero
