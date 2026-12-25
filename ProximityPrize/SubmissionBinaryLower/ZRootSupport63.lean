import ProximityPrize.SubmissionBinaryLower.ZSimple60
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open B6445Zero
variable {F:Type} [Field F] [CharP F 2]

/-- Every simple root of H*m is a locator root. At a putative exterior
simple root the differentiated identity forces A to vanish, hence a also
vanishes. The gradient and the order of its derivative then disagree. -/
theorem root_support63 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (np:n.eval x≠0) (bp:(H*m).eval x=0) (db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bx:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have jx:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from bp,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero hx bx
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only [eval_mul,eval_pow,show B.eval x=0 from bp,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right bx))).resolve_right np
 have pos:0<a.rootMultiplicity x:=(rootMultiplicity_pos an).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ wn,rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=der_order48 (a*c) x (grad.symm ▸ wn)
 rw[grad,rootMultiplicity_mul (mul_ne_zero an cn)] at d
 omega

theorem native_support63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤390000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (x:L) (bp:(H*z43_poly (z43_sites D 1)).eval x=0)
  (db:(H*z43_poly (z43_sites D 1)).derivative.eval x≠0):
  (Ndom.map ι).eval x=0:=by
 by_contra hx
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply hx
  rw[← hj]
  apply (rootMultiplicity_pos z43_mn).mp
  rw[rootMultiplicity_Ndom_node]
  decide
 let i:I:=Classical.arbitrary I
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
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
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 have np:n.eval x≠0:=by
  intro hx'
  have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr hx'
  unfold n at pos
  rw[z43_poly_ord,ite_eq_right (z43_away_not_mem none D 0)] at pos
  omega
 apply hx
 exact root_support63 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space np bp db
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
