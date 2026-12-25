import ProximityPrize.SubmissionBinaryLower.ZNative65
import ProximityPrize.SubmissionBinaryLower.ZLocal65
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
  (bound:D.W_F-5242874≤406126)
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
