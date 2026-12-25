import ProximityPrize.SubmissionBinaryLower.ZCleanLow64
set_option Elab.async false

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
theorem highBound65 {D:KerD45Data} (S:KerD45Syzygy D)
 (mid:D.gj 1=0) {H:L[X]} (fac:z43_rhs D=z43_lhs D*H):
 (z43J D H).natDegree+25+3*(D.W_F-5242874-((D.gj 2).map ι).natDegree)≤
 8*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=zero_middle_resultant_identity S mid 0
 let V:=(D.gj 2*(D.A0sh 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.A0sh 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=z43W D:=by
  rw[←Polynomial.map_mul,derivative_map,hg]
 have fr':D.ResY.map ι =
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(z43W D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:z43W D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=z43_gradient _ _ (Ndom.map ι) _ _ _ (z43_poly (z43_sites D 0))
  (z43_poly (z43_sites D 1)) H fr' g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (z43_poly_n (z43_sites D 0)))) (pow_ne_zero 8 (z43_poly_n (z43_sites D 1)))
 have jn:z43J D H≠0:=by
  intro z
  apply n
  unfold z43J at z
  rw[←eq,z,mul_zero]
 have grad:=congrArg natDegree eq
 change ((D.gj 2).map ι^2*(Ndom.map ι)^10*z43J D H).natDegree =
   ((z43W D)^5*(z43_poly (z43_sites D 0))^12*(z43_poly (z43_sites D 1))^8).natDegree at grad
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ (z43_an D)) (pow_ne_zero _ z43_mn)) jn,
   natDegree_mul (pow_ne_zero _ (z43_an D)) (pow_ne_zero _ z43_mn),
   natDegree_mul (mul_ne_zero (pow_ne_zero _ w) (pow_ne_zero _ (z43_poly_n _))) (pow_ne_zero _ (z43_poly_n _)),
   natDegree_mul (pow_ne_zero _ w) (pow_ne_zero _ (z43_poly_n _)),natDegree_pow,natDegree_pow,natDegree_pow,
   natDegree_pow,natDegree_pow,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M] at grad
 have e:(D.gj 2*D.f1.eval D.P).derivative=(D.gj 2*D.gj 0).derivative:=by
  have fe:D.f1.eval D.P=D.gj 2*D.P^4+D.gj 0:=by
   rw[D.f1_eq_sum,Fin.sum_univ_three]
   norm_num[eval_add,eval_mul,eval_C,eval_X,mid]
   ring
  rw[fe,mul_add,←mul_assoc,←_root_.sq,derivative_add,derivative_mul,char2_derivative_sq,
   char2_derivative_pow4,zero_mul,mul_zero,zero_add,zero_add]
 have dd:=natDegree_derivative_le (D.gj 2*D.f1.eval D.P)
 rw[e,natDegree_mul D.g2_ne_zero D.f1_eval_P_ne_zero] at dd
 have h:=D.natDegree_f1_eval_P_le
 change (D.f1.eval D.P).natDegree≤D.W_F-1048575+1 at h
 have lo:=D.hWF_lo
 change 5*1048575≤D.W_F+1 at lo
 have a:=z43_t D
 unfold z43W at grad
 simp only[natDegree_map_eq_of_injective ι.injective] at grad a ⊢
 clear * - a grad dd lo h
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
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

/-- Choose the receiver shift at a node, and an arbitrary shift elsewhere. -/
theorem native_point65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤370000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (bd:(H*z43_poly (z43_sites D 1)).derivative≠0) (x:L):
  12*((D.gj 2).map ι).rootMultiplicity x≤
    12*(z43_poly (z43_sites D 0)).rootMultiplicity x+
    16*(z43_poly (z43_sites D 1)).rootMultiplicity x+5*H.rootMultiplicity x+
    4*(H*z43_poly (z43_sites D 1)).derivative.rootMultiplicity x:=by
 obtain ⟨i,k,site⟩:∃ (i:I) (k:ℕ), (z43_node i=x∧D.k i=k)∨((∀j,z43_node j≠x)∧k=0):=by
  by_cases some:∃j,z43_node j=x
  ·obtain ⟨j,hj⟩:=some
   exact ⟨j,_,.inl ⟨hj,rfl⟩⟩
  push Not at some
  exact ⟨Classical.arbitrary I,0,.inr ⟨some,rfl⟩⟩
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
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+128*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 have node:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have norm:=z43_normal S mid R T normal (D.y i) x
 have cl:2*k≤c.rootMultiplicity x+1:=by
  rcases site with ⟨rfl,rfl⟩|⟨_,rfl⟩
  ·have dv:(X-C (z43_node i))^(2*D.k i-1)∣c:=by
    have hrec:=native_receiver_power D mid i
    have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
     rw[← map_pow];ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    simpa only [c,node,Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have le:2*D.k i-1≤c.rootMultiplicity (z43_node i):=(le_rootMultiplicity_iff hCne).mpr dv
   clear * - le;omega
  ·omega
 have lp:(X-C x)^(2*k)∣l:=by
  rcases site with ⟨rfl,rfl⟩|⟨_,rfl⟩
  ·simpa only [l,node,Fin.val_zero,Nat.sub_zero] using
    pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
  ·simp
 refine point65 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space bd k ?_ cl norm.2.1 norm.2.2.1 ?_
  (fun b hb=>ord_ResY_lower_bound S mid (D.y i) x (2*k) b lp hb)
 ·unfold M n m
  rcases site with ⟨rfl,rfl⟩|⟨away,rfl⟩
  ·rw[show (Ndom.map ι).rootMultiplicity (z43_node i)=1 from rootMultiplicity_Ndom_node i,
      z43_order0,z43_order0]
   split_ifs <;> omega
  ·rw[rootMultiplicity_Ndom_outside x away,z43_poly_ord,z43_poly_ord,
      ite_eq_right (z43_away_not_mem away D 0),ite_eq_right (z43_away_not_mem away D 1)]
   exact .inl ⟨rfl,rfl,rfl,rfl⟩
 ·have e:=z43_eqord D hn eq x
  unfold n m a M
  rw[z43_poly_ord,z43_poly_ord]
  clear * - e
  split_ifs at e ⊢ <;> omega

/-- The order of the derivative in the local bound cancels against
the excess degree in the gradient identity at infinity. -/
theorem low_band65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤370000)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3)
  (small:4*(D.W_F-5242874)+12*D.n0+9*D.n1+h≤1677635):
  12*(D.W_F-5242874)≤12*D.n0+20*D.n1+9*h:=by
 obtain ⟨H,hn,eq,dn,_⟩:=escape65 S mid cap R T normal h upper low small
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega

 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*z43_poly (z43_sites D 1)

 have triples:(z43_sites D 3).card=D.n3:=by
  rw[z43_sites,Finset.card_map]
  unfold KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have ht (x:L) (hx:x∈z43_sites D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  simp[z43bonus,h3] at hl hh
  omega
 have bd:B.natDegree≤D.n1+h:=by
  unfold B
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first]
  clear * - deg;omega
 have id:z43J D H=Ndom.map ι*B.derivative+C (ι (Ndom.coeff 1))*B:=by
  rw[←md',add_comm];exact derivative_mul

 have dj:(z43J D H).natDegree=2097152+B.derivative.natDegree:=by
  have sz:((Ndom.map ι)*B.derivative).natDegree=2097152+B.derivative.natDegree:=by
   rw[natDegree_mul z43_mn dn,z43_M]
  have lt:(C (ι (Ndom.coeff 1))*B).natDegree<((Ndom.map ι)*B.derivative).natDegree:=by
   rw[natDegree_C_mul nn',sz];clear * - bd low;omega
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,sz]
 let a:=(D.gj 2).map ι
 let roots:=a.roots.toFinset
 have pt (x:L) (_:x∈roots):=native_point65 S mid R T normal hn eq h upper low space triples ht dn x
 have sum:=Finset.sum_le_sum pt
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
 rw[sum_multiplicities_eq_degree a roots (by exact Finset.Subset.refl _)] at sum
 have n:=sum_multiplicities_le_degree (z43_poly (z43_sites D 0)) roots
 have m:=sum_multiplicities_le_degree (z43_poly (z43_sites D 1)) roots
 rw[z43_poly_deg,z43_zero] at n
 rw[z43_poly_deg,z43_first] at m
 have y:=sum_multiplicities_le_degree H roots
 have z:=sum_multiplicities_le_degree B.derivative roots
 have high:=highBound65 S mid eq
 dsimp only [B] at z dj
 dsimp only [a] at sum
 clear * - high sum n m y z dj deg upper
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
