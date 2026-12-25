import ProximityPrize.SubmissionBinaryLower.ZBarrier65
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
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem delta65 {F:Type} [Field F] (M B:F[X]) (μ:F) (m:μ≠0)
 (d:M.derivative=C μ) (e:M.natDegree=2097152) (mn:M≠0) (b:B.natDegree≤370000):
 (M*B).derivative.natDegree≤B.natDegree ∨ (B.derivative≠0 ∧ 2097152≤(M*B).derivative.natDegree):=by
 rw[derivative_mul,d]
 by_cases z:B.derivative=0
 ·left;rw[z,mul_zero,add_zero,natDegree_C_mul m]
 right
 have sz:(C μ*B).natDegree<(M*B.derivative).natDegree:=by
  rw[natDegree_C_mul m,natDegree_mul mn z,e];omega
 rw[natDegree_add_eq_right_of_natDegree_lt sz,natDegree_mul mn z,e]
 exact ⟨z,Nat.le_add_right _ _⟩
theorem escape65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap:∀i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤370000)
  (small:4*(D.W_F-5242874)+12*D.n0+9*D.n1+h≤1677635):
  ∃H:L[X],H≠0 ∧ z43_rhs D=z43_lhs D*H ∧
   (H*z43_poly (z43_sites D 1)).derivative≠0 ∧ 2097152≤(z43J D H).natDegree:=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:=z43_factor_deg D hn eq
 let B:=H*z43_poly (z43_sites D 1)
 have b:B.natDegree≤D.n1+h:=by
  unfold B
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first]
  omega
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 rcases delta65 _ B _ nn' md' z43_M z43_mn (b.trans low) with v|v
 ·change (z43J D H).natDegree≤B.natDegree at v
  exact False.elim (sharp65 S mid R T normal eq (by clear * - v b low; omega) (by clear * - v b small; omega))
 exact ⟨H,hn,eq,v⟩

private theorem positive65 {F:Type} [Field F] (p:F[X]) (nz:p.derivative≠0):0<p.natDegree:=by
 by_contra! h
 apply nz
 rw[eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),derivative_C]
theorem floor65 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap:∀i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (small:4*(D.W_F-5242874)+12*D.n0+9*D.n1≤1677635):
  2097177≤8*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 by_contra! h
 have lo:D.n1≤370000:=by clear * - h;omega
 have up:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤0+2097176:=by clear * - h; omega
 obtain ⟨H,hn,eq,dn,_⟩:=escape65 S mid cap R T normal 0 up (by rw[Nat.add_zero];exact lo) (by rw[Nat.add_zero];exact small)
 have d:=z43_factor_deg D hn eq
 have pos:=positive65 _ dn
 rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first] at pos
 clear * - h d pos
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
