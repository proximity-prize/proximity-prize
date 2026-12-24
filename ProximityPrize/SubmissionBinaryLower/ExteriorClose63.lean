import ProximityPrize.SubmissionBinaryLower.ExteriorOff63
set_option autoImplicit false
set_option Elab.async false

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

/- The unpaid row bounds the old outside count b. Independently, the
   nonjoint reduced roots contribute enough mass to absorb two per clean
   site, even after rounding the total down to a multiple of four. -/
theorem off_bound63 (m e v b h r t z:ℕ)
    (old:2*m+2*e+16*v+4*b≤4550+h)
    (fail:2084000+1000*h<1995*m+1847*e+9871*v+1738*b)
    (high:3*r≤4550+t) (lower:4096≤t) (size:2*t≤4550+3*z)
    (cost:2*m+2*e+16*v+4*(5*z/4)≤2*r+h):False:=by
 have small:b≤1100:=by clear * - old fail;omega
 have extra:2*r+300≤4*(5*z/4):=by clear * - high lower size;omega
 clear * - small extra cost fail
 omega

set_option maxHeartbeats 3500000 in
theorem no_detail63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (h off:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤317000)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+128*D.n3)
  (details:NativeDetailed63 D h off)
  (fail:2084000+1000*h<1995*D.n1+1847*nativeExceptional D+9871*D.n3+1738*off):False:=by
 obtain ⟨H,hn,eq,deg,det⟩:=details
 obtain ⟨_,old,_,η,F,p,g,f,gn,ej,ed,dy,_,_,_,_,high,_,_,_,_,_,lower,_⟩:=det
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*z43_poly (z43_sites D 1)
 have id:z43J D H=(Ndom.map ι)*B.derivative+C (ι (Ndom.coeff 1))*B:=by
  change (Ndom.map ι*B).derivative=_
  rw[derivative_mul,md',add_comm]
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
 have top:=short_native60 S mid R T normal hn eq h upper small space triples ht
 have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
  obtain ⟨a,b⟩:=hx x hh
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
  have ki:=(Finset.mem_filter.mp hi).2.1
  by_contra! small
  have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
  exact (Nat.ne_of_gt a) z
 have payExc:2*nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have free (x:L) (out:(Ndom.map ι).eval x≠0) (i:I):z43_node i≠x:=by
  intro ix
  have zero:=(rootMultiplicity_eq_zero out)
  have one:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
  rw[ix,zero] at one
  exact Nat.zero_ne_one one
 obtain ⟨away,size,pts⟩:=off_mass63 _ _ B (z43J D H) _ split60 nn' id f gn ej ed dy
   (fun x out=>off_order_native63 S mid R T normal hn eq h upper small space triples ht x (free x out))
 have charge:(∑ i,H.rootMultiplicity (z43_node i))+4*(5*away.card/4)≤H.natDegree:=by
  let nodes:=Finset.univ.map z43_node
  have dis:Disjoint nodes away:=by
   refine Finset.disjoint_left.mpr ?_
   intro x mem ax
   obtain ⟨i,_,ix⟩:=Finset.mem_map.mp mem
   exact free x (pts x ax).1 i ix
  have per (x:L) (hx:x∈away):5≤H.rootMultiplicity x:=by
   obtain ⟨out,ord⟩:=pts x hx
   unfold B at ord
   rw[rootMultiplicity_mul (mul_ne_zero hn (z43_poly_n _)),z43_poly_ord,
     ite_eq_right (z43_away_not_mem (free x out) D 1),add_zero] at ord
   exact ord
  have hits:=Finset.sum_le_sum per
  rw[Finset.sum_const,smul_eq_mul] at hits
  have total:=sum_multiplicities_le_degree H (nodes ∪ away)
  rw[Finset.sum_union dis] at total
  unfold nodes at total
  rw[Finset.sum_map] at total
  clear * - total hits
  omega
 have doubled:=doubled48 S mid cap R T normal hn eq 2 (by decide) (by omega) (5*away.card/4) charge
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*(5*away.card/4)≤
   2*((z43_sites D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 exact off_bound63 D.n1 (nativeExceptional D) D.n3 off h _ F.U.natDegree away.card
   old fail high lower size (by clear * - weighted payExc;omega)

end ProximityPrize.SubmissionBinaryLower.B6445Zero

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
theorem close_exterior63 {cross:KerD45Data → Prop}:WindowPayment63 cross:=by
 intro u₀ u₁ q f S P Az z price hq window geom derivativeGate plane native gap hz d low s mid clean
   R T normal den red stable noCross many sharp fin lo hi room
 obtain ⟨sparse,_,outside,_,details,_,fail⟩:=sharp
 obtain ⟨_,_,bh,x,_,thi,_⟩:=sparse
 let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
 change h≤46933 at bh
 have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
  unfold h
  omega
 have small:d.D.n1+h≤317000:=by clear * - bh hi;omega
 have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+128*d.D.n3:=by
  clear * - bh hi x thi
  omega
 exact (B6445Zero.no_detail63 s mid low.orderCap R T normal h outside.card upper small space details fail).elim
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
