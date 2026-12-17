import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeLedger50
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
attribute [local irreducible] HeightSlack47

open Twin.Cool.Link.Root

theorem nodeWeighted51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
    (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2):
    12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+10*D.n3+(off s).card+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
  obtain ⟨A,at',ae,vd⟩:=nodeSummed f fc tp jet ct nodes
  let h:=EuclideanDomain.gcd t (D.gj 0)
  have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
  have p:=clear_peak r cp
  have q:=clear_peak t (clear_high tp)
  have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
  have r1:IsCoprime (r^12*U^3) t:=rt.pow_left.mul_left
    (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
  have r2:IsCoprime (r^12*U^3) (t^18*h^5*(loc A)^5):=
    (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
  have r3:IsCoprime (r^12*U^3*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
    (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
      ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
  have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (peaks_both f)
  let o:=off s \ peaks D
  have nco:loc o ∣ loc (nativeHighSites D):=
    LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1⟩)
  have no:loc o∣f.E:=by
    refine dvd_trans ?_ (Route51.off_dvd f)
    rw [←pow_one (loc o)]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact loc_factor i _ (Finset.mem_sdiff.mp hi).1
  have np:IsCoprime (loc (peaks D)) (loc o):=by
    apply Route51.clean_loc
    intro i hi
    unfold loc
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun e=>(Finset.mem_sdiff.mp hi).2
      ((BinaryIRSProfile.domain.injective e).symm ▸ hj))
  have p':=cp.of_isCoprime_of_dvd_right nco
  have q':=(clear_high tp).of_isCoprime_of_dvd_right nco
  have r4:IsCoprime (r^12*U^3*(t^18*h^5*(loc A)^5)) (loc o):=
    (p'.pow_left.mul_left (p'.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
      ((q'.pow_left.mul_left (q'.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q'.of_isCoprime_of_dvd_left at').pow_left)
  have div2:=(r4.mul_left np.pow_left).mul_dvd div (dvd_mul_of_dvd_left no _)
  have fee:=natDegree_le_of_dvd div2 (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
  have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
  have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _))) (loc_nonzero _),loc_deg,
      natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg] at fee
  have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
  rw [pe,ae] at fee
  have many:(off s).card≤ o.card+(peaks D).card:=Finset.card_le_card_sdiff_add_card
  rw [pe] at many
  unfold h at fee
  omega

theorem nodeLimit51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
    (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
    12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*ix+2*HeightSlack47 D ix+10*D.n3+(off s).card+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
  have a:=nodeWeighted51 f fc tp jet ct nodes rn un ur rt cp d
  have b:=roof_sum49 f H M
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

#print axioms ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48.nodeLimit51

