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
theorem pole_residual_eight (f : Twin s) (tp : TInput47 D t) :
    t ^ 8 ∣ f.E := by
  obtain ⟨_, _, A, _, ha, _⟩ := tp.charges
  have cop : IsCoprime t (loc (highPlaneSites s)) :=
    (clear_high tp).of_isCoprime_of_dvd_right
      (LinearJet.Pencil.site_dvd s _ (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
  apply (show IsCoprime (t ^ 8) (loc (highPlaneSites s) ^ 4) from cop.pow).dvd_of_dvd_mul_left
  rw [← f.oe]
  unfold OpSite
  rw [ha, LinearJet.Pencil.Reduced.Equiv.op_power]
  exact dvd_mul_right _ _
theorem pole_residual_degree (f : Twin s) (tp : TInput47 D t) :
    8 * t.natDegree ≤ f.E.natDegree := by
  simpa [natDegree_pow, Nat.mul_comm] using
    (natDegree_le_of_dvd (pole_residual_eight f tp) f.en)
theorem middle_root6451 (f:Twin s) (fc:f.C0.derivative=0) (i:I)
    (nz:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0):
    f.E.eval (BinaryIRSProfile.domain i)=0:=by
  have iden:Ndom*(D.gj 1*f.E)*loc (low D)^2=Ndom^2*(f.m*f.E):=by
    rw [show Ndom*(D.gj 1*f.E)*loc (low D)^2=Ndom*(D.gj 1*loc (low D)^2)*f.E by ring,f.mm]
    ring
  have a:=congrArg Polynomial.derivative iden
  rw [derivative_mul,derivative_square,mul_zero,add_zero,
      derivative_mul (f:=Ndom^2),derivative_square,f.mflat fc,zero_mul,mul_zero,add_zero] at a
  have b:=(mul_eq_zero.mp a).resolve_right (pow_ne_zero _ (loc_nonzero _))
  rw [derivative_mul,f.md] at b
  have c:=congrArg (fun g:K[X]=>g.eval (BinaryIRSProfile.domain i)) b
  simp only [eval_add,eval_mul,eval_C,locator_root,zero_mul,add_zero,eval_zero] at c
  exact (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left f.mn)).resolve_left nz
noncomputable def middle6451 (D:KerD45Data):Finset I:=
  Finset.univ.filter fun i=>D.k i=1 ∧ (D.gj 1).eval (BinaryIRSProfile.domain i)≠0
theorem middle_charge6451 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t)
    {r:K[X]} (rc:IsCoprime r Ndom):
    loc (middle6451 D)∣f.E ∧ IsCoprime r (loc (middle6451 D)) ∧
    IsCoprime t (loc (middle6451 D)) ∧ IsCoprime (loc (nativeHighSites D)) (loc (middle6451 D)):=by
  have rs (i:I):r.eval (BinaryIRSProfile.domain i)≠0:=by
    obtain ⟨a,b,e⟩:=rc
    have v:=congrArg (fun q:K[X]=>q.eval (BinaryIRSProfile.domain i)) e
    intro z
    simp [z,locator_root] at v
  refine ⟨?_,Route51.clean_loc _ _ (fun i _=>rs i),?_,?_⟩
  · rw [←pow_one (loc _)]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (middle_root6451 f fc i (Finset.mem_filter.mp hi).2.2)
  · obtain ⟨_,_,_,_,_,eb,_⟩:=tp.charges
    apply Route51.clean_loc
    intro i hi ht
    apply (Finset.mem_filter.mp hi).2.2
    rw [eb,eval_mul,eval_pow,ht,zero_pow (by decide:2≠0),zero_mul]
  apply Route51.clean_loc
  intro i hi
  unfold loc
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  intro same
  have eq:=BinaryIRSProfile.domain.injective same
  subst j
  have lo:=(Finset.mem_filter.mp hi).2.1
  have high:=(Finset.mem_filter.mp hj).2
  omega
theorem nodeWeighted51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
    (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rc:IsCoprime r Ndom) (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2):
    12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+max (11*(D.n3:ℤ)) (10*(D.n3:ℤ)+(off s).card)+(middle6451 D).card+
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
  obtain ⟨md,mr,mt,mh⟩:=middle_charge6451 f fc tp rc
  have mp:= (clear_peak _ mh.symm).symm
  have mo:= (mh.symm.of_isCoprime_of_dvd_right nco).symm
  have mx:IsCoprime (r^12*U^3*(t^18*h^5*(loc A)^5)*loc (peaks D)^11) (loc (middle6451 D)):=
    ((mr.pow_left.mul_left (mr.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
      ((mt.pow_left.mul_left (mt.of_isCoprime_of_dvd_left ht).pow_left).mul_left
        (mt.of_isCoprime_of_dvd_left at').pow_left)).mul_left mp.pow_left
  have fee:=natDegree_le_of_dvd ((mx.mul_left mo).mul_dvd div2 (dvd_mul_of_dvd_left md _))
    (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have fee' :=natDegree_le_of_dvd (mx.mul_dvd div (dvd_mul_of_dvd_left md _))
    (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
  have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
  have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
  have pc:=pow_ne_zero 11 (loc_nonzero (peaks D))
  have both:=mul_ne_zero (mul_ne_zero a c) pc
  rw [natDegree_mul both (loc_nonzero _),natDegree_mul (mul_ne_zero a c) pc,
    natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg,loc_deg] at fee'
  rw [natDegree_mul (mul_ne_zero both (loc_nonzero o)) (loc_nonzero _),
    natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _))) (loc_nonzero _),loc_deg,
      natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg,loc_deg] at fee
  have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
  rw [pe,ae] at fee fee'
  have many:(off s).card≤ o.card+(peaks D).card:=Finset.card_le_card_sdiff_add_card
  rw [pe] at many
  unfold h at fee fee'
  omega
theorem nodeLimit51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
    (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rc:IsCoprime r Ndom) (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
    12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*ix+2*HeightSlack47 D ix+max (11*(D.n3:ℤ)) (10*(D.n3:ℤ)+(off s).card)+(middle6451 D).card+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
  have a:=nodeWeighted51 f fc tp jet ct nodes rn un ur rc rt cp d
  have b:=roof_sum49 f H M
  omega
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
