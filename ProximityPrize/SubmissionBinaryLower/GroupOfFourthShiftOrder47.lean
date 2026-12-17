import ProximityPrize.SubmissionBinaryLower.FourthVCompressed50
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMatrixJets47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
set_option autoImplicit false
section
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)

namespace Project
variable {a} {l:a.Link} (b:a.Project l)
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem price_end (hq:q=1∨q=2) (hs:100000000≤ S.card)
    (bn: ∀z∈S,f.b z≠0) (pick:k≤315780∧250364≤ den∧5*k≤1048577+2*den)
    (flat: ∀ i,(a.p i).derivative=0)
    {w:K[X]} (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0)
    (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
    (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
    (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)≠0 →
      (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)).natDegree+2*w.natDegree <
       6*a.g.natDegree+a.e.natDegree+a.χ.natDegree) ∧
    a.e.natDegree+a.χ.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree:=by
  have hc:=a.c_price p hq hs
  obtain ⟨ad,ps,wide,md⟩:=a.pp_cost p flat hq hs
  obtain ⟨bd,wide2⟩:=a.dd_cost p flat hq hs bn
  have hl:=congrArg natDegree p.r.hl
  have l0:p.r.l≠0:=right_ne_zero_of_mul
    (show f.H*p.r.l≠0 by rw [p.r.hl];exact ndomN)
  rw [natDegree_mul f.hn l0,locator_degree] at hl
  have ht:=p.r.ld
  have low:=p.ld
  obtain ⟨eq,le⟩:=band_values47 k den mid _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hl
    ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
    (b.costA hc) (b.costW hc e wn)
  refine ⟨?_,le⟩
  intro nz
  have:=b.compressed50 flat e s p.r.l p.r.hl κ kd mh _ hc nz
  omega
end Project
variable {k den mid:ℕ} (p:f.Bands k den mid)
include a p in
theorem impossible (hq:q=1∨q=2) (hs:100000000≤ S.card) (wide:f.Wider)
    (bn: ∀z∈S,f.b z≠0) (pick:k≤315780∧250364≤ den∧5*k≤1048577+2*den):False:=by
  obtain ⟨l⟩:=a.link
  by_cases flat:(a.p false*a.p true).derivative=0
  · have fl:=a.flat_of flat
    obtain ⟨b⟩:=l.project
    obtain ⟨w,e⟩:=b.weave
    have s:=b.sqA (a.psmall fl wide hq hs)
    have wn:=b.nonzero hs e s
    obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
    obtain ⟨cap,wd⟩:=b.price_end p hq hs bn pick fl e wn s κ kd mh
    obtain ⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
    exact rank3_value47 f.H p.r.l a.g a.e w a.χ y κ p.r.hl a.gn a.en wn a.χn
       kd mh cap wd dv (b.sharedC e wn) (b.shared e wn) (b.odd e s wn)
  · obtain ⟨b⟩:=l.tangent flat
    exact b.impossible hs
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
private theorem nontrivial {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
    (nz:U≠0∨V≠0∨R≠0∨T≠0)
    (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
    R≠0∨T≠0:=by
  by_contra! h
  have j (z:K) (hz:z∈S):
      0 ∣ cubic47 (zc47 q z) U 0 V 0:=by
    have e:=rel z hz
    rw [ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
    simpa [cubic47,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
  obtain ⟨a,_,b,_⟩:=cubic47_dvd hq hs j
  simp at a b
  simp [a,b,h.1,h.2] at nz

private theorem lin_slope {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
    (nz:U≠0∨V≠0∨R≠0∨T≠0) (e:rs47 R T U 0 V=0)
    (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
    ∃A B D:K[X],D≠0 ∧ ∀z∈S,ax47 (zc47 q z) R T≠0 →
       f.a z*(A+zc47 q z*B)=f.b z*D:=by
  have hn:=f.nontrivial hq hs nz rel
  unfold rs47 at e
  rw [mul_zero,sub_zero] at e
  by_cases n:T=0
  · have nr:=hn.resolve_right (not_not.mpr n)
    have v:V=0:=by
      rw [n,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
    exact ⟨U,0,R,nr,fun z hz _=> by simpa [v,n,bx47,ax47] using rel z hz⟩
  refine ⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
  intro z hz h
  have t:=rel z hz
  apply mul_left_cancel₀ h
  have d:R^2*V=T^2*U:=by
    linear_combination e - T^2*U*CharTwo.two_eq_zero (R:=K[X])
  unfold ax47 bx47 at *
  linear_combination T^2*t+f.a z*d+f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])

private theorem ax_lost {R T:K[X]} (hq:q=1∨q=2) (n:R≠0∨T≠0):
    (S.filter fun z=> ax47 (zc47 q z) R T=0).card≤1:=by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have d:(zc47 q x-zc47 q y)*T=0:=by
    have e:=(Finset.mem_filter.mp hx).2
    have h:=(Finset.mem_filter.mp hy).2
    unfold ax47 at e h
    linear_combination e-h
  have tz:=(mul_eq_zero.mp d).resolve_left (zc47_unit hq ne).ne_zero
  have r:=(Finset.mem_filter.mp hx).2
  rw [ax47,tz,mul_zero,add_zero] at r
  simp [tz,r] at n

theorem to_linear (hq:q=1∨q=2) (hs:100000001≤ S.card) (dep:f.Dependent):
    Nonempty (f.Duo47) ∨ ∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Linear:=by
  obtain ⟨U,V,R,T,nz,rel⟩:=dep
  have r (z:K) (hz:z∈S):
      f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T:=by
    unfold bx47 ax47 zc47
    rw [mul_zero,add_zero,← pow_mul]
    exact rel z hz
  have n:=f.nontrivial hq (by omega) nz r
  by_cases e:rs47 R T U 0 V=0
  · right
    obtain ⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
    let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
    have sub:J⊆S:=Finset.filter_subset _ _
    have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> ax47 (zc47 q z) R T=0)
    have small:=ax_lost (S:=S) hq n
    refine ⟨J,sub,?_,u,v,d,dn,?_⟩
    · unfold J;omega
    intro z hz
    exact s z (sub hz) (Finset.mem_filter.mp hz).2
  left
  have ac (z:K) (hz:z∈S):ax47 (zc47 q z) R T≠0:=by
    intro eq
    have h:=r z hz
    rw [eq,mul_zero] at h
    have t:=(mul_eq_zero.mp h).resolve_left (f.an z hz)
    exact e (by rw [rs47_ideal (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
  have pair:Pair47 f False R T U 0 V:=⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
  obtain ⟨t⟩:=pair.pack hq (by omega)
  exact t.duo hq (by omega)
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)

noncomputable def rp:=(f.r+f.q*D.P^2)*loc (low D)
noncomputable def pp:=f.p+f.q*D.P
noncomputable def rem (S:KerD45Syzygy D):=loc (low D)*loc (off S)*loc (misses47 S)

theorem mre:Ndom=loc (fits47 S)*rem S:=by
  rw [loc_split S,loc_partition47];unfold rem;ring

theorem rp_two:
    f.rp^2=(Ndom*f.m*(D.f1.eval D.P)).derivative:=by
  rw [rp,←f.mm,show D.gj 1*loc (low D)^2*D.f1.eval D.P=
      D.gj 1*D.f1.eval D.P*loc (low D)^2 by ring,derivative_mul,derivative_square,
      mul_zero,add_zero,mul_pow,add_pow_char _ _ 2,mul_pow,f.r2,f.q2,fp_eq]
  have z:D.gj 1*(D.gj 2*D.P^4 +D.gj 1*D.P^2+D.gj 0) =
      D.gj 1*D.gj 0+D.gj 2*D.gj 1*D.P^4+(D.gj 1*D.P)^2:=by ring
  rw [z,map_add,derivative_square,add_zero,map_add,
      derivative_mul (f:=D.gj 2*D.gj 1) (g:=D.P^4),derivative_fourth];ring

theorem pp_two:f.pp^2=(D.gj 2*(D.f1.eval D.P)).derivative:=by
  rw [pp,add_pow_char _ _ 2,mul_pow,f.p2,f.q2,fp_eq]
  have z:D.gj 2*(D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0) =
      D.gj 2*D.gj 0+D.gj 2*D.gj 1*D.P^2+(D.gj 2*D.P^2)^2:=by ring
  rw [z,map_add,derivative_square,add_zero,map_add,
      derivative_mul (f:=D.gj 2*D.gj 1) (g:=D.P^2),derivative_square];ring

theorem tensor (u:Shift S):
    ∃ r0 p0:K[X],f.rp=loc (fits47 S)^2*r0∧f.pp=loc (fits47 S)*p0 ∧
    r0^2=(rem S*f.m*u.T0).derivative∧p0^2=(D.gj 2*loc (fits47 S)*u.T0).derivative:=by
  let A0:=loc (fits47 S)
  have an:A0≠0:=loc_nonzero _
  have ea:f.rp^2=(A0^2)^2*(rem S*f.m*u.T0).derivative:=by
    rw [f.rp_two,mre (S:=S),u.tf,show A0*rem S*f.m*(A0^3*u.T0)=(A0^2)^2*(rem S*f.m*u.T0) by ring,
      derivative_mul,derivative_square,zero_mul,zero_add]
  have eb:f.pp^2=A0^2*(D.gj 2*A0*u.T0).derivative:=by
    rw [f.pp_two,u.tf,show D.gj 2*(A0^3*u.T0)=A0^2*(D.gj 2*A0*u.T0) by ring,
      derivative_mul,derivative_square,zero_mul,zero_add]
  have dr:A0^2∣f.rp:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,ea⟩
  have dp:A0∣f.pp:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,eb⟩
  obtain ⟨r0,hr⟩:=dr
  obtain ⟨p0,hp⟩:=dp
  rw [hr,mul_pow] at ea
  rw [hp,mul_pow] at eb
  exact ⟨r0,p0,hr,hp,mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 an)) ea,
    mul_left_cancel₀ (pow_ne_zero _ an) eb⟩

theorem shiftedQ (r0 p0:K[X]) (hr:f.rp=loc (fits47 S)^2*r0)
    (hp:f.pp=loc (fits47 S)*p0):
    (loc (low D)*p0)^2+f.Q*r0=(delta S)*(loc (low D)*loc (misses47 S)*loc (off S)^2)^2*f.C0:=by
  have eq:(loc (low D)*f.pp)^2+f.Q*f.rp =
      loc (low D)^2*(delta S*loc (highPlaneSites S)^2*loc (off S)^4*f.C0):=by
    rw [pp,Q,rp,←f.ck,mul_pow,add_pow_char _ _ 2]
    linear_combination loc (low D)^2*f.q^2*D.P^2*CharTwo.two_eq_zero (R:=K[X])
  rw [hr,hp,loc_partition47] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 (loc_nonzero (fits47 S)))
  linear_combination eq

end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)

theorem sq_inj47 {a b:K[X]} (h:a^2=b^2):a=b:=by
  have z:(a+b)^2=0:=by rw [add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
  exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)

structure Cool (f:Twin S) where
  α:K[X]
  β:K[X]
  c:K[X]
  n:K[X]
  an:α≠0
  bn:β≠0
  cn:c≠0
  nn:n≠0
  hh:f.H=α^2
  jj:f.J=β^2
  cc:f.C0=c^2
  m2:n^2=f.m*f.E
  qh:f.Q*f.E=n*α^2
  gj:f.g*f.E=n*β^2

theorem cool (flat:f.C0.derivative=0):Nonempty (Cool f):=by
  obtain ⟨α,ha⟩:=(derivative_eq_zero_iff_sq _).mp f.Hflat
  obtain ⟨β,hb⟩:=(derivative_eq_zero_iff_sq _).mp f.jd
  obtain ⟨c,hc⟩:=(derivative_eq_zero_iff_sq _).mp flat
  obtain ⟨n,hn⟩:=(derivative_eq_zero_iff_sq _).mp (f.mflat flat)
  have a:α≠0:=by intro z;apply f.Hn;rw [ha,z,zero_pow (by decide:2≠0)]
  have b:β≠0:=by intro z;apply f.Jn;rw [hb,z,zero_pow (by decide:2≠0)]
  have d:c≠0:=by intro z;apply f.cn;rw [hc,z,zero_pow (by decide:2≠0)]
  have n0:n≠0:=by intro z;apply mul_ne_zero f.m0 f.en;rw [hn,z,zero_pow (by decide:2≠0)]
  refine ⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
  · rw [←ha]
    apply sq_inj47
    rw [mul_pow,mul_pow,←hn]
    linear_combination -f.E*f.mH flat
  · rw [←hb]
    apply sq_inj47
    rw [mul_pow,mul_pow,←hn]
    linear_combination -f.E*f.mJ flat

namespace Cool
variable {f:Twin S} (p:Cool f)
include p

theorem product (r0 p0:K[X]) (hr:f.rp=loc (fits47 S)^2*r0)
    (hp:f.pp=loc (fits47 S)*p0):
    ∃ Y0:K[X],f.Q*r0=Y0^2:=by
  let V:=loc (low D)*loc (misses47 S)*loc (off S)^2
  let B0:=f.Δ*V*p.c
  have e:=f.shiftedQ r0 p0 hr hp
  have s:delta S*V^2*f.C0=B0^2:=by unfold B0;rw [p.cc,←f.dd];ring
  rw [s] at e
  refine ⟨B0+loc (low D)*p0,?_⟩
  rw [add_pow_char _ _ 2,←e,add_comm ((loc (low D)*p0)^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem root4 (u:Shift S) (r0 p0:K[X]) (hr:f.rp=loc (fits47 S)^2*r0)
    (hp:f.pp=loc (fits47 S)*p0) (rs:r0^2=(rem S*f.m*u.T0).derivative):
    ∃ r:K[X],r0*f.E=p.n*r^2∧r^4=(f.E*rem S*u.T0).derivative:=by
  have e:(r0*f.E)^2=p.n^2*(f.E*rem S*u.T0).derivative:=by
    have d:=congrArg derivative p.m2
    rw [derivative_square,derivative_mul] at d
    rw [mul_pow,p.m2,rs,derivative_mul,derivative_mul,derivative_mul,derivative_mul]
    linear_combination -rem S*u.T0*f.E*d - rem S*u.T0*f.m*f.E*f.E.derivative*CharTwo.two_eq_zero (R:=K[X])
  have nd:p.n∣r0*f.E:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,e⟩
  obtain ⟨w,hw⟩:=nd
  obtain ⟨Y0,hy⟩:=p.product r0 p0 hr hp
  have ne:p.n*p.α≠0:=mul_ne_zero p.nn p.an
  have q:(p.n*p.α)^2*w=(f.E*Y0)^2:=by
    rw [mul_pow,mul_pow,←hy]
    linear_combination -(f.Q*f.E)*hw-(p.n*w)*p.qh
  have dv:p.n*p.α∣f.E*Y0:=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,q.symm⟩
  obtain ⟨r,h⟩:=dv
  rw [h,mul_pow (p.n*p.α) r] at q
  rw [mul_left_cancel₀ (pow_ne_zero _ ne) q] at hw
  refine ⟨r,hw,?_⟩
  rw [hw,mul_pow p.n] at e
  exact (show r^4=(r^2)^2 by ring).trans (mul_left_cancel₀ (pow_ne_zero _ p.nn) e)
end Cool
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)

end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)

structure Link (p:Cool f) where
  w:K[X]
  r:K[X]
  wn:w≠0
  ws:w^2=p.n*f.E*f.Y
  wa:p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
  rs:f.r*loc (low D)*f.E=p.n*r^2
  mw:Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)

namespace Link
variable {p:Cool f} (v:Link p)
noncomputable def G:=p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w

theorem fundamental:
    f.E^2*p.α^2=(D.gj 2*f.E*loc (off S)*(p.α*v.w)).derivative+
     delta S*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative:=by
  rw [←p.hh,v.wa]
  let T0:=D.gj 2*f.Δ*loc (low D)*f.B
  let T1:=D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c
  rw [show D.gj 2*f.E*loc (off S)*(f.E*f.Δ*loc (low D)*loc (off S)*
        (f.B+delta S*loc (off S)*p.c))=
      (f.E*loc (off S))^2*T0+delta S*(f.E*loc (off S))^2*T1 by unfold T0 T1;ring,
    derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_mul (f:=delta S*(f.E*loc (off S))^2),
    derivative_mul (f:=delta S),derivative_square,←f.dd,derivative_square,
    zero_mul,mul_zero,zero_add,zero_mul,zero_add]
  change f.E^2*(loc (off S)^2*T0.derivative)=_+_*T1.derivative
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem gsig:
    v.G^2=(D.gj 2*(p.n*loc (low D))*loc (off S)*v.w*v.G).derivative+
     delta S*(p.n*loc (low D))^2*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative:=by
  let Xn:=p.n*loc (low D)
  let O:=loc (off S)
  let B:=D.gj 2*Xn
  have b:v.G=Xn*f.E*p.α+O*B.derivative*v.w:=rfl
  rw [b,add_pow_char _ _ 2]
  change _=(B*O*v.w*(Xn*f.E*p.α+O*B.derivative*v.w)).derivative+_
  rw [show B*O*v.w*(Xn*f.E*p.α+O*B.derivative*v.w)=
      Xn^2*(D.gj 2*f.E*O*(p.α*v.w))+(O*v.w)^2*(B*B.derivative) by unfold B;ring,
    derivative_add,derivative_mul (f:=Xn^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=(O*v.w)^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=B) (g:=B.derivative),derivative_twice_zero,mul_zero,add_zero]
  unfold Xn O
  linear_combination (p.n*loc (low D))^2*v.fundamental
end Link
end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
section

theorem aG:
   f.E*p.α*v.G=D.gj 2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w).derivative+
    delta S*p.n*loc (low D)*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative:=by
  let Xn:=p.n*loc (low D)
  let O:=loc (off S)
  let B:=D.gj 2*Xn
  have b:v.G=Xn*f.E*p.α+O*B.derivative*v.w:=rfl
  have h:=v.fundamental
  rw [b]
  unfold B Xn O
  simp only [derivative_mul] at h ⊢
  linear_combination (p.n*loc (low D))*h+
    p.n*loc (low D)*f.E*loc (off S)*p.α*v.w*(D.gj 2).derivative*CharTwo.two_eq_zero (R:=K[X])

theorem nder:
   p.n^2*(Ndom*f.E*S.R).derivative=
     delta S*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2):=by
  have h:p.n^2*(Ndom*f.E*S.R)=(f.E*loc (low D))^2*(D.gj 1*S.R):=by
    rw [p.m2];linear_combination -S.R*f.E^2*f.mm
  have h':=congrArg derivative h
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=(f.E*loc (low D))^2),
    derivative_square,zero_mul,zero_add,syzygy_derivative] at h'
  rw [h'];unfold delta;ring

theorem mt:
   Ndom^2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w).derivative =
   delta S*(p.α^2*loc (low D)^4*loc (off S)^2*f.E^2*(D.Pj 1).comp (X^2)+
    p.n^2*loc (low D)^2*loc (off S)^2*(Ndom*f.E*p.α*v.r).derivative):=by
  have e:Ndom^2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w) =
    (p.α*p.n*loc (low D)*loc (off S))^2*(Ndom*f.E*S.R)+
    (f.Δ*p.n*loc (low D)*loc (off S))^2*(Ndom*f.E*p.α*v.r):=by
    have d:=v.mw
    rw [←f.dd] at d
    linear_combination Ndom*p.n*loc (low D)*f.E*loc (off S)*p.α*d
  have d:=congrArg derivative e
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_mul (f:=(p.α*p.n*loc (low D)*loc (off S))^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=(f.Δ*p.n*loc (low D)*loc (off S))^2),derivative_square,zero_mul,zero_add] at d
  rw [d]
  have h:=nder (p:=p)
  rw [←f.dd] at h ⊢
  linear_combination (p.α*loc (low D)*loc (off S))^2*h

theorem mainG:
   Ndom^2*f.E*p.α*v.G=delta S*loc (off S)^2*
     (D.gj 2*p.α^2*loc (low D)^4*f.E^2*(D.Pj 1).comp (X^2)+
     D.gj 2*p.n^2*loc (low D)^2*(Ndom*f.E*p.α*v.r).derivative+
     p.n*loc (low D)*Ndom^2*f.E^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative):=by
  linear_combination Ndom^2*v.aG+D.gj 2*v.mt
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

theorem vnr (d:0< v4 i x f.Δ):At4 i x v.r (1-v4 i x p.n):=by
  intro rn
  have n:p.n*v.r^2≠0:=mul_ne_zero p.nn (pow_ne_zero _ rn)
  have dv:f.Δ∣f.r:=by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
    rw [f.dd,f.r2,(native_Wronskians S).2.2]
    exact dvd_mul_right _ _
  have ge:=vdvd i x n (show f.Δ∣p.n*v.r^2 from
    v.rs ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _))
  rw [vmul i x p.nn (pow_ne_zero _ rn),vpow i x rn] at ge
  have:=vnn i x p.n
  omega

theorem vw (d:0< v4 i x f.Δ) (sm:v4 i x v.w< v4 i x (delta S)):
    v4 i x p.α≤ v4 i x v.w:=by
  have h:=vsplit i x S
  have u:=vnode i x
  have m:=vnn i x (loc (low D))
  have o:=vnn i x (loc (off S))
  have n:=vnn i x p.n
  have a:=(a4 i x p.α).mul (f.vR i x d)
  have b:=(a4 i x (delta S)).mul (v.vnr i x d)
  have c:=(a.weaken (min_le_left _ _)).add (b.weaken (min_le_right _ _))
  have g:At4 i x (Ndom*v.w)
     (v4 i x p.n+v4 i x (loc (low D))+v4 i x (loc (off S))+
      min (v4 i x p.α+v4 i x (loc (highPlaneSites S))) (v4 i x (delta S)+(1-v4 i x p.n))):=by
    rw [v.mw]
    exact (((a4 i x p.n).mul (a4 i x _)).mul (a4 i x _)).mul c
  have j:=g (mul_ne_zero ndomN v.wn)
  rw [vmul i x ndomN v.wn] at j
  omega

theorem valpha (d:0< v4 i x f.Δ):
    v4 i x (loc (highPlaneSites S))≤ v4 i x p.α:=by
  have g:=vsplit i x S
  have u:=vnode i x
  have m:=vnn i x (loc (low D))
  have o:=vnn i x (loc (off S))
  have a:=vnn i x p.α
  have hd:0< v4 i x (delta S):=by rw [f.vΔ];omega
  obtain ⟨rn,r1⟩:=dR_mul i x S hd
  have r:=f.vR i x d rn
  have h:=vparity i x S hd
  have na:=vnn i x (D.gj 2)
  by_cases z:0< v4 i x (loc (highPlaneSites S))
  case neg=> omega
  have eq:p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4:=by
    have e:=f.Hsq
    rw [p.hh,p.jj] at e
    linear_combination -e-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
  have t:At4 i x (p.α^4) 1:=by
    rw [eq]
    exact ((((a40 i x _).mul (a4 i x (D.gj 2))).mul (a40 i x _)).weaken (by omega)).add
        (((a4 i x Ndom).mul (a40 i x _)).weaken (by omega))
  have b:=t (pow_ne_zero _ p.an)
  rw [vpow i x p.an] at b
  omega

end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

theorem vgw:At4 i x (v.G*v.w) (v4 i x (delta S)):=by
  intro nz
  have gn:=left_ne_zero_of_mul nz
  rw [vmul i x gn v.wn]
  have ng:=vnn i x v.G
  by_cases sm:v4 i x v.w< v4 i x (delta S)
  case neg=> omega
  have d:0< v4 i x f.Δ:=by have:=vnn i x v.w;have:=f.vΔ i x;omega
  have le:=v.vw i x d sm
  have hl:=valpha (p:=p) i x d
  have h:=vsplit i x S
  have u:=vnode i x
  have m:=vnn i x (loc (low D))
  have o:=vnn i x (loc (off S))
  have e:=vnn i x f.E
  have n:=vnn i x p.n
  have a:=vnn i x p.α
  have g:=vnn i x (loc (highPlaneSites S))
  let z:=2*v4 i x Ndom+v4 i x f.E+v4 i x p.α-v4 i x v.w-2*v4 i x (loc (off S))
  have h₁:At4 i x (D.gj 2*p.α^2*loc (low D)^4*f.E^2*(D.Pj 1).comp (X^2)) z:=by
    exact (((((a40 i x _).mul ((a4 i x p.α).pow 2)).mul ((a4 i x _).pow 4)).mul
      ((a4 i x _).pow 2)).mul (a40 i x _)).weaken (by unfold z;omega)
  have h₂:At4 i x (D.gj 2*p.n^2*loc (low D)^2*(Ndom*f.E*p.α*v.r).derivative) z:=by
    have r:=((((a4 i x Ndom).mul (a4 i x f.E)).mul (a4 i x p.α)).mul (v.vnr i x d)).deriv
    exact ((((a40 i x _).mul ((a4 i x _).pow 2)).mul ((a4 i x _).pow 2)).mul r).weaken
      (by unfold z;omega)
  have h₃:At4 i x (p.n*loc (low D)*Ndom^2*f.E^2*
      (D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative) z:=by
    exact (((((a4 i x _).mul (a4 i x _)).mul ((a4 i x _).pow 2)).mul ((a4 i x _).pow 2)).mul
      (((((a40 i x _).mul (a4 i x _)).mul (a4 i x _)).mul (a4 i x f.Δ)).mul (a40 i x _)).deriv).weaken
      (by unfold z;omega)
  have g₁:=pow_ne_zero 2 ndomN
  have g₂:=mul_ne_zero g₁ f.en
  have g₃:=mul_ne_zero g₂ p.an
  have eq:At4 i x (Ndom^2*f.E*p.α*v.G)
      (v4 i x (delta S)+(2:ℕ)*v4 i x (loc (off S))+z):=by
    rw [v.mainG]
    exact ((a4 i x _).mul ((a4 i x _).pow 2)).mul ((h₁.add h₂).add h₃)
  have res:=eq (mul_ne_zero g₃ gn)
  rw [vmul i x g₃ gn,vmul i x g₂ p.an,vmul i x g₁ f.en,vpow i x ndomN] at res
  unfold z at res;omega

theorem gwDiv [IsAlgClosed F] (i:K →+* F):delta S∣v.G*v.w:=by
  by_cases z:v.G*v.w=0
  · rw [z];exact dvd_zero _
  apply (Polynomial.map_dvd_map' i).mp
  apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i (delta_nonzero S)) (mapN i z)).mpr
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  have h:=v.vgw i y z
  unfold v4 mult at h
  omega
end
end Twin.Cool.Link
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
