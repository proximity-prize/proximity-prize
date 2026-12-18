import ProximityPrize.SubmissionBinaryLower.FourthVCompressed50
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
  (bn: ∀z∈S,f.b z≠0) (pick:k≤318976∧243996≤ den∧5*k≤1048577+2*den)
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
  (bn: ∀z∈S,f.b z≠0) (pick:k≤318976∧243996≤ den∧5*k≤1048577+2*den):False:=by
 obtain ⟨l⟩:=a.link
 by_cases flat:(a.p false*a.p true).derivative=0
 ·have fl:=a.flat_of flat
  obtain ⟨b⟩:=l.project
  obtain ⟨w,e⟩:=b.weave
  have s:=b.sqA (a.psmall fl wide hq hs)
  have wn:=b.nonzero hs e s
  obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
  obtain ⟨cap,wd⟩:=b.price_end p hq hs bn pick fl e wn s κ kd mh
  obtain ⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
  exact rank3_value47 f.H p.r.l a.g a.e w a.χ y κ p.r.hl a.gn a.en wn a.χn
    kd mh cap wd dv (b.sharedC e wn) (b.shared e wn) (b.odd e s wn)
 ·obtain ⟨b⟩:=l.tangent flat
  exact b.impossible hs
end Duo47
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
 ·have nr:=hn.resolve_right (not_not.mpr n)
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
 ·right
  obtain ⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
  let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
  have sub:J⊆S:=Finset.filter_subset _ _
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> ax47 (zc47 q z) R T=0)
  have small:=ax_lost (S:=S) hq n
  refine ⟨J,sub,?_,u,v,d,dn,?_⟩
  ·unfold J;omega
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
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
 ·rw [←ha]
  apply sq_inj47
  rw [mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mH flat
 ·rw [←hb]
  apply sq_inj47
  rw [mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mJ flat
namespace Cool
variable {f:Twin S} (p:Cool f)
include p
end Cool
end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
end Link
end Twin.Cool
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
section
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
end Twin.Cool.Link
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
