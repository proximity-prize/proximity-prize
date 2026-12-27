import ProximityPrize.SubmissionBinaryLower.DetectorGain72
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem certificatePoleG72
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (ip:Place E) (infty:∀ a:F[X],ip.ord (φ a) = -(a.natDegree:ℤ))
  (fp:F → Place E)
  (place:∀ (x:F) (a:F[X]),(fp x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(fp x).ord (φ J)=1 → (fp x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch) (w:E),w≠0 ∧ -(H*ip.ord w)≤Price k Z Y ∧
   (k=.d → ∃ y:Coeff (FractionRing F[X]),f=(φ J/φ e)*g y (φ J/φ e) ∧
     detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   ∀ x:F,Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
    ((fp x).ord (d.d1 f/f)) ((fp x).ord w)∧(1≤(fp x).ord (φ e) → 0≤(fp x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ he
 obtain ⟨du,ns⟩:=N.ratio_nonzero J e he ha
 obtain ⟨s,hs⟩:=quotient_coordinates src ns f
 change f=u*g s u at hs
 subst f
 have hg:g s u≠0:=by intro h; apply fn; rw[h,mul_zero]
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)≤8*Z+Y :=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨highE,highD⟩:=N.global_jet_cap ip src infty s J e he hg P hp cap'
 have localcap (x:F):=N.finite_jet_cap (fp x) src x (place x) s J e hJ he hn hg
 by_cases ee:detector s u=0
 ·by_cases dd:determinant s u=0
  ·have hperm (p:Place E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine ⟨.z,1,one_ne_zero,by rw[hperm,mul_zero,neg_zero]; exact le_refl _,(fun h=>by cases h),?_⟩
   intro x
   refine ⟨?_,fun _ => le_of_eq (hperm _).symm⟩
   refine ⟨hperm _,?_⟩
   intro hm
   obtain ⟨_,us,ds⟩:=(localcap x).2.2.2.2.2.2 hm (cop x hm)
   have hd:g s u+u*g1 s u≠0:=by
    intro h
    have h1:=d.rules.normalized_log s u
    rw[h,zero_div,mul_zero] at h1
    exact div_ne_zero fd fn h1
   have hl:=d.rules.normalized_log s u
   change d.d1 (u*g s u)/(u*g s u)=_ at hl
   rw[hl]
   exact zero_local (fp x) s u un du us ds hg dd hd
  ·let w:=A^4*determinant s u/(g s u)^2
   have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg)
   refine ⟨.d,w,wn,?_,fun _=>⟨s,rfl,ee,dd⟩,?_⟩
   ·have hd : -(4*P) ≤ ip.ord w:=highD.resolve_left wn
    change -(H*ip.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,cost]
   intro x
   obtain ⟨_,low,_,pole,reg,_,unit⟩:=localcap x
   refine ⟨?_,fun h => (pole h).2.resolve_left wn⟩
   have ld : -3≤(fp x).ord w:=low.resolve_left wn
   obtain ⟨z,hz'⟩:=determinant_eighth_of_detector_zero s u ns ee
   have zn:z≠0:=by intro h; rw[hz',h,zero_pow (by decide:8≠0)] at dd; contradiction
   have even:(fp x).ord w % 2=0:=by
    unfold w
    rw[(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   refine ⟨by omega,fun hm hb => (reg hm hb).2.resolve_left wn,?_⟩
   intro hm
   obtain ⟨au,us,_⟩:=unit hm (cop x hm)
   obtain ⟨u0,u1,_,u3⟩:=determinant_local (fp x) s u ns un hn us au hg ee dd ld
   exact ⟨u0,u1,u3⟩
 ·let w:=A^8*detector s u/(g s u)^2
  have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
  refine ⟨.e,w,wn,?_,(fun h=>by cases h),?_⟩
  ·have he' : -(8*P) ≤ ip.ord w:=highE.resolve_left wn
   change -(H*ip.ord w)≤16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left he' hh.le,cost]
  intro x
  obtain ⟨low,_,mult,pole,reg,reg2,unit⟩:=localcap x
  refine ⟨?_,fun h => (pole h).1.resolve_left wn⟩
  refine ⟨low.resolve_left wn,fun hm => (mult hm).resolve_left wn,
   fun hm hb => (reg hm hb).1.resolve_left wn,fun hm hb hv => (reg2 hm hb hv).resolve_left wn,?_⟩
  intro hm
  obtain ⟨au,us,_⟩:=unit hm (cop x hm)
  obtain ⟨_,u1,u2,u3⟩:=detector_local (fp x) s u un hn us au hg ee
  exact ⟨u1,u2,u3,fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).1,
   fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).2⟩
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable [CharP F 2] [PerfectRing F 2]
theorem native_certificate39G72 (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(J.rootMultiplicity x:ℤ)=1 → (e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch) (w:E),w≠0∧H*spatialDegree w≤Price k Z Y ∧
   (k=.d → ∃ y:Coeff (FractionRing F[X]),f=(φ J/φ e)*g y (φ J/φ e) ∧
     detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)∧(1≤(e.rootMultiplicity x:ℤ) → 0≤ord x w):=by
 obtain ⟨d,N⟩:=native_exists F
 have hd:(nativeDerivative F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[rationalDerivative_algebraMap,derivative_X,map_one]
 have heq:d.d1 f=rationalDerivative f :=
  N.d1_eq rational_square_parity (nativeDerivative F) hd f
 have hx:∀ P:F[X],P≠0 → φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ) :=
  ord_algebraMap x a
 obtain ⟨k,w,wn,deg,higher,localBounds⟩:=N.certificatePoleG72 rational_square_parity
  (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
  (fun x => by rw[ep,ep]; exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
 refine ⟨k,w,wn,?_,higher,?_⟩
 ·change -(H * -spatialDegree w)≤_ at deg
  simpa only [mul_neg,neg_neg] using deg
 ·intro x
  have L:=localBounds x
  rw[ep,heq,ep] at L
  exact L
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
theorem Trial.native_certificateG72 (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop: ∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree):
  ∃ (mode:Branch) (jet:E),jet≠0∧H*spatialDegree jet≤Price mode Z Y ∧
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x jet)∧(1≤(e.rootMultiplicity x:ℤ)→0≤ord x jet)) ∧
  ∃ (d:Trial) (w:E),w≠0 ∧
   2*H*spatialDegree w≤d.price42 Z Y
    (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
   (∀ x:F,Trial.Higher42 d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
    (d=.psi→(J.rootMultiplicity x:ℤ)=0→0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x w)) ∧
   (d=.psi → mode=.d → ∀ x:F,(J.rootMultiplicity x:ℤ)=1 → ord x f=3 → -3≤ord x w) ∧
  ∃ (r:E),r≠0∧4*H*spatialDegree r≤3*(8*Z+Y) ∧
   (mode ≠ .z→d = .skip → ∀ x:F,Skip41 (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,jet,jetNZ,jetCap,higher,jetLocal⟩:=
  native_certificate39G72 J e hJ he ha cop f fn fd H Z Y hh hz hy cap
 have one:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have trivialCap:4*H*spatialDegree (1:E)≤3*(8*Z+Y):=by rw[one,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=native_exists F
 have hx: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.ratio_nonzero J e (hx e he) ha
 obtain ⟨s,hs⟩:=eighth_coordinates (move_coordinate rational_square_parity ns) (u/f)
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.global_jet39 (infinity F) rational_square_parity ip s J e
  (hx J hJ) (hx e he) hg P hp deg cap'
 have localcap (x:F):=N.finite_jet39 (finite x) rational_square_parity x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.finite_multiple42 (finite x) rational_square_parity x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have skipInfo:2*H*spatialDegree (1:E)≤Trial.price42 .skip Z Y (H*(spatialDegree f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero];exact le_refl _
   have skipLocal: ∀ x:F,Trial.Higher42 .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))∧(Trial.skip=Trial.psi→(J.rootMultiplicity x:ℤ)=0 →
      0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x (1:E)):=by
    intro x
    rw[← ep x J]
    exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h=> by cases h⟩
   by_cases null:g2 s u=0
   ·have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[null,null3,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[one,mul_zero];exact le_refl _,?_,
     .skip,1,one_ne_zero,skipInfo,skipLocal,(fun h=>by cases h),1,one_ne_zero,trivialCap,fun h=> False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=one_zero (finite x)
    refine ⟨⟨h1,?_⟩,fun _=> h1.ge⟩
    intro hm
    have hd:(nativeDerivative F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[rationalDerivative_algebraMap,derivative_X,map_one]
    have heq:d.d1 f=rationalDerivative f:=
     N.d1_eq rational_square_parity (nativeDerivative F) hd f
    have pair:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have hh:u*g s u*f=u^2:=by rw[←hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,heq] at h
     apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.normalized_log s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[pair] at hl
    have hd':g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd fn hl
    rw[hl]
    have unit:=(N.finite_jet_cap (finite x) rational_square_parity x (ep x) s J e
     (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
    obtain ⟨_,us,ds⟩:=unit (by rw[ep];exact hm) (by rw[ep];exact cop x hm)
    exact zero_local (finite x) s u un du us ds hg dd hd'
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,skipInfo,skipLocal,(fun h=>by cases h),
     t2 s u A,tw,?_,?_⟩
    ·have high: -3*P ≤ -spatialDegree (t2 s u A):=
      (N.global_jet41 (infinity F) rational_square_parity ip s J e
       (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
    ·intro _ _ x
     rw[←ep x J]
     exact N.finite_jet41 (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm az tw
  ·have wn:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,null,null3]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,
    ?_,?_,(fun h=>by cases h),1,one_ne_zero,trivialCap,fun _ h=> by cases h⟩
   ·have high: -6*P ≤ -spatialDegree (auxV s u A):=q2.resolve_left wn
    have hi: -3*P ≤ -spatialDegree (t2 s u A):=
     (N.global_jet41 (infinity F) rational_square_parity ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)≤36*Z+5*Y
    rw[spatialDegree_mul wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[← ep x J]
    refine ⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h=> by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·exact N.finite_two42 (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm tw
 ·have wn:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A/(φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,trivialCap,fun _ h=> by cases h⟩
  ·have high: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -spatialDegree (psiV s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
   rw[uf,us] at high
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -spatialDegree (psiV s u A) at high
   have sub: -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
    <;> ring
   simp only[Trial.price42]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←ep x J]
   rw[←ep x e]
   change Trial.Higher42 .psi _ _ _ ((finite x).ord _)∧(_→_→_→_≤(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _=> ((localcap x).1 wn).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)

  ·intro _ md x hm h3
   obtain ⟨y,fy,det,ny⟩:=higher md
   change f=u*g y u at fy
   have yn:g y u≠0:=by intro heq;apply fn;rw[fy,heq,mul_zero]
   have inv:g s u*g y u=1:=by rw[←hs,fy];field_simp
   have wf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have mm:(finite x).ord (φ J)=1:=by rw[ep];exact hm
   have zz:(finite x).ord (φ e)=0:=by rw[ep];exact cop x hm
   have us:(finite x).ord u=1:=by unfold u;rw[(finite x).div (hx J hJ) (hx e he),mm,zz];omega
   have a0:(finite x).lb A 0:=.inr (by unfold A;rw[ep];omega)
   have h:=psiThree72 (finite x) s y u d du un ns us inv hg yn det ny (by rw[wf];exact h3) a0
   change -3≤(finite x).ord (psiV s u A/(φ e)^6)
   rw[(finite x).div wn den,(finite x).pow (hx e he),zz,mul_zero,sub_zero]
   exact h.resolve_left wn
end ProximityPrize.SubmissionBinaryLower.FifthJet
