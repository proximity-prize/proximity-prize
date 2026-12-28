import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
theorem uBjR (s:Coeff F) (u:F) (ns:∀ z:F,z^2≠u)
 (he:detector s u=0) (hd:determinant s u≠0) :
 s.c*s.e=s.a*s.i:=by
 have hm:middle s=0:=uA82 ns ((uAS6 s u).symm.trans he)
 rw[uAS6,hm,zero_pow (by decide:8≠0),mul_zero,add_zero] at he
 have pr {x y:F} (h:x^8+u^4*y^8=0) : x=0 ∧ y=0:=by
  have id:(x^2+u*y^2)^4=0:=by
   rw[show (x^2+u*y^2)^4=(x^2)^4+(u*y^2)^4 from add_pow_char_pow _ _ 2 2]
   convert h using 1;ring
  have k:x^2+u*y^2=0:=by by_contra hn;exact pow_ne_zero 4 hn id
  have yy:y=0:=by
   by_contra hy
   apply ns (x/y)
   rw[div_pow,div_eq_iff (pow_ne_zero 2 hy)]
   linear_combination k-CharTwo.two_eq_zero (R:=F)*(u*y^2)
  rw[yy,zero_pow (by decide:2≠0),mul_zero,add_zero] at k
  exact ⟨by by_contra hn; exact pow_ne_zero 2 hn k,yy⟩
 obtain ⟨h1,h2⟩:=pr he
 rw[uAtP,hm,zero_pow (by decide:8≠0),mul_zero,add_zero] at hd
 have nz:s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)≠0:=by
  intro eq
  rw[eq,zero_pow (by decide:8≠0)] at hd
  exact hd rfl
 unfold middle at hm
 have p:(s.a*s.d+s.b*s.c)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.a*s.c*hm+s.a^2*h2+s.c^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.a^2*s.c*s.j+s.a*s.c^2*s.h)
 have q:(s.e*s.j+s.h*s.i)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.e*s.i*hm+s.e^2*h2+s.i^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.d*s.e^2*s.i+s.b*s.e*s.i^2)
 apply mul_left_cancel₀ nz
 linear_combination p+u*q-CharTwo.two_eq_zero (R:=F)*
   ((s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i))*s.a*s.i)

variable (p:Place F) (s y:Coeff F) (u:F)
theorem uBiA (hu:u≠0) (us:p.ord u=1) (hy:g y u≠0) (go:p.ord (g y u)=2)
 (cross:y.c*y.e=y.a*y.i):
 p.lb (g1 y u/g y u) 0 ∧ p.lb (g2 y u/g y u) (-2) ∧
 p.lb (g3 y u/g y u+g1 y u/g y u/u^2) 0 ∧
 p.lb (g2 y u/g y u+1/u^2) 1 ∧ p.lb (g4 y u/g y u) (-1):=by
 obtain ⟨a,b,c,d,e,h,i,j⟩:=p.uqY y u hu (.inl us) 2 (.inr go.ge)
 have aa:=improve p (b:=8) a (by omega)
 have bb:=improve p (b:=8) b (by omega)
 have cc:=improve p (b:=0) c (by omega)
 have dd:=improve p (b:=0) d (by omega)
 have ee:=improve p (b:=0) e (by omega)
 have hh:=improve p (b:=0) h (by omega)
 have ii:=improve p (b:=0) i (by omega)
 have jj:=improve p (b:=0) j (by omega)
 have h1:p.lb u 1:=Or.inr us.ge
 have h2:p.lb (u^2) 2:=by simpa using h1.power 2 (by decide)
 have h3:p.lb (u^3) 3:=by simpa using h1.power 3 (by decide)
 have h4:p.lb (u^4) 4:=by simpa using h1.power 4 (by decide)
 have b0:p.lb (c0 y u) 4:=(aa.weaken (by decide)).add (h4.mul ee)
 have b1:p.lb (c1 y u) 4:=(bb.weaken (by decide)).add (h4.mul hh)
 have b2:p.lb (c2 y u) 0:=cc.add ((h4.mul ii).weaken (by decide))
 have b3:p.lb (c3 y u) 0:=dd.add ((h4.mul jj).weaken (by decide))
 have ec:p.lb (y.e^8) 8:=by
  have ca:¬p.lb (y.c^8) 1:=by
   intro lb
   have more:p.lb (c2 y u) 1:=lb.add ((h4.mul ii).weaken (by decide))
   have z:p.lb (g y u) 3:=(((b0.weaken (by decide)).add ((h1.mul b1).weaken (by decide))).add
      ((h2.mul more).weaken (by decide))).add ((h3.mul b3).weaken (by decide))
   have:=z.resolve_left hy
   omega
  have cn:y.c^8≠0:=fun h=>ca (.inl h)
  have co:p.ord (y.c^8)=0:=by
   have lo:=cc.resolve_left cn
   have hi:¬ 1≤p.ord (y.c^8):=fun h=>ca (.inr h)
   omega
  have eq:y.e^8=y.a^8*y.i^8/y.c^8:=by
   rw[eq_div_iff cn,mul_comm,←mul_pow,cross,mul_pow]
  rw[eq]
  exact ((aa.mul ii).div cn).weaken (by omega)
 have g1lb:p.lb (g1 y u) 2:=(b1.weaken (by decide)).add ((h2.mul b3).weaken (by decide))
 have g2lb:p.lb (g2 y u) 0:=b2.add ((h1.mul b3).weaken (by decide))
 have g4lb:p.lb (g4 y u) 1:=(((ec.weaken (by decide)).add ((h1.mul hh).weaken (by decide))).add
    ((h2.mul ii).weaken (by decide))).add ((h3.mul jj).weaken (by decide))
 refine ⟨(g1lb.div hy).weaken (by omega),(g2lb.div hy).weaken (by omega),?_,?_,(g4lb.div hy).weaken (by omega)⟩
 ·have id:g3 y u/g y u+g1 y u/g y u/u^2=c1 y u/g y u/u^2:=by
   unfold g3 g1
   field_simp
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c3 y u)
  rw[id]
  have h:=p.pow hu 2
  norm_num at h
  exact ((b1.div hy).div (pow_ne_zero 2 hu)).weaken (by omega)
 ·have id:g2 y u/g y u+1/u^2=(c0 y u+u*c1 y u)/g y u/u^2:=by
   field_simp
   unfold g g2
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*(c2 y u+u*c3 y u))
  rw[id]
  have b0':p.lb (c0 y u) 8:=aa.add ((h4.mul ec).weaken (by decide))
  have h:=p.pow hu 2
  norm_num at h
  exact ((((b0'.weaken (show 5≤(8:ℤ) by decide)).add (h1.mul b1)).div hy).div (pow_ne_zero 2 hu)).weaken (by omega)

theorem uDMI (d:Hasse F) (du:d.d1 u≠0)
 (hu:u≠0) (us:p.ord u=1) (hs:g s u≠0) (hy:g y u≠0) (inv:g s u*g y u=1)
 (go:p.ord (g y u)=2) (ns:∀ z:F,z^2≠u) (he:detector y u=0) (hd:determinant y u≠0)
 (A:F) (ha:p.lb A 0):
 p.lb (psiV s u A) (-3):=by
 obtain ⟨bp,bq,br,bt,bm⟩:=uBiA p y u hu us hy go (uBjR y u ns he hd)
 let B:=g1 y u/g y u
 let C:=g2 y u/g y u
 let D:=g3 y u/g y u
 let M:=g4 y u/g y u
 have eq:u/g s u=u*g y u:=by rw[div_eq_iff hs,mul_assoc,mul_comm (g y u),inv,mul_one]
 have id:psiV s u A=A^10*((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)):=by
  rw[(uA0I s y u d du inv hs hy hu A).1,eq]
  dsimp only[B,C,D,M]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  field_simp
  <;> ring
 rw[id]
 have hv:p.lb (u*g y u/u^4) (-1):=by
  have hf:p.lb (u*g y u) 3:=Or.inr (by rw[p.mul hu hy,us,go];decide)
  have:=p.pow hu 4
  norm_num at this
  exact (hf.div (pow_ne_zero 4 hu)).weaken (by omega)
 have hx:p.lb (B^2+C) (-2):=((bp.power 2 (by decide)).weaken (by decide)).add bq
 have v:p.lb ((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)) (-3):=
  (((br.power 2 (by decide)).weaken (by decide)).add
    ((bq.mul (bt.power 2 (by decide))).weaken (by decide))).add (hx.mul (bm.add hv))
 exact ((ha.power 10 (by decide)).mul v).weaken (by decide)
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end
section
section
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
theorem uBaB
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (ip:Place E) (infty:∀ a:F[X],ip.ord (φ a) = -(a.natDegree:ℤ))
  (fp:F → Place E)
  (place:∀ (x:F) (a:F[X]),(fp x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(fp x).ord (φ J)=1 → (fp x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch) (w:E),w≠0 ∧ (k=.d → ∃ y:Coeff E, f=(φ J/φ e)*g y (φ J/φ e) ∧ detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   -(H*ip.ord w)≤Price k Z Y ∧
   (∀ x:F,k=.d → ((fp x).ord w+2*((fp x).ord f-(fp x).ord (φ J)+(fp x).ord (φ e)))%8=0) ∧
   ∀ x:F,Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
    ((fp x).ord (d.d1 f/f)) ((fp x).ord w)∧(1≤(fp x).ord (φ e) → 0≤(fp x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ he
 obtain ⟨du,ns⟩:=N.u8P J e he ha
 obtain ⟨s,hs⟩:=uBCc src ns f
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
 obtain ⟨highE,highD⟩:=N.uAzY ip src infty s J e he hg P hp cap'
 have localcap (x:F):=N.uye (fp x) src x (place x) s J e hJ he hn hg
 by_cases ee:detector s u=0
 ·by_cases dd:determinant s u=0
  ·have hperm (p:Place E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine ⟨.z,1,one_ne_zero,(fun h=>by cases h),by rw[hperm,mul_zero,neg_zero]; exact le_refl _,(fun _ h=>by cases h),?_⟩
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
   refine ⟨.d,w,wn,(fun _=>⟨s,rfl,ee,dd⟩),?_,?_,?_⟩
   ·have hd : -(4*P) ≤ ip.ord w:=highD.resolve_left wn
    change -(H*ip.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,cost]
   ·intro x _
    classical
    have sq:(fp x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0 :=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(fp x).ord (φ (X-C x))=1:=by rw[place,rootMultiplicity_X_sub_C];simp
     have nz':= ((fp x).uAjA d (N.ulb src x) xt xv hn (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.map1,hasseDeriv_one]
     rw[hh,d.uAWw (N.u9J src)] at nz'
     contradiction
    obtain ⟨z,hz'⟩:=uAEi s u ns ee
    have zn:z≠0:=by intro h; rw[hz',h,zero_pow (by decide:8≠0)] at dd; contradiction
    have ur:(fp x).ord u=(fp x).ord (φ J)-(fp x).ord (φ e):=(fp x).div hJ he
    unfold w
    rw[(fp x).mul un hg,(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   intro x
   obtain ⟨_,low,_,pole,reg,_,unit⟩:=localcap x
   refine ⟨?_,fun h => (pole h).2.resolve_left wn⟩
   have ld : -3≤(fp x).ord w:=low.resolve_left wn
   obtain ⟨z,hz'⟩:=uAEi s u ns ee
   have zn:z≠0:=by intro h; rw[hz',h,zero_pow (by decide:8≠0)] at dd; contradiction
   have even:(fp x).ord w % 2=0:=by
    unfold w
    rw[(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   refine ⟨by omega,fun hm hb => (reg hm hb).2.resolve_left wn,?_⟩
   intro hm
   obtain ⟨au,us,_⟩:=unit hm (cop x hm)
   obtain ⟨u0,u1,_,u3⟩:=uAtQ (fp x) s u ns un hn us au hg ee dd ld
   exact ⟨u0,u1,u3⟩
 ·let w:=A^8*detector s u/(g s u)^2
  have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
  refine ⟨.e,w,wn,(fun h=>by cases h),?_,(fun _ h=>by cases h),?_⟩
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
  obtain ⟨_,u1,u2,u3⟩:=uAtN (fp x) s u un hn us au hg ee
  exact ⟨u1,u2,u3,fun hb => (uAVi (fp x) s u un hn us au hg ee hb).1,
   fun hb => (uAVi (fp x) s u un hn us au hg ee hb).2⟩
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable [CharP F 2] [PerfectRing F 2]
theorem uCZx (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(J.rootMultiplicity x:ℤ)=1 → (e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch) (w:E),w≠0∧(k=.d → ∃ y:Coeff E, f=(φ J/φ e)*g y (φ J/φ e) ∧ detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   H*spatialDegree w≤Price k Z Y ∧
   (∀ x:F,k=.d → (ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)∧(1≤(e.rootMultiplicity x:ℤ) → 0≤ord x w):=by
 obtain ⟨d,N⟩:=us7 F
 have hd:(nativeDerivative F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[ufU,derivative_X,map_one]
 have heq:d.d1 f=rationalDerivative f :=
  N.d1_eq ukv (nativeDerivative F) hd f
 have hx:∀ P:F[X],P≠0 → φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ) :=
  ord_algebraMap x a
 obtain ⟨k,w,wn,rich,deg,div72,localBounds⟩:=N.uBaB ukv
  (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
  (fun x => by rw[ep,ep]; exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
 refine ⟨k,w,wn,rich,?_,?_,?_⟩
 ·change -(H * -spatialDegree w)≤_ at deg
  simpa only [mul_neg,neg_neg] using deg
 ·intro x h
  have dx:=div72 x h
  rw[ep,ep] at dx
  exact dx
 ·intro x
  have L:=localBounds x
  rw[ep,heq,ep] at L
  exact L
end
end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial Trial
noncomputable section
set_option maxHeartbeats 1600000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem uCTY (p:Place E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (place:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (hg:g s (φ J/φ e)≠0) (cop:p.ord (φ J)=1 → p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f) :
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (m=0 → p.ord (φ e)=0 → p.ord f= -2 → p.lb (psiV s u A) (-4)) ∧
  ((∃ y:Coeff E, f=u*g y u ∧ detector y u=0 ∧ determinant y u≠0) →
   m=1 → p.ord f=3 → p.lb (psiV s u A) (-3)):=by
 dsimp only
 have un:=div_ne_zero hJ he
 have uf:φ J/φ e/g s (φ J/φ e)=f:=by rw[hf];exact div_div_cancel₀ un
 refine And.intro ?_ ?_
 ·intro h0 ez hf0
  classical
  have xn:φ (X-C x)≠0 :=
   (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt:p.ord (φ (X-C x))=1:=by
   rw[place,rootMultiplicity_X_sub_C]; simp
  have regular (a:F[X]):0≤p.ord (φ a):=by rw[place]; exact Int.natCast_nonneg _
  have den:p.lb (φ e) 0:=Or.inr (regular _)
  have jd:=p.umY d (N.ulb src x) xn xt (φ J) (Or.inr (regular _))
  have ed:=p.umY d (N.ulb src x) xn xt (φ e) den
  have base:p.lb (φ J) 0:=Or.inr (regular _)
  have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
    p.lb (φ e*x+φ J*y) 0:=((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩:=p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
   (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have ua:=p.div hJ he
  have hu:p.ord (φ J/φ e)=0:=by omega
  have vv:p.ord (g s (φ J/φ e))=2:=by rw[hf,p.div un fn,hu,hf0];decide
  obtain ⟨b1,b2,b3,b4⟩:=p.umY d (N.ulb src x) xn xt
   (g s (φ J/φ e)) (Or.inr (by omega))
  have av:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) 0:=q jd.1 ed.1
  obtain ⟨t1,t2,t3,t4⟩:=jet_lowers s _ d (φ J) (φ e) p (mul_div_cancel₀ _ he)
   hg av b c r den b1 b2 b3 b4 (j₁:= -2) (j₂:= -2) (j₃:= -2) (j₄:= -2) (by omega)
  rw[← N.Wronskian]
  exact (u2W s _ _ p un hg av (av.div un) (b:= -2) (w:= -4)
   (.inr (by rw[uf,hf0])) t1 t2 t3 t4 (by omega)).1
 ·rintro ⟨y,eq,det,nn⟩ h1 hf3
  obtain ⟨av,us,_⟩:=(N.uye p src x place s J e hJ he ha hg).2.2.2.2.2.2 h1 (cop h1)
  have hy:g y (φ J/φ e)≠0:=by intro h;apply fn;rw[eq,h,mul_zero]
  have inv:g s (φ J/φ e)*g y (φ J/φ e)=1:=by rw[hf,eq];field_simp
  have go:p.ord (g y (φ J/φ e))=2:=by rw[eq,p.mul un hy,us] at hf3;omega
  exact uDMI p s y _ d du un us hg hy inv go ns det nn _ (Or.inr av.ge)
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
end
end
section
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower


section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
/- At level sixteen keep a second valuation inequality before discarding the motion. -/
def uAF4 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤600496274*(nLow-nOne)+300248277*nOne-281846351*nThree+100000200*(degK/2)+132931248*degU-232930848*degY-48721459*(524288+zDen-degR)+31234555*(zDen+degY/4)+160425736*degY-89588448*(524288+zDen)+16708008*zDen+9382748*(-16)+1735250*(6*(4*zDen+degY)+2*max 0 (8*zDen+2*degK-4*degU-4*degR))
def uA2y (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (31000≤degY ∧ 0≤264288188*(nLow-nOne)+233669929*nOne-220202540*nThree+100000200*(degK/2)+81986003*degU-181985603*degY-26772174*(524288+zDen-degR)+24906545*(zDen+degY/4)+50*degY-75309354*(524288+zDen)+13036010*zDen+7302174*(-16)+4503587*(2*zDen+degY/4)+2172663*(8*zDen+5*degY/2)) ∨
 (degY≤11215 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*degY-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2)) ∨
 (11215≤degY ∧ degY≤31000 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*((2097152+133*degY)/320)-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2))
def u7e (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop:=
 0≤560588055*(nLow-nOne)+280249196*nOne-263977135*nThree+100000200*(degK/2)+118268338*degU-218267938*degY-71822490*(524288+zDen-degR)+5514864*a65+17966444*(zDen+degY/4)+160792812*degY-57733685*(524288+zDen)+15812170*zDen+5450237*(-16)+3166738*(2*zDen+degY/4)+4405429*(4*zDen+5*degY/2+max 0 (8*zDen+2*degK-4*degU-4*degR))
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow)
   (credit65:uAF4 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow)
   (credit65:uAF4 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:uA2y degR zDen degK degU degY nLow nOne nThree):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m1 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m0 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow)
   (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow)
   (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow)
   (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow)
   (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
inductive DirectCaps67 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:uA2y degR zDen degK degU degY nLow nOne nThree):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def uhg (x:ℕ → ℚ):Prop:=((x 4)≥(0:ℚ))
def uhV (x:ℕ → ℚ):Prop:=((x 5)≥(0:ℚ))
def uhZ (x:ℕ → ℚ):Prop:=((x 6)≥(0:ℚ))
def uBSP (x:ℕ → ℚ):Prop:=((x 7)≥(0:ℚ))
def uBSS (x:ℕ → ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))≤(75001:ℚ))
def uBST (x:ℕ → ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def uBSU (x:ℕ → ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def uBSV (x:ℕ → ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def uhN (x:ℕ → ℚ):Prop:=((x 12)≥(0:ℚ))
def uhl (x:ℕ → ℚ):Prop:=((x 8)≤(x 1))
def uhW (x:ℕ → ℚ):Prop:=(((x 9)+(2:ℚ))≤(x 1))
def uhP (x:ℕ → ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))≤((2:ℚ)*(x 1)))
def uhX (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))≤((2:ℚ)*(x 1)))
def uhh (x:ℕ → ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def uhY (x:ℕ → ℚ):Prop:=((x 19)≤(x 18))
def uhi (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))≤((x 8)+(x 9)))
def uhj (x:ℕ → ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def uhk (x:ℕ → ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))≤((9:ℚ)*(x 1)))
def uBSO (x:ℕ → ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))≤(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def uAoe (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def uAof (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def uBSQ (x:ℕ → ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))≤(0:ℚ))
def uBSR (x:ℕ → ℚ):Prop:=((x 16)≥(0:ℚ))
structure NativeRows (x:ℕ → ℚ):Prop where
 row0:uhg x
 row1:uhV x
 row2:uhZ x
 row3:uBSP x
 row4:uBSS x
 row5:uBST x
 row6:uBSU x
 row7:uBSV x
 row8:uhN x
 row9:uhl x
 row10:uhW x
 row11:uhP x
 row12:uhX x
 row13:uhh x
 row14:uhY x
 row15:uhi x
 row16:uhj x
 row17:uhk x
 row18:uBSO x
 row30:uBSQ x
 row31:uBSR x
def FirstPlaneUpper (x:ℕ → ℚ):Prop:=uAoe x∨uAof x
def ut8 (x:ℕ→ℚ):=x 11≤ x 13+x 1-4
def umR (x:ℕ→ℚ):=x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x:ℕ→ℚ):=ut8 x∨umR x
def uAY9 (x:ℕ→ℚ):Prop:=x 11≤ x 10
def utU (x:ℕ→ℚ):Prop:=x 11≤2*x 8+4*x 14
def PolarUpper (x:ℕ→ℚ):Prop:=uAY9 x∨utU x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 1800000
def leadingObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def directObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def uhL (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def terminalPrices (x:ℕ → ℚ) (z:ℚ):Prop :=
 296879≤directObjective x z∨299277≤leadingObjective x z∨291484≤uhL x z
def qDegree (x:ℕ → ℚ):ℚ:=524288+(x 18-x 19)/2
def uDegree (x:ℕ → ℚ):ℚ:=x 17+x 15-x 19
def yDegree (x:ℕ → ℚ):ℚ:=x 15-2*x 19
def sRow (x:ℕ → ℚ):Prop :=
 4*x 6-2*x 5-3*x 4≤x 10+x 14-qDegree x
def ufj (x:ℕ → ℚ):Prop :=
 4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
  260*(x 4+x 5)+260*x 6)+127*yDegree x≤0
def url (x:ℕ → ℚ):Prop :=
 qDegree x+2*yDegree x≤x 10/2+uDegree x+x 14+2*x 6+2*(x 4+x 5)
def upy (x:ℕ → ℚ):Prop :=
 80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
  15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5≤0
def uo1 (x:ℕ → ℚ):Prop :=
 40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
  15*yDegree x-72*(x 4+x 5)+120*x 6≤0
def lossE (x:ℕ → ℚ):Prop :=
 44*(524288-x 14)+16*x 18-22*x 19 ≤
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DegreeRows (x:ℕ → ℚ):Prop where
 n0:terminalSmall.uhg x
 n1:terminalSmall.uhV x
 n3:terminalSmall.uhZ x
 p8:terminalSmall.uhN x
 p9:terminalSmall.uhl x
 p10:terminalSmall.uhW x
 p11:terminalSmall.uhP x
 p12:terminalSmall.uhX x
 p13:terminalSmall.uhh x
 p14:terminalSmall.uhY x
 p15:terminalSmall.uhi x
 p16:terminalSmall.uhj x
 p17:terminalSmall.uhk x
 odd:2*x 18+1≤x 15
 first:terminalSmall.FirstPlaneUpper x
 shifted:terminalSmall.ShiftedUpper x
 polar:terminalSmall.PolarUpper x
 s:sRow x
theorem uAAX {x:ℕ → ℚ} (row:DegreeRows x) :
  x 11-x 13-x 1+7/2-x 12/2≤0 ∨
   (terminalSmall.umR x∧terminalSmall.utU x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0):=by
 have p8:=row.p8
 have p11:=row.p11
 have p12:=row.p12
 have p10:=row.p10
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 rcases row.shifted with c | c
 ·unfold terminalSmall.ut8 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.uAY9 at p
   exact Or.inl (by linarith only[c,p,p11])
  ·refine Or.inr ⟨c,p, ?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.uAoe at f
    linarith only[p12,f]
   ·unfold terminalSmall.uAof at f
    linarith only[p10,f]
end ProximityPrize.SubmissionBinaryLower.ucl
section
-- site data common to all G. i = lowAllowance, b = uem.
namespace ugh
open ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Site (i b v K r e w:ℤ):Prop where
 ii:0 ≤ i
 bi:b ≤ i
 bn:0≤b
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 er:(r-e)%2=0
 rn:0 ≤ r
 k : -i≤K
 so:4*v-3*i+b≤2*K-w
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w≤ r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2 ∧
  (G=P∨(2*P≤ G∧2*G≤3*c)))
def gain (side:Bool) (j l:ℕ) (i b v K r e w G L a:ℤ):ℤ :=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ} {j l:ℕ} {side:Bool}
def Depth (l:ℕ) (G L t:ℤ):Prop :=
 (l=1 → -2≤ L∧(L<0 → t%4=2)) ∧
 (2≤ l → 32∣G∧t%4=0∧(0< G → -G≤8*L))
theorem uBB6 (j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero => decide
 | succ j ih =>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1∨(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem upK (j l:ℕ) (G h u d:ℤ)
  (j3:3≤j) (hl:l+3≤j∨(j=3∧l=1))
  (he:h=(2:ℤ)^l) (hg:(2:ℤ)^j∣G) (g8:8≤G)
  (dl : -(u % 2)≤d) (bad:24*(h*d) < -G) :
  (8*(h*d) = -G∧G%3≠0∧(8*(h*u)≤9*G∨11*G≤8*(h*u))) ∨
   (16*(h*d) = -G∧G%3≠0∧(16*(h*u)≤21*G∨23*G≤16*(h*u))) ∨
   (h*d = -2∧(G=8∨G=16∨G=24∨G=32∨G=40)∧(h*u)%4=2):=by
 have hp:0<h:=by rw[he]; positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d = -1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at bad ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain ⟨q,hq⟩:=hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
   <;> ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1∨(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   have lo:1≤(2:ℤ)^k*q:=by
    by_contra! hn
    rw[eq] at g8
    have hh:=mul_nonpos_of_nonneg_of_nonpos (show 0≤8*h by positivity) (show (2:ℤ)^k*q≤0 by omega)
    omega
   have hi:(2:ℤ)^k*q<3:=by
    by_contra! hn
    have hh:=mul_le_mul_of_nonneg_left hn (show 0≤8*h by positivity)
    omega
   omega
  have branches:G=8*h∨G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases branches with gEq|gEq
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,← pow_add]
    exact uBB6 _
   refine Or.inl ⟨by omega,gmod, ?_⟩
   rw[gEq]
   have hu:u≤9∨11≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,← pow_add]
    exact uBB6 _
   refine Or.inr (Or.inl ⟨by omega,gmod, ?_⟩)
   rw[gEq]
   have hu:u≤21∨23≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem uAVj {h t C G a w r i d1 L:ℤ}
  (hp:0<h) (gdiv:2*h∣G) (hc:2*C ≤ r+i)
  (cn:0≤C) (d1n:0≤d1) (an:0≤a) (hw:w-G+h ≤ i)
  (log:h*(t-t%2)≤L)
  (order:min (a+2*G-w-r) (G+d1-C)≤h*t) :
  G-L ≤ r+i:=by
 have loss:=mul_le_mul_of_nonneg_left (show t%2≤1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at loss
 have ht:h*t-h≤L:=by linarith only[log,loss]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin,_⟩ | ⟨hmin,_⟩
 ·rw[hmin] at order
  linarith only[order,ht,hw,an]
 ·rw[hmin] at order
  by_cases ch:h≤C
  ·linarith only[order,ht,hc,d1n,ch]
  ·obtain ⟨k,ke⟩:=gdiv
   have te:2*k≤t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t≤2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke]; ring
    omega
   have te':2*k≤t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left te' hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke]; ring
   linarith only[hh,log,ee,hc,cn]
theorem upM (j l:ℕ) (G h u d z t:ℤ)
  (hl:l+3≤j∨(j=3∧l=1)) (he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G) (zd:(2:ℤ)^j∣z) (ord:h*u=z+t)
  (lo : -(u%2)≤ d):Depth l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3≤ j:=by omega
  have d32:(32:ℤ)∣G :=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he]; exact pow_dvd_pow 2 l2) _
  refine ⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have large:=Int.le_of_dvd gp div
  have dp : -1≤d:=by omega
  have hp:0<h:=by rw[he]; positivity
  linarith only[large,mul_le_mul_of_nonneg_left dp hp.le]
theorem uAR7 {h z u y d:ℤ} (hp:0<h) (zd:2*h∣z)
  (ordEq:h*u=z+y) (log : -(u%2)≤d) :
  -y≤h*d∨y≤h*d:=by
 obtain ⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,← mul_assoc,show h*2=2*h by ring,← ke]; omega
 have hn : -h≤h*d:=by
  have d1 : -1≤d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0≤d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k ≤ -1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,← dy] at hh
   omega
  ·left
   have high:1≤u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,← dy] at hh
   omega
end ugh
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
def uqt (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<290345000000
 ∧ 1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<295132000000
 ∧ (x 20+x 5≤51000 → 7296*(x 20+x 5)+320*x 1≤450000000 → 0≤-76264894-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6 → 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<316450000000) ∧
    (x 20+x 5≤80000 → 0≤831166426-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6 → 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<288880000000)
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6
 cor:url x
 op1:uhL x z<291484
 op2:leadingObjective x z<299277
 op3:directObjective x z<296879
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Plain53 (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<296879
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<299277
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<291484
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem Core48.uii {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z):Plain53 x z:=by
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base;unfold uhL at op1;unfold leadingObjective at op2;unfold directObjective at op3
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10;unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13;unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16;unfold terminalSmall.uhk at p17;unfold sRow qDegree at s;unfold url qDegree uDegree yDegree at cor;refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩;rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p9,p10,p13,p15,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p9,c1,c2,c3];rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p8,p9,p10,p13,p15,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,c1,c2,c3];rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p9,p10,p15,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,c1,c3,c2];rcases disj with cc|⟨c1,c2,c3⟩
 linarith only[p9,p10,p11,p13,p15,p16,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,p17,c1,c3,c2]
structure Density53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  more:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)
structure Residual53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  more:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))
structure Geometric53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  more:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure Weighted53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  more:Density53 x z∨Residual53 x z
structure Exposure53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  more:Weighted53 x z∨Geometric53 x z
end
end
section
structure Tight71 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19000
 den:205200≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)≤342400
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
structure Fits60 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤20400
 den:195350≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤106850+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤145000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+max 0 (max (x 6) (x 23))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
theorem Tight71.relax {x:ℕ→ℚ} {z:ℚ} (p:Tight71 x z) (h:0≤x 6) : Fits60 x z :=
 ⟨p.low,p.high.trans (by norm_num),le_trans (by norm_num) p.den,p.area.trans (by norm_num),p.size,p.gap.trans (by linarith only),p.width.trans_le (by linarith only),p.range.trans (by norm_num),p.spread.trans (by linarith only),
  p.volume.trans (by norm_num),p.variation.trans_le (le_add_of_nonneg_right (le_max_left _ _)),p.close67⟩
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitFits60

section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.ucl
structure StableGuard63 (x:ℕ→ℚ) (z:ℚ):Prop where
 short41b:1000*x 1+1278*(2*x 4+x 5)≤315615000+1210*x 6
 wr72:1000*x 1+1275*(2*x 4+x 5)≤315708000+1200*x 6
 highPeak72:1000*x 1+1240*(2*x 4+x 5)≤316629000+1170*x 6
 short63:1000*x 1+1266*(2*x 4+x 5)≤316002000+1186*x 6
 cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281988000000
 cross13:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<291946000000
 cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<289067000000
 cross18:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<291771000000
 crossCubic:620832000<2388*(x 4+x 5)+2796*z ∨
  1000000*x 1+2221727*x 4+1110712*x 5-1106960*x 6-110208*z<281895000000
 crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<285316000000
 cross22:1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z<290345000000
 crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<284615317267
 crossEven73:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<278682248951
 crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<287511314695
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStableGuard63



section UnitEvenSmall1663
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace ugh
open ProximityPrize.SubmissionBinaryLower
variable {P i b v kd r e w a G c:ℤ}




end ugh
end UnitEvenSmall1663
end
