import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
theorem uBjR (s:Coeff F) (u:F) (ns:∀ z:F,z^2≠u)
 (he:detector s u=0) (hd:determinant s u≠0):
 s.c*s.e=s.a*s.i:=by
 have hm:middle s=0:=uA82 ns ((uAS6 s u).symm.trans he)
 rw[uAS6,hm,zero_pow (by decide:8≠0),mul_zero,add_zero] at he
 have pr {x y:F} (h:x^8+u^4*y^8=0):x=0/\y=0:=by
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
  exact ⟨by by_contra hn;exact pow_ne_zero 2 hn k,yy⟩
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
 p.lb (g1 y u/g y u) 0/\p.lb (g2 y u/g y u) (-2)/\
 p.lb (g3 y u/g y u+g1 y u/g y u/u^2) 0/\
 p.lb (g2 y u/g y u+1/u^2) 1/\p.lb (g4 y u/g y u) (-1):=by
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
   have hi:¬ 1<=p.ord (y.c^8):=fun h=>ca (.inr h)
   omega
  have eq:y.e^8=y.a^8*y.i^8/y.c^8:=by
   rw[eq_div_iff cn,mul_comm,<-mul_pow,cross,mul_pow]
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
  exact ((((b0'.weaken (show 5<=(8:ℤ) by decide)).add (h1.mul b1)).div hy).div (pow_ne_zero 2 hu)).weaken (by omega)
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
 <;>ring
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
local notation "E" =>FractionRing F[X]
local notation "φ" =>algebraMap F[X] E
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem uBaB
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (ip:Place E) (infty:∀ a:F[X],ip.ord (φ a) = -(a.natDegree:ℤ))
  (fp:F->Place E)
  (place:∀ (x:F) (a:F[X]),(fp x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(fp x).ord (φ J)=1->(fp x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0<=Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0/\(k=.d->∃ y:Coeff E,f=(φ J/φ e)*g y (φ J/φ e)/\detector y (φ J/φ e)=0/\determinant y (φ J/φ e)≠0)/\
   -(H*ip.ord w)<=Price k Z Y/\
   (∀ x:F,k=.d->((fp x).ord w+2*((fp x).ord f-(fp x).ord (φ J)+(fp x).ord (φ e)))%8=0)/\
   ∀ x:F,Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
    ((fp x).ord (d.d1 f/f)) ((fp x).ord w)/\(1<=(fp x).ord (φ e)->0<=(fp x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ he
 obtain ⟨du,ns⟩:=N.u8P J e he ha
 obtain ⟨s,hs⟩:=uBCc src ns f
 change f=u*g s u at hs
 subst f
 have hg:g s u≠0:=by intro h;apply fn;rw[h,mul_zero]
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨highE,highD⟩:=N.uAzY ip src infty s J e he hg P hp cap'
 have localcap (x:F):=N.uye (fp x) src x (place x) s J e hJ he hn hg
 by_cases ee:detector s u=0
 ·by_cases dd:determinant s u=0
  ·have hperm (p:Place E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine ⟨.z,1,one_ne_zero,(fun h=>by cases h),by rw[hperm,mul_zero,neg_zero];exact le_refl _,(fun _ h=>by cases h),?_⟩
   intro x
   refine ⟨?_,fun _ =>le_of_eq (hperm _).symm⟩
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
   ·have hd: -(4*P) <= ip.ord w:=highD.resolve_left wn
    change -(H*ip.ord w)<=8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,cost]
   ·intro x _
    classical
    have sq:(fp x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0:=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(fp x).ord (φ (X-C x))=1:=by rw[place,rootMultiplicity_X_sub_C];simp
     have nz':=((fp x).uAjA d (N.ulb src x) xt xv hn (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.map1,hasseDeriv_one]
     rw[hh,d.uAWw (N.u9J src)] at nz'
     contradiction
    obtain ⟨z,hz'⟩:=uAEi s u ns ee
    have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at dd;contradiction
    have ur:(fp x).ord u=(fp x).ord (φ J)-(fp x).ord (φ e):=(fp x).div hJ he
    unfold w
    rw[(fp x).mul un hg,(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   intro x
   obtain ⟨_,low,_,pole,reg,_,unit⟩:=localcap x
   refine ⟨?_,fun h =>(pole h).2.resolve_left wn⟩
   have ld: -3<=(fp x).ord w:=low.resolve_left wn
   obtain ⟨z,hz'⟩:=uAEi s u ns ee
   have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at dd;contradiction
   have even:(fp x).ord w % 2=0:=by
    unfold w
    rw[(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   refine ⟨by omega,fun hm hb =>(reg hm hb).2.resolve_left wn,?_⟩
   intro hm
   obtain ⟨au,us,_⟩:=unit hm (cop x hm)
   obtain ⟨u0,u1,_,u3⟩:=uAtQ (fp x) s u ns un hn us au hg ee dd ld
   exact ⟨u0,u1,u3⟩
 ·let w:=A^8*detector s u/(g s u)^2
  have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
  refine ⟨.e,w,wn,(fun h=>by cases h),?_,(fun _ h=>by cases h),?_⟩
  ·have he': -(8*P) <= ip.ord w:=highE.resolve_left wn
   change -(H*ip.ord w)<=16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left he' hh.le,cost]
  intro x
  obtain ⟨low,_,mult,pole,reg,reg2,unit⟩:=localcap x
  refine ⟨?_,fun h =>(pole h).1.resolve_left wn⟩
  refine ⟨low.resolve_left wn,fun hm =>(mult hm).resolve_left wn,
   fun hm hb =>(reg hm hb).1.resolve_left wn,fun hm hb hv =>(reg2 hm hb hv).resolve_left wn,?_⟩
  intro hm
  obtain ⟨au,us,_⟩:=unit hm (cop x hm)
  obtain ⟨_,u1,u2,u3⟩:=uAtN (fp x) s u un hn us au hg ee
  exact ⟨u1,u2,u3,fun hb =>(uAVi (fp x) s u un hn us au hg ee hb).1,
   fun hb =>(uAVi (fp x) s u un hn us au hg ee hb).2⟩
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" =>FractionRing F[X]
local notation "φ" =>algebraMap F[X] E
variable [CharP F 2] [PerfectRing F 2]
theorem uCZx (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0<=Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0/\(k=.d->∃ y:Coeff E,f=(φ J/φ e)*g y (φ J/φ e)/\detector y (φ J/φ e)=0/\determinant y (φ J/φ e)≠0)/\
   H*spatialDegree w<=Price k Z Y/\
   (∀ x:F,k=.d->(ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0)/\
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x w):=by
 obtain ⟨d,N⟩:=us7 F
 have hd:(nativeDerivative F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[ufU,derivative_X,map_one]
 have heq:d.d1 f=rationalDerivative f:=
  N.d1_eq ukv (nativeDerivative F) hd f
 have hx:∀ P:F[X],P≠0->φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 obtain ⟨k,w,wn,rich,deg,div72,localBounds⟩:=N.uBaB ukv
  (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
  (fun x =>by rw[ep,ep];exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
 refine ⟨k,w,wn,rich,?_,?_,?_⟩
 ·change -(H * -spatialDegree w)<=_ at deg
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
local notation "E" =>FractionRing F[X]
local notation "φ" =>algebraMap F[X] E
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
  (hg:g s (φ J/φ e)≠0) (cop:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (m=0->p.ord (φ e)=0->p.ord f= -2->p.lb (psiV s u A) (-4))/\
  ((∃ y:Coeff E,f=u*g y u/\detector y u=0/\determinant y u≠0)->
   m=1->p.ord f=3->p.lb (psiV s u A) (-3)):=by
 dsimp only
 have un:=div_ne_zero hJ he
 have uf:φ J/φ e/g s (φ J/φ e)=f:=by rw[hf];exact div_div_cancel₀ un
 refine And.intro ?_ ?_
 ·intro h0 ez hf0
  classical
  have xn:φ (X-C x)≠0:=
   (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt:p.ord (φ (X-C x))=1:=by
   rw[place,rootMultiplicity_X_sub_C];simp
  have regular (a:F[X]):0<=p.ord (φ a):=by rw[place];exact Int.natCast_nonneg _
  have den:p.lb (φ e) 0:=Or.inr (regular _)
  have jd:=p.umY d (N.ulb src x) xn xt (φ J) (Or.inr (regular _))
  have ed:=p.umY d (N.ulb src x) xn xt (φ e) den
  have base:p.lb (φ J) 0:=Or.inr (regular _)
  have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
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
  rw[<- N.Wronskian]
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
