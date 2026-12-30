import ProximityPrize.SubmissionBinaryLower.JetPsi73
set_option Elab.async false
set_option linter.all false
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
lemma uBaB
  (r:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(q:Place E)(af:∀ a:F[X],q.ord (φ a) = -(a.natDegree:ℤ))(c:F → Place E)(ad:∀ (x:F)(a:F[X]),(c x).ord (φ a)=(a.rootMultiplicity x:ℤ))(J e:F[X])(hJ:φ J≠0)(t:φ e≠0)(ha:(J*e).derivative≠0)(ac:∀ x:F,(c x).ord (φ J)=1 → (c x).ord (φ e)=0)(f:E)(fn:f≠0)(fd:d.d1 f≠0)(H Z Y:ℤ)(hh:0<H)(hz:Z=H*(e.natDegree:ℤ))(hy:0≤Y)(cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch)(w:E),w≠0 ∧ (k=.d → ∃ y:Coeff E,f=(φ J/φ e)*g y (φ J/φ e) ∧ detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   -(H*q.ord w)≤Price k Z Y ∧
   (∀ x:F,k=.d → ((c x).ord w+2*((c x).ord f-(c x).ord (φ J)+(c x).ord (φ e)))%8=0) ∧
   ∀ x:F,Local k ((c x).ord (φ J)) ((c x).ord f) ((c x).ord (f+1))
    ((c x).ord (d.d1 f/f)) ((c x).ord w)∧(1≤(c x).ord (φ e) → 0≤(c x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have m:A≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ t
 obtain ⟨du,ns⟩:=N.u8P J e t ha
 obtain ⟨s,hs⟩:=uBCc r ns f
 change f=u*g s u at hs
 subst f
 have l:g s u≠0:=by intro h;apply fn;rw[h,mul_zero]
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have ag (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have ae:P*(4*H)≤8*Z+Y :=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨highE,highD⟩:=N.uAzY q r af s J e t l P hp ag
 have aa (x:F):=N.uye (c x) r x (ad x) s J e hJ t m l
 by_cases ee:detector s u=0
 ·by_cases o:determinant s u=0
  ·have ab (p:Place E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine ⟨.z,1,one_ne_zero,(fun h=>by cases h),by rw[ab,mul_zero,neg_zero];exact le_refl _,(fun _ h=>by cases h),?_⟩
   intro x
   refine ⟨?_,fun _=>le_of_eq (ab _).symm⟩
   refine ⟨ab _,?_⟩
   intro j
   obtain ⟨_,us,ds⟩:=(aa x).2.2.2.2.2.2 j (ac x j)
   have hd:g s u+u*g1 s u≠0:=by
    intro h
    have h1:=d.rules.normalized_log s u
    rw[h,zero_div,mul_zero] at h1
    exact div_ne_zero fd fn h1
   have hl:=d.rules.normalized_log s u
   change d.d1 (u*g s u)/(u*g s u)=_ at hl
   rw[hl]
   exact zero_local (c x) s u un du us ds l o hd
  ·let w:=A^4*determinant s u/(g s u)^2
   have n:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 m) o) (pow_ne_zero 2 l)
   refine ⟨.d,w,n,(fun _=>⟨s,rfl,ee,o⟩),?_,?_,?_⟩
   ·have hd : -(4*P) ≤ q.ord w:=highD.resolve_left n
    change -(H*q.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,ae]
   ·intro x _
    classical
    have sq:(c x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0 :=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(c x).ord (φ (X-C x))=1:=by rw[ad,rootMultiplicity_X_sub_C];simp
     have ai:=((c x).uAjA d (N.ulb r x) xt xv m (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.map1,hasseDeriv_one]
     rw[hh,d.uAWw (N.u9J r)] at ai
     contradiction
    obtain ⟨z,hz'⟩:=uAEi s u ns ee
    have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at o;contradiction
    have ur:(c x).ord u=(c x).ord (φ J)-(c x).ord (φ e):=(c x).div hJ t
    unfold w
    rw[(c x).mul un l,(c x).div (mul_ne_zero (pow_ne_zero 4 m) o) (pow_ne_zero 2 l),
     (c x).mul (pow_ne_zero 4 m) o,(c x).pow m,(c x).pow l,hz',(c x).pow zn]
    omega
   intro x
   obtain ⟨_,low,_,pole,reg,_,unit⟩:=aa x
   refine ⟨?_,fun h=>(pole h).2.resolve_left n⟩
   have ld : -3≤(c x).ord w:=low.resolve_left n
   obtain ⟨z,hz'⟩:=uAEi s u ns ee
   have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at o;contradiction
   have aj:(c x).ord w % 2=0:=by
    unfold w
    rw[(c x).div (mul_ne_zero (pow_ne_zero 4 m) o) (pow_ne_zero 2 l),
     (c x).mul (pow_ne_zero 4 m) o,(c x).pow m,(c x).pow l,hz',(c x).pow zn]
    omega
   refine ⟨by omega,fun j hb=>(reg j hb).2.resolve_left n,?_⟩
   intro j
   obtain ⟨au,us,_⟩:=unit j (ac x j)
   obtain ⟨u0,u1,_,u3⟩:=uAtQ (c x) s u ns un m us au l ee o ld
   exact ⟨u0,u1,u3⟩
 ·let w:=A^8*detector s u/(g s u)^2
  have n:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 m) ee) (pow_ne_zero 2 l)
  refine ⟨.e,w,n,(fun h=>by cases h),?_,(fun _ h=>by cases h),?_⟩
  ·have ah : -(8*P) ≤ q.ord w:=highE.resolve_left n
   change -(H*q.ord w)≤16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left ah hh.le,ae]
  intro x
  obtain ⟨low,_,mult,pole,reg,reg2,unit⟩:=aa x
  refine ⟨?_,fun h=>(pole h).1.resolve_left n⟩
  refine ⟨low.resolve_left n,fun j=>(mult j).resolve_left n,
   fun j hb=>(reg j hb).1.resolve_left n,fun j hb hv=>(reg2 j hb hv).resolve_left n,?_⟩
  intro j
  obtain ⟨au,us,_⟩:=unit j (ac x j)
  obtain ⟨_,u1,u2,u3⟩:=uAtN (c x) s u un m us au l ee
  exact ⟨u1,u2,u3,fun hb=>(uAVi (c x) s u un m us au l ee hb).1,
   fun hb=>(uAVi (c x) s u un m us au l ee hb).2⟩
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
lemma uCZx (J e:F[X])(n:J≠0)(q:e≠0)(o:(J*e).derivative≠0)(l:∀ x:F,(J.rootMultiplicity x:ℤ)=1 → (e.rootMultiplicity x:ℤ)=0)(f:E)(m:f≠0)(v:rationalDerivative f≠0)(H Z Y:ℤ)(r:0<H)(t:Z=H*(e.natDegree:ℤ))(s:0≤Y)(cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y) :
  ∃ (k:Branch)(w:E),w≠0∧(k=.d → ∃ y:Coeff E,f=(φ J/φ e)*g y (φ J/φ e) ∧ detector y (φ J/φ e)=0 ∧ determinant y (φ J/φ e)≠0) ∧
   H*spatialDegree w≤Price k Z Y ∧
   (∀ x:F,k=.d → (ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)∧(1≤(e.rootMultiplicity x:ℤ) → 0≤ord x w):=by
 obtain ⟨d,N⟩:=us7 F
 have p:(nativeDerivative F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[ufU,derivative_X,map_one]
 have c:d.d1 f=rationalDerivative f :=
  N.d1_eq ukv (nativeDerivative F) p f
 have j:∀ P:F[X],P≠0 → φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have b (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ) :=
  ord_algebraMap x a
 obtain ⟨k,w,wn,rich,deg,div72,localBounds⟩:=N.uBaB ukv
  (infinity F) ip finite b J e (j J n) (j e q) o
  (fun x=>by rw[b,b];exact l x) f m (by rwa [c]) H Z Y r t s cap
 refine ⟨k,w,wn,rich,?_,?_,?_⟩
 ·change -(H * -spatialDegree w)≤_ at deg
  simpa only [mul_neg,neg_neg] using deg
 ·intro x h
  have dx:=div72 x h
  rw[b,b] at dx
  exact dx
 ·intro x
  have L:=localBounds x
  rw[b,c,b] at L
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
lemma uCTY (p:Place E)(l:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(aa:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(hJ:φ J≠0)(n:φ e≠0)(ha:φ ((J*e).derivative)≠0)(du:d.d1 (φ J/φ e)≠0)(ns:∀ z:E,z^2≠φ J/φ e)(o:g s (φ J/φ e)≠0)(ab:p.ord (φ J)=1 → p.ord (φ e)=0)(f:E)(fn:f≠0)(fp:f+1≠0)(hf:g s (φ J/φ e)=φ J/φ e/f) :
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (m=0 → p.ord (φ e)=0 → p.ord f= -2 → p.lb (psiV s u A) (-4)) ∧
  ((∃ y:Coeff E,f=u*g y u ∧ detector y u=0 ∧ determinant y u≠0) →
   m=1 → p.ord f=3 → p.lb (psiV s u A) (-3)):=by
 dsimp only
 have un:=div_ne_zero hJ n
 have uf:φ J/φ e/g s (φ J/φ e)=f:=by rw[hf];exact div_div_cancel₀ un
 refine And.intro ?_ ?_
 ·intro h0 ez hf0
  classical
  have xn:φ (X-C x)≠0 :=
   (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt:p.ord (φ (X-C x))=1:=by
   rw[aa,rootMultiplicity_X_sub_C];simp
  have t (a:F[X]):0≤p.ord (φ a):=by rw[aa];exact Int.natCast_nonneg _
  have k:p.lb (φ e) 0:=Or.inr (t _)
  have j:=p.umY d (N.ulb l x) xn xt (φ J) (Or.inr (t _))
  have i:=p.umY d (N.ulb l x) xn xt (φ e) k
  have base:p.lb (φ J) 0:=Or.inr (t _)
  have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
    p.lb (φ e*x+φ J*y) 0:=((k.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩:=p.coeff_lb d k i.1 i.2.1 i.2.2.1 (q j.1 i.1)
   (q j.2.1 i.2.1) (q j.2.2.1 i.2.2.1) (q j.2.2.2 i.2.2.2)
  have ua:=p.div hJ n
  have hu:p.ord (φ J/φ e)=0:=by omega
  have vv:p.ord (g s (φ J/φ e))=2:=by rw[hf,p.div un fn,hu,hf0];decide
  obtain ⟨b1,b2,b3,b4⟩:=p.umY d (N.ulb l x) xn xt
   (g s (φ J/φ e)) (Or.inr (by omega))
  have av:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) 0:=q j.1 i.1
  obtain ⟨t1,t2,t3,t4⟩:=jet_lowers s _ d (φ J) (φ e) p (mul_div_cancel₀ _ n)
   o av b c r k b1 b2 b3 b4 (j₁:=-2) (j₂:=-2) (j₃:=-2) (j₄:=-2) (by omega)
  rw[← N.Wronskian]
  exact (u2W s _ _ p un o av (av.div un) (b:=-2) (w:=-4)
   (.inr (by rw[uf,hf0])) t1 t2 t3 t4 (by omega)).1
 ·rintro ⟨y,eq,det,nn⟩ h1 hf3
  obtain ⟨av,us,_⟩:=(N.uye p l x aa s J e hJ n ha o).2.2.2.2.2.2 h1 (ab h1)
  have hy:g y (φ J/φ e)≠0:=by intro h;apply fn;rw[eq,h,mul_zero]
  have ac:g s (φ J/φ e)*g y (φ J/φ e)=1:=by rw[hf,eq];field_simp
  have go:p.ord (g y (φ J/φ e))=2:=by rw[eq,p.mul un hy,us] at hf3;omega
  exact uDMI p s y _ d du un us o hy ac go ns det nn _ (Or.inr av.ge)
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
