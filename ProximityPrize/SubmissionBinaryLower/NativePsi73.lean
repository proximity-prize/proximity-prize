import ProximityPrize.SubmissionBinaryLower.JetPsi73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Ra
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma lmA
  (D:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (T:ael E) (S:∀ a:F[X],T.ord (φ a)= -(a.natDegree:ℤ))
  (c:F->ael E)
  (t:∀ (x:F) (a:F[X]),(c x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (O:∀ x:F,(c x).ord (φ J)=1->(c x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0/\(k=.d → ∃ y:agc E,f=(φ J/φ e)*g y (φ J/φ e)/\aze y (φ J/φ e)=0/\determinant y (φ J/φ e)≠0) ∧
   -(H*T.ord w)≤a6f k Z Y ∧
   (∀ x:F,k=.d->((c x).ord w+2*((c x).ord f-(c x).ord (φ J)+(c x).ord (φ e)))%8=0) ∧
   ∀ x:F,Local k ((c x).ord (φ J)) ((c x).ord f) ((c x).ord (f+1))
    ((c x).ord (d.d1 f/f)) ((c x).ord w)/\(1≤(c x).ord (φ e)->0≤(c x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have o:A≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ he
 obtain⟨du,ns⟩:=N.u8P J e he ha
 obtain⟨s,hs⟩:=uBCc D ns f
 change f=u*g s u at hs
 subst f
 have n:g s u≠0:=by intro h;apply fn;rw[h,mul_zero]
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have wa (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have L:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain⟨R,Q⟩:=N.hNC T D S s J e he n P hp wa
 have j (x:F):=N.uye (c x) D x (t x) s J e hJ he o n
 by_cases M:aze s u=0
 ·by_cases I:determinant s u=0
  ·have m (p:ael E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine⟨.z,1,one_ne_zero,(fun h=>by cases h),by rw[m,mul_zero,neg_zero];exact le_refl _,(fun _ h=>by cases h),?_⟩
   intro x
   refine⟨?_,fun _=> le_of_eq (m _).symm⟩
   refine⟨m _,?_⟩
   intro l
   obtain⟨_,W,ds⟩:=(j x).2.2.2.2.2.2 l (O x l)
   have hd:g s u+u*g1 s u≠0:=by
    intro h
    have h1:=d.rules.crl s u
    rw[h,zero_div,mul_zero] at h1
    exact div_ne_zero fd fn h1
   have hl:=d.rules.crl s u
   change d.d1 (u*g s u)/(u*g s u)=_ at hl
   rw[hl]
   exact dyc (c x) s u un du W ds n I hd
  ·let w:=A^4*determinant s u/(g s u)^2
   have q:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 o) I) (pow_ne_zero 2 n)
   refine⟨.d,w,q,(fun _=>⟨s,rfl,M,I⟩),?_,?_,?_⟩
   ·have hd: -(4*P) ≤ T.ord w:=Q.resolve_left q
    change -(H*T.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,L]
   ·intro x _
    classical
    have sq:(c x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0:=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(c x).ord (φ (X-C x))=1:=by rw[t,rootMultiplicity_X_sub_C];simp
     have we:= ((c x).fuf d (N.ulb D x) xt xv o (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.map1,hasseDeriv_one]
     rw[hh,d.ehF (N.u9J D)] at we
     contradiction
    obtain⟨z,r⟩:=dhT s u ns M
    have zn:z≠0:=by intro h;rw[r,h,zero_pow (by decide:8≠0)] at I;contradiction
    have ur:(c x).ord u=(c x).ord (φ J)-(c x).ord (φ e):=(c x).div hJ he
    unfold w
    rw[(c x).mul un n,(c x).div (mul_ne_zero (pow_ne_zero 4 o) I) (pow_ne_zero 2 n),
     (c x).mul (pow_ne_zero 4 o) I,(c x).pow o,(c x).pow n,r,(c x).pow zn]
    omega
   intro x
   obtain⟨_,U,_,B,V,_,G⟩:=j x
   refine⟨?_,fun h=> (B h).2.resolve_left q⟩
   have ld: -3≤(c x).ord w:=U.resolve_left q
   obtain⟨z,r⟩:=dhT s u ns M
   have zn:z≠0:=by intro h;rw[r,h,zero_pow (by decide:8≠0)] at I;contradiction
   have wf:(c x).ord w % 2=0:=by
    unfold w
    rw[(c x).div (mul_ne_zero (pow_ne_zero 4 o) I) (pow_ne_zero 2 n),
     (c x).mul (pow_ne_zero 4 o) I,(c x).pow o,(c x).pow n,r,(c x).pow zn]
    omega
   refine⟨by omega,fun l K=> (V l K).2.resolve_left q,?_⟩
   intro l
   obtain⟨au,W,_⟩:=G l (O x l)
   obtain⟨u0,u1,_,u3⟩:=hIH (c x) s u ns un o W au n M I ld
   exact⟨u0,u1,u3⟩
 ·let w:=A^8*aze s u/(g s u)^2
  have q:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 o) M) (pow_ne_zero 2 n)
  refine⟨.e,w,q,(fun h=>by cases h),?_,(fun _ h=>by cases h),?_⟩
  ·have wd: -(8*P) ≤ T.ord w:=R.resolve_left q
   change -(H*T.ord w)≤16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left wd hh.le,L]
  intro x
  obtain⟨U,_,wb,B,V,wc,G⟩:=j x
  refine⟨?_,fun h=> (B h).1.resolve_left q⟩
  refine⟨U.resolve_left q,fun l=> (wb l).resolve_left q,
   fun l K=> (V l K).1.resolve_left q,fun l K hv=> (wc l K hv).resolve_left q,?_⟩
  intro l
  obtain⟨au,W,_⟩:=G l (O x l)
  obtain⟨_,u1,u2,u3⟩:=hIE (c x) s u un o W au n M
  exact⟨u1,u2,u3,fun K=> (eg2 (c x) s u un o W au n M K).1,
   fun K=> (eg2 (c x) s u un o W au n M K).2⟩
end Ra
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable [CharP F 2] [PerfectRing F 2]
lemma l5r (J e:F[X]) (r:J≠0) (u:e≠0)
  (s:(J*e).derivative≠0)
  (o:∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (q:f≠0) (G:rationalDerivative f≠0)
  (H Z Y:ℤ) (v:0<H) (B:Z=H*(e.natDegree:ℤ)) (A:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0/\(k=.d → ∃ y:agc E,f=(φ J/φ e)*g y (φ J/φ e)/\aze y (φ J/φ e)=0/\determinant y (φ J/φ e)≠0) ∧
   H*jO w≤a6f k Z Y ∧
   (∀ x:F,k=.d->(ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)/\(1≤(e.rootMultiplicity x:ℤ)->0≤ord x w):=by
 obtain⟨d,N⟩:=us7 F
 have t:(bE8 F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[ufU,derivative_X,map_one]
 have m:d.d1 f=rationalDerivative f:=
  N.dLJ ukv (bE8 F) t f
 have p:∀ P:F[X],P≠0 → φ P≠0:=fun P z=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr z
 have C (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have j (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 obtain⟨k,w,D,n,l,c,b⟩:=N.lmA ukv
  (infinity F) C finite j J e (p J r) (p e u) s
  (fun x=> by rw[j,j];exact o x) f q (by rwa [m]) H Z Y v B A cap
 refine⟨k,w,D,n,?_,?_,?_⟩
 ·change -(H * -jO w)≤_ at l
  simpa only[mul_neg,neg_neg] using l
 ·intro x h
  have dx:=c x h
  rw[j,j] at dx
  exact dx
 ·intro x
  have L:=b x
  rw[j,m,j] at L
  exact L
end
end ProximityPrize.SubmissionBinaryLower.Gj

namespace ProximityPrize.SubmissionBinaryLower.Gj
open Polynomial KO
noncomputable section
set_option maxHeartbeats 1600000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Ra
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma l06 (p:ael E)
  (n:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (Q:φ J≠0) (I:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (K:g s (φ J/φ e)≠0) (M:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (W:f≠0) (fp:f+1≠0) (R:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (m=0->p.ord (φ e)=0->p.ord f= -2->p.lb (akQ s u A) (-4)) ∧
  ((∃ y:agc E,f=u*g y u/\aze y u=0/\determinant y u≠0) →
   m=1->p.ord f=3->p.lb (akQ s u A) (-3)):=by
 dsimp only
 have t:=div_ne_zero Q I
 have uf:φ J/φ e/g s (φ J/φ e)=f:=by rw[R];exact div_div_cancel₀ t
 refine And.intro ?_ ?_
 ·intro h0 ez G
  classical
  have U:φ (X-C x)≠0:=
   (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have V:p.ord (φ (X-C x))=1:=by
   rw[k,rootMultiplicity_X_sub_C];simp
  have j (a:F[X]):0≤p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
  have l:p.lb (φ e) 0:=Or.inr (j _)
  have H:=p.umY d (N.ulb n x) U V (φ J) (Or.inr (j _))
  have o:=p.umY d (N.ulb n x) U V (φ e) l
  have D:p.lb (φ J) 0:=Or.inr (j _)
  have q {x y:E} (hx:p.lb x 0) (L:p.lb y 0):
    p.lb (φ e*x+φ J*y) 0:=((l.mul hx).weaken (by decide)).add ((D.mul L).weaken (by decide))
  obtain⟨b,c,r⟩:=p.bmz d l o.1 o.2.1 o.2.2.1 (q H.1 o.1)
   (q H.2.1 o.2.1) (q H.2.2.1 o.2.2.1) (q H.2.2.2 o.2.2.2)
  have ua:=p.div Q I
  have hu:p.ord (φ J/φ e)=0:=by omega
  have vv:p.ord (g s (φ J/φ e))=2:=by rw[R,p.div t W,hu,G];decide
  obtain⟨b1,b2,b3,b4⟩:=p.umY d (N.ulb n x) U V
   (g s (φ J/φ e)) (Or.inr (by omega))
  have B:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) 0:=q H.1 o.1
  obtain⟨t1,t2,t3,t4⟩:=aIA s _ d (φ J) (φ e) p (mul_div_cancel₀ _ I)
   K B b c r l b1 b2 b3 b4 (j₁:= -2) (j₂:= -2) (j₃:= -2) (j₄:= -2) (by omega)
  rw[← N.aCG]
  exact(u2W s _ _ p t K B (B.div t) (b:= -2) (w:= -4)
   (.inr (by rw[uf,G])) t1 t2 t3 t4 (by omega)).1
 ·rintro⟨y,P,O,nn⟩ i S
  obtain⟨B,us,_⟩:=(N.uye p n x k s J e Q I ha K).2.2.2.2.2.2 i (M i)
  have L:g y (φ J/φ e)≠0:=by intro h;apply W;rw[P,h,mul_zero]
  have T:g s (φ J/φ e)*g y (φ J/φ e)=1:=by rw[R,P];field_simp
  have go:p.ord (g y (φ J/φ e))=2:=by rw[P,p.mul t L,us] at S;omega
  exact mnz p s y _ d du t us K L T go ns O nn _ (Or.inr B.ge)
