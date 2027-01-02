import ProximityPrize.SubmissionBinaryLower.JetComplete
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Gj
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def finite (x:F):ael E where
 ord:=ubQ.ord x
 mul:=fun hx hy=> sC x hx hy
 pow:=fun hx n=> tI x hx n
 div:=fun hx hy=> Xq x hx hy
 add:=fun hx hy hs=> ulG x hx hy hs
 lt:=fun hx hy h=> uiJ x hx hy h
def infinity (F:Type*) [Field F]:ael (FractionRing F[X]) where
 ord:=fun x=> -jO x
 mul:=fun hx hy=> by rw[EU hx hy];ring
 pow:=fun hx n=> by rw[El hx n];ring
 div:=fun hx hy=> by rw[ufz hx hy];ring
 add:=fun _ _ hs=> by
  have:=ukm hs
  omega
 lt:=by
  intro x y hx hy h
  obtain⟨hn,he⟩:=usV hy hx (by omega)
  rw[add_comm]
  exact⟨hn,congrArg Neg.neg he⟩
variable [CharP F 2] [PerfectRing F 2]
def bE8 (F:Type*) [Field F] [CharP F 2] [PerfectRing F 2]:
  biN (FractionRing F[X]) where
 dx:=rationalDerivative
 add:=ufR
 mul:=TA
 sq:=uhJ
 div:=uv7
lemma Local.forget {k:Branch} {m b ν L V:ℤ}
  (h:Local k m b ν L V):Local k m b 0 L V:=by
 cases k<;>simp only[Local] at h ⊢
 ·exact⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun p=>
   ⟨(h.2.2.2.2 p).1,(h.2.2.2.2 p).2.1,(h.2.2.2.2 p).2.2.1,
    fun _ h=> by omega,fun _ h=> by omega⟩⟩
 ·exact h
 ·exact h
end
end
section
inductive KO where
 | psi
 | aux
 | skip
def KO.Local (d:KO) (m b ν T:ℤ):Prop:=
 match d with
 | .psi=> min 0 b-6≤T/\(2 ≤ m->min 0 b-2≤T) ∧
   (m=0->(b=0->0≤T)/\(b= -1 → -2≤T)/\(b=1 → -3≤T)) ∧
   (m=1->(b=3 → -4≤T)/\(b=4 → -2≤T)/\(b=5->0≤T)/\(b=6 → -3≤T) ∧
    (b=0->(1≤ν → -4≤T)/\(2≤ν->0≤T)/\(4≤ν->6≤T)))
 | .aux=> -4≤T/\(2 ≤ m → -2≤T) ∧
   (m=0->(b=0->0≤T)/\(b= -1 → -2≤T)/\(b=1 → -2≤T)) ∧
   (m=1->(b=3->2≤T)/\(b=4->4≤T)/\(b=5 → -2≤T)/\(b=0->(1≤ν->0≤T)/\(4≤ν->12≤T)))
 | .skip=> T=0/\(m=1->b≠6)
lemma KO.Local.forget {k:KO} {m b ν T:ℤ}
  (h:KO.Local k m b ν T):KO.Local k m b 0 T:=by
 cases k<;>simp only[KO.Local] at h ⊢
 ·exact⟨h.1,h.2.1,h.2.2.1,fun p=> ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
   (h.2.2.2 p).2.2.1,(h.2.2.2 p).2.2.2.1,fun _=> by omega⟩⟩
 ·exact⟨h.1,h.2.1,h.2.2.1,fun p=> ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
   (h.2.2.2 p).2.2.1,fun _=> by omega⟩⟩
 ·exact h
end
end ProximityPrize.SubmissionBinaryLower.Gj
end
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
lemma idh
  (B:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (S:ael E) (R:∀ a:F[X],S.ord (φ a)= -(a.natDegree:ℤ))
  (c:F->ael E)
  (t:∀ (x:F) (a:F[X]),(c x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (L:∀ x:F,(c x).ord (φ J)=1->(c x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0 ∧ -(H*S.ord w)≤a6f k Z Y ∧
   (∀ x:F,k=.d->((c x).ord w+2*((c x).ord f-(c x).ord (φ J)+(c x).ord (φ e)))%8=0) ∧
   ∀ x:F,Local k ((c x).ord (φ J)) ((c x).ord f) ((c x).ord (f+1))
    ((c x).ord (d.d1 f/f)) ((c x).ord w)/\(1≤(c x).ord (φ e)->0≤(c x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have o:A≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have W:u≠0:=div_ne_zero hJ he
 obtain⟨du,ns⟩:=N.u8P J e he ha
 obtain⟨s,hs⟩:=uBCc B ns f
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
 have K:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain⟨Q,O⟩:=N.hNC S B R s J e he n P hp wa
 have j (x:F):=N.uye (c x) B x (t x) s J e hJ he o n
 by_cases M:aze s u=0
 ·by_cases G:determinant s u=0
  ·have m (p:ael E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine⟨.z,1,one_ne_zero,by rw[m,mul_zero,neg_zero];exact le_refl _,(fun _ h=>by cases h),?_⟩
   intro x
   refine⟨?_,fun _=> le_of_eq (m _).symm⟩
   refine⟨m _,?_⟩
   intro l
   obtain⟨_,V,ds⟩:=(j x).2.2.2.2.2.2 l (L x l)
   have hd:g s u+u*g1 s u≠0:=by
    intro h
    have h1:=d.rules.crl s u
    rw[h,zero_div,mul_zero] at h1
    exact div_ne_zero fd fn h1
   have hl:=d.rules.crl s u
   change d.d1 (u*g s u)/(u*g s u)=_ at hl
   rw[hl]
   exact dyc (c x) s u W du V ds n G hd
  ·let w:=A^4*determinant s u/(g s u)^2
   have q:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 o) G) (pow_ne_zero 2 n)
   refine⟨.d,w,q,?_,?_,?_⟩
   ·have hd: -(4*P) ≤ S.ord w:=O.resolve_left q
    change -(H*S.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,K]
   ·intro x _
    classical
    have sq:(c x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0:=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(c x).ord (φ (X-C x))=1:=by rw[t,rootMultiplicity_X_sub_C];simp
     have we:= ((c x).fuf d (N.ulb B x) xt xv o (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.map1,hasseDeriv_one]
     rw[hh,d.ehF (N.u9J B)] at we
     contradiction
    obtain⟨z,r⟩:=dhT s u ns M
    have zn:z≠0:=by intro h;rw[r,h,zero_pow (by decide:8≠0)] at G;contradiction
    have ur:(c x).ord u=(c x).ord (φ J)-(c x).ord (φ e):=(c x).div hJ he
    unfold w
    rw[(c x).mul W n,(c x).div (mul_ne_zero (pow_ne_zero 4 o) G) (pow_ne_zero 2 n),
     (c x).mul (pow_ne_zero 4 o) G,(c x).pow o,(c x).pow n,r,(c x).pow zn]
    omega
   intro x
   obtain⟨_,T,_,y,U,_,D⟩:=j x
   refine⟨?_,fun h=> (y h).2.resolve_left q⟩
   have ld: -3≤(c x).ord w:=T.resolve_left q
   obtain⟨z,r⟩:=dhT s u ns M
   have zn:z≠0:=by intro h;rw[r,h,zero_pow (by decide:8≠0)] at G;contradiction
   have wf:(c x).ord w % 2=0:=by
    unfold w
    rw[(c x).div (mul_ne_zero (pow_ne_zero 4 o) G) (pow_ne_zero 2 n),
     (c x).mul (pow_ne_zero 4 o) G,(c x).pow o,(c x).pow n,r,(c x).pow zn]
    omega
   refine⟨by omega,fun l I=> (U l I).2.resolve_left q,?_⟩
   intro l
   obtain⟨au,V,_⟩:=D l (L x l)
   obtain⟨u0,u1,_,u3⟩:=hIH (c x) s u ns W o V au n M G ld
   exact⟨u0,u1,u3⟩
 ·let w:=A^8*aze s u/(g s u)^2
  have q:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 o) M) (pow_ne_zero 2 n)
  refine⟨.e,w,q,?_,(fun _ h=>by cases h),?_⟩
  ·have wd: -(8*P) ≤ S.ord w:=Q.resolve_left q
   change -(H*S.ord w)≤16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left wd hh.le,K]
  intro x
  obtain⟨T,_,wb,y,U,wc,D⟩:=j x
  refine⟨?_,fun h=> (y h).1.resolve_left q⟩
  refine⟨T.resolve_left q,fun l=> (wb l).resolve_left q,
   fun l I=> (U l I).1.resolve_left q,fun l I hv=> (wc l I hv).resolve_left q,?_⟩
  intro l
  obtain⟨au,V,_⟩:=D l (L x l)
  obtain⟨_,u1,u2,u3⟩:=hIE (c x) s u W o V au n M
  exact⟨u1,u2,u3,fun I=> (eg2 (c x) s u W o V au n M I).1,
   fun I=> (eg2 (c x) s u W o V au n M I).2⟩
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
lemma hBY (J e:F[X]) (p:J≠0) (s:e≠0)
  (q:(J*e).derivative≠0)
  (m:∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (o:f≠0) (B:rationalDerivative f≠0)
  (H Z Y:ℤ) (t:0<H) (y:Z=H*(e.natDegree:ℤ)) (v:0≤Y)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0/\H*jO w≤a6f k Z Y ∧
   (∀ x:F,k=.d->(ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x w)/\(1≤(e.rootMultiplicity x:ℤ)->0≤ord x w):=by
 obtain⟨d,N⟩:=us7 F
 have r:(bE8 F).dx (φ X)=1:=by
  change rationalDerivative (φ X)=1
  rw[ufU,derivative_X,map_one]
 have l:d.d1 f=rationalDerivative f:=
  N.dLJ ukv (bE8 F) r f
 have n:∀ P:F[X],P≠0 → φ P≠0:=fun P u=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr u
 have z (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have g (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 obtain⟨k,w,A,j,c,b⟩:=N.idh ukv
  (infinity F) z finite g J e (n J p) (n e s) q
  (fun x=> by rw[g,g];exact m x) f o (by rwa [l]) H Z Y t y v cap
 refine⟨k,w,A,?_,?_,?_⟩
 ·change -(H * -jO w)≤_ at j
  simpa only[mul_neg,neg_neg] using j
 ·intro x h
  have dx:=c x h
  rw[g,g] at dx
  exact dx
 ·intro x
  have L:=b x
  rw[g,l,g] at L
  exact L
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
noncomputable section
namespace KO
variable {F:Type*} [Field F] [CharP F 2]
section
variable (s:agc F) (u:F)
def raw:F:=u^4*(g3 s u)^2+g2 s u*(awm s u+u)
def alt:F:=c0 s u*c2 s u+u^4*(c3 s u)^2
def akQ (A:F):F:=A^10*raw s u/(u^4*(g s u)^2)
def arl (A:F):F:=A^6*alt s u/(u^2*(g s u)^2)
lemma dHc:awm s u+u=(g s u+u)+u^4*g4 s u:=by
 rw[dDa]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u)
lemma cU5:alt s u=(g s u+u*g1 s u)*(g2 s u+u*g3 s u)+u^2*(g2 s u)^2:=by
 unfold alt g g1 g2 g3
 rw[add_pow_char _ _ 2]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(
  u*(c1 s u*c2 s u+c0 s u*c3 s u)+
  u^2*(2*c1 s u*c3 s u+(c2 s u)^2)+2*u^3*c2 s u*c3 s u+2*u^4*(c3 s u)^2)
private lemma pair_zero {u a b:F} (c:∀ z:F,z^2≠u) (h:a^2+u*b^2=0):a=0:=by
 by_cases z:b=0
 ·rw[z,zero_pow (by decide:2≠0),mul_zero,add_zero] at h
  exact(sq_eq_zero_iff).mp h
 exfalso
 apply c (a/b)
 rw[div_pow]
 apply(div_eq_iff (pow_ne_zero 2 z)).mpr
 linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
private lemma eqF {u a b c d:F} (e:∀ z:F,z^2≠u)
  (h:a^4+u*b^4+u^2*c^4+u^3*d^4=0):a=0:=by
 apply pair_zero (b:=c) e
 apply pair_zero (b:=b^2+u*d^2) e
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 convert h using 1
 ring
private lemma GW (x y:F):(x+y)^4=x^4+y^4:=by
 simpa using add_pow_char_pow x y 2 2
lemma fm3 (l:∀ z:F,z^2≠u) (zero:raw s u=0):
  alt s u=u^4*(s.e^8*c2 s u+s.d^8*c3 s u):=by
 let L:=s.c^2+u*s.i^2
 let R:=s.d^2+u*s.j^2
 have g:c2 s u=L^4:=by unfold L c2;rw[GW];ring
 have k:c3 s u=R^4:=by unfold R c3;rw[GW];ring
 have A:=eqF (a:=L*s.a^2+u*R*s.d^2+u*R^2)
  (b:=L*(s.b^2+1)+R*s.a^2)
  (c:=L*s.c^2+R*(s.b^2+1)) (d:=L*s.d^2+R*s.c^2) l
 have h:L*s.a^2+u*R*s.d^2+u*R^2=0:=by
  apply A
  unfold raw g2 g3 awm at zero
  rw[g,k] at zero
  simp only[GW,one_pow,mul_pow]
  convert zero using 1
  ring
 have f:=congrArg (fun x:F=> x^4) h
 simp only[GW,zero_pow (by decide:4≠0)] at f
 unfold alt c0
 rw[g,k]
 linear_combination f-CharTwo.two_eq_zero (R:=F)*(u^4*R^4*s.d^8)
end
section
variable (p:ael F) (s:agc F) (u:F)
omit [CharP F 2] in
lemma aeh {x:F} {a b:ℤ} (h:p.lb (x^8) a)
  (test:∀ n:ℤ,a≤n->n % 8=0->b≤n):p.lb (x^8) b:=by
 by_cases z:x^8=0
 ·exact Or.inl z
 exact Or.inr (test _ (h.resolve_left z) (p.eeD x z))
omit [CharP F 2] in
lemma aO1:p.ord (1:F)=0:=by
 have a:=p.mul (one_ne_zero:(1:F)≠0) one_ne_zero
 rw[mul_one] at a
 omega
lemma standard (f:u≠0) (m:p.ord u=1) (n:ℤ)
  (h:p.lb (g s u) n):
  p.lb (raw s u) (n-2+min n 1)/\p.lb (alt s u) (2*n-2):=by
 obtain⟨a,b,c,d,e,t,i,j⟩:=p.uqY s u f (Or.inl m) n h
 have l:p.lb u 1:=Or.inr m.ge
 have o:=p.alg f 2
 have q:=p.alg f 3
 have k:=p.alg f 4
 have C:p.lb (c2 s u) (n-2):=(c.weaken (by omega)).add ((k.mul i).weaken (by omega))
 have D:p.lb (c3 s u) (n-3):=(d.weaken (by omega)).add ((k.mul j).weaken (by omega))
 have Z:p.lb (c0 s u) n:=a.add ((k.mul e).weaken (by omega))
 have L:p.lb (awm s u+u) (min n 1):=by
  unfold awm
  exact((((a.weaken (by omega)).add ((l.mul b).weaken (by omega))).add
   ((o.mul c).weaken (by omega))).add ((q.mul d).weaken (by omega))).add (l.weaken (by omega))
 have N:p.lb (g2 s u) (n-2):=C.add ((l.mul D).weaken (by omega))
 have J:=k.mul (D.QB 2 (by decide))
 exact⟨(J.weaken (by omega)).add (N.mul L),((Z.mul C).weaken (by omega)).add (J.weaken (by omega))⟩
lemma principal (m:u≠0) (r:p.ord u=1) (n:ℤ)
  (h:p.lb (g s u) n) (n0: -4≤n) (n1:n ≤ -2):
  p.lb (raw s u) (-4) ∧
  (raw s u=0->(∀ z:F,z^2≠u)->p.lb (alt s u) (if n= -4 then -8 else 0)):=by
 obtain⟨a,b,c,d,e,_,i,j⟩:=p.uqY s u m (Or.inl r) n h
 have q:p.lb u 1:=Or.inr r.ge
 have A:=p.alg m 2
 have B:=p.alg m 3
 have k:=p.alg m 4
 have t:=aeh p (b:=0) a (by omega)
 have v:=aeh p (b:=0) b (by omega)
 have f:=aeh p (b:=0) c (by omega)
 have l:=aeh p (b:=0) d (by omega)
 have w:=aeh p (b:= -8) i (by omega)
 have x:=aeh p (b:= -8) j (by omega)
 have C:p.lb (c2 s u) (-4):=(f.weaken (by omega)).add ((k.mul w).weaken (by omega))
 have D:p.lb (c3 s u) (-4):=(l.weaken (by omega)).add ((k.mul x).weaken (by omega))
 have L:p.lb (awm s u+u) 0:=
  (((t.add ((q.mul v).weaken (by omega))).add ((A.mul f).weaken (by omega))).add
   ((B.mul l).weaken (by omega))).add (q.weaken (by omega))
 have N:p.lb (g2 s u) (-4):=C.add ((q.mul D).weaken (by omega))
 refine⟨((k.mul (D.QB 2 (by decide))).weaken (by omega)).add ((N.mul L).weaken (by omega)),?_⟩
 intro z y
 rw[fm3 s u y z]
 split<;>rename_i G
 ·have o:=aeh p (b:= -8) e (by omega)
  exact(k.mul ((o.mul C).add ((l.mul D).weaken (by omega)))).weaken (by omega)
 ·have o:=aeh p (b:=0) e (by omega)
  exact(k.mul ((o.mul C).add ((l.mul D).weaken (by omega)))).weaken (by omega)
lemma aj2 (f:u≠0) (I:p.ord u=1) (K:g s u≠0) (h:p.ord (g s u)= -5):
  p.lb (raw s u) (-9)/\alt s u≠0:=by
 obtain⟨a,b,c,d,e,t,i,j⟩:=p.uqY s u f (Or.inl I) (-5) (Or.inr h.ge)
 have m:p.lb u 1:=Or.inr I.ge
 have G:=p.alg f 2
 have H:=p.alg f 3
 have n:=p.alg f 4
 have q:=aeh p (b:=0) a (by omega)
 have r:=aeh p (b:=0) b (by omega)
 have k:=aeh p (b:=0) c (by omega)
 have v:=aeh p (b:= -8) d (by omega)
 have O:=aeh p (b:= -8) i (by omega)
 have w:=aeh p (b:= -8) j (by omega)
 have A:p.lb (c0 s u) (-4):=(q.weaken (by omega)).add
  ((n.mul (aeh p (b:= -8) e (by omega))).weaken (by omega))
 have B:p.lb (c1 s u) (-4):=(r.weaken (by omega)).add
  ((n.mul (aeh p (b:= -8) t (by omega))).weaken (by omega))
 have C:p.lb (c2 s u) (-4):=(k.weaken (by omega)).add ((n.mul O).weaken (by omega))
 have D:p.lb (c3 s u) (-8):=v.add ((n.mul w).weaken (by omega))
 have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 0:=
  ((q.add ((m.mul r).weaken (by omega))).add ((G.mul k).weaken (by omega))).add
   (m.weaken (by omega))
 have L:p.lb (awm s u+u) (-5):=by
  unfold awm
  rw[add_right_comm _ (u^3*s.d^8) u]
  exact(M.weaken (by omega)).add ((H.mul v).weaken (by omega))
 constructor
 ·have P:raw s u=c2 s u*(awm s u+u) +
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 awm c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[P]
  exact(((C.mul L).weaken (by omega)).add (((m.mul D).mul M).weaken (by omega))).add
   ((((p.alg f 8).mul D).mul w).weaken (by omega))
 ·have o:¬ p.lb (c3 s u) (-7):=by
   intro N
   have J:p.lb (g s u) (-4):=
    ((A.add ((m.mul B).weaken (by omega))).add ((G.mul C).weaken (by omega))).add
     ((H.mul N).weaken (by omega))
   have:=J.resolve_left K
   omega
  unfold ael.lb at o
  push Not at o
  have l:=o.1
  have S:=D.resolve_left l
  have z:=mul_ne_zero (pow_ne_zero 4 f) (pow_ne_zero 2 l)
  have Q:=p.mul (pow_ne_zero 4 f) (pow_ne_zero 2 l)
  rw[p.pow f,p.pow l] at Q
  rcases A.mul C with y|y
  ·unfold alt;rw[y,zero_add];exact z
  by_cases x:c0 s u*c2 s u=0
  ·unfold alt;rw[x,zero_add];exact z
  exact(p.distinct x z (by omega)).1
end
section
variable (p:ael F) (s:agc F) (u:F)
def aop:agc F:={s with b:=s.b+1}
lemma a9d:g (aop s) u=g s u +u:=by
 unfold g aop c0 c1 c2 c3
 simp only[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
 ring
lemma KI (o:u≠0) (J:p.ord u=1) (ν:ℤ)
  (h:p.lb (g s u+u) (1+ν)) (v:1≤ν):
  p.lb (raw s u) 2/\(2≤ν->p.lb (raw s u) 6) ∧
  (raw s u=0->(∀ z:F,z^2≠u)->p.lb (alt s u) 4) ∧
  (4≤ν->p.lb (raw s u) 12 ∧
   (raw s u=0->(∀ z:F,z^2≠u)->p.lb (alt s u) 16)):=by
 rw[← a9d] at h
 obtain⟨a,b,c,d,e,_,i,j⟩:=p.uqY (aop s) u o (Or.inl J) (1+ν) h
 simp only[aop] at a b c d e i j
 have t:p.lb u 1:=Or.inr J.ge
 have w:=p.alg o 2
 have I:=p.alg o 3
 have k:=p.alg o 4
 have N:=aeh p (b:=8) a (by omega)
 have O:=aeh p (b:=8) b (by omega)
 have n:=aeh p (b:=0) c (by omega)
 have r:=aeh p (b:=0) d (by omega)
 have A:=aeh p (b:=0) i (by omega)
 have B:=aeh p (b:=0) j (by omega)
 have C:p.lb (c2 s u) 0:=n.add ((k.mul A).weaken (by omega))
 have D:p.lb (c3 s u) 0:=r.add ((k.mul B).weaken (by omega))
 have G:awm s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8:=by
  unfold awm
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have f:p.lb (s.a^8+u*(s.b+1)^8) 8:=N.add ((t.mul O).weaken (by omega))
 refine⟨?_,?_,?_,?_⟩
 ·unfold raw g2 g3
  rw[G]
  have L:=((f.weaken (m:=2) (by omega)).add ((w.mul n).weaken (by omega))).add
   ((I.mul r).weaken (by omega))
  exact((k.mul (D.QB 2 (by decide))).weaken (by omega)).add
   (((C.add ((t.mul D).weaken (by omega))).mul L).weaken (by omega))
 ·intro S
  have l:=aeh p (b:=8) c (by omega)
  have q:p.lb (c2 s u) 4:=(l.weaken (by omega)).add ((k.mul A).weaken (by omega))
  have L:=((f.weaken (m:=3) (by omega)).add ((w.mul l).weaken (by omega))).add
   ((I.mul r).weaken (by omega))
  have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8:=by
   rw[add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
    show u*s.b^8+u=u*(s.b+1)^8 by
     rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
     ring]
   exact f.add ((w.mul l).weaken (by omega))
  have K:p.lb (awm s u+u) 3:=by rw[G];exact L
  have T:raw s u=c2 s u*(awm s u+u) +
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 awm c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[T]
  exact(((q.mul K).weaken (by omega)).add (((t.mul D).mul M).weaken (by omega))).add
   ((((p.alg o 8).mul D).mul B).weaken (by omega))
 ·intro z H
  have P:=aeh p (b:=0) e (by omega)
  rw[fm3 s u H z]
  exact(k.mul ((P.mul C).add (r.mul D))).weaken (by omega)
 ·intro S
  have l:=aeh p (b:=8) c (by omega)
  have y:=aeh p (b:=8) d (by omega)
  have Q:=aeh p (b:=8) e (by omega)
  have q:p.lb (c2 s u) 4:=(l.weaken (by omega)).add ((k.mul A).weaken (by omega))
  have x:p.lb (c3 s u) 4:=(y.weaken (by omega)).add ((k.mul B).weaken (by omega))
  have L:=(f.add ((w.mul l).weaken (by omega))).add ((I.mul y).weaken (by omega))
  refine⟨?_,?_⟩
  ·unfold raw g2 g3
   rw[G]
   exact((k.mul (x.QB 2 (by decide))).weaken (by omega)).add
    (((q.add ((t.mul x).weaken (by omega))).mul L).weaken (by omega))
  intro z H
  rw[fm3 s u H z]
  exact(k.mul ((Q.mul q).add (y.mul x))).weaken (by omega)
lemma iBx {A f:F} (c:u≠0) (q:p.ord u=1) (l:g s u≠0)
  (G:A≠0) (I:p.ord A=0) (y:f≠0) (B:f+1≠0)
  (D:g s u=u/f) (w:∀ z:F,z^2≠u):
  (akQ s u A≠0->KO.Local .psi 1 (p.ord f) (p.ord (f+1)) (p.ord (akQ s u A))) ∧
  (raw s u=0->arl s u A≠0->KO.Local .aux 1 (p.ord f) (p.ord (f+1)) (p.ord (arl s u A))) ∧
  (alt s u=0->p.ord f≠6):=by
 have C:p.ord (g s u)=1-p.ord f:=by rw[D,p.div c y,q]
 have o (n:ℤ) (a:p.lb (raw s u) n):
   p.lb (akQ s u A) (n-4-2*(1-p.ord f)):=by
  unfold akQ
  have x:=((p.alg G 10).mul a).div (mul_ne_zero (pow_ne_zero 4 c) (pow_ne_zero 2 l))
  apply x.weaken
  rw[p.mul (pow_ne_zero 4 c) (pow_ne_zero 2 l),p.pow c,p.pow l]
  omega
 have t (n:ℤ) (a:p.lb (alt s u) n):
   p.lb (arl s u A) (n-2-2*(1-p.ord f)):=by
  unfold arl
  have x:=((p.alg G 6).mul a).div (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 2 l))
  apply x.weaken
  rw[p.mul (pow_ne_zero 2 c) (pow_ne_zero 2 l),p.pow c,p.pow l]
  omega
 have k:=standard p s u c q (1-p.ord f) (Or.inr C.ge)
 have j (lo:3≤ p.ord f) (hi:p.ord f≤5):=
  principal p s u c q (1-p.ord f) (Or.inr C.ge) (by omega) (by omega)
 have r (h:p.ord f=0) (e:1≤ p.ord (f+1)):=
  KI p s u c q (p.ord (f+1)) (by
   have z:g s u+u=u*(f+1)/f:=by rw[D];field_simp;ring
   rw[z]
   right
   rw[p.div (mul_ne_zero c B) y,p.mul c B,q,h];omega) e
 have H (h:p.ord f=6):=aj2 p s u c q l (by omega)
 refine⟨?_,?_,fun a b=> (H b).2 a⟩
 ·intro d
  have v:=(o _ k.1).resolve_left d
  have m (lo:3≤ p.ord f) (hi:p.ord f≤5):=
   (o _ (j lo hi).1).resolve_left d
  refine⟨by omega,by omega,by omega,fun _=> ⟨?_,?_,?_,?_,?_⟩⟩
  ·intro h;have:=m (by omega) (by omega);omega
  ·intro h;have:=m (by omega) (by omega);omega
  ·intro h;have:=m (by omega) (by omega);omega
  ·intro h;have:=(o _ (H h).1).resolve_left d;omega
  ·intro h
   refine⟨fun x=> ?_,fun x=> ?_,fun x=> ?_⟩
   ·have:=(o _ (r h x).1).resolve_left d;omega
   ·have:=(o _ ((r h (by omega)).2.1 x)).resolve_left d;omega
   ·have:=(o _ ((r h (by omega)).2.2.2 x).1).resolve_left d;omega
 ·intro zero d
  have v:=(t _ k.2).resolve_left d
  have m (lo:3≤ p.ord f) (hi:p.ord f≤5):=
   (t _ ((j lo hi).2 zero w)).resolve_left d
  refine⟨by omega,by omega,by omega,fun _=> ⟨?_,?_,?_,?_⟩⟩
  ·intro h;have:=m (by omega) (by omega);split_ifs at this<;>omega
  ·intro h;have:=m (by omega) (by omega);split_ifs at this<;>omega
  ·intro h;have:=m (by omega) (by omega);split_ifs at this<;>omega
  ·intro h
   constructor
   ·intro x
    have:=(t _ ((r h x).2.2.1 zero w)).resolve_left d
    omega
   ·intro x
    have:=(t _ (((r h (by omega)).2.2.2 x).2 zero w)).resolve_left d
    omega
end
section
variable (s:agc F) (u A:F)
def t1:F:=A*g1 s u/g s u
def t2:F:=A^3*g2 s u/g s u
def t3:F:=A^4*g3 s u/g s u
def t4:F:=A^7*g4 s u/g s u
lemma bPu (b:u≠0) (a:g s u≠0):
  akQ s u A=A^2*(t3 s u A)^2+t2 s u A*t4 s u A+
   t2 s u A*A^3*(A/u)^4*(1+u/g s u) ∧
  arl s u A=A*(A/u+t1 s u A)*(A/u*t2 s u A+t3 s u A)+(t2 s u A)^2:=by
 unfold akQ arl raw t1 t2 t3 t4
 rw[dHc,cU5]
 constructor<;>field_simp<;>ring
variable (d:Om F) (J e:F)
lemma eeL (h:e*u=J):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=aIf d J e
  let C:=aUh d J e
  let f:=g s u
  A*g1 s u=e^2*d.d1 f ∧
  A^3*g2 s u=A*e^4*d.d2 f+e^3*B*d.d1 f ∧
  A^4*g3 s u=A*e^6*d.d3 f+e^4*C*d.d1 f:=by
 dsimp only
 obtain⟨a,b,c,_⟩:=uzI d J e u h
 obtain⟨x,y,z,_⟩:=d.chain s u
 rw[←a,←b,←c,x,y,z]
 refine⟨by ring,?_,?_⟩
 ·linear_combination -CharTwo.two_eq_zero (R:=F)*(e^6*d.d1 u*d.d2 u*g1 s u)
 ·linear_combination -CharTwo.two_eq_zero (R:=F)*(e^8*d.d1 u*d.d3 u*g1 s u)
variable (p:ael F)
lemma aIA (h:e*u=J) (o:g s u≠0)
  {a b c r t n₁ f n₃ j j₁ j₂ j₃ j₄:ℤ}
  (w:p.lb (e*d.d1 J+J*d.d1 e) a) (B:p.lb (aIf d J e) b)
  (C:p.lb (aUh d J e) c) (D:p.lb (bbR d J e) r) (l:p.lb e t)
  (h1:p.lb (d.d1 (g s u)) n₁) (h2:p.lb (d.d2 (g s u)) f)
  (h3:p.lb (d.d3 (g s u)) n₃) (h4:p.lb (d.d4 (g s u)) j)
  (cap:
   let n:=p.ord (g s u)
   j₁+n≤2*t+n₁/\j₂+n≤a+4*t+f/\j₂+n≤3*t+b+n₁ ∧
   j₃+n≤a+6*t+n₃/\j₃+n≤4*t+c+n₁ ∧
   j₄+n≤3*a+8*t+j/\j₄+n≤2*a+7*t+b+n₃/\j₄+n≤a+6*t+2*b+f ∧
   j₄+n≤5*t+2*a+r+n₁/\j₄+n≤5*t+3*b+n₁/\j₄+n≤5*t+a+b+c+n₁):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (t1 s u A) j₁/\p.lb (t2 s u A) j₂/\p.lb (t3 s u A) j₃/\p.lb (t4 s u A) j₄:=by
 dsimp only[t1,t2,t3,t4] at cap ⊢
 obtain⟨x,y,z⟩:=eeL s u d J e h
 rw[x,y,z]
 refine⟨(((l.QB 2 (by decide)).mul h1).div o).weaken (by omega),?_,?_,?_⟩
 ·have q:=(w.mul (l.QB 4 (by decide))).mul h2
  have v:=((l.QB 3 (by decide)).mul B).mul h1
  exact(((q.weaken (m:=j₂+p.ord (g s u)) (by omega)).add (v.weaken (by omega))).div o).weaken (by omega)
 ·have q:=(w.mul (l.QB 6 (by decide))).mul h3
  have v:=((l.QB 4 (by decide)).mul C).mul h1
  exact(((q.weaken (m:=j₃+p.ord (g s u)) (by omega)).add (v.weaken (by omega))).div o).weaken (by omega)
 ·exact((p.cQH d s J e u h w B C D l h1 h2 h3 h4 (k:=j₄+p.ord (g s u))
   (by omega)).div o).weaken (by omega)
lemma u2W (j:u≠0) (h:g s u≠0)
  {a l b j₁ j₂ j₃ j₄ v w:ℤ} (c:p.lb A a) (d:p.lb (A/u) l) (e:p.lb (u/g s u) b)
  (h1:p.lb (t1 s u A) j₁) (h2:p.lb (t2 s u A) j₂) (h3:p.lb (t3 s u A) j₃)
  (h4:p.lb (t4 s u A) j₄)
  (cap:
   v≤2*a+2*j₃/\v≤j₂+j₄/\v≤j₂+3*a+4*l+min 0 b ∧
   w≤a+min l j₁+min (l+j₂) j₃/\w≤2*j₂):
  p.lb (akQ s u A) v/\p.lb (arl s u A) w:=by
 obtain⟨x,y⟩:=bPu s u A j h
 rw[x,y]
 have z:p.lb (1:F) 0:=Or.inr (aO1 p).ge
 have f:=(z.weaken (m:=min 0 b) (by omega)).add (e.weaken (by omega))
 have P:=(d.weaken (m:=min l j₁) (by omega)).add (h1.weaken (by omega))
 have Q:=((d.mul h2).weaken (m:=min (l+j₂) j₃) (by omega)).add (h3.weaken (by omega))
 exact⟨(((((c.QB 2 (by decide)).mul (h3.QB 2 (by decide))).weaken (by omega)).add
  ((h2.mul h4).weaken (by omega))).add
   ((((h2.mul (c.QB 3 (by decide))).mul (d.QB 4 (by decide))).mul f).weaken (by omega))),
  (((c.mul P).mul Q).weaken (by omega)).add ((h2.QB 2 (by decide)).weaken (by omega))⟩
lemma lU6 {t:F} (n:aLn d t) (q:t≠0) (h:p.ord t= -1)
  (H:e*u=J) (v:u≠0) (o:g s u≠0) (O:p.ord u≤0) {P z:ℤ}
  (N:2*z≤ P) (Q:0≤ z) (f:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (akQ s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u))/\p.lb (arl s u A) (-6*P):=by
 obtain⟨w,x,y,_⟩:=p.aES d n q (Or.inr h) e (-z) f
 obtain⟨B,C,D⟩:=p.bmz d f (w.weaken (by omega)) (x.weaken (by omega))
  (y.weaken (by omega)) a b c r
 have G:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨j,k,l,m⟩:=p.aES d n q (Or.inr h) _ _ G
 obtain⟨I,K,L,M⟩:=aIA s u d J e p H o a B C D f j k l m
  (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
 exact u2W s u _ p v o a (a.div v) (b:=p.ord (u/g s u))
  (Or.inr (le_refl _)) I K L M (by omega)
end
section
variable (s y:agc F) (u:F) (d:Om F)
lemma fTg (du:d.d1 u≠0) (j:g s u*g y u=1):
  g1 s u*g y u+g s u*g1 y u=0 ∧
  g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0 ∧
  g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0 ∧
  g4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*g4 y u=0:=by
 obtain⟨a,b,c,e⟩:=d.chain s u
 obtain⟨f,p,h,i⟩:=d.chain y u
 obtain⟨l,m,n,o⟩:=d.bEH 1
 rw[one_pow,←j,d.m1,a,f] at l
 rw[one_pow,←j,d.m2,a,b,f,p] at m
 rw[one_pow,←j,d.m3,a,b,c,f,p,h] at n
 rw[one_pow,←j,d.m4,a,b,c,e,f,p,h,i] at o
 have k:g1 s u*g y u+g s u*g1 y u=0:=by
  apply mul_left_cancel₀ du
  linear_combination l
 have q:g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 du)
  linear_combination m-d.d2 u*k
 have r:g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 3 du)
  linear_combination n-d.d3 u*k-CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d2 u*g1 s u*g1 y u)
 refine⟨k,q,r,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 du)
 linear_combination o-d.d4 u*k-d.d2 u^2*q-d.d1 u^2*d.d2 u*r-
  CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d3 u*g1 s u*g1 y u)
private lemma iGn (a b c d P Q R S:F)
  (l:a+P=0) (m:b+a*P+Q=0) (n:c+b*P+a*Q+R=0)
  (o:d+c*P+b*Q+a*R+S=0):
  a=P/\b=P^2+Q/\c=P^3+R/\d=P^4+P^2*Q+Q^2+S:=by
 have e:a=P:=by linear_combination l-CharTwo.two_eq_zero (R:=F)*P
 subst a
 have f:b=P^2+Q:=by linear_combination m-CharTwo.two_eq_zero (R:=F)*(P^2+Q)
 subst b
 have g:c=P^3+R:=by linear_combination n-CharTwo.two_eq_zero (R:=F)*(P^3+P*Q+R)
 subst c
 exact⟨rfl,rfl,rfl,by linear_combination o-CharTwo.two_eq_zero (R:=F)*(P^4+P^2*Q+Q^2+S+P*R)⟩
lemma epm (du:d.d1 u≠0) (f:g s u*g y u=1) (h:g s u≠0) (j:g y u≠0):
  let a:=g1 s u/g s u
  let b:=g2 s u/g s u
  let c:=g3 s u/g s u
  let e:=g4 s u/g s u
  let P:=g1 y u/g y u
  let Q:=g2 y u/g y u
  let R:=g3 y u/g y u
  let S:=g4 y u/g y u
  a=P/\b=P^2+Q/\c=P^3+R/\e=P^4+P^2*Q+Q^2+S:=by
 dsimp only
 obtain⟨l,m,n,o⟩:=fTg s y u d du f
 apply iGn
 ·field_simp;linear_combination l
 ·field_simp;linear_combination m
 ·field_simp;linear_combination n
 ·field_simp;linear_combination o
lemma hyM (du:d.d1 u≠0) (a:g s u*g y u=1) (c:g s u≠0) (e:g y u≠0)
  (h:u≠0) (A:F):
  let P:=g1 y u/g y u
  let Q:=g2 y u/g y u
  let R:=g3 y u/g y u
  let S:=g4 y u/g y u
  akQ s u A=A^10*(R^2+Q^3+P^2*S+Q*S+(P^2+Q)*(1+u/g s u)/u^4) ∧
  arl s u A=A^6*((P^2+Q)/u^2+(P*Q+R)/u+P*R+Q^2):=by
 dsimp only
 have f:akQ s u A=A^10*((g3 s u/g s u)^2+(g2 s u/g s u)*(g4 s u/g s u)+
   (g2 s u/g s u)*(1+u/g s u)/u^4):=by
  unfold akQ raw
  rw[dHc];field_simp;ring
 have b:arl s u A=A^6*((1/u+g1 s u/g s u)*(g2 s u/g s u/u+g3 s u/g s u)+(g2 s u/g s u)^2):=by
  unfold arl
  rw[cU5];field_simp
 obtain⟨l,m,n,o⟩:=epm s y u d du a c e
 rw[f,b,l,m,n,o,add_pow_char _ _ 2,add_pow_char _ _ 2]
 constructor
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(A^10*((g1 y u/g y u)^6+
   (g1 y u/g y u)^4*(g2 y u/g y u)+(g1 y u/g y u)^2*(g2 y u/g y u)^2))
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(A^6*((g1 y u/g y u)^3/u+(g1 y u/g y u)^4))
end
section
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
lemma izD (du:d.d1 u≠0) (e:u≠0) (q:p.ord u=0)
  (o:g s u≠0) {A:F} (z:p.lb A 0)
  (y:agc F) (h:g s u*g y u=1)
  (f:g y u≠0) (l:p.ord (g y u)=1)
  (v:p.lb (u/g s u) 1) (a:p.lb (g1 y u) 0) (b:p.lb (g2 y u) 0)
  (c:p.lb (g3 y u) 0) (r:p.lb (g4 y u) 0):
  p.lb (akQ s u A) (-3)/\p.lb (arl s u A) (-2):=by
 obtain⟨i,j⟩:=hyM s y u d du h o f e A
 rw[i,j]
 have P:=(a.div f).weaken (m:= -1) (by omega)
 have Q:=(b.div f).weaken (m:= -1) (by omega)
 have R:=(c.div f).weaken (m:= -1) (by omega)
 have S:=(r.div f).weaken (m:= -1) (by omega)
 have X:=(P.QB 2 (by decide)).weaken (m:= -2) (by decide)
 have B:=X.add (Q.weaken (by decide))
 have Z:p.lb (1:F) 0:=Or.inr (aO1 p).ge
 have K:=(B.mul (Z.add (v.weaken (by decide)))).div (pow_ne_zero 4 e)
 have t:=p.pow e 2
 have w:=p.pow e 4
 have n:=((((R.QB 2 (by decide)).weaken (m:= -3) (by decide)).add
  ((Q.QB 3 (by decide)).weaken (by decide))).add
   ((X.mul S).weaken (by decide))).add ((Q.mul S).weaken (by decide))
 have k:=(((B.div (pow_ne_zero 2 e)).weaken (m:= -2) (by omega)).add
  ((((P.mul Q).add (R.weaken (by decide))).div e).weaken (by omega))).add
   ((P.mul R).weaken (by decide))
 exact⟨((z.QB 10 (by decide)).mul (n.add (K.weaken (by omega)))).weaken (by decide),
  ((z.QB 6 (by decide)).mul (k.add ((Q.QB 2 (by decide)).weaken (by decide)))).weaken (by decide)⟩
lemma lOU {t:F} (hc:aLn d t) (ht:t≠0) (Q:p.ord t=1)
  (R:e*u=J) (C:u≠0) (du:d.d1 u≠0) (B:g s u≠0)
  {f:F} (hf:u/g s u=f) (ns:∀ z:F,z^2≠u)
  (hn:e*d.d1 J+J*d.d1 e≠0) {m z:ℤ}
  (hm:0≤ m) (hz:0≤ z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (a:0≤ p.ord (e*d.d1 J+J*d.d1 e)) (am:m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0)
  (mm:m≠1) (ν:ℤ):
  let A:=e*d.d1 J+J*d.d1 e
  (akQ s u A≠0->KO.Local .psi m (p.ord f) ν (p.ord (akQ s u A)-6*z) ∧
   (m=0->0< z->min 0 (p.ord f)≤ p.ord (akQ s u A)-6*z)) ∧
  (arl s u A≠0->KO.Local .aux m (p.ord f) ν (p.ord (arl s u A))):=by
 let A:=e*d.d1 J+J*d.d1 e
 have o:p.lb A (p.ord A):=Or.inr (le_refl _)
 have a0:p.lb A 0:=Or.inr a
 change 0≤p.ord A at a
 change m-1≤p.ord A at am
 have L:p.lb e z:=Or.inr eo.ge
 have P:p.lb (u/g s u) (p.ord f):=Or.inr (by rw[hf])
 have go:p.ord (g s u)=m-z-p.ord f:=by
  have:=p.div C B
  rw[hf] at this
  omega
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨V,W,i,a4⟩:=p.aES d hc ht (Or.inl Q) _ _ gv
 have N:p.lb (akQ s u A) (min 0 (p.ord f)-6)/\p.lb (arl s u A) (-4):=by
  obtain⟨G,H,I,K⟩:=aIA s u d J e p R B o b c r L V W i a4
   (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
  exact u2W s u A p C B o (o.div C) P G H I K (by omega)
 have n (m1:1≤ p.ord A):
   p.lb (akQ s u A) (min 0 (p.ord f)-2)/\p.lb (arl s u A) (-2):=by
  obtain⟨G,H,I,K⟩:=aIA s u d J e p R B o b c r L V W i a4
   (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
  exact u2W s u A p C B o (o.div C) P G H I K (by omega)
 have l (zero:m=0):
   (p.ord f=0->p.lb (akQ s u A) 0/\p.lb (arl s u A) 0) ∧
   (p.ord f= -1->p.lb (akQ s u A) (-2)/\p.lb (arl s u A) (-2)) ∧
   (p.ord f=1->p.lb (akQ s u A) (-3)/\p.lb (arl s u A) (-2)):=by
  by_cases wb:1≤ z
  ·obtain⟨G,H,I,K⟩:=aIA s u d J e p R B o b c r L V W i a4
    (j₁:=1) (j₂:=2) (j₃:=3) (j₄:=4) (by omega)
   have j (f0: -1≤ p.ord f):p.lb (akQ s u A) 0/\p.lb (arl s u A) 0:=
    u2W s u A p C B o (o.div C) P G H I K (by omega)
   exact⟨fun h=> j (by omega),fun h=> ⟨(j (by omega)).1.weaken (by decide),
    (j (by omega)).2.weaken (by decide)⟩,
    fun h=> ⟨(j (by omega)).1.weaken (by decide),(j (by omega)).2.weaken (by decide)⟩⟩
  have O:p.lb e 0:=L.weaken hz
  have T:p.ord u=0:=by omega
  have M (h0:p.ord f≤0):
    p.lb (akQ s u A) (2*p.ord f)/\p.lb (arl s u A) (2*p.ord f):=by
   obtain⟨r1,r2,r3,r4⟩:=p.umY d hc ht Q (g s u) (gv.weaken (by omega))
   obtain⟨G,H,I,K⟩:=aIA s u d J e p R B o b c r O r1 r2 r3 r4
    (j₁:=p.ord f) (j₂:=p.ord f) (j₃:=p.ord f) (j₄:=p.ord f) (by omega)
   exact u2W s u A p C B o (o.div C) P G H I K (by omega)
  refine⟨fun h=> ⟨(M (by omega)).1.weaken (by omega),(M (by omega)).2.weaken (by omega)⟩,
   fun h=> ⟨(M (by omega)).1.weaken (by omega),(M (by omega)).2.weaken (by omega)⟩,?_⟩
  intro so
  by_cases hp:1≤ p.ord A
  ·exact⟨(n hp).1.weaken (by omega),(n hp).2⟩
  have az:p.ord A=0:=by omega
  obtain⟨y,iy⟩:=u1z (u4r hc.split ns) (g s u)⁻¹
  have U:g y u≠0:=by rw[←iy];exact inv_ne_zero B
  have S:g s u*g y u=1:=by rw[←iy,mul_inv_cancel₀ B]
  have yo:p.ord (g y u)=1:=by
   have:=p.mul B U
   rw[S,aO1] at this
   omega
  obtain⟨r1,r2,r3,r4⟩:=p.umY d hc ht Q (g y u) (Or.inr (by omega))
  obtain⟨G,H,I,K⟩:=aIA y u d J e p R U o b c r O r1 r2 r3 r4
   (j₁:= -1) (j₂:= -1) (j₃:= -1) (j₄:= -1) (by omega)
  have D (t:F) (k:ℕ) (h:p.lb (A^k*t/g y u) (-1)):p.lb t 0:=by
   by_cases zero:t=0
   ·exact Or.inl zero
   have av:=pow_ne_zero k hn
   have h':=h.resolve_left (div_ne_zero (mul_ne_zero av zero) U)
   rw[p.div (mul_ne_zero av zero) U,p.mul av zero,p.pow hn,az,yo] at h'
   right;omega
  apply izD s u d p du C T B a0 y S U yo (P.weaken so.ge)
  ·apply D _ 1
   rw[pow_one]
   exact G
  ·exact D _ 3 H
  ·exact D _ 4 I
  ·exact D _ 7 K
 refine⟨?_,fun q=> ⟨N.2.resolve_left q,fun h=> (n (by omega)).2.resolve_left q,
  fun x=> ⟨fun y=> ((l x).1 y).2.resolve_left q,fun y=> ((l x).2.1 y).2.resolve_left q,
   fun y=> ((l x).2.2 y).2.resolve_left q⟩,fun h=> False.elim (mm h)⟩⟩
 intro q
 by_cases z0:z=0
 ·rw[z0,mul_zero,sub_zero]
  exact⟨⟨N.1.resolve_left q,fun h=> (n (by omega)).1.resolve_left q,
   fun x=> ⟨fun y=> ((l x).1 y).1.resolve_left q,fun y=> ((l x).2.1 y).1.resolve_left q,
    fun y=> ((l x).2.2 y).1.resolve_left q⟩,fun h=> False.elim (mm h)⟩,fun _ h=> by omega⟩
 obtain⟨G,H,I,K⟩:=aIA s u d J e p R B o b c r L V W i a4
  (j₁:=2*z-1) (j₂:=3*z-1) (j₃:=4*z-1) (j₄:=5*z-1) (by omega)
 have wa:=(u2W s u A p C B o (o.div C) P G H I K
  (v:=6*z+min 0 (p.ord f)-2) (w:=0) (by omega)).1.resolve_left q
 have j (h:m=0):=(u2W s u A p C B o (o.div C) P G H I K
  (v:=6*z+min 0 (p.ord f)) (w:=0) (by omega)).1.resolve_left q
 unfold A at wa j
 exact⟨⟨by omega,fun _=> by omega,fun x=> by have:=j x;omega,
  fun h=> False.elim (mm h)⟩,fun x _=> by have:=j x;omega⟩
end
end KO
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
namespace Ra
open KO
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma fs0 (p:ael E)
  (h:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (c:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:agc E) (J e:F[X]) (j:φ J≠0) (f:φ e≠0)
  (k:g s (φ J/φ e)≠0) (P:ℤ)
  (l:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (cap:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (akQ s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u))/\p.lb (arl s u A) (-6*P):=by
 have n:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have o:p.ord (φ X)= -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.aCG J e]
 have m:p.ord (φ J/φ e) ≤0:=by rw[p.div j f,c,c];omega
 apply lU6 s (φ J/φ e) d (φ J) (φ e) p (N.u9J h) n o
  (mul_div_cancel₀ _ f) (div_ne_zero j f) k m l (by omega)
 ·exact Or.inr (c e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
lemma fq9 (p:ael E)
  (l:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (w:φ J≠0) (t:φ e≠0)
  (H:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (S:∀ z:E,z^2≠φ J/φ e)
  (M:g s (φ J/φ e)≠0) (G:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (V:f≠0) (W:f+1≠0) (R:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (akQ s u A≠0->KO.Local .psi m (p.ord f) (p.ord (f+1)) (p.ord (akQ s u A)-6*p.ord (φ e)) ∧
   (m=0->0< p.ord (φ e)->min 0 (p.ord f)≤ p.ord (akQ s u A)-6*p.ord (φ e))) ∧
  (raw s u=0->arl s u A≠0->KO.Local .aux m (p.ord f) (p.ord (f+1)) (p.ord (arl s u A))) ∧
  (alt s u=0->m=1->p.ord f≠6):=by
 dsimp only
 by_cases B:p.ord (φ J)=1
 ·obtain⟨T,us,_⟩:=(N.uye p l x k s J e w t H M).2.2.2.2.2.2 B (G B)
  have r:=iBx p s (φ J/φ e) (div_ne_zero w t) us M H T V W R S
  rw[B,G B,mul_zero,sub_zero]
  exact⟨fun i=> ⟨r.1 i,fun h=> by omega⟩,r.2.1,fun v _=> r.2.2 v⟩
 classical
 have K:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have L:p.ord (φ (X-C x))=1:=by
  rw[k,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0≤p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
 have n:p.lb (φ e) 0:=Or.inr (j _)
 have I:=p.umY d (N.ulb l x) K L (φ J) (Or.inr (j _))
 have o:=p.umY d (N.ulb l x) K L (φ e) n
 have D:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((n.mul hx).weaken (by decide)).add ((D.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d n o.1 o.2.1 o.2.2.1 (q I.1 o.1)
  (q I.2.1 o.2.1) (q I.2.2.1 o.2.2.1) (q I.2.2.2 o.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 have mt:=p.mul w t
 rw[← map_mul] at mt
 have Q:=(p.aES d (N.ulb l x) K (Or.inl L)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at Q
 have wa:=Q.resolve_left H
 have z0:=j e
 have P:p.ord (φ J)-1≤p.ord (φ ((J*e).derivative)):=by omega
 have U:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[R]
  exact div_div_cancel₀ (div_ne_zero w t)
 rw[←N.aCG] at H P
 have O:=j ((J*e).derivative)
 rw[←N.aCG] at O
 have m:=lOU s (φ J/φ e) d (φ J) (φ e) p (N.ulb l x) K L
  (mul_div_cancel₀ _ t) (div_ne_zero w t) du M U S H (j J) z0 rfl
  (p.div w t) O P (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide)) B (p.ord (f+1))
 rw[N.aCG] at m
 exact⟨m.1,fun _=> m.2,fun _ h=> False.elim (B h)⟩
end Ra
end
end
section
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
structure Weight where
 A:ℤ
 B:ℤ
 C:ℤ
 D:ℤ
 F:ℤ
 E:ℤ
 L:ℤ
 X:ℤ
 V:ℤ
 T:ℤ
 P:ℤ
 I:ℤ
 N:ℤ
 J:ℤ
 S:ℤ
def Weight.score (t:Weight) (K r w G e c Λ X V z v i b a S:ℤ):ℤ:=
 t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*Λ+t.X*X+t.V*V+
  t.T*z-t.P*v+t.I*i-t.N*b+t.J*a+t.S*S
inductive asN where
 | Cl | Si | h64 | h128 | h512 | sp
def asN.bound (t:asN) (H:ℤ):Prop:=
 match t with
 | .Cl=> H=16
 | .Si=> H=32
 | .h64=> H=64
 | .h128=> H=128\/H=256
 | .h512=> 512≤ H
 | .sp=> H=512
inductive Method where
 | simple | psi0 | psi1 | aux | skip
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
namespace jY
end jY
end
section
inductive aqK (degR zDen degK degU Qk nLow nOne nThree:ℚ):Prop where
 | low0 (b0:4*zDen+32≤Qk)
   (row:580*524288+332*zDen+154*Qk+1164*nThree+1324*nOne≤240*degK+516*degU+292*degR+2608*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | low1 (b0:4*zDen+32≤Qk)
   (row:568*524288+432*zDen+176*Qk+1164*nThree+1324*nOne≤240*degK+508*degU+304*degR+2608*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | skip (b0:4*zDen+64≤Qk)
   (row:572*524288-32*zDen+300*Qk+1164*nThree≤194*degK+600*degU+444*degR+1312*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4316ZOpenm0 (b0:4*zDen+32≤Qk)
   (row:1189089024+1424*zDen+1006*Qk+4684*nThree+5192*nOne≤822*degK+2312*degU+580*degR+10388*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432PsiMidm0 (b0:4*zDen+64≤Qk) (b1:Qk≤15104)
   (row:44265159168+64248*zDen+29145*Qk+177096*nThree+194136*nOne≤34632*degK+79044*degU+41280*degR+388380*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432PsiMidm1 (b0:4*zDen+64≤Qk) (b1:Qk≤15104)
   (row:44265159168+32280*zDen+29145*Qk+177096*nThree+194136*nOne≤42624*degK+63060*degU+25296*degR+388380*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432AuxMidm0 (b0:4*zDen+64≤Qk) (b1:Qk≤15104)
   (row:44368573440+33384*zDen+26193*Qk+177096*nThree+194136*nOne≤41232*degK+66012*degU+26712*degR+388548*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432PsiBigm0 (b0:4*zDen+64≤Qk) (b1:15104≤Qk)
   (row:28422773888+41832*zDen+91715*Qk+118064*nThree+129428*nOne≤22672*degK+53508*degU+27460*degR+258904*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432PsiBigm1 (b0:4*zDen+64≤Qk) (b1:15104≤Qk)
   (row:28422773888+19976*zDen+91715*Qk+118064*nThree+129428*nOne≤28136*degK+42580*degU+16532*degR+258904*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4432AuxBigm0 (b0:4*zDen+64≤Qk) (b1:15104≤Qk)
   (row:14170494592+14584*zDen+47234*Qk+59032*nThree+64712*nOne≤13928*degK+21572*degU+10576*degR+129452*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464PsiMidm0 (b0:4*zDen+128≤Qk) (b1:Qk≤7808)
   (row:44188893696+62544*zDen+28982*Qk+177096*nThree+194136*nOne≤34536*degK+79164*degU+42288*degR+388308*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464PsiMidm1 (b0:4*zDen+128≤Qk) (b1:Qk≤7808)
   (row:44188893696+27312*zDen+28982*Qk+177096*nThree+194136*nOne≤43344*degK+61548*degU+24672*degR+388308*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464AuxMidm0 (b0:4*zDen+128≤Qk) (b1:Qk≤7808)
   (row:44190860544+41772*zDen+23012*Qk+177096*nThree+194136*nOne≤43320*degK+61644*degU+31056*degR+388356*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464PsiBigm0 (b0:4*zDen+128≤Qk) (b1:7808≤Qk)
   (row:144406550784+212624*zDen+457411*Qk+590328*nThree+647140*nOne≤114794*degK+264448*degU+134728*degR+1294312*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464PsiBigm1 (b0:4*zDen+128≤Qk) (b1:7808≤Qk)
   (row:144406550784+100048*zDen+457411*Qk+590328*nThree+647140*nOne≤142938*degK+208160*degU+78440*degR+1294312*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P4464AuxBigm0 (b0:4*zDen+128≤Qk) (b1:7808≤Qk)
   (row:28856987392+28136*zDen+94064*Qk+118064*nThree+129428*nOne≤28424*degK+41956*degU+20128*degR+258856*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128PsiMidm0 (b0:4*zDen+256≤Qk) (b1:Qk≤4096)
   (row:20605493561600+29977200*zDen+13698220*Qk+82646000*nThree+90599600*nOne≤16108000*degK+36944400*degU+19093200*degR+181199200*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128PsiMidm1 (b0:4*zDen+256≤Qk) (b1:Qk≤4096)
   (row:20605493561600+14054000*zDen+13698220*Qk+82646000*nThree+90599600*nOne≤20088800*degK+28982800*degU+11131600*degR+181199200*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128AuxMidm0 (b0:4*zDen+256≤Qk) (b1:Qk≤4096)
   (row:14723647629600+7121200*zDen+10294852*Qk+59032800*nThree+64714000*nOne≤12621600*degK+24165200*degU+8452800*degR+129436000*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128PsiBigm0 (b0:4*zDen+256≤Qk) (b1:4352≤Qk)
   (row:145682551296+213372*zDen+456527*Qk+590328*nThree+647140*nOne≤115496*degK+263044*degU+134844*degR+1294312*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128PsiBigm1 (b0:4*zDen+256≤Qk) (b1:4352≤Qk)
   (row:145682551296+98940*zDen+456527*Qk+590328*nThree+647140*nOne≤144104*degK+205828*degU+77628*degR+1294312*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44128AuxBigm0 (b0:4*zDen+256≤Qk) (b1:4352≤Qk)
   (row:58198806016+57200*zDen+188180*Qk+236132*nThree+258856*nOne≤57116*degK+83372*degU+40312*degR+517712*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiOnem0 (b0:4*zDen+512≤Qk) (b1:Qk=512) (b2:zDen=0)
   (row:58796810304+85172*zDen+182145*Qk+236132*nThree+258856*nOne≤46192*degK+105220*degU+54612*degR+517712*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiOnem1 (b0:4*zDen+512≤Qk) (b1:Qk=512) (b2:zDen=0)
   (row:58796810304+38708*zDen+182145*Qk+236132*nThree+258856*nOne≤57808*degK+81988*degU+31380*degR+517712*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxOnem0 (b0:4*zDen+512≤Qk) (b1:Qk=512) (b2:zDen=0)
   (row:205946047516+7200*zDen+609751*Qk+826460*nThree+905996*nOne≤152352*degK+386972*degU+102724*degR+1812064*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiTwom0 (b0:4*zDen+512≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:58746619904+85172*zDen+182145*Qk+236132*nThree+258856*nOne≤46192*degK+105220*degU+54612*degR+517712*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiTwom1 (b0:4*zDen+512≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:58746619904+38708*zDen+182145*Qk+236132*nThree+258856*nOne≤57808*degK+81988*degU+31380*degR+517712*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxTwom0 (b0:4*zDen+512≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:205822115328+7200*zDen+609751*Qk+826460*nThree+905996*nOne≤152352*degK+386972*degU+102724*degR+1812064*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiThreem0 (b0:4*zDen+512≤Qk) (b1:Qk=1536) (b2:zDen=256)
   (row:146629278976+214724*zDen+456483*Qk+590328*nThree+647140*nOne≤114064*degK+265892*degU+136680*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiThreem1 (b0:4*zDen+512≤Qk) (b1:Qk=1536) (b2:zDen=256)
   (row:146629278976+101668*zDen+456483*Qk+590328*nThree+647140*nOne≤142328*degK+209364*degU+80152*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxThreem0 (b0:4*zDen+512≤Qk) (b1:Qk=1536) (b2:zDen=256)
   (row:29351207296+15836*zDen+90680*Qk+118064*nThree+129428*nOne≤25474*degK+47856*degU+17224*degR+258856*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiFourm0 (b0:4*zDen+512≤Qk) (b1:Qk=2048)
   (row:146483355776+214724*zDen+456483*Qk+590328*nThree+647140*nOne≤114064*degK+265892*degU+136680*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiFourm1 (b0:4*zDen+512≤Qk) (b1:Qk=2048)
   (row:146483355776+101668*zDen+456483*Qk+590328*nThree+647140*nOne≤142328*degK+209364*degU+80152*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxFourm0 (b0:4*zDen+512≤Qk) (b1:Qk=2048)
   (row:29323938496+15836*zDen+90680*Qk+118064*nThree+129428*nOne≤25474*degK+47856*degU+17224*degR+258856*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiFivem0 (b0:4*zDen+512≤Qk) (b1:Qk=2560) (b2:zDen=512)
   (row:146220694016+214724*zDen+456483*Qk+590328*nThree+647140*nOne≤114064*degK+265892*degU+136680*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiFivem1 (b0:4*zDen+512≤Qk) (b1:Qk=2560) (b2:zDen=512)
   (row:146220694016+101668*zDen+456483*Qk+590328*nThree+647140*nOne≤142328*degK+209364*degU+80152*degR+1294296*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxFivem0 (b0:4*zDen+512≤Qk) (b1:Qk=2560) (b2:zDen=512)
   (row:29274854656+15836*zDen+90680*Qk+118064*nThree+129428*nOne≤25474*degK+47856*degU+17224*degR+258856*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiBigm0 (b0:4*zDen+512≤Qk) (b1:3072≤Qk)
   (row:58486872064+86012*zDen+182749*Qk+236132*nThree+258856*nOne≤45560*degK+106492*degU+54304*degR+517720*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256PsiBigm1 (b0:4*zDen+512≤Qk) (b1:3072≤Qk)
   (row:58486872064+40860*zDen+182749*Qk+236132*nThree+258856*nOne≤56848*degK+83916*degU+31728*degR+517720*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44256AuxBigm0 (b0:4*zDen+512≤Qk) (b1:3072≤Qk)
   (row:58509908992+32624*zDen+181688*Qk+236132*nThree+258856*nOne≤50888*degK+95916*degU+34612*degR+517800*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiOnem0 (b0:4*zDen+1024≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:293641664804+429628*zDen+912896*Qk+1180660*nThree+1294280*nOne≤228968*degK+530124*degU+272156*degR+2588616*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiOnem1 (b0:4*zDen+1024≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:293641664804+202972*zDen+912896*Qk+1180660*nThree+1294280*nOne≤285632*degK+416796*degU+158828*degR+2588616*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512AuxOnem0 (b0:4*zDen+1024≤Qk) (b1:Qk=1024) (b2:zDen=0)
   (row:881110833260+35624*zDen+2614849*Qk+3541980*nThree+3882840*nOne≤655128*degK+1653796*degU+432384*degR+7765728*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiTwom0 (b0:4*zDen+1024≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:293137777664+429628*zDen+912896*Qk+1180660*nThree+1294280*nOne≤228968*degK+530124*degU+272156*degR+2588616*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiTwom1 (b0:4*zDen+1024≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:293137777664+202972*zDen+912896*Qk+1180660*nThree+1294280*nOne≤285632*degK+416796*degU+158828*degR+2588616*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512AuxTwom0 (b0:4*zDen+1024≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:880058024960+35624*zDen+2614849*Qk+3541980*nThree+3882840*nOne≤655128*degK+1653796*degU+432384*degR+7765728*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiBigm0 (b0:4*zDen+1024≤Qk) (b1:3072≤Qk)
   (row:146124224512+214268*zDen+456371*Qk+590328*nThree+647140*nOne≤114432*degK+265196*degU+135972*degR+1294336*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512PsiBigm1 (b0:4*zDen+1024≤Qk) (b1:3072≤Qk)
   (row:146124224512+99484*zDen+456371*Qk+590328*nThree+647140*nOne≤143128*degK+207804*degU+78580*degR+1294336*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P44512AuxBigm0 (b0:4*zDen+1024≤Qk) (b1:3072≤Qk)
   (row:204606013440+124112*zDen+638498*Qk+826460*nThree+905996*nOne≤181360*degK+328924*degU+124152*degR+1812032*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P441024PsiOnem0 (b0:4*zDen+2048≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:205118956428+299824*zDen+638637*Qk+826460*nThree+905996*nOne≤160440*degK+370820*degU+190880*degR+1812088*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P441024PsiOnem1 (b0:4*zDen+2048≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:205118956428+139184*zDen+638637*Qk+826460*nThree+905996*nOne≤200600*degK+290500*degU+110560*degR+1812088*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
 | P441024AuxOnem0 (b0:4*zDen+2048≤Qk) (b1:Qk=2048) (b2:zDen=0)
   (row:293412639772+10432*zDen+871434*Qk+1180660*nThree+1294280*nOne≤217872*degK+552348*degU+144664*degR+2588648*nLow):aqK degR zDen degK degU Qk nLow nOne nThree
