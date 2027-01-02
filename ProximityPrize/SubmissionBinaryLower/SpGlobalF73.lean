import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SpLocalF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
def cbk(z y j S:ℚ):Prop:=
 ∃d:ℚ,(128<=d/\(y<=4*z+4095\/4*z+4097<=y\/y<=4096\/9216<=y\/4096<=d\/25*j<=12*y))/\2*S+5*d<=28*z+5*(y-4*z)/\a5L z y j d
def Save86(z y j S:ℚ):Prop:=
 (y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4*S+110592<=24*(4*z+y)\/256*j<=84*y+1023) /\ (y<=4*z+16383\/18688<=y\/4*S+98304<=24*(4*z+y)\/3*j<=y)
lemma save86{H z y j d S:ℤ}
 (c:min H 2048=64->DE.umB.Cases z y j d)
 (p:4*S<=24*(8*z+(y-4*z-d)))(n:min H 2048=64):
 Save86 z y j S:=by
 have e:=c n
 have g:=e.2.2.1.2
 have f:=e.2.2.2.2.1
 constructor
 ·exact_mod_cast (show y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4*S+110592<=24*(4*z+y)\/256*j<=84*y+1023 by clear*-g p;omega)
 ·exact_mod_cast (show y<=4*z+16383\/18688<=y\/4*S+98304<=24*(4*z+y)\/3*j<=y by clear*-f p;omega)
lemma lower86(f:ℕ->ℤ)(y z t:ℤ)(nn:0<=t)(bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608∨k=2560->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d:=by
 obtain⟨d,dn,Tj,ok,top,ex⟩:=jaG f y z t nn bound cap
 by_cases h:d<4608/\4*z+4608<=y/\(∀i,f i<=8*z+(y-4*z-4608))
 ·refine⟨4608,by decide,by omega,h.2.2,?_,by omega⟩
  intro k a b c;omega
 by_cases a:d<2560∧4*z+2560<=y∧(∀i,f i<=8*z+(y-4*z-2560))
 ·refine⟨2560,by decide,by omega,a.2.2,?_,by omega⟩
  rintro k (t|rfl|rfl) b c
  ·exact (top k t b c).trans a.1.le
  ·exact False.elim (h ⟨by omega,b,c⟩)
  ·exact le_rfl
 refine⟨d,dn,Tj,ok,?_,ex⟩
 rintro k (a'|rfl|rfl) b c
 ·exact top k a' b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
 ·by_contra! bd;exact a ⟨bd,b,c⟩
def uiR(m:TU)(P:ℤ)(db dt back δ R z K U y e b v a lI sp:ℚ)(heavy:ℚ:=0):Prop:=
 ∃j c x S:ℚ,LN P z y j c x/\aNE m z y (8*z+2*K-4*U-4*R) S /\
  ((((P=32->m=.p->8*z+2*K-4*U-4*R<0->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y\/2*S+20480<=28*z+5*(y-4*z)) /\
     (P=64->m=.p->8*z+2*K-4*U-4*R<0->cbk z y j S)) /\
    (P=128->m=.p->8*z+2*K-4*U-4*R<0->2*S+1280<=28*z+5*(y-4*z)) /\
    (P=256->m=.a->2*S+2560<=36*z+5*(y-4*z))) /\
   (P=256->m=.p->8*z+2*K-4*U-4*R<0->2*S+2560<=28*z+5*(y-4*z)) /\
   (P=32->dAZ z y j c) /\ (P=64->m=.f->Save86 z y j S)) /\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z))) /\
  (∀ d:jA,u9U m P d->0<=d.total P db dt (back+lI) δ R z K U y e b v a j c x S) /\
  ((∀ d:jA,oU m P d->0<=d.total P db dt back δ R z K U y e b v a j c x S) /\
   (∀ (d:jA)(c79:ℤ),aSr m P d c79->0<=d.total P db dt back δ R z K U y e b v a j c x S+c79*heavy)) /\
  ∀ (d:jA)(u73:ℤ),0<=d.n->0<=d.p->0<=d.l->adu m P d u73 ->
    0<=d.total P db dt back δ R z K U y e b v a j c x S+u73*sp
lemma uiR.dHw{m:TU}{P:ℤ}{db dt back δ R z K U y d b v a lI sp heavy:ℚ}
 (w:uiR m P db dt back δ R z K U y d b v a lI sp heavy):
 flx m P db dt back δ R z K U y d b v a lI:=by
 obtain⟨j,c,x,S,band,kO,_,extra,pb,⟨p,_⟩,_⟩:=w
 exact⟨j,c,x,S,band,kO,extra,pb,p⟩
lemma l0C{P H db dt back δ R z K U y e b v a j c x S k i p L:ℤ}
  (r:2*k=K)(q:i<=e)(u:p<=back)(s:L<=-P)
  (w:ubJ P H)
  (d:jA)(g sp:ℤ)(t:0<=d.n)(m:0<=d.p)(o:0<=d.l)
  (h:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+g*sp):
  0<=d.total P db dt back δ R z K U y e b v a j c x S+(g:ℚ)*(sp:ℚ):=by
 have A:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left s o
 have B:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v e back (2*δ) z (-P) x S j+g*sp:=by
  unfold jA.val at h ⊢
  linarith only[h,A,mul_le_mul_of_nonneg_left q t,mul_le_mul_of_nonneg_left u m]
 have f:=Int.cast_le (R:=ℚ) |>.mpr B
 unfold jA.val at f
 unfold jA.total
 push_cast at f
 rw[<- r,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact f
lemma hDU{m:TU}{H db dt back δ R z K U y Q b v a j c x S k i p L w paid sp heavy:ℤ}(we:paid<=back+w)
  (I:DE.bGN H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)(dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x)
  (hk:2*k=K)(G:i<=Q)(hp:p<=back)(hl:L<=-H)
  (kO:aNE m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (wf:min H 2048=32->m=.p->8*z+2*K-4*U-4*R<0->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y\/2*S+20480<=28*z+5*(y-4*z))
  (t:min H 2048=64->m=.p->8*z+2*K-4*U-4*R<0->cbk z y j S)
  (o:min H 2048=128->m=.p->8*z+2*K-4*U-4*R<0->2*S+1280<=28*z+5*(y-4*z))
  (q:min H 2048=256->m=.a->2*S+2560<=36*z+5*(y-4*z))
  (s:min H 2048=256->m=.p->8*z+2*K-4*U-4*R<0->2*S+2560<=28*z+5*(y-4*z))
  (J:m=.f->4*S+48*H<=24*(8*z+(y-4*z)))
  (mid86:min H 2048=32->dAZ z y j c)
  (sf86:min H 2048=64->m=.f->Save86 z y j S)
  (wg:∀(P:ℤ)(d:jA),ubJ P H->oU m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (D:∀(P:ℤ)(d:jA)(r:ℤ),ubJ P H->aSr m P d r ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+r*heavy)
  (E:∀(P:ℤ)(d:jA)(u:ℤ),ubJ P H->0<=d.n->0<=d.p->0<=d.l->adu m P d u ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u*sp)
  (wc:∀(P:ℤ)(d:jA),ubJ P H->u9U m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j):
  uiR m (min H 2048) db dt back δ R z K U y Q b v a w sp heavy:=by
 have g:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine⟨j,c,x,S,eAU I extra zn mn cc xx dz dy dc dx,kO,⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,mid86,sf86⟩,?_,?_,⟨?_,?_⟩,?_⟩
 ·intro A M C wd lo G
  exact_mod_cast wf A M (by exact_mod_cast C) (by exact_mod_cast wd) (by exact_mod_cast lo) (by exact_mod_cast G)
 ·intro O W wa
  exact t O W (by exact_mod_cast wa)
 ·intro T F wb
  exact_mod_cast o T F (by exact_mod_cast wb)
 ·intro N V
  exact_mod_cast q N V
 ·intro B M C
  exact_mod_cast s B M (by exact_mod_cast C)
 ·intro M
  have f:=J M
  have fm:min H 2048<=H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048<=24*(8*z+(y-4*z)) by omega)
 ·intro d e
  have h:=l0x hk G we ll g d e (wc _ d g e)
  rw[Int.cast_add] at h
  exact h
 ·intro d e
  exact fs2 hk G hp (.inl ll) g d e (wg _ d g e)
 .intro d r ok
  exact f8E hk G hp ll g d r heavy ok.1 ok.2.1 ok.2.2.1 (D _ d r g ok)
 ·intro d u hn hb hd hv
  exact l0C hk G hp ll g d u sp hn hb hd (E _ d u g hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
def dg8(db dt back δ d l c e h j k b a:ℚ)(lI:ℚ:=0)(o:ℚ:=0)(n:ℚ:=0):Prop:=
 (hCN db dt back δ d l c e h j k b /\
  flk 16 db dt back δ d l c e h j k b a lI o n) \/
  (∃ (m:TU)(P:ℤ),m≠.even/\uwV P/\(m=.f->P≠128) /\
  (m=.g->hCR P db dt back δ d l c e h j k b /\
   flk P db dt back δ d l c e h j k b a lI o n) /\
  upH m P db dt back δ d l c e h j k b a /\
  (m≠.g->uiR m P db dt back δ d l c e h j k b a lI o n))
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.ucl
open jZ
def k3I(x:ℕ->ℚ)(z db dt back δ:ℚ)(lI:ℚ:=0)(a:ℚ:=0):Prop:=
 ((ufj x/\afU x/\jY.dg8 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) a) \/
 (upy x/\uo1 x/\u9V x z db dt back δ)) \/
 (ufj x/\afU x/\(jY.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) a \/
  jY.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) a))
