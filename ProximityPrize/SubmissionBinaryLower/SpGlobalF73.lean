import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SpLocalF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def ReducedCash79(z y j S:ℚ):Prop:=
 ∃d:ℚ,(128<=d/\(y<=4*z+4095\/4*z+4097<=y\/y<=4096\/9216<=y\/4096<=d\/25*j<=12*y))/\2*S+5*d<=28*z+5*(y-4*z)/\Cuts72 z y j d
def uiR(m:Mode53)(P:ℤ)(db dt back δ R z K U y low b v a boost sp:ℚ)(heavy:ℚ:=0):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S /\
  ((((P=32->m=.p->8*z+2*K-4*U-4*R<0->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y\/2*S+20480<=28*z+5*(y-4*z)) /\
     (P=64->m=.p->8*z+2*K-4*U-4*R<0->ReducedCash79 z y j S)) /\
    (P=128->m=.p->8*z+2*K-4*U-4*R<0->2*S+1280<=28*z+5*(y-4*z)) /\
    (P=256->m=.a->2*S+2560<=36*z+5*(y-4*z))) /\
   (P=256->m=.p->8*z+2*K-4*U-4*R<0->2*S+2560<=28*z+5*(y-4*z))) /\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z))) /\
  (∀ d:Line53,u9U m P d->0<=d.total P db dt (back+boost) δ R z K U y low b v a j c x S) /\
  ((∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S) /\
   (∀ (d:Line53)(c79:ℤ),ub79 m P d c79->0<=d.total P db dt back δ R z K U y low b v a j c x S+c79*heavy)) /\
  ∀ (d:Line53)(u73:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 m P d u73 ->
    0<=d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem uiR.plainB{m:Mode53}{P:ℤ}{db dt back δ R z K U y low b v a boost sp heavy:ℚ}
 (w:uiR m P db dt back δ R z K U y low b v a boost sp heavy):
 uARa m P db dt back δ R z K U y low b v a boost:=by
 obtain⟨j,c,x,S,band,fee,_,extra,pb,⟨p,_⟩,_⟩:=w
 exact⟨j,c,x,S,band,fee,extra,pb,p⟩
theorem uCSz{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(u73 sp:ℤ)(hn:0<=d.n)(hb:0<=d.p)(hd:0<=d.l)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uAo2{m:Mode53}{H db dt back δ R z K U y low b v a j c x S k i p L lift paid sp heavy:ℤ}(inc:paid<=back+lift)
  (caps:ucG.Joint53 H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)(dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x)
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-H)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (p78:min H 2048=32->m=.p->8*z+2*K-4*U-4*R<0->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y\/2*S+20480<=28*z+5*(y-4*z))
  (pc64x79:min H 2048=64->m=.p->8*z+2*K-4*U-4*R<0->ReducedCash79 z y j S)
  (pa128x79:min H 2048=128->m=.p->8*z+2*K-4*U-4*R<0->2*S+1280<=28*z+5*(y-4*z))
  (pa256x79:min H 2048=256->m=.a->2*S+2560<=36*z+5*(y-4*z))
  (p462x79:min H 2048=256->m=.p->8*z+2*K-4*U-4*R<0->2*S+2560<=28*z+5*(y-4*z))
  (ffee:m=.f->4*S+48*H<=24*(8*z+(y-4*z)))
  (sum:∀(P:ℤ)(d:Line53),ubJ P H->ub6 m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sum79:∀(P:ℤ)(d:Line53)(c79:ℤ),ubJ P H->ub79 m P d c79 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+c79*heavy)
  (sumSp:∀(P:ℤ)(d:Line53)(u73:ℤ),ubJ P H->0<=d.n->0<=d.p->0<=d.l->RulesSp73 m P d u73 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u73*sp)
  (sumB:∀(P:ℤ)(d:Line53),ubJ P H->u9U m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j):
  uiR m (min H 2048) db dt back δ R z K U y low b v a lift sp heavy:=by
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩,?_,?_,⟨?_,?_⟩,?_⟩
 ·intro lev78 hm neg gap lo hi
  exact_mod_cast p78 lev78 hm (by exact_mod_cast neg) (by exact_mod_cast gap) (by exact_mod_cast lo) (by exact_mod_cast hi)
 ·intro lc79 mc79 nc79
  exact pc64x79 lc79 mc79 (by exact_mod_cast nc79)
 ·intro lp79 mp79 np79
  exact_mod_cast pa128x79 lp79 mp79 (by exact_mod_cast np79)
 ·intro la79 ma79
  exact_mod_cast pa256x79 la79 ma79
 ·intro lev79 hm neg
  exact_mod_cast p462x79 lev79 hm (by exact_mod_cast neg)
 ·intro hm
  have f:=ffee hm
  have fm:min H 2048<=H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048<=24*(8*z+(y-4*z)) by omega)
 ·intro d eligible
  have h:=uCSu hk hi inc ll lev d eligible (sumB _ d lev eligible)
  rw[Int.cast_add] at h
  exact h
 ·intro d eligible
  exact uAh1 hk hi hp (.inl ll) lev d eligible (sum _ d lev eligible)
 .intro d c79 ok
  exact cast79 hk hi hp ll lev d c79 heavy ok.1 ok.2.1 ok.2.2.1 (sum79 _ d c79 lev ok)
 ·intro d u73 hn hb hd hv
  exact uCSz hk hi hp ll lev d u73 sp hn hb hd (sumSp _ d u73 lev hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def uADF(db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ)(boost:ℚ:=0)(sp:ℚ:=0)(heavy:ℚ:=0):Prop:=
 (uAYj db dt back δ degR zDen degK degU degY nLow nOne nThree /\
  uADP 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp heavy) \/
  (∃ (m:Mode53)(P:ℤ),m≠.even/\uwV P/\(m=.f->P≠128) /\
  (m=.g->uAYs P db dt back δ degR zDen degK degU degY nLow nOne nThree /\
   uADP P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp heavy) /\
  upH m P db dt back δ degR zDen degK degU degY nLow nOne nThree a /\
  (m≠.g->uiR m P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp heavy))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
def uAZH(x:ℕ->ℚ)(z db dt back δ:ℚ)(boost:ℚ:=0)(heavy:ℚ:=0):Prop:=
 ((ufj x/\lossE x/\ubf.uADF db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy) \/
 (upy x/\uo1 x/\u9V x z db dt back δ)) \/
 (ufj x/\lossE x/\(ubf.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy \/
  ubf.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy))
end ProximityPrize.SubmissionBinaryLower.ucl
