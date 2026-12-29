import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure ubf.Place53 (k r w a e G C v i b p T u:ℤ):Prop where
 basic:0<=r/\-i<=k/\2*w-r-6*i<=4*k
 lead:0<=a
 src:e=0\/e=1
 par:(r-e)%2=0
 low:0<=i/\0<=v/\i+v<=1
 three:v=1->a=1/\w+4<=2*k/\1<=r
 so:4*v-3*i+b<=2*k-w
 zero:G=0->Zero53 k r e w v i
 pos:0<G->i+v<=e/\2*C<=r+i
 far:0<G->G<=C->2*G-i<=r/\w<=r
 near:0<G->C<G->k=r-w->3*w<=2*r+3*i-4*v/\(v=1->2<=r)
 peak:16<=G->r<w->(a+2*G-w-r<=0\/r+i<w)->
  w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2
 pay:Reserve53 k r w e v i a G p T u
theorem ubf.Place53.frame {k r w a e G C v i b p T u H c z L xT:ℤ}
 (q:Place53 k r w a e G C v i b p T u)
 (hH:16<=H) (h16:16∣H) (hg:H∣G) (hc:c=G-H*((G/H)%2)) (cn:0<=c)
 (b0:0<=b) (bi:b<=i) (zn:0<=z) (ln: -H<=L) (xn: -2*H<=xT) (lim:a<=2*r+i+1):
 uba k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain ⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact ⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.lead,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,h16,q.pay,lim⟩
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure RulesB72 (m:Mode53) (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  Zero53 k r e w v i->m.zero H (k-r+w) z L xT yT->
  0<=d.price k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r)->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))->
  m.far H (k-r+w) G a k r w i xT yT->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L->-H<=xT->
  Near m.spec G H a r w i L xT yT->0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
structure Band53 (P:ℤ) (z y j c x:ℚ):Prop where
 g2Rank16:P=16->
  (17248<=y\/y<4500\/4096*j<=2097152+2131*y)/\
  (15232<=y\/448*j<=2097152+199*y)/\
  (36000<=y\/y<17248\/576*j<=2097152+265*y)
 joint64_35_coarse:P=64->4*z+8192<=y\/y=4*z+1024\/y=4*z+2048\/y=4*z+4096\/896*j<=1048576+263*y
 joint64_35:P=64->4*z+16640<=y\/
  (y=4*z+16384/\16640<=y)\/
  32768<=y\/
  896*j<=1048576+263*y\/
  (y=4*z+2048/\3840*j<=6291456+813*y)\/
  ((y=4*z+4096\/4*z+8192<=y)/\1408*j<=2097152+395*y)\/
  (y=4*z+8192/\12288<=y/\1792*j<=6291456+277*y)
 joint32_g5:P=32->y<=16384\/32768<=y\/4*z+32768<=y\/704*j<=2097152+203*y\/
  (y=4*z+1024/\46*j<=115711+15*y)\/(y=4*z+8192/\100*j<=45*y)\/
  (y=4*z+16384/\(j<=y-15616\/13*j<=6*y\/11*j<=81919+y))\/
  (y=4*z+24576/\(9*j<=73727+y\/7*j<=57343+y))
 joint32_g5_sharp:P=32->y<=16384\/32768<=y\/4*z+32768<=y\/704*j<=2097152+203*y\/
  (y=4*z+1024/\46*j<=115711+15*y)\/(y=4*z+8192/\100*j<=45*y)\/
  (y=4*z+16384/\(j<=y-15616\/24*j+2049<=11*y\/64*j+26625<=30*y\/61*j+63489<=30*y\/11*j<=81919+y))\/
  (y=4*z+24576/\((y<=29183/\9*j<=73727+y)\/(29184<=y/\7*j<=57343+y)))
 beta128Gap:P=128->z<=1536\/1664<=z
 cash1024Gap:P=1024->c<=0\/2048<=c
 joint76x64k0:P=64->4*z+16384<=y\/1408*j<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*j<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint76x32k0:P=32->4*z+4096<=y\/704*j<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*j<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 joint76x256k0:P=256->(z=0\/1536<y\/j<=148)
 joint76x256k1:P=256->(z=0\/2560<y\/1023*j<=30783+93*y)
 joint76x256k2:P=256->(z=0\/3584<y\/1023*j<=30783+108*y)
 joint76x256k3:P=256->(z=0\/4608<y\/1023*j<=30783+123*y)
 zn:0<=z
 fine2048:2048<=P->2048*j<=524288+z
 fine512:512<=P->512*j<=524288+z
 fine256:256<=P->256*j<=524288+z
 fine:128<=P->128*j<=524288+z
 band66:P=32->y<=5504\/7424<y\/(5568<=y/\640*j<=2097152+261*y)
 price32x73:P=32->y<=7040\/32768<=y\/(20*j<=11*y/\(y<=15744\/128*j<=24576+65*y))
 sharp64:P=64->y<=9344\/32768<=y\/25*j<=13*y
 low6471:P=64->2304<y\/2*j<=y+8\/(768<=y/\256*j<=8768+129*y)
 price64:P=64->y<=2304\/32768<=y\/(20*j<=11*y/\(y<=9344\/25*j<=13*y)/\2432<=y/\256*j<=9258+132*y)
 rev32:P=32->18624<=y->19200<=y\/3*j<=16834+y
 mn:4*z+2*P<=y
 cap:j<=y
 cc:4*c<=4*z+y
 xx:4*x<=8*z+y
 p32:P=32->
  (64<=y/\y<=12736/\1152*j<=8388608+164*y)\/
  (12800<=y/\y<=14016/\896*j<=6291456+149*y)\/
  (14080<=y/\y<=15104/\640*j<=4194304+138*y/\z<=3744)\/
  (15168<=y/\y<=15744/\384*j<=2097152+131*y/\z<=3904)\/
  (15808<=y/\y<=18560/\3*j<=16819+y/\z<=4608)\/
  (18624<=y)
 p64:P=64->
  (y=128/\z=0/\c<=0/\x<=0)\/
  (y=256/\z=0/\c<=0)\/
  (384<=y/\y<=3072/\z<=704)\/
  (3200<=y/\y<=9344/\256*j<=8319+164*y)\/
  (9472<=y/\y<=10880/\3*j<=8319+y)\/
  (11008<=y)
 p128:P=128->
  (y=256/\j<=1/\z=0/\c<=0/\x<=0)\/
  (y=512/\j<=278/\z=0/\c<=0)\/
  (y=768/\j<=278)\/
  (1024<=y/\y<=3840/\2*j+160<=y)\/
  (4096<=y/\y<=6144/\2*j+z<=y+120/\z<=1408)\/
  (6400<=y)
 p256:P=256->
  (y=512/\j<=1/\z=0/\c<=0/\x<=0)\/
  (y=1024/\j<=64/\z=0/\c<=0)\/
  (y=1536/\j<=172)\/
  (2048<=y/\y<=2560/\j<=266)\/
  (3072<=y/\y<=3584/\j<=698)\/
  (4096<=y/\y<=4608/\j<=698)\/
  (5120<=y)
 p512:P=512->
  (y=1024/\j<=1/\z=0/\c<=0/\x<=0)\/
  (y=2048/\j<=128/\z=0/\c<=0)\/
  (y=3072/\j<=205)\/
  (y=4096/\2*j+z<=2048/\z<=512)\/
  (5120<=y)
 p1024:P=1024->
  (y=2048/\j<=1/\z=0/\c<=0/\x<=0)\/
  (4096<=y)
 pair1671:P=16->(32767<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y))/\(13520<=y\/448*j<=2097152+199*y)
 joint16:P=16->31000<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y)
 extra32x71:P=32->y=2048->z=0->j<=1800\/c<=0
 uAA3:P=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*j<=17408+68*y
 medium68:P=32->y<=2432\/7040<y\/(2496<=y/\y<=7040/\4*j<=3*y)
 mass2048x69:P=2048->c<=0\/10240<=y
 envelope64:P=64->y<=3072\/(y<=9344/\256*j<=9258+132*y)\/(9472<=y/\255*j<=12867+128*y)\/14336<=y
 unp:P=128->y<=512\/(y=768/\z=128/\j<=161)\/(y=1024/\z<=128/\j<=210)\/(y=1280/\z=256/\j<=249)\/(y=1536/\z<=256/\j<=316)\/(y=1792/\z=384/\j<=350)\/(y=2048/\z<=384/\j<=550/\4*j+z<=2200)\/(2304<=y/\2*j+1370<=y/\(y<=3840\/2*j+1460<=y))\/7936<=y
 middle128:P=128->y<=6144\/8192<=y\/(6400<=y/\2*j+2000<=y)
 envelope128:P=128->(y=512->j<=64)/\(y<=768\/4096<=y\/512*j<=28735+148*y\/(z=0/\((y=1536/\j<=532)\/(y=2048/\j<=834)\/(y=2560/\j<=560)\/(y=3072/\j<=1048)\/(y=3584/\j<=596))))/\(y<=3840\/5*j<=2*y+400\/8704<=y)
 cut64x73:P=64->2*c+128<=y/\4*x+384<=3*y
 cut32x73:P=32->2*c+64<=y/\4*x+192<=3*y
 cutAll73:0<P->2*c+2*P<=y
 pole256x73:P=256->y<=5120->z=0\/1024*j<=30783+139*y
 point128x73:P=128->y=1024->c<=256
 eleven73:P=2048->(y=4096/\z=0/\c<=0/\j<=1)\/(8192<=y/\c<=0)\/10240<=y
 tight32x74:P=32->y<=20928\/32768<=y\/(7552*j<=2097152+3771*y/\(25088<=y\/640*j<=4194304+138*y))
 joint76x16k0:P=16->36000<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y)
 narrow64x74:P=64->(y<=9856\/17280<=y\/(5*j<=17054+y/\1280*j<=4194304+266*y))/\
  (y<=12416\/14976<=y\/8*j<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/y=4*z+8192)
 triple64x73:P=64->3*j<=4550+y
 wedge73:P=128->y<=6144\/512*j<=28735+176*y\/8448<=y
 shape73:P=128->y<=4608\/12032<=y\/1000*j<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y)
 cut75a:P=64->y<=3072\/9472<=y\/65280*j<=2097152+32868*y
 cut75b:P=64->y<=8192\/9984<=y\/4*j<=8496+y
 cut75c:P=64->y<=8192\/12288<=y\/4*j<=8656+y
 cut75d:P=64->y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192)
 cut75e:P=32->y<=8832\/15808<=y\/128*j<=18946+67*y
 cut75f:P=32->y<=9472\/32768<=y\/7552*j<=2097152+3771*y
 cut75g:P=32->y<=20544\/25472<=y\/640*j<=4194304+138*y
 cut75h:P=64->y<=8192\/12288<=y\/128*j<=262144+33*y
 cut75i:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192))
 cut75j:P=32->y<=20544\/26240<=y\/640*j<=4194304+138*y
 cut75v0:P=512->y<=3072\/5120<=y\/j<=267
 cut75v1:P=512->y<=3072\/5120<=y\/512<=z\/j<=256
 cut75v2:P=128->z=0\/4864<=y\/512*j<=28735+127*y
 cut75v3:P=128->y<=4096\/4864<=y\/512*j<=28735+127*y
 cut75v4:P=128->y<=4096\/5376<=y\/512*j<=28735+134*y
 cut75v5:P=128->y<=4096\/5888<=y\/512*j<=28735+141*y
 cut75v6:P=128->y<=4096\/6400<=y\/j<=2080
 cut75v7:P=128->z=0\/6656<=y\/512*j<=28735+148*y
 cut75v8:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192)
 cut75v10:P=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*j<=10373120+183*y)\/(21120<=y/\100*j<=245000+37*y)\/(y=4*z+16384/\j<=y-15360)\/(y=4*z+1024/\896*j<=6291456+149*y)
def ub6 (m:Mode53) (P:ℤ) (d:Line53):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\
 if m=.even then d.z=0/\d.l=0/\EvenRules53 P d
 else Rules53 m P d
def Fee53 (m:Mode53) (z y Δ S:ℚ):Prop:=
 match m with
 | .g => 4*S<=21*(8*z+(y-4*z))+12*max 0 Δ
 | .f => 4*S<=24*(8*z+(y-4*z))+8*max 0 Δ
 | .p => 2*S<=28*z+5*(y-4*z)+2*max 0 Δ
 | .a => 2*S<=36*z+5*(y-4*z)
 | .even => S=0
def Line53.offset (d:Line53):ℤ:=if d.a<0 then 1 else 0
def Line53.total (d:Line53) (P:ℤ) (db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*(a-d.offset*dt)+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def upH (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S/\
  ∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
def u9U (m:Mode53) (P:ℤ) (d:Line53):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\RulesB72 m P d
def uARa (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a boost:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S/\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z)))/\
  (∀ d:Line53,u9U m P d->0<=d.total P db dt (back+boost) δ R z K U y low b v a j c x S)/\
  ∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem uARa.plain {m:Mode53} {P:ℤ} {db dt back δ R z K U y low b v a boost:ℚ}
 (w:uARa m P db dt back δ R z K U y low b v a boost):
 upH m P db dt back δ R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,_,_,old⟩:=w
 exact ⟨j,c,x,S,band,fee,old⟩
structure weh (m:Mode53) (P:ℤ) (d:Line53) (u73:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  Zero53 k r e w v i->m.zero H (k-r+w) z L xT yT->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r)->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))->
  m.far H (k-r+w) G a k r w i xT yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 near:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L->-H<=xT->
  Near m.spec G H a r w i L xT yT->0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
def uiR (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a boost sp:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S/\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z)))/\
  (∀ d:Line53,u9U m P d->0<=d.total P db dt (back+boost) δ R z K U y low b v a j c x S)/\
  (∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S)/\
  ∀ (d:Line53) (u73:ℤ),0<=d.n->0<=d.p->0<=d.l->weh m P d u73->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem uiR.qy1 {m:Mode53} {P:ℤ} {db dt back δ R z K U y low b v a boost sp:ℚ}
 (w:uiR m P db dt back δ R z K U y low b v a boost sp):
 uARa m P db dt back δ R z K U y low b v a boost:=by
 obtain ⟨j,c,x,S,band,fee,extra,pb,p,_⟩:=w
 exact ⟨j,c,x,S,band,fee,extra,pb,p⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
