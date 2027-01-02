import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.AuxPrices70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section ProofsAuxBill70
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open Gj
def fmX:jA:=⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩
def fmZ:jA:=⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩
def ce7:jA:=⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩
def eAS:jA:=⟨256817720062030930692864,256817720062030930692864,-268876989800139719330376,85551769481862637968756,134438494900069859665188,-44812831633356619888396,-12221681354551805424108,0,64163827111396978476567,7985375953258186829476,4544121977874756780000,61108406772759027120540,-122216813545518054241080,36665044063655416272324,3055420338637951356027,0,9166261015913854068081⟩
def eKL:jA:=⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩
def eyF:jA:=⟨2854167552,1196550144,-1401638400,440810496,585154304,-1025964800,-36085952,0,251207271,924741952,0,7007717376,-584357508,143547012,38429118,0,35886753⟩
def eyG:jA:=⟨10000,6970,-6698,2316,3224,-5540,-228,0,1428,4317,90,1498,-3132,816,171,0,204⟩
def cb3(db dt back δ f a e g b h c d:ℚ):Prop:=
 4*a+32<=b/\b<=14900 /\ ∃ jm:ℚ,jm<=b/\960*jm<=2097152+463*b/\(b<4500\/4096*jm<=2097152+2131*b) /\
 0<=11042778240*(h-c)+9240748160*c-8749038912*d+3007137696*(e/2-2*db-dt)+4223508000*(g-db-dt-δ)-4374519456*b
  -304092576*(524288+a-f+db-δ)+1884740445*(a+b/4)-4084132236*(524288+a)+1076994540*a
  +213287154*(-16)+269248635*(6*a+3*b/2)+6486560800*jm+1959707712*(2*δ)+0*back /\
 0<=144064*(h-c)+50304*c-212352*d+53088*(e/2-2*db-dt)+53088*(g-db-dt-δ)-68928*b
  -15840*(524288+a-f+db-δ)+21777*(a+b/4)-46908*(524288+a)+12444*a
  +2394*(-16)+3111*(6*a+3*b/2)+124800*jm+18624*(2*δ)+0*back /\
 0<=256817720062030930692864*(h-c)+256817720062030930692864*c+-268876989800139719330376*d+85551769481862637968756*(e/2-2*db-dt)+134438494900069859665188*(g-db-dt-δ)+-44812831633356619888396*b+-12221681354551805424108*(524288+a-f+db-δ)+64163827111396978476567*(a+b/4)+7985375953258186829476*jm+4544121977874756780000*back+61108406772759027120540*(2*δ)+-122216813545518054241080*(524288+a)+36665044063655416272324*a+3055420338637951356027*(-16)+9166261015913854068081*(6*a+3*b/2) /\
 0<=2854167552*(h-c)+1196550144*c+-1401638400*d+440810496*(e/2-2*db-dt)+585154304*(g-db-dt-δ)+-1025964800*b+-36085952*(524288+a-f+db-δ)+251207271*(a+b/4)+924741952*jm+7007717376*(2*δ)+-584357508*(524288+a)+143547012*a+38429118*(-16)+35886753*(6*a+3*b/2) /\
 0<=10000*(h-c)+6970*c+-6698*d+2316*(e/2-2*db-dt)+3224*(g-db-dt-δ)+-5540*b+-228*(524288+a-f+db-δ)+1428*(a+b/4)+4317*jm+90*back+1498*(2*δ)+-3132*(524288+a)+816*a+171*(-16)+204*(6*a+3*b/2)
lemma iz0{db dt δ R z K U y w b v a j c x S k i p L back:ℤ}
 (o:4*c<=4*z+y)(r:2*k=K)(q:i<=w)(s:L<=-16)
 (kO:2*S<=3*(4*z+y))(n:j<=y)(B:4*z+32<=y)(C:y<=14900)(u:960*j<=2097152+463*y)(A:y<4500\/4096*j<=2097152+2131*y)(t:p<=back)
 (m:0<=ce7.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-ce7.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(g:0<=eKL.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-eKL.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(l:0<=eAS.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-eAS.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(d:0<=eyF.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-eyF.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(e:0<=eyG.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-eyG.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 cb3 db dt back δ R z K U y w b v:=by
 norm_num[ce7,eKL,eAS,eyF,eyG,jA.val,jA.offset] at m g l e d
 have f (x y:ℤ)(h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace o:=f _ _ o
 replace q:=f _ _ q
 replace s:=f _ _ s
 replace kO:=f _ _ kO
 replace n:=f _ _ n
 replace t:=f _ _ t
 replace m:=f _ _ m
 replace g:=f _ _ g
 replace l:=f _ _ l
 replace d:=f _ _ d
 replace e:=f _ _ e
 replace r:=congrArg (Int.cast (R:=ℚ)) r
 push_cast at *
 refine⟨by exact_mod_cast B,by exact_mod_cast C,(j:ℚ),n,by exact_mod_cast u,by exact_mod_cast A,?_,?_,?_,?_,?_⟩
 ·linarith only[o,r,q,s,kO,n,m]
 ·linarith only[o,r,q,s,kO,n,g]
 ·linarith only[o,r,q,s,kO,n,t,l]
 ·linarith only[o,r,q,s,kO,n,t,d]
 ·linarith only[o,r,q,s,kO,n,t,e]
def eyZ(x:ℕ->ℚ)(z db dt back δ:ℚ)(lI:ℚ:=0)(a:ℚ:=0):Prop:=
 ucl.k3I x z db dt back δ lI a\/cb3 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
lemma hEX{m b ν y z:ℤ}(a:KO.Local .aux m b ν y)
 (c:2<=m->0<ν->2*ν-2<=y)(d:m=1->b=0->3<=ν->4<=y):
 Info alL m b ν y z:=by
 simp only[KO.Local] at a
 constructor<;>try simp[alL]
 all_goals grind
lemma mGf{db dt δ R z K U y A b v a j c x S k i p L:ℤ}
 (r:4*c<=4*z+y)(C:4*x<=8*z+y)
 (u:2*k=K)(s:i<=A)(w:L<=-16)(l:0<=db)(n:0<=dt)(m:0<=δ)
 (kO:2*S<=3*(4*z+y))
 (E:j<=y)(q:65536<=y\/320*j<=2097152+133*y/\14900<=y/\4096*j<=2097152+2131*y)
 (d:0<=fmX.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-fmX.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (f:0<=fmZ.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-fmZ.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (g:0<=ce7.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-ce7.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 u7d R z K U y A b v:=by
 norm_num[fmX,fmZ,ce7,jA.val,jA.offset] at d f g
 unfold u7d
 have e (x y:ℤ)(h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace r:=e _ _ r
 replace C:=e _ _ C
 replace s:=e _ _ s
 replace w:=e _ _ w
 replace l:=e _ _ l
 replace n:=e _ _ n
 replace m:=e _ _ m
 replace kO:=e _ _ kO
 replace d:=e _ _ d
 replace f:=e _ _ f
 replace g:=e _ _ g
 replace E:=e _ _ E
 replace u:=congrArg (Int.cast (R:=ℚ)) u
 push_cast at *
 rcases q with t|⟨D,G,B⟩
 ·refine Or.inl ⟨by exact_mod_cast t,?_⟩
  linarith only[r,C,u,s,w,l,n,m,kO,d]
 ·have o:4096*(j:ℚ)<=2097152+2131*(y:ℚ):=by
   exact_mod_cast B
  refine Or.inr ⟨(j:ℚ),E,by exact_mod_cast D,by exact_mod_cast G,o,?_,?_⟩
  ·linarith only[r,C,u,s,w,l,n,m,kO,f]
  ·linarith only[r,C,u,s,w,l,n,m,kO,g]
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProofsAuxBill70
section ProofsPEMoveD48
section UnitPointHigh1663
namespace ProximityPrize.SubmissionBinaryLower.jZ
open jY
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
lemma jY.me0:cQx 16 3 (um9 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q f x bi so p hz wv wl hw wh hn o wb
  norm_num[ufo] at f
  have eh:H=16:=by clear*-f;omega
  subst H
  obtain⟨vre,vrw,vk,vw⟩:=u7u q hw wh hn o
  rcases q with ⟨hH,W,hL,hX,⟨t,m⟩,s,⟨g,j⟩,hr,ha,hK,hs,k,wd,hp⟩
  simp only[Weight.afy]
  have l:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-g j s k
   by_cases h:v=1
   ·exact .inr ⟨h,k h⟩
   ·exact .inl oT
  norm_num[u6D,uzA] at wb
  have wo:v-i<=K+w:=by
   clear*-s hK hn g j o vk
   by_cases vv:v=1
   ·have:=o vv
    by_cases wm:w<0
    ·have:=(o vv).2.2.2 wm
     omega
    omega
   omega
  have wn:i+v+e<=1:=by clear*-s g j o p t m;omega
  rcases wb with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases(show r-e<=6\/8<=r-e from by clear*-hp;omega) with d|d
   ·linarith only[d,g,wn,vw,A]
   ·linarith only[x,d,hL,W,s,g,so,wo,A,B]
 ·intro K r w G e v i a H c L xT yT b z q f x bi so p sv hz wc hG hw n wa wf hY
  norm_num[ufo] at f
  have eh:H=16:=by clear*-f;omega
  subst H
  obtain⟨va,residual,rG,re⟩:=u0t q x bi so wc hG hw n
  rcases q with ⟨hH,W,hL,hX,⟨t,m⟩,s,⟨g,j⟩,hr,ha,hK,hs,k,wd,hp⟩
  simp only[Weight.afy]
  have l:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-g j s k
   by_cases h:v=1
   ·exact .inr ⟨h,k h⟩
   ·exact .inl oT
  have ie:i+v<=e:=by
   clear*-s g j p t sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases wf (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases wa with B|⟨B,E⟩|B
   ·rcases n with A|A
    ·linarith
    ·linarith
   ·rcases n with A|A
    ·linarith
    ·linarith
   ·rcases n with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q f x bi so p hz hG wu wk o ws wt hN
  norm_num[ufo] at f
  have eh:H=16:=by clear*-f;omega
  subst H
  obtain⟨hre,hir,hrv,hw1⟩:=u2X q p wk o
  rcases q with ⟨hH,W,hL,hX,⟨t,m⟩,s,⟨g,j⟩,hr,ha,hK,hs,k,wd,hp⟩
  simp only[Weight.afy]
  have l:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-g j s k
   by_cases h:v=1
   ·exact .inr ⟨h,k h⟩
   ·exact .inl oT
  have ie:i+v<=e:=by
   clear*-s g j p t o
   omega
  obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,E,I⟩|⟨C,D,E,I⟩|⟨C,D,E⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·linarith
  ·have y:=Tj oT
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=Tj oT
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q f x bi so p sv hz wj hw u wi h5 we wp wg ht h7
  norm_num[ufo] at f
  have eh:H=16:=by clear*-f;omega
  subst H
  obtain⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q x bi so p sv u wi h5 _ _ rfl rfl
  rcases q with ⟨hH,W,hL,hX,⟨t,m⟩,s,⟨g,j⟩,hr,ha,hK,hs,k,wd,hp⟩
  simp only[Weight.afy]
  have l:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-g j s k
   by_cases h:v=1
   ·exact .inr ⟨h,k h⟩
   ·exact .inl oT
  rcases wj with B|⟨B,N⟩|⟨B,N⟩|⟨B,N,R⟩
  ·specialize ht B
   simp only[ase,um9,uzA] at ht
   rcases ht with ⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E⟩|⟨A,D⟩|⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E,_⟩|⟨A,D⟩
   ·linarith
   ·linarith
   ·rcases(show w<=16\/17<=w from by omega) with d|d
    ·linarith only[B,d,ha,hw,u]
    ·linarith only[x,B,d,W,m,g,j,so,A,D,E]
   ·obtain C|C:=ubS hp oQ 6
    ·linarith
    ·obtain F|F:=acg K 8
     ·linarith
     ·rcases(show w<=17\/18<=w from by omega) with d|d
      ·linarith only[x,ext,B,d,hL,ha,W,s,u,ie,A,D]
      ·linarith only[x,F,ext,B,d,hL,W,s,u,so,A,D]
   ·obtain C|C:=ubS hp oQ 5
    ·linarith
    ·obtain F|F:=acg i 0
     ·obtain I|I:=ubS hp oQ 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain C|C:=acg r 10
    ·linarith
    ·obtain F|F:=acg w 21
     ·obtain I|I:=ubS hp oQ 5
      ·obtain J|J:=acg i 0
       ·linarith
       ·linarith
      ·rcases l with J|⟨J,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain I|I:=acg (3*r-2*G) 2
      ·linarith
      ·obtain J|J:=ubS hp oQ 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 B A with ⟨wq,y7⟩|wr
    ·rcases l with C|⟨C,P,Q,V⟩
     ·rcases(show w<=21\/22<=w from by omega) with d|d
      ·linarith only[C,B,d,hL,ha,W,m,s,u,A,y7]
      ·linarith only[C,B,d,hL,W,t,s,u,hy3,A,y7]
     ·linarith
    ·linarith
  ·have y:=we oT
   simp only[um9] at y
   linarith
  ·have y:=we oT
   simp only[um9] at y
   rcases wg B with ⟨C,_⟩|⟨C,P,Q⟩|C
   ·linarith
   ·linarith
   ·linarith
  ·have y:=we oT
   simp only[um9] at y
   linarith
lemma jY.me6:cQx 16 3 (um9 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q j W bi so x hz wz ws hw wp hn u wg
  norm_num[ufo] at j
  have eh:H=16:=by clear*-j;omega
  subst H
  obtain⟨vre,vrw,vk,vw⟩:=u7u q hw wp hn u
  rcases q with ⟨hH,hc,hL,hX,⟨wa,f⟩,o,⟨k,l⟩,hr,ha,hK,hs,m,wj,hp⟩
  simp only[Weight.afy]
  have s:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-k l o m
   by_cases h:v=1
   ·exact .inr ⟨h,m h⟩
   ·exact .inl oT
  norm_num[u6D,uzA] at wg
  have wu:v-i<=K+w:=by
   clear*-o hK hn k l u vk
   by_cases vv:v=1
   ·have:=u vv
    by_cases wt:w<0
    ·have:=(u vv).2.2.2 wt
     omega
    omega
   omega
  have wf:i+v+e<=1:=by clear*-o k l u x wa f;omega
  rcases wg with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·rcases(show r-e<=2\/4<=r-e from by clear*-hp;omega) with d|d
   ·linarith only[d,k,wf,vw,A]
   ·linarith only[W,d,hL,hc,f,o,so,wf,A,C]
  ·linarith
  ·rcases(show r-e<=6\/8<=r-e from by clear*-hp;omega) with d|d
   ·linarith only[d,k,wf,vw,A]
   ·linarith only[W,d,hL,hc,f,o,so,wf,wu,B]
 ·intro K r w G e v i a H c L xT yT b z q j W bi so x sv hz wh hG hw t we wm hY
  norm_num[ufo] at j
  have eh:H=16:=by clear*-j;omega
  subst H
  obtain⟨va,residual,rG,re⟩:=u0t q W bi so wh hG hw t
  rcases q with ⟨hH,hc,hL,hX,⟨wa,f⟩,o,⟨k,l⟩,hr,ha,hK,hs,m,wj,hp⟩
  simp only[Weight.afy]
  have s:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-k l o m
   by_cases h:v=1
   ·exact .inr ⟨h,m h⟩
   ·exact .inl oT
  have ie:i+v<=e:=by
   clear*-o k l x wa sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases wm (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases we with B|⟨B,E⟩|B
   ·rcases t with A|A
    ·linarith
    ·linarith
   ·rcases t with A|A
    ·linarith
    ·linarith
   ·rcases t with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q j W bi so x hz hG wq wd u wx wy hN
  norm_num[ufo] at j
  have eh:H=16:=by clear*-j;omega
  subst H
  obtain⟨hre,hir,hrv,hw1⟩:=u2X q x wd u
  rcases q with ⟨hH,hc,hL,hX,⟨wa,f⟩,o,⟨k,l⟩,hr,ha,hK,hs,m,wj,hp⟩
  simp only[Weight.afy]
  have s:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-k l o m
   by_cases h:v=1
   ·exact .inr ⟨h,m h⟩
   ·exact .inl oT
  have ie:i+v<=e:=by
   clear*-o k l x wa u
   omega
  obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,E⟩|⟨C,E,D,I⟩|⟨C,E,D,I⟩|⟨C,E,D⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases(show v<=0\/1<=v from by omega) with d|d
    ·rcases(show w<=0\/1<=w from by omega) with g|g
     ·linarith only[B,d,g,hc,o,wq,hre,C,D]
     ·rcases(show i<=0\/1<=i from by omega) with p|p
      ·rcases(show r<=1\/2<=r from by omega) with wc|wc
       ·linarith only[g,p,wc,wd,k]
       ·linarith only[W,B,d,wc,hc,f,o,wd,so,C,D]
      ·linarith only[W,B,d,p,hc,f,hir,wd,so,C,D]
    ·obtain⟨va64,vw64,vr64⟩:=m (by clear*-o l d;omega)
     rcases(show r-e<=0\/2<=r-e from by clear*-hp;omega) with g|g
     ·linarith only[d,g,f,hrv]
     ·linarith only[W,B,g,hc,f,o,wd,ie,so,C,D]
  ·have y:=Tj oT
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=Tj oT
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q j W bi so x sv hz wr hw wb wi h5 wk wn wo ht h7
  norm_num[ufo] at j
  have eh:H=16:=by clear*-j;omega
  subst H
  obtain⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q W bi so x sv wb wi h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨wa,f⟩,o,⟨k,l⟩,hr,ha,hK,hs,m,wj,hp⟩
  simp only[Weight.afy]
  have s:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-k l o m
   by_cases h:v=1
   ·exact .inr ⟨h,m h⟩
   ·exact .inl oT
  rcases wr with A|⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩
  ·specialize ht A
   simp only[ase,um9,uzA] at ht
   rcases ht with ⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F⟩|⟨D,E⟩|⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F,_⟩|⟨D,E⟩
   ·linarith
   ·linarith
   ·linarith
   ·obtain B|B:=ubS hp oQ 6
    ·linarith
    ·obtain I|I:=acg K 8
     ·linarith
     ·linarith
   ·obtain B|B:=ubS hp oQ 5
    ·linarith
    ·obtain I|I:=acg i 0
     ·obtain J|J:=ubS hp oQ 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain B|B:=acg r 10
    ·linarith
    ·obtain I|I:=acg w 21
     ·obtain J|J:=ubS hp oQ 5
      ·obtain N|N:=acg i 0
       ·linarith
       ·linarith
      ·rcases s with N|⟨N,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain J|J:=acg (3*r-2*G) 2
      ·linarith
      ·obtain N|N:=ubS hp oQ 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 A D with ⟨wv,y7⟩|ww
    ·rcases s with B|⟨B,O,Q,V⟩
     ·linarith
     ·linarith
    ·linarith
  ·have y:=wk oT
   simp only[um9] at y
   rcases wn A with n|⟨n,wl⟩|n
   ·linarith only[W,ext,A,C,hL,f,k,l,wb,n,so,y]
   ·linarith only[W,ext,A,C,f,k,l,wb,n,wl,so,y]
   ·rcases(show v<=0\/1<=v from by omega) with d|d
    ·rcases(show r-e<=20\/22<=r-e from by clear*-hp;omega) with g|g
     ·linarith only[A,C,g,wi,hL,ha,f,k,hy,n,y]
     ·linarith only[A,C,d,g,h5,hL,f,o,n,y]
    ·obtain⟨va64,vw64,vr64⟩:=m (by clear*-o l d;omega)
     linarith only[A,C,d,hL,f,o,wb,hy,n,va64,y]
  ·have y:=wk oT
   simp only[um9] at y
   rcases wo A with ⟨B,_⟩|⟨B,O,Q⟩|B
   ·linarith
   ·rcases(show r-e<=30\/32<=r-e from by clear*-hp;omega) with d|d
    ·linarith only[A,d,ha,f,k,l,hy3]
    ·rcases(show v<=0\/1<=v from by omega) with g|g
     ·rcases(show w<=64\/65<=w from by omega) with p|p
      ·linarith only[B,O,A,C,d,g,p,o,y]
      ·linarith only[W,B,O,A,C,d,p,f,k,so,y]
     ·obtain⟨va64,vw64,vr64⟩:=m (by clear*-o l g;omega)
      linarith only[B,O,A,C,g,f,o,wb,hy,va64,y]
   ·linarith
  ·have y:=wk oT
   simp only[um9] at y
   rcases(show v<=0\/1<=v from by omega) with d|d
   ·linarith only[W,ext,A,C,d,hL,ha,f,o,wb,hy3,y]
   ·obtain⟨va64,vw64,vr64⟩:=m (by clear*-o l d;omega)
    linarith only[W,A,C,d,wi,hL,f,o,hy,so,va64,y]
end ProximityPrize.SubmissionBinaryLower.jZ
end UnitPointHigh1663
section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma wH{H G c:ℤ}(a:16<=H)(d:H∣G)
  (b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=d
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma wG{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
lemma uwW.lhN{db dt:ℤ}{o:oY}{n:TerminalPointNumbers}
  (wt:uwW db dt o n)(y:aaH o n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(O:ℤ)(V:ℤ)
  (i:ℤ)(ra:bQk i)(S:ℤ)(P:Weight)(N:P.V=0)(Q:ℤ)(qp:0<=Q)(R:cRa t i (um9 i) P Q)
  (wr:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)(wu:o=.zero->O=0)
  (l:ufo t ((2^j:ℕ):ℤ))(T:0<=O)(D:O<=o.qW)
  (so:4*o.RO-3*o.qW+O<=n.resultantDirection)
  (wi:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=o.qW
  let v:=o.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G->K-r+w<0->n.leading+2*G<=K+2*w\/G+n.firstDenominator-n.crossPolynomial<=K-r+w) ->
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  (G=0->b= -1 -> -1<=h) ->
  uzt i (G/H) n.secondDenominator b 0 S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    uzt i (G/H) n.secondDenominator b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ O (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H k p δ v G u e wd s L hc W hL E hh wh wb wl I g J ρ qn qh bo
 rcases wt with ⟨rfl,rfl⟩|⟨rfl,x⟩|⟨rfl,d,B,m,wF,x⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have M:0< G->u-k+p<0->n.leading+2*G<=u+2*p\/2*G+k-δ<=2*u+2*p:=by
   intro U M
   rcases wd U M with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial<=k+δ:=by
    unfold k δ
    linarith only[y.D_eq,y.uiX,y.second_factor]
   linarith only[low,h,y.first_denominator_nonneg]
  exact jY.lhQ y j hj b Λ h c t O V i ra S P N Q qp R l T D so wi M s L hc W hL E hh wh wb wl I g J ρ qn ⟨qh,fun _ wE=>by
   unfold urP at bo
   rw[if_pos oT] at bo
   exact bo⟩
 ·obtain⟨dK,dr,dw,de⟩:=x.paid y
  change u-2*db=_ at dK
  change k-db=_ at dr
  change p+db=_ at dw
  change e=0 at de
  have d0:δ=0:=x.low
  have v0:v=0:=x.three
  have g0:G=0:=x.noG
  have i0:O=0:=by change O<=δ at D;omega
  have h0:=wh g0
  rw[g0] at g hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have wq:=y.second_denominator_nonneg
  obtain⟨hH,Cl,_,_⟩:=ayb j hj
  change 16<=H at hH
  change 16∣H at Cl
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:ahX 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=fwX i (0-0+0) ra hH wq L
   (by linarith only[W,dK,dr,dw]) E h0 (I g0) g
  have v:=R.zero (b:=0) q l oQ oQ oQ
   oQ wq wi (Int.emod_eq_zero_of_dvd Cl) oQ oQ
   oQ oQ zz 0 oQ (by norm_num)
  simp only[Weight.score,Weight.afy,N,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=k-3*d+d%2
 let w:=p-d+d%2
 let K:=u-2*d
 let a:=n.leading-4*d+2*(d%2)
 have z:=x.normalize y
 have v0:v=0:=x.three
 have W:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[W]
 obtain⟨τρ,qn',qh',le⟩:=fvM K k p δ d Q P.B P.C ρ
  (by have:=x.pos;omega) wr.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ O
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let ws:=um9 i
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ O
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ O (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[N]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH y.second_numerator_nonneg s hc
 have⟨hr0,hK,hs⟩:=z.basic y.second_numerator_nonneg
 have he:e=0\/e=1:=y.second_source_simple
 have hi:δ=0\/δ=1:=z.low
 have wB:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=y.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:ahX K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,wB,by clear*-v0 hi;omega,hr0,z.alW,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have wD:=z.agX;clear*-wD he hr0;omega,z.agX⟩
 have wc:4*v-3*δ+O<=2*K-w:=x.so y O D wu
 rcases hGcase with h0|hg
 ·obtain⟨hw,gap,hn⟩:=z.aW6 h0
  rw[h0] at q g ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=fwX i (K-r+w) ra hH hz L
   (by linarith only[W]) E (wh h0) (I h0) g
  have wj:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  exact R.zero q l T D wc (z.zero h0) hz wi wj hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have U:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases y.coprime_second with h|h<;>clear*-h U<;>omega
 have wa:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact wa)
 have hm:=upk hH s hc wa
 rw[ite_eq_left U]
 have wg:=z.pos U
 have we:v=1->e=1:=fun h=>(v1 h).elim
 have HZ:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ O e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[W,zz]) E
  have M:K-r+w<0->a+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro M
   have eq:K-r+w=u-k+p:=by unfold K r w;ring
   rcases wd U (eq ▸ M) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,z.pay,z.first,y.first_denominator_nonneg]
  exact R.HZ q l T D wc wg we hz Cl wa hw ca py M
   (hJ6 ra hH (by linarith only[W,zz]) g)
 by_cases F:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,hw⟩:=z.bab U F
  exact add_nonneg (HZ hw (Or.inl h2g)) (mul_nonneg qp qn')
 have wx:=(ukb y U (lt_of_not_ge F)).2.2.2.1
 by_cases wf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-p-k=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at J
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=J U wf wx
  have wm:K=r-w:=by rw[hb0,zz] at W;linarith only[W]
  have ww:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact z.bAx U (lt_of_not_ge F) wm
  have wp:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=y.first_denominator_nonneg
   have:=z.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[z.first,y.first_denominator_nonneg,z.pay,hMin]
  have wz:0<=Λ:=E (by rw[hb0];decide)
  have wA: -H<=H*h:=by nlinarith only[hH,wb (by rw[hb0];exact dvd_zero 4)]
  have wy:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr ⟨le_of_eq f.1.symm,f.2⟩)
   ·exact .inr (.inr ⟨by clear*-f hH;omega,by clear*-f hH;omega⟩)
  have nw:=aNd hH s hg (eeB ra mg oT two) hb0 hν wp hΛ hx hx4
  exact add_nonneg (R.KI q l T D wc wg hz wy wm ww ⟨Cl,fun h=>(v1 h).elim⟩ wz wA nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (HZ hw (Or.inr (by clear*-wf;omega))) (mul_nonneg qp qn')
 obtain⟨hwr,h2r₀,h5⟩:=z.bQo (hH.trans wa) (lt_of_not_ge F) (le_of_not_gt wf) (lt_of_not_ge hw)
 have wv:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,W]
  have wo:r<w:=lt_of_not_ge hw
  have wn:0<=K-r+w:=by clear*-wo hK hi;omega
  have tm:=uve hH ht E wb
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,wn,h',hH]
  have lp:=eeB ra mg bt g
  have m2:2*H<=G->ws.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wC:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr (.inl f))
   ·exact .inr (.inr (.inr ⟨f.1,wH hH s hc f.1,ch⟩))
  refine R.main q l T D wc wg we hz wC wo hwr wv h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,wG hH ht le⟩) id)
   (fun hq=>a2j hH ht wn E wb (wl hq) lp hq) ?_ τρ qn' qh'.1
  intro hq wk
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,wk]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=hSg ra g hp b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
