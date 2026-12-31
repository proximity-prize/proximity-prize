import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.AuxPrices70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
set_option Elab.async false
set_option linter.all false
section ProofsAuxBill70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open FifthJet
def uAZX:Line53:=⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩
def uAZY:Line53:=⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩
def tiny76:Line53:=⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩
def back76:Line53:=⟨256817720062030930692864,256817720062030930692864,-268876989800139719330376,85551769481862637968756,134438494900069859665188,-44812831633356619888396,-12221681354551805424108,0,64163827111396978476567,7985375953258186829476,4544121977874756780000,61108406772759027120540,-122216813545518054241080,36665044063655416272324,3055420338637951356027,0,9166261015913854068081⟩
def fit76:Line53:=⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩
def lineF80:Line53:=⟨2854167552,1196550144,-1401638400,440810496,585154304,-1025964800,-36085952,0,251207271,924741952,0,7007717376,-584357508,143547012,38429118,0,35886753⟩
def lineW80:Line53:=⟨18799972096,9399985920,-9102820352,3216600576,4303707392,-7520307968,-271776704,0,1858037643,5640630016,37104624,6963207168,-4278336372,1061735796,273282246,0,265433949⟩
def AuxNear76(db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 4*zDen+32<=degY/\degY<=12048 /\ ∃ jm:ℚ,jm<=degY/\jm<=6781/\(degY<4500\/4096*jm<=2097152+2131*degY) /\
 0<=11042778240*(nLow-nOne)+9240748160*nOne-8749038912*nThree+3007137696*(degK/2-2*db-dt)+4223508000*(degU-db-dt-δ)-4374519456*degY
  -304092576*(524288+zDen-degR+db-δ)+1884740445*(zDen+degY/4)-4084132236*(524288+zDen)+1076994540*zDen
  +213287154*(-16)+269248635*(6*zDen+3*degY/2)+6486560800*jm+1959707712*(2*δ)+0*back /\
 0<=144064*(nLow-nOne)+50304*nOne-212352*nThree+53088*(degK/2-2*db-dt)+53088*(degU-db-dt-δ)-68928*degY
  -15840*(524288+zDen-degR+db-δ)+21777*(zDen+degY/4)-46908*(524288+zDen)+12444*zDen
  +2394*(-16)+3111*(6*zDen+3*degY/2)+124800*jm+18624*(2*δ)+0*back /\
 0<=256817720062030930692864*(nLow-nOne)+256817720062030930692864*nOne+(-268876989800139719330376)*nThree+85551769481862637968756*(degK/2-2*db-dt)+134438494900069859665188*(degU-db-dt-δ)+(-44812831633356619888396)*degY+(-12221681354551805424108)*(524288+zDen-degR+db-δ)+64163827111396978476567*(zDen+degY/4)+7985375953258186829476*jm+4544121977874756780000*back+61108406772759027120540*(2*δ)+(-122216813545518054241080)*(524288+zDen)+36665044063655416272324*zDen+3055420338637951356027*(-16)+9166261015913854068081*(6*zDen+3*degY/2) /\
 0<=2854167552*(nLow-nOne)+1196550144*nOne+(-1401638400)*nThree+440810496*(degK/2-2*db-dt)+585154304*(degU-db-dt-δ)+(-1025964800)*degY+(-36085952)*(524288+zDen-degR+db-δ)+251207271*(zDen+degY/4)+924741952*jm+7007717376*(2*δ)+(-584357508)*(524288+zDen)+143547012*zDen+38429118*(-16)+35886753*(6*zDen+3*degY/2) /\
 0<=18799972096*(nLow-nOne)+9399985920*nOne+(-9102820352)*nThree+3216600576*(degK/2-2*db-dt)+4303707392*(degU-db-dt-δ)+(-7520307968)*degY+(-271776704)*(524288+zDen-degR+db-δ)+1858037643*(zDen+degY/4)+5640630016*jm+37104624*back+6963207168*(2*δ)+(-4278336372)*(524288+zDen)+1061735796*zDen+273282246*(-16)+265433949*(6*zDen+3*degY/2)
theorem nearBill76{db dt δ R z K U y low b v a j c x S k i p L back:ℤ}
 (cc:4*c<=4*z+y)(hk:2*k=K)(hi:i<=low)(hl:L<=-16)
 (fee:2*S<=3*(4*z+y))(hj:j<=y)(b0:4*z+32<=y)(sm:y<=12048)(jcap:j<=6781)(pair:y<4500\/4096*j<=2097152+2131*y)(bp:p<=back)
 (sumT:0<=tiny76.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-tiny76.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(sumF:0<=fit76.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-fit76.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(sumN:0<=back76.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-back76.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(sumF80:0<=lineF80.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-lineF80.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)(sumW80:0<=lineW80.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-lineW80.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 AuxNear76 db dt back δ R z K U y low b v:=by
 norm_num[tiny76,fit76,back76,lineF80,lineW80,Line53.val,Line53.offset] at sumT sumF sumN sumW80 sumF80
 have rat (x y:ℤ)(h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace fee:=rat _ _ fee
 replace hj:=rat _ _ hj
 replace bp:=rat _ _ bp
 replace sumT:=rat _ _ sumT
 replace sumF:=rat _ _ sumF
 replace sumN:=rat _ _ sumN
 replace sumF80:=rat _ _ sumF80
 replace sumW80:=rat _ _ sumW80
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 refine⟨by exact_mod_cast b0,by exact_mod_cast sm,(j:ℚ),hj,by exact_mod_cast jcap,by exact_mod_cast pair,?_,?_,?_,?_,?_⟩
 ·linarith only[cc,hk,hi,hl,fee,hj,sumT]
 ·linarith only[cc,hk,hi,hl,fee,hj,sumF]
 ·linarith only[cc,hk,hi,hl,fee,hj,bp,sumN]
 ·linarith only[cc,hk,hi,hl,fee,hj,bp,sumF80]
 ·linarith only[cc,hk,hi,hl,fee,hj,bp,sumW80]
def shift76(x:ℕ->ℚ)(z db dt back δ:ℚ)(boost:ℚ:=0)(heavy:ℚ:=0):Prop:=
 ucl.uAZH x z db dt back δ boost heavy\/AuxNear76 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
theorem uApW{m b ν y z:ℤ}(hr:Trial.Local .aux m b ν y)
 (mr:2<=m->0<ν->2*ν-2<=y)(nr:m=1->b=0->3<=ν->4<=y):
 Info solo70 m b ν y z:=by
 simp only[Trial.Local] at hr
 constructor<;>try simp[solo70]
 all_goals grind
theorem uDbP{db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)
 (hk:2*k=K)(hi:i<=low)(hl:L<=-16)(db0:0<=db)(dt0:0<=dt)(del:0<=δ)
 (fee:2*S<=3*(4*z+y))
 (hj:j<=y)(band:65536<=y\/320*j<=2097152+133*y/\12048<=y/\4096*j<=2097152+2131*y)
 (sumHigh:0<=uAZX.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZX.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (sumJ:0<=uAZY.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZY.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (sumT:0<=tiny76.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-tiny76.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 u7d R z K U y low b v:=by
 norm_num[uAZX,uAZY,tiny76,Line53.val,Line53.offset] at sumHigh sumJ sumT
 unfold u7d
 have rat (x y:ℤ)(h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace xx:=rat _ _ xx
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace db0:=rat _ _ db0
 replace dt0:=rat _ _ dt0
 replace del:=rat _ _ del
 replace fee:=rat _ _ fee
 replace sumHigh:=rat _ _ sumHigh
 replace sumJ:=rat _ _ sumJ
 replace sumT:=rat _ _ sumT
 replace hj:=rat _ _ hj
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 rcases band with high|⟨cap,lo,pair⟩
 ·refine Or.inl ⟨by exact_mod_cast high,?_⟩
  linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumHigh]
 ·have band74:4096*(j:ℚ)<=2097152+2131*(y:ℚ):=by
   exact_mod_cast pair
  refine Or.inr ⟨(j:ℚ),hj,by exact_mod_cast cap,by exact_mod_cast lo,band74,?_,?_⟩
  ·linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumJ]
  ·linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumT]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsAuxBill70
section ProofsPEMoveD48
section UnitPointHigh1663
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
theorem ubf.uD0i:ValidED47 16 3 (um9 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear*-hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear*-hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases(show r-e<=6\/8<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,hi,hv0,so,vw2,A,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 hv3
   omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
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
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with B|⟨B,N⟩|⟨B,N⟩|⟨B,N,R⟩
  ·specialize ht B
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E⟩|⟨A,D⟩|⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E,_⟩|⟨A,D⟩
   ·linarith
   ·linarith
   ·rcases(show w<=16\/17<=w from by omega) with gap0|gap0
    ·linarith only[B,gap0,ha,hw,hwr]
    ·linarith only[b0,B,gap0,hc,he1u,hv0,hvi,so,A,D,E]
   ·obtain C|C:=ubS hp (by decide) 6
    ·linarith
    ·obtain F|F:=step53 K 8
     ·linarith
     ·rcases(show w<=17\/18<=w from by omega) with gap0|gap0
      ·linarith only[b0,ext,B,gap0,hL,ha,hc,hi,hwr,ie,A,D]
      ·linarith only[b0,F,ext,B,gap0,hL,hc,hi,hwr,so,A,D]
   ·obtain C|C:=ubS hp (by decide) 5
    ·linarith
    ·obtain F|F:=step53 i 0
     ·obtain I|I:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain C|C:=step53 r 10
    ·linarith
    ·obtain F|F:=step53 w 21
     ·obtain I|I:=ubS hp (by decide) 5
      ·obtain J|J:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with J|⟨J,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain I|I:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain J|J:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 B A with ⟨eq7,y7⟩|ge8
    ·rcases vcase with C|⟨C,P,Q,V⟩
     ·rcases(show w<=21\/22<=w from by omega) with gap0|gap0
      ·linarith only[C,B,gap0,hL,ha,hc,he1u,hi,hwr,A,y7]
      ·linarith only[C,B,gap0,hL,hc,he0,hi,hwr,hy3,A,y7]
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 B with ⟨C,_⟩|⟨C,P,Q⟩|C
   ·linarith
   ·linarith
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith
theorem ubf.uD0o:ValidED47 16 3 (um9 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear*-hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear*-hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·rcases(show r-e<=2\/4<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,A,C]
  ·linarith
  ·rcases(show r-e<=6\/8<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,vw2,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 hv3
   omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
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
   ·rcases(show v<=0\/1<=v from by omega) with gap0|gap0
    ·rcases(show w<=0\/1<=w from by omega) with gap1|gap1
     ·linarith only[B,gap0,gap1,hc,hi,hkw,hre,C,D]
     ·rcases(show i<=0\/1<=i from by omega) with gap2|gap2
      ·rcases(show r<=1\/2<=r from by omega) with gap3|gap3
       ·linarith only[gap1,gap2,gap3,hs3,hv0]
       ·linarith only[b0,B,gap0,gap3,hc,he1u,hi,hs3,so,C,D]
      ·linarith only[b0,B,gap0,gap2,hc,he1u,hir,hs3,so,C,D]
    ·obtain⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
     rcases(show r-e<=0\/2<=r-e from by clear*-hp;omega) with gap1|gap1
     ·linarith only[gap0,gap1,he1u,hrv]
     ·linarith only[b0,B,gap1,hc,he1u,hi,hs3,ie,so,C,D]
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with A|⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩
  ·specialize ht A
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F⟩|⟨D,E⟩|⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F,_⟩|⟨D,E⟩
   ·linarith
   ·linarith
   ·linarith
   ·obtain B|B:=ubS hp (by decide) 6
    ·linarith
    ·obtain I|I:=step53 K 8
     ·linarith
     ·linarith
   ·obtain B|B:=ubS hp (by decide) 5
    ·linarith
    ·obtain I|I:=step53 i 0
     ·obtain J|J:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain B|B:=step53 r 10
    ·linarith
    ·obtain I|I:=step53 w 21
     ·obtain J|J:=ubS hp (by decide) 5
      ·obtain N|N:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with N|⟨N,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain J|J:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain N|N:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 A D with ⟨eq7,y7⟩|ge8
    ·rcases vcase with B|⟨B,O,Q,V⟩
     ·linarith
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt2 A with mCase|⟨mCase,mZero⟩|mCase
   ·linarith only[b0,ext,A,C,hL,he1u,hv0,hvi,hwr,mCase,so,y]
   ·linarith only[b0,ext,A,C,he1u,hv0,hvi,hwr,mCase,mZero,so,y]
   ·rcases(show v<=0\/1<=v from by omega) with gap0|gap0
    ·rcases(show r-e<=20\/22<=r-e from by clear*-hp;omega) with gap1|gap1
     ·linarith only[A,C,gap1,h2r,hL,ha,he1u,hv0,hy,mCase,y]
     ·linarith only[A,C,gap0,gap1,h5,hL,he1u,hi,mCase,y]
    ·obtain⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
     linarith only[A,C,gap0,hL,he1u,hi,hwr,hy,mCase,va64,y]
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 A with ⟨B,_⟩|⟨B,O,Q⟩|B
   ·linarith
   ·rcases(show r-e<=30\/32<=r-e from by clear*-hp;omega) with gap0|gap0
    ·linarith only[A,gap0,ha,he1u,hv0,hvi,hy3]
    ·rcases(show v<=0\/1<=v from by omega) with gap1|gap1
     ·rcases(show w<=64\/65<=w from by omega) with gap2|gap2
      ·linarith only[B,O,A,C,gap0,gap1,gap2,hi,y]
      ·linarith only[b0,B,O,A,C,gap0,gap2,he1u,hv0,so,y]
     ·obtain⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap1;omega)
      linarith only[B,O,A,C,gap1,he1u,hi,hwr,hy,va64,y]
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases(show v<=0\/1<=v from by omega) with gap0|gap0
   ·linarith only[b0,ext,A,C,gap0,hL,ha,he1u,hi,hwr,hy3,y]
   ·obtain⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
    linarith only[b0,A,C,gap0,h2r,hL,he1u,hi,hy,so,va64,y]
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPointHigh1663
section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl{H G c:ℤ}(hH:16<=H)(hd:H∣G)
  (hc:c=G-H*((G/H)%2))(hg:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj{H b t:ℤ}(hH:16<=H)(ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTr{db dt:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (a48:uwW db dt kind n)(pr:TerminalPointRows kind n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(bc:ℤ)(V:ℤ)
  (a0:ℤ)(ra:Rate47 a0)(S:ℤ)(P:Weight)(pzero:P.V=0)(Q:ℤ)(qp:0<=Q)(val:ValidD50 t a0 (um9 a0) P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)(bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ))(bc0:0<=bc)(bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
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
  uzt a0 (G/H) n.secondDenominator b 0 S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    uzt a0 (G/H) n.secondDenominator b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0< G->K₀-r₀+w₀<0->n.leading+2*G<=K₀+2*w₀\/2*G+r₀-δ<=2*K₀+2*w₀:=by
   intro gp neg
   rcases hfar gp neg with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial<=r₀+δ:=by
    unfold r₀ δ
    linarith only[pr.D_eq,pr.uiX,pr.second_factor]
   linarith only[low,h,pr.first_denominator_nonneg]
  exact ubf.uBTu pr j hj b Λ h c t bc V a0 ra S P pzero Q qp val range bc0 bci so hsp neg hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn ⟨qh,fun _ rise=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at fresh hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain⟨hH,h16,_,_⟩:=H_properties j hj
  change 16<=H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=uAne a0 (0-0+0) ra hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hhneg g0) fresh
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=um9 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain⟨hH,h16,_,_⟩:=H_properties j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have par:=sh.parity;clear*-par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAne a0 (K-r+w) ra hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1->e=1:=fun h=>(v1 h).elim
 have far:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0->a+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro neg
   have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.pay,sh.first,pr.first_denominator_nonneg]
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py neg
   (uAuu ra hH (by linarith only[hb,zz]) fresh)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uATD ra mg (by omega) two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear*-hLf;omega))) (mul_nonneg qp qn')
 obtain⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uATD ra mg bt fresh
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=uBFt ra fresh hp b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveD48
end ProofsPEMoveD48
