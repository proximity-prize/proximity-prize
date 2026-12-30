import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.AuxPrices70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section ProofsAuxBill70
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open FifthJet
def Jir:Ka:=⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩
def Jis:Ka:=⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩
def EsN:Ka:=⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩
def Ikl:Ka:=⟨256817720062030930692864,256817720062030930692864,-268876989800139719330376,85551769481862637968756,134438494900069859665188,-44812831633356619888396,-12221681354551805424108,0,64163827111396978476567,7985375953258186829476,4544121977874756780000,61108406772759027120540,-122216813545518054241080,36665044063655416272324,3055420338637951356027,0,9166261015913854068081⟩
def Ity:Ka:=⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩
def FEU (db dt back δ AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop:=
 4*lU+32<=mY/\ mY<=6550/\
 0≤11042778240*(AHD-AJi)+9240748160*AJi-8749038912*ADw+3007137696*(AE7/2-2*db-dt)+4223508000*(AEq-db-dt-δ)-4374519456*mY
   -304092576*(524288+lU-AEy+db-δ)+1884740445*(lU+mY/4)-4084132236*(524288+lU)+1076994540*lU
   +213287154*(-16)+269248635*(6*lU+3*mY/2)+6486560800*mY+1959707712*(2*δ)+0*back/\
 0≤144064*(AHD-AJi)+50304*AJi-212352*ADw+53088*(AE7/2-2*db-dt)+53088*(AEq-db-dt-δ)-68928*mY
   -15840*(524288+lU-AEy+db-δ)+21777*(lU+mY/4)-46908*(524288+lU)+12444*lU
   +2394*(-16)+3111*(6*lU+3*mY/2)+124800*mY+18624*(2*δ)+0*back/\
 0<=256817720062030930692864*(AHD-AJi)+256817720062030930692864*AJi+(-268876989800139719330376)*ADw+85551769481862637968756*(AE7/2-2*db-dt)+134438494900069859665188*(AEq-db-dt-δ)+(-44812831633356619888396)*mY+(-12221681354551805424108)*(524288+lU-AEy+db-δ)+64163827111396978476567*(lU+mY/4)+7985375953258186829476*mY+4544121977874756780000*back+61108406772759027120540*(2*δ)+(-122216813545518054241080)*(524288+lU)+36665044063655416272324*lU+3055420338637951356027*(-16)+9166261015913854068081*(6*lU+3*mY/2)
theorem Oey {db dt δ R z K U y low b v a j c x S k i p L back:ℤ}
 (cc:4*c<=4*z+y) (hk:2*k=K) (hi:i<=low) (hl:L<= -16)
 (MO:2*S<=3*(4*z+y)) (hj:j<=y) (b0:4*z+32<=y) (sm:y<=6550) (bp:p<=back)
 (CaD:0<=EsN.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-EsN.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j) (K4:0<=Ity.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-Ity.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j) (K5:0<=Ikl.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-Ikl.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 FEU db dt back δ R z K U y low b v:=by
 norm_num[EsN,Ity,Ikl,Ka.val,Ka.offset] at CaD K4 K5
 have rat (x y:ℤ) (h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace MO:=rat _ _ MO
 replace hj:=rat _ _ hj
 replace bp:=rat _ _ bp
 replace CaD:=rat _ _ CaD
 replace K4:=rat _ _ K4
 replace K5:=rat _ _ K5
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at*
 refine ⟨by exact_mod_cast b0,by exact_mod_cast sm,?_,?_,?_⟩
 .linarith only[cc,hk,hi,hl,MO,hj,CaD]
 .linarith only[cc,hk,hi,hl,MO,hj,K4]
 .linarith only[cc,hk,hi,hl,MO,hj,bp,K5]
def AAl (x:ℕ->ℚ) (z db dt back δ:ℚ) (Ov:ℚ:=0):Prop:=
 ucl.RWB x z db dt back δ Ov \/FEU db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
theorem Mth {m b ν y z:ℤ} (hr:ABt.Local .aux m b ν y)
 (mr:2<=m->0<ν->2*ν-2<=y) (nr:m=1→b=0->3<=ν->4<=y):
 Info BDr m b ν y z:=by
 simp only[ABt.Local] at hr
 constructor<;>try simp[BDr]
 all_goals grind
theorem Sxm {db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c<=4*z+y) (xx:4*x<=8*z+y)
 (hk:2*k=K) (hi:i<=low) (hl:L<= -16) (db0:0<=db) (dt0:0<=dt) (del:0<=δ)
 (MO:2*S<=3*(4*z+y))
 (hj:j<=y) (LN:32255<=y \/320*j<=2097152+133*y/\ 6550<=y/\ ((17248<=y/\ 576*j<=2097152+265*y) \/4096*j<=2097152+2131*y))
 (K3:0<=Jir.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-Jir.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (F8w:0<=Jis.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-Jis.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (CaD:0<=EsN.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-EsN.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 u7d R z K U y low b v:=by
 norm_num[Jir,Jis,EsN,Ka.val,Ka.offset] at K3 F8w CaD
 unfold u7d
 have rat (x y:ℤ) (h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace xx:=rat _ _ xx
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace db0:=rat _ _ db0
 replace dt0:=rat _ _ dt0
 replace del:=rat _ _ del
 replace MO:=rat _ _ MO
 replace K3:=rat _ _ K3
 replace F8w:=rat _ _ F8w
 replace CaD:=rat _ _ CaD
 replace hj:=rat _ _ hj
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at*
 rcases LN with high|⟨Kw,lo,pair⟩
 .refine Or.inl ⟨by exact_mod_cast high,?_⟩
  linarith only[cc,xx,hk,hi,hl,db0,dt0,del,MO,K3]
 .have GXq:((17248:ℚ)<=y/\ 576*(j:ℚ)<=2097152+265*(y:ℚ)) \/4096*(j:ℚ)<=2097152+2131*(y:ℚ):=by
   exact_mod_cast pair
  refine Or.inr ⟨(j:ℚ),hj,by exact_mod_cast Kw,by exact_mod_cast lo,GXq,?_,?_⟩
  .linarith only[cc,xx,hk,hi,hl,db0,dt0,del,MO,F8w]
  .linarith only[cc,xx,hk,hi,hl,db0,dt0,del,MO,CaD]
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsAuxBill70
section ProofsPEMoveD48
section UnitPointHigh1663
namespace ProximityPrize.SubmissionBinaryLower.ube
open MY
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
theorem MY.uD0i:GTQ 16 3 (um9 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw O1 hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear * - hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   .have:=hv3 vv
    by_cases neg:w<0
    .have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear * - hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  .linarith
  .linarith
  .linarith
  .linarith
  .linarith
  .rcases (show r-e<=6 \/8<=r-e from OB hp) with gap0|gap0
   .linarith only[gap0,hv0,vi0,vw,A]
   .linarith only[b0,gap0,hL,hc,hi,hv0,so,vw2,A,B]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG hw ATR AE6 hfar hY
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so CqY hG hw ATR
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  have ie:i+v<=e:=by
   clear * - hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  .rcases hfar (OB C) with B|B
   .linarith
   .linarith
  .rcases AE6 with B|⟨B,E⟩|B
   .rcases ATR with A|A
    .linarith
    .linarith
   .rcases ATR with A|A
    .linarith
    .linarith
   .rcases ATR with A|A
    .linarith
    .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  have ie:i+v<=e:=by
   clear * - hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  .specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,E,I⟩|⟨C,D,E,I⟩|⟨C,D,E⟩
   .rcases nu with A|A
    .linarith
    .linarith
   .rcases nu with A|A
    .linarith
    .linarith
   .rcases nu with A|A
    .linarith
    .linarith
   .linarith
  .have y:=ADd (by omega)
   simp only[um9] at y
   rcases nu with A|A
   .linarith
   .linarith
  .have y:=ADd (by omega)
   simp only[um9] at y
   rcases nu with A|A
   .linarith
   .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  rcases hmc with B|⟨B,N⟩|⟨B,N⟩|⟨B,N,R⟩
  .specialize ht B
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E⟩|⟨A,D⟩|⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E,_⟩|⟨A,D⟩
   .linarith
   .linarith
   .rcases (show w<=16 \/17<=w from by omega) with gap0|gap0
    .linarith only[B,gap0,ha,hw,hwr]
    .linarith only[b0,B,gap0,hc,he1u,hv0,hvi,so,A,D,E]
   .obtain C|C:=ubS hp (by decide) 6
    .linarith
    .obtain F|F:=Aab K 8
     .linarith
     .rcases (show w<=17 \/18<=w from by omega) with gap0|gap0
      .linarith only[b0,ext,B,gap0,hL,ha,hc,hi,hwr,ie,A,D]
      .linarith only[b0,F,ext,B,gap0,hL,hc,hi,hwr,so,A,D]
   .obtain C|C:=ubS hp (by decide) 5
    .linarith
    .obtain F|F:=Aab i 0
     .obtain I|I:=ubS hp (by decide) 6
      .linarith
      .linarith
     .linarith
   .obtain C|C:=Aab r 10
    .linarith
    .obtain F|F:=Aab w 21
     .obtain I|I:=ubS hp (by decide) 5
      .obtain J|J:=Aab i 0
       .linarith
       .linarith
      .rcases K2 with J|⟨J,S,T,U⟩
       .linarith
       .linarith
     .obtain I|I:=Aab (3*r-2*G) 2
      .linarith
      .obtain J|J:=ubS hp (by decide) 5
       .linarith
       .linarith
   .linarith
   .rcases h7 B A with ⟨eq7,y7⟩|ge8
    .rcases K2 with C|⟨C,P,Q,V⟩
     .rcases (show w<=21 \/22<=w from by omega) with gap0|gap0
      .linarith only[C,B,gap0,hL,ha,hc,he1u,hi,hwr,A,y7]
      .linarith only[C,B,gap0,hL,hc,he0,hi,hwr,hy3,A,y7]
     .linarith
    .linarith
  .have y:=hmt (by omega)
   simp only[um9] at y
   linarith
  .have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 B with ⟨C,_⟩|⟨C,P,Q⟩|C
   .linarith
   .linarith
   .linarith
  .have y:=hmt (by omega)
   simp only[um9] at y
   linarith
theorem MY.uD0o:GTQ 16 3 (um9 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw O1 hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear * - hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   .have:=hv3 vv
    by_cases neg:w<0
    .have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear * - hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  .linarith
  .linarith
  .linarith
  .rcases (show r-e<=2 \/4<=r-e from OB hp) with gap0|gap0
   .linarith only[gap0,hv0,vi0,vw,A]
   .linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,A,C]
  .linarith
  .rcases (show r-e<=6 \/8<=r-e from OB hp) with gap0|gap0
   .linarith only[gap0,hv0,vi0,vw,A]
   .linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,vw2,B]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG hw ATR AE6 hfar hY
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so CqY hG hw ATR
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  have ie:i+v<=e:=by
   clear * - hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  .rcases hfar (OB C) with B|B
   .linarith
   .linarith
  .rcases AE6 with B|⟨B,E⟩|B
   .rcases ATR with A|A
    .linarith
    .linarith
   .rcases ATR with A|A
    .linarith
    .linarith
   .rcases ATR with A|A
    .linarith
    .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  have ie:i+v<=e:=by
   clear * - hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  .specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,E⟩|⟨C,E,D,I⟩|⟨C,E,D,I⟩|⟨C,E,D⟩
   .rcases nu with A|A
    .linarith
    .linarith
   .rcases nu with A|A
    .linarith
    .linarith
   .rcases nu with A|A
    .linarith
    .linarith
   .rcases (show v<=0 \/1<=v from by omega) with gap0|gap0
    .rcases (show w<=0 \/1<=w from by omega) with gap1|gap1
     .linarith only[B,gap0,gap1,hc,hi,hkw,hre,C,D]
     .rcases (show i<=0 \/1<=i from by omega) with gap2|gap2
      .rcases (show r<=1 \/2<=r from by omega) with gap3|gap3
       .linarith only[gap1,gap2,gap3,hs3,hv0]
       .linarith only[b0,B,gap0,gap3,hc,he1u,hi,hs3,so,C,D]
      .linarith only[b0,B,gap0,gap2,hc,he1u,hir,hs3,so,C,D]
    .obtain ⟨va64,vw64,vr64⟩:=hv1 (OD hi hvi gap0)
     rcases (show r-e<=0 \/2<=r-e from OB hp) with gap1|gap1
     .linarith only[gap0,gap1,he1u,hrv]
     .linarith only[b0,B,gap1,hc,he1u,hi,hs3,ie,so,C,D]
  .have y:=ADd (by omega)
   simp only[um9] at y
   rcases nu with A|A
   .linarith
   .linarith
  .have y:=ADd (by omega)
   simp only[um9] at y
   rcases nu with A|A
   .linarith
   .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=OB range
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have K2:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   .exact .inr ⟨h,hv1 h⟩
   .exact .inl (by omega)
  rcases hmc with A|⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩
  .specialize ht A
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F⟩|⟨D,E⟩|⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F,_⟩|⟨D,E⟩
   .linarith
   .linarith
   .linarith
   .obtain B|B:=ubS hp (by decide) 6
    .linarith
    .obtain I|I:=Aab K 8
     .linarith
     .linarith
   .obtain B|B:=ubS hp (by decide) 5
    .linarith
    .obtain I|I:=Aab i 0
     .obtain J|J:=ubS hp (by decide) 6
      .linarith
      .linarith
     .linarith
   .obtain B|B:=Aab r 10
    .linarith
    .obtain I|I:=Aab w 21
     .obtain J|J:=ubS hp (by decide) 5
      .obtain N|N:=Aab i 0
       .linarith
       .linarith
      .rcases K2 with N|⟨N,S,T,U⟩
       .linarith
       .linarith
     .obtain J|J:=Aab (3*r-2*G) 2
      .linarith
      .obtain N|N:=ubS hp (by decide) 5
       .linarith
       .linarith
   .linarith
   .rcases h7 A D with ⟨eq7,y7⟩|ge8
    .rcases K2 with B|⟨B,O,Q,V⟩
     .linarith
     .linarith
    .linarith
  .have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt2 A with mCase|⟨mCase,mZero⟩|mCase
   .linarith only[b0,ext,A,C,hL,he1u,hv0,hvi,hwr,mCase,so,y]
   .linarith only[b0,ext,A,C,he1u,hv0,hvi,hwr,mCase,mZero,so,y]
   .rcases (show v<=0 \/1<=v from by omega) with gap0|gap0
    .rcases (show r-e<=20 \/22<=r-e from OB hp) with gap1|gap1
     .linarith only[A,C,gap1,h2r,hL,ha,he1u,hv0,hy,mCase,y]
     .linarith only[A,C,gap0,gap1,h5,hL,he1u,hi,mCase,y]
    .obtain ⟨va64,vw64,vr64⟩:=hv1 (OD hi hvi gap0)
     linarith only[A,C,gap0,hL,he1u,hi,hwr,hy,mCase,va64,y]
  .have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 A with ⟨B,_⟩|⟨B,O,Q⟩|B
   .linarith
   .rcases (show r-e<=30 \/32<=r-e from OB hp) with gap0|gap0
    .linarith only[A,gap0,ha,he1u,hv0,hvi,hy3]
    .rcases (show v<=0 \/1<=v from by omega) with gap1|gap1
     .rcases (show w<=64 \/65<=w from by omega) with gap2|gap2
      .linarith only[B,O,A,C,gap0,gap1,gap2,hi,y]
      .linarith only[b0,B,O,A,C,gap0,gap2,he1u,hv0,so,y]
     .obtain ⟨va64,vw64,vr64⟩:=hv1 (OD hi hvi gap1)
      linarith only[B,O,A,C,gap1,he1u,hi,hwr,hy,va64,y]
   .linarith
  .have y:=hmt (by omega)
   simp only[um9] at y
   rcases (show v<=0 \/1<=v from by omega) with gap0|gap0
   .linarith only[b0,ext,A,C,gap0,hL,ha,he1u,hi,hwr,hy3,y]
   .obtain ⟨va64,vw64,vr64⟩:=hv1 (OD hi hvi gap0)
    linarith only[b0,A,C,gap0,h2r,hL,he1u,hi,hy,so,va64,y]
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPointHigh1663
section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open MY
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 .left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTr {db dt:ℤ} {kind:ZR} {n:lI}
  (vQ:uwW db dt kind n) (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (a0:ℤ) (ra:EYA a0) (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:GT4 t a0 (um9 a0) P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (hsp:t= -512→n.kU=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  (0<G->K-r+w<0→n.leading+2*G<=K+2*w\/G+n.AOs-n.ABa<=K-r+w) ->
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  (G=0→b= -1 -> -1<=h) ->
  uzt a0 (G/H) n.kU b 0 S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    uzt a0 (G/H) n.kU b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H AE9 AQi δ v G AS7 e hfar AQT Ab2 hc hb hL hL0 hh Tj SX mZ hhneg AP9 A8T ρ qn qh bo
 rcases vQ with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 .simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0<G->AS7-AE9+AQi<0→n.leading+2*G<=AS7+2*AQi\/2*G+AE9-δ<=2*AS7+2*AQi:=by
   intro gp neg
   rcases hfar gp neg with h|h
   .exact Or.inl h
   right
   have low:2*n.ABa<=AE9+δ:=by
    unfold AE9 δ
    linarith only[pr.AmH,pr.uiX,pr.Zd]
   linarith only[low,h,pr.AmB]
  exact MY.uBTu pr j hj b Λ h c t bc V a0 ra S P BLD Q qp val range bc0 bci so hsp neg AQT Ab2 hc hb hL hL0 hh Tj SX mZ hhneg AP9 A8T ρ qn ⟨qh,fun _ BqO=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 .obtain ⟨dK,dr,dw,de⟩:=raw.RA pr
  change AS7-2*db=_ at dK
  change AE9-db=_ at dr
  change AQi+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=Tj g0
  rw[g0] at AP9 hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.BFv
  obtain ⟨hH,YF,_,_⟩:=BhO j hj
  change 16<=H at hH
  change 16∣H at YF
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:AtH 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=Jso a0 (0-0+0) ra hH hzd Ab2
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hhneg g0) AP9
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd YF) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,BLD,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=AE9-3*d+d%2
 let w:=AQi-d+d%2
 let K:=AS7-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.kU+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=Jrj K AE9 AQi δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=um9 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.kU v δ bc (if 0<G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[BLD]
  ring
 rw[eq]
 obtain ⟨hH,YF,_,_⟩:=BhO j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.Awx AQT hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.Awx
 have he:e=0\/e=1:=pr.A7M
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.kU:=pr.BFv
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:AtH K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,OB he,hi',OC v0 hi,hr0,sh.ADK,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.AE6;clear * - par he hr0;omega,sh.AE6⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 .obtain ⟨hw,O1,hn⟩:=sh.CWt h0
  rw[h0] at q AP9 ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=Jso a0 (K-r+w) ra hH hz Ab2
   (by linarith only[hb]) hL0 (Tj h0) (hhneg h0) AP9
  have BbF:H%16=0:=Int.emod_eq_zero_of_dvd YF
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp BbF hw O1 hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=OC hH hg
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=OC hH hg
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH AQT hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have Bzx:v=1→e=1:=fun h=>(v1 h).elim
 have X4:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.kU v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0→a+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro neg
   have eq:K-r+w=AS7-AE9+AQi:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   .left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.KX,sh.first,pr.AmB]
  exact val.X4 q range bc0 bci so' he' Bzx hz YF hgh hw ca py neg
   (MyA ra hH (by linarith only[hb,zz]) AP9)
 by_cases hcG:n.Np<=n.ABa
 .obtain ⟨h2g,hw⟩:=sh.DFc gp hcG
  exact add_nonneg (X4 hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 .have eq:n.leading+2*G-AQi-AE9=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at A8T
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=A8T gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.D1q gp (lt_of_not_ge hcG) hkw
  have CZP:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.AmB
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.AOs-n.ABa) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.AmB,sh.KX,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨OC hs' hH,OC hs' hH⟩)
  have nw:=CG4 hH AQT hg (IBQ ra mg (by omega) two) hb0 hν CZP hΛ hx hx4
  exact add_nonneg (val.Wu q range bc0 bci so' he' hz haG hkw h3w ⟨YF,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 .exact add_nonneg (X4 hw (Or.inr (OB hLf))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.EYD (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=OD hw' hK hi
  have tm:=uve hH ht hL0 SX
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=IBQ ra mg bt AP9
  have m2:2*H<=G->spec.ADd*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=OB hH
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH AQT hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' Bzx hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>Cp0 hH ht ht0 hL0 SX (mZ hq) lp hq) ?_ τρ qn' qh'.1
  intro hq Bhp
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,Bhp]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=M48 ra AP9 hp b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveD48
end ProofsPEMoveD48
