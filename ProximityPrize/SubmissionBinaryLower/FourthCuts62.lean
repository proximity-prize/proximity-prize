import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitHot68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uBVg (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0<=ℓ) (tn:0<=tags) (jm:J<=m) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (du:u<=b) (jG:J<=hG)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (gate:(100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*(5580*l)<=
  31761332596176+121346493*v/\b<=36)\/
  (100000000*t+130003752*n+125922976*m+230849054*J+190561562*z+204273130*i+91946*(5580*l)<=
  31761332596176+121346493*v/\limit=b)\/
  (236000<=t/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)\/
  (t<=236000/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)) (hot:276900<=t):
 ℓ+J<=1476740/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+8*(b+z-limit)<=15100000/\
 104*(1048575+i)+24*t+80*(b+z-limit)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\
 (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+23999900/\
 10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\
 2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
 100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+439*(2*(1048575+i)-3*t-6):=by
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[hb,hu,hz,hi,ha,jt,ql,qn,cap,jm,jG,hot,g]
  ·linarith only[hb,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad,hot]
  ·linarith only[pn,pm,hu,hz,hi,ha,jp,gn,hp,cap,ml,sh,h]
  ·linarith only[pn,pm,hb,hu,hz,ha,lm,gn,hp,qn,cap,jm,sh,bad]
  ·linarith only[hu,hi,ha,gn,hp,ql,qn,cap,tn,sh,jG,tl,dτ,hot,g,h]
  ·linarith only[hu,hi,ha,jt,gn,hp,ql,qn,cap,jm,jG,bad,g,h]
  ·linarith only[hu,ha,jt,ln,gn,hp,ql,qn,cap,jm,jG,bad,g,h]
  ·linarith only[pm,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[pm,hb,hu,hz,hi,ha,jt,hp,ql,qn,cap,hot,g]
  ·linarith only[hb,hu,hz,hi,ha,jt,lm,gn,hp,qn,cap,sh,bad,hot]
  ·linarith only[pn,pm,hu,hi,ha,jp,lm,gn,hp,cap,ml,sh,bad,h]
  ·linarith only[pn,pm,hb,hu,hz,ha,lm,gn,hp,qn,cap,sh,jG,bad]
  ·linarith only[hu,hi,ha,gn,hp,ql,qn,cap,tn,sh,jG,tl,dτ,hot,g,h]
  ·linarith only[hu,hi,ha,jt,ln,gn,ql,qn,cap,jm,jG,bad,g,h]
  ·linarith only[hu,ha,jt,ln,gn,hp,ql,qn,cap,jm,jG,bad,g,h]
  ·linarith only[pm,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[hu,hz,hi,ha,jt,ql,qn,cap,rl,jm,sh,jG,hot,g]
  ·linarith only[hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad,hot,h]
  ·linarith only[pn,pm,pv,hu,hz,hi,ha,jp,ln,hp,cap,ml,sh,g]
  ·linarith only[pn,pm,hu,hz,ha,jt,lm,gn,hp,qn,cap,sh,bad,h]
  ·linarith only[hu,hz,hi,ha,jp,ln,gn,hp,ql,qn,cap,sh,hot,g]
  ·linarith only[hu,hz,hi,ha,jt,ln,gn,hp,ql,qn,cap,jm,bad,g]
  ·linarith only[hu,hz,hi,ha,jt,ln,gn,hp,ql,qn,cap,jm,bad,g]
  ·linarith only[pn,pm,hu,hz,hi,ha,gn,hp,qn,cap,sh,jG,bad,g]
 ·clear * - ht hot;omega
theorem uDA5 (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
 (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287028000000)
 (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0<=ℓ) (tn:0<=tags) (jm:J<=m) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (du:u<=b) (jG:J<=hG)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (gate:(100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*(5580*l)<=
  31761332596176+121346493*v/\b<=36)\/
  (100000000*t+130003752*n+125922976*m+230849054*J+190561562*z+204273130*i+91946*(5580*l)<=
  31761332596176+121346493*v/\limit=b)\/
  (236000<=t/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)\/
  (t<=236000/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)) (hot:276900<=t):
 170000<=t/\t<=372000/\b<=10400/\z<=4900/\i<=4800/\b+z<=10400/\4194300+t+4*i<=4582500/\4*b+17*z+13*i+191500<=t/\
 4545995067+39400*v+5050*o+202775*i+285418*b+54042*u+
  354475*z+63642*hG+216184*ℓ+216184*J<19433*t+17866*m+400136*limit+21066*n/\
 21*(ℓ+J)+8*(u+z)+2*z+4<=127000/\
 21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=472000/\
 7093000+4*n+2*m+2*J+4*b+u+z<=7147780+t/\
 t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=664200:=by
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[hot]
  ·linarith only[pn,pm,hu,hi,ha,lm,gn,hp,cap,jm,bad,g,h]
  ·linarith only[h]
  ·linarith only[pn,pm,pv,hb,hu,hi,ha,jp,ln,hp,cap,g]
  ·linarith only[pn,pm,pv,hb,hu,hz,ha,jp,ln,hp,cap,g]
  ·linarith only[pn,pm,pv,hu,hi,ha,jp,ln,hp,cap,g,h]
  ·linarith only[pn,pm,hb,hu,hz,ha,jt,lm,gn,hp,cap,sh41,bad]
  ·linarith only[pn,pv,hb,hu,hi,ha,jp,ln,hp,cap,hot,g]
  ·linarith only[pm,pv,hu,hi,ha,jp,ln,gn,ql,qn,cap,wide,hz0,g,h]
  ·linarith only[pv,hb,hz,hi,ha,jt,hp,ql,qn,wide,on0,jm,du,g]
  ·linarith only[pv,hz,hi,ha,jt,ql,cap,sh41,du,jG,hot,g,h]
  ·linarith only[pn,hu,hz,hi,ha,lm,gn,hp,cap,sh,jG,bad,hot]
  ·linarith only[mu,pn,hb,hu,hi,ha,jp,hp,cap,sh,dτ,hot]
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[hot]
  ·linarith only[pn,pm,hu,ha,jt,lm,gn,cap,jm,jG,bad,g,h]
  ·linarith only[pn,pv,hu,hi,ha,jt,lm,cap,jm,jG,bad,g,h]
  ·linarith only[pn,pm,pv,hb,hu,hi,ha,jp,ln,hp,cap,g]
  ·linarith only[pn,pm,pv,hb,hu,hz,ha,jp,ln,hp,cap,g]
  ·linarith only[pn,pm,pv,hu,hi,ha,jp,ln,hp,cap,bad,g,h]
  ·linarith only[pn,pm,hb,hu,hz,ha,lm,gn,hp,cap,sh41,jG,bad]
  ·linarith only[pn,pv,hb,hu,hi,ha,jp,ln,hp,cap,hot,g]
  ·linarith only[pm,pv,hu,hi,ha,jp,ln,gn,ql,qn,cap,wide,hz0,g,h]
  ·linarith only[pv,hb,hz,hi,ha,jt,ql,qn,cap,jm,du,jG,g]
  ·linarith only[pv,hi,ha,jt,ql,qn,cap,sh41,du,jG,bad,hot,g,h]
  ·linarith only[pn,hu,hz,hi,ha,jt,lm,gn,hp,cap,sh,bad,hot]
  ·linarith only[mu,pn,hb,hu,hi,ha,jp,hp,cap,sh,dτ,hot]
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[hot]
  ·linarith only[pn,pm,hu,hz,hi,ha,jp,ln,gn,hp,cap,bad,g]
  ·linarith only[pn,pm,pv,hu,hz,hi,ha,jp,hp,cap,sh41]
  ·linarith only[mu74,pn,pm,pv,hu,hi,ha,jp,ln,hp,cap,rl,dτ,g]
  ·linarith only[mu74,pn,pm,pv,hu,hz,ha,jp,ln,hp,cap,rl,dτ,g]
  ·linarith only[pn,pm,pv,hu,hz,hi,ha,jp,hp,cap,sh41]
  ·linarith only[pn,pm,hu,hz,ha,jp,gn,hp,cap,sh41,bad,h,g]
  ·linarith only[mu74,pn,pv,hu,hi,ha,jp,ln,hp,cap,rl,dτ,hot,g]
  ·linarith only[pm,pv,hu,hi,ha,jp,ln,gn,ql,qn,cap,wide,hz0,h,g]
  ·linarith only[pv,hz,hi,ha,jt,ql,qn,cap,rl,jm,sh41,du,jG,g]
  ·linarith only[pv,hz,hi,ha,jt,ql,qn,cap,rl,jm,sh41,du,jG,g]
  ·linarith only[pn,hu,hz,hi,ha,jt,lm,gn,hp,cap,sh,bad,hot]
  ·linarith only[mu,pn,hu,hi,ha,jp,hp,cap,sh,dτ,hot,h]
 ·clear * - ht hot;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitHot68
section UnitFourthCuts62
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uBVf (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0<=ℓ) (tn:0<=tags) (jm:J<=m) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (du:u<=b) (jG:J<=hG)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
  31788654280121+120384304*v/\b<=36)\/
  (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
  31788654280121+120384304*v/\limit=b)\/
  (b+n<=32/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+10240*b-8192*limit)<=31788654280121+120384304*v+6555046127+660427630*b)\/
  (33<=b+n/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+8880*b-7104*limit)<=31788654280121+120384304*v+4872183446+555046127*b)) (cold:t<=276900):
 ℓ+J<=1476740/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+8*(b+z-limit)<=15100000/\
 104*(1048575+i)+24*t+80*(b+z-limit)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\
 (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+23999900/\
 10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))/\
 2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
 100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*ℓ-4*J+t-(318221+2*v)+11*(b+z))+439*(2*(1048575+i)-3*t-6):=by
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[pv,hb,hu,hz,hi,ha,jt,ql,qn,wide,on0,jm,jG,g]
  ·linarith only[pv,hb,hu,hz,hi,ha,lm,gn,hp,qn,wide,on0,sh,jG,bad]
  ·linarith only[pn,pv,hu,hi,ha,jp,gn,hp,wide,on0,ml,tn,tl,dτ,cold,h]
  ·linarith only[pn,hb,hu,hz,ha,ln,gn,hp,qn,cap,wide,on0,tn,tl,dτ,cold,g]
  ·linarith only[pv,hb,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad]
  ·linarith only[hu,ha,jt,gn,hp,ql,qn,cap,sh,jG,bad,cold,g,h]
  ·linarith only[hu,hz,hi,ha,gn,hp,ql,qn,cap,sh,jG,bad,cold,g]
  ·linarith only[hb,hu,hz,hi,ha,gn,hp,ql,qn,cap,sh,jG,cold,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[pv,hb,hu,hz,hi,ha,jt,ql,qn,cap,jm,jG,g]
  ·linarith only[pv,hb,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad]
  ·linarith only[pn,pv,hu,hi,ha,jp,gn,hp,cap,ml,tn,tl,dτ,cold,h]
  ·linarith only[pn,hb,hu,hz,ha,ln,gn,hp,qn,cap,wide,on0,tn,tl,dτ,cold,g]
  ·linarith only[pv,hb,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad]
  ·linarith only[hu,ha,jt,gn,hp,ql,qn,cap,sh,jG,bad,cold,g,h]
  ·linarith only[hu,ha,jt,gn,hp,ql,qn,cap,sh,jG,bad,cold,g,h]
  ·linarith only[hb,hu,hz,hi,ha,gn,hp,ql,qn,cap,sh,jG,cold,g]
 ·clear * - pn ht h;omega
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[pv,hu,hz,hi,ha,jt,ql,qn,cap,rl,jm,sh,jG,g]
  ·linarith only[pv,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,bad,ht,g]
  ·linarith only[pn,pv,hu,hz,hi,ha,jp,ln,hp,cap,ml,sh,cold,g]
  ·linarith only[hu,hz,ha,jp,ln,gn,hp,ql,cap,tn,sh,tl,dτ,cold,ht,g]
  ·linarith only[pv,hu,hz,hi,ha,lm,gn,hp,qn,cap,sh,jG,bad,g]
  ·linarith only[hu,hz,hi,ha,jt,ln,gn,hp,ql,qn,cap,bad,cold,g]
  ·linarith only[hu,hi,ha,jt,gn,hp,ql,qn,cap,sh,jG,bad,cold,g]
  ·linarith only[hu,hz,hi,ha,jt,gn,hp,ql,qn,cap,sh,bad,cold,g]
def Cold77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 (b<=36/\100000000*t+138041932*n+129266907*m+160517726*z+176774920*i+249619562*J+2298235*E+511436326*l<=120384519*v+31791271968695)\/
 (limit=b/\100000000*t+138041932*n+129266907*m+148387888*z+159070331*i+217246502*J+2298235*E+511436326*l<=120384519*v+31791271968695)\/
 (100000000*t+138041932*n+129266907*m+170093635*b+160517726*z+176774920*i+249619562*J+2298235*E+511436326*l<=120384519*v+580204992*limit+31800079488342/\
  100000000*t+131371655*n+122883814*m+125783524*b+63957965*z+213530466*J+5059389*E+505875670*l<=108580833*v+6318163*τ+573896640*limit+30126268988790)\/
 (97625*v+35375*u+43125*hG+24990324609<=79130*t+341207*n+80087*m+283875*b+100150*z+58240*i+194245*J/\
  3250563163840*t+23623807503916*n+6348845003291*m+3420791932000*u+7815856752350*z+13641029197320*i+8431119635210*J+250565070875*E+4170223380000*hG<=3684503459975*v+8906490128125*b+1050834172442630262/\
  666751962560*t+4560672197019*n+1147426224014*m+676719788000*u+940146716570*J+110319977145*E+824976420000*hG<=500049747565*v+2687787215180*b+521254856375*z+1114124677120*i+137767544215*τ+178923418096297758/\
  100000000*t+138298658*n+129266102*m+276663804*b+160568235*z+176824320*i+251046638*J+511436326*l<=120384304*v+693730462*limit+31794880303343)
theorem Cold77.tier13 { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i)
 (ha:0<=a) (jp:0<=J) (jt:J<=z) (ln:0<=l) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n) (jG:J<=hG) (dτ:τ+4*z+4*i+a<=t)
 (cap:11*v+12*b+7*u+18*z+18*i+2*a+5*J+5*hG+2097166<=7*t+8*n+8*m)
 (side:t<=276900)
 (direct76:1000000*t+2389827*n+1194786*m+33948*tags<1126174*v+75685*τ+294571006716)
 (hotRow75:1000000*t+2457319*n+1228544*m+50796*tags<1135902*v+63156*τ+301158345376)
 (etags:tags<=E+v)
 (test:Cold77 t n m v b u z i a J τ tags ℓ hG limit l E):10000*t+1797*n+12281*m+10875*b+3475*z+5200*i+9876*J+32760*ℓ+400*tags<11600*v+9600*u+4800*a+400*τ+5400*hG+50400*limit+3073247344:=by
 rcases test with ⟨bound,ex⟩|⟨bound,ex⟩|⟨ex,xCut⟩|⟨nH0,preX,xCut,last⟩
 ·linarith only [jt,ql,qn,jG,dτ,side,direct76,hotRow75,etags,bound,ex,pv,hu,ha,hp,gn,ln]
 ·linarith only [jt,ql,qn,jG,dτ,side,direct76,hotRow75,etags,bound,ex,pv,hb,hu,ha,hp,ln]
 ·linarith only [ql,qn,dτ,side,direct76,hotRow75,etags,ex,xCut,pv,hu,hz,ha,jp,hp,gn,ln]
 ·linarith only [ql,qn,cap,side,etags,last,nH0,preX,xCut,pv,hu,hz,hi,ha,jp,hp,ln]
theorem Cold77.transfer { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (ln:0<=l) (gn:0<=limit) (ql:ℓ<=l+10) (qn:ℓ<=n)
 (miss:88663*n+97625*v+35375*u+43125*hG+654150*limit+24990324609<=79130*t+80087*m+283875*b+100150*z+58240*i+194245*J+429870*ℓ) (ex:100000000*t+138041932*n+129266907*m+170093635*b+160517726*z+176774920*i+249619562*J+2298235*E+511436326*l<=120384519*v+580204992*limit+31800079488342) (xCut:100000000*t+131371655*n+122883814*m+125783524*b+63957965*z+213530466*J+5059389*E+505875670*l<=108580833*v+6318163*τ+573896640*limit+30126268988790) :
 97625*v+35375*u+43125*hG+24990324609<=79130*t+341207*n+80087*m+283875*b+100150*z+58240*i+194245*J/\
 3250563163840*t+23623807503916*n+6348845003291*m+3420791932000*u+7815856752350*z+13641029197320*i+8431119635210*J+250565070875*E+4170223380000*hG<=3684503459975*v+8906490128125*b+1050834172442630262/\
 666751962560*t+4560672197019*n+1147426224014*m+676719788000*u+940146716570*J+110319977145*E+824976420000*hG<=500049747565*v+2687787215180*b+521254856375*z+1114124677120*i+137767544215*τ+178923418096297758:=by
 refine ⟨?_,?_,?_⟩
 ·linarith only [miss,qn,gn]
 ·linarith only [miss,ql,ln,ex]
 ·linarith only [miss,ql,ln,xCut]
def ColdStart77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 (100000000*t+138041932*n+129266907*m+170093635*b+160517726*z+176774920*i+249619562*J+2298235*E+511436326*l<=120384519*v+580204992*limit+31800079488342/\
  100000000*t+131371655*n+122883814*m+125783524*b+63957965*z+213530466*J+5059389*E+505875670*l<=108580833*v+6318163*τ+573896640*limit+30126268988790)
def ColdCarry77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 97625*v+35375*u+43125*hG+24990324609<=79130*t+341207*n+80087*m+283875*b+100150*z+58240*i+194245*J/\
 3250563163840*t+23623807503916*n+6348845003291*m+3420791932000*u+7815856752350*z+13641029197320*i+8431119635210*J+250565070875*E+4170223380000*hG<=3684503459975*v+8906490128125*b+1050834172442630262/\
 666751962560*t+4560672197019*n+1147426224014*m+676719788000*u+940146716570*J+110319977145*E+824976420000*hG<=500049747565*v+2687787215180*b+521254856375*z+1114124677120*i+137767544215*τ+178923418096297758
theorem Cold77.carry { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (ln:0<=l) (gn:0<=limit) (ql:ℓ<=l+10) (qn:ℓ<=n)
 (miss:88663*n+97625*v+35375*u+43125*hG+654150*limit+24990324609<=79130*t+80087*m+283875*b+100150*z+58240*i+194245*J+429870*ℓ)
 (start:ColdStart77 t n m v b u z i a J τ tags ℓ hG limit l E):ColdCarry77 t n m v b u z i a J τ tags ℓ hG limit l E:=
 @Cold77.transfer t n m v b u z i a J τ tags ℓ hG limit l E ln gn ql qn miss start.1 start.2
theorem Cold77.resume { t n m v b u z i a J τ tags ℓ hG limit l E l' c' ℓ' : ℤ }
 (carry:ColdCarry77 t n m v b u z i a J τ tags ℓ hG limit l E)
 (step:100000000*t+138298658*n+129266102*m+276663804*b+160568235*z+176824320*i+251046638*J+511436326*l'<=120384304*v+693730462*c'+31794880303343) :
 Cold77 t n m v b u z i a J τ tags ℓ' hG c' l' E:=
 .inr (.inr (.inr ⟨carry.1,carry.2.1,carry.2.2,step⟩))
def Late77 (t n m v b z i J limit l:ℤ):Prop:=
 ((37<=b/\b<=1250/\
  (100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741\/
  100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412))\/
  (1251<=b/\b<=3770/\
   (100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741\/
   100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412\/
   100000000*t+130003752*n+125922976*m+391919731*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+806182528*limit+31759282053474\/
   100000000*t+130003752*n+125922976*m+412881849*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+833766328*limit+31759828925464\/
   100000000*t+130003752*n+125922976*m+426387072*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+852155528*limit+31760232283787))\/
  (3771<=b/\b<=6500/\
   (100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741\/
   100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412\/
   100000000*t+130003752*n+125922976*m+377475462*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+787793328*limit+31758956249144\/
   100000000*t+130003752*n+125922976*m+391919731*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+806182528*limit+31759282053474\/
   100000000*t+130003752*n+125922976*m+412881849*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+833766328*limit+31759828925464))\/
  (6501<=b/\b<=10400/\
   (100000000*t+130003752*n+125922976*m+299619845*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+695847328*limit+31757792551461\/
   100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741\/
   100000000*t+130003752*n+125922976*m+347460071*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+751014928*limit+31758397705278\/
   100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412\/
   100000000*t+130003752*n+125922976*m+377475462*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+787793328*limit+31758956249144)))
def Hot77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 (b<=36/\100000000*t+133911500*n+128611622*m+150394213*z+165690299*i+239245507*J+3650301*E+524084760*l<=118866745*v+31871367476016)\/
 (limit=b/\100000000*t+133911500*n+128611622*m+139072641*z+149096615*i+208910870*J+3650301*E+524084760*l<=118866745*v+31871367476016)\/
 (100000000*t+133911500*n+128611622*m+163264534*b+150394213*z+165690299*i+239245507*J+3650301*E+524084760*l<=118866745*v+616879696*limit+31879282554271/\
  100000000*t+151200570*n+122883814*m+124298205*b+63957965*z+213530466*J+5059389*E+450780300*l<=108580833*v+6318163*τ+530595880*limit+30125543605652)\/
 (86750*v+22250*u+28500*a+38750*hG+21058138359<=66005*t+326207*n+65087*m+306375*b+133900*z+91990*i+189870*J/\
  12348927832760*t+75772903825724*n+21990221878874*m+6862786618000*u+7890091569775*z+25819772927905*i+8790535668000*a+19687750262265*J+1193922199575*E+11952044110000*hG<=12121183806875*v+41098510972950*b+3933073237199855493/\
  3039301894060*t+15391101357394*n+4584955288654*m+1180575833000*u+1512198258000*a+3893671459830*J+330959931435*E+2056059035000*hG<=2499895931695*v+8125164193425*b+2920868552725*z+4880951500120*i+413302632645*τ+853554376839125088/\
  Late77 t n m v b z i J limit l)
theorem Hot77.tier13 { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i)
 (ha:0<=a) (jp:0<=J) (jt:J<=z) (ln:0<=l) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n) (jG:J<=hG) (dτ:τ+4*z+4*i+a<=t)
 (cap:11*v+12*b+7*u+18*z+18*i+2*a+5*J+5*hG+2097166<=7*t+8*n+8*m)
 (side:276900<=t)
 (direct76:1000000*t+2389827*n+1194786*m+33948*tags<1126174*v+75685*τ+294571006716)
 (hotRow75:1000000*t+2457319*n+1228544*m+50796*tags<1135902*v+63156*τ+301158345376)
 (etags:tags<=E+v)
 (test:Hot77 t n m v b u z i a J τ tags ℓ hG limit l E):10000*t+1797*n+12281*m+10875*b+3475*z+5200*i+9876*J+32760*ℓ+400*tags<11600*v+9600*u+4800*a+400*τ+5400*hG+50400*limit+3073247344:=by
 rcases test with ⟨bound,ex⟩|⟨bound,ex⟩|⟨ex,xCut⟩|⟨nH0,preX,xCut,last⟩
 ·linarith only [jt,ql,qn,jG,dτ,cap,bound,direct76,hotRow75,etags,ex,pm,hu,hi,ha,hp,gn]
 ·linarith only [jt,ql,qn,jG,dτ,cap,bound,direct76,hotRow75,etags,ex,pm,hb,hu,ha,hp,ln]
 ·linarith only [ql,qn,dτ,cap,direct76,etags,ex,xCut,pm,hu,hz,hi,ha,jp,hp,gn,ln]
 rcases last with ⟨db,bound,kfail|kfail⟩|⟨db,bound,kfail|kfail|kfail|kfail|kfail⟩|⟨db,bound,kfail|kfail|kfail|kfail|kfail⟩|⟨db,bound,kfail|kfail|kfail|kfail|kfail⟩
 ·linarith only [ql,qn,bound,direct76,etags,kfail,preX,pm,pv,hu,hz,hi,ha,jp,hp,gn,ln]
 ·linarith only [ql,qn,direct76,etags,kfail,nH0,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,etags,kfail,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,gn,ln]
 ·linarith only [ql,qn,db,etags,kfail,nH0,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,db,etags,kfail,nH0,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,db,direct76,etags,kfail,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,db,direct76,etags,kfail,preX,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,etags,kfail,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,etags,kfail,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,db,hotRow75,etags,kfail,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,db,hotRow75,etags,kfail,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,db,hotRow75,etags,kfail,xCut,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,hotRow75,kfail,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,hotRow75,kfail,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,hotRow75,kfail,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,hotRow75,kfail,pm,pv,hu,hz,hi,ha,jp,hp,ln]
 ·linarith only [ql,qn,dτ,cap,db,hotRow75,kfail,pm,pv,hu,hz,hi,ha,jp,hp,ln]
theorem Hot77.transfer { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (ln:0<=l) (gn:0<=limit) (ql:ℓ<=l+10) (qn:ℓ<=n)
 (miss:103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359<=66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ) (ex:100000000*t+133911500*n+128611622*m+163264534*b+150394213*z+165690299*i+239245507*J+3650301*E+524084760*l<=118866745*v+616879696*limit+31879282554271) (xCut:100000000*t+151200570*n+122883814*m+124298205*b+63957965*z+213530466*J+5059389*E+450780300*l<=108580833*v+6318163*τ+530595880*limit+30125543605652) :
 86750*v+22250*u+28500*a+38750*hG+21058138359<=66005*t+326207*n+65087*m+306375*b+133900*z+91990*i+189870*J/\
 12348927832760*t+75772903825724*n+21990221878874*m+6862786618000*u+7890091569775*z+25819772927905*i+8790535668000*a+19687750262265*J+1193922199575*E+11952044110000*hG<=12121183806875*v+41098510972950*b+3933073237199855493/\
 3039301894060*t+15391101357394*n+4584955288654*m+1180575833000*u+1512198258000*a+3893671459830*J+330959931435*E+2056059035000*hG<=2499895931695*v+8125164193425*b+2920868552725*z+4880951500120*i+413302632645*τ+853554376839125088:=by
 refine ⟨?_,?_,?_⟩
 ·linarith only [miss,qn,gn]
 ·linarith only [miss,ql,ln,ex]
 ·linarith only [miss,ql,ln,xCut]
def HotStart77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 (100000000*t+133911500*n+128611622*m+163264534*b+150394213*z+165690299*i+239245507*J+3650301*E+524084760*l<=118866745*v+616879696*limit+31879282554271/\
  100000000*t+151200570*n+122883814*m+124298205*b+63957965*z+213530466*J+5059389*E+450780300*l<=108580833*v+6318163*τ+530595880*limit+30125543605652)
def HotCarry77 (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ):Prop:=
 86750*v+22250*u+28500*a+38750*hG+21058138359<=66005*t+326207*n+65087*m+306375*b+133900*z+91990*i+189870*J/\
 12348927832760*t+75772903825724*n+21990221878874*m+6862786618000*u+7890091569775*z+25819772927905*i+8790535668000*a+19687750262265*J+1193922199575*E+11952044110000*hG<=12121183806875*v+41098510972950*b+3933073237199855493/\
 3039301894060*t+15391101357394*n+4584955288654*m+1180575833000*u+1512198258000*a+3893671459830*J+330959931435*E+2056059035000*hG<=2499895931695*v+8125164193425*b+2920868552725*z+4880951500120*i+413302632645*τ+853554376839125088
theorem Hot77.carry { t n m v b u z i a J τ tags ℓ hG limit l E:ℤ }
 (ln:0<=l) (gn:0<=limit) (ql:ℓ<=l+10) (qn:ℓ<=n)
 (miss:103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359<=66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ)
 (start:HotStart77 t n m v b u z i a J τ tags ℓ hG limit l E):HotCarry77 t n m v b u z i a J τ tags ℓ hG limit l E:=
 @Hot77.transfer t n m v b u z i a J τ tags ℓ hG limit l E ln gn ql qn miss start.1 start.2
theorem Hot77.resume { t n m v b u z i a J τ tags ℓ hG limit l E l' c' ℓ' : ℤ }
 (carry:HotCarry77 t n m v b u z i a J τ tags ℓ hG limit l E)
 (step:Late77 t n m v b z i J c' l') :
 Hot77 t n m v b u z i a J τ tags ℓ' hG c' l' E:=
 .inr (.inr (.inr ⟨carry.1,carry.2.1,carry.2.2,step⟩))
theorem uCXu (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (du:u<=b) (jG:J<=hG) (jm:J<=m) (tn:0<=tags) (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v) (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (r71a:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(tags-v)<301276355165)
 (r71b:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(tags-v)<298266541879)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (direct76:1000000*t+2389827*n+1194786*m-1092226*v-75685*τ+33948*(tags-v)<294571006716)
 (hotRow75:1000000*t+2457319*n+1228544*m-1085106*v-63156*τ+50796*(tags-v)<301158345376)
 (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
  31788654280121+120384304*v/\b<=36)\/
  (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
  31788654280121+120384304*v/\limit=b)\/
  (b+n<=32/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+10240*b-8192*limit)<=31788654280121+120384304*v+6555046127+660427630*b)\/
  (33<=b+n/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+8880*b-7104*limit)<=31788654280121+120384304*v+4872183446+555046127*b)) (cold:t<=276900)
 (etags:tags<=E+v) (test:Cold77 t n m v b u z i a J τ tags ℓ hG limit l E):
 ((32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432)\/
  (30000*t+5391*n+36843*m+32625*b+10425*z+15600*i+29628*J+1200*tags+98280*ℓ <
   34800*v+28800*u+1200*τ+16200*hG+151200*limit+14400*a+9219742032))/\
 (712170*t+720783*m+912375*b+901350*z+524160*i+1748205*J+3868830*ℓ <
  797967*n+878625*v+318375*u+388125*hG+2602350*limit+224912921481)/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569):=by
 have thirteen:=Cold77.tier13 pm pv hb hu hz hi ha jp jt ln gn hp ql qn jG dτ
  (by linarith only [cap]) cold (by linarith only [direct76])
  (by linarith only [hotRow75]) etags test
 refine ⟨.inr (by linarith only [thirteen]),?_⟩
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·exact ⟨by linarith only[pv,hu,hi,ha,ln,gn,hp,ql,qn,cap,jG,cold,g,h],by linarith only[pv,hu,hi,ha,jp,ln,gn,hp,ql,qn,cap,cold,g,h]⟩
 ·exact ⟨by linarith only[pv,hu,hi,ha,jt,ln,gn,ql,qn,cap,jG,cold,g,h],by linarith only[pv,hu,hi,ha,ln,gn,hp,ql,qn,cap,jG,cold,g,h]⟩
 ·exfalso
  clear * - ht h pn
  omega
 ·exact ⟨by linarith only[pv,hu,hi,ha,jt,ln,ql,qn,cap,jG,mu,sh41,dτ,cold,g],by linarith only[pv,hu,hz,hi,ha,jp,ln,hp,ql,qn,cap,sh41,cold,g]⟩
theorem uCXv (t n m v b u z i a J τ tags ℓ hG limit l E:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (du:u<=b) (jG:J<=hG) (jm:J<=m) (tn:0<=tags) (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v) (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (hotRow75:1000000*t+2457319*n+1228544*m-1085106*v-63156*τ+50796*(tags-v)<301158345376)
 (r71a:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(tags-v)<301276355165)
 (r71b:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(tags-v)<298266541879)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (zYN:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(tags-v)<441195186362)
 (direct76:1000000*t+2389827*n+1194786*m-1092226*v-75685*τ+33948*(tags-v)<294571006716)
 (gate:(100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*(5580*l)<=
  31761332596176+121346493*v/\b<=36)\/
  (100000000*t+130003752*n+125922976*m+230849054*J+190561562*z+204273130*i+91946*(5580*l)<=
  31761332596176+121346493*v/\limit=b)\/
  (236000<=t/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)\/
  (t<=236000/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)) (hot:276900<=t)
 (etags:tags<=E+v) (test:Hot77 t n m v b u z i a J τ tags ℓ hG limit l E):
 ((32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
  39200*v+31600*u+1200*τ+18200*hG+151200*limit+10058608432)\/
 (30000*t+5391*n+36843*m+32625*b+10425*z+15600*i+29628*J+1200*tags+98280*ℓ <
  34800*v+28800*u+1200*τ+16200*hG+151200*limit+14400*a+9219742032))/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2839899439569):=by
 have thirteen:=Hot77.tier13 pm pv hb hu hz hi ha jp jt ln gn hp ql qn jG dτ
  (by linarith only [cap]) hot (by linarith only [direct76])
  (by linarith only [hotRow75]) etags test
 refine ⟨.inr (by linarith only [thirteen]),?_⟩
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·linarith only[pv,hu,hi,ha,jp,ln,gn,hp,ql,qn,cap,hot,g,h]
 ·linarith only[pv,hu,hi,ha,ln,gn,hp,ql,qn,cap,jG,hot,g,h]
 ·linarith only[pv,hu,hz,hi,ha,jt,ln,hp,ql,qn,cap,sh41,hot,g]
 ·exfalso
  clear * - ht hot
  omega
theorem Xcold77 (t n m v b z J τ E S:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hz:0<=z) (jp:0<=J)
 (tp:0<=τ) (ep:0<=E) (sp:0<=S)
 (paid:108580833*v+591587276*b+6318163*τ+30126268988790<100000000*t+131371655*n+122883814*m+63957965*z+213530466*J+5059389*E+80785*S) :
 3821616291302735*v+20821413516870912*b+222354384707806*τ+1060194895545886225998<3519604876807509*t+4644440369562604*n+4325024729013610*m+2253379249438117*z+7618870877434503*J+178599213295085*E+2843334070311*S/\
 3821218506537387*v+20821413516870912*b+222374337719192*τ+1060251849507349322577<3519604368098098*t+4623762520293236*n+4325077286257534*m+2251294212931229*z+7515693543410327*J+178070509261167*E+2843842779722*S/\
 3821234961750443*v+20821413516870912*b+222334399557332*τ+1060319468175188544495<3519584415086712*t+4623815614066612*n+4325130380030910*m+2251054583891101*z+7515385008165527*J+178093199457295*E+2843810640634*S/\
 7643232567676988*v+41642827033741824*b+444708768546988*τ+2120389786952454309425<7039209739866115*t+9288880720970897*n+8650049441132263*m+4506758490069181*z+15237741725047883*J+357198425892022*E+5686668129515*S/\
 7642436998146292*v+41642827033741824*b+444748674569760*τ+2120503694875380502583<7039208722447293*t+9247525022432161*n+8650154555620111*m+4502588417055405*z+15031387056999531*J+356141017824186*E+5687685548337*S/\
 7642469908572404*v+41642827033741824*b+444668798246040*τ+2120638932211058946419<7039168816424521*t+9247631209978913*n+8650260743166863*m+4502109158975149*z+15030769986509931*J+356186398216442*E+5687621270161*S:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [paid,pn,pm,pv,hb,hz,jp,tp,ep,sp]
theorem Xhot77 (t n m v b z J τ E S:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hz:0<=z) (jp:0<=J)
 (tp:0<=τ) (ep:0<=E) (sp:0<=S)
 (paid:108580833*v+538946645*b+6318163*τ+30125543605652<100000000*t+151200570*n+122883814*m+63957965*z+213530466*J+5059389*E+80785*S) :
 3821616291302735*v+18968682079537344*b+222354384707806*τ+1060169365074052307902<3519604876807509*t+5339753341301385*n+4325024729013610*m+2253379249438117*z+7618870877434503*J+178599213295085*E+2843334070311*S/\
 3821218506537387*v+18968682079537344*b+222374337719192*τ+1060226319035515404481<3519604368098098*t+5321661888410209*n+4325077286257534*m+2251294212931229*z+7515693543410327*J+178070509261167*E+2843842779722*S/\
 3821234961750443*v+18968682079537344*b+222334399557332*τ+1060293937703354626399<3519584415086712*t+5321714982183585*n+4325130380030910*m+2251054583891101*z+7515385008165527*J+178093199457295*E+2843810640634*S/\
 7643232567676988*v+37937364159074688*b+444708768546988*τ+2120338726008786473233<7039209739866115*t+10679506661733758*n+8650049441132263*m+4506758490069181*z+15237741725047883*J+357198425892022*E+5686668129515*S/\
 7642436998146292*v+37937364159074688*b+444748674569760*τ+2120452633931712666391<7039208722447293*t+10643323755951406*n+8650154555620111*m+4502588417055405*z+15031387056999531*J+356141017824186*E+5687685548337*S/\
 7642469908572404*v+37937364159074688*b+444668798246040*τ+2120587871267391110227<7039168816424521*t+10643429943498158*n+8650260743166863*m+4502109158975149*z+15030769986509931*J+356186398216442*E+5687621270161*S:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [paid,pn,pm,pv,hb,hz,jp,tp,ep,sp]
theorem Yhot77 (t n m v b z J τ E S:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hz:0<=z) (jp:0<=J)
 (tp:0<=τ) (ep:0<=E) (sp:0<=S)
 (paid:109896877*v+307998371*b+9589497*τ+28711673205759<100000000*t+167012961*n+114892473*m+97279458*z+228978969*J+423*E+55334*S) :
 17538078473815726*v+49151814822549912*b+1530154987151346*τ+4580117283451075346930<15958668717081346*t+26698576412524124*n+18335309202208650*m+15546048455497938*z+36928305014117546*J+67549727136*E+8830640804213*S/\
 17535928908183520*v+49151814822549912*b+1530355827589718*τ+4581179075856587619514<15958666748780395*t+26653041929681178*n+18335859934287362*m+15526720470187988*z+36543575101740728*J+620543201448*E+8832609105164*S/\
 17535803591286896*v+49151814822549912*b+1529953957982708*τ+4581942580248164476457<15958465908342023*t+26653594531900026*n+18336412536506210*m+15524309252309572*z+36541530775499416*J+1173145420296*E+8832420374898*S/\
 35076156889169778*v+98303629645099824*b+3060309969201874*τ+9160234551642985347496<31917337380965369*t+53397152736028994*n+36670618343298500*m+31092096859148900*z+73856609904949950*J+135099454272*E+17661281578990*S/\
 35071857757905366*v+98303629645099824*b+3060711650078618*τ+9162358136454009892664<31917333444363467*t+53306083770343102*n+36671719807455924*m+31053440888529000*z+73087150080196314*J+1241086402896*E+17665218180892*S/\
 35071607124112118*v+98303629645099824*b+3059907910864598*τ+9163885145237163606550<31916931763486723*t+53307188974780798*n+36672825011893620*m+31048618452772168*z+73083061427713690*J+2346290840592*E+17664840720360*S:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [paid,pn,pm,pv,hb,hz,jp,tp,ep,sp]
theorem Fpe (t n m v b u z i a J τ tags ℓ hG limit l o E:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (du:u<=b) (jG:J<=hG) (jm:J<=m) (tn:0<=tags) (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v) (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (r71a:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(tags-v)<301276355165)
 (r71b:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(tags-v)<298266541879)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (gate:(100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*(5580*l)<=
  31761332596176+121346493*v/\b<=36)\/
  (100000000*t+130003752*n+125922976*m+230849054*J+190561562*z+204273130*i+91946*(5580*l)<=
  31761332596176+121346493*v/\limit=b)\/
  (236000<=t/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)\/
  (t<=236000/\36<=b/\100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
  91946*(5580*l+8210*b-6568*limit)<=31761332596176+121346493*v+5571797544+542502890*b)) (hot:276900<=t)
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0<=ℓ)
 (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287028000000)
 (ep:0<=E)
 (zero:36<=b->(limit=b/\100000000*t+130003752*n+125922976*m+190561562*z+204273130*i+230849054*J+513058680*l<=121346493*v+31761332596176)\/100000000*t+130003752*n+125922976*m+206130184*z+226996932*i+272399808*J<=121346493*v+31761332596176)
 (paidY:3771<=b->limit<b->Late77 t n m v b z i J limit l\/100000000*t+167012961*n+114892473*m+146293769*b+97279458*z+228978969*J+423*E+308763720*l<=109896877*v+9589497*τ+363433712*limit+28711673205759)
 (alt:103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359<=66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ):
 36<b/\limit<b/\(66005*t+65087*m+133900*z+91990*i+189870*J+429870*ℓ<103663*n+86750*v+20700*b+22250*u+28500*a+38750*hG+21058138359):=by
 rcases gate with ⟨g,bound⟩|⟨g,bound⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·exfalso
  linarith only [ql,qn,jG,bad,bound,g,alt,pm,pv,hu,hi,ha,hp,gn,ln]
 ·exfalso
  linarith only [ql,qn,jG,cap,bound,g,alt,pm,pv,hb,hu,hi,ha,hp,ln]
 ·rcases zero h with ⟨eq,same⟩|zero
  ·exfalso
   linarith only [ql,qn,jG,cap,eq,same,alt,pm,pv,hb,hu,hi,ha,hp,ln]
  have cp:limit<b:=by
   by_contra! bd
   linarith only [ql,qn,jG,bad,zero,g,bd,alt,pm,pv,hb,hu,hi,ha,hp]
  have db:36<b:=by
   by_contra! bd
   linarith only [ql,qn,jG,bad,g,bd,alt,pm,pv,hu,hi,ha,hp,gn,ln]
  refine ⟨db,cp,?_⟩
  by_cases bound:b<=1250
  ·linarith only [ql,qn,jG,sh41,zero,g,bound,alt,pm,pv,hu,hi,ha,hp]
  by_cases bound:b<=3770
  ·linarith only [ql,qn,jG,dτ,zero,g,mu74,bound,alt,pm,pv,hu,hi,ha,hp]
  have large:3771<=b:=by clear * - bound;omega
  rcases paidY large cp with late|y
  case inr => linarith only [ql,qn,jm,dτ,cap,zero,g,y,alt,pv,hu,hi,ha,jp,ep,hp]
  rcases late with ⟨_,small,_⟩|⟨_,small,_⟩|⟨db,ub,kfail|kfail|kfail|kfail|kfail⟩|⟨db,ub,kfail|kfail|kfail|kfail|kfail⟩
  ·clear * - large small;omega
  ·clear * - large small;omega
  ·linarith only [ql,qn,jG,dτ,db,mu74,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,sh41,db,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,sh41,db,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,sh41,db,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,sh41,db,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,dτ,cap,mu74,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,dτ,db,mu74,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,dτ,db,mu74,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,dτ,db,mu74,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
  ·linarith only [ql,qn,jG,sh41,db,kfail,zero,alt,pm,pv,hu,hi,ha,hp]
 ·exfalso
  clear * - ht hot
  omega
def Stop77 (t n m v b z i J limit l:ℤ):Prop:=
 (37<=b/\b<=1250/\100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412)\/
  (1251<=b/\b<=3770/\100000000*t+130003752*n+125922976*m+426387072*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+852155528*limit+31760232283787)\/
  (3771<=b/\b<=6500/\100000000*t+130003752*n+125922976*m+412881849*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+833766328*limit+31759828925464)\/
  (6501<=b/\b<=10400/\100000000*t+130003752*n+125922976*m+377475462*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+787793328*limit+31758956249144)
theorem terminal77 (t n m v b u z i a J τ ℓ hG limit l:ℤ)
 (pm:0<=m) (pv:0<=v) (hu:0<=u) (hi:0<=i) (ha:0<=a) (jp:0<=J) (jt:J<=z)
 (ln:0<=l) (gn:0<=limit) (hp:0<=hG) (ql:ℓ<=l+10) (qn:ℓ<=n) (jG:J<=hG)
 (cap:11*v+12*b+7*u+18*z+18*i+2*a+5*J+5*hG+2097166<=7*t+8*n+8*m)
 (alt:103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359<=66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*ℓ)
 (stop:Stop77 t n m v b z i J limit l):False:=by
 rcases stop with ⟨db,ub,kfail⟩|⟨db,ub,kfail⟩|⟨db,ub,kfail⟩|⟨db,ub,kfail⟩
 ·linarith only [jt,ql,qn,jG,ub,kfail,alt,pm,pv,hu,hi,ha,hp,gn,ln]
 ·linarith only [jt,ql,qn,cap,kfail,alt,pm,pv,hu,hi,ha,jp,hp,gn,ln]
 ·linarith only [jt,ql,qn,cap,db,kfail,alt,pm,pv,hu,hi,ha,jp,hp,ln]
 ·linarith only [jt,ql,qn,cap,db,kfail,alt,pm,pv,hu,hi,ha,jp,hp,ln]
set_option maxHeartbeats 6500000
theorem uCem (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
 (ql:ℓ<=l+10) (qn:ℓ<=n)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (du:u<=b) (jG:J<=hG) (jm:J<=m) (tn:0<=tags) (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000) (sh:1000*t+1300*(2*n+m)<=318339000+1197*v) (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295393000000)
 (r71a:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(tags-v)<301276355165)
 (r71b:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(tags-v)<298266541879)
 (dτ:τ+4*z+4*i+a<=t)
 (bad:820250000*n+1400000000*(z-hG)+5010000000000+12000000000*limit+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
  8100000000*(2241+l+J))
 (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
  31788654280121+120384304*v/\b<=36)\/
  (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
  31788654280121+120384304*v/\limit=b)\/
  (b+n<=32/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+10240*b-8192*limit)<=31788654280121+120384304*v+6555046127+660427630*b)\/
  (33<=b+n/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+8880*b-7104*limit)<=31788654280121+120384304*v+4872183446+555046127*b)) (cold:t<=276900)
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0<=ℓ) (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<295470000000)
 (ng:¬(712170*t+720783*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ <
  797967*n+878625*v+318375*u+388125*hG+5887350*limit+224912921481)):
 36<b/\limit<b/\(
  (b+n<=32/\31788654280121+120384304*v+6788141128+668842062*b<100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+11630*b-9582*limit))\/
   (33<=b+n/\31788654280121+120384304*v+6226023222+562117906*b<100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l+10270*b-8494*limit)))/\
 ∀l₂ c₂:ℤ,0<=l₂->l₂<=n->0<=c₂->c₂<=b->
  ((b+n<=32/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l₂+10240*b-8192*c₂)<=31788654280121+120384304*v+6788141128+668842062*b)\/
   (33<=b+n/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l₂+8880*b-7104*c₂)<=31788654280121+120384304*v+6226023222+562117906*b))->
 ∀c₀:ℤ,0<=c₀->c₀<=c₂->
  ((b+n<=32/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*0+10240*b-8192*c₀)<=31788654280121+120384304*v+6788141128+668842062*b)\/
   (33<=b+n/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*0+8880*b-7104*c₀)<=31788654280121+120384304*v+6226023222+562117906*b))->
 (170000<=t/\t<=372000/\b<=10400/\z<=4900/\i<=4800/\b+z<=10400/\4*b+17*z+13*i+191500<=t/\
 4545995067+39400*v+5050*o+202775*i+285418*b+54042*u+
  354475*z+63642*hG+25184*n+191000*l₂+216184*J+305600<19433*t+17866*m+305600*c₂+94536*c₀+21066*n/\
 21*(n+J)+8*(u+z)+2*z+4<=127000/\
 21*(n+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=472000/\
 7093000+4*n+2*m+2*J+4*b+u+z<=7147780+t/\
 t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=664200)/\
 (n+J<=1476740/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+8*(b+z-c₀)<=15100000/\
 104*(1048575+i)+24*t+80*(b+z-c₀)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\
 (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-c₀)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+23999900/\
 10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-c₀)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\
 2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-c₀)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
 100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-c₀)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+439*(2*(1048575+i)-3*t-6))/\
 (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*n <
  3013040*n+12400000*v+7100000*u+9000000*hG+52001280*c₀+2839899439569)/\
 (((b+n<=32/\31788654280121+120384304*v+4872183446+660427630*b<100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l₂+10240*b-8192*c₂))\/
   (33<=b+n/\31788654280121+120384304*v+4872183446+555046127*b<100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
  81673*(6262*l₂+8880*b-7104*c₂)))->1361000000+8416000*b+113525470*c₂<=113525470*b):=by
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
 ·exfalso;linarith
 ·exfalso;linarith
 ·refine ⟨by linarith,by linarith,?_,?_⟩
  ·left;exact ⟨ht,by linarith⟩
  intro l₂ c₂ p₂ q₂ r₂ s₂ fg c₀ lc₀ uc₀ fg₀
  rcases fg with ⟨ht₂,g₂⟩|⟨ht₂,g₂⟩
  case inr=>exfalso;linarith only[ht,ht₂]
  rcases fg₀ with ⟨ht₀,g₀⟩|⟨ht₀,g₀⟩
  case inr=>exfalso;linarith only[ht,ht₀]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals first | (intro pos;rcases pos with ⟨_,pg⟩|⟨_,pg⟩<;>linarith) | linarith
 ·refine ⟨by linarith,by linarith,?_,?_⟩
  ·right;exact ⟨ht,by linarith⟩
  intro l₂ c₂ p₂ q₂ r₂ s₂ fg c₀ lc₀ uc₀ fg₀
  rcases fg with ⟨ht₂,g₂⟩|⟨ht₂,g₂⟩
  case inl=>exfalso;linarith only[ht,ht₂]
  rcases fg₀ with ⟨ht₀,g₀⟩|⟨ht₀,g₀⟩
  case inl=>exfalso;linarith only[ht,ht₀]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals first | (intro pos;rcases pos with ⟨_,pg⟩|⟨_,pg⟩<;>linarith) | linarith
def Pick77 (t n m v b z i J limit l k toll:ℤ):Prop:=
 (37<=b/\b<=1250/\k=700/\toll=551712113*b+6332369565/\
  100000000*t+130003752*n+125922976*m+212373770*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+603901328*limit+31757404393720)\/
 (37<=b/\b<=1250/\k=900/\toll=557723884*b+6828870236/\
  100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741)\/
 (1251<=b/\b<=3770/\k=700/\toll=551712113*b+6332369565/\
  100000000*t+130003752*n+125922976*m+212373770*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+603901328*limit+31757404393720)\/
 (1251<=b/\b<=3770/\k=900/\toll=557723884*b+6828870236/\
  100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741)\/
 (1251<=b/\b<=3770/\k=1100/\toll=565238129*b+7449457298/\
  100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412)\/
 (1251<=b/\b<=3770/\k=1250/\toll=571859811*b+7996329288/\
  100000000*t+130003752*n+125922976*m+391919731*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+806182528*limit+31759282053474)\/
 (1251<=b/\b<=3770/\k=1350/\toll=576743788*b+8399687611/\
  100000000*t+130003752*n+125922976*m+412881849*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+833766328*limit+31759828925464)\/
 (3771<=b/\b<=6500/\k=700/\toll=551712113*b+6332369565/\
  100000000*t+130003752*n+125922976*m+212373770*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+603901328*limit+31757404393720)\/
 (3771<=b/\b<=6500/\k=900/\toll=557723884*b+6828870236/\
  100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741)\/
 (3771<=b/\b<=6500/\k=1000/\toll=561293198*b+7123652968/\
  100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412)\/
 (3771<=b/\b<=6500/\k=1100/\toll=565238129*b+7449457298/\
  100000000*t+130003752*n+125922976*m+377475462*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+787793328*limit+31758956249144)\/
 (3771<=b/\b<=6500/\k=1250/\toll=571859811*b+7996329288/\
  100000000*t+130003752*n+125922976*m+391919731*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+806182528*limit+31759282053474)\/
 (6501<=b/\b<=10400/\k=500/\toll=547202815*b+5959955285/\
  100000000*t+130003752*n+125922976*m+212373770*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+603901328*limit+31757404393720)\/
 (6501<=b/\b<=10400/\k=700/\toll=551712113*b+6332369565/\
  100000000*t+130003752*n+125922976*m+299619845*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+695847328*limit+31757792551461)\/
 (6501<=b/\b<=10400/\k=800/\toll=554530189*b+6565109102/\
  100000000*t+130003752*n+125922976*m+331888947*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+732625728*limit+31758164965741)\/
 (6501<=b/\b<=10400/\k=900/\toll=557723884*b+6828870236/\
  100000000*t+130003752*n+125922976*m+347460071*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+751014928*limit+31758397705278)\/
 (6501<=b/\b<=10400/\k=1000/\toll=561293198*b+7123652968/\
  100000000*t+130003752*n+125922976*m+362655576*b+206130184*z+226996932*i+272399808*J+513058680*l<=121346493*v+769404128*limit+31758661466412)
def Packet77 (t n m v b u z i a J τ hG limit l o k toll:ℤ):Prop:=
 ∀l₂ c₂:ℤ,0≤l₂->l₂≤n->0≤c₂->c₂≤b->
  100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
   91946*(5580*l₂+8210*b-6568*c₂)<=31751832596176+121346493*v+toll->
 ∀c₀:ℤ,0≤c₀->c₀≤c₂->
  100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
   91946*(8210*b-6568*c₀)<=31751832596176+121346493*v+toll->
 (4545995067+39400*v+5050*o+202775*i+285418*b+54042*u+
  354475*z+63642*hG+25184*n+191000*l₂+216184*J+305600<19433*t+17866*m+305600*c₂+94536*c₀+21066*n/\
  21*(n+J)+8*(u+z)+2*z+4<=127000/\
  21*(n+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=472000/\
  7093000+4*n+2*m+2*J+4*b+u+z<=7147780+t/\
  t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=664200)/\
  (n+J<=1476740/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+8*(b+z-c₀)<=15100000/\
  104*(1048575+i)+24*t+80*(b+z-c₀)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\
  (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-c₀)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+23999900/\
  10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-c₀)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))/\
  2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-c₀)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
  100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-158*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-c₀)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476740-4*n-4*J+t-(318221+2*v)+11*(b+z))+439*(2*(1048575+i)-3*t-6))/\
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*n <
   3013040*n+12400000*v+7100000*u+9000000*hG+52001280*c₀+2839899439569)/\
  (31761332596176+121346493*v+5571797544+542502890*b <
   100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
   91946*(5580*l₂+8210*b-6568*c₂)->
   toll < 9500000000+5571797544+542502890*b+91946*(2*k)*(b-c₂))
set_option maxHeartbeats 16000000 in
theorem uCen (t n m v b u z i a J τ hG limit l o k toll:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i)
 (ha:0<=a) (jp:0<=J) (jt:J<=z) (ln:0<=l) (gn:0<=limit) (hp:0<=hG)
 (du:u<=b) (jG:J<=hG) (jm:J<=m) (hz0:hG<=z) (dτ:τ+4*z+4*i+a<=t)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
 (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
 (hot:276900<=t)
 (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287028000000)
 (zero:100000000*t+130003752*n+125922976*m+206130184*z+226996932*i+272399808*J<=121346493*v+31761332596176)
 (noHn:86750*v+22250*u+28500*a+38750*hG+654150*limit+21058138359<=66005*t+326207*n+65087*m+306375*b+133900*z+91990*i+189870*J)
 (noHl:103663*n+86750*v+22250*u+28500*a+38750*hG+654150*limit+21053839659<=66005*t+65087*m+306375*b+133900*z+91990*i+189870*J+429870*l)
 (pick:Pick77 t n m v b z i J limit l k toll):Packet77 t n m v b u z i a J τ hG limit l o k toll:=by
 intro l₂ c₂ p₂ q₂ r₂ s₂ fail2 c₀ lc₀ uc₀ fail0
 rcases pick with ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩|
  ⟨db,ub,rfl,rfl,prev⟩
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,lc₀,hp,ln]
  ·linarith only [jt,du,jG,jm,cap,ub,noHl,prev,pv,hi,ha,gn,ln]
  ·linarith only [jt,du,jG,jm,cap,ub,noHl,prev,pv,hi,ha,gn,ln]
  ·linarith only [jG,cap,ub,noHn,noHl,prev,pv,hu,hi,ha,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [jt,jG,jm,cap,ub,noHn,noHl,prev,pv,hu,hi,ha,gn]
  ·linarith only [jt,jG,cap,ub,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,ub,noHn,noHl,prev,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,ub,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jG,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [jG,cap,ub,noHn,noHl,q₂,prev,wide,pm,pv,hu,hi,ha,lc₀,hp,ln,r₂]
  ·linarith only [jG,jm,cap,ub,noHn,noHl,prev,pv,hi,ha,hp,gn,ln]
  ·linarith only [jG,jm,cap,ub,noHn,noHl,prev,pv,hi,ha,hp,gn,ln]
  ·linarith only [jG,cap,ub,noHn,noHl,prev,pv,hu,hi,ha,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,ub,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [jG,jm,cap,ub,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jG,cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,lc₀,hp,ln]
  ·linarith only [jt,du,cap,ub,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,du,cap,ub,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,hot,ub,noHn,noHl,prev,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hot,ub,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,ub,noHl,prev,pm,pv,hu,hi,ha,gn]
  ·linarith only [jt,cap,hot,noHn,noHl,prev,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,sh41,hz0,ub,noHn,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,hot,ub,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jG,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,lc₀,hp,ln]
  ·linarith only [jt,du,jG,jm,cap,noHn,noHl,prev,pv,hi,ha,gn,ln]
  ·linarith only [jt,du,jG,jm,cap,ub,noHn,noHl,prev,pv,hi,ha,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pm,pv,hu,hi,ha,gn]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,hz0,ub,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,ub,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jm,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,lc₀,hp,ln]
  ·linarith only [jt,du,jG,jm,cap,noHn,noHl,prev,pv,hi,ha,gn,ln]
  ·linarith only [jt,du,jG,cap,noHn,noHl,prev,pm,pv,hi,ha,jp,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,hz0,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,ub,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jG,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [jG,cap,ub,noHn,noHl,q₂,prev,wide,pm,pv,hu,hi,ha,lc₀,hp,ln,r₂]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pv,hi,ha,jp,gn,ln]
  ·linarith only [jt,jG,cap,noHn,noHl,prev,pm,pv,hi,ha,hp,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,ub,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jG,cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,noHn,noHl,q₂,prev,wide,pm,pv,hu,hi,ha,jp,lc₀,hp,ln,r₂]
  ·linarith only [jG,jm,cap,noHn,noHl,prev,pv,hu,hi,ha,hp,gn,ln]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pm,pv,hi,ha,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [jt,jG,jm,cap,noHn,noHl,prev,pv,hu,hi,ha,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,gn,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pm,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,gn,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,du,cap,sh41,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,du,cap,sh41,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,hot,ub,noHn,noHl,prev,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hot,ub,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,ub,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,hot,db,noHn,noHl,prev,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,ub,fail0,pn,pm,hu,hi,ha,jp,hp]
  ·linarith only [jt,cap,sh41,db,noHn,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hot,hz0,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,gn,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,du,jG,jm,cap,db,noHn,noHl,prev,pv,hi,ha,ln]
  ·linarith only [jt,du,cap,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,cap,db,noHl,prev,pm,pv,hu,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,ub,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [jt,cap,ub,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,ub,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,cap,db,noHl,prev,pm,pv,hu,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,ub,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,ub,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,noHn,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,jG,jm,cap,db,noHn,noHl,prev,pv,hi,ha,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,db,noHn,noHl,prev,pm,pv,hu,hi,ha]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jm,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,noHn,noHl,q₂,prev,wide,pm,pv,hu,hi,ha,jp,lc₀,hp,ln,r₂]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,jm,cap,db,noHn,noHl,prev,pm,pv,hu,hi,ha]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,db,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,lc₀,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,sh41,hz0,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,hot,db,noHn,noHl,prev,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,fail0,pn,pm,pv,hu,hi,ha,jp,hp]
  ·linarith only [jt,cap,sh41,db,fail0,pn,pm,hu,hi,ha,jp,hp]
  ·linarith only [cap,hot,db,hz0,noHl,fail0,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,db,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,cap,db,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,jp,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,sh41,hz0,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,sh41,hz0,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,fail0,pn,pm,pv,hu,hi,ha,jp,hp]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,db,hz0,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,sh41,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jm,dτ,db,zero,mu74,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,sh41,hz0,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,sh41,hz0,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,cap,db,noHl,prev,pm,pv,hu,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,fail0,pn,pm,pv,hu,hi,ha,jp,hp]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,sh41,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,noHn,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pm,pv,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,cap,db,noHl,prev,pm,pv,hu,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
 ·refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·linarith only [cap,hz0,noHn,noHl,fail2,fail0,prev,wide,pm,pv,hu,hi,ha,jp,p₂,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,jG,cap,db,noHn,noHl,prev,pm,pv,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,jG,cap,db,noHl,prev,pm,pv,hu,hi,ha,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,hz0,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [cap,db,hz0,noHn,noHl,fail0,prev,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,db,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,db,noHn,noHl,fail0,prev,pm,hu,hi,ha,jp,hp,ln]
  ·linarith only [jt,cap,noHn,noHl,fail0,prev,pm,pv,hu,hi,ha,jp,hp,ln]
  ·intro pos
   linarith only [jt,jG,db,noHn,noHl,q₂,prev,pos,pm,pv,hu,hi,ha,hp,ln]
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthCuts62
