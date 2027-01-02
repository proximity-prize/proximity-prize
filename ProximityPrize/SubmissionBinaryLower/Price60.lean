import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open jZ jZ.jY BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure i1P (x:ℕ→ℚ)(z ee db dt du ix sl back:ℚ):Prop where
 hz:z<=x 8
 n0:0<=x 4
 n1:0<=x 5
 n3:0<=x 6
 p8:0<=x 12
 p9:x 8<=x 1
 kM:x 9+2<=x 1
 p11:x 10+x 12+5<=2*x 1
 p12:2*x 13+x 12+3<=2*x 1
 mI:x 13=x 15+2*x 16
 kU:x 19<=x 18
 kJ:2*x 17+x 15+1<=x 8+x 9
 lH:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 lG:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1
 odd:2*x 18+1<=x 15
 s:4*x 6-2*x 5-3*x 4<=x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)<=x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<300866
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<303531
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<295074
 bn:0<=back
 en:0<=ee
 tail:1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<297493000000
 dn:0<=db
 tn:0<=dt
 un:0<=du
 sn:0<=sl
 si:sl<=ix
 ht:z+4*dt<=x 8
 ha:x 8+4*ix+sl<=x 1
 hb:x 9+2*ix+sl+2<=x 1
 hm:x 10+4*ix+sl+5<=2*x 1
 ixn:0<=ix
 r0:x 10+x 12+3*ix+5<=2*x 1
 r1:2*x 13+x 12+5*ix+3<=2*x 1
 r2:2*x 13+1<=x 8+x 9
 r3:x 9+2*ix+2<=x 1
 r4:x 10+5*ix+5<=2*x 1
 r5:2*x 13+7*ix+3<=2*x 1
 r6:52+8*x 11+16*x 17+28*ix<=17*x 1+7*x 8+4*x 12+16*x 16
 r7:70+16*x 11+9*x 17+3*x 18+25*ix<=22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
inductive eAd (x:ℕ→ℚ)(db dt du ix back:ℚ):Prop where
 | full {j:ℚ}(jn:0<=j)(jt:j<=dt)(jo:j<=x 5)
  {Di:ℚ}(ln:0<=Di)(lm:Di<=x 4)
  (gate:al5.l0j x dt j (6224*Di) 0 0 ix)
  (bx1:17766125*back+5100000000000+12460000000*db <=
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*Di+5668200000*j+17766125*(du+9*dt)):eAd x db dt du ix back
 | fold {j:ℚ}(jn:0<=j)(jt:j<=dt)(jo:j<=x 5)
  {Di:ℚ}(ln:0<=Di)(lm:Di<=x 4){gap:ℚ}(gn:0<=gap)(ge:36<=db)
  (gate:al5.hyX x dt j (6224*Di+6640*db-5312*gap) 1 db ix)
  (bx1:17766125*back+5100000000000+12460000000*gap <=
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*Di+5668200000*j+17766125*(du+9*dt)):eAd x db dt du ix back
 | trim {j:ℚ}(jn:0<=j)(jt:j<=dt)(jo:j<=x 5)
  {Di:ℚ}(ln:0<=Di)(lm:Di<=x 4)(sm:db<=36)
  (gate:al5.hyX x dt j (6224*Di) 0 0 ix)
  (bx1:17766125*back+5100000000000 <=
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*Di+5668200000*j+17766125*(du+9*dt)):eAd x db dt du ix back
variable {x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
lemma al5.ao1(m:al5 x z ee db dt du ix sl back):i1P x z ee db dt du ix sl back:=by
 obtain⟨base,⟨en,tail⟩,Ov,dn,tn,un,sn,si,ht,ha,hb,hm,bn⟩:=m
 have a:=Ov.jS base.row
 obtain⟨ixn,r0,r1,r2,r3,_,_,r4,r5⟩:=Ov
 obtain⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base;unfold uhL at op1;unfold akT at op2;unfold akU at op3
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row;unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3;unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM;unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI;unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH;unfold lZ.uhk at lG;unfold akC kH at s;unfold url kH nJ jH at cor;refine⟨hz,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,by linarith only[lH],lG,odd,s,(by linarith only[short39]),(by linarith only[tight42]),cor,(by linarith only[op3]),(by linarith only[op2]),(by linarith only[op1]),bn,en,tail,dn,tn,un,sn,si,ht,ha,hb,hm,ixn,r0,r1,r2,r3,r4,r5,?_,?_⟩;rcases a with e|⟨b,c,d⟩;linarith only[mI,kJ,sn,ha,hb,e];unfold lZ.umR at b;unfold lZ.utU at c;linarith only[sn,ha,ixn,b,c,d];rcases a with e|⟨b,c,d⟩;linarith only[p8,mI,kJ,odd,sn,ha,hb,ixn,e];unfold lZ.umR at b;unfold lZ.utU at c;linarith only[p12,mI,lH,r1,b,c,d]
end
section
structure Price60 (t n m v db dt du ix back:ℚ):Prop where
 span:150*db+230*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v<=0\/(n+m+v<=16500/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=237000000+90*back/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -343460128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g<=0 ->
   (1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
