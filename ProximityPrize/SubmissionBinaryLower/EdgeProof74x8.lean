import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBoost81
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
lemma ebU0 (t n m v back:ℚ):-2735471360+10240*t+3328*back-183040*n-129184*m-26050*v<=aft t n m v back:=by
 unfold aft
 exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
lemma ebU1 (t n m v back:ℚ):-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v<=aft t n m v back:=by
 unfold aft
 exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
lemma ebU2 (t n m v back:ℚ):-2113646640+5510*t+8322*back-608636*n-365541*m-42437*v<=aft t n m v back:=by
 unfold aft
 exact le_max_of_le_right (le_max_right _ _)
lemma ebW0 (t n m v db dt du ix back j:ℚ):-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx t n m v db dt du ix back j:=by
 unfold acx
 exact le_max_of_le_right (le_max_left _ _)
lemma ebW4 (t n m v db dt du ix back j:ℚ):-30687216288+37157*max 0 (m-j)+11363*max 0 v+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j<=acx t n m v db dt du ix back j:=by
 unfold acx
 exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))))))
lemma ebW10 (t n m v db dt du ix back j:ℚ):-44423403463+58588*max 0 (m-j)+24938*max 0 v+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j<=acx t n m v db dt du ix back j:=by
 unfold acx
 exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))))))
lemma ebW13 (t n m v db dt du ix back j:ℚ):-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx t n m v db dt du ix back j:=by
 unfold acx
 exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
lemma l8N{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (m:56*0+55*0<=(x 10/2)+54*nJ x-51*jH x-33*kH x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*jH x)/5)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (n:55*0+55*0<=55*nJ x-55*jH x-33*kH x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (o:519*0+519*0<=519*nJ x-518*jH x-308*kH x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+jH x/4)+36*((6*(x 18-x 19)+jH x)/8)+9*cash)
 (p:256<=jH x)
 (b:jH x<=8192)
 (q:166*0+146*0<=20*(x 10/2)+126*nJ x-137*jH x-87*kH x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*jH x)/5)+44*((x 18-x 19)/2+jH x/4)+24*((6*(x 18-x 19)+jH x)/8))
 (e:7490*0+6612*0<=878*(x 10/2)+5734*nJ x-6612*jH x-3949*kH x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(jH x))/5)+1975*((x 18-x 19)/2+jH x/4)+439*((6*(x 18-x 19)+jH x)/8))
 (c:169913*0+150001*0<=19912*(x 10/2)+130089*nJ x-150000*jH x-89602*kH x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(jH x))/5)+44801*((x 18-x 19)/2+jH x/4)+9956*((6*(x 18-x 19)+jH x)/8))
 (g:86*0+76*0<=10*(x 10/2)+66*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (d:6495*0+5743*0<=752*(x 10/2)+4991*nJ x-5743*jH x-3384*kH x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+jH x/4)+376*((6*(x 18-x 19)+jH x)/8))
 (r:25*0+25*0<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*jH x)/5)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at m n o p b q e c g d r
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have v:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have l:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have w:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,s,a.short41b,e]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.wr72,b,c]
 ·linarith only[d,n0,n1,n3,p8,p9,kM,p11,kU,kJ,odd,a.cross3]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,b,c]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,b,c]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,b,e,op1]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,b,e]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short63,b,c]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[b,c,g,d,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.crossEven73x77,f]
  ·unfold lZ.aQO at f;linarith only[b,c,g,d,n0,p8,p9,kM,mI,kU,kJ,lG,a.crossEven73x77,f]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[a.short41b,n0,n3,kM,p12,mI,kU,kJ,lG,p8,p9,b,c,f]
  ·unfold lZ.aQO at f;linarith only[b,c,n3,p8,p9,kM,mI,kU,kJ,lG,f,base.tight42]
 ·linarith only[b,c,n0,n1,p8,p9,kM,p11,kU,kJ,lG,l,base.hz,a.apT,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! u;obtain⟨d0,d1⟩:=u;rcases aOB base.row with t|⟨h,j,k⟩;linarith only[e,c,d,n0,n1,p9,kM,p11,mI,kJ,lH,lG,d0,d1,a.aDA,t];unfold lZ.umR at h;unfold lZ.utU at j;linarith only[e,c,d,n0,n1,p9,kM,p11,kJ,lH,lG,d0,d1,a.aDA,h,j,k]
lemma l8O{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (b:5663*0+5006*0<=657*(x 10/2)+4349*nJ x+-4999*jH x+-2919*kH x+658*(x 4+x 5)+-9999*x 6-62304+1*(jH x)+1461*((x 18-x 19)/2+jH x/4)+329*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (n:519*0+519*0<=519*nJ x-518*jH x-308*kH x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+jH x/4)+36*((6*(x 18-x 19)+jH x)/8)+9*cash)
 (c:8448<=jH x)
 (o:58*0+51*0<=7*(x 10/2)+44*nJ x-51*jH x-30*kH x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (h:169913*0+150001*0<=19912*(x 10/2)+130089*nJ x-150000*jH x-89602*kH x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((jH x))+44801*((x 18-x 19)/2+jH x/4)+9956*((6*(x 18-x 19)+jH x)/8))
 (e:705*0+623*0<=82*(x 10/2)+541*nJ x-623*jH x-367*kH x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+jH x/4)+41*((6*(x 18-x 19)+jH x)/8))
 (g:86*0+76*0<=10*(x 10/2)+66*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (d:6495*0+5743*0<=752*(x 10/2)+4991*nJ x-5743*jH x-3384*kH x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+jH x/4)+376*((6*(x 18-x 19)+jH x)/8))
 (p:125*0+125*0<=125*nJ x-125*jH x-74*kH x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8)+3*cash):aku x z:=by
 simp only[kH,nJ,jH] at n c o h e g d p b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have t:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have m:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have u:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,base.short39,c,d]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.wr72,h,g]
 ·linarith only[c,e,d,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kU,kJ,odd,a.short63]
 ·linarith only[b,c,n0,n1,p8,p9,kM,p11,kU,kJ,a.crossRear9,a.aDA]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,c,d,op1]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,d]
 ·linarith only[c,n0,p8,p9,kM,p11,kU,kJ,a.short41b,a.wr72,b]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[b,c,e,g,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.crossEven73x77,f]
  ·unfold lZ.aQO at f;linarith only[b,c,e,g,n0,p8,p9,kM,mI,kU,kJ,lG,a.crossEven73x77,f]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[b,a.short41b,n0,n1,n3,kM,p11,p12,mI,kU,kJ,p8,p9,f]
  ·unfold lZ.aQO at f;linarith only[b,a.short41b,n0,n1,n3,kM,p11,mI,kU,kJ,p8,p9,f]
 ·linarith only[b,e,n0,n1,p8,p9,kM,p11,kU,kJ,lG,m,base.hz,a.aM3,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! r;obtain⟨d0,d1⟩:=r;rcases aOB base.row with q|⟨j,k,l⟩;linarith only[b,c,e,d,n0,p9,kM,p11,mI,kJ,lH,lG,d0,d1,a.aDA,q];unfold lZ.umR at j;unfold lZ.utU at k;linarith only[b,c,e,d,n0,p9,kM,p11,kJ,lH,lG,d0,d1,a.aDA,j,k,l]
lemma l8B{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}(l:asq x 0 0 cash 10)
 (q:51*0+50*0<=(x 10/2)+49*nJ x-43*jH x-30*kH x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(jH x/3)+15*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (b:6140*0+5424*0<=716*(x 10/2)+4708*nJ x-4708*jH x-3222*kH x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(jH x/3)+1611*((x 18-x 19)/2+jH x/4)+358*((6*(x 18-x 19)+jH x)/8))
 (f:8*0+7*0<=1*(x 10/2)+6*nJ x-7*jH x-4*kH x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (r:1970*0+1970*0<=1970*nJ x-1970*jH x-1179*kH x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+jH x/4)+134*((6*(x 18-x 19)+jH x)/8)+34*cash)
 (j:512<=jH x)
 (d:jH x<=3584)
 (g:154*0+136*0<=18*(x 10/2)+118*nJ x-136*jH x-81*kH x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((jH x)/3)+68*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8))
 (e:85*0+75*0<=10*(x 10/2)+65*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((jH x)/3)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (h:44078*0+38916*0<=5162*(x 10/2)+33754*nJ x-38916*jH x-23229*kH x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((jH x)/3)+11615*((x 18-x 19)/2+jH x/4)+2581*((6*(x 18-x 19)+jH x)/8))
 (k:70564*0+62376*0<=8188*(x 10/2)+54188*nJ x-62376*jH x-36846*kH x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+jH x/4)+4094*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 have fresh81_ep3:=eq81r3p10 l;simp only[nJ,kH,jH] at fresh81_ep3
 simp only[kH,nJ,jH] at q b f r j d g e h k
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have w:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have p:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have y:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,base.short39,b,j,e]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.wr72,b,d,e]
 ·linarith only[g,n0,n3,p8,p9,kM,p11,kU,kJ,odd,a.cross3,a.crossPlus73]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short63,f,d,e]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,op1,b,d,e,a.cross3]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,s,a.crossEven73,b,f]
 ·linarith only[b,j,g,h,n0,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[b,j,n0,p8,p9,kM,p11,kU,kJ,a.short41b,fresh81_ep3]
 ·rcases base.row.first with m|m
  ·unfold lZ.aQN at m;linarith only[b,f,d,e,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.crossEven73x77,m]
  ·unfold lZ.aQO at m;linarith only[b,f,d,e,n0,p8,p9,kM,mI,kU,kJ,lG,a.crossEven73x77,m]
 ·rcases aOB base.row with u|⟨n,t,o⟩;linarith only[b,d,h,n3,p11,mI,lH,odd,s,base.tight42,a.short41b,u];unfold lZ.umR at n;unfold lZ.utU at t;linarith only[b,f,d,k,kM,p12,mI,kJ,lH,lG,odd,base.tight42,n,o]
 ·linarith only[d,e,n0,p8,p9,kM,p11,kU,kJ,lG,p,a.highPeak72,a.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! v;obtain⟨d0,d1⟩:=v;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[b,g,h,k,n0,p8,p9,kM,p12,mI,kU,kJ,lG,d1.2,a.blH,br0];unfold lZ.aQO at br0;linarith only[b,g,h,k,n0,p8,p9,kM,mI,kU,kJ,lG,d1.2,a.blH,br0]
lemma l8C{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (b:11326*0+10006*0<=1320*(x 10/2)+8686*nJ x+-9999*jH x+-5906*kH x+1321*(x 4+x 5)+-9999*x 6-252032+1*(jH x)+2954*((x 18-x 19)/2+jH x/4)+661*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (e:70564*0+62376*0<=8188*(x 10/2)+54188*nJ x-62376*jH x-36846*kH x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+jH x/4)+4094*((6*(x 18-x 19)+jH x)/8))
 (k:1970*0+1970*0<=1970*nJ x-1970*jH x-1179*kH x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+jH x/4)+134*((6*(x 18-x 19)+jH x)/8)+34*cash)
 (c:4096<=jH x)
 (d:86*0+76*0<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (f:880943*0+778320*0<=102623*(x 10/2)+675697*nJ x-778316*jH x-461795*kH x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+jH x/4)+51311*((6*(x 18-x 19)+jH x)/8))
 (l:62*0+62*0<=62*nJ x-62*jH x-37*kH x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):aku x z:=by
 simp only[kH,nJ,jH] at e k c d f l b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have o:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have h:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have p:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[b,e,c,p8,p9,kM,p11,kU,kJ,base.tight42]
 ·linarith only[e,c,d,n0,p8,p9,kM,p11,kU,kJ,base.short39]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour68,c,d]
 ·linarith only[b,a.short41b,n0,odd,kM,p11,kU,kJ,p8,p9,e]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.cross13,a.crossFour68,e,c,d]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.cross13,c,d,f]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,c,d,op1]
 ·linarith only[e,c,n0,p8,p9,kM,p11,kU,kJ,a.short41b,b]
 ·rcases aOB base.row with j|⟨m,r,q⟩
  ·linarith only[b,e,c,d,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossFour73,j]
  ·unfold lZ.umR at m;unfold lZ.utU at r;linarith only[b,e,c,d,n0,p9,kM,p12,mI,kU,kJ,lH,lG,a.crossEven73x77,m,q]
 ·rcases base.row.first with g|g
  ·unfold lZ.aQN at g;linarith only[b,a.short41b,n0,n1,kM,p12,mI,kU,kJ,lG,p8,p9,d,g]
  ·unfold lZ.aQO at g;linarith only[b,a.short41b,n0,n1,kM,mI,kU,kJ,lG,p8,p9,d,g]
 ·linarith only[e,f,n0,n1,p8,p9,kM,p11,kU,kJ,lG,h,a.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! n;obtain⟨d0,d1⟩:=n;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[e,c,d,n0,p8,p9,kM,p12,mI,kU,kJ,lG,d0,d1.2,a.blH,br0];unfold lZ.aQO at br0;linarith only[e,c,d,n0,p8,p9,kM,mI,kU,kJ,lG,d0,d1.2,a.blH,br0]
lemma l89{x:ℕ→ℚ}{z N db dt du ix R back:ℚ}
 (e:Xu x z)(y:aku x z)
 (a:ay8 x z N db dt du ix R back)(bound:du<=db)
 {cash:ℚ}(d:cash<=back)(extra81:asq x db (2*dt+du) cash 8)(r:enS x db (2*dt+du) cash)
 (k:8231*db+8230*(2*dt+du)<=1*(x 10/2)+8229*nJ x+-8226*jH x+-4957*kH x+8959*(x 4+x 5)+-9999*x 6-105760+10001*((400+2*jH x)/5)+2480*((x 18-x 19)/2+jH x/4)+577*((6*(x 18-x 19)+jH x)/8)+144*cash)
 (q:dt3 x db (2*dt+du) cash)
 (D:56*db+55*(2*dt+du)<=(x 10/2)+54*nJ x-51*jH x-33*kH x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*jH x)/5)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (E:55*db+55*(2*dt+du)<=55*nJ x-55*jH x-33*kH x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (G:519*db+519*(2*dt+du)<=519*nJ x-518*jH x-308*kH x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+jH x/4)+36*((6*(x 18-x 19)+jH x)/8)+9*cash)
 (H:256<=jH x)
 (p:jH x<=8192)
 (I:166*db+146*(2*dt+du)<=20*(x 10/2)+126*nJ x-137*jH x-87*kH x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*jH x)/5)+44*((x 18-x 19)/2+jH x/4)+24*((6*(x 18-x 19)+jH x)/8))
 (A:7490*db+6612*(2*dt+du)<=878*(x 10/2)+5734*nJ x-6612*jH x-3949*kH x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(jH x))/5)+1975*((x 18-x 19)/2+jH x/4)+439*((6*(x 18-x 19)+jH x)/8))
 (f:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*nJ x-150000*jH x-89602*kH x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(jH x))/5)+44801*((x 18-x 19)/2+jH x/4)+9956*((6*(x 18-x 19)+jH x)/8))
 (J:86*db+76*(2*dt+du)<=10*(x 10/2)+66*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (B:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*nJ x-5743*jH x-3384*kH x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+jH x/4)+376*((6*(x 18-x 19)+jH x)/8))
 (K:25*db+25*(2*dt+du)<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*jH x)/5)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep7:=eq81r7p8 extra81;simp only[nJ,kH,jH] at fresh81_ep7
 have o:=a.core
 simp only[kH,nJ,jH] at D E G H p I A f J B K k
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=o.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=o.op1
 have op2:=o.op2
 have op3:=o.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,s,e.short41b,a.tn,a.un,a.sn,a.ha,A]
 ·linarith only[n1,n3,p8,kM,p11,kU,kJ,s,e.short41b,y.volume,a.dn,a.tn,a.un,a.sn,a.ha,a.Ov.low,A]
 ·have M:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un P;apply or_iff_not_imp_left.mpr;intro L;push Not at L;refine⟨?_,?_,?_⟩
  ·linarith only[o.hz,n0,p8,kM,p11,kU,kJ,e.short41b,y.den,a.dn,a.tn,a.un,a.sn,a.ha,a.Ov.low,p,f]
  ·rcases eq81tri extra81 with br0|br0;linarith only[d,H,A,f,n0,n1,p8,p9,kM,p11,p12,mI,kU,kJ,lH,dn,tn,un,L,ebU1 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep7,br0];linarith only[d,H,A,f,n0,n1,p9,kM,kU,kJ,lG,dn,tn,un,L,ebU1 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep7,br0]
  ·rcases eq81tri extra81 with br0|br0;linarith only[d,H,A,f,n0,n1,p8,p9,kM,p11,p12,mI,kU,kJ,lH,dn,tn,un,le_max_left (0:ℚ) (x 4-851),ebU1 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep7,br0];linarith only[d,H,A,f,n0,n1,p9,kM,kU,kJ,lG,dn,tn,un,le_max_left (0:ℚ) (x 4-851),ebU1 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep7,br0]
 ·intro j l g v T S Q t O u c
  have M:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at c ⊢
  constructor
  ·by_contra! h
   obtain⟨L,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨b,add6⟩:=r
   simp only[kH,nJ,jH] at add6
   have m:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have n:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold dt3 at q
   simp only[kH,nJ,jH] at q
   rcases q with h|⟨C,w,h⟩|⟨C,w,h⟩|⟨C,w,h⟩|⟨C,h⟩
   ·rcases b with b|b
    ·linarith only[d,f,n0,p8,p9,p12,mI,kU,kJ,lH,v,t,u,c,d1,d3,h,a.un,a.ht,a.Ov.lbs,a.Ov.lk,a.Ov.lq,e.crossFour73,m,n,add6,b]
    ·linarith only[add6,a.un,a.ht,a.Ov.lbs,h,v,n,d3,d1,b,c,m,u,t,d,kJ,lG,n0,p9,kU,f,e.crossFour73,a.Ov.lk]
   ·rcases b with b|b
    ·linarith only[d,n0,n3,p8,p9,kM,p12,mI,kU,kJ,lH,v,Q,u,c,d1,d7.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,w,b,e.a2c,a.un,a.ht,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,le_max_right (0:ℚ) (x 6)]
    ·linarith only[d,n0,n3,p9,kM,kU,kJ,lG,v,Q,u,c,d1,d7.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,w,b,e.a2c,a.un,a.ht,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,le_max_right (0:ℚ) (x 6)]
   ·rcases b with b|b
    ·linarith only[bound,d,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,v,Q,u,c,d1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,w,b,e.aM3,a.ht,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
    ·linarith only[bound,d,n0,n1,p9,kM,kU,kJ,lG,v,Q,u,c,d1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,w,b,e.aM3,a.ht,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
   ·rcases b with b|b
    ·linarith only[bound,d,f,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,v,Q,u,c,d1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,w,b,a.Ov.lbs,a.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
    ·linarith only[bound,d,f,n0,n1,p9,kM,kU,kJ,lG,v,Q,u,c,d1,d7.2.2.2.2.2.2.2.2.2.2.1,add6,b,e.apT,a.ht,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
   ·rcases b with b|b
    ·linarith only[bound,d,f,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,v,Q,u,c,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.1,add6,b,a.Ov.lbs,a.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
    ·linarith only[bound,d,f,n0,n1,p9,kM,kU,kJ,lG,v,Q,u,c,d7.2.2.2.2.2.2.2.2.2.2.1,add6,C,b,a.dn,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep7,le_max_right (0:ℚ) (x 6)]
  ·linarith only[B,n3,kU,kJ,odd,Q,t,O,M,c,y.range,a.dn,a.tn,a.un,a.sn,a.ha,a.hb,a.bn,a.Ov.low,a.Ov.lk]
lemma l9a{x:ℕ→ℚ}{z N db dt du ix S back:ℚ}
 (k:Xu x z)(I:aku x z)
 (b:ay8 x z N db dt du ix S back)(bound:du<=db)
 {cash:ℚ}(d:cash<=back)(u:asq x db (2*dt+du) cash 9)(w:enT x db (2*dt+du) cash)
 (n:82344*db+82344*(2*dt+du)<=0*(x 10/2)+82344*nJ x+-82344*jH x+-48957*kH x+97943*(x 4+x 5)+-100000*x 6-1044416+0*(jH x)+24479*((x 18-x 19)/2+jH x/4)+5692*((6*(x 18-x 19)+jH x)/8)+1423*cash)
 (v:dt4 x db (2*dt+du) cash)
 (J:519*db+519*(2*dt+du)<=519*nJ x-518*jH x-308*kH x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+jH x/4)+36*((6*(x 18-x 19)+jH x)/8)+9*cash)
 (m:8448<=jH x)
 (K:58*db+51*(2*dt+du)<=7*(x 10/2)+44*nJ x-51*jH x-30*kH x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (L:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*nJ x-150000*jH x-89602*kH x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((jH x))+44801*((x 18-x 19)/2+jH x/4)+9956*((6*(x 18-x 19)+jH x)/8))
 (M:705*db+623*(2*dt+du)<=82*(x 10/2)+541*nJ x-623*jH x-367*kH x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+jH x/4)+41*((6*(x 18-x 19)+jH x)/8))
 (o:86*db+76*(2*dt+du)<=10*(x 10/2)+66*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (p:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*nJ x-5743*jH x-3384*kH x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+jH x/4)+376*((6*(x 18-x 19)+jH x)/8))
 (C:125*db+125*(2*dt+du)<=125*nJ x-125*jH x-74*kH x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8)+3*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep8:=eq81r8p9 u;simp only[nJ,kH,jH] at fresh81_ep8
 have t:=b.core
 simp only[kH,nJ,jH] at J m K L M o p C n
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=t.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=t.op1
 have op2:=t.op2
 have op3:=t.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,k.short41b,b.tn,b.un,b.sn,b.ha,m,p]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,k.short41b,b.dn,b.tn,b.un,m,p]
 ·have D:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un Q;apply or_iff_not_imp_left.mpr;intro H;push Not at H;refine⟨?_,?_,?_⟩
  ·linarith only[d,m,o,p8,p9,kM,p11,kU,kJ,s,D,dn,tn,un,H,k.short41b,b.bn,fresh81_ep8]
  ·rcases eq81tri u with br0|br0;linarith only[d,m,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,dn,tn,un,H,ebU1 (x 1) (x 4) (x 5) (x 6) back,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep8,br0];linarith only[d,m,n0,n1,n3,p9,kM,kU,kJ,lG,dn,tn,un,H,ebU1 (x 1) (x 4) (x 5) (x 6) back,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep8,br0]
  ·rcases eq81tri u with br0|br0;linarith only[d,m,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,dn,tn,un,H,ebU1 (x 1) (x 4) (x 5) (x 6) back,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep8,br0];linarith only[d,m,n0,n1,n3,p9,kM,kU,kJ,lG,dn,tn,un,H,ebU1 (x 1) (x 4) (x 5) (x 6) back,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep8,br0]
 ·intro j l g B R V W y O A c
  have D:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at c ⊢
  constructor
  ·by_contra! h
   obtain⟨H,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨e,add6⟩:=w
   simp only[kH,nJ,jH] at add6
   have r:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have T:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold dt4 at v
   simp only[kH,nJ,jH] at v
   rcases v with h|⟨h,f⟩
   ·rcases e with e|e
    ·have a:=epd u;simp only[nJ,kH,jH] at a;linarith only[bound,d,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,B,W,A,c,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.2.2,h,e,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep8,le_max_right (0:ℚ) (x 6)]
    ·have a:=epd u;simp only[nJ,kH,jH] at a;linarith only[bound,d,n0,n1,n3,p9,kM,kU,kJ,lG,B,W,A,c,d7.2.2.2.2.2.2.2.2.2.2.1,r,h,e,b.dn,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep8,le_max_right (0:ℚ) (x 6)]
   ·rcases e with e|e
    ·linarith only[bound,d,m,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,B,W,A,c,d7.2.2.2.2.2.2.2.2.2.2.1,f,e,b.dn,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep8,le_max_right (0:ℚ) (x 6)]
    ·linarith only[bound,d,m,n0,n1,p9,kM,kU,kJ,lG,B,W,A,c,d7.2.2.2.2.2.2.2.2.2.2.1,r,f,e,b.dn,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep8,le_max_right (0:ℚ) (x 6)]
  ·exact(by linarith only[d,m,p,C,n0,n3,p9,kU,kJ,R,y,O,D,c,I.range,b.tn,b.un,b.sn,b.ha,b.Ov.lbs,b.Ov.lk])
lemma uCd6{x:ℕ→ℚ}{z K db dt du ix N back:ℚ}
 (k:Xu x z)(o:aku x z)
 (b:ay8 x z K db dt du ix N back)(bound:du<=db)
 {cash:ℚ}(c:cash<=back)(extra81:asq x db (2*dt+du) cash 10)(f:102*db+94*(2*dt+du)<=8*(x 10/2)+86*(nJ x)+-89*(jH x)+-65*(kH x)+73*(x 4+x 5)+-116*(x 6)+44*(-64)+108*(((x 15-2*x 19)/3))+32*((x 18-x 19)/2+jH x/4)+2*(cash)+8*(kH x-x 14+db))(p:byz x db (2*dt+du) cash)
 (a:8217*db+8216*(2*dt+du)<=1*(x 10/2)+8215*nJ x+-8212*jH x+-4949*kH x+7502*(x 4+x 5)+-9999*x 6-211200+10001*(jH x/3)+2476*((x 18-x 19)/2+jH x/4)+563*((6*(x 18-x 19)+jH x)/8)+141*cash)
 (t:51*db+50*(2*dt+du)<=(x 10/2)+49*nJ x-43*jH x-30*kH x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(jH x/3)+15*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (u:6140*db+5424*(2*dt+du)<=716*(x 10/2)+4708*nJ x-4708*jH x-3222*kH x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(jH x/3)+1611*((x 18-x 19)/2+jH x/4)+358*((6*(x 18-x 19)+jH x)/8))
 (v:8*db+7*(2*dt+du)<=1*(x 10/2)+6*nJ x-7*jH x-4*kH x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (E:1970*db+1970*(2*dt+du)<=1970*nJ x-1970*jH x-1179*kH x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+jH x/4)+134*((6*(x 18-x 19)+jH x)/8)+34*cash)
 (n:512<=jH x)
 (G:jH x<=3584)
 (H:154*db+136*(2*dt+du)<=18*(x 10/2)+118*nJ x-136*jH x-81*kH x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((jH x)/3)+68*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8))
 (I:85*db+75*(2*dt+du)<=10*(x 10/2)+65*nJ x-75*jH x-44*kH x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((jH x)/3)+22*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (q:44078*db+38916*(2*dt+du)<=5162*(x 10/2)+33754*nJ x-38916*jH x-23229*kH x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((jH x)/3)+11615*((x 18-x 19)/2+jH x/4)+2581*((6*(x 18-x 19)+jH x)/8))
 (w:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*nJ x-62376*jH x-36846*kH x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+jH x/4)+4094*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep9:=eq81r9p10 extra81;simp only[nJ,kH,jH] at fresh81_ep9
 have e:=b.core
 simp only[kH,nJ,jH] at f
 simp only[kH,nJ,jH] at t u v E n G H I q w a
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=e.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=e.op1
 have op2:=e.op2
 have op3:=e.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[e.hz,n0,p8,p9,kM,p11,kU,kJ,k.short41b,o.high,o.den,b.tn,b.un,b.sn,b.ha,n,q]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,e.short39,b.dn,b.tn,b.un,n,q]
 ·have r:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un M;apply or_iff_not_imp_left.mpr;intro B;push Not at B;refine⟨?_,?_,?_⟩
  ·linarith only[c,a,n,w,n0,p8,p9,kM,p11,kU,kJ,r,dn,tn,un,B,b.bn]
  ·linarith only[c,a,n,w,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[c,a,n,w,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g C P O Q D L J d
  have r:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at d ⊢
  constructor
  ·by_contra! h
   obtain⟨B,d1,d2,d3,d4,d5,d6,d7⟩:=h
   rcases eq81tri extra81 with br0|br0;linarith only[bound,c,f,G,w,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,C,Q,J,d,d3,d7.2.2.2.2.2.2.2.2.2.2.1,b.Ov.lbs,b.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep9,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,c,f,n,w,n0,n1,p9,kM,kU,kJ,lG,C,Q,J,d,d3,d7.2.2.2.2.2.2.2.2.2.2.1,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep9,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[c,a,t,u,v,n0,p9,kU,kJ,C,D,L,r,d,b.dn,b.tn,b.un,b.Ov.lbs,b.Ov.lk,o.range]
lemma l8a{x:ℕ→ℚ}{z H db dt du ix L back:ℚ}
 (d:Xu x z)(w:aku x z)
 (a:ay8 x z H db dt du ix L back)(bound:du<=db)
 {cash:ℚ}(c:cash<=back)(n:byz x db (2*dt+du) cash)
 (m:dtZ x db (2*dt+du) cash)
 (q:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*nJ x-62376*jH x-36846*kH x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+jH x/4)+4094*((6*(x 18-x 19)+jH x)/8))
 (r:1970*db+1970*(2*dt+du)<=1970*nJ x-1970*jH x-1179*kH x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+jH x/4)+134*((6*(x 18-x 19)+jH x)/8)+34*cash)
 (k:4096<=jH x)
 (t:86*db+76*(2*dt+du)<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (o:880943*db+778320*(2*dt+du)<=102623*(x 10/2)+675697*nJ x-778316*jH x-461795*kH x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+jH x/4)+51311*((6*(x 18-x 19)+jH x)/8))
 (G:62*db+62*(2*dt+du)<=62*nJ x-62*jH x-37*kH x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have e:=a.core
 simp only[kH,nJ,jH] at q r k t o G
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=e.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=e.op1
 have op2:=e.op2
 have op3:=e.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[e.hz,n0,p8,p9,kM,p11,kU,kJ,d.short41b,w.high,w.den,a.tn,a.un,a.sn,a.ha,k,o]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,e.short39,a.dn,a.tn,a.un,k,o]
 ·have C:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un J;apply or_iff_not_imp_left.mpr;intro A;push Not at A;refine⟨?_,?_,?_⟩
  ·linarith only[c,q,r,k,n0,p8,p9,kM,p11,kU,kJ,C,dn,tn,un,A,a.bn]
  ·linarith only[c,q,r,k,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,a.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[c,q,r,k,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,a.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g E N M K B I D b
  have C:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at b ⊢
  constructor
  ·by_contra! h
   obtain⟨A,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨f,add6⟩:=n
   simp only[kH,nJ,jH] at add6
   have u:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have v:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold dtZ at m
   simp only[kH,nJ,jH] at m
   rcases m with h|h
   ·rcases f with f|f
    ·linarith only[lH,D,d.crossFour68,mI,p9,b,d3,v,a.un,a.ht,add6,p8,B,f,a.Ov.lbs,p12,a.Ov.lk,kU,a.Ov.lq,t,c,u,n0,kJ,h,E,n3]
    ·linarith only[kU,add6,u,E,a.un,n3,D,d.crossFour68,a.ha,a.ht,p9,a.sn,b,h,a.Ov.lbs,t,lG,kJ,B,f,v,c,n0,d3]
   ·have y:-3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=
     by unfold acx;exact le_max_of_le_right (le_max_left _ _)
    exact Or.elim f
       (fun p=>by linarith only[c,k,o,n0,p8,p9,p12,mI,kU,kJ,lH,E,B,D,b,d3,add6,u,v,p,d.aM3,d.a2c,a.un,a.ht,a.Ov.lbs,a.Ov.lk,a.Ov.lq])
       (fun p=>by linarith only[c,k,o,n0,p9,kU,kJ,lG,E,B,D,b,d3,add6,u,v,p,d.aM3,d.a2c,a.un,a.sn,a.ht,a.ha,a.Ov.lbs])
  ·linarith only[k,t,n3,kU,kJ,K,B,I,C,b,w.range,a.dn,a.tn,a.un,a.sn,a.ha,a.hb,a.bn,a.Ov.low,a.Ov.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
lemma l8J{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}(extra81:asq x 0 0 cash 4)
 (c:6*0+5*0<=(x 10/2)+4*nJ x-3*kH x+(x 4+x 5)-9*x 6-32*(1)+2*(11*jH x/20)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (l:39*0+39*0<=39*nJ x-38*jH x-24*kH x-44*x 6-256*(1)+75*(11*jH x/20)+12*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+4*cash)
 (m:2560<=jH x)
 (b:jH x<=9344)
 (e:17*0+15*0<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*jH x/20)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (f:41*0+36*0<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(jH x)/20)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (g:6697*0+5899*0<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(jH x)/20)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (d:8559*0+7520*0<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(jH x)/20)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 have fresh81_ep0:=eq81r0p4 extra81;simp only[nJ,kH,jH] at fresh81_ep0
 simp only[kH,nJ,jH] at c l m b e f g d
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have q:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have k:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have r:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.wr72,b,d]
 ·linarith only[n0,n1,p8,p9,kM,p11,kJ,a.wr72,c,b,d]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,a.crossPlus73,c,b,d]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kJ,odd,a.crossPlus73,c,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,odd,a.crossPlus73,c,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,b,d]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,b,d]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kJ,odd,a.crossPlus73,c,b]
 ·rcases aOB base.row with o|⟨h,n,j⟩;linarith only[c,b,g,n0,n1,p9,kM,p11,mI,kJ,lH,odd,s,a.bhL,o];unfold lZ.umR at h;unfold lZ.utU at n;linarith only[c,b,e,n0,n1,p9,kM,p12,mI,kJ,lH,lG,odd,a.crossRear9,h,j]
 ·rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[b,f,d,n3,p8,kM,p12,mI,kU,kJ,lG,base.tight42,br0];unfold lZ.aQO at br0;linarith only[b,f,d,n3,p8,kM,mI,kU,kJ,lG,base.tight42,br0]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kJ,lG,odd,k,base.hz,a.apT,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),fresh81_ep0]
 ·by_contra! p;obtain⟨d0,d1⟩:=p;exact False.elim ((by linarith only[f,d,n0,n1,n3,p9,kM,kU,kJ,lG,d1,a.short41b,a.crossFour68,b]))
lemma l8K{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (m:39*0+39*0<=39*nJ x-36*jH x-24*kH x-47*x 6-256*(1)+73*(13*jH x/25)+12*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (d:22*0+19*0<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (n:45*0+45*0<=45*nJ x-45*jH x-27*kH x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (h:9472<=jH x)
 (c:jH x<=11904)
 (e:17*0+15*0<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*jH x/25)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (f:41*0+36*0<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(jH x)/25)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (j:6697*0+5899*0<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(jH x)/25)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (b:8559*0+7520*0<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(jH x)/25)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 simp only[kH,nJ,jH] at m d n h c e f j b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have t:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have k:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have u:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,d,b,c]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,d,b]
 ·linarith only[c,e,b,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[d,c,b,n0,p8,p9,kM,p11,kU,kJ,a.wr72]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,d,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,c,b,op1]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,j,b]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.short63,d,c,b]
 ·rcases aOB base.row with l|⟨o,w,v⟩
  ·linarith only[d,c,e,f,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossFour73,l]
  ·unfold lZ.umR at o;unfold lZ.utU at w;linarith only[d,e,f,b,n0,p8,p9,kM,p12,mI,kJ,lH,lG,a.crossEven73x77,o,v]
 ·rcases base.row.first with g|g
  ·unfold lZ.aQN at g;linarith only[a.short41b,n0,n1,n3,kM,p12,mI,kU,kJ,lG,p8,c,b,g]
  ·unfold lZ.aQO at g;linarith only[a.short41b,n0,n1,n3,kM,mI,kU,kJ,lG,p8,c,b,g]
 ·linarith only[d,c,n0,n1,p8,p9,kM,p11,kU,kJ,lG,k,a.wr72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! r;obtain⟨d0,d1⟩:=r;linarith only[c,b,n0,n1,p9,kM,kU,kJ,lG,d1.2,base.hz,a.aM3,a.a2c]
lemma l8L{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (q:50*0+50*0<=50*nJ x-50*jH x-30*kH x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*jH x)/255)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (b:22*0+19*0<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (r:45*0+45*0<=45*nJ x-45*jH x-27*kH x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (j:12032<=jH x)
 (f:jH x<=14208)
 (d:17*0+15*0<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*jH x)/255)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (c:41*0+36*0<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(jH x))/255)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (g:6697*0+5899*0<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(jH x))/255)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (h:17598*0+15576*0<=2022*(x 10/2)+13554*nJ x-15576*jH x-9097*kH x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+jH x/4)+1011*((6*(x 18-x 19)+jH x)/8))
 (e:8559*0+7520*0<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(jH x))/255)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8))
 (t:25*0+25*0<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*jH x)/255)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at q b r j f d c g h e t
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have y:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have o:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have A:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,c,g]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.wr72,b,g]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.cross13,f,d]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.short41b,b,j,c]
 ·linarith only[b,j,c,n0,p8,p9,kM,p11,kU,kJ,a.crossEven73,a.crossPlus73]
 ·linarith only[d,g,h,e,n0,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[g,h,e,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[b,f,e,n0,p8,p9,kM,p11,kU,kJ,a.wr72]
 ·rcases base.row.first with k|k
  ·unfold lZ.aQN at k;linarith only[b,d,c,e,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.crossEven73x77,k]
  ·unfold lZ.aQO at k;linarith only[b,d,c,e,n0,p8,p9,kM,mI,kU,kJ,lG,a.crossEven73x77,k]
 ·rcases aOB base.row with p|⟨u,C,B⟩
  ·linarith only[f,c,n3,p9,kM,p11,mI,kJ,lH,odd,s,a.short41b,base.tight42,p]
  ·unfold lZ.umR at u;unfold lZ.utU at C;linarith only[f,c,e,n3,kM,p12,mI,kJ,lH,lG,odd,base.tight42,u,B]
 ·linarith only[b,f,n0,n1,p8,p9,kM,p11,kU,kJ,lG,o,a.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! w;obtain⟨d0,d1⟩:=w;rcases aOB base.row with v|⟨l,m,n⟩;linarith only[b,d,c,h,n0,p9,kM,p11,mI,kU,kJ,lH,lG,d1,a.aDA,v];unfold lZ.umR at l;unfold lZ.utU at m;linarith only[b,d,c,h,n0,p9,kM,p11,mI,kJ,lH,lG,d1,a.crossRear9,l,m,n]
lemma l8M{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}(extra81:asq x 0 0 cash 7)
 (n:107*0+107*0<=107*nJ x-107*jH x-63*kH x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8)+2*cash)
 (d:22*0+19*0<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (f:22*0+19*0<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((4550+jH x)/3)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (c:14336<=jH x)
 (b:41*0+36*0<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((jH x))+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (e:17598*0+15576*0<=2022*(x 10/2)+13554*nJ x-15576*jH x-9097*kH x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+jH x/4)+1011*((6*(x 18-x 19)+jH x)/8))
 (o:56*0+56*0<=56*nJ x-56*jH x-33*kH x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):aku x z:=by
 have fresh81_ep2:=eq81r2p7 extra81;simp only[nJ,kH,jH] at fresh81_ep2
 simp only[kH,nJ,jH] at n d f c b e o
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have w:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have l:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have y:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,c,b]
 ·linarith only[d,c,b,n0,p8,p9,kM,p11,kU,kJ,a.wr72]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,c,b,op1]
 ·linarith only[d,c,b,n0,p8,p9,kM,p11,kU,kJ,a.wr72]
 ·first | (first | linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,op3,d,c,b] | exact(by linarith only[n0,p8,p9,kM,p11,kU,kJ,d,c,b,a.crossEven73,a.crossPlus73])) | (rcases a.crossCubic with t|t<;>rcases a.crossEven75 with u|u<;>linarith[n0,n1,p8,p9,kM,p11,kU,kJ,op3,d,c,b,base.hz,base.short39,base.tight42,a.short41b,a.wr72,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,c,b]
 ·exact(by linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,c,b,a.crossEven73x77])
 ·linarith only[c,b,n0,p8,p9,kM,p11,kU,kJ,a.short41b,fresh81_ep2]
 ·rcases base.row.first with g|g
  ·unfold lZ.aQN at g;linarith only[d,b,e,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.nqFour76,a.crossEven73x77,g]
  ·unfold lZ.aQO at g;linarith only[d,b,e,n0,p8,p9,kM,mI,kU,kJ,lG,a.nqFour76,a.crossEven73x77,g]
 ·rcases aOB base.row with m|⟨p,q,A⟩
  ·linarith only[b,e,n0,n3,p9,kM,p11,mI,kJ,lH,odd,s,a.short41b,m]
  ·unfold lZ.umR at p;unfold lZ.utU at q;linarith only[b,e,n3,p9,kM,p12,mI,kJ,lH,lG,base.tight42,p,q,A]
 ·linarith only[f,n0,n1,p8,p9,kM,p11,kU,kJ,lG,l,base.hz,a.apT,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),fresh81_ep2]
 ·by_contra! v;obtain⟨d0,d1⟩:=v;rcases aOB base.row with r|⟨h,j,k⟩;linarith only[f,c,b,e,n0,p9,kM,p11,mI,kU,kJ,lH,lG,d1,a.aDA,r];unfold lZ.umR at h;unfold lZ.utU at j;linarith only[f,c,b,e,n0,p9,kM,p11,mI,kJ,lH,lG,d1,a.aDA,h,j,k]
lemma l85{x:ℕ→ℚ}{z G db dt du ix J back:ℚ}
 (n:Xu x z)(p:aku x z)
 (a:ay8 x z G db dt du ix J back)(bound:du<=db)
 {cash:ℚ}(c:cash<=back)(q:asq x db (2*dt+du) cash 4)(o:216*db+216*(2*dt+du)<=216*(nJ x)+-216*(jH x)+-133*(kH x)+2*(x 4+x 5)+-268*(x 6)+89*(-16)+434*(((18237+257*(x 15-2*x 19))/512))+66*((x 18-x 19)/2+jH x/4)+14*((6*(x 18-x 19)+jH x)/8)+3*(cash))
 (b:15000*db+15000*(2*dt+du)<=15000*nJ x-15000*jH x-9241*kH x+13021*(x 4+x 5)-18358*x 6+6161*(-16)+30000*(11*(jH x)/20)+4621*((x 18-x 19)/2+jH x/4)+742*((6*(x 18-x 19)+jH x)/8)+207*cash)
 (k:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-3*kH x+(x 4+x 5)-9*x 6-32*(1)+2*(11*jH x/20)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (r:39*db+39*(2*dt+du)<=39*nJ x-38*jH x-24*kH x-44*x 6-256*(1)+75*(11*jH x/20)+12*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+4*cash)
 (v:2560<=jH x)
 (f:jH x<=9344)
 (w:17*db+15*(2*dt+du)<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*jH x/20)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (y:41*db+36*(2*dt+du)<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(jH x)/20)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (A:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(jH x)/20)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (B:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(jH x)/20)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep5:=eq81r5p4 q;simp only[nJ,kH,jH] at fresh81_ep5
 have m:=a.core
 simp only[kH,nJ,jH] at o
 simp only[kH,nJ,jH] at k r v f w y A B b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=m.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=m.op1
 have op2:=m.op2
 have op3:=m.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,odd,n.short41b,a.tn,a.un,a.sn,a.ha,k,f]
 ·linarith only[n1,n3,p8,p9,kM,p11,kJ,odd,n.short41b,a.dn,a.tn,a.un,k,f]
 ·have E:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un I;apply or_iff_not_imp_left.mpr;intro t;push Not at t;refine⟨?_,?_,?_⟩
  ·linarith only[c,k,f,n0,n1,p8,p9,kM,p11,kJ,a.dn,a.tn,a.un,a.bn,b,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)),t]
  ·linarith only[c,o,f,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,t,a.bn,ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[c,o,f,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,t,a.bn,ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g u M L N D K H e
  have E:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at e ⊢
  constructor
  ·by_contra! h
   obtain⟨t,d1,d2,d3,d4,d5,d6,d7⟩:=h
   by_cases C:x 15-2*x 19<=8192
   ·rcases eq81tri q with br0|br0;linarith only[bound,c,o,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,u,N,H,e,d7.2.2.2.2.2.2.2.2.2.2.1,C,a.dn,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,c,o,n0,n1,n3,p9,kM,kU,kJ,lG,u,N,H,e,d7.2.2.2.2.2.2.2.2.2.2.1,C,a.dn,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)]
   have d:=iyY q (lt_of_not_ge C);simp only[nJ,kH,jH] at d;rcases eq81tri q with br0|br0;linarith only[bound,c,f,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,u,N,H,e,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.1,d,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,c,f,n0,n1,n3,p9,kM,kU,kJ,lG,u,N,H,e,d7.2.2.2.2.2.2.2.2.2.2.1,d,a.dn,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[n0,p9,kJ,odd,p.low,p.aoy,p.range,a.dn,a.tn,a.un,a.sn,a.hb,a.Ov.lk,c,k,r,f,u]
lemma l86{x:ℕ→ℚ}{z H db dt du ix K back:ℚ}
 (o:Xu x z)(p:aku x z)
 (a:ay8 x z H db dt du ix K back)(bound:du<=db)
 {cash:ℚ}(c:cash<=back)(t:asq x db (2*dt+du) cash 5)(f:216*db+216*(2*dt+du)<=216*(nJ x)+-216*(jH x)+-133*(kH x)+2*(x 4+x 5)+-268*(x 6)+89*(-16)+434*(((262144+33*(x 15-2*x 19))/128))+66*((x 18-x 19)/2+jH x/4)+14*((6*(x 18-x 19)+jH x)/8)+3*(cash))
 (m:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*nJ x+-4999*jH x+-3079*kH x+4509*(x 4+x 5)+-6095*x 6-32864+10001*(13*jH x/25)+1541*((x 18-x 19)/2+jH x/4)+377*((6*(x 18-x 19)+jH x)/8)+94*cash)
 (n:50444*db+50152*(2*dt+du)<=292*(x 10/2)+49860*nJ x+-50144*jH x+-30877*kH x+45770*(x 4+x 5)+-61055*x 6-329360+100001*((4550+jH x)/3)+15440*((x 18-x 19)/2+jH x/4)+3751*((6*(x 18-x 19)+jH x)/8)+901*cash)
 (u:39*db+39*(2*dt+du)<=39*nJ x-36*jH x-24*kH x-47*x 6-256*(1)+73*(13*jH x/25)+12*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (q:22*db+19*(2*dt+du)<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (B:45*db+45*(2*dt+du)<=45*nJ x-45*jH x-27*kH x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (C:9472<=jH x)
 (d:jH x<=11904)
 (D:17*db+15*(2*dt+du)<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*jH x/25)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (v:41*db+36*(2*dt+du)<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(jH x)/25)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (r:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(jH x)/25)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (w:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(jH x)/25)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep5:=eq81r5p5 t;simp only[nJ,kH,jH] at fresh81_ep5
 have e:=a.core
 simp only[kH,nJ,jH] at f
 simp only[kH,nJ,jH] at u q B C d D v r w m n
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=e.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=e.op1
 have op2:=e.op2
 have op3:=e.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,o.short41b,a.tn,a.un,a.sn,a.ha,d,r]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,o.short41b,a.dn,a.tn,a.un,d,r]
 ·have A:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un I;apply or_iff_not_imp_left.mpr;intro y;push Not at y;refine⟨?_,?_,?_⟩
  ·linarith only[c,u,q,d,n0,p8,p9,kM,p11,kU,kJ,A,dn,tn,un,y,a.bn]
  ·linarith only[c,f,d,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,y,a.bn,ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[c,f,d,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,y,a.bn,ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g E O N J G M L k
  have A:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at k ⊢
  constructor
  ·by_contra! h
   obtain⟨y,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have b:=iyZ t;simp only[nJ,kH,jH] at b;rcases eq81tri t with br0|br0;linarith only[bound,c,d,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,E,J,L,k,d1,d7.2.2.2.2.2.2.2.2.2.2.1,b,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,c,d,n0,n1,n3,p9,kM,kU,kJ,lG,E,J,L,k,d7.2.2.2.2.2.2.2.2.2.2.1,b,a.dn,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep5,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[v,w,kU,kJ,s,E,J,G,p.range,p.aUZ,a.dn,a.tn,a.un,a.sn,a.ht,a.ha,a.hb,a.bn,a.Ov.low,a.Ov.lk]
lemma l87{x:ℕ→ℚ}{z M db dt du ix O back:ℚ}
 (k:Xu x z)(v:aku x z)
 (a:ay8 x z M db dt du ix O back)(bound:du<=db)
 {cash:ℚ}(b:cash<=back)(c:42*db+38*(2*dt+du)<=4*(x 10/2)+34*(nJ x)+-38*(jH x)+-27*(kH x)+48*(x 4+x 5)+-48*(x 6)+18*(-16)+24*(((4550+(x 15-2*x 19))/3))+14*((x 18-x 19)/2+jH x/4)+1*(cash)+4*(kH x-x 14+db))(u:cPe x db (2*dt+du) cash)
 (f:503137*db+501049*(2*dt+du)<=2088*(x 10/2)+498961*nJ x+-501043*jH x+-308566*kH x+455142*(x 4+x 5)+-610751*x 6-3291376+1000001*((4550+jH x)/3)+154284*((x 18-x 19)/2+jH x/4)+37515*((6*(x 18-x 19)+jH x)/8)+9118*cash)
 (w:50*db+50*(2*dt+du)<=50*nJ x-50*jH x-30*kH x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*jH x)/255)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (t:22*db+19*(2*dt+du)<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (H:45*db+45*(2*dt+du)<=45*nJ x-45*jH x-27*kH x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (m:12032<=jH x)
 (C:jH x<=14208)
 (I:17*db+15*(2*dt+du)<=2*(x 10/2)+13*nJ x-15*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*jH x)/255)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (J:41*db+36*(2*dt+du)<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(jH x))/255)+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (D:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(jH x))/255)+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (K:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*nJ x-15576*jH x-9097*kH x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+jH x/4)+1011*((6*(x 18-x 19)+jH x)/8))
 (p:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(jH x))/255)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8))
 (L:25*db+25*(2*dt+du)<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*jH x)/255)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have o:=a.core
 simp only[kH,nJ,jH] at c
 simp only[kH,nJ,jH] at w t H m C I J D K p L f
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=o.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=o.op1
 have op2:=o.op2
 have op3:=o.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,kU,kJ,k.short41b,a.tn,a.un,a.sn,a.ha,a.hb,a.Ov.lk,t,D]
 ·linarith only[n1,n3,kU,kJ,k.short41b,a.dn,a.tn,a.un,a.sn,a.ha,a.hb,a.Ov.low,a.Ov.lk,t,D]
 ·have E:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un N;apply or_iff_not_imp_left.mpr;intro G;push Not at G;refine⟨?_,?_,?_⟩
  ·linarith only[b,f,w,t,n0,p8,p9,kM,p11,kU,kJ,E,dn,tn,un,G,a.bn]
  ·linarith only[b,f,t,C,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,G,a.bn,ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[b,f,t,C,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,a.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g y R Q S B P A d
  have E:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at d ⊢
  constructor
  ·by_contra! h
   obtain⟨G,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨e,add6⟩:=u
   simp only[kH,nJ,jH] at add6
   have q:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have r:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases e with e|e
   ·linarith only[bound,b,c,m,p,n0,n3,p8,p9,kM,p12,mI,kU,kJ,lH,y,S,A,d,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.1,e,a.Ov.ldet,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,le_max_right (0:ℚ) (x 6)]
   ·exact Or.elim a.geo79.2
      (fun⟨g2A,g2B⟩ => by linarith only[b,c,m,p,n0,n3,p9,kM,kJ,y,B,A,d,d3,q,r,e,g2B,k.aq6,a.un,a.ht,a.Ov.lbs,a.Ov.lk])
      (fun n=>Or.elim n
       (fun⟨g2A,g2B⟩ => by linarith only[b,c,m,p,n0,n3,p9,kM,kJ,y,B,A,d,d3,q,r,e,g2A,k.aq6,a.un,a.ht,a.Ov.lbs,a.Ov.lk])
       (fun⟨g2A,g2B⟩ => Or.elim a.geo79.1
        (fun⟨g1A,g1B⟩ => by linarith only[b,c,m,p,n0,n3,p9,kJ,lH,lG,y,B,A,d,d3,q,r,e,g2A,g1A,k.aq6,a.un,a.ht,a.Ov.lbs,a.Ov.lk])
        (fun n=>Or.elim n
         (fun⟨g1A,g1B⟩ => by linarith only[b,c,m,p,n0,n3,p9,kJ,lH,lG,y,B,A,d,d3,q,r,e,g2A,g1B,k.aq6,a.un,a.ht,a.Ov.lbs,a.Ov.lk])
         (fun⟨g1A,g1B⟩ => Or.elim (a.Ov.jS o.row)
          (fun jS=>by linarith only[b,c,m,p,n0,n3,p9,kJ,lH,lG,y,B,A,d,d3,q,r,e,g2A,g1A,jS,k.aq6,a.un,a.ht,a.Ov.lphi,a.Ov.lbs])
          (fun⟨cc,pp,bb⟩ => by unfold lZ.umR at cc;unfold lZ.utU at pp;linarith only[b,c,m,p,n0,n3,p9,kJ,lH,y,B,A,d,d3,q,r,e,g2A,g1A,cc,bb,k.aq6,a.un,a.ht,a.Ov.ldet,a.Ov.lbs,a.Ov.lk])))))
  ·linarith only[n0,kM,kU,kJ,v.low,v.aoy,v.range,a.dn,a.tn,a.un,a.sn,a.ha,b,w,m,y]
lemma l88{x:ℕ→ℚ}{z K db dt du ix P back:ℚ}
 (a:Xu x z)(f:aku x z)
 (b:ay8 x z K db dt du ix P back)(bound:du<=db)
 {cash:ℚ}(e:cash<=back)(B:asq x db (2*dt+du) cash 7)(t:cPe x db (2*dt+du) cash)
 (q:cPc x db (2*dt+du) cash)
 (n:8036*db+8018*(2*dt+du)<=18*(x 10/2)+8000*nJ x+-8010*jH x+-4853*kH x+7283*(x 4+x 5)+-9765*x 6-51776+10001*((4550+jH x)/3)+2428*((x 18-x 19)/2+jH x/4)+592*((6*(x 18-x 19)+jH x)/8)+146*cash)
 (r:dt5 x db (2*dt+du) cash)
 (D:107*db+107*(2*dt+du)<=107*nJ x-107*jH x-63*kH x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8)+2*cash)
 (u:22*db+19*(2*dt+du)<=3*(x 10/2)+16*nJ x-19*jH x-11*kH x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8))
 (o:14336<=jH x)
 (k:41*db+36*(2*dt+du)<=5*(x 10/2)+31*nJ x-36*jH x-21*kH x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((jH x))+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8))
 (E:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*nJ x-15576*jH x-9097*kH x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+jH x/4)+1011*((6*(x 18-x 19)+jH x)/8))
 (I:56*db+56*(2*dt+du)<=56*nJ x-56*jH x-33*kH x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep6:=eq81r6p7 B;simp only[nJ,kH,jH] at fresh81_ep6
 have m:=b.core
 unfold cPc at q
 simp only[kH,nJ,jH] at D u o k E I n q
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=m.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=m.op1
 have op2:=m.op2
 have op3:=m.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.short41b,b.tn,b.un,b.sn,b.ha,o,k]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,a.short41b,b.dn,b.tn,b.un,o,k]
 ·have C:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un O;apply or_iff_not_imp_left.mpr;intro H;push Not at H;refine⟨?_,?_,?_⟩
  ·first | (first | linarith only[C,n0,p8,p9,kM,p11,kU,kJ,a.wr72,b.dn,b.tn,b.un,u,o,k] | linarith only[C,H,n0,kU,kJ,b.dn,b.tn,b.un,u,o,k,b.sn,b.ha,b.hb,b.floor71,b.Ov.low,b.Ov.lk]) | (rcases a.crossCubic with M|M<;>rcases a.crossEven75 with N|N<;>linarith[n0,p8,p9,kM,p11,kU,kJ,a.wr72,b.dn,b.tn,b.un,u,o,k,m.hz,m.short39,m.tight42,a.short41b,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73,f.low,f.high,f.den,f.aoy,f.size,f.gap,f.width,f.range,f.aUZ,f.volume,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.bn,b.floor71,b.Ov.ldeg,b.Ov.low,b.Ov.lk,b.Ov.ldet,b.Ov.lphi,b.Ov.lq,b.tail.1,b.tail.2])
  ·rcases eq81tri B with br0|br0;linarith only[e,o,E,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,dn,tn,un,H,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep6,br0];linarith only[e,o,E,n0,n1,n3,p9,kM,kU,kJ,lG,dn,tn,un,H,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep6,br0]
  ·rcases eq81tri B with br0|br0;linarith only[e,o,E,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,dn,tn,un,H,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep6,br0];linarith only[e,o,E,n0,n1,n3,p9,kM,kU,kJ,lG,dn,tn,un,H,ebU2 (x 1) (x 4) (x 5) (x 6) back,fresh81_ep6,br0]
 ·intro j l g y R Q S A L G c
  have C:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at c ⊢
  constructor
  ·by_contra! h
   obtain⟨H,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨d,add6⟩:=t
   simp only[kH,nJ,jH] at add6
   have w:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have v:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold dt5 at r
   simp only[kH,nJ,jH] at r
   rcases r with h|h
   ·rcases d with d|d
    ·linarith only[d3,b.Ov.lq,add6,b.Ov.lk,a.crossFour73,A,kJ,kU,mI,p9,p8,b.un,c,lH,p12,b.ht,n0,k,y,a.crossPlus73,v,G,e,d,h,w,b.Ov.lbs]
    ·linarith only[c,lG,b.sn,b.ha,b.un,w,add6,p9,G,A,a.crossFour73,a.crossPlus73,y,n0,kU,v,k,kJ,e,h,d3,b.Ov.lbs,d,b.ht]
   ·rcases d with d|d
    ·by_cases J:17280<=x 15-2*x 19; · linarith only[e,k,n0,n1,p8,p9,p12,mI,kU,kJ,lH,y,A,c,d3,add6,w,v,d,a.apT,a.aM3,b.un,b.ht,b.Ov.lbs,b.Ov.lk,b.Ov.lq,J]
     have p:=iy0 B (lt_of_not_ge J);simp only[nJ,kH,jH] at p;linarith only[bound,e,o,E,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,y,S,G,c,d3,d7.2.2.2.2.2.2.2.2.2.2.1,d,p,b.Ov.lbs,b.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep6,le_max_right (0:ℚ) (x 6)]
    ·linarith only[bound,e,o,E,n0,n1,n3,p9,kM,kU,kJ,lG,y,S,G,c,d3,d7.2.2.2.2.2.2.2.2.2.2.1,d,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep6,le_max_right (0:ℚ) (x 6)]
  ·linarith only[o,k,n0,p9,kU,kJ,y,A,L,C,c,b.dn,b.tn,b.un,b.sn,b.ha,b.bn,b.Ov.lbs,b.Ov.lk,f.range]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
lemma l8D{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (o:45*0+45*0<=45*nJ x-36*jH x-27*kH x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((jH x-1016)/8)+14*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (p:45*0+45*0<=45*nJ x-45*jH x-27*kH x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (c:1024<=jH x)
 (f:jH x<=3072)
 (g:137*0+121*0<=16*(x 10/2)+105*nJ x-121*jH x-72*kH x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(jH x/8)+36*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8))
 (e:93579*0+82645*0<=10934*(x 10/2)+71711*nJ x-82645*jH x-49074*kH x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((jH x)/8-127)+24537*((x 18-x 19)/2+jH x/4)+5467*((6*(x 18-x 19)+jH x)/8))
 (d:88192*0+77882*0<=10310*(x 10/2)+67572*nJ x-77881*jH x-46395*kH x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((jH x)/8-127)+23198*((x 18-x 19)/2+jH x/4)+5155*((6*(x 18-x 19)+jH x)/8))
 (b:7925*0+7001*0<=924*(x 10/2)+6077*nJ x-7000*jH x-4155*kH x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+jH x/4)+462*((6*(x 18-x 19)+jH x)/8))
 (h:25*0+25*0<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(jH x/8-127)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at o p c f g e d b h
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have u:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have m:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have v:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,c,b]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,c,b]
 ·linarith only[c,e,d,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[b,n0,p8,p9,kM,p11,kU,kJ,lG,odd,s,a.highPeak72]
 ·linarith only[c,b,n0,n1,p8,p9,kM,p11,kU,kJ,a.nqFour76,a.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.cross13,c,g]
 ·linarith only[b,n0,n1,n3,p8,p9,kM,p11,kU,kJ,odd,a.crossEven73]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.wr72,c,e,b]
 ·rcases aOB base.row with n|⟨q,y,w⟩
  ·linarith only[c,e,d,b,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossRear9,n]
  ·unfold lZ.umR at q;unfold lZ.utU at y;linarith only[c,g,b,n0,n1,p9,kM,p12,mI,kU,kJ,lH,lG,a.crossEven73,q,w]
 ·rcases aOB base.row with r|⟨j,k,l⟩;linarith only[f,e,d,n3,p11,mI,lH,odd,s,base.tight42,a.short41b,r];unfold lZ.umR at j;unfold lZ.utU at k;linarith only[f,e,d,n3,p12,mI,lH,lG,odd,base.tight42,j,k,l]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kU,kJ,lG,m,base.hz,a.crossEven73,a.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! t;obtain⟨d0,d1⟩:=t;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[c,g,b,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lG,d0,a.blH,br0];unfold lZ.aQO at br0;linarith only[c,g,b,n0,n1,p8,p9,kM,mI,kU,kJ,lG,d0,a.blH,br0]
lemma l8E{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (f:50*0+50*0<=50*nJ x-30*jH x-30*kH x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (c:4096<=jH x)
 (d:86*0+76*0<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (e:93579*0+82645*0<=10934*(x 10/2)+71711*nJ x-82645*jH x-49074*kH x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((jH x))+24537*((x 18-x 19)/2+jH x/4)+5467*((6*(x 18-x 19)+jH x)/8))
 (b:7925*0+7001*0<=924*(x 10/2)+6077*nJ x-7000*jH x-4155*kH x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+jH x/4)+462*((6*(x 18-x 19)+jH x)/8))
 (g:62*0+62*0<=62*nJ x-62*jH x-37*kH x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):aku x z:=by
 simp only[kH,nJ,jH] at f c d e b g
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have q:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have k:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have r:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,c,b]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,c,b]
 ·linarith only[c,d,e,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour68,c,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,b]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,b]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,c,b]
 ·rcases aOB base.row with l|⟨n,u,t⟩
  ·linarith only[c,d,e,b,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossRear9,l]
  ·unfold lZ.umR at n;unfold lZ.utU at u;linarith only[c,d,b,n0,n1,p9,kM,p12,mI,kJ,lH,lG,odd,a.crossEven73x77,n,t]
 ·rcases aOB base.row with o|⟨h,m,j⟩;linarith only[d,e,n0,n3,p9,kM,p11,mI,kJ,lH,odd,s,a.short41b,o];unfold lZ.umR at h;unfold lZ.utU at m;linarith only[d,b,n3,p9,kM,p12,mI,kJ,lH,lG,odd,base.tight42,h,j]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kU,kJ,lG,k,base.hz,a.crossEven73,a.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! p;obtain⟨d0,d1⟩:=p;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[c,d,b,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lG,d0,a.crossEven73x77,br0];unfold lZ.aQO at br0;linarith only[c,d,b,n0,n1,p8,p9,kM,mI,kU,kJ,lG,d0,a.crossEven73x77,br0]
lemma l8F{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (b:5664*0+5003*0<=661*(x 10/2)+4342*nJ x+-4999*jH x+-2971*kH x+6551*(x 4+x 5)+-9999*x 6-507136+10001*1+1487*((x 18-x 19)/2+jH x/4)+331*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (g:35*0+35*0<=35*nJ x-33*jH x-21*kH x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+cash)
 (b:5664*0+5003*0<=661*(x 10/2)+4342*nJ x+-4999*jH x+-2971*kH x+6551*(x 4+x 5)+-9999*x 6-507136+10001*1+1487*((x 18-x 19)/2+jH x/4)+331*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (d:2048<=jH x)
 (f:jH x<=2048)
 (c:109*0+96*0<=13*(x 10/2)+83*nJ x-96*jH x-57*kH x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+jH x/4)+7*((6*(x 18-x 19)+jH x)/8))
 (e:1213*0+1071*0<=142*(x 10/2)+929*nJ x-1071*jH x-637*kH x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+jH x/4)+71*((6*(x 18-x 19)+jH x)/8))
 (h:25*0+25*0<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at g d f c e h b b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have u:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have m:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have v:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b,d,c]
 ·linarith only[b,c,n0,p8,p9,kM,p11,kU,kJ,odd,a.wr72]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.cross15,d,c]
 ·first | (first | linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,d,c] | exact(by linarith only[b,p8,p9,kM,p11,kU,kJ,d,c,base.tight42])) | (rcases a.crossCubic with q|q<;>rcases a.crossEven75 with r|r<;>linarith[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,d,c,base.hz,base.short39,base.tight42,a.wr72,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73])
 ·linarith only[b,d,c,n0,p8,p9,kM,p11,kU,kJ,a.nqFour76,a.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossPlus73,d,c]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,d,c,e]
 ·linarith only[b,d,c,n0,p8,p9,kM,p11,kU,kJ,a.wr72]
 ·rcases aOB base.row with n|⟨o,y,w⟩
  ·linarith only[b,d,c,e,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossRear9,n]
  ·unfold lZ.umR at o;unfold lZ.utU at y;linarith only[b,d,c,e,n0,p9,kM,p12,mI,kU,kJ,lH,lG,a.crossEven73x77,o,w]
 ·rcases aOB base.row with p|⟨j,k,l⟩;linarith only[f,c,e,n3,p11,mI,lH,odd,s,base.tight42,a.short41b,p];unfold lZ.umR at j;unfold lZ.utU at k;linarith only[f,c,e,n3,p12,mI,lH,lG,odd,base.tight42,j,k,l]
 ·linarith only[b,f,n0,n1,p8,p9,kM,p11,kU,kJ,lG,m,a.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! t;obtain⟨d0,d1⟩:=t;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[b,d,c,e,n0,p8,p9,kM,p12,mI,kU,kJ,lG,d0,a.crossEven73x77,br0];unfold lZ.aQO at br0;linarith only[b,d,c,e,n0,p8,p9,kM,mI,kU,kJ,lG,d0,a.crossEven73x77,br0]
lemma l8G{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (g:176*0+176*0<=176*nJ x-175*jH x-105*kH x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+jH x/4)+12*((6*(x 18-x 19)+jH x)/8)+3*cash)
 (b:4096<=jH x)
 (f:86*0+76*0<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (d:280652*0+247934*0<=32718*(x 10/2)+215216*nJ x-247934*jH x-147038*kH x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+jH x/4)+16359*((6*(x 18-x 19)+jH x)/8))
 (e:6502*0+5744*0<=758*(x 10/2)+4986*nJ x-5744*jH x-3410*kH x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+jH x/4)+379*((6*(x 18-x 19)+jH x)/8))
 (c:47*0+41*0<=6*(x 10/2)+35*nJ x-40*jH x-24*kH x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 simp only[kH,nJ,jH] at g b f d e c
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have t:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have l:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have u:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.short41b,b,d,c]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a.short41b,b,c]
 ·linarith only[b,e,n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.short41b,b,d,c]
 ·first | (first | linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,op3,b,d,c] | exact(by linarith only[n0,p8,p9,kM,p11,kU,kJ,b,d,c,a.crossEven73,a.crossPlus73])) | (rcases a.crossCubic with p|p<;>rcases a.crossEven75 with q|q<;>linarith[n0,n1,p8,p9,kM,p11,kU,kJ,op3,b,d,c,base.hz,base.short39,base.tight42,a.short41b,a.wr72,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,op3,b,e,op1]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour73,b,e]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,a.short41b,b,d,c]
 ·rcases aOB base.row with m|⟨n,w,v⟩
  ·linarith only[b,e,c,n0,p9,kM,p11,mI,kJ,lH,odd,s,a.crossFour73,a.crossRear9,m]
  ·unfold lZ.umR at n;unfold lZ.utU at w;linarith only[b,d,e,c,n0,p9,kM,p12,mI,kU,kJ,lH,lG,a.crossEven73x77,n,v]
 ·rcases aOB base.row with o|⟨h,j,k⟩;linarith only[e,n0,n1,n3,p9,kM,p11,mI,kJ,lH,odd,s,base.tight42,o];unfold lZ.umR at h;unfold lZ.utU at j;linarith only[e,n0,n1,n3,p9,kM,p12,mI,kJ,lH,lG,base.tight42,h,j,k]
 ·linarith only[c,n0,p8,p9,kM,p11,kU,kJ,lG,l,base.hz,a.crossFour68,a.crossFour73,a.crossEven73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! r;obtain⟨d0,d1⟩:=r;rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[b,f,e,c,n0,p8,p9,kM,p12,mI,kU,kJ,lG,d1.2,a.blH,br0];unfold lZ.aQO at br0;linarith only[b,f,e,c,n0,p8,p9,kM,mI,kU,kJ,lG,d1.2,a.blH,br0]
lemma l8b{x:ℕ→ℚ}{z M db dt du ix O back:ℚ}
 (o:Xu x z)(p:aku x z)
 (b:ay8 x z M db dt du ix O back)(bound:du<=db)
 {cash:ℚ}(d:cash<=back)(w:asq x db (2*dt+du) cash 12)(k:154*db+142*(2*dt+du)<=12*(x 10/2)+130*(nJ x)+-54*(jH x)+-98*(kH x)+108*(x 4+x 5)+-192*(x 6)+66*(-128)+20*((((x 15-2*x 19)-1016)/8))+48*((x 18-x 19)/2+jH x/4)+3*(cash)+12*(kH x-x 14+db))(t:byz x db (2*dt+du) cash)
 (c:cOZ x db (2*dt+du) cash)
 (q:8160*db+8159*(2*dt+du)<=1*(x 10/2)+8158*nJ x+-8155*jH x+-4904*kH x+10002*(x 4+x 5)+-9900*x 6-418560+10001*((jH x-1016)/8)+2453*((x 18-x 19)/2+jH x/4)+552*((6*(x 18-x 19)+jH x)/8)+138*cash)
 (r:81567*db+81566*(2*dt+du)<=1*(x 10/2)+81565*nJ x+-81559*jH x+-49048*kH x+100002*(x 4+x 5)+-99013*x 6-4185472+100001*((jH x-1016)/8)+24526*((x 18-x 19)/2+jH x/4)+5512*((6*(x 18-x 19)+jH x)/8)+1378*cash)
 (y:45*db+45*(2*dt+du)<=45*nJ x-36*jH x-27*kH x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((jH x-1016)/8)+14*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (D:45*db+45*(2*dt+du)<=45*nJ x-45*jH x-27*kH x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+1*cash)
 (f:1024<=jH x)
 (E:jH x<=3072)
 (G:137*db+121*(2*dt+du)<=16*(x 10/2)+105*nJ x-121*jH x-72*kH x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(jH x/8)+36*((x 18-x 19)/2+jH x/4)+8*((6*(x 18-x 19)+jH x)/8))
 (H:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*nJ x-82645*jH x-49074*kH x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((jH x)/8-127)+24537*((x 18-x 19)/2+jH x/4)+5467*((6*(x 18-x 19)+jH x)/8))
 (u:88192*db+77882*(2*dt+du)<=10310*(x 10/2)+67572*nJ x-77881*jH x-46395*kH x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((jH x)/8-127)+23198*((x 18-x 19)/2+jH x/4)+5155*((6*(x 18-x 19)+jH x)/8))
 (v:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*nJ x-7000*jH x-4155*kH x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+jH x/4)+462*((6*(x 18-x 19)+jH x)/8))
 (A:25*db+25*(2*dt+du)<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(jH x/8-127)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep10:=eq81r10p12 w;simp only[nJ,kH,jH] at ep10
 have e:=b.core
 simp only[kH,nJ,jH] at k
 unfold cOZ at c
 simp only[kH,nJ,jH] at y D f E G H u v A q r c
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=e.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=e.op1
 have op2:=e.op2
 have op3:=e.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[e.hz,n0,p8,p9,kM,p11,kU,kJ,o.short41b,p.high,p.den,b.tn,b.un,b.sn,b.ha,f,u]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,e.short39,b.dn,b.tn,b.un,f,u]
 ·have L:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un N;apply or_iff_not_imp_left.mpr;intro I;push Not at I;refine⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,o.wr72,b.dn,b.tn,b.un,f,v]
  ·linarith only[d,c,f,n0,n1,n3,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[d,c,f,n0,n1,n3,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g C S R T K Q J m
  have L:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at m ⊢
  constructor
  ·by_contra! h
   obtain⟨I,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨n,add6⟩:=t
   simp only[kH,nJ,jH] at add6
   have B:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have P:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases n with n|n
   ·have a:=fI2 w;simp only[nJ,kH,jH] at a;linarith only[bound,d,k,f,n0,n3,p8,p9,kM,p12,mI,kU,kJ,lH,C,T,J,m,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.1,n,a,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep10,le_max_right (0:ℚ) (x 6)]
   ·have a:=fI2 w;simp only[nJ,kH,jH] at a;linarith only[bound,d,k,f,n0,n3,p9,kM,kU,kJ,lG,C,T,J,m,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.1,n,a,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep10,le_max_right (0:ℚ) (x 6)]
  ·linarith only[n0,p9,kU,kJ,p.low,p.aoy,p.range,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,d,y,f,C]
lemma l8c{x:ℕ→ℚ}{z C db dt du ix H back:ℚ}
 (k:Xu x z)(w:aku x z)
 (a:ay8 x z C db dt du ix H back)(bound:du<=db)
 {cash:ℚ}(e:cash<=back)(o:byz x db (2*dt+du) cash)
 (d:821300*db+821299*(2*dt+du)<=1*(x 10/2)+821298*nJ x+-821295*jH x+-492226*kH x+749856*(x 4+x 5)+-999999*x 6-42003456+1*(jH x)+246115*((x 18-x 19)/2+jH x/4)+55305*((6*(x 18-x 19)+jH x)/8)+13826*cash)
 (p:50*db+50*(2*dt+du)<=50*nJ x-30*jH x-30*kH x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+cash)
 (c:4096<=jH x)
 (q:86*db+76*(2*dt+du)<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (r:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*nJ x-82645*jH x-49074*kH x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((jH x))+24537*((x 18-x 19)/2+jH x/4)+5467*((6*(x 18-x 19)+jH x)/8))
 (b:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*nJ x-7000*jH x-4155*kH x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+jH x/4)+462*((6*(x 18-x 19)+jH x)/8))
 (t:62*db+62*(2*dt+du)<=62*nJ x-62*jH x-37*kH x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have n:=a.core
 simp only[kH,nJ,jH] at p c q r b t d
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=n.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=n.op1
 have op2:=n.op2
 have op3:=n.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,k.short41b,a.tn,a.un,a.sn,a.ha,c,b]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,k.short41b,a.dn,a.tn,a.un,c,b]
 ·have G:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un D;apply or_iff_not_imp_left.mpr;intro B;push Not at B;refine⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,k.short41b,a.dn,a.tn,a.un,c,b]
  ·linarith only[e,d,c,b,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,a.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[e,d,c,b,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,a.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g y L K E A J I f
  have G:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at f ⊢
  constructor
  ·by_contra! h
   obtain⟨B,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨m,add6⟩:=o
   simp only[kH,nJ,jH] at add6
   have u:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have v:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases m with m|m
   ·linarith only[n1,a.ht,v,add6,f,a.un,m,lH,kU,u,mI,n0,n3,A,y,a.Ov.lbs,p9,e,b,a.Ov.lk,a.Ov.lq,p12,kJ,c,k.crossFour68,d3,p8]
   ·linarith only[p9,b,v,u,n3,y,a.ht,a.Ov.lbs,f,a.ha,c,n0,k.crossFour68,kJ,m,lG,a.un,d3,add6,n1,A,kU,a.sn,e]
  ·linarith only[b,n3,kU,kJ,odd,y,E,A,w.range,a.dn,a.tn,a.un,a.sn,a.ha,a.hb,a.bn,a.Ov.low,a.Ov.lk]
lemma l80{x:ℕ→ℚ}{z I db dt du ix K back:ℚ}
 (k:Xu x z)(v:aku x z)
 (b:ay8 x z I db dt du ix K back)(bound:du<=db)
 {cash:ℚ}(e:cash<=back)(t:asq x db (2*dt+du) cash 14)(r:byz x db (2*dt+du) cash)
 (c:cO0 x db (2*dt+du) cash)
 (p:8225*db+8224*(2*dt+du)<=1*(x 10/2)+8223*nJ x+-8220*jH x+-4932*kH x+8339*(x 4+x 5)+-9999*x 6-841728+10001*1+2468*((x 18-x 19)/2+jH x/4)+552*((6*(x 18-x 19)+jH x)/8)+138*cash)
 (q:500007*db+500006*(2*dt+du)<=1*(x 10/2)+500005*nJ x+-499999*jH x+-300501*kH x+456491*(x 4+x 5)+-608794*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+jH x/4)+33576*((6*(x 18-x 19)+jH x)/8)+8394*cash)
 (u:35*db+35*(2*dt+du)<=35*nJ x-33*jH x-21*kH x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+cash)
 (d:2048<=jH x)
 (w:jH x<=2048)
 (o:109*db+96*(2*dt+du)<=13*(x 10/2)+83*nJ x-96*jH x-57*kH x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+jH x/4)+7*((6*(x 18-x 19)+jH x)/8))
 (y:1213*db+1071*(2*dt+du)<=142*(x 10/2)+929*nJ x-1071*jH x-637*kH x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+jH x/4)+71*((6*(x 18-x 19)+jH x)/8))
 (A:25*db+25*(2*dt+du)<=25*nJ x-25*jH x-15*kH x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+jH x/4)+2*((6*(x 18-x 19)+jH x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep11:=eq81r11p14 t;simp only[nJ,kH,jH] at ep11
 have n:=b.core
 unfold cO0 at c
 simp only[kH,nJ,jH] at u d w o y A p q c
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=n.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=n.op1
 have op2:=n.op2
 have op3:=n.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,k.short41b,b.tn,b.un,b.sn,b.ha,d,o]
 ·linarith only[n1,n3,p8,kM,p11,kU,kJ,k.short41b,b.dn,b.tn,b.un,b.sn,b.ha,b.Ov.low,d,o]
 ·have C:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un J;apply or_iff_not_imp_left.mpr;intro D;push Not at D;refine⟨?_,?_,?_⟩
  ·linarith only[e,c,u,d,n0,p9,kM,kU,kJ,C,dn,tn,un,D,b.bn]
  ·linarith only[e,c,q,d,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[e,c,q,d,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g E O N P H M G f
  have C:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at f ⊢
  constructor
  ·by_contra! h
   obtain⟨D,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨m,add6⟩:=r
   simp only[kH,nJ,jH] at add6
   have B:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have L:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold acx
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases m with m|m
   ·have a:=fI3 t;simp only[nJ,kH,jH] at a;linarith only[bound,e,c,d,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,E,P,G,f,d3,d7.2.2.2.2.2.2.2.2.2.2.1,m,a,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep11,le_max_right (0:ℚ) (x 6)]
   ·have a:=fI3 t;simp only[nJ,kH,jH] at a;linarith only[bound,e,c,d,n0,n1,p9,kM,kU,kJ,lG,E,P,G,f,d3,d7.2.2.2.2.2.2.2.2.2.2.1,m,a,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep11,le_max_right (0:ℚ) (x 6)]
  ·linarith only[k.short63,v.aoy,d,o,n0,p8,kM,p11,kU,kJ,b.dn,b.tn,b.un,b.sn,b.ha,b.bn,b.Ov.low,E]
lemma l82{x:ℕ→ℚ}{z L db dt du ix O back:ℚ}
 (f:Xu x z)(I:aku x z)
 (b:ay8 x z L db dt du ix O back)(bound:du<=db)
 {cash:ℚ}(e:cash<=back)(t:asq x db (2*dt+du) cash 15)
 (a:cO1 x db (2*dt+du) cash)
 (n:821298*db+821297*(2*dt+du)<=1*(x 10/2)+821296*nJ x+-821293*jH x+-492088*kH x+749795*(x 4+x 5)+-999999*x 6-84004864+1*(jH x)+246109*((x 18-x 19)/2+jH x/4)+54996*((6*(x 18-x 19)+jH x)/8)+13749*cash)
 (D:176*db+176*(2*dt+du)<=176*nJ x-175*jH x-105*kH x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+jH x/4)+12*((6*(x 18-x 19)+jH x)/8)+3*cash)
 (k:4096<=jH x)
 (E:86*db+76*(2*dt+du)<=10*(x 10/2)+66*nJ x-76*jH x-45*kH x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+jH x/4)+5*((6*(x 18-x 19)+jH x)/8))
 (w:280652*db+247934*(2*dt+du)<=32718*(x 10/2)+215216*nJ x-247934*jH x-147038*kH x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+jH x/4)+16359*((6*(x 18-x 19)+jH x)/8))
 (r:6502*db+5744*(2*dt+du)<=758*(x 10/2)+4986*nJ x-5744*jH x-3410*kH x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+jH x/4)+379*((6*(x 18-x 19)+jH x)/8))
 (u:47*db+41*(2*dt+du)<=6*(x 10/2)+35*nJ x-40*jH x-24*kH x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep11:=eq81r11p15 t;simp only[nJ,kH,jH] at ep11
 have q:=b.core
 unfold cO1 at a
 obtain⟨tall6,a⟩:=a
 simp only[kH,nJ,jH] at D k E w r u n a
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=q.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=q.op1
 have op2:=q.op2
 have op3:=q.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,f.short41b,b.tn,b.un,b.sn,b.ha,k,r]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,f.short41b,b.dn,b.tn,b.un,k,r]
 ·have K:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un M;apply or_iff_not_imp_left.mpr;intro H;push Not at H;refine⟨?_,?_,?_⟩
  ·linarith only[k,w,u,n0,p8,p9,kM,p11,kU,kJ,K,dn,tn,un,H,b.bn]
  ·linarith only[e,k,a,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[e,k,a,n0,n1,n3,p9,kM,kU,kJ,dn,tn,un,b.bn,le_max_left (0:ℚ) (x 4-851),ebU0 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g A R Q N B P J d
  have K:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at d ⊢
  constructor
  ·by_contra! h
   obtain⟨H,d1,d2,d3,d4,d5,d6,d7⟩:=h
   rcases eq81tri t with br0|br0;linarith only[e,k,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,A,N,J,d,d1,d7.2.2.2.2.2.2.2.2.2.2.1,f.a2c,b.un,b.ht,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep11,br0,le_max_right (0:ℚ) (x 6)];linarith only[e,k,n0,n1,n3,p9,kM,kU,kJ,lG,A,N,J,d,d1,d7.2.2.2.2.2.2.2.2.2.2.1,f.a2c,b.un,b.ht,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep11,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[r,kU,kJ,odd,A,N,B,f.cross15,I.range,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.floor71,b.Ov.low,b.Ov.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
lemma l8z{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(d:Xu x z)
 {cash:ℚ}(e:asq x 0 0 cash 0)
 (c:crL x 0 0 cash)
 (k:107*0+87*0<=20*(x 10/2)+67*nJ x-87*jH x-53*kH x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (l:32<=jH x)
 (h:6*0+5*0<=1*(x 10/2)+4*nJ x-3*jH x-3*kH x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 have fresh81_ep4:=eq81r4p0 e;simp only[nJ,kH,jH] at fresh81_ep4
 have ep15:=eq81r15p0 e;simp only[nJ,kH,jH] at ep15
 unfold crL at c
 simp only[kH,nJ,jH] at k l h c
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 exfalso
 rcases c with ⟨g,j|f⟩
 ·linarith only[n0,n1,p8,p9,kM,p11,kJ,lG,s,g,j,d.highPeak72,fresh81_ep4]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,f,base.hz,d.aM3,d.a2c,ep15]
lemma l8A{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (b:5955*0+5243*0<=712*(x 10/2)+4531*nJ x+-5237*jH x+-3066*kH x+713*(x 4+x 5)+-9999*x 6-16360+712*((17408+jH x)/3)+1535*((x 18-x 19)/2+jH x/4)+357*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (q:6*0+5*0<=(x 10/2)+4*nJ x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (e:6*0+5*0<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (j:6*0+5*0<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (k:64<=jH x)
 (g:jH x<=18560)
 (r:17*0+15*0<=2*(x 10/2)+13*nJ x-9*jH x-9*kH x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+jH x)/3)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (t:67*0+59*0<=8*(x 10/2)+51*nJ x-54*jH x-36*kH x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(jH x))/3)+18*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (f:4518*0+4000*0<=518*(x 10/2)+3482*nJ x-4000*jH x-2329*kH x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+jH x/4)+259*((6*(x 18-x 19)+jH x)/8))
 (c:245*0+215*0<=30*(x 10/2)+185*nJ x-194*jH x-132*kH x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(jH x))/3)+66*((x 18-x 19)/2+jH x/4)+15*((6*(x 18-x 19)+jH x)/8))
 (d:154*0+136*0<=18*(x 10/2)+118*nJ x-135*jH x-79*kH x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 simp only[kH,nJ,jH] at q e j k g r t f c d b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have o:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have h:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have p:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact(by linarith only[b,k,n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b])
 ·first | (first | linarith only[n0,n1,p8,p9,kM,p11,kJ,odd,a.short41b,e,g] | exact(by linarith only[d,n0,n1,p8,p9,kM,p11,kJ,e,g,a.short63])) | (rcases a.crossCubic with l|l<;>rcases a.crossEven75 with m|m<;>linarith[n0,n1,p8,p9,kM,p11,kJ,odd,a.short41b,e,g,base.hz,base.short39,base.tight42,a.wr72,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,odd,a.crossFour68,e,g]
 ·linarith only[base.hz,b,a.crossEven73,n0,n1,odd,kM,p11,kU,kJ,p8,p9]
 ·linarith only[b,e,d,n0,p8,p9,kM,p11,kU,kJ,a.nqFour76,a.cross22]
 ·linarith only[b,j,c,n0,n3,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,a.crossFour68,e,f]
 ·linarith only[e,n0,p8,p9,kM,p11,kU,kJ,a.short41b,a.wr72,b]
 ·rcases base.row.first with br0|br0;unfold lZ.aQN at br0;linarith only[b,f,c,d,n0,p8,p9,kM,p12,mI,kU,kJ,lG,a.crossEven73x77,br0];unfold lZ.aQO at br0;linarith only[b,f,c,d,n0,p8,p9,kM,mI,kU,kJ,lG,a.crossEven73x77,br0]
 ·linarith only[b,g,c,n0,p9,kM,kU,kJ,lG,base.hz,a.aq6,a.aBO]
 ·linarith only[b,g,d,n0,p8,p9,kM,p11,kU,kJ,lG,h,a.short41b,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! n;obtain⟨d0,d1⟩:=n;exact False.elim ((by linarith only[f,c,d,n0,p9,kM,kU,kJ,lG,op3,d1,base.tight42,a.cross18,n1,a.wr72,b]))
lemma l8H{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}
 (b:5882*0+5182*0<=700*(x 10/2)+4482*nJ x+-5174*jH x+-3011*kH x+701*(x 4+x 5)+-9999*x 6-16064+1*(jH x)+1507*((x 18-x 19)/2+jH x/4)+350*((6*(x 18-x 19)+jH x)/8)+0*cash)
 (j:6*0+5*0<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (h:6*0+5*0<=(x 10/2)+4*nJ x-4*jH x-3*kH x+4*(x 4+x 5)-8*x 6-16*(1)+3*jH x+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (l:30*0+30*0<=30*nJ x-18*jH x-18*kH x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (d:18624<=jH x)
 (g:35*0+31*0<=4*(x 10/2)+27*nJ x-31*jH x-18*kH x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (e:4518*0+4000*0<=518*(x 10/2)+3482*nJ x-4000*jH x-2329*kH x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+jH x/4)+259*((6*(x 18-x 19)+jH x)/8))
 (c:154*0+136*0<=18*(x 10/2)+118*nJ x-135*jH x-79*kH x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 simp only[kH,nJ,jH] at j h l d g e c b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have p:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have k:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have q:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[b,d,n0,n3,p8,p9,kM,p11,kU,kJ,a.short41b]
 ·first | (first | linarith only[n0,n1,p8,p9,kM,p11,kJ,odd,a.wr72,h,g] | exact(by linarith only[c,n0,n1,p8,p9,kM,p11,kJ,h,g,a.short63])) | (rcases a.crossCubic with m|m<;>rcases a.crossEven75 with n|n<;>linarith[n0,n1,p8,p9,kM,p11,kJ,odd,a.wr72,h,g,base.hz,base.short39,base.tight42,a.short41b,a.highPeak72,a.short63,a.cross3,a.cross13,a.cross15,a.cross18,a.crossFour68,a.cross22,a.crossFour73,a.crossEven73,a.crossPlus73])
 ·linarith only[b,d,e,c,n0,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[b,d,c,p8,p9,kM,p11,kU,kJ,base.tight42]
 ·linarith only[b,d,c,n0,p8,p9,kM,p11,kU,kJ,a.nqFour76,a.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,odd,a.crossEven73,j,g]
 ·linarith only[b,d,e,c,n0,p8,p9,kM,p11,kU,kJ,a.crossEven73x77]
 ·linarith only[d,c,n0,p8,p9,kM,p11,kU,kJ,a.wr72,b]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[b,a.crossFour68,n0,n1,kM,p12,mI,kU,kJ,lG,p8,p9,d,e,f]
  ·unfold lZ.aQO at f;linarith only[b,n0,n1,odd,op1,kM,p11,mI,kU,kJ,p8,p9,e,f]
 ·rcases base.row.first with f|f
  ·unfold lZ.aQN at f;linarith only[b,e,c,n0,p8,p9,kM,p12,mI,kU,kJ,lG,f,a.short41b]
  ·unfold lZ.aQO at f;linarith only[b,e,c,n0,p8,p9,kM,mI,kU,kJ,lG,f,a.short41b]
 ·linarith only[b,e,c,n0,p8,p9,kM,p11,kU,kJ,lG,k,a.short41b,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! o;obtain⟨d0,d1⟩:=o;linarith only[b,d,e,n0,n1,p9,kM,kU,kJ,lG,d1,base.hz,a.aBO]
lemma l8I{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(a:Xu x z)
 {cash:ℚ}(extra81:asq x 0 0 cash 3)
 (f:128<=jH x)
 (b:jH x<=2560)
 (d:17*0+15*0<=2*(x 10/2)+13*nJ x+3*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (e:6697*0+5899*0<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((jH x))+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (c:8559*0+7520*0<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*jH x)/20)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):aku x z:=by
 have fresh81_ep0:=eq81r0p3 extra81;simp only[nJ,kH,jH] at fresh81_ep0
 simp only[kH,nJ,jH] at f b d e c
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[b,c,n3,p8,p9,kM,p11,kU,kJ,base.tight42]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kJ,odd,a.short63,fresh81_ep0]
 ·linarith only[kU,kJ,e,n1,n0,p8,n3,p9,op1,kM,p11,b]
 ·linarith only[b,n0,n1,p8,p9,kM,p11,kJ,odd,a.short63,fresh81_ep0]
 ·linarith only[b,c,n0,n1,p8,p9,kM,p11,kJ,odd,a.crossRear9,fresh81_ep0]
 ·linarith only[n0,p11,b,p8,kJ,n3,kM,n1,kU,d,op1,p9]
 ·linarith only[p11,p8,n3,kJ,p9,kM,d,b,op1,n0,kU,e]
 ·linarith only[b,c,n0,p8,p9,kM,p11,kJ,odd,a.short41b,fresh81_ep0]
 ·linarith only[b,c,n0,n1,p9,kM,kU,kJ,lG,a.short41b,a.crossEven73x77,a.crossPlus73]
 ·linarith only[base.hz,a.crossFour68,n0,n1,kM,kU,kJ,lG,p9,b,d,e]
 ·have h:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=
    le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  linarith only[b,n0,n1,p8,p9,kM,p11,kJ,lG,odd,h,base.hz,a.apT,fresh81_ep0]
 ·by_contra! g;obtain⟨d0,d1⟩:=g;linarith only[d0,a.short41b,n0,n1,n3,op1,kM,kU,kJ,lG,p9,b,c]
lemma l77{x:ℕ→ℚ}{z v db dt du ix B back:ℚ}
 (m:Xu x z)(d:aku x z)
 (b:ay8 x z v db dt du ix B back)(bound:du<=db)
 {cash:ℚ}(r:cash<=back)(o:asq x db (2*dt+du) cash 0)
 (n:crL x db (2*dt+du) cash)
 (a:cO2 x db (2*dt+du) cash)
 (p:107*db+87*(2*dt+du)<=20*(x 10/2)+67*nJ x-87*jH x-53*kH x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (y:32<=jH x)
 (A:6*db+5*(2*dt+du)<=1*(x 10/2)+4*nJ x-3*jH x-3*kH x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have fresh81_ep4:=eq81r4p0 o;simp only[nJ,kH,jH] at fresh81_ep4
 have ep12:=eq81r12p0 o;simp only[nJ,kH,jH] at ep12
 have f:=b.core
 unfold cO2 at a
 simp only[kH,nJ,jH] at p y A a
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=f.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=f.op1
 have op2:=f.op2
 have op3:=f.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨?_,?_,?_,?_⟩
 ·linarith only[a,p,n0,p9,kU,kJ,d.high,d.range,b.tn,b.un,b.sn,b.ha,b.Ov.lbs,b.Ov.lk,m.short63]
 ·linarith only[a,p,n1,p8,p9,kM,p11,kU,kJ,d.aoy,b.dn,b.tn,b.un,m.short41b]
 ·intro _ _ _ _
  have q:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  left
  linarith only[a,p,n0,p8,p9,kM,p11,kU,kJ,d.high,d.aoy,b.dn,b.tn,b.un,b.bn,q]
 ·intro j l g w E D G u t C e
  have q:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  simp only[add_zero] at e
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[p9,kU,kJ,w,u,t,e,d5,d9,m.apT,b.un,b.sn,b.ht,b.ha,b.floor71,d.high,d.range,b.Ov.lbs,b.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,fresh81_ep4,ep12,le_max_right (0:ℚ) (x 6)]
  ·linarith only[a,p,n0,p9,kU,kJ,d.aoy,d.range,b.dn,b.tn,b.un,b.sn,b.ha,b.bn,b.Ov.lbs,b.Ov.lk,u,t,q,e]
lemma l78{x:ℕ→ℚ}{z A db dt du ix M back:ℚ}
 (m:Xu x z)(p:aku x z)
 (b:ay8 x z A db dt du ix M back)(bound:du<=db)
 {cash:ℚ}(d:cash<=back)(q:asq x db (2*dt+du) cash 1)(c:34*db+34*(2*dt+du)<=34*(nJ x)+-29*(jH x)+-21*(kH x)+-48*(x 6)+14*(-8)+31*(((17408+(x 15-2*x 19))/3))+11*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+1*(cash))
 (a:250*db+246*(2*dt+du)<=4*(x 10/2)+242*nJ x-235*jH x-152*kH x+289*(x 4+x 5)-300*x 6+102*(-8)+279*((17408+(jH x))/3)+76*((x 18-x 19)/2+jH x/4)+20*((6*(x 18-x 19)+jH x)/8)+5*cash)
 (H:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (v:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (y:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (I:64<=jH x)
 (J:jH x<=18560)
 (K:17*db+15*(2*dt+du)<=2*(x 10/2)+13*nJ x-9*jH x-9*kH x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+jH x)/3)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (L:67*db+59*(2*dt+du)<=8*(x 10/2)+51*nJ x-54*jH x-36*kH x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(jH x))/3)+18*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (t:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*nJ x-4000*jH x-2329*kH x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+jH x/4)+259*((6*(x 18-x 19)+jH x)/8))
 (n:245*db+215*(2*dt+du)<=30*(x 10/2)+185*nJ x-194*jH x-132*kH x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(jH x))/3)+66*((x 18-x 19)/2+jH x/4)+15*((6*(x 18-x 19)+jH x)/8))
 (o:154*db+136*(2*dt+du)<=18*(x 10/2)+118*nJ x-135*jH x-79*kH x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep13:=eq81r13p1 q;simp only[nJ,kH,jH] at ep13
 have k:=b.core
 simp only[kH,nJ,jH] at c
 simp only[kH,nJ,jH] at H v y I J K L t n o a
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=k.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=k.op1
 have op2:=k.op2
 have op3:=k.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY b.dn b.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,s,m.short41b,b.tn,b.un,b.sn,b.ha,n]
 ·linarith only[k.hz,n1,p8,kM,p11,kU,kJ,s,m.cross15,p.high,p.volume,b.dn,b.tn,b.un,b.sn,b.ha,b.Ov.low,n]
 ·have r:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un D;apply or_iff_not_imp_left.mpr;intro u;push Not at u;refine⟨?_,?_,?_⟩
  ·linarith only[d,c,v,o,n0,n1,p8,p9,kM,p11,kU,kJ,r,dn,tn,un,u]
  ·linarith only[d,c,a,J,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,u,ebU0 (x 1) (x 4) (x 5) (x 6) back,ebU1 (x 1) (x 4) (x 5) (x 6) back]
  ·linarith only[d,c,a,J,n0,n1,p8,p9,kM,p11,kU,kJ,dn,tn,un,u,ebU0 (x 1) (x 4) (x 5) (x 6) back,ebU1 (x 1) (x 4) (x 5) (x 6) back]
 ·intro j l g E G N O w C B f
  have r:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at f ⊢
  constructor
  ·by_contra! h
   obtain⟨u,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have e:=irV q;simp only[nJ,kH,jH] at e;rcases eq81tri q with br0|br0;linarith only[bound,d,J,n,n0,n1,p8,p9,kM,p12,mI,kU,kJ,lH,E,O,B,f,d7.2.2.2.2.2.2.2.2.2.2.1,d7.2.2.2.2.2.2.2.2.2.2.2.2.2,e,b.Ov.ldet,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep13,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,d,J,n,n0,n1,p9,kM,kU,kJ,lG,E,O,B,f,d7.2.2.2.2.2.2.2.2.2.2.1,e,b.dn,b.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep13,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[d,a,y,t,n0,n3,p9,kU,kJ,G,w,C,r,f,p.range,b.tn,b.un,b.sn,b.ha,b.Ov.lbs,b.Ov.lk]
lemma l83{x:ℕ→ℚ}{z D db dt du ix I back:ℚ}
 (o:Xu x z)(n:aku x z)
 (a:ay8 x z D db dt du ix I back)(bound:du<=db)
 {cash:ℚ}(d:cash<=back)(r:asq x db (2*dt+du) cash 2)(e:70*db+70*(2*dt+du)<=70*(nJ x)+-70*(jH x)+-44*(kH x)+2*(x 4+x 5)+-85*(x 6)+31*(-8)+135*(((33826+129*(x 15-2*x 19))/256))+20*((x 18-x 19)/2+jH x/4)+7*((6*(x 18-x 19)+jH x)/8)+1*(cash))
 (b:4086*db+4086*(2*dt+du)<=4086*nJ x-4085*jH x-2407*kH x+3548*(x 4+x 5)-5000*x 6+1606*(-8)+1204*((x 18-x 19)/2+jH x/4)+251*((6*(x 18-x 19)+jH x)/8)+54*cash)
 (v:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-jH x-3*kH x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (w:6*db+5*(2*dt+du)<=(x 10/2)+4*nJ x-4*jH x-3*kH x+4*(x 4+x 5)-8*x 6-16*(1)+3*jH x+2*((x 18-x 19)/2+jH x/4)+((6*(x 18-x 19)+jH x)/8))
 (y:30*db+30*(2*dt+du)<=30*nJ x-18*jH x-18*kH x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+jH x/4)+3*((6*(x 18-x 19)+jH x)/8)+cash)
 (m:18624<=jH x)
 (A:35*db+31*(2*dt+du)<=4*(x 10/2)+27*nJ x-31*jH x-18*kH x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+jH x/4)+4*((6*(x 18-x 19)+jH x)/8))
 (p:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*nJ x-4000*jH x-2329*kH x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+jH x/4)+259*((6*(x 18-x 19)+jH x)/8))
 (q:154*db+136*(2*dt+du)<=18*(x 10/2)+118*nJ x-135*jH x-79*kH x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+jH x/4)+9*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep13:=eq81r13p2 r;simp only[nJ,kH,jH] at ep13
 have f:=a.core
 simp only[kH,nJ,jH] at e
 simp only[kH,nJ,jH] at v w y m A p q b
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=f.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=f.op1
 have op2:=f.op2
 have op3:=f.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,o.short41b,n.high,a.tn,a.un,a.sn,a.ha,m,p]
 ·linarith only[n1,p8,p9,kM,p11,kU,kJ,o.short41b,n.aoy,a.dn,a.tn,a.un,m,p]
 ·have u:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un G;apply or_iff_not_imp_left.mpr;intro t;push Not at t;refine⟨?_,?_,?_⟩
  ·linarith only[d,e,b,q,n0,p8,p9,kM,p11,kU,kJ,u,dn,tn,un,t,a.bn]
  ·linarith only[d,e,b,n0,n1,n3,p8,p9,kM,p11,kU,kJ,s,dn,tn,un,t,ebU1 (x 1) (x 4) (x 5) (x 6) back,ep13]
  ·linarith only[d,e,b,n0,n1,n3,p8,p9,kM,p11,kU,kJ,s,dn,tn,un,t,ebU1 (x 1) (x 4) (x 5) (x 6) back,ep13]
 ·intro j l g B L K H C J E k
  have u:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at k ⊢
  constructor
  ·by_contra! h
   obtain⟨t,d1,d2,d3,d4,d5,d6,d7⟩:=h
   rcases eq81tri r with br0|br0;linarith only[bound,d,e,b,p,n0,n3,p8,p9,kM,p12,mI,kU,kJ,lH,B,E,k,d7.2.2.2.2.2.2.2.2.2.2.1,a.dn,a.Ov.ldet,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW10 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ebW13 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep13,br0,le_max_right (0:ℚ) (x 6)];linarith only[bound,d,e,b,p,n0,n3,p9,kM,kU,kJ,lG,B,H,E,k,d7.2.2.2.2.2.2.2.2.2.2.1,a.dn,a.Ov.lbs,ebW0 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep13,br0]
  ·linarith only[m,p,kU,kJ,B,H,C,n.size,n.range,a.dn,a.tn,a.un,a.sn,a.ht,a.ha,a.hb,a.bn,a.Ov.low,a.Ov.lk]
lemma l84{x:ℕ→ℚ}{z t db dt du ix v back:ℚ}
 (f:Xu x z)(m:aku x z)
 (a:ay8 x z t db dt du ix v back)(bound:du<=db)
 {cash:ℚ}(n:cash<=back)(extra81:asq x db (2*dt+du) cash 3)
 (o:128<=jH x)
 (d:jH x<=2560)
 (p:17*db+15*(2*dt+du)<=2*(x 10/2)+13*nJ x+3*jH x-9*kH x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+jH x/4)+1*((6*(x 18-x 19)+jH x)/8))
 (k:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*nJ x-5899*jH x-3591*kH x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((jH x))+1796*((x 18-x 19)/2+jH x/4)+399*((6*(x 18-x 19)+jH x)/8))
 (e:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*nJ x-7519*jH x-4577*kH x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*jH x)/20)+2288*((x 18-x 19)/2+jH x/4)+520*((6*(x 18-x 19)+jH x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have ep14:=eq81r14p3 extra81;simp only[nJ,kH,jH] at ep14
 have b:=a.core
 simp only[kH,nJ,jH] at o d p k e
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=b.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=b.op1
 have op2:=b.op2
 have op3:=b.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY a.dn a.tn ?_,?_,?_,?_⟩
 ·linarith only[f.short41b,a.ha,a.sn,a.un,a.tn,kU,kJ,p11,kM,p8,p9,n3,n0,n1,k,d]
 ·linarith only[kJ,kU,d,op2,a.dn,a.tn,a.un,b.hz,p11,kM,p8,p9,n1,n3,k]
 ·intro _ _ _ _
  left
  have r:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  linarith only[d,e,n0,n1,n3,p8,p9,kM,p11,kU,kJ,r,a.dn,a.tn,a.un,a.bn]
 ·intro j l g q C B D u A y c
  have r:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  have w:-3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=
    by unfold acx;exact le_max_of_le_right (le_max_left _ _)
  try simp only[add_zero] at c ⊢
  constructor
  ·by_contra! h
   obtain⟨_,d1,_⟩:=h
   rcases eq81tri extra81 with br0|br0;linarith only[n,d,e,n0,n1,n3,p8,p9,kM,p12,mI,kU,kJ,lH,q,D,y,c,d1,f.a2c,a.un,a.ht,a.Ov.lbs,a.Ov.lk,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep14,br0,le_max_right (0:ℚ) (x 6)];linarith only[n,d,e,n0,n1,n3,p9,kU,kJ,lG,q,D,y,c,d1,f.a2c,a.un,a.sn,a.ht,a.ha,a.Ov.lbs,le_max_right (0:ℚ) (x 5-j),ebW4 (x 1) (x 4) (x 5) (x 6) db dt du ix back j,ep14,br0,le_max_right (0:ℚ) (x 6)]
  ·linarith only[d,e,n0,p8,p9,kU,kJ,q,a.dn,a.tn,a.un,a.bn,a.Ov.ldet,a.Ov.lbs,a.Ov.lk,m.aoy,m.range]
