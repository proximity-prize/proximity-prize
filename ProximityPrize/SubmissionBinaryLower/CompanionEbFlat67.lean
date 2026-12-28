import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def a8:=tree85 jP (fun i=>[v0X,v0Y,JSV,wtK,wtL,wtM,jGI,jGn,wtN,wtO,wtP,wtQ,wtR,wtS,wtT,v0Z,wtU,wtV,wtW,v1e,wtX,wtY,wtZ,JSW,wu0,wu1,v1d,wu2,v1f,wu3,wu4,wu5,wu6,wu7,v1g,v1h,wu8,wu9,v1i,wua,wub,wuc,wud,wue,wuf,wug,wuh,wui,wuj,wuk,wul,wum,v1k,v1j,wun,wuo,wup,v1l,wuq,wur,v1m,wus,wut,wuu,wuv,wuw,wux,wuy,wuz,wuA,wuB,wuC,wuD,wuE,wuF,wuG,wuH,wuI,wuJ,wuK,wuL,wuM,wuN,Jpp,v1n,wuO,JSX,JSY,JSZ,wuP,wuQ,JT0,v1q,wuR,wuS,wuT,wuU,wuV,wuW,wuX,wuY,wuZ,wv0,v1r,v1s,wv1,wv2,wv3,wv4,v1b,v1a,v1c,wv5,wv6,wv7,wv8,wv9,wva,wvb,wvc,wvd,wve,wvf,wvg,wvh,wvi,wvj,wvk,v1p,wvl,v1t,v1o,wvm].getD i v0X) (fun i=>[(wAk),(wAh),((fun t=>jD (t%268435456) (t >>> 28))),(wLu),(wCG),(wBu),(wAq),(wBB),(wFS),(wCT),(wMN),(wAZ),(wTJ),(wH1),(wER),(wFR),(wBC),(wIi),(wBn),(wIm),(wLp),(wBf),(wKG),(wBI),(wE8),(wBO),(wBg),(wBz),(wDU),(wK2),(wAy),(wJu),(wGM),(wId),(wGo),(wJZ),(wGB),(wHD),(wOe),(wNu),(wAT),(wQB),(wBw),(wCM),(wXB),(wAo),(wCk),(wEF),(wCu),(wQP),(waI),(wZ1),(wPM),(wDB),(wFf),(wA4),(wQi),(wIO),(wXR),(wZh),(wKL),(wG4),(wCS),(wQ0),(wZ),(wIq),(wLO),(wDd),(wVU),(wOG),(wRz),(wCY),(wD6),(wAF),(wXg),(wAb),(wGn),(wHL),(wBm),(wHi),(wM),(wIf),(wE2),(wAO),(wDE),(wX),(wAN),(wKy),(wAI),(wA3),(wNI),(wF9),(wDz),(wAJ),(wDC),(wRo),(wFU),(wEW),(wJN),(wFx),(wA7),(wLU),(wOf),(wCN),(wZv),(wJ5),(wPz),(wBh),(wAD),(wW),(wAH),(wBS),(wMi),(wA9),(wDT),(wGc),(wAa),(wBj),(wKi),(wBi),(wD4),(wB5),(wB4),(wAE),(wS),(wCl),(wBo),(wIk),(wMW),(wI2),(wI8),(wG6),(wHf),(wBD),(wAl),(wMo),(wI5),(wEB),(wWy),(wXc),(wWK),(wAw),(wOz),(wRZ),(wEv),(wB8),(wAt),(wTI),(wD9),(wBP),(wAd),(wDg),(wEe),(wLQ),(wVJ),(wF7),(wML),(wJk),(wLY),(wNT),(wDP),(wEf),(wNL),(wJP),(wA8),(wUh),(wWh),(wO3),(wAV),(wA),(wGX),(wAC),(wEG),(wam),(wXX),(wN7),(wBx),(wOJ),(wOx),(wQj)].getD i (wAk)) (wAk) 7 8 8
set_option maxHeartbeats 140000000 in
private theorem ab {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<=1-e)
 (J:0<=H)
 (E:0<=1-i-H)
 (d8:0<=a)
 (d3:0<=m)
 (V:x6B o g m)
 (w:0<=k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<=1+2*d-o)
 (y:x9r a d o i)
 (a9:0<=g)
 (d9:0<=s)
 (p:0<=yy)
 (a5:x7Q g yy)
 (d0:0<= -l+2*s-o)
 (r:0<=k+3*i+T)
 (d4:x7U R e π₀)
 (C:x6X T π₀)
 (d5:bZm l i m)
 (G:x7r a i R m)
 (W:xKv o g m a i R)
 (f:bZG s yy R T g)
 (aj:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (e1:x74 a o R T g uu)
 (d2:x7X a o R T g uu)
 (a2:x7Q xr yr)
 (h:J5m R T v)
 (b1:xfl k s a d o z i b)
 (u:Jam k s a d z i)
 (d1:J6b k l s a d o z i v)
 (Q:0<=2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:x8v d)
 (c5:J83 yy R T g rA)
 (ak:0<=2*k-s+a+d-z+7*i+yy+2*v)
 (ubc:bZC a e i m k z)
 (umO:J7j a e i m)
 (ap:J5Q R T)
 (aq:J5Q g yy)
 (ao:0<=1+o)
 (aw:0<= -2*a-4*R-2*yr-l+o+2*g)
 (ucp:J4t e o d g)
 (av:0<=1-i)
 (ubn:0<=1-b)
 (ufx:J5x π₀ i a m e)
 (ukV:J7g m k i b)
 (ucO:bZS R)
 (uhH:bZn R)
 (uAHF:bZZ R)
 (ucf:bZZ d)
 (ai:J8f b a k i m)
 (aA:0<=(-4)-(R-T-rA)\/0<=(R-T-rA)-(0))
 (uch:J5D xr)
 (udU:0<=(0)-(2*g-1*uu)\/0<=(2*g-1*uu)-(2))
 (ueV:0<=(0)-(v)\/0<=(v)-(1))
 (am:0<=(0)-(R-T-rA)\/0<=(R-T-rA)-(4))
 (ueu:0<=(-1)-(v)\/0<=(v)-(0))
 (al:J9T xr)
 (ugG:0<=(0)-(yr)\/0<=(yr)-(4))
 (uAHH:0<=(-4)-(yy-1*g+yr)\/0<=(yy-1*g+yr)-(0))
 (plusintI:xcX i)
 (uce:xev a z)
 (udd:xAD k)
 (plusyz:0<=z):
 0<=14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFm
  (jP 55 (jP 62 (a8 (n75 ["&p`9kr&^O]lcnaH='?od","Vu85Pk,/^,qIA%zGX5O&","Xf%Az?8#:/3=_'9=x^<s","`HNu`MSX?LjIp$tVl&+u","3:p{QxyY2OlkeF=>tO1+","Em{&TRp@W|$#cM+mssV:","XTvnr)M#,2c*{,/^(@4=","ck3JS^E&TY((dI)X>TV_","b6yF)8iK=+LdJ_YI~xHp","k4+<b9iN#b}8fjJQ}N[\\","X7>5`}h?h%B=`SZRa'q>","k@C\\$0AvxV],s(8hO}>|","Bvw#v'tw(g.v_QS0,Z_J","KV@$^8btSl(HcDn(&;`)","X?=<6Hf)^vT_.}2(DFUs","22u1V4tc;hY__RZhlV`t","g\\j,aShJG$_mk^=j4<=9","n`Vxw`DYNG6ZiWg[I(=1","[^WXOM\\)TeW#>p_f4Q<R","dg5'O?C{so,&3SEA07$h","PI6niO7);<asw_w)|2bx","@3kPk8'>{DTqxPqT^8\\R","<.,?o7kx,j{UWv$(Kz3o","SBMD&RUjzKn#OS\\{e>9B","s~nnV|^sQI~h1eK\\%nlU","NA9w&[dQK\\_5q?1rMx<_","hJo;lQR&^'se70C,1W:5","O+RS0SwS}%FHe>3u4Bgk",".?/YsZCope;'Nk{WZ@=Y","|4SiEdb#EEFaeL%d/@wK","Mo_ULyS3AI13OdDe~v,l","1=qt(%W@okipuzQA1tZ`","LbC<aXf)[0\\]$hbuxtQv","_gLq':H@(^([K5E|w;dY","UtH,&ht\\hk~[L=47smto","DPmlaksy`FB}r=saQ0Lq"])) (jP 56 (a8 (n75 ["K*~:uaI$vPn#Cdf\\9B7*","dga7gT}7p'[m/7X&J,hR","*%d}MBU*e]F~ilYK~3/B","OHA`S]0Z'.@Em)xNd{yo",",L.:'o'Ho._~2:^=yVCU","E:[YyVl~1id:bIq>w3@3","sC.J|;'8^YzniNO]QtMp",">8.fF&_}cy:hGX#r1Cg7"])) (jP 23 (a8 (n75 [")iK${.H#1@i<\\Lm)8tIE","O\\i#wbIWj7II}*I=;IQr","G@gvWA*PBdQt<EVZUfak","OSis%.Ij.k#wsAmU.Vs_","<a}>Mr0ik*t(}QVx@CEj","V%R(v]rCjMOM@3E@W,T0","Q^x`hY2mpQko2''PJ]Jb","(&1^2$6I(TTL$|I8Xq?N","%O;beOIK.jVWjfarbEJ*","mz||^V|2nHY,/cwj^Ri9","q%kuBUUOb~@sJ%.VNZ&V","o%/V)nk8/~;We#[jAs{h","CcQU&R16,5A4{+'jlBE~","d#ekXjVQUs|pDQ%|"])) (a8 (n75 ["*EF\\Bcsxk[k_F+Vt#<H0","av@yPB6R1BcCR~}gb@6s","@<8V%42?BHQw./RWnF:~","'h0?:Q8c[wkXt/oR/SSu","_y/v31a/duQ?$NF;J<87","g9,W*_q(\\]%O=gH5tWTI","JZOU}nZ?NsZD}tFV1=Dt","hzD_lmhuw0`T@Z)EC`r.","N%uJL%b$Y`Ssq|QGu/*u","rR4qO(*M5Uf&9Ac)4,f0","yhD?s>nJNc&/RA<p7IYw","iGjRMEfF6oe0jdx]F$`i","%/o^s^q?Z)A6ZZkK`*eL","6,K?fB=B/[=Y4oC>Z8]W","hqn]^S8g9#2Ba0V4GIa?","glkp9e+lc/_T\\x[sOQ_M","&U6nu+Vw#WVUE8b~x1:D","bl|7QVAQJma8v4lc4k$D",",yV$B]Cn,'Qx9Nlo=<K?","7ZAx8WvR0#%F~jW\\k,Ot",",8+#%_}R&~qO*eKLuMJc","`4*8,Y{$;./(9[w3D8(4","tGIP<`6qE$\\P6CGP+))c","%b/XMBY,df7QCw{c<:]s","VMjxRYIfP4~E[mQFuG&r","tVX7am*,VV%na3e&bTY8","tk^4)yDmHjb&A$<kkG3m","2A7{]ksSj6J_W#|YLREy","\\,Ew+Tm[2;2b|kt]:d3k","=&&POQ>s_/(*M`d]5m1I","q5KI17zi;5l%Or,{c@XH","FM'?|%E|`AE^O&&oTk;K","awAS\\h)4`Nw8McRgW~|.","7aP?1>,?EVzP|Wh{KpL2",";Ov]v8#1eh++0Y8v)P(s","QXH&({yp@1;^nMYxhoO#","yJoIU~C/2aUKnxKgaxAw","luY(A#obh_w%g7ewwY{%","chqgTu(b'u9%1769ra2l","GaNX&f$|=Lq>>|uHwzPL","vdj>G2h%CGjO@7R`"]))))) (jP 21 (jP 62 (jP 41 (a8 (n75 ["*E${Kd=qKE0p3*$~GJ61",">Qs?JfH9dyZLF};e,h)X","`s`O6o5n$8r#/utaS8`K","KNbt(dHt|If1xMeX`9@O","\\[j|Lh:~yR^}s_TKp^p?","d6BQ5x%;@^DNprt%EPzK","$:29U('Pp+JXV5So7KBs","D{,4%(^wsh_N/Q{;/,sb","5Y4o[.^#z%=6zB/&1o^]","v1dwrJEwp?._]:*^5ZcQ","/6vY@`Fej'`5Qyf'l[mn","'df262sUkJ*x1ZRIbqP1","A'6*h>e<}=/yX#8m>^#=","=5\\i':(k_7u<F&efj5BE","Qjm4%}}7<1id:\\k{6Wk+","ErfYUAX)pI?]GrQ0|V6i","KEpKrIk#%NYl8lU&n*)@","<(if#XdJJ+u$i('#.7~*","k&;w|t~\\sgXFhR[/X9],","RpO]&$L>WH:M~kvtISA&","3$m9B0WEwu,T/*hdZ#AT","vzDW=_U'}g,,l1jV(Eg,","]4OLFx<;i=6o)\\o?ffO1","<Vv23GFM/q'%eZd09AH#","R`x90KCk]S.q.+3R,RDZ","Wdz+AL):A`0xzEN#A;.S",":a<&cD5;>V6pU]c@+\\rc","(cWvRGNbf3IZc+M<[wAt","F,?4Jdk>)~cbhq*?bKK>","+v?y)`W7$FC(tu\\+j5v0"])) (jP 36 (jP 45 v0Z (jP 45 v0Y (jP 42 (jP 14 v1g v1h) (jP 63 (jP 37 (a8 (n75 ["&L2e:)S.oGwy$Gt[Id.","Cxu0tz1P%\\B&`4'P);j","XktpSu<DOX]'m^rAdN(","@9GwDB<`[Vx5c(zbs]$","Y<kUpP/leVe<OKG1uUd","Uz5$^EuR7<UY$J21:E:","h%J)LX}x[x=)::=#J,u","OYjV|6n[pQ%:,yA%3L\\","mS8.X@59P82rRpisa^[","#dO{%IUDxuUp9/HTduJ","(M*QIkx(CXdT)&/k;*r","hzfOS)K880><[dh4M},","Fn0cP=L}m'{syZo$Jz.","h*}i`Ff;lTzY4O"])) (a8 (n75 ["{;(7NfLSvj2Fs.(8X+'v","_2/6mnQN+*3cV4E<D5;C","H*UKN|j`E|qMJ+Q^Up8O","dmJ({+l<f)%cZCoj;b9r","y/U*@con*{el{}8~E1+v","#5~/RbmgFDI\\W3Z4i~5T","w|BJ.fmT/HM`M$4t`TB1","7zjrhK|X]CTsX?oDA?:;","S{=EY?hE90Z'QO}h6I4]","2@uQ]X\\MOG\\F[9a6nt*l","^St/>F3XPdysC&hL8f{L","'$b[{[>?y.@k_i`&O$HI","<cGfuev)LQ"]))) v1l)))) (jP 56 (jP 63 (jP 66 (a8 (n75 ["$2|Ump?iZS9`x3ADtdS=","Yjia<~,e@7$v=JEF]0.=","61b#ks9T<.hr=7I#{wUe","F)^,NBC~_tR8q/:FC@v%","\\9K/Fad,[]&|'K2n8I_<","H]bb0zZ<cbj9e18X(h@Z",":*GiTR\\Wqzkf1%pfe&T#","b'a5Doq@9?nP?#',Xl+U","i%vz:5{S*DeH;)Zs(J1:","uUWt>={iPtm{>0{)k[xF","(I{C)z+bj+,2si9"])) (a8 (n75 ["Wh.pE`(a<`_.h)U_7Pvm",".\\rbxvAqlGhw;1=vUYYn","2P8w~OUt_B]$EIof^58F","]Nm/+@}z}K}uk0,Hh5x%","1+|#aBd0)H0^M83i#NdN","Y[5w0xB4?y*(jtLQF=nq","~x$LQ0TwIV7J|/+z#n()","f{aS?D{:&+BGkoKk}Pwh","42<m?<wZiHbYf%fg4L[i","S9A~m;EqSR,0aHZ4$far","B3Zgu&LSJ=5D2Y.76*VD","{4xc>du{lcD;8i>5(2,?","wg;tI~E8?GP[JRRuS|$:","~Ib(S81a;NH=j'}^9v?E","(eGhU>mI/c}W>#SUTI*k","ipqG^?Bo58<gGJZc[g*}","^_wU,/{ErP[l)Bm}/y|T",";q+EYdil92lVlo^7fhZA","~9SH$Qn^)PE3'(eo;xn}","'MnEB0S:`#csd#HIy|u]","|Q{3t=ZSfd>.r;(~=#bX","}8M?DRjL;$`tl/a=+HvT","b3#FF8@*zWrs9@}u[WE9","wp)@6:PfRIk9JeI`q]j8","i@ndXlMekL"]))) (jP 14 (a8 (n75 ["FhV9.=k\\9^F*LiJsK*>a","x4~pe;xcc6Op6t8?Trz#","kS>G{<>x1w_clRsBVVAT","GMLC,lw^]TDr80[ycExn","V|XvR4f(Brt+\\m|kgr'H","bw+7Z\\EF6[PZ50{x`as(","/^S\\.[)~hNwb*jK*L)NH","XGBIp?DT)Pl}'>XvNHpQ","d((;l<^seCS4AWby;nSl","u.3KT}CHD&|;{v+u+bq_","4QPh|{}=+i,BabW2+Fp<","*ai/$_P~9~rW::]NPGXv","]1X2C1L@1qK*a}rIymgf","}o;m^v.pk|I`unMI6/CK","m%0b/..En0_3m(%9mBVs","g]r9E<,MbdTVj_+]3JuY","JexSyv,^A2b=r4lNL7y+","`RTn+?y1z\\*Z4H8cS*]b","|lhA.Q6a|y]%U)J_,"])) (a8 (n75 ["<m]RmWlB68N.l6Mps[NI","]e8[c{AD'zbveL2:53ZK","+Do:x%L?^Ae=p5fR'=~N","*n|NIz8]VZltaQ]r_u<4","K&Pp9/Wq9Gt_jN[Mm*h&","ZQHnDHTi8Co1`gwi?:Wv","]em:6<IypD*{%z_Z#4oh","0G}`c6D3bT#a;knGdf0u","fW'p=yt32*_kpq4v%AiB","`?]5|(5g(R0Bd^ZGJ)uj","<wl,$zSfzw:|F)N7303k","/OC}vZzN<$n5v>Rfl{AU","5[na$h3oFxUHeQ}Ab)o&","p7g?3n.JI[Fz/Y4F1CuJ","L5CqqG\\x|Dz/`4K\\}Ja?","%Jvw*gpP*OiBwH`l6;_U","1uGC{*M0=n(YDABGH<#t","z&+nGrYsc?W[Zog1&$l#","D%h3s_pIab;_\\0VZy@zf","lm(ce`|(HFfA2m1%ve6~","5g%>^p5d9<g;52yq?b?2","?kpRU#.wxn&^$cW'sp_U","|>J_Fb|BiMe:\\v`Y}7|M","#afZ$v$Cv%?krm3:ov/l","PG,Oh[&$lww5T27=PDTU","%Q&ypa$)Gy<e1~cCJX3m","Tm>Ne5i$>tLg`m]^':a.","t@9Z#[z06N>WmkU\\+s3Q","&VE.R;+<M:.z2{dHG8;,","|R=Lz*'eA>+h;Z]>h3pB","Z8YR3NCN|}kFbD*E0JOX","wt;ImI8T@}+^:loX{0r#","CY^''Tx5b;MYx)o?F)aL","p32n's#5e^nTQEO8L<yP","+K&c+>NDTPeZ^cj1bhPA","$,<b|Ey12`&K7F1OZ)d%","D'v{Y(xs36/E&b.>M9I2","?*W%Wscl*=g=OQ3ls|f6"])))) (jP 48 JSX (jP 48 (jP 42 (jP 14 (a8 (n75 ["ZF8paj{6t%$u.^>)MDrw","yReXi~jg[QmIROIGi3#`","A,KW7r'T=(]??{W{R_F8","Ei*Yc;.,Z84:t6njo4;B","A2mHZ^lC=q]K5MGHV<j7","YdF#pj#d~5dW:sc:o.r[","]Y5lrOcK2pQ4:}H)t=>#","zEEU7b)+0%OZ2{L\\WGB&","9f\\{5qNuI4r/3%eU?Lmr",",uE_~8w|*vi<owL{fV`P","]Nc)^`w#5^@cl}A45lIi","/`EhDzB6GcJc3MMp6{ra","oiiSC~Y)O:B.lB\\,)h<U","sy9XE=sLV~J.{nkwQ$]w","R=+dpKOR:[0k:i0vX>V:","vy7%I%Y8;57Wp<z5UE'o","VURpag4s%D;EAMM,R7.F","PrJvJ[%1y7c[3KsFS]@v","I/)EgK`OJFDM|k4+?neB","9R^&_Lamz{g@dSyM3wB=","sD+Z:V|#/HtX#I{`][`?",")?@y*A@Y#SS|X`3]6nF:","RJ8)IJUZ32kTj+|sLJV?","D8,CUSc5h@)h0b,EIGHo","w[O<^"])) (a8 (n75 ["$f&<RKqT8[s02SzJ&)3`","#:b]e4DD17nk7,f67?;\\","u>j=Wn|Z^#b`1E~[VHqd","[|S}L4:zl\\4?<g,8RNfE","d@RJ?uEXjIbMUQKw{KkA","'ii.ykBA7V.tYH/k,aY|","O8Er?\\17YK+MQkZ<Ucl8","^Q2`,.aAHdiJ<&cou|dA","HU/>{\\g2r(o,5lIrL,aB","BQXUUvM7mN';[=)|+&/d","Y}<klmHL;4kjy2j4=1C0","(Sp:i`s/bn:4TK&stER}","JAp_m7pMBU*~nbNdNLJ?","PrlDR9X)\\2&S_l^5]PF+","Cn/du)Z_OT;=4n6$/$FJ","Q|/<M=mn{nqW_4&%ZUK|","l5^qt]L[+8z@=z?1GtL1","4vz,N`E*C`)&I],tS&n.",".>lrqub)0S}I)H'=PTyb","jb6X27$:1?&Hzd[\\#f%h","}=G'4^k\\dZtW%6JBhB"]))) (a8 (n75 [":nSttljPl~$/ScJv","6_T+u=`rd7nK1wN;","WcISp<}2Z[=a3/X*",">8vvHQzVOi\\~r"]))) (a8 (n75 [":M7,=+=(njV7|~Le{FdG",";S;WzWKK);98Lz1>*:2q","<{AUZ4P<$z+bu('qMz'C",":f\\Xxq3Iz\\h.cr(KIJjF","3qU>=\\MO5DaG*$p@,8Se","Cz:@WJ8>3?e,R2O8dtn&","NqVr%P`$j@F}R1dV*.Rw","+C`.*:5x[9\\IkH%o}g?$","R5g{JuZXI`F@B:<;a0JE","LQ,\\D>?ig35>;&#cjWSZ","8MDHDxbi}xv1`q*tI\\6n","m%XJC_hCgv;P_K(Y~b62","\\twm*Ul6?)}v{&h_R4j<","4kf*Fgt)_}_fqmur6gd#","xgXim]71b,O?.=X6iXXn",",LP,Iv;xeK;|*:6d%b#H","\\XaIw'gsJLjbe}IG+OrE","o_X:*0kUh=7=#UlChtCr","fqPx%Ct14~G(l@='xO?V","%kauQHbb:]}AX|@t=<,'","pvvGGIg?UJ@V<V>gtcUN","[9KMFuSaZ/{GH~OKM$&$","]42jk/V}H@C)MBcng9fU","P4},)LSr{KR=CN66eCIN","d^~t5*QIsNAQ&d'[.IA@","H(D[>'sof_5ht@0MV/SS","3mvvf*+0|7_36WM%V1q&","_9c2MSFBRJ341kE0lx/$","/N,6`4c)HtrfPw,p%"]))))))) (jP 41 (a8 (n75 ["0jX|z'f&FnL`,qx9|yjN","HBybSieU23BKs('8Tuiv","6nywgER&\\|l2]7c?SZaw","CbK@&npxTGj>f]_Q*55@","[5x#a$:5^a%f{p~W8Xi+","&YbHAm`M'w807W}uWWf`","6~F5u/x,hDQRhd*^cU~(","5:\\Ob_)}4$7W8\\S<I>`\\","|/IJ6R5*5``G{2byHy[@","6KpI1\\%&MkN5GB^_/bfd","`Lxl%5GdGYt.l~5>fM3u","QEQQr|jP3^zCbR5vnny#","BzA&vK;=,u'3si<?p&M>","V_7}QO+u<TX]XpdHB~%N","e2F*Lf(|^9{GDBjhP<nN","7gNWeC3hj8Qs@Y.A5Ku=","GXZ/lJt`x%[$_tpt]fpM","$FnZ##UbUtlA5,u/0Bl~","v2<%Up9@aFPbhSd~Rv@g","H+/^;>Xcwl`r0~ep)gG}","w_*oZp12%Tk+zPXxQLz#","eh0/as,C=4|U56ulLd)A","K?H'S.i[~iMibe}<J+tl","WZ;VWzO%[Bq~F80\\u9tJ","im|>[DV*,}w;uR;XUK"])) (jP 36 (a8 (n75 ["$h_Vz0:E9+7$wVd|oHiV","oB5Cl2rB_HkP,_%9\\)vi","s50L_Z|jrePS9*I'+e|7",")32*s.<~Xdlf6Ag]u2GR","wb&l\\l&NWjKW~0(nfY1}","UXztwl5ZXtk/weX36Hhq","5BN~mF+SpeCs2%fG6tO+","a0upJT|h_.(^/MRZ%J<D","67OhnBs04ykItXKKUlQ)","GGQc)Rs=f5,/JZ0|H?$#","c%OTcjaUdsayb?FX_RNr","1`8`>0p;yQ;;0n{|tqVQ","_0PW}>?Q1/zef3,$_x`'","4n~@/EWkH$U+6[(1f8[;","}Y(%qqFvqwN{mI$UAa:z","M7%=qymkTVZeFLXROfO>","4[y*GF<7"])) (jP 56 (a8 (n75 ["/o]xO[o.#<,UT*^yStc0","@J(9.a&[kT.?$F'A)]h4","MzC`}Qr+<dZOP$@&V;yU",",$(0a6Sgh5ryqryB7FLB","aa9)fiH4k0@6acMRx_pe",">H]f/`[KX`.VL_>Wvc}<","cwyB0^MF<k@p5LAbjkFc",":fIOpWt={f2E's%k'|bP","Xg4e=r*Ih9P;c6vai$N=","3Ld=bkv$9O::6PB.7CT#","T#kretBB\\75ISpfN#c|Z",":*W+q;(W[nsQuX$*zkB|","?kj,5s'6^LnIJ:8U}r({","<tV~+|p>QF7LUq$RL8|S","d|xCn2URXQD_gNjl$QEU","G,X[ET0[U5Yv:jncw792","V6k$<}xAV0(FKWoe|@gj","rVSFR=N],7Nc9lg=62KI","mHc>K;w`s?yK`kbgW`u]","8OAc"])) (jP 48 JSX (jP 48 (jP 39 (a8 (n75 ["7NnX1FtL_xtra'R|8m","}Gm}#9J8E.'fI'0EVl","[)@)u9eMU14}xe=_2|","`d&UTu:RCvnaLJ`Pkt","4IvNQzdqvF*Sf{M7aA","El?LX1o?(`l@M#Sedl"])) (jP 39 JSZ (jP 39 (a8 (n75 ["*MVCdY4~[{%Vmpd<U~8/","UYX<`fo.I.&?5Zqx'=%5","i@'et*}?;:['Bhz:}JJ/","L;]pVqe3p;Dc(\\(1qBoQ","$yA'R0w:`Z\\[3O:LWP;9","@ucNbKSe~EBJ[K9OeY\\:","u,Iq6M1l7G{+_4`e\\<@d","Wy\\^Qezdf$JKh3N;p|~N",";uh5>@puI{h`:F*}=Kzn","(?qL0PB@59Tol.pxLQ}_","EjzXZ7HDx^c~=q=*m&:A","uD'y1&v,G$zH73@k6A91","kD<,lL{6w+=h&J6|j+w[","=|T0C^Lkszk[kI\\F@2?I","gv8^UbD^0y:{T+X;/<eq","$gBz48.{Un5&*SdD[2EB","*bz:gO36rf0i"])) (a8 (n75 ["$H6b'>K5GO}8(.|QGDWL","_cl;t;UXo5D_<f+o#?2s","+t]ep8>axGk]:z'*8[Gu","OGla#VNy&]3#o4Rxhg]K","K:8KF9rV48.9*fck</~C","X;9hHK#>SEd#ecdkiWYt","3a7CugY'?Hdt\\ykz'k'~","c,n~7D;{rsRP9Zv~CQ~\\","/V>Nv0G}O`oStHm<alL1","Mp#'REY,_*S_*89OD#c)","+M\\7[;B,G+SK`e$gOPRU",":JSz.,jhh;,xs&}Glmp{","W.hT$3*D;m'CH8e3e;l8","F6z`U1\\I2$DA}ck}?U:i",")~zQp^@J%}U`6\\xg?Kz2","/EzYPNX,lBNxBnl+&MhC","ye)BAmJoN&$.jczoHf()","otf.r(h}F5)vna@=1~qF","(|%+qO,/u`HL&JoL$|~p",":u=joq&zBvAD8a+O\\V8N","/#>qN*yM:(}wz5aM#V<D","y'3(bgT*`]s/$'$1Vtfb",";E[4FWdqhRjHk@A'1JH7","Iq:u&`SXiVqg(aE6S|\\*","CuS,kTP<z(0.Z(#fUU'T",".K;oG/kEFfD}{s5JSlSQ","eFW?Nvut@n8e8m~Z%YP.","c4|ni4z%1Ci,f}|V%k]@","';[I}K?*|9Vy]J(7rfoy","r;4^td<:fF22e;~&8u|V","j{LZ1y<i35aWvIe*>ujD","e$),&fF0aYvDdYM\\y;(A","sg{/&)AI*8\\}:0dAFwx?","w<,Pk`*bWM]8(~}_o\\k?","mQ:4^lemR:v[1$GR)\\Un","D)eF}Q=ju%Mfti1"]))))) (a8 (n75 [";.a@r>wm'z6n0zM_ZobR","tRm}AXssOnkyn57FX#S[","*o]+D1H5}8IHI){zZI#)","A~`u.}4aj]aM=UOH^6me","\\z'eixY*[9hHdnj}WqNi","[(ko]c1_~KviT$m_'F#H","z<=Sz0SX+GPW8si)iX^o","x\\YvY.H|SXQ`$XBa]T:6","u[.s>_?j5Xd9jKK<6PE,","S@J:/9`rf2}@ayvhgWp%","XuW$eg6i8Kx7SR,Wg5zB","<J3A#wuM#In78Im~nQ8.","PGSh/lSp'{nBTnLY%b4>",".Yx2t21D4j+7voE8ibL0","ZB'DxSci]lMJDU.I9nuk","<GE9*sDP,{[oz>=kc^_P","1:WSm80tw3j*fhi#~zZK","ZpB@@Hor^nYTq8S7X)hV","$N%/'ABS=MVhthtdJT~w","c}vjb\\Xjo7z\\?&~~z&Vg","iwdq\\~]&ldX%s9wDUu<`","of'5FZvt6rMl*riJy/s]","|Z?+$mP^op_DkE}1$WKh","xj:5>y<SxtIS'S{LCx.5","e}b{Fkp,]Ay_Dq_a2B{(","u<`wZ{5^=u[lOP*G<&h<","<pDVxR2_Ujad9nm1Jy/v","cG^6bze@%)81>k4Mj(hZ","%5~qU81X5f]4WCm#RVtV",";TrYP}X=J2"])))))))) (jP 56 (jP 63 (a8 (n75 ["$,e=rwO57&MF\\0kG)BPj","/XTF+m~0}s:zjb>h%32%","HZ4RQ#_/#;;vI[I\\zX&D","Wb]D8NK%G_*m=xecO|si","~9q^|hk=zaJX|x)Pw_QM","+qZfXch8i'$)XuDg>0cy","JQ\\po,A^H?y,pPe6l`3s","H*~q|X)PJ'L|YHafgPRS","8[gE(r&6~Zrdxs~?__)U","6*O>MWFYhXw['%:X+o{{","Xt#6bS0I`@]H)Na^:Btt","##[R0`=NKN<ny|fqedI:","mjshyN%@\\.]V]8gUB@]U","5=.z'@eye_`)\\^B$[:QZ","iSl6JjJy}z$wwQW)|\\p0","A2li388t.B.c3D6HdS_F","g/+kp,qSXscO*&3dGYCh","Pok$lDYv0Gbvj6cU^s6T",")]|./}yhXq4X_z5[85p(","p.cMIL#1Dyx5etVS'wcH","CU=xQ|776P1[M`J21Dha","(ReCU_q,#ID$e4<DvXZd","%E\\*n|$._zzr,R#Zg@_=","[]Xsn}7?6~;c7pY)%MXA","s/N4Ee_Lpsq8,L`:27]/","]m^dQgCx*gATn@_#p@wl","7mK1`wz*Gs\\1#.l@Wkl'","1CSXev/pa91EW$xuKg_&","jsYH~6.lVK@5Xe$t,So>","SYA+G@<X=oSY(d%Q$/xX","CUAQP%Pa8,o|16wNKcq9","D0QJ19*M'1z=Th4dmkXL","gS7o{zoj<JM{b1+[BOML","?Cl@@25m/;]vd1W?s_A]",",.8zvKbntmo4U9<#1QOR","b2{'div~Pk5@cWSE)be0","'*IkUtyQc/K3m~$Yq&ge","H+pIx=/NgzY3\\,rGgit0","KL[{M}K+qP4jC`#|GLE0","a/cpmZ|Z[9(|~hf*SB[m","EqeJ9jkm{*G~U9eQMM<0","7>CV&~Z9#@pDCm&MTEFG","6A?=Zi@ihN3fY+NT\\3W%","4KV)jAZ69sPra9+wveeY","\\Ekneane|'un$*~]v{S^","OurXjOfjTM@>[h#n2JuI","#q<Jx)Mjci=.&F(|V*b'","3]4+0?#m#b+`hj\\qM%(F","oP[`Z=;YiwM{13t5KIfP","gTpP|utguI\\/{+dD/1m3","zE5:J9vH|9a]k~j?:`,/","t1D\\2e_X:T~<mlE`ENn3","8`yxKWX$zO,{5k$[,WRY","4)G`h\\?<{Unk.D4%<0Iv","W<Cu}b&F^(T>(Uz~NMc<","&OH5@LxiNq`o|>FPQ;{V","G6<g%%]C8Ued)4tQg~9j","N/o{mECHVvmhrwaG>M_=","r;Exw0H_r>phc9z+pB*q","0>0;Epy'~EUXa&;=\\ls]","(hCoh>0.m&ZaUM+TJHf@","\\M}bGUs>\\d+NMUk;H(Zr","aQk(x<UrcAdeieiApeKB","JqfW{UR)BIkn7,x*]KUt","}.u=;YRmV(P68YCm$)v(","{Mz>vR].pE_DxqkUIx[e","lS4Cj',/Z1Cs&ARX=INo",";8qW|o534nMlgM&{2}(V","hf4e>)80=`?,:nei)g?c","x9Q|o"])) (jP 14 (a8 (n75 ["%2>j#cL.j8e<$jR;b3Vw","^Y<^DXt2A(7SXXpNhV$d","5)(Y0>P~jtUrUHwxt.a*","AB<$x(N``s$#yj=w5k3Q","H15,^Df4Q5Ere53[^?#Z","`T3#WF}ZZHd4W*K^%K%>","Sv9,d[=<Qg]#j&M9~$Jt","Zl+3%5f8?Gq&bn3p#wKB","Ky02U=(;VE4fli&%BZJk","uGE|iH@F@iL3z#Qfc9?0",";=H8sVU>`Gc#j9`yyika","QUpYkB/4NatPsMhaujmr","Dz%@I7?}2KM\\qj0%<Nl9","0\\*&B+a}SAbw,Segv4Bb","3%Nd<Hs_>^90=~XVU>=3","#63l1/k,D=Hy$}V&YkR_","{]P^tN`~{L^od5LT9RPp","KWl?VooupZg=;Sh`xv)6","8c@nJ;ZhnDFQ)hV*K[w6","uh?'[#U0p2;9+?4o>L+y","hw8>&x{g5<JbvaLh<t4f","XB#&TW(]Y,0\\8Vq17C?e","]x=z[4{./cJ<;S+32|%(","d}#=@38`Z~g?/2Io7:^V","jCvGEes9aGB&/cPe~a$;","tZ@Gh31k1z.+\\'wrlZWf","5<ZaUm3#RhT9GxqTnL.\\","oHe=}dWJW?jn{8$_N^a|",".:Lv/x_}gHcT1;?3}h\\g","rK.|1wY#w2^pb%TC4v4;","Njng{NSQ&tph[if%OuYe","cuR^d^6Z8%46c2fM_|Y|","$wWuY)sQ3oB]@z&w&kHg","_#X3(v2@O_>WPGN<z#6@","l?_rBD&j\\DL8@=_'17I)","vzQR}i>x}X4AQ&B35*/h","$9%8(B(\\*Hbd>O^Jy`R[","F^&60kqo#3uf3tq8w/}E","HMgPvUI}$9[d8zSfiIA*","?N8uML+vVt/AgnATTmht","#OS*=Rr3H/DBEY3S_~D|","wmh(_UVlU/'DusTi`)a#","m/\\J=C6]_ew"])) (a8 (n75 ["&n#G^kqJoWZYe6HY&{*&","3N6y3EhH6T`L$W0ekoVX",")?N_<Q<K7<.yU(%s~zV/","N^'Xv$cPv.LFwY^;I]Bc","'Laz<,i?^xm\\eSy3gGo;","625G)7blFbh6~KwC*n{i","$iFn$?imrrc|T[}eIx%R","dle4K0GRyF<D=YVb<r3/","Q7^~sW]qPa2Q2\\LwT.bI",">n]0#.?X%~PHkLh{qgd;","y+PO59,)W#E_:~;bz)is","2g|m^0xE3~I'YEvX;6}Z","FqI#eT{u|pj7+>9#J1[>","|Jy7U+@7h:}iayXRO70o","oGP\\@n4:B74l$}>\\BKm>","C3ZkGVDY#2X;TIo(Sl?h","|GmG0YQweI/Mu9tu+XZr","@5J:;Mx6]^5[l4ViQ@#I","~^.#mm^t:/t*d$;8JQ8T","^%s80/GUd<0yYbNGlZ)x","K+vq,vM9.;llhx%M,moE","rO?&M*L/J4Y2PBSP_T@C","617qYwl|B;I^ij_~\\`/e","q^7W[e(}sO5,.Yp|{?xF","wKJ'V|{JMKuYmw`AeJ+I","T`|V(kW%Z8nRid4@]K:y","(?i9{1Dx7<[mcU^y5U`h","c5es;mWNTOhT\\116y[<e","YELqIyc}'B<0vj\\^#}vI",".L"])))) (jP 62 (jP 42 (jP 14 (jP 57 (jP 41 (a8 (n75 ["0E47ZWgwiog5bf%Du:_^","RQ>'%'V)8D%(|HvCk,9g","lA[YwlG7Y^V3G:&V^g#C","/YgG57QX66tius1Tm#ew","C('*P3*THkjg)f?LBqtX","@rqeI'7PeM_zu.c65W\\)","NiFLW,V.TB2{}%NWKg9a","=3K^mFwC6liC^F}yRAWf","AZRV#75R:MAQwt$jEb/i","iAdQ3(VxT.h/i|D|_@tE","o~+DRZ*4(V4^5e\\\\XL08","~[r9T&^z+Fy7&BUcYO%/","olKSqO\\'V'xIOW\\<N;E/","E]|#x#G^T>hj#i6MQxGr","}MjI0h>.q~cJq>nOj2<k","`9}.|P_Mb5}NBkk|1%]X","lp]K6;..Qi<U?ni/(ZDa","|\\M.yiAiv`*X`4j&b~[H","U+Oqb1Zmdm;E~qPV$k{2",";;y0>K<LJfl_{+lv7xE]","ak^$51z,C9A2}Cs(;i5}","9R*V+Iuct@;h/qbz{|D}","diU]v*UFD'xJBk]7jw99","_5*MBH[Y}n{Gx_mj6O^5","(pZ^'n{=[H.jtuC:R>W(","fPkwiDkltQ}Q2AYg6.~~"])) (a8 (n75 ["$c/;*{Cp3`m?b{%TrBIU","]t(q#u^*j@uLvx>ui4.8","lh:P,HMsC:N#Q1%y09#+","N$B`\\&.iUvn$)\\_|f{2K","gG5c)[h9=Tm|nb?g+2'G","O)J,K\\&r((aD[L^%*TbB","[?IX;r/zlVDs1Z4/,5%5","f|9H*3%H_4eOL+t~n4Ca","+mf)tzm~RLILw6w&O+vq","WrP.\\Qu@I.T6X6geBZ\\|","Nr_Rs)NcG$+O2@ljWr_S","kl,/pW8=b?BxL#*L/Eiv","ktM$|veA,7Zobjzh;Ox,","#O6M;TI1+TR?fT/d[`?4","=I(~vqrBa|e%)Z6)|mqX","NxVE(u3$/1BQn\\S5vr%C","_dGgr0>?)uF_|Ok0,W%5","_~f(yS]9E@A*$T_RP{,a","),>4&.zF0S=RW0&9\\y/H","=X1B~i[fOQaV@0mJcH5:","YxmKJSnOdN(,12mTx0|*","HK9>$JZe;,1>o7sS6L@_","}zgd@TmnIPD:$(KKVn_@","sP.Ak@%]D3Q4@Rx6XQw`","r6%xVxiuc$[fG:~Y/\\h;","4_p1;T[K}$RP/qP_F:48","A&6#yCBxj$V<:Vz[Qqjf","SW#z:gG+)hH=2^A_e~0X","=BK$ryD}l$ak`;%+R*'J","N[oHFuzHcxDT<K$t9@l]","L^rVqCm]?i]3{~#m|Ej?","0&=t/x@UgwQ~Z&~3~vp"]))) (jP 48 (wNL 0x1025f9ee5d63dce1ac5880f81bc0ac4a80c83a943b9c9fee706e05637cd16e75bdc) (jP 48 (jD 1607187 (n75 ["OK4VHH$9t:@;.o3Rb","%#\\=i_?Vir/q/MZZ%","[oG55k>lO(;ak3.f"])) (wNL 0x204bf3dcbac7b9c358b101f03781589501907a03b9c9fee706e05637cd16e75bdc)))) (jP 66 (a8 (n75 ["q3K5nH_Jcip9M,^Uq",".MTPH+vq*mu>yf7^1","sCA}/FXD_nEz16Y"])) (a8 (n75 ["*cN<gDNo[E{5BCf~j>gE","]qR,IX+Ub#+ZWMEitweW","WPc'Bb/@#2f2UxjDyGUE","~`=V1ebiJ]qqv4p}EAb%","S,fq0ly,Wr]}Z,oc:D4T","DX8#DB?B'WcJq,8vv<R~","YAdli8*skvR`i$T_Rx@.","q$6?&@uA}OR?m=lHJsP7","/&MazCqsd|,Xii[:;jgc","|ZGMn/y{\\'b*nRnAdeNt","ofq`L8My7;=&J<O7JJjv","H_X25Lv,?r?csI$mJ'~f","r]@3?<8e6X[yKvDC+%Td","}rV<@vu+}|?7W|q'kCAI","hh+]4nU>,9z4[8WT(rAF","r5)|x7#jq3`|<Wj`Jq\\)","JzrmKV$6u)`^GpNWN9jJ","_Q,||hiBpo0r,du%1bC}","/r:[\\tmY@hPa%R?#9H@1","Dzg(D)vPpw2$,tjH3B*U","k*dV4y'D)~1Ji<h?))>[","V:.Kf7`>Njr~`g7Hioq4","9d=:3{wIFy'l%VB:o+1N","hN(^:sEqVX{tM}Ssq^$X","jL8%Acc:b)i93yS;gkzM","~s``u}|83V)YT+W{En5c","0w}3~vNZ#7/k1~K(V^^B","|XX*^'&*;>[bdi<&HDdg","Yq\\BIyj1|g${bS}Nh.{6","[%*\\^\\S_M84:@S]zaCoF","K'rT,87zu0Ii>h6e^)C>","kj:sV`3&`:|WVoR;9t%H","+z;Tp8A[1\\CWIZHl=Y%S","IyS#Jyj`'^Wu9ffxz^t:","$$I<>G:yS6#FXT&I}RUk","X9A;KL3,_ax9D2K2`>~h","yU,Xm':#&oemG[^RnK0.","cwUy5kudvt8+Oo2)/6(F","kSg<Y``,fivk5xKL`>&K","`qg~;#{ye._mC3C+E)\\^","V(t/c/l|yX>zPQ:Vx<uw","4_y*32t.w`&8~5>MhQSk","Fk@~bq3*W>>Bj9>D5]|f","I7VUcRPG_\\%r,E3R5i+S","[.P6>4=F[sMp:myCKT9_","Z?Xf#1,}_;pM&umV5\\|i","6)lL[jksGAYi,]Vu7CDL","]`Ixphm:E3c;6#Fct#~L","Yaq\\hbC}ca]Y>Q7@RyER","d<,J.$n(v4fw9VyNZ^(4","d*gfkM&ciG<Zp5sI`3pH","aEVG7A(fJ*Qf)oz2N%PX","sIv>.v,S'7a{CGZmg&o0","UfBO/@)3e4Hi<0aC@&H|","?K3Fo+Y_pmkX#U*)w~D^","bJS(mT+}?Oa%({sMU$}@","Y[$:99`Jb%gugv/nE_&7","t?$f5l.L(8<LaAe]DR,~","&:@H#S6cp=F>|II1N\\+u","kPfSr?}BG^)@o1xR7x^u","yOWyO/1.$Z38(&qS@+Qk","X}geUz0PYb?.%r`KaF4a","Dw*lK+r5Dl;kCwz?a$;0","YxDt&+)W]t2N:b=VZy>|","p*+;SMlEV|:4z=Dj5%n1","I(&FSt*^3'+6PsuoNfZG","t;mo<KOrQH;*X#Ar9M;9","eBW((o|`}s)JO9bWRUs.","^*DwG(jM:j)TTP4$KBlH","V}T]#MwTm_Q^AaO/?$5>","1?.PDK`}7qwV?rDUW"])))) (a8 (n75 ["$LnL(3Y33gv(y+wMnZu_","UYW9G[,:JKQBBIWU&q'>","'HiOOe^k^G[fpx7J8OM7","[_NH)iiqk/1GVE@y%5_]","BR=}A)mo0]:?'/RmjD#^","l6sR5_B.5.uE[1fEsQOt","2j<EkxO9oUW`Ww]LXN6u","e^:cH%f}EZ0J0.voaiOi","&#yD6@2_:8RchCpuDA}R","yb0BPY[XBM2/8YFvgDv|","1~Ev[hkT7gTAcrHoad,|","23~vnG3;cxBr(rv<rhnW","+mNaRdzu.=f#^}=zs05,",",j$PuP=Yp;gCye#F7%'k","y>~X9Z)&4(:KZ7'KCZ>o","f~Dj*X.X}OS;uV>$e)*N","P}8ZCXJDp/US@#}5L7u+","/z}j#OzdrT5o^O@L]GwL","&L^]8:tkZ,$OSwz/$w>T","AtLX4:s|K7@YZ>)9esEz","},k(<GU]B}EFQ~J[1>,f","}yi+.w8YnE+tH=3UK>7Z","RY,"]))) (jP 49 (wAk 0x2f9d810c30429c01d87606826088520d8e1fd19945e6fd5) (jP 29 (wAo 0xc0bf9940cb0e0db8a91ee0282c80861789b06bce1fd8d8a7398ea75) v1e))))))
  ⟨⟨⟨⟨⟨⟨a7,d7⟩,⟨J,E⟩⟩,⟨⟨d8,d3⟩,⟨V,w⟩⟩⟩,⟨⟨⟨e0,j⟩,⟨y,a9⟩⟩,⟨⟨d9,p⟩,⟨a5,⟨d0,r⟩⟩⟩⟩⟩,⟨⟨⟨⟨d4,C⟩,⟨d5,G⟩⟩,⟨⟨W,f⟩,⟨aj,L⟩⟩⟩,⟨⟨⟨B,c2⟩,⟨e1,d2⟩⟩,⟨⟨a2,h⟩,⟨b1,⟨u,d1⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Q,t⟩,⟨c4,c5⟩⟩,⟨⟨ak,ubc⟩,⟨umO,ap⟩⟩⟩,⟨⟨⟨aq,ao⟩,⟨aw,ucp⟩⟩,⟨⟨av,ubn⟩,⟨ufx,⟨ukV,ucO⟩⟩⟩⟩⟩,⟨⟨⟨⟨uhH,uAHF⟩,⟨ucf,ai⟩⟩,⟨⟨aA,uch⟩,⟨udU,⟨ueV,am⟩⟩⟩⟩,⟨⟨⟨ueu,al⟩,⟨ugG,uAHH⟩⟩,⟨⟨plusintI,uce⟩,⟨udd,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem Kck (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .eb k l s a d o i b yy P R H T v):
 0<=14*k-9*l+12*s+10*a+8*d-11*o+24*(a%2)+24*i-12*b+12*H+12*v:=by
 have ak:=row_g r pr
 simp only[grade] at ak
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have al:=r.data.second_source
 have am:=r.data.denominator
 have r18:=r.data.second_factor
 have ap:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have aj:=r.par
 have r31:=r.s0
 have ai:=r.ke
 have r33:=r.boost
 have av:=r.h0
 have r35:=r.hc
 have aw:=r.tp
 have ao:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aq,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine ab (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-av;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-al r18;omega
 ·clear*-al r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-am;omega
 ·clear*-red;omega
 ·clear*-aq;omega
 ·clear*-aw;omega
 ·clear*-ao;omega
 ·clear*-r24;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 ap r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-tz;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ak;omega
 ·clear*-r26 ai r0 r11;omega
 ·clear*-r26;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-ey;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r23 r6;omega
 ·clear*-r33 r3 r0 r11;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-ai aj r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ai;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
