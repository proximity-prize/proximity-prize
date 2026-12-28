import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionEb64
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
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
private def bKA:=tree85 jP (fun i=>[Jkr,JlQ,Ju1,yeC,vgU,yeD,vgY,yeE,vha,yeF,yeG,vhn,vho,vhv,yeH,vhf,yeI,yeJ,vhx,vhy,vhz,vhA,yeK,yeL,vhC,vhD,vhF,vhG,vhI,JpH,vhJ,vhK,vhL,vhO,vhR,vhS,vhT,vhW,vi1,vi2,vi3,Ju2,Ju3,yeM,vi4,vi6,vi5,vi7,vi9,viy,viz,vj0,vj1,vj4,vj5,vj6,vj7,vj8,vj9,yeN,yeO,yeP,vja,vjb,JpC,vjc].getD i Jkr) (fun i=>[(wEA),(wP8),(wUQ),((fun t=>jD (t%268435456) (t >>> 28))),(wAr),(wAn),(wJ4),(wH2),(wAx),(wSC),(wCE),(wKy),(wM),(wBn),(wHx),(wCV),(wGm),(wC8),(wCc),(wD0),(wGf),(wKa),(wFp),(wKV),(wA6),(wGi),(wL8),(wT2),(wC9),(wF5),(wSR),(wHI),(wCP),(wYM),(wCX),(wKT),(wRA),(wSM),(wJR),(wAZ),(wOc),(wRB),(wXR),(wLA),(wEZ),(wSL),(wE0),(wKP),(wBr),(wTu),(wPz),(wIo),(wPR),(wAO),(wJN),(wIn),(wGM),(wVS),(wQ3),(wPv),(wPQ),(wCd),(wJD),(wIT),(wAM),(wX),(wYP),(wDQ),(wLC),(wBU),(wAm),(wH6),(wAp),(wBW),(wA),(wQ5),(wTd),(wGJ),(wVb),(wNg),(wT),(wAW),(wAG),(wCy),(wDK),(wIw),(wBM),(wJV),(wCQ),(wJT),(wCC),(wA2),(wYO),(wSD),(wGz),(wG1),(wIv),(wFd),(wAS),(wCp),(wal),(wA1),(wV),(wNm),(wSN),(wPu),(wVY),(wL5),(wT0),(wMA),(wA8),(wDw),(wCb),(wHD),(wIL),(wB8),(wHJ),(wW8),(wDz),(wMB),(wNl),(wJx),(wa7),(wS),(wHk),(wF6),(wXt),(wQq),(wBk),(wAE),(wFb),(wBK),(wQ6)].getD i (wEA)) (wEA) 7 7 8
set_option maxHeartbeats 140000000 in
private theorem a7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (W:0<=1-i-H)
 (d9:0<= -H+e)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (f3:0<=y)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (al:0<=d+P)
 (c5:xnX i R g P a o m y)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:x8G g a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (a8:x7X a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (c4:x8R xr yr)
 (a2:x91 uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (h1:0<=rB)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (f4:xvI uu rB)
 (e1:x8v d)
 (f1:0<= -2-k+l-2*d+o\/0<=k-l+2*d-o)
 (r9:bZk d g₁ P)
 (g5:J5X k o i T)
 (g8:xK6 k o i R)
 (m4:bZ1 a o T g₁ rB)
 (j6:J5O k a g₁ rB)
 (am:xbI k l s a d o z i b P R v yy)
 (ai:bZt k l s a d o z i b P R v yy)
 (ubc:bZC a e i m k z)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (ao:xbs k i m)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucd:bZZ d)
 (ucA:bZn s)
 (udO:xcg a z)
 (ueu:xgw R g₁)
 (uxC:0<=(-2)-(-1*xr-1*uu+2*P)\/0<=(-1*xr-1*uu+2*P)-(0))
 (uAHI:0<=(0)-(-1*xr+2*P+rB)\/0<=(-1*xr+2*P+rB)-(2))
 (uAHK:0<=(4)-(k-2*P)\/0<=(k-2*P)-(6))
 (plusintB:xcX b)
 (plusintH:xcX H)
 (aj:0<=17*k-3*l-19*s+4*a+7*d+o-4*z+60*i-8*b+8*yy+P-R+4*v)
 (ab:0<=74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v)
 (ak:0<= -e\/0<=i-1\/0<= -a\/0<=a-2\/0<= -y\/0<=1-o\/0<=o-3\/0<=2-m)
 (ubb:0<=1-a\/0<=a-3\/0<= -z):
 0<=161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   ysE
  (jP 59 (jP 29 (wEA 0x2511061c51cbfee9d) (jP 35 (wP8 0x39b8a020e47f5fe51d) (jP 62 (jP 60 (wUQ 0x3014f91bd399d108bcc8e2722d8c02fc811f) (jP 33 Jkr (jP 33 JlQ (jP 56 Ju1 (jP 46 (jP 25 (jD 1885333 (n75 ["',?B'FDsBgc@14/s","RxYe)YM0;.Rw0^#L","ct6HI*#Ceh}Nl%z~","(,(_,Ccm#4$GE"])) (jP 47 (wAr (n75 ["$h~$[e6=d:\\<uC#qg]{x","3o(Zf_}U7Iii2CKNaXkR","7?ogB$R8l>Go3_`&_?"])) (wAr (n75 ["7~so7SkN26I9UF9+MEg","H,Fo+B:W_?NpuJ'x{AC","b_>8p`E:Y>v80O9=V=@"])))) (jP 45 (bKA (n75 ["+'#Iq^r^,Z4VZa/LQ^;","D;KteXx?I[zfJHJ'IYB","+lp;U>{nLmMx;%%bb2d","%q&=Nv4{Eobn?^),iam","fCT(hl[AiBgK2_}{:6L","zcKu,_abamupI3:EY[I","@/1ihouAMX&|Q_v"])) (jP 25 (bKA (n75 ["StP%V2C4/KM;q=B}pE@N","P^be;Ywj|qFdkcUm'K(f","wsK^guX=2}dS^uY>0dd7","NzTmGa(ep5Rq$lUd{y|y","m>7Eq\\mZ8LiQu%vUk6@:","`Kawj7V&2ovIF[GD;B*d","JA5n\\Bfb@CoY=c)ZrN~&","s8mfV=*foM45EJ%ksHo,","*<<R9AuW:)OyUCFY&rIr",")myEb>)N`}jp^,/@%zok","lymG()Nv,V(MW62WNnH,","6OiT'kmcEwhdbF?PdxW)","DfW=NZiHr1cEqL7i/F0~","Czb@|=1FfZ}.PkjT*6W7","M85ve|2jN*=a`(|C1L@E","+9(&aYK/P_6sh'rbQCYh",",,g>^1+v\\?O'daq;Mk#P","[FfBHpyS_4Y.[YmNskG5","~,or:`)6#^>ic09aL@B5","9\\gcWGW@JGi}qOJ_iiik","bbP@`*yk%gmv5)ow^E#T","`I'g\\Gpqsl7fyN@tJI>y","T^we=ExY1'nqOP=MNf[o","QH_?8=N44DzJ3l3bB<)3","~uVPM@(SLp3S$:z5I)6g","RG|k4mPHpf[N9C5k867S","C9R*nc6G=JEpbWl)ppsV","NxTe1M/P|}YA]v3>2Q{Y","Nr%OmZj_t<^mhm]C2^{l","$I*n^#nOI`pVeCixIe1n","xU2/MSg/5#de@T\\yOLsx","oPr(#Z/j}R075yD_0Wo2","~jEtbK'NoW\\ROqUsMxIy","RaO47J1zskId,x^W^Q$W","?cpSZgS#,Vx89GWSelj6","yZ&c(hlS5ghL16jx+F:p","Q&\\)LY[Up<8MCy,aY%:M","l\\[V@/xfnY4DX3W0R*Pt",">g4sd$$#+,u*je:P8Ic+","]/9cU#?o+B4HR]N(6pwj","p{qy;Ksg#qu?[YdyKr8o","I:?/5Xt?t3(8SBP`+H;%","sv+W4@_OyUdqpCLN@\\="])) (bKA (n75 ["$?h;:/xa93wvuk*Okpft","RmhEA:10~P1A0K\\Llqz7","Sz_[k45hx?2E3<[f#b3n","h%0Y+:f~Pj<eU^@=6.Qy","A%LAlm=K{R{>/i4<}xN=","Is+F*]Xd59kZK6N]?/:V","+EC3=RTGq)y1/XrM{K9l","Ptg2C4#;l^gTU|FIh$`p","'xm#/30~|i7vD[k>|br:","GBO)3y}QsKdnatlywyTP","[0Yirz#QES~4Si'6r=f*","Av]aj'c/}a;jADTL.o&d","SUZ?df7z&ngC`wbLpdfF","@aPT~pr@a|aBG2E+9LB.","NWCd)/~RS6HVLj+/10vU","snC1^@:K@Dk#`8~J0G8;","jaR0G,G*wE*(ix):?\\Ur",",U6481<|j|11Q{l\\Z\\Wp","*cNG@0E.P=V9<1UO*_fj","zW:.w+zW&=N~BB6\\/GX]","hWP.so%MEd/8+yI@[>M=","COEacO>b}&r\\zM:O>srO","~.BlHpT;z]mP*A%E{jeS","Fb17V&UL,Pg9#<H$Ev[H","j$nwnV5P#P(Cg,.bkj>O","evm4k*2f+3=z{K:sO]B1","uUod9.vANW:l%yY*imY9","9S1tD|$2Kmqb^D@_TV>c","9e*Lv`7j.zA$a<,shL@4","HlSD{j&Ii]v.v6nIp_g]","G%J^3K{sdfL02i/3l|(c","7&H4E6k7c5@uK~#~MF:X","qqt?%(?Fv{[DodPJTDvB","($:d1Li<Pl*f|Ac;GCRd","Uw33MeN54q0WQ#z%Y'3;","sd^+T|ckDhMKned4E^oo","RTypLsZi<|{xNw1)mZ.h","(]W4#kc8VLt@:2D#._yo","\\<[W{`]OW&B/yk&qGqk%","2aoTcDaIomCO|Lv+s<}V","S[^WA<[?#EoQ<W}tt3mW","oFX#;o_vEgd%dKZvsKFI","V=HeG*XY?7.=(&7aO#YO","G1^]6J`Pi8F<^`D*66y^","?|i'8HD+bysvq0PAF%yv","x1gmvz$YH4NZGauzi0Qg","+,E?()h&l>U}X{L:FA86","$^/iCHNhhjtA~zt<D&hu","g~Apd.RI5`I.'k?CJK0}","AAk]f\\T>vRN{F@(F$Upl","*{RB'Y;:Bb;HhxJw8Q\\L","@q&6k}%U=TP4j$(`TZYp","MzYxh{P*{W;VNr*hNFCA","dvpYQCn@:hz[ebWA|(#N","74paH(Y%,hqLup%A{cGb","pm4.cIjmhO<>~kDrg4*g","ET8Wu?v*QO4jz`~*BpC6","ML{IatxdyuE|9~6(do>^","Bv1HIW/r#|?ALmNj40eP","RSBa7:}D<qHG,<N^2%j7","5#NSQd?Kq,*&0dg_~a;k","C`+O_#d/1H}Vc$;QrV(I","X[1DU:8WzLyh^~S@@=}+",";j}Krq3xqms,hXk?uFD1","1FA;\\dD;s,S#{pUa:i+E","X5A=Hp@%NJS2a^hjqWdO","2R2ZM)g87_L2'^KQ+D@A","Jz}?N(xhGH5{xo~hrj;J","jza'%<$frCu~]P<4pCLV","w$ep/_dOeo]JC*_%.913","=x=]n2aOih[+>')\\Meq7","+6O5%8r]Dw)Ih?4U`;E9","N/.$c#&4.<vgNS=dmG+8","hN5vkv^Q6&lp4<b:'.3_","em}+'?}fgpJ,*u^94YAB","9s4(ro(u6{QuG$Q=pBaU",",k&)SoKw$J+@}&a3R3{v","_cZ\\nbo,sYlt}ezzD&:8","n@br=mQ;{S@L5ow`CreH","cNHtq[dpF4`y+{s#zoq:","4u4/$(}_DtU/A%'=4\\_y","?4.D?pdaLVG/?K@Q0L*Y","8AV?\\8Eq@}fvTLd#fSd9","TV,mDFwVT8EfslxZZToc","9\\/{4r;}G][J5Vz&xDhL","x7v__vRb0*v0j({6'hQJ","[aD~Drz"]))))))))) (bKA (n75 ["(XH;y@^gIv)F.5=65z=&","5:[wK(y0)c6\\xKFJc#Vu","Qk*a6pL<m[cd30$PmL*B","L_P._Q0)}ptW=nY~n`T/","P*$S)p6_Ba`Z|Lk6c]<@","&w&#|o1D~q\\1(lo\\,S&^",",c2{_fYS|Z_i7_CK/hxf","'25=(8&gw;#hFB&r#h}?","hi5+#di3nm{\\Xv&]x{6]","k5gJ\\{d==iza+9n__&Ti",":uD{;#T@2MJVW[<K$%wR","nmiB62v'4^zt4ENtGeCL","PlHI>TQ3^nv`h;Zq&jT>","F2:?&*j>DS*17qjJo'2n","2GH7<_6P9Q(U]q0J=iBw","XqGUUmjL?b5Gf(Q|wtc(","7|VYt_CwVn@7(<GpID~d","*)bF#3Hx0Xs2(%I2`4gl","y`r9kx3Fg'B{Tv)[u0jz","|>HTwJ|k3Q`o6U[yfBK9","Jm=rYsw?>J_YmX1WCO=u","$.ch{hQL~7OoI#eBWdGa","KFO8UvU\\KE'WK^2lfK><","4f@H^%8fnQ6dyTmjrXma","grBbe/9nW$^Y$iFpj&9q","/QA0#w`r5keW,ahuYGa.","aTGiPuWpLV`JM>`M&};v","x7a19F8&a`RE2oLD2qaa","YW`9/B*$D4SG{/+M7Nn9","N/a\\=l@XqaJ.#,tcVBvP","7~()(GI#<''h+_r=vR<L","En,&Kd@`mym$ZU**[czU","iGhy%V?7@K5iihJ)yf0*","/3dX4Ijfg@*%1B1UZ&Q@","Y5NGrkUSUPyjwY5vRr@p",")CT,kq<jigT)jdIJvN8,","VFAu`:h|t%bsBK.`@6M2","nFLV;){}7iH9EV2Z[Va5","od)Z&o>B2Q}n~1>=ls2c","]r5/gIFsRstJ@hBV$~VJ","lt>fUK:Ws%j^PUZW%joV","MuM@ui/knl+,t#inpM(d","1m|.m4>S?P+ER\\$]*,,j","c~oIbCQ)h@Z*rM&DuqgB","eC@]EdBfM6Q*T|ubVJVS","ZXmR,RO(3L7rd,~:Gp;P","0?}vAH0p(F8rnfXqBt?4","Ga`[W0S<f%vk_NZzz\\.<","a<eERKF>LiuKzceUSdZ&","SO8>eB(+nq.=;IzQsVbx","}`8aggkp|L:S*iv]LYP{","O2/agqa|HsuhTs#qeALZ",".XuNOU\\6(rwt$sF7PV~?","q(}Z6xQ(@;|YM+7sKa)0","nXZ5`engR$OmBh.0xFYL",";I$^SCs0mQ)R8,a26z&T","v$h,Nw+Pn,{c+y0V#HdO",",WhT}nrzT{|fLJEUQ/q+","`di`A+F.4Ob#Df.atG_N","<`^<HX#/C(akJCn+;0NB","NlVBseza9'yoHD]b6iqb","UKUn/M"]))))) (jP 34 (jP 33 Jkr (jP 33 (bKA (n75 ["$W8(zkh3v#vKN>jny^<(","V|:n+Q;I5D>`)ISHOjas","V6{xLG=.&W&N?R{UbcdL","a$xx@4NUYb_tfKEillC2","iw)GMf*lqD87c7*eT9I&","[C6d7[F27z>j){IHzS$V","?DE#=}f^PBy<[]\\|=WR|","3}eJZ9,mvYzI|pd`=s|M","z'TJ$lBiUvAA2bc/k;V1","~<5;g=YB%Ia$n3C;,8$<",">D$S{WvNH'p8Ayxvi=O9","~h=?_n)=~{|T,yRj2DYm","BS_9$W?*0d1eU=<n7&:D","0liT**j2Mb145&"])) (jP 73 JpH (jP 29 (bKA (n75 ["&ElqNW'k1>Z:)^/Lb<rr","?(rvpV@lf7|1PxaBAZl.","@tx5k[rwliz<E]{k/4'O","AR/'Ru/N1p)Fm2vWb1{+","8\\n>8.0X?kMHL91QKyH}","6m1^KalzLOm`NMCY<m^e","5wVVHPWc>7Yg*Pqn:(i:","#=poqk0O,_5n`UJjbHAz","zQ#18.Da^^%2viDW.K&s","VN>aW3IV+QtYLUNAzu?m","bV%M8*F3k}C{3_wt?Nw=","\\8[[C631d)NCfhDCD6Z#","NW]wb496~V$}d~VP9S1u","IXmyL&NA=>GfBK5OEW\\Z","c),g%[TyzF@7$G0;o{W'","C6je(_n?Mx:*yp/^dI1}","77v~X.5S.m5,Wo0KQ]v]","nc_PL(s7,d3b&82g&n/,","f|]Wq[oyT{8oRvXo>uyx","BC,k6bT&>&JoGgr:@>s*","l;U#ItDh2nFJn@<2<>xP","y(;uGp~v\\a)~}Wz$)gFy","u)j,0v)=qQDRO#i>R;*U","N]=<Ne{5^f+@<I8r336W","?[/;wMr}=DS;bcShF,}%","cyF?Ll{803:#eYIb\\2Kt","QDax2|I%+v'D/NFgJ?|W","acFRME6/nQ=HyFfy@lK7","LARr.\\e)yAVTTmJzmd\\1","q1j@pMHX:cP}5lkR$p/S","yVI4WGw'GxL+{'9lH)Ou","fm8pUqB=en>+)LU(LoXs","YP<*?{ANb`%I}yc#ev/q","m)]4XlJkY:Y=^P9V?7@N","vfg;nJc7';Kdo,9tMbY.","i'W@8Jkfh@'$0`5^_6Za",">jhhwnJ]%5+.0t2_h:j.","T{F?5yWeJE[<Tr$w3f9P","RnR7N^h~Y7e2z^rP0Ps#","73#u[uA}wA;"])) (jP 60 (bKA (n75 ["Pl0$~SN/u;x;ZGFZxUV","u\\i767gWQ2LO(RqvkIi","9D)59xtaUrf7pxgVPl]","Q2Gr(v{maSs_&$ihWkJ","bK$P8N.6Tg90j2ERdZM","I[`8;)>'/&Zu9`6kU}1","(<6$%=d**:)yRe)*I\\'","Am*nZ.i3l,nYGH'T{@2","ME'~F]:ey^OubD57;aH","SW]{,*dqsX';.wgP6rb","&pV#n4[l}_BUK`f>,"])) (jP 62 (bKA (n75 ["51BUlV_.S`OINi.QIKh5","/8jP|5D_XgHdtc3\\9ILo","Rq|U\\BVzsv96=n`6Rw4U","cKnTL0fxM*+gS:A'.%:_","E}eRfdSi]@BUYDpeQ,Hg",":ZQLH\\'&[\\M;`+k;Sk&V","h^J2F)Io7)yrsjcfn:7^","KGtG$9I*C1JH<3\\yuepv","(#6)3O.^<xOih`S]e\\i5","*%c6_n;YN}SR`86/]fxg","ArvRk_HO*(i0wDC=[22o","L]xPS><ZV4esQ9j{_\\(p","(by4oD]I^:#+_^OW]185","q5aJTM**{{f2'%W&uM:M",".6(#`ClsCn_47jK3k[B)","YT,EAwt1XCA0g{7l=edz","xH>1]4@BvEKSz@qwrI]+","z|/0{?rTrL3JQrzqvVJb","OxABUt7VW'N{^O+~9x0n",":A8ro/ji(ni7eWnkLCyD","'4/1B0y:\\0M:#RX=,0/{","L=3eesZ'zY}T+gDea&Ik","glBAVq;JrVWYzr^I;:~q","X`nHjG$ED3:>{v}=VsG2","8yPY`H&wEQ[/wT1V%{|(","JCv4n{as{O;a]a@Nlp#c","&=}*jmLhG@th|[Q(Kxpp","@SXA^EJIG;<EbT3V1S=d","I:5P4=55UsoeQYPf=5'%","LkUTc%kggON]JJD;y9Y5","98:7})%T}+Ho&,lda=%l","n<5?N93g),YlUYwoo7Dc","m8n\\6j)qF|C.IFe9MZ9/","~snLP^vncD*`_%T7Lsu.","JFehHsX&rh@)/Lo.&%;{","=]~i=f[d49kH'=|#we<:","K}_gz0i#Ha1R.3CK:u/a","Df:I<:]xCq#)TL7qBNi/","t67u^;laFP|o@AMk_N9D",".(0a7'rO}'_Fq(<Q`fnQ","Hx^AFt4Ml9#%U{|[ekT{","2%1pSz){{ICmJWW'\\400","VhBf{^A]nN46V|>{>3Hq","dQ?PvBD=HP^|w9iHI:y|","E(XV13d>}F(|D=[g.*5n","jTEsZ}^jx]O${8*kwn4X","EioK.33pR|4~<Sn?MbH3","<uoZL=KHgIt23\\pz5ipv","<P`/lt}gNZW}J;O2ZhFm","L1W|_:SgmNGxea4g;/=t","&/F?;q3q=2J4jK=sPX_Y","EGeTs6>)mmdpRDs,Q6l1","})Te/&Z]XEq*EVmv(Vx$","QLiH#G5_]Pvcv_'nYW{O","|XZ_d{;uBu8t4kw4;n{:","|./gt0B3j$;9z&8J~>o~","Ak`3QYM|XgV#._=8SzGe","x=<NnD7N6<wJ0V?l,.\\w","24yB4D(vPW>(^LUl=B~x","k||r=D4|7xxr|IIwr+NM","VbT5LG5JAJh#:1hk&f_.","&#obsck1)y0'1U?KCAVX","<pr_hsU:8dj;gHkAU~i[","RLr;fTh*Of09yMvdFRYK","ii/w,h9rIWtIEMf&Vn1H","Gue[vv0]qD.tQs<H[4yP","6|yt`_q[s%<3WNQYs5+"])) (bKA (n75 ["$g(6Q9K@t?@s[A])Nt9|","5]/([Ltl%;{*T\\Pe}EEG","HNt$H}4kWJ]m>apF$cd|","ej:5j5NNB;EzZ:(w}z?n","w(lzca\\sjshE9c@EL\\@N","=}>]\\*}$8D'9|zUlWuJ@","WI/I&?.W|nv9/3,oKWiI","67&B9m1`Xl%.0L~nz9v=","MM2oghWIbhe@H^6//1e\\","UGn}+'nj;OJzsIW_H3ia","xiszNPZ6wfm|h#{$iXB3","8Uy%FSJS;>M\\:{+@<9/X","|7>9+6Y<F_y5HH+b1W`o","22>5\\=OLKI218)?fb{?J","`Ssu_.ET),ecl_|18,[m","Uuns5YN&LEDA_>iU'cJW","2qzQ=VtZuK^4+cW\\)k_/","3$#P<Y68G<dQ[^k^&Ba=","^:vK$?.k(ZmzrN<q]jY+","p]yH}rewMvh\\Ba^HVjuD","gzu$|({?cjPrn9n[9`J8","uW5p:tu}u@Mpu2b2^mQ.","Jnz&|q\\sy9F<a3V|(Z8x","&A:)YYhy,=C+3d@\\[gDh","KVotwK&s,Kxa0SX'%pP6",")AB|AbMS%)JDUg%(qM~J","A=l;1k&@Scr&@:r>1@s5","Tp<l<lA7XV[?#dH=tHON","jExjr~/Ff_bBmJb2*WuB","=L<A7HEH4t8*.i2aDWnw",".vCgh|SO$F`yn16mP\\MU","oU0(pBYg]TeJwHlXDaLF",";x:K=Zat8a@GFI1G\\mVJ","}SYan_Eh]H5b:o]sn:]u","yiuiUewByuFR3@}^>'%d","YTSsz2FtD>=2R.1wht%h","6LLpBxj8<3NEs[|&]L>E","t_S)Uquzmv'3(uWKI68.","=+mDh[$^DU03/9S:xsW[","W[(HZ3p~hnf~D*}IUUUh","FWbnHph=0}'^<77RYrxL","*1O$2cS2Qdh9dVB4h~pP","7Yiu_:tN`kRA%=4S(p~>","+cGK'1F2)3CXIu\\\\>`>n",">d;90GxolJ3Q6B{(YBb%","CpY<9h.iYl%#dhg7&,z+","Odgg';a*$?=B/jlh@"])))))))) (jP 61 (jP 62 (jP 33 Jkr (jP 33 JlQ (jP 73 JpH (jP 60 (wSM (n75 ["L`Pa2rG:vZthj\\Quor@","pfhoI3.mf6_S?nL5&]1","\\0PrE,]EYIOOy^tQ*(&"])) (jP 29 (jP 68 (jD 2684308 (n75 ["=FtJmM9vPCEh(H28jGy","tbY6~}+8G.C5<oSKE#_","3Sa6ic|:im5b~a>bk$V","=t+CUH;r=}Nq#9Fy"])) (jD 1873299 (n75 ["A%$c/&3d(W$Y_mMx*=","i.,LF_?Ltyf5BJD)YI","8)wu}F4:ei7~xZI$"]))) (jP 68 (jP 45 (bKA (n75 ["'7;M[sdkch8_rai4uicq",">eD+8&GM81fEi6:_]$Q.","z/<//6]n\\9#^8TH\\r~|S","L:^]Zx*9(4I/H/8A;%}N","T{dc|C8hO9qe:;\\bT/J)","LXt{i{VZVk{*w/&\\3&J8","u8_WK/&6}O&5x\\J8jCDA","}U29(+ts)IR2?vIEvqta","js,&z3J|_s|Up]TB9&^x",",3)Ijo?|[0@h8)GUf3gV","aD\\rOg,+:d)2l9gOH']'","4T,}ANSq2pZrU9rTNM11","/p]ZO_kyzLU?yzG+7?Fm","&vb*w+nc@_?|Onomx:1b","fw%]$7y^c9mj}Y4\\fTmy","0vY+ZV~)i'@_B0Sxwp_t","yN1Ksgvy7O3zVKk64udU","R^uQhz:2ZCFs_0bu5{Mh","Tr=?exM&A}dNghaI;pwW",":LOCQ=(D6`E:/_bWS|0k","'2vbmiejcy<$E=Q;r_E@","D)Y{IiPRW;*;9v)7=UI+","4aT.;ca@Idc4@hsAy~CS",",x2{rLG2U>MgsOcn+hq@","K^['XZreuJ{u,l]<j%y<","65+<~69TO5T2a7xj*0o5","Ih+`LU`MOJnN|(fBL_@c","KIF}>:znBX^O+DogQ3N^","~|s|5<r8um:X2W;L;@b_",")g4U`#N70M`s.&?]J&5n","\\gs@{)hf+;Z)&q2V1u,i","24rcne;\\5$vwiE^kbF(C","q\\<$0{lgqOUA[W>~7UrZ","KZKH3QNd`~P1aR6KFa?e","/_)ioGkuNe}JeO(Qd=SY","On28W"])) (bKA (n75 ["$NX4H$~\\R07X5LGlj?=D",".<TdvZ*w+d=t)0e5{|=U","<B/8nZDU#27BCt(Q&{PI","mxvGR6HWcmo]#^6O{Tgz","g|z25XbF^KM7}VvQ(1lE","p$bBZwW09$Bc>d|H_D#x","|bw[~:jsDWVpNItGc@gK","$@P+lv#H4Yin|Kcfq)dY","g+7_J&oOB~_vn@4m;yQz","4^NxPxSx{QR,Lj^=(&gm","J/o>auvg_&6X[Hu@L|}g","q}75?#\\I1oQCxiPmR:Q)","o(^&xR4/9UjXBFg&.vE:",";OIyspG&MTPt&U|9}#?b","'tK56%2toYV.=Kj4c]uh","SSo\\F:N7'kg?7/%{L.*\\","\\{zm37'hS:VX8nz&w'_a","MMU`*Ob8m<HY0p.PAvbH","D5U_^X7q#@+nP5IGm/s|",";Bv,vR_uvTcvT8ToA'}[","YM&2`HuPe@op/:@7bWKA","8}_clQH?[o=%:BZ<aQN4","8kWV;<1Q672U@t|xY2%x","LAXeOPbpw/n;]wdt*#;F","V./Y=YvM+*~:*qwbDhl&","MIsw#@FGO,/\\#i5[ua:8","MEni;6e:&cd|_#29tcP,",")+1WB{YW1901tCyDA6aM","i7'ZMR'/C.|sMZN8x59>","?k'7#Fgx#VbD/p{B\\54b","er.{%b'@f3'Kr}$G)kl.","dQbbV&7tEV)w/eZ'ql>_","L~tomCP81_M&:9~>UX5M","1}.g%D:#k%4xs=O~kW#X","pa$d7+|_vd:j.h_]EjFA","L)LX92ZOwCkI1eWusDRt","&yp}&0ilpV$^<?*~K/,:","52|#RE@=j|5PVEZwpKLV","PGeYcsM#}Nf$[z?JA+#[","jVvn>@zU}qP2Udjk006a","*<VDi&01B`sWvyot[G}J","|lCo^Xi#tj{jH|0sZKUL","d%0%,0'&^I:mIWZNCfd/","'AjZtkOb_yDzBI7)EjZ5","WbW9`R(3S6b]k1MlA1_O","_f{/%0T|goP/la{L{%za","VY:LTpS1E;Bs\\Z>qjud8","$yX3#uc@z6E#GSYS%j^o","oI[;0v5FcV0Kp'ce9Eo>","C`UyAD)eW1L*q4I5hC,p","?@%2V&)I#(9n#{7O]=.v","`e|<cow94lun'K9n9Vu%","f=o1u}I'L`q'C<m$2eQ?","4tV\\0;A+f,tM2f<W1c_z","kn$3Vjw(yt5os}HD*NuD",":Yuxj^>swK/gqIF]X],o","7Uk8r%R>u&`r0a}B;abO","dRm`Fzd)7lsuxq>#%U<l","*;&jW;3h{aij7@*T&Rmn","W18lqV=>)ggCAlEwzubD","X@ud73vO~3\\<TLmGV=4b","~~imT*.7`4p]3M[BT${Q","`0047o[:NgtR=9o5uOkZ","8h(i$=N;%NNz+tGnDw8?","kXl{zQ{<yW3yr.HqHMIk","l5I46&&+<X$.$gk`#3GW","&Q:DUsH4RMWtIN27?Okd","OP9OR{w7'\\=j\\mOc3f87","4S*S[E?;A[_K'J}h_SGX","/hHsHeeZPU7a<y`A[gJb","7pH*yY#QpdbkhzvB3e1Q","W%m&ODpY]_.E*P8W+F+n","[{|+6\\n8rUA3A\\eG>@78","5RRx/ML|Uz[|bo=M:2gQ","Y{~/&=Zz;VR.[=^;YU#B","~CG#OwW[B[y|s<0l1$Fm","k;4;#[QMd'dL|zH>Xg:`","[VC14y;%o)[~NC?{,q$X","k#M^|=})%/`&+9rn}{O2","V@Ao{Gj&Jk8>N>E5s#lk","JX:f[k`4C5v\\*y/2,HoD","[^/g.*,KpLyPwUw7'wYD","`&(ME~;CB;_9yzp.'lR}","[7SX/&KWCBW]0J#Bh~G\\","+qL<a6l;NGd^=<'o=Xv`","cjvfo.SD**v#<Ta/GSpM","Wdswa7@8Jes/[>"]))) (jD 1873299 (n75 [".6dZ5t.SSzyVs%ogWW","(?VA64q_FOCgj|LfZM","<(KpMO0nbIzN#Jz?o"])))))))) (bKA (n75 ["%xrz`M.\\WwN1g&X<CkFx","Wj&d'<Em.{_$paP#CyRb","xV><xsIUt\\pS2fT8{*+;","y.&HU8u|561'j_]c5{\\2","W[ye5C82A749Pe_'rNq1","ps)hey\\nL5?TD;{xl):q","SvD2Z;=T#p(:CH<R^tpS","4W:?8)fG7)84Nz'R#fg1","MA?C5K9zI;'<]7|9w6Sp","3,7sCt,PZ:x70iHF*GOc","_L/aUG}TUEtI]TbwM`Uk","l4G;p=bYS=xTDnWV(}p1","+bpcjw]e>sJ\\a?mKk$Ta","BjE<0|s't6A+jG:>*5:J","[DM59Z=MGMm*W[{ke,$/","=,H$9,Y^6H'Om@k5(BD?","E<W*&~vTB6i`,\\isL\\&Y","WRj%\\6_8qn9UuoSbQ;6&","XR2F)pn=^I204Dg)?tMe","aAH{0/ll`(QB<|cH67R'","@W/(/^;AH3]'N9EuztsD",":|MG$9D_rF82Zc'~T3Y{","Ax{}{t[T1=f'{r^O.4i1","<m>?>0){oRvgH*Ir\\eL<","l&K,8):f4(`Fg9q7cTj,","dU0u]K_0b;KcAfm=Yz6e",")1^dUy/v7*VHxNf.'/T7","@s]dt#5^1bU=v)Q0A?Qh","YBqt2O[^#UV1P/8v/C+q","QGBQT6^':LZ_p3b1#yx?","5V;J7v^+MqtX}Y|B2[=i","&_z^ns_rFgL9]KK/_H;?","nmFGBu?Vce$nA4}?1n@5","*sTe'C`T?31;@<zBMBO;","X|11D*vzznO[9IM<ckp7","JS(zXdm=]f`1n2G5|10@","2^/UA[X9'mkq&5Zp6^n7","V)(K7T(uzTlbBuV>&#[,","\\+ogdU{6u%@`^#W@tm~f","&J?K"]))) (jP 33 Jkr (jP 33 (bKA (n75 ["&BPukA\\/A:j\\/Vdg{Ub","D<$Z'Ab6KP+25CxES@3","1(J{QnY&7?W~3Z1%~0?","mtqKs1;s]Np6$QKcrCG","4bpxY{\\Q%||%22U61#@","Xxio;w\\28l)Xg4FsO7`","c&2YL;*UHd+DmB'W|D7","7];K)]cX^S6%d@MP(db","ycxsfoSDa*FIEf}l[`H","0ABi%k*}Cji,[e/YQD;","Xd6\\LX<c=ybW(X*Y_V{","oxC[oZ2^Qj;.XS0(89#","C1`Qu#;v+@P49,Cn%r7","(`hTZk\\Txom\\OL?"])) (jP 73 JpH (jP 29 (bKA (n75 ["(cFL9$T?^^.weib[gKdy","Q=\\82`+q<Myv%wLv.O~d","j)\\|J(1?as%;a&?oNQ8$","R$tf#BT3n.M^wo5EVrh?","O/.Y4CwTU{[(gn`Hr&.l","dB/.8b?@7(Z>E[1y~b~v","#?#l]sBh{$kVU&$YRT}U","&C_Ju+jVN'&9GkeB[Q1u",":%D2h/s;~:;vXJ+Fp=*1","{R,D4p6]YN%DD}J_@3[v","T+F2ot@k2^*T5w0Ds3Jl","T#ob:?tX3|wl0J9?moMQ","C3Vm%X}.?RlY,qj$=J`d","W]y^bw*Fk`i}D'[;X5H%","@RX(mOm|v^j}]O+Frb)I","Su#:e&Qg;YdNc_{m\\?}2","'93_%c:j[42R<ZtuATIi","L4smpDP(gj,EO^('+P?m","MyOW`bp(P}4sSjsLrLEK","#/jlD3n'e7*Sl0IUj/<B","7V0&`HOTLK[H817l;k(R","9t3>)b@(jQZJM29ZB4*+","yK{/ZCXTcR#/wkg9>QWP","aT{/Fa]#T~{Q2*EFtRDP","0E;N@MKu5:0t/19N'1B]","m=G*FVYoAo=/MSM(^I<k","|a[Seqw~dK{1O,aDO8#X","h$Rm{)o4dbT]v?=7|+3:","ISJH2FE{(^M(/~?Am@DI",")<L[j^:$/g.35vC\\_r$~","{{Ld5BKiGFmypO~r$:qe","YvNw<dT@U>mqCt3p"])) (jP 60 (jP 68 (jD 2291090 (n75 ["~X=lu{2:xcLXh'Qx","I\\.;Ji1M9|%kDr4.","dbV.MH8we[n?ThXt","goA$Brl*4.uWM"])) Ju2) (jP 62 (bKA (n75 ["$eS1}=#xFqqf.qlVuAhK","V%ckNCO~69$PE)VT;6r~","+802sgDJdQlEJ5JVUHZR","Nb)=mNz0\\[>[&d+UU0R'","/bMfs.+_8Srq0_H^XOa3","/C#inq_cP]h\\Ex#@N|y1","./Gx;3tU,j{b10R;:PF~","a~Z;EhtKk#YBfO.gnt$&","A7/)f\\#_zR\\=#JlXM8rl","C55^4uE7s]NL)Y|.1=uz","@@1D]Zn0O.kUygEnitih","G^$K'U{AA{fY*_NAZ'Gt","dwSJ7zsTRTw~,GpZP%A/","2O/}9QI|v$eYXUi2FteG","qNVn?#INufXiVt5vPZf<","`KtN<IgpR#Rw?:buMXeB","[]0IM[5c+s%:3NF?P3lJ","\\?Qw6$$zju)67#rd36)7","m@pTE3c$#zZo?Lo.~~L8","kV{^,91.0;'.B:zBoNw4",",DTDH#ezU4rIw`1b<_B}","GI&nIkF_TOlmedA<\\iXG","a_y#@Lm2V@peTnmpY$hk","b>Jx,aIizplNviWye='C","7cHTqmo|\\4'q8CZ_w%0$","C+RM}#?z*=H,SY8UMius","7q2JgJl[C48F26xjo{oF","gSz'm8]7'kr6T:t7*|Ua","=vA=RhaFpEVc(Jw+HL1G","{G#WB23dP2}M9<h'Q5iy","$6~7_5Ou9~]R~JtxN{C'","IYE[rRJSQR/j)kUQxbbI","rP8P$x%>#ooM.EV_r3<8","c1~k9j7VRUH.L?7e<3Q}","9^1o~89PU'BF,wU#*oMD","HBf~|63_>Wp=cVa;PsqT","X)O2f>~xX/ul`+LD|B,S","pTro&&]}[S=6(OksmY;R","o|eWF4'HKej7h`5?ykdT","Gl^;H$DKe#6n)Z:H.3a#","{Y:;_C,mN$`D~/)E,Xx#","ZzUW$z>xkBV0y@G%smEC","+i?1QPDj|2a4Rz07ipYs","{cRgFokoovz~=\\>OT%/X",":_@G)>6k\\\\X/JW_NvvNY","^tXSn&NJ2=kH5oZsK'?(","NrnMob}d:YKiJ6Sd_B22","]*66y#2_v#5x)&R{^YY>","gL}aa;3r_^%UIVg4\\mv,","7_+Z;\\XQ#d6Mz2v_l?Jh","(BA]J:H<5.YpkxQFcmu)","N*LU+IrcV#q2{&,^sXS1","Y=:WLw#AWfX(l&S,gV;+","Fur}Ghz"])) (bKA (n75 ["T|5A}wIgQFG`Z2z4Day@","LK|#QC7YS<r~yEo/bG&r","vZ0al:g9l<|Vcfv6@?rd","G[Og+Yy=V2:v[q9zN#U&","*|H)W4`zh;&VoEmPv~C$","#s)h2j2SC(z=F8DrhxaZ","ja_<p;x@N{(@LWK9Xmq=","{g3\\r0lR#rT]QDTBxl<O","3\\Hp1_z;AXSzO+}C(fEi","eE1n5Kis|ayMMkQVUm5j","CP6a`Z'*VTj}LuVHfPex","mym3&KcIy[`WsrQ%NeHw","Y\\Q$<1o93_nUuVgpuVx9","e6BobV5Y`VgFgnrnt]]}","zNK5#c^%='eqVkt'uow)","M\\a~]\\)>Qw57J\\yiAO|\\","'dkDOBg0,JR1Y>ZSc/j+","f49AfP3E4L($(2nQ|DLw","6_o@#>\\SSuZ?7@c@2;*a",">tl=AcF@W,Ed_7SeIUT<",",;_}LA%4%%vA7tv27E^|","BACqNEC<d>.NBXA|mp(W","~Zmfp={qf(R'tqm*~#5?","b>qDT?C:f6ieqrX[PC|r","_WOd63SX>DP^I*ddz>my","(^<g~lHt)2,22R),oZ*@","vNJbsLHd?Rb,fa8$YF/H","|]m<4LFnv7AorP3y_ZJ}","Z_PHmC3AK(/$kaYuyYl:","*hD(/Y/'ytns1Whm'hU_","l|3c@z'QbV[_:Bj3FCj*","qx}'DQ{faa<8qg}WvukX","WI{]~n)4<6?3:+Jc*cNs","J:u2IGx9yyehsG=`@s]L","+OizX9Phh@qYJLvn8*YE","8yC(%_/W*)t)eeJ1UAAO","aH5/#f/{wSKP8A)]<8gc","W;I]sgo?#>&EHdIH[c}%","+7&C}J%i"])))))))))))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,⟨d0,a4⟩⟩⟩,⟨⟨W,d9⟩,⟨a0,⟨j,d1⟩⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,⟨Q,w⟩⟩⟩,⟨⟨e2,⟨f3,b9⟩⟩,⟨b0,⟨b1,b3⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,⟨al,c5⟩⟩⟩,⟨⟨p,⟨s3,L⟩⟩,⟨d6,⟨a3,b8⟩⟩⟩⟩,⟨⟨⟨I,c⟩,⟨b4,⟨A,c7⟩⟩⟩,⟨⟨b7,⟨b2,B⟩⟩,⟨J,⟨a8,c8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r,n3⟩,⟨c4,⟨a2,C⟩⟩⟩,⟨⟨q,K⟩,⟨c0,⟨F,h1⟩⟩⟩⟩,⟨⟨⟨e0,c9⟩,⟨f4,⟨e1,f1⟩⟩⟩,⟨⟨r9,⟨g5,g8⟩⟩,⟨m4,⟨j6,am⟩⟩⟩⟩⟩,⟨⟨⟨⟨ai,ubc⟩,⟨ubT,⟨ubU,ao⟩⟩⟩,⟨⟨ucX,⟨ubk,ubg⟩⟩,⟨ucd,⟨ucA,udO⟩⟩⟩⟩,⟨⟨⟨ueu,uxC⟩,⟨uAHI,⟨uAHK,plusintB⟩⟩⟩,⟨⟨plusintH,⟨aj,ab⟩⟩,⟨ak,⟨ubb,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem Kas (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nr k l s a d o i b yy P R H T v)
 (ao:e=1->i=0->a=1->h=4->m<=2):
 0<=161*k-26*l-188*s+42*a+86*d-42*(a%2)+568*i-68*b+68*yy+18*P-6*R+34*v:=by
 have ak:=row_r r pr
 simp only[grade] at ak
 have ab:=u2t r pr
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
 have ap:=r.data.second_source
 have aA:=r.data.denominator
 have r18:=r.data.second_factor
 have aq:=r.data.second_wronskian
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
 have aD:=r.h0
 have r35:=r.hc
 have aG:=r.tp
 have aB:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aw:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aF:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,av⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have al:=k_3 r pr
 have am:=k_w r pr
 refine a7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aD;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-ap r18;omega
 ·clear*-ap r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aA;omega
 ·clear*-aF;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-av r7 r8;omega
 ·clear*-aG;omega
 ·clear*-aB;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 aq r41 r8;omega
 ·clear*-r18 aq aw;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ext₀;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-r18 aj ai;omega
 ·clear*-aC;omega
 ·clear*-eu ex nb;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex nb;omega
 ·clear*-ex;omega
 ·clear*-ak;omega
 ·clear*-ab;simp only[ue7] at ab;omega
 ·clear*-r26 ai r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-r0 r29;omega
 ·clear*-r0 r29 r18;omega
 ·clear*-r0 r29 r18;omega
 ·clear*-ai aj na nb;omega
 ·clear*-ai aj na nb;omega
 ·clear*-;omega
 ·clear*-ai aj na nb;omega
 ·clear*-ai aj na nb;omega
 ·clear*-ai aj na nb;omega
 ·clear*-ai aj na nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-al;omega
 ·clear*-am;omega
 ·clear*-ao r0 r7 r13;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
