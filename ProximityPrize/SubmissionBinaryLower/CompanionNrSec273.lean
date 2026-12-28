import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlatEven72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionNrSec273
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ubP
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=jI 664719 0xb08c1b7ae05a8342b9162090e64733d3790b822f
private abbrev JB:=jI 669075 0x3817af88f821312e3be2634017490684f8c8e67df272df6275
private abbrev JC:=jI 529294 0x1c5c1af793d23d9cc411b4753c023bc117
private abbrev JD:=mA 0x86286a
private abbrev JE:=mBh 0x417c2c1043025f3288ea7c10f828f
private abbrev JF:=WD 42 (WD 49 (mAQ 0x1016a413800105401bdfdc99d86aa) (WD 49 JD (mAQ 0x1016bb80014625011a9fdc99d86aa))) JE
private abbrev JG:=WD 49 (mF 0x862852c8e) (WD 49 JD (jI 398731 0x102c852a5953c73bee3860e053f))
private abbrev JH:=mS 0x250707fe3c703c761
private abbrev JI:=mK 0x405a9063ae0428540c04446b3f7c1e2
private abbrev JJ:=WS 14 5 0x205052020b431e0c14
private abbrev JK:=WD 90 JJ (jI 665230 0x2c08d80c22d010342a616051acfd7b401022e8)
private abbrev JL:=jI 529807 0x202e90cb9c870c5150604899d3fc0907045f
private abbrev JM:=jI 398991 0x1016a38b36e04283404106c7f799c801715e2
private abbrev JN:=mAJ 0x4058ce6b8b34e0c283404106c7f7bc1de2
private abbrev JO:=WD 48 (mA 0x86086a) (jI 398986 0x1017e8004b85111a5ffe984ab)
private abbrev JP:=WD 39 (jI 398223 0x3be669489110cc4e94e8f93b813f) (WD 42 (jI 398610 0x106f1046fbbe28d8a040bac0a9dcaae8ff1c2c97089f) (mBR 0x1a260815003ca3a3e92002af))
private abbrev JQ:=jI 1475989 (n75 ["2~\\~+s[zyb$7?3h|_I","/{&Pw}^'FP)=`$B6i2","3`,rFaHughc>\\rLTb"])
private abbrev JR:=WD 90 (WD 40 JJ (jI 668561 0xa1181ce0067f0a45b9000154063e006dbb022ed78117)) (jI 534157 0x2011db010203605048681e351fa3951a2)
private abbrev JS:=jI 664719 0xb08c23fae05a8342b9162090e7471fd3992b824f
private abbrev JT:=jI 669075 0x3817bb90f82131be43e2634017490684f908e3fdf3731f6a76
private abbrev JU:=jI 1201556 0x17e08fdc5fa3e5d9a790bf88e374033c84f95e01be130181c4f89e7f8cf317f6f56
private abbrev JV:=jI 263688 0x741af2948dfffede52c
private abbrev JW:=WD 95 (jI 1074578 0x17831f6b6a24dae3ee4a40465060663fc341f4de4b9f71cb2f7297e2496) (WD 41 JV (WD 105 (jI 398734 0xf83efb9a8c50ee65bf293d1e3869f79) (jI 263565 0x87d80010fd70f4f996fa97dbcb79)))
private abbrev JX:=jI 1667 0xc78
private abbrev JY:=jI 804370 0x58972a601d40b733ac4641c89b1f2657fb818e9bbdb3e25dca832
private abbrev JZ:=mA 0x8ca870
private abbrev Ja:=jI 935569 0x5e0c786e3345780f0a6a801b8450a600dc3d199fdc517bc5f3419
private abbrev Jb:=jI 529550 0xe1708bef23a88f338c20433c747e97824f
private abbrev Jc:=mA 0x86a87a
private abbrev Jd:=mK 0x405a60f0101035e19131d1fe020bea
private abbrev Je:=WD 45 (WD 53 (mAQ 0x1016dc13800105541aafdcda987ad) (WD 53 Jc (mAQ 0x1016f380015a2501196fdcda987ad))) Jd
private abbrev Jf:=WD 53 (mF 0x86a856caa) (WD 53 Jc (jI 398731 0x102cc66eda53c71fee78812057f))
private abbrev Jg:=mS 0x2586bbfefcc04c763
private abbrev Jh:=mK 0x202db8327702142a060226335fb840fde4
private abbrev Ji:=WS 14 5 0x2054525a0de3238c16
private abbrev Jj:=WD 111 Ji (jI 665230 0x16046f885188081a1530b028cc7eb83ffc01032ea)
private abbrev Jk:=mBx 0x2016dc1901c43850a1503011333a1fc0449e4
private abbrev Jl:=jI 398991 0x1016db8b4ae0428340410677f7d9ca02715e4
private abbrev Jm:=mAJ 0x202c8749c5a370a141a020833bfb841fc21e4
private abbrev Jn:=WD 52 (mA 0x8688dc) (jI 399242 0x402e700012e0a13190ffeea0b2e)
private abbrev Jo:=jI 656785 0x783e07f8609ff703d0404c8f23cca395f795e1198e4fb496
private abbrev Jp:=jI 525457 0xe0e1e11bdc1e082d1d9d303ce4ffad89b3a7e9016f
private abbrev Jq:=jI 533392 0x18bc237c35485d27929196f81b7595b4780de00b7
private abbrev Jr:=jI 263951 0x1079c642a5160744a0e2ab31feed4183513c8
private abbrev Js:=WD 41 (jI 398223 0x4fe669489110cc4ed4e7793c814f) (WD 45 (jI 398610 0x106fd060fbc628d8a040bac0a9dceae77f1c3c97091f) (mBR 0x1b260815003ce39de92002df))
private abbrev Jt:=jI 529556 0xa1107feb780229822c540388393a9befb835e65e5a016f
private abbrev Ju:=jI 1066644 (n75 ["*0\\,atcZH~Ix\\l0","&\\So+3A&JtglaFY","$z094P,~y=T)O@"])
private abbrev Jv:=WD 111 (WD 42 Ji (jI 668561 0xa11823e008ff0a45b9000154063e006a3b02fed78127)) (jI 533389 0x41108ff0886c525a3c653a029d035f8127)
private abbrev Jw:=jI 664974 0x3ef4797ab1a030b0300f3a7f7c4f95701fa96
private abbrev Jx:=jI 668948 0x183a43efeb6a63c284c0205e2e2d8e8dfbfd04cf694824dbd2dd63065f
private abbrev Jy:=jI 131974 0x8dcc874fb415f
private abbrev Jz:=jI 803858 0x2c71c46f986ca8d74b8fdb637ee1bcd52535d8d1a9e57815f7032f
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JF,JG,JH,JI,JJ,JE,JK,JL,JM,JN,JO,JP,JQ,JR].getD i JA) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(mA),(mAj),(mAB),(mCF),(mCL),(mBy),(mBi),(mS),(mK),(mF),(mA3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 5 4
set_option maxHeartbeats 280000000 in
private theorem a7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
 (M:0<=i)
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
 (a9:0<=2*o+4*g-m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b1:0<= -a+2*o+i+y)
 (b3:0<=g)
 (n:0<=yy)
 (p:0<=k+3*i+T)
 (L:0<=1+4*T+π₀)
 (d6:JbM a i m π₀ e)
 (a3:0<= -2*l+4*i+3*m)
 (b8:0<=2*a+2*i+4*R+m)
 (b4:JbD a d o R g g₁ i e m)
 (A:0<= -g\/0<=a+2*d-i+e-m+4*g₁)
 (c7:0<= -k+2*a+4*R-4*H+2*xr)
 (b7:0<=k-2*a-4*R+4*H-2*xr)
 (b2:0<=l+2*a-o+4*R-2*g+2*yr)
 (B:0<= -l-2*a+o-4*R+2*g-2*yr)
 (J:0<=a-o+2*R-T-2*g+uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:0<= -a+o+yy-R+g-zz)
 (n3:Jce xr yr)
 (C:Jcf yr uu zz)
 (s4:0<=rA)
 (d7:0<=1-rA)
 (h1:0<=rB)
 (e0:0<=1-rB)
 (f4:Jc7 uu rB)
 (j8:J88 g)
 (n9:J88 H)
 (f6:Jc4 k i)
 (g8:JbJ k o i R)
 (k0:Jby k o yy R g rA)
 (j6:JbE k a g₁ rB)
 (n6:JbN k d xr rB)
 (ubc:Jbw a e i m k z)
 (ubk:JbP e g₁ o d)
 (ubg:JbQ e g₁ o d)
 (uhH:J9R yr)
 (ba:JbR R T)
 (udU:JbF R g₁)
 (ai:JbS g₁)
 (aj:Jbx o g m i a R)
 (plusred:Jch g yy)
 (aS:0<=e-i)
 (aU:0<=1-e)
 (aT:0<=a-z)
 (aV:0<=1-z)
 (aQ:0<=2*o+4*g-m)
 (aP:0<=k+2*i-m)
 (aR:0<=k+2*i-2*mc)
 (aF:0<=2*mc-m)
 (ak:0<=1+2*d-o)
 (aI:0<=2*o+1-a+i)
 (aD:0<=2*o+y-a+i)
 (aO:0<= π₀-4*m-4*i+e)
 (av:0<=g)
 (aK:0<=a+2*R+i-mc\/0<=a+2*R+i-o-2*g+m)
 (aN:0<=2*a+2*i+4*R+m)
 (aC:0<=e-H)
 (aw:JaD uu o g T a R)
 (am:Jaz yr o g l a R)
 (aG:JaO zz o g yy a R)
 (aA:JaS yr xr)
 (ao:J9G zz uu yr)
 (aJ:Jbf e g y)
 (aB:0<=yy)
 (al:JaK i l m o g)
 (aL:J9J m i l)
 (a_:0<=deepRem)
 (aY:0<=R-T-deepRem-Pay)
 (aX:0<=Pay-(0)\/0<=(-32)-R+T)
 (aZ:0<=Sec+2-g₁)
 (be:0<=Sec)
 (aW:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (aH:0<=(0)-(R-T-deepRem)\/0<=(R-T-deepRem)-(64))
 (aM:0<=(0)-(deepRem)\/0<=(deepRem)-(32))
 (aq:JaE R)
 (ap:0<=(-1)-(d)\/0<=(d)-(0)):False:=by
 exact ubP.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  jHB
  (WD 46 (WD 45 (bKA (n75 ["%nZESYRpq={*@/>7%iRA","{@Ixp8%_HQ?1c9H8?Q9k","\\|[?3CCmMO[ciP[]i*k9","<F9Fmpqn6gL@UVsQ10}L","/x;PCSv}`%eH[JDAO`0K","q98U|989[f,{I|1{1nlF","'5Jh09v'Pty?TB?.0T2c","83Vhgvz9QJ55gqvvq^8b","IHq^VPBK.=>5r$C9ie*n","hM/'@lP>t};CW9EnKhTk","V$wY[k.>.#dj4ATdwyH^","v%qpJZfS`)(Fc13Nd0lP","rPQulqM}&hd;7}Kp/hxp","c|zb~/nF8.itHq\\b7EQ,","u6pcKIbf^2Qm,BgGm\\TN","Iw'yTQ{qn:BBYV4Vq*O^","Z867d(0NxB,y%A#OBHXZ","u{k`)}3VOHJN}::nv8^(","G&:U2xb=p6Kak_<m'yRe","o=M'^g6YqUMH<gu)TA_a","jwb^:2#Lv~e@BO;zh\\#`",",svJS~HOG\\Etdzy3B/w=","kDb5i}uzzlxY8n;ihg(m","3VMh(^J]_{WgEJ4*%gWL","QQ7]M7G&W=YKLGnqmA0\\","hK_3G'_UbPKu9,s4*vP}","3W<+=V8FPV<)6T*e_(jn","I6jtT,nU4}_<9/y@b'8#","Z+X_:\\Ow>P"])) (WD 39 (bKA (n75 ["Y~I_IHyQGo9\\H;C;|yP(","9V`wO_$MC;7Q:[ajvN*'","l|9tUlqK}dEd]\\]6Nm>$","OtAPGD[gAWPFfS=?:':8","ZDe.&\\N:,A4MPp&\\`}w(","FHmU(yz\\JB$;JN[m&qCA","9i~,6|U&(~0kOR66]<#i","6^`^t>bK2VZ.DgOX.8]O","x/BKB4$E}`%&dZxyEzK3","0_%GaH(Q88zSGAL'qkGR","V&GizQXWu/~/D/jf<Q[b","C@:h~({&fnGPTYO+s:bo","rlYEt#.X^oINIfw<6V1]","/HJux$dFf5^0l9ggdt++","$IKgo&3LyK@l({<pu{IW","nHe61Oe,QEwP31B?,`,e","xqX'p[1?fq/,Z1`Cf_pH","G(.bO"])) (WD 43 (WD 53 (bKA (n75 ["V3+\\oxQ)bkyfasHV'dFQ","zDgy'X4R^Ob\\L/O]7z0n","nep)hg_v1lzfK1wO_W@>","bD@ztT\\X::OO7SWvF$^+","Sg?&K';enw:6Y7wu'M+F","4du^I&7M_IiHn_KZb^G\\","O^T0b_mt3}r{@XPP7{Ty","*N=fW,*ANv?o_D5q`EHM","JDt{@k*&_DES8(hhuxGx","He/bX@<_:>\\Nx}6IFL<W","yrHM+[7;47CS]`|c%u24","3>%g{@u}yeIVp@<BJHgR","_6Y)x*bO?Sw5\\~W&8aLv","$DMXqdOQ&#}bp\\D0<`]{","9O0nTCZT<C;#v7~(oqf&","{O)sQrXqALDR`K^.{rj)","\\b?WO1uXw/~3:knk4a45","wZ?$R%&\\},$eCC9z._)6","BCT:=JE(=94RQ?_6(sK9","M|f+&^_10*zLfvmQ~/aW","3lw10R8ax)f){}Q6?By$","T}*4LNC{sw_kWA_[2)2s","rH;OiN}}eQ'F%N,~21v4","rb`[|>x`F7QRJ"])) (bKA (n75 ["(0UT$vox/,.E/2R6X<3M","G93Kc_g.yd<3zPxEyvJ4","/ZoHkZX\\5ZraQdr=#7Hp","jTu31@R7}F[]5HpY+^60","L#;ne,Trp]Y#HGaCD8e=","BnZpb%]{8A=p'DXI1}C>","gS.f_Cut4{\\wa#w/6^iD","x&$dAnJ:h5n+HI~_J,8I","0=;KgbZ=+1zIX&i^p<S2","Y33cG&H%Kl#N<#`?jbby","tr{`<1'CX^nl?(=ar?)j","[PxJF}JV3MO+o(&5(EpK",")spP~$Dku&C7b/4O1\\/_","i5)>'J92_^SUL6~wb/'f","\\?~,o5|P~H&L4$EzMcNN","(GKbKX$6xBYV\\ZoUg3e,","38jg'YU`L'}dz_|d1NoI","E\\{DHd?dX*GFX|f|Qlza","3=)p\\:IGU{dmd$4DLx&O","[cgAJ;*"]))) (bKA (n75 ["(E,V2tqn$W6R@FA%rb$r","~N+HKU8gWW|R.]G=`/_)","12#XexhXJ`:wKJ)L}i\\z","5cV'$yA+B\\W/Ir\\3Cy&^","_n}JszQQ%C0g&UEZ,c_?","}z>&7yjV)^L([Iq%T71w","+p9aqSjwtA@jj0B<9;20","E]+X|WmatS|fb|t'D<i`","[~]7Q%E&hM?Uhm|hXbgP","pS7`2PG+1`6#)^`$\\$@i","E8r*f9N*7Xfzv:x'r~.1","d,q,4io&.e~O'iyfOX6]","y`'O:%0CqZ1l7F=X7L*9","m9cs`e+ti^f<~;sW@'{E","aJ0X/][wtwa$Oow#3T7d","C#0@'mIvVNMlw7%&57i5","Y^SPk.hxy(0@l,?L}xjJ","I=#"]))))) (bKA (n75 ["%D|~l1[4K@u\\%\\U1,8&2","~?bR\\Ct:D>Tn08@{R4nf","E(y^&?WP4^W`R|%O~w^?","&kA/o[hy~aOjhCy$1UT%",",~wfer,,5^+ji`3f6X[;","KX$VtRY,o.CM%ZJGZ7b{","|&'R$v3@4:U>lf/rR2:z",",He/_Q^@o,4LiRIT.viA","v@M?EAT7G@p<3QE:,I[G","(`jkPo'WFE(M%Q?t~@<}","g)==Uk2okwGL91k_Xrc2","^*7yAxI,Ie:6Blm[q|lr","?`hoR8r3KTKNv*IggQV;","93$3]vWVAk^:yarHDeaP","ShLK|Cd&omm@0uYsKQ$*","qA>a{Cuiv))Y'gGz1s$c","vmt<>{g&}\\Ap2cp'B&kj","p@I)%)`JsEVAgjmKvcyg","#CYcgWf,'+f,uypVMvm\\","zZ0>2I89+gB`9}f\\xsVt","WZB~8I:mWpQqHukI$k|T","c`4/y1F\\>;J)a0zt^<C\\","Y;LWQ;15;g{/k,wFHCL?","Y3vK=O96fE7qGU^ZM((I","P);j2^Sem~p^**%Zj'(n","8N*8[J*Q.,o_MOtUzVIq","DwbzWP<vIL9+g?{AJVqb","wD("])))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,⟨a4,W⟩⟩⟩,⟨⟨d9,⟨a0,j⟩⟩,⟨d1,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,⟨e2,b9⟩⟩⟩,⟨⟨b1,⟨b3,n⟩⟩,⟨p,⟨L,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨a3,b8⟩,⟨b4,⟨A,c7⟩⟩⟩,⟨⟨b7,⟨b2,B⟩⟩,⟨J,⟨c8,r⟩⟩⟩⟩,⟨⟨⟨n3,⟨C,s4⟩⟩,⟨d7,⟨h1,e0⟩⟩⟩,⟨⟨f4,⟨j8,n9⟩⟩,⟨f6,⟨g8,k0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j6,n6⟩,⟨ubc,⟨ubk,ubg⟩⟩⟩,⟨⟨uhH,⟨ba,udU⟩⟩,⟨ai,⟨aj,plusred⟩⟩⟩⟩,⟨⟨⟨aS,⟨aU,aT⟩⟩,⟨aV,⟨aQ,aP⟩⟩⟩,⟨⟨aR,⟨aF,ak⟩⟩,⟨aI,⟨aD,aO⟩⟩⟩⟩⟩,⟨⟨⟨⟨av,aK⟩,⟨aN,⟨aC,aw⟩⟩⟩,⟨⟨am,⟨aG,aA⟩⟩,⟨ao,⟨aJ,aB⟩⟩⟩⟩,⟨⟨⟨al,⟨aL,a_⟩⟩,⟨aY,⟨aX,aZ⟩⟩⟩,⟨⟨be,⟨aW,aH⟩⟩,⟨aM,⟨aq,ap⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem KaI (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nr k l s a d o i b yy P R H T v)
 (aC:g₁=0\/zd=0) (ai:(g₁-zd)%2=0/\g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64<=Pay)
 (sec:ℤ) (secMore:g₁%2=0/\zd%2=0/\g₁-g₁%4<=sec)
 (ak:J5s d g g₁ P)
 (aA:e=1->i=0->∀ j:ℤ,o=2*j->m<=a\/2*m<=h)
 (aj:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=u2m r pr (R-T) (by clear*-rootLoc;omega) ak aj
 have use70NrFourthFlat:=u5I r pr (by clear*-rootLoc;omega) ak aj
 have use68NrFlat:=u5H r pr (by clear*-rootLoc;omega) ak aj
 have use71NrEighthFlat:=u5J r pr (by clear*-rootLoc;omega) ak aj
 have use65nr:=k_w r pr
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
 have aB:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have aD:=r.data.second_wronskian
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
 have aq:=r.par
 have r31:=r.s0
 have al:=r.ke
 have r33:=r.boost
 have aL:=r.h0
 have r35:=r.hc
 have aJ:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aK:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aG:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,ao,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>aA en iz d
 have base72:=K7X r pr aC ai (by clear*-rootLoc;omega) ak aj
 by_contra! bd73
 refine a7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aL;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aB r18;omega
 ·clear*-aB r18;omega
 ·clear*-r13;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aG;omega
 ·clear*-aJ;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 aD r41 r8;omega
 ·clear*-r18 aD aK;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tw;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-al;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex na nb;omega
 ·clear*-ex;omega
 ·clear*-al;omega
 ·clear*-r26 al r0 r11;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-rootLoc ai al aq r18 ao na nb;omega
 ·clear*-rootLoc ai al aq r18 ao na nb;omega
 ·clear*-rootLoc ai al aq r18 ao na nb;omega
 ·clear*-ai;omega
 ·clear*-r20 r8;omega
 ·clear*-red;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r11;omega
 ·clear*-;omega
 ·clear*-aB r18;omega
 ·clear*-r7 r6 r13;omega
 ·clear*-r7 r6 r13;omega
 ·clear*-r23;omega
 ·clear*-r27;omega
 ·clear*-r21 r8;omega
 ·clear*-r21 r8 r10 r9;omega
 ·clear*-hh;omega
 ·clear*-eu;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-tx ty tz;omega
 ·clear*-tu tv tw;omega
 ·clear*-r0 r13 r29 r27;split_ifs at r29 <;> omega
 ·clear*-aG;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r8 r12 r9;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rGG secMore ai;omega
 ·clear*-rGG secMore ai;omega
 ·clear*-bd73 secMore rootPaid;omega
 ·clear*-rootLoc secMore ai al aq r18 ao na nb eu ex;omega
 ·clear*-rootLoc secMore ai al aq r18 ao na nb eu ex;omega
 ·clear*-rootLoc secMore ai al aq r18 ao na nb eu ex;omega
 ·clear*-rootLoc secMore ai al aq r18 ao na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrSec273
section ProofsCompanionNrSec473
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ubP
set_option maxRecDepth 19000
private def bKB:=tree85 WD (fun i=>[JS,JT,JU,JW,JX,JY,JZ,Ja,Jb,JV,Jc,Je,Jf,Jg,Jh,Ji,Jd,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz].getD i JS) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(mA8),(mA0),(mAj),(mAB),(mAJ),(mBi),(mBz),(mBy),(mA),(mS),(mK),(WS 14 7),(mF),(mA6),(mAW),(mA3),(mAQ),(mCG)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 6 5
set_option maxHeartbeats 280000000 in
private theorem ab {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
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
 (a9:0<=2*o+4*g-m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b1:0<= -a+2*o+i+y)
 (b3:0<=g)
 (n:0<=yy)
 (p:0<=k+3*i+T)
 (L:0<=1+4*T+π₀)
 (d6:JbM a i m π₀ e)
 (a3:0<= -2*l+4*i+3*m)
 (b8:0<=2*a+2*i+4*R+m)
 (b4:JbD a d o R g g₁ i e m)
 (A:0<= -g\/0<=a+2*d-i+e-m+4*g₁)
 (c7:0<= -k+2*a+4*R-4*H+2*xr)
 (b7:0<=k-2*a-4*R+4*H-2*xr)
 (b2:0<=l+2*a-o+4*R-2*g+2*yr)
 (B:0<= -l-2*a+o-4*R+2*g-2*yr)
 (J:0<=a-o+2*R-T-2*g+uu)
 (a8:0<= -a+o-2*R+T+2*g-uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:0<= -a+o+yy-R+g-zz)
 (n3:Jce xr yr)
 (C:Jcf yr uu zz)
 (s4:0<=rA)
 (d7:0<=1-rA)
 (h1:0<=rB)
 (e0:0<=1-rB)
 (f4:Jc7 uu rB)
 (j8:J88 g)
 (n9:J88 H)
 (q9:J88 rA)
 (f6:Jc4 k i)
 (g8:JbJ k o i R)
 (k0:Jby k o yy R g rA)
 (j6:JbE k a g₁ rB)
 (n6:JbN k d xr rB)
 (ubc:Jbw a e i m k z)
 (ubT:0<=1-i)
 (ubk:JbP e g₁ o d)
 (ubg:JbQ e g₁ o d)
 (uhH:J9R yr)
 (udO:JcK a z)
 (bD:JbR R T)
 (udU:JbF R g₁)
 (ufF:Jcu yy g g₁ rA)
 (uzC:JcC k xr rB)
 (bu:Jct yy g g₁ rA)
 (ai:JbS g₁)
 (uce:JcG a z)
 (ubb:JcH a z)
 (aj:Jbx o g m i a R)
 (plusred:Jch g yy)
 (aZ:0<=i)
 (be:0<=e-i)
 (bj:0<=1-e)
 (bf:0<=a-z)
 (bl:0<=1-z)
 (a_:0<=2*o+4*g-m)
 (aY:0<=k+2*i-m)
 (ba:0<=k+2*i-2*mc)
 (aG:0<=2*mc-m)
 (ak:0<=1+2*d-o)
 (aN:0<=2*o+1-a+i)
 (aF:0<=2*o+y-a+i)
 (aW:0<= π₀-4*m-4*i+e)
 (av:0<=g)
 (ao:0<=1+4*T+π₀)
 (aL:0<=1-y)
 (aQ:0<=a+2*R+i-mc\/0<=a+2*R+i-o-2*g+m)
 (aU:0<=2*a+2*i+4*R+m)
 (aV:0<=1-H-i)
 (aC:0<=e-H)
 (aS:Jb5 xr k H a R)
 (aw:JaD uu o g T a R)
 (am:Jaz yr o g l a R)
 (aI:JaO zz o g yy a R)
 (aA:JaS yr xr)
 (ap:J9G zz uu yr)
 (aq:J9G uu zz yr)
 (aP:Jbf e g y)
 (aB:0<=yy)
 (al:JaK i l m o g)
 (aR:J9J m i l)
 (aM:0<=i-b)
 (bA:0<=deepRem)
 (bx:0<=32-deepRem)
 (bq:0<=R-T-deepRem-Pay)
 (bo:0<=Pay-(0)\/0<=(-32)-R+T)
 (bt:0<=Sec+4-g₁)
 (bF:0<=Sec)
 (bm:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (aD:0<=(0)-(Sec)\/0<=(Sec)-(8))
 (aK:0<=(0)-(R-T-deepRem)\/0<=(R-T-deepRem)-(64))
 (aT:0<=(0)-(deepRem)\/0<=(deepRem)-(32))
 (aX:0<=(24)-(k+2*(o-2*d)+2*R-2*g₁)\/0<=(k+2*(o-2*d)+2*R-2*g₁)-(28))
 (aH:JaE R)
 (aO:0<=(0)-(g₁)\/0<=(g₁)-(4))
 (aJ:0<=(-1)-(d)\/0<=(d)-(0)):False:=by
 exact ubP.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  jHC
  (WD 49 (WD 48 (bKB (n75 [">eH^L}:?Z/z<hg7gMZ|a","5TeG6ll>qr*xz}D/x:xd",",Rx(,w|iq#fsOB{^Npr/","QbA%:=ZA)bjTW|Z@v7(k","z1|O9#OKq)8Sad$|9XQ'","Vo8iogh8zHk[Cyt'2R7V","5C*?DD#@s7I@iib&Ww%5","%8)+NZC/l}=(8XsC:PU@","}%T*CS77kbEMbMYkt`R$","Wm:B/#1gdCE#zL%R7^L|","UG$aie||1\\r.qGDHf=EQ","TWa\\173h6GuPe%t[rALS","9#mcp{tQ#t18#7IHO79f","vpCMhvD&.mE`RD'5z5'|","Jz|~HnmE|ySp,^R1?.:.","Z`Ye2(RAKn]`B<A~\\FH_","5;bi@D~efOVps?ybl0\\c","^tHxW>$ZZJoM#We$ISSP","7Qe;eLGj[&)2@\\vgHj~9","Iy.`#3yi6z]j#k65M8R\\","$z#q>D3s}o`V`Pu|ELjl","cG>(n}p1Y%<$7>#n[n/R",":b;<4r3|mq#g|r:<h_Dc","b,}o*gXHG{uuV{Zen8]r","iS.J.hh"])) (WD 41 (bKB (n75 ["Tqj8b5~{>pLVg47[h%Ed","{Ge^w7,~ndXwG9~Pr\\|+","km6({^Qpy;DtZ`nO1\\^%","trCe^Ls@z`bN14vB4qsX","U{X;\\$mYhZ.%Hf+gY&8o",">tLvK^i\\K8@8n?~J=y~}","{/j]&f@_8n^mE7D;{mbd","5sgdiLv>1/l;e_2zvYma","~IRx9AsUh/DFyI6V6^O_","V>%|k4(mb7&0<|469m%s","BW?<#rzFC~jSRK*_|.pu",")xodz#AWLBz[=:ty~d4C","J.)LU.$11Nk#SvmLs$*a","(`>aearbq=0Y5q.~L'^o","*&UxJD0v'kaZHgx&n~$5","[V$V{Fvh/B;p"])) (WD 46 (WD 61 (bKB (n75 ["%7k;L\\}$:58#nJHq`qA9","#NHv}cJ=(3zA|>b$IO,a","V+JXCJKpht7XHfMM_HEV","Rj'I(J6ai\\4<zM\\hF9@[","vJ7qf+kD;zM;mSX88^Uk","urN/R#Ceh?s'A]2;Dd3I","\\0{%f?XFI2a*FH9KQc*P","qQX{0@PT;?]b^$NRSO[a","6?<bq2{A*dA9um^0N;|%","S)#d#^1/#oetHG79>x<&","\\If{V?oEAh'}4L(:ciEn","0z:$ZvWuOP90&f//H>8]","eD7^qo;A0mv{b>n~`*_c","bUp1n]$ORMa`2B*\\.<Wk","w3[^C(]X9)A^'2^=0Z=J","OQ[`;:Y@Grs9~vQiSr]D","+p)<L*@y2L0ZK34(zf9z","yv|mb'hCe9W[D8oNhMJw","/JzlI%|v[buI6gf2zH}b","xj>kjhkE$a>$S2k#VdGY","Gnh6oHdygvtynARe1MU$","X{5DAJRWp#Wy&8y2aWS5","DBIrM4Xh&~j861KU#Y'x","4oQOHHTUnV5s%5U#X1p`","lj"])) (bKB (n75 ["%<ULlr0|eB]co/e>TT>A","T^EH?z]s8WHy3O06&IlK","9n{(GNk,M&$aBx}H`<t~","0sNd9u|HAywyn9nwrUT]","Mt)1$U4/86CU28OITu3,","^VIt<,]8Ux1e>7^x2|L]","@aMH\\*@m8V79iioXtwDq","qBxvx,7}J#N[jbEOOFpx","|Z2#p:6g&Bw*.X)~Rx?c","}JNhrs`.PtG>72wDJL(n","lc1#|KMMyl8>&AO\\efOU","v(qj;l?^W9\\k$2kepNYg","`IG3&\\39=0I%WjCz|gl(","$o5_AE\\VEdmy)bN0)Xa0","xyw6~/`e{exVOK]bBbrZ","X6<IrlTfIteP,U~iF&rl","Ee{FS\\~Oc>FoM#+U?epy","qD9n[M_'&ik9022;8c4'","~bl,xvPkC:IPG.Cs:wi`","j[o4mOQ>|TTF;>@?AQN,",",rFdUu,*~p_9i|$c,.L"]))) (bKB (n75 ["(;)Bsq'0g16U?tYLu6rP","rV#TjX}rLs30^2Y6woK_","[Eev:dcD}0_qZJbf1||m","'f/NmY=7JH%^jlPdo}1N","+;&jcMV~<L6qW)|JTsJ3","GFxV(u4ibldI`2pp1G63","o<E>&^>7D,tCjK:$3l\\@",".*7,qJ:tT|_,18k_6pS0","'PA;9zzNob}R80U)$4,v","y~E*_b_+:V;xp/Ne6}$J","/gg#NU1:GrNVB2N/6M+a","v6;O,2U\\aGR|EQ>]Q3VN",">AD3<O*]BHeVmoLK0Y&i","c|l,;<tBf0l#wwU?anZ6","Y<1?+Q?9/b}<_Lt=2'J9",".(gh:xrcv2%lLRj2&WqG","4vN>mc9Kp|ncH8cskakC","biMWlJRBvKkySt7>Lq6i",";zd(mrI;w`|vL5rNt52D","BxzOrs>Zl=b4V_=+x{e*","fQ3`;knuZ\\{MnsW_y8K;","T5_7qpY|8IK|BLJ].Rkt","%(P|+#HEXlq8cZ@\\D(j(","vt3Gqe6EQbH%f*7AS`wQ","GC~n_E{0WM(APiI7K%*)","PbdM=|5DzR,v*`3[_@Ql","/B}TY+MM>MCqBw?(dKz3","v=pyp8%],+"]))))) (WD 47 (WD 46 (bKB (n75 ["gJjnpFUlFpu}ou2]R'<N","S'3_EkSEq2JgubCWobKs","JL]Q^0<57P*z~5#0(K8C","<Daec]nAM7$(<auq{{"])) (WD 36 (WD 56 JS (WD 22 (jI 533908 0x405e0028fe2e024006060c040232001cc11393fc84acd56) (WD 26 (mA3 0xe780181c6643a07ce4ff90d4bc616) (WD 64 (jI 664724 0x261d841fcb382710170c302026c98433c15383f9f42a9f6016f) (WD 48 (bKB (n75 ["'\\+?y+</Q4hn9Sy4J[xK","^2Ls7=~%d>Rad5E=n[^p","`N.+V'ob~*7bCt[j1tEP","9wA,mT*4qLn'}RpFqU&J","UmrI|LJ~cFh8j,FVprQI","Cmoo&&E.I=EW=;k$^_B6","CYJSi@wx%6vfBh^cR:oy","D`[i,M}aeX}GjuUuiXck","kxSsE$nka(5xz\\CD=#AX","8W.K{tz5J6%+Y;I0wMBs","nIe?PsffG4JV_oEf|ESB","4=|71[B0yPoNwzK(^<>C","@1x9xxBP%4D`x6/|<\\'S","0DuuDA>\\k`)0W3r\\TGIA","A:V9N:O_Z}\\>*}H)zvfh","3LEi{OQG?+r]2NZm\\zdT","K5B;2f~77igBc}S~x~#m","TSk7l9u.|'3@$i'k{G2v","bF0agfy'7i&^/$4r7'jL","'6d6IhMAE0hKf#wV6O_w","}r?Y<j@hmA`0h*<f^&PK","L3;9r?+x+Q\\pVdC$pmEQ","^gu5$d~ExQm@?c4Tu3~}","lw^mtMLi*%T6&B8lK0Y|","b>7lW.13FZ'cnfQ|*r)C","sS_}l7tl[ulNkMGc;$H*","=s#l,jeWGrIDX?^t}fMX","GLtVEGgVOYPmnI5`b$:W","h<@GqAPatuH+MVUm2DYc","B8`4j'oS&9BrIY=yeIx=","pSUL+*)%/dCPu[8$VVXV","7>S\\FHDf/P`D$4EiHl`X","3K2X+0qx[RQ)yh\\IXI1Z","m;B,I#K3dtrc\\/$tc^xX","@s)BEX=c55MQ6/=pm`VR","V\\<cSr)rL0\\yGUD9f%rE","VP/p:e{M]dLe(;n1d<tt","?@@fX9[)y_W+p)>T3|</","%KCs1A}h,*%40N(VnB<)","Tf5z~Y?ou]#zHxhRZ;JJ","z||rW/WQv8exq2En*7v'","V;V:<}^$m5sDOoGyeWy.","Z$Z8{7S#u~Q*ZJMzbuX5","`8d.P}Jf[>F/mkx<jA8s","emTK9F_o0.^9)s|E4^sJ","[H9:5MP#7,]/P1R?|0K`","QD1av4diTSXb|TE#GSns",",<lzT6_FuqTs3L`1PYlj","}oOcn6Pd+0O<|X~AWTAg","od8FTa_&`QL:$5C%uy^w","BIk'\\%/7rC_l+lx#(bZv"])) (bKB (n75 ["*_xm}q_Cs<_n@cQC'&t$",":CTv;=C3Hpt?z*ij`e6w","oTaBXus}Ni1S{#0tT13g","KpG}_8;j7|8$GdiM*I>5","WFLhDf?}JG#wO>0/UcP)","89RX?}^wg:J3q<tOt\\~G",",l]QK}[y5{p)2H%XX\\YZ","zC*d7sd4^<QO`]I6IW#3","7Hn@}E,%_g*NLM.G@P5W","=6.*}Y/fO\\f^QnEs1`_:",",@sr>M29wcN_k'N2]%*1","{O$$x^Uy./#.^8t_Z$K5","I[i\\0iuD#v76{maxtEIF","*'k>4rkkRRmHAC]TK)i'","E=LWWt@>at5xelTb6~vr","^D_JZn`0inI{el+}|Jj{","q_+~8(t&klFJt<FiEO+p","u/v6t1M7JzXIVHsS,gO<","ZrsxyeNI0yln]>iw08H@",";/Clqdu2#uV'^pT<B']c","=AkY|%0iw]wFau\\,f_*1","^[DM3`$?/8#A_Ao0;_OY","cfY4m6;&gNC/cYuvxDPX","oc%ab]QB,q,P$n#wQ2zo","8:BRG@gm;SfuhpEM\\]Lw","95Nn2m,\\Z,jAxH(Bg^wJ","#VNj^:wvc|'9E=nL\\r(N","$)GNdbWbIo<DOl$'vGR<","IjAzylnB~"]))))))) Jb)) (WD 46 (WD 36 Js Jk) (WD 36 (WD 56 JS (WD 22 (WD 90 Jv (mAJ 0x405b05d011001090d081a8fe85d38d96)) (WD 64 (WD 90 Jv (jI 665232 0x260771c8e3013220098898a805c70697f4ce1f2719b16)) (WD 25 (bKB (n75 ["BI#=]1(yc{po'+&Tx3&\\","v?c$vp_Amq.;UOBN3W7G","<pH_:w.LBB2tV(t\\|>&i","GH$q/A:p(H[&POt^Hb7c","ZX)V0Y34%/52CEh*L`:a",".\\)V3$^NG2jSGTs./8~=","'iK+=tdDwB[8nP^$8dT\\","0j3khhfV/}aaAhK?qB<1","/S3RC]}E@s+fl|Z_?@t<","7<)CC^<UXl/+}yjg&Y^e","^:v0<`C3zVC(5qOBh$Xl","*aTff0J&'rDf6&=_}i3R","f$R8H@?MQ~U]?b<T?Pns","$ai0oTwbhO[)#7X_}}(s","w}%9LXsL'|\\&)fqfMKBr","^zKU\\\\@NmW.Dm`;#FOM_","n16_)C#^n[lHet~0nANa","HlOxmwD}<Mpo4)r%299p","^M7B<_*[ZLJMb:pYgUva","H=6Q'Bp(b6AFfM\\rEXdz","%ne`N[ta/MEQ.9}50vFk","/9S2ERxi=Xp+q%i<X&#(","DNUf+%;k9DV[Z.MJ1A/)","R*%dt]EVCio"])) (bKB (n75 [",WfcJ+7'K9;UdW4Xm1P?","e[HuvgxsO8capjEKeQ}x","i3Q4Yfgu1S:Epd^i^bA9","1R#=BVafp4eC=F]LZ}8X","T3Ij=dd/vjLP2jyyI7Ii","4q5i*YhtRr&/D'5Q|'iq","rRK3p9B1IPY}2yQb]OF#","#:*i,:Ow`tqb_O*EEkwS","cU&hspagCB}*0#{zHD~u","E\\MkrM[wT_6''nAm6C63","Qto9d|seDYcx</pO_*&]","f}426Qn(CWgQ~tnW)>U2","C%y4kNc|8LV>s|0~tgA9","~Y?ld>76O+i}k&&,APES","iEc~BJ?#0o$xiIM+A=PC","3gTPTQ@LEj[NmED30/YU","|I('<){o|ke]*]RAQ0g=",":$.~e*|./5^7<p1>gE\\o","Mfq(u3Q?^J2Nl&GZjD=m","on`.IZFeK6w[lM(X=om9","O3HrUikWR)PYp%b*?A/r","S{6KK=LL[mH=gLYuPS8{","QqdLirw@2LxcL\\[A+^H5","I2pabTMlOKBgi(|,*?h1","XZry;=`zCJY2G[g|F)bG","1]CoH.'jWkC34VG'<eN*","5(?+I1.Q_g?`1=]ypq}/","O])iYwjTRQlp5J:%<eZY","GjyR)wC\\$]regbt6q{5=","IW}k?M2};ATxg[r[VwD>","NVc4^:C7'|uKJ:%hy=u1","q^I|)2vF.sv9:Vc,k9O(","&z8sw{hhWFu{Gn_kqHGn","}*>a<Ts`6)SCkgJN3~p*","%PQ+[^b8gcdw=DuzuVIb","J"])))))) Jb))))
  ⟨⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨d0,a4⟩,⟨W,d9⟩⟩⟩,⟨⟨a0,⟨j,d1⟩⟩,⟨⟨N,d4⟩,⟨a9,Q⟩⟩⟩⟩,⟨⟨⟨w,⟨e2,b9⟩⟩,⟨⟨b1,b3⟩,⟨n,p⟩⟩⟩,⟨⟨L,⟨d6,a3⟩⟩,⟨⟨b8,b4⟩,⟨A,c7⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨b2,B⟩⟩,⟨⟨J,a8⟩,⟨c8,r⟩⟩⟩,⟨⟨n3,⟨C,s4⟩⟩,⟨⟨d7,h1⟩,⟨e0,f4⟩⟩⟩⟩,⟨⟨⟨j8,⟨n9,q9⟩⟩,⟨⟨f6,g8⟩,⟨k0,j6⟩⟩⟩,⟨⟨n6,⟨ubc,ubT⟩⟩,⟨⟨ubk,ubg⟩,⟨uhH,udO⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bD,⟨udU,ufF⟩⟩,⟨⟨uzC,bu⟩,⟨ai,uce⟩⟩⟩,⟨⟨ubb,⟨aj,plusred⟩⟩,⟨⟨aZ,be⟩,⟨bj,bf⟩⟩⟩⟩,⟨⟨⟨bl,⟨a_,aY⟩⟩,⟨⟨ba,aG⟩,⟨ak,aN⟩⟩⟩,⟨⟨aF,⟨aW,av⟩⟩,⟨⟨ao,aL⟩,⟨aQ,aU⟩⟩⟩⟩⟩,⟨⟨⟨⟨aV,⟨aC,aS⟩⟩,⟨⟨aw,am⟩,⟨aI,aA⟩⟩⟩,⟨⟨ap,⟨aq,aP⟩⟩,⟨⟨aB,al⟩,⟨aR,aM⟩⟩⟩⟩,⟨⟨⟨bA,⟨bx,bq⟩⟩,⟨⟨bo,bt⟩,⟨bF,bm⟩⟩⟩,⟨⟨aD,⟨aK,aT⟩⟩,⟨⟨aX,aH⟩,⟨aO,aJ⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem KaJ (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nr k l s a d o i b yy P R H T v)
 (aC:g₁=0\/zd=0) (ai:(g₁-zd)%2=0/\g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64<=Pay)
 (sec:ℤ) (secMore:g₁%4=0/\zd%4=0/\g₁-g₁%8<=sec)
 (ak:J5s d g g₁ P)
 (aA:e=1->i=0->∀ j:ℤ,o=2*j->m<=a\/2*m<=h)
 (aj:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=u2m r pr (R-T) (by clear*-rootLoc;omega) ak aj
 have use70NrFourthFlat:=u5I r pr (by clear*-rootLoc;omega) ak aj
 have use68NrFlat:=u5H r pr (by clear*-rootLoc;omega) ak aj
 have use71NrEighthFlat:=u5J r pr (by clear*-rootLoc;omega) ak aj
 have use65nr:=k_w r pr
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
 have aB:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have aD:=r.data.second_wronskian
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
 have ao:=r.par
 have r31:=r.s0
 have al:=r.ke
 have r33:=r.boost
 have aL:=r.h0
 have r35:=r.hc
 have aJ:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aK:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aG:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,am,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>aA en iz d
 have base72:=K7X r pr aC ai (by clear*-rootLoc;omega) ak aj
 by_contra! bd73
 refine ab (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aL;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aB r18;omega
 ·clear*-aB r18;omega
 ·clear*-r13;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aG;omega
 ·clear*-aJ;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 aD r41 r8;omega
 ·clear*-r18 aD aK;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tw;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-al;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex na nb;omega
 ·clear*-ex;omega
 ·clear*-al;omega
 ·clear*-r26 al r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-rootLoc ai al ao r18 am na nb;omega
 ·clear*-ai;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r20 r8;omega
 ·clear*-red;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r11;omega
 ·clear*-;omega
 ·clear*-aB r18;omega
 ·clear*-r7 r6 r13;omega
 ·clear*-r7 r6 r13;omega
 ·clear*-r23;omega
 ·clear*-r27;omega
 ·clear*-r24;omega
 ·clear*-r13;omega
 ·clear*-r21 r8;omega
 ·clear*-r21 r8 r10 r9;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-ex;omega
 ·clear*-eu;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-tx ty tz;omega
 ·clear*-tu tv tw;omega
 ·clear*-tu tv tw;omega
 ·clear*-r0 r13 r29 r27;split_ifs at r29 <;> omega
 ·clear*-aG;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r8 r12 r9;omega
 ·clear*-r3;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rootLoc rootPaid;omega
 ·clear*-rGG secMore ai;omega
 ·clear*-rGG secMore ai;omega
 ·clear*-bd73 secMore rootPaid;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
 ·clear*-rootLoc secMore ai al ao r18 am na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrSec473
