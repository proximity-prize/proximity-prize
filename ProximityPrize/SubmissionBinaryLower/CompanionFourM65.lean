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
section ProofsCompanionFourM65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def a9:=tree85 jP (fun i=>[v1W,wxF,wxG,wxH,wxI,wxJ,wxK,wxL,wxM,wxN,wxO,wxP,wxQ,wxR,wxS,wxT,wxU,wxV,v1X,v1Z,wxW,wxX,wxY,wxZ,wy0,wy1,wy2,wy3,wy4,wy5,wy6,wy7,wy8,Jps,wy9,wya,wyb,wyc,wyd,wye,wyf,v1Y,wyg,wyh,wyi,wyj,wyk,wyl,wym,wyn].getD i v1W) (fun i=>[(wE),(wJY),(wCS),(wI3),(wAy),(wCb),(wEF),(wD3),(wFM),(wHS),(wAk),(wBA),(wFf),(wFU),(wBT),(wE8),(wDB),(wFR),(wB4),(wQI),(wDg),(wA9),(wAh),(wNJ),(wKC),(wDU),(wAm),(wAT),(wGU),(wSf),(wMS),(wSt),(wMc),(wD9),(wAb),(wM),(wAU),(wAc),(wAF),(wJE),(wKd),(wMu),(wBg),(wAw),(wBe),(wBC),(wLO),(wBs),(wJ4),(wEo),(wFu),(wD6),(wJ2),(wG8),(wD7),(wE3),(wJ3),(wJH),(wHd),(wDo),(wKl),(wGM),(wDH),(wJs),(wI6),(wHn),(wEK),(wJ),(wBf),(wFk),(wBB),(wA),(wLK),(wCu),(wCF),(wMI),(wa9),(wD1),(wHr),(wBO),(wGn),(wFS),(wRT),(wAs),(wGA),(wFQ),(wGo),(wG1),(wAl),(wA7),(wJ0),(wWd),(wBI),(wGS),(wAV),(wB0),(wV9),(wSo),(wDq),(wI2),(wHy),(wCA),(wKq),(wKA),(wEP),(wIi),(wME),(wD2),((fun t=>jD (t%268435456) (t >>> 28))),(wEO),(wDG),(wT),(wBj),(wHo)].getD i (wE)) (wE) 6 6 7
set_option maxHeartbeats 140000000 in
private theorem ai {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG:ℤ}
 (w:0<=i)
 (D:0<= -i+e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (b3:0<= -H+e)
 (e0:0<=a)
 (y:0<=a-z)
 (f7:0<=z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:x6B o g m)
 (C:0<=k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<=1+2*d-o)
 (b6:x9r a d o i)
 (x:0<=g)
 (f:0<=yy)
 (J:0<= -l+2*s-o)
 (p:J6F s l o)
 (p8:0<=1+2*d+i)
 (a8:0<= -d+o-z+i)
 (u:0<=k+3*i+T)
 (b7:x7U R e π₀)
 (b1:x6X T π₀)
 (S:bZN a i m π₀ e)
 (h6:bZm l i m)
 (c1:x7r a i R m)
 (f6:bZd b m k i)
 (ao:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (c0:x74 a o R T g uu)
 (N:x7X a o R T g uu)
 (h7:bZ9 xr yr)
 (Q:x7Q xr yr)
 (e8:J7n l o T g yy R)
 (g3:Jbh l o yy R T g)
 (b2:J6C l o yy R T g)
 (L:0<=4-R-T+v)
 (a5:x_m k l s a d o z i H)
 (h:J59 k l s a d o z i b yy R v)
 (b0:0<=4-rA)
 (b4:x_t R T v rA)
 (g0:J8o R T rA)
 (U:J4k R T)
 (n4:J63 k z xr)
 (e7:J4G k z xr)
 (am:J5j k s a d z i v)
 (av:Jbg R T)
 (uAHE:JeJ g yy restG)
 (ubW:xvs o d)
 (ap:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (uch:J8c d uu)
 (ueu:J6e d uu)
 (uxC:J7x d uu)
 (plushirestG:0<=4-restG)
 (pluslorestG:0<=restG)
 (aq:bZO b a k R)
 (ubb:bZQ a z)
 (plusred:0<= -g\/0<= -yy):
 0<=4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG)
   jF5
  (jP 50 (jP 37 (a9 (n75 ["t|R0#xd+j1K_6u:}St8L","*?9n09aC\\h*Ou~5:v_BJ","~SsVl&je<<zkA1Jmo4Vs","qXQV.i]ax(AP[QK6wSt:","M1K4Mlp7%/X;K%ZvuLj_","MuW_Q/QpnNb&i}L;*M~J","Pa%W#O&wBmM\\>>Q(O719","B5(>/iY8POolk7c~tSJz","d9h^,$~)/#DI=:Xmj3fC","XYR'SC/q&_Y4tRDSv.'~","A'uiNfF'<^x}.Qv'5vn`","#kBA7);<i:=ze^G#hde5","OqS4CwQw\\?vyR;tl}0)f","BTc.zKP7AY;upeHkrM2'","jK~)Nv2'CMS+h0Yc*rkg",":=MOn4kT_Z1,l{],uclg","[s@}E;zO([2)gm,0zeYq","r8YGk3h%An95>Tp=#rAh","CFJ9:4::?)#nhnJ6NO[U","c}ItSn&M#7olgB{ahO%c","H<6VNDrk#oO0(#LB$XbH","X)1W&nHhFd4l}7F{,{gA","F}:+D#E3FFa[Th#:;#Qp","/@NXsD_Om?7,<w$W{X(N","ShEMu\\JRG[$]Fc#2/0tp","<2lr`=O:J?Z.kv_w1<C0","+:,3<nL83q{x*qD;tCu,","%Y%A/;iqcv<JuTpjo^Tg","S:Lps&_co[H1tgl@iO{g","R#OsAeiG7$N<&gv<0dgZ","2tJxR+1C.yQ|&N@%'uQ0","DU,i#{8UaG;PQLyMTNua","q+Rs&~d&xylaDP@~O["])) (a9 (n75 ["(jgb]OI?&C%48qREp;__","]@4669QG~#$TfPFVoh8r","W9Z[bHOthSv\\l/5+U|mx","8\\P\\:hQ:bAPbV'Cb33h+","`X,:&r>ieF<%4~x#:h,8",",zvyCiV[CLegY(o/Aghu","+d~~d2#>JW+:P^:>p'IW","}LnD/;2NLI%&xgK|]sH^","Yz?LZ~YnDNJrJ;t(3UJ^","fqB8mu_\\MCOUnqFh7yX=","cL7U8bbDB9yr+lX>v7HX","M)VS,2^wkKXi,758>haO","+nfHfp>y&BF7_p5QC0(Z","M[MJJjTH:Zq.wX)?[r9G","q,6p]gCJ[naqbp%F;}95","^AW\\Rg'F%Yhd:U#1}*C_","~MQcSx]ZdH~t'&ZWd_TR","(2<$w<0CdID2tR\\c8]Fw","</hdB1xu<8#GgB<C66RL","+L*^DSLv+Y,d{{k(*EBt","MA6*6XB8~\\`\\(cZXID^}","&MB$#pJ^Pv;cQjnqY|jS","xo]^7N_~Q+&{Q%@~dCd2",":EEGuwSlNDy<4d$Z#Mu[","z,bp5TH#mT6t7D\\R#;dN","~h)9w+W:d)A,a,?*\\*OP","nkRk\\$nUCI&Vr/TgrKBC","eC[rFJmX$qKtCvV66)L{","m[&2;`={&dOy)6+KiK@w","A+&k/)tmaz8`X8P3|+4?","$80NN?RSh_~e%4ttQ@Y>","0[7Rf'L4JsN@&JWjK3X]","w92k~xOsI#pUG5%c|>}2","Qc.%(/D#_AjGc99|Gqg\\","mE:CRVt$\\rI`zD`QA<LE","a:*]fVO*%Vr5)'D'zQcV","W#,GXdUITBXTIXB3zW^Q","h?|=z:rFsN3CJ5B6+S9>","*7R@J0alLPr60Nd,QOBx","PNb}`sav^4VqKDbz3uPn",";B@dzbQYf|d7wm=*o6KW","'avix5JM+{=4RIz^@EpU","z;,"]))) (jP 54 (jP 44 (a9 (n75 ["Kw@qY1Y)4:*}^m@UvFGF","$1Y][gx5B(]dd>Dz|#P/",":%4ld{`H&U6>'xc^^T#C","=w_8|L5|fN|D;UA*q7~$","nnk:>B@[}tLrRBPZ4M>k",";ov[z`m{UCO,0)RJ\\udI","%9~~p>&,pTXTa[U7iSB0","G[$yZ/#s+24a]{uJL0Vr","n[|CS_Nn3\\>QZ&MAQ9>e",">CpJWjmgf|&?mkHYqwvt","=>Aww*k4~Gi{PY#aRF;i","mC?q91Rm8Q(M_`j'eVZJ","j7rc8j~b[4xZ`oK@Uyl$","lpSA^c,sUFVx%@NgxgVO","Z6Dtd.<R_AH16*z`YFjP","31bF;wIk3]nO6'0Ig:{:","YzP~'FmDGrCOVx2cNXt~","&o9R#/&D81@V{BV;?sl^","ST3[NaAtjY~]2/Mua*pz","K8{m6?Zn6fe_KR1U*M3V","PfT:tL`Ll}`B0Mj/u8\\X","gr%Y^<~m6:Mw#dXe'2~Q","%%D^]Vy~J@fm_0EOeJX'","e)jdg0ZBSN|qVgUHz#9P","#YvWY2<$rQ:IQF?9$Rw(","KU*$8l#}&xhnxhG)0ORJ","\\y]NIHJM|J`_OQxj8L*F","%kq<PbE'pKKhR;tOK^n~","H3owvf_=sgcS#l`;_I]g","qo{l2k\\\\4pWn5Eul$YCb","YBwVlvX9}K1H]Cmt+LT6","Hl(,=1Aoe@D4VOBhC^k$","aSff&etj[6:WpvMrU_&`","]eX/<q5eesGFtkyTvdDm","_LOy]^Kr0=^%m\\\\n$L5W","}Ila;F..@e`87Y/&nzGg","9<~)hq+5A]:P8%fa3plO","9sRKRUp7C%jwm/:@)Df|","6BCcs6qi.KWD6)l[SDky","\\BR~**o~ZEO)sg}=>r4f","<:Q50#YUt}C)?[Q:*Hdj","/\\GpxTtCS:s/>tIgZ{?T","I|v3h2S4[cTO)A>ZB+;*","5p<i):'<T}Df=@SR(z19","oT3"])) (jP 56 (a9 (n75 ["'MQj^(b[`3kZ7B?u/jP","Nf%9{d}/F`}1a#&e}[^","|c[?=FHZC}G\\~vv:q^x","65moLSq%U{@XIr3,mYq",",Sf6#2wlGGM^XH]Bn4J","#*`3?~U=5pWhvlL1a3_","`]h;,)1/sYKoVk4W/rO","&)]HYIS5|.6GLG&qhpQ","R+X6$u3;:]3SJ|:'"])) (a9 (n75 ["'uGx()ES:R0~NwQP.DUn",",8dlS*GqY.[l),B>zGp~","c6'exxv@P[*j}mG$@f#c","mZ]ew5|Es_@l}3\\^M@eL","q/D4u)X'P(/=%(\\~@cZ_","dutj`&Z%vaS(VL2Cb0Ur","W[\\ihs'5sra1p&}Kf\\MT","}80)$k\\]Ujj3T1489ZXt","mtYlhS(SSJnU>WQdhO:6","2BGL]xEhW1[fNF*@>hYP","K=.&#gbkBxBX2dPJo66]","4\\cPhc$3bo#@gVg}vDB7","G:qL@LCD?z.5%~M\\8Zp$","Q+/izfO29AXxl{Wn>4:y","pZR8\\O2KFy}eL(%OW#h5",":}>|4tbcZTx]IribqXpf","s6exh7xbO@)h.||ivAgi","8CJ__NuiLTLa<yMu5fW{","N%hDv(C1}/Orr(|n^ftM","GiqbUj@^>P\\1%f@Z\\'.D","eVL7nQ]iDG(lmH77ek]5","ngMcJ+_*X8K1KBLZ[|r'","cNC?w0buv0|[Q*ogqt)u","t,G+~ra@WF$xnRQ6].]F","RE<)XgrZ+D@pI$YsVA^,","(p)ll[<zy~J|H9;(2]TC","&%^zliVT^|ysFU?uikR`","L\\Y9r?6,[5`z7oIY\\SFn","P(`4g[6C(46k~3POz|Jm","*mIlwtmyo6@?1zvG>ejG","g<U@}69Iu}IdSXcY8f[H","cDUx?z?eQF}n0JiQA&]K","/k|)nO<wu=*R~8kY9Lrq","(pED0d|vON'.]0>B,GWo","D?]Pcebv)`,qGh}s&Q]h","H1;K$UR>}O{>zGs/UtAW","D{s%0C`@v@@O)zYEf#/8","I2$#N%r_{nv79<~Ci3Ku","b\\.|}b=~|WNQyFutSe2J","x3o`$|W4(jcD0t+0gkg3","jr~.j7l#^=~9,>[gLT]v","oF`9R37]lI07.n,:^hgJ","66:~(L`BmY8ko>W*oWQf","6k/{<&72{KJ=<v:Z%^'Z","Whly'&On$9s^Q#Vl?^=d","EXUUpuD;1j]XDSG>(?{{","7LV]u:K_kl^.'2rmPqw5","xT.@OFUs39l7g2n,g9cY","`B`geQFMRr<Gn.Wc%*>c","xN^9,cszD<]f*1H]N4r'","&.T{.B>&j;b,uR;,^I{X","9@R3Q<5.mlEkbQ'i;[Sc","9Cj>(f|Bf(PLKe}d`8@h","*&G:9}kQA<wQM0WcwHbK","zmt<<?wb(|x6e)a/J[OS","I,;kTl'Lp<a6#?uz.OHP","lG.H|A*v>]D*}fshI(=_","m;CNJyu&iVi$4b2H^fzh","Np=p1d({O8po?xAu939g","+7?GZ38|1uvlG+L.hWd|","DAjDxp~\\"])))) (jP 47 (jP 18 (a9 (n75 ["*kG[{1&N2_,BgwPL;c:","ApfKZ_M(EB3J)d$6c#N","wF_|z*#b_*~QS'`}YNE","l/S\\>,s3[8XV8SWE2z`","d=x`is6.tY]]^yJ3&oN","#%q<aJ5`\\fG+I]^.#Jr","{6[0%1QV:PEn]hUJf($","7;)vL;bM)9pC=~o6>ch",">_@46$tJ{JidMLlQHVK","9Z?=(by_LG?sM,My+"])) (jP 60 (wA 0x878c6a) (a9 (n75 ["5YuR%zHMmv7T#B>/,v$I","OMc4Jj{shRx#|6hj/7XI","hqd|*O`d%eD&PCjh,BnL","`b,xRF5si`F^q#oLVJ6~",".4@{=u,g(g8rlDHl\\RjS","P1F,8;\\2+z04>>x\\f3`x","|})neSyWuN=.Q|AKF~0H","\\ERRgA]U<O2qG.FVYtO;","UIhjS0]MgcK07[+]p)FL",";Jcu*%Qq;W@`*J6sTpMk","l%Y6S1LEz,X.?M=nfyuA","SLnsMX27XwyRgSQXkp_n","HhVjD/Bn$U.YU/Ex48~S","@>M}A1kw4zF&UH@;boO7","vO=WZJe'\\m`0kz}=KcwC","3??bpS%3B+b0DL1T@P]N","@Hm;$U5BbokPHn<Zs:;v","Tj%`})e<Ji~>bjl[ai^e","T#mun5j4t=dHzXr&c?]C","#2DPb.Y\\`@lMip@SspzI","D2(;L%aeq]`Iy4]$il9T","KLM[';e8@80DGCZ~K=R<","Y@eMSeto5{VQ({0I#_FW","&rNKe{Z)?)]QbS{5Re}t",",R/F9WPPE7&$b'^99TX1","'ZASb=6in'38Tnd7@I\\s","T^C[irV{z=AgK}ynrM;v","7'Bgp(1SDS6?JUrm@vN(","v4},e?ZzfnCJ2pz{na8/","H;qoqKW,m{o+&cESp/F%","i17h5BO+'%nS~]=.77WF",")R)G&=pj>a0/}HC)6].I","hquf_(HExYC]zs9\\``'Z","Q7PyhH1id#Ws.[_y7BOt","sK3XLrxad}P&T=>p3'Jf","UoD{#mJIT_/%U|Gqa@yQ","]<~)OysX<xSs#/1F8O'V","%KLT*E6$9N06:PUU7dXh",").1VkWd5VO>b$PrqB%0F","7u8FC3YHlrZfM5n|{Z5,","x=9:,fQy~SA9r~//}o:3","kkxh*D6OL4eV&s4CZr'U","V}1}=gcXHcLxV]@d~fbU","^RC*8Jl>}/a"])))) (jP 62 (jP 45 (a9 (n75 ["&/+yELGl%_%SkJQzAki7","<B%ir_W.^(2^00N5du7K","Dqb)Ht<d<Z0.f\\TKUqPb","5GD*G=2((=Nl[X6H}qrS","Ah+9/]:%)\\A:(}'*`@D]","$%$iJ.+@nC9AjAf&zqTN","^E=ho/(<z=9EgOF4Fw4Q","CN&k0jq9[`?Yaltp|?,X","],,1Q7Ajuqx6*?3dG@>k","2Tmz0/58gA~@u$KTyeJ\\","1pmz}i63smhA<^ou}0fm","+@?4$:2]jv?vGgQSLH#r",">Yfyz.lnKMk9X'uX4Z=E","wRuK=}V2y\\JqkE~~mSn%","#^+p>|9Sv=g)h:K_,d]O","4.u]OoeN~Nx=YlqOTWlh","5m6.vQ[^QL,Zp_2FD(h}","AtkM`]r0uv{8)PmF%L{s","@G("])) (a9 (n75 ["$zz~}[Sq$AJFxf\\~}WwX","*\\7DSq#V:[%Z4SW=v92>","RTRn[|9`4~o@L;Ah)>8v","gO3.wIQ~sO&~[.uWTR/X","#*QwQD|;1RR6O\\MLtAK'","CxcB~2tzMI^%_m/[Lg$o","GlV]5K`A]Oc(Hl@$19bQ","@0%eptrl3y$B&Pc'%Sto","D*D.+tuM_<d'ohRyj~Xf","24\\OJuq<N(J>(bV\\/ue+","&d3xdLx}c(=tNH~RRnQt","RUItZV<s4GAA@^;uc]Mc","A,4W$+KZt=RDEa~.yMG}","k5jb$%B.6:v:mp%U:ZAx","q\\;)&iLbjqYT`0oQzC/)","oOF\\wk+XCh94'YomPweG","&7bKt|Xbgr:R=hqq(^d>","[1DOi+(oSW*N.[;K\\+n+","86TwQUl/5I7uZ0c`)fq~","u_UIq_(%dB2Mku>hE0,g","X5f~%ANFjaX&y47J`6EL","]^?ziL/A[+B@a*+lAG6h","YkoYzwgiA[Tw=tO=v(G5","0t[v_1ejPw7@M]$M5dAU","R8`rwy0VJKyclOkHA]$:","(r+I1z%2[:j1x&DQ]5m?","#LF_~k}c^5mVq`}I]u9*","GEHbA)D5#E7/_KnS^5Rr","R\\w>&TY|zyTSFjQ+05W#",",9%K'v)F%#54K<&BhS+4",")PK&\\*S0|39,;At;T\\`t","cec.__'XN=$Ps&Z&h]>8","iQ)7U\\3GQ>Wb/AMAHN{"]))) (a9 (n75 ["0@#2[0hvR\\:mV`~Jx0Jz","/Bl+3T^)Lau/N15X(81K",":fv@Jl:Qy#gyk&<=K4Ms",".xA^#$+m7Ta.l.G.LT>h","Mb(9mGdaXw@;45(FHWfj","9+&R@9?xk)dsY:_.Dt3a","sar'#@)aqxOC~Qb=jRs)","0J8C3Gt05j=~x)BtshD:","\\*CMivO3QxDuYyAT^C2#",",2D>:3X}FiDZJR]%9Iro","[oA~snP9S/esE{?MXzP9",")h|)n8.,H/M18`,['iVG","w;zF&am:rah33A"]))))))
  ⟨⟨⟨⟨⟨⟨w,D⟩,⟨j,c6⟩⟩,⟨⟨b3,e0⟩,⟨y,f7⟩⟩⟩,⟨⟨⟨t,p9⟩,⟨f3,C⟩⟩,⟨⟨d6,r⟩,⟨b6,x⟩⟩⟩⟩,⟨⟨⟨⟨f,J⟩,⟨p,p8⟩⟩,⟨⟨a8,u⟩,⟨b7,b1⟩⟩⟩,⟨⟨⟨S,h6⟩,⟨c1,f6⟩⟩,⟨⟨ao,I⟩,⟨a0,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c0,N⟩,⟨h7,Q⟩⟩,⟨⟨e8,g3⟩,⟨b2,L⟩⟩⟩,⟨⟨⟨a5,h⟩,⟨b0,b4⟩⟩,⟨⟨g0,U⟩,⟨n4,e7⟩⟩⟩⟩,⟨⟨⟨⟨am,av⟩,⟨uAHE,ubW⟩⟩,⟨⟨ap,ubn⟩,⟨ubd,uch⟩⟩⟩,⟨⟨⟨ueu,uxC⟩,⟨plushirestG,pluslorestG⟩⟩,⟨⟨aq,ubb⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K7V (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .four k l s a d o i b yy P R H T v)
 (av:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=4*k-1*s+2*a+2*d-1*o-2*(a%2)+14*i-4*b+1*R+1*H+2*v:=by
 have ap:=kEq r pr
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
 have aq:=r.data.second_source
 have aw:=r.data.denominator
 have r18:=r.data.second_factor
 have aB:=r.data.second_wronskian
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
 have am:=r.par
 have r31:=r.s0
 have ao:=r.ke
 have r33:=r.boost
 have aD:=r.h0
 have r35:=r.hc
 have aF:=r.tp
 have aA:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,r46,r47,dy⟩:=r.ze rfl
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=av
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine ai (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear*-aq r18;omega
 ·clear*-aq r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aw;omega
 ·clear*-aC;omega
 ·clear*-r47;omega
 ·clear*-r0 r13 aq r18 r44 r5 r6 r7;omega
 ·clear*-r0 r13 aq r18 r44 r5 r6 r7;omega
 ·clear*-aF;omega
 ·clear*-aA;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 aB r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ap;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r40;omega
 ·clear*-;omega
 ·clear*-red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourM65
section ProofsCompanionFourM63
section UnitCompanionEa63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def al:=tree85 jP (fun i=>[v2a,v2b,wyo,wyp,wyq].getD i v2a) (fun i=>[(wST),(wRF),((fun t=>jD (t%268435456) (t >>> 28))),(wYh),(wW7),(wB4),(wE7),(wRa),(wMR),(wBY),(wQN),(wNn),(wBE),(wD4),(wDN),(wAs),(wLQ),(wPr),(wJC),(wGT),(wEd),(wMU),(wZE),(wGY),(wQP)].getD i (wST)) (wST) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0<=b)
 (M:0<= -i+e)
 (b1:0<=1-e)
 (n:0<=H)
 (g0:0<=z)
 (a3:x6B o g m)
 (E:0<=k+2*i-m)
 (b5:0<=k+2*i)
 (K:0<= -2*d+o)
 (a6:0<=1+2*d-o)
 (q:x9r a d o i)
 (b6:0<=g)
 (y:0<=yy)
 (A:x7Q g yy)
 (f:0<= -l+2*s-o)
 (D:0<=k+3*i+T)
 (d5:xKC l i o g m)
 (G:bZm l i m)
 (b3:x7r a i R m)
 (r:J6G e g d o)
 (t:J4S k a R H l o g)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (B:0<=a-o-yy+R-g+zz)
 (c0:x7y a o yy R g zz)
 (S:J5m R T v)
 (c8:xfl k s a d o z i b)
 (j:J6b k l s a d o z i v)
 (c4:0<=2-rA)
 (h6:0<= -R-T+2*v+rA)
 (c9:0<=2-rB)
 (N:0<=2*w+rB\/0<=2*w+yr-zz+rA)
 (U:0<=2-rD)
 (h2:0<=rE)
 (x:0<=2-rE)
 (u:J8r w yr rD zz rE)
 (d1:xbx R T)
 (b4:Jah yy g rE)
 (e3:xbx yr zz)
 (c2:xbx a z)
 (h8:0<=R-T-rA\/0<= -4-R+T+rA)
 (p9:Je6 g xr rD)
 (am:0<=2*k-l+a-z+6*i-R+2*H+v+2*w):
 0<=2*k-l-d+o+6*i-R+2*H+v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   jF6
  (al (n75 ["(yi7.>hNoitL?T&O7^`8","v}_7vj}hGu3q/qo}OY%e","KSXIph?~4^9d%VHkTHZ]","`M2[H9~5DuJY)~COELWK","%4GN`tjs4%MdeKj1b4$b","9L1Q8Rdf+DH%aXShxdTu","B/Y&llDq<`~j%Co|^`)}","Qb5<O,HC3R%Y?3v3A^wm","@oXKx.[WT2I8K~c']~?e","?7KL]61l3wC_dx5Ue@#z","r$V@@#XNQBJp0C%SP1GE","_NLeD6(vz%dx)?bQyLxQ","`('#%<;B^t%x&<))`L\\J","%>V\\Pyey/^3.yP<N7pW4","83+nk_/o18KUU'.Zq%u2","*S}`J2qET[Fx7IE+6(9D","7:X]84Z.IEt#GfqDOGE|","@VBR07bD,`Rlk2M.:,iM","XGtaJlkHnN=]pmn?Uq{C","5b.IgIi{K`xq)+MxTxs<","%twRc$M*?u@Rpd$v$r$s","vydK`nOnmF$6q5%dH@5Z","f2T^Fj#O*a8S5dEkK.7M","B66iyhUV_MiY`Wa1G@4q","LFv$xljgv5,iZ<*}gqNx","?&@~3IW(fuxYu#cz]J2O","[Q0Ov2trVie_';5i0=hQ","@mg.7Dqq5P2+:OsI?Zb9","X*/i}wP`VTat;7BU]F_I","%)\\}AEakUo8Y9G+65Iap","<;?wG8Y|fTI`C`Y7pc<D","n*2a9I,zT*Hcn(uxWW<Q","*$bpV=qv:Orwm}opWx7h","NLwgTSHj\\Vk0vUAX@#12","bU2kr\\V^^}I\\4@0VSKTi","q,iC{H1h[&xwRehL{*z$","%X*$^~63]0UO'Rz/yB+?","5;ED'7|/&fJLuSY^,stt","7A^e3cs|U5bj&EzeZ>%s","&71gzQk9vDtjmlFWr6cF","kf{+0N{wAJ1*JPC==V>9","s;EiI5})L/SQ2^9+mU[@","#8h~(|$L=9$ZQ:O`8Dwu","}RJyz,NbBSz{<U~xnbx:","m.p#N.sZRsEoiHqs+79R","V.tdY]uBDuQG'}+GBk|?","9/^RP'pJu6YJo$u%QXO]","r`1u.rDMPgz)xP>Hr9P1","={CS2.B3:8~Q}B*V:n+w","2mdE1{9)sIV:5q8HPqt+","iY`YgEouF0KZo)Ge^z_e","yWzeHp|V]^,h*L_|@8^g","5+4Tb.3eZG)q*?&Mv_f5","I{=w`VeAGY@ew%^+6.W;","|wR}rbWs2tvD/FVgLa`T","r8,mQCYK`Zcsj3AwUVaG","m.u$g:A:~\\^N&^GMCK}>","9qwc*$)gsZ%:Vm=|m(|D",")G>#i2rMu.;}/+tZ^zZg","+'^q^`UnfL]`eK=Zzmw\\","iEO2o'Sg*G,hrlPqp.*G","Y'`BKFb$/ylruYS7D`Hz","Y|7~zjng=qron`g(d35O","qgg3WYbptQ6#WW|`?EOz","+y`uB~Gb8e`Bw2eP%bZ/","2\\+8Qwz:7q3##f7[B,nG","_L"]))
  ⟨⟨⟨⟨⟨c3,M⟩,⟨b1,⟨n,g0⟩⟩⟩,⟨⟨a3,⟨E,b5⟩⟩,⟨K,⟨a6,q⟩⟩⟩⟩,⟨⟨⟨b6,⟨y,A⟩⟩,⟨f,⟨D,d5⟩⟩⟩,⟨⟨G,⟨b3,r⟩⟩,⟨t,⟨a8,a4⟩⟩⟩⟩⟩,⟨⟨⟨⟨a7,p⟩,⟨B,⟨c0,S⟩⟩⟩,⟨⟨c8,⟨j,c4⟩⟩,⟨h6,⟨c9,N⟩⟩⟩⟩,⟨⟨⟨U,⟨h2,x⟩⟩,⟨u,⟨d1,b4⟩⟩⟩,⟨⟨e3,⟨c2,h8⟩⟩,⟨p9,⟨am,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K7U (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ea k l s a d o i b yy P R H T v):
 0<=2*k-l-d+o+6*i-R+2*H+v+2*w:=by
 have am:=row_f r pr
 simp only[grade] at am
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
 have ao:=r.data.second_source
 have ap:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have av:=r.h0
 have r35:=r.hc
 have aw:=r.tp
 have r39:=r.ro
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-av;omega
 ·clear*-;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r11 r9;omega
 ·clear*-ao r18;omega
 ·clear*-ao r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-ap;omega
 ·clear*-red;omega
 ·clear*-aq;omega
 ·clear*-aw;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r18 r27 r29 r43 r44 r7;omega
 ·clear*-r8 tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nd nf;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-am;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEa63
section UnitCompanionFourM63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ab:=tree85 jP (fun i=>[v2c,wyr,wys,wyt,wyu,wyv,wyw,wyx,wyy,wyz,wyA,wyB,wyC,wyD,wyE,wyF,wyG,wyH].getD i v2c) (fun i=>[(wV1),(wMv),((fun t=>jD (t%268435456) (t >>> 28))),(wD1),(wE),(wBJ),(wCg),(wBs),(wW),(wYa),(wFQ),(wAq),(wBS),(wAH),(wE5),(wAI),(wKg),(wYo),(wBC),(wNv),(wCl),(wKd),(wCG),(wAF),(wOk),(wDU),(wFL),(wF9),(wDF),(wAk),(wJW),(wCs),(wAV),(wLg),(wGl),(wGS),(wDr),(wB4),(wEb),(wIR),(wBX),(wBg),(wH2),(wKc),(wHl),(wA3),(wMT),(wOm),(wBn),(wML),(wBK),(wWS),(wGn),(wMg),(wCY),(wHX),(wBT)].getD i (wV1)) (wV1) 7 5 6
set_option maxHeartbeats 140000000 in
private theorem ak {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD:ℤ}
 (w:0<=i)
 (m2:0<=b)
 (D:0<= -i+e)
 (g9:0<=1-e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (b3:0<= -H+e)
 (e0:0<=a)
 (f7:0<=z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:x6B o g m)
 (C:0<=k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<=1+2*d-o)
 (b6:x9r a d o i)
 (x:0<=g)
 (f:0<=yy)
 (g6:x7Q g yy)
 (J:0<= -l+2*s-o)
 (u:0<=k+3*i+T)
 (b7:x7U R e π₀)
 (b1:x6X T π₀)
 (S:bZN a i m π₀ e)
 (h6:bZm l i m)
 (ao:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:x74 a o R T g uu)
 (N:x7X a o R T g uu)
 (k6:0<=a-o-yy+R-g+zz)
 (h7:bZ9 xr yr)
 (Q:x7Q xr yr)
 (g3:Jbh l o yy R T g)
 (b2:J6C l o yy R T g)
 (L:0<=4-R-T+v)
 (a5:x_m k l s a d o z i H)
 (h:J59 k l s a d o z i b yy R v)
 (p6:0<=rA)
 (b0:0<=4-rA)
 (b4:x_t R T v rA)
 (a2:0<= -4-yr\/0<=yr)
 (d0:x_q k z)
 (g0:J8o R T rA)
 (a7:J8H R T rA)
 (k3:Jdi yy g yr)
 (am:J5j k s a d z i v)
 (uCri:0<= -(xr-restX+(-2)*(xr))+(-8)\/0<=(xr-restX+(-2)*(xr))-(0))
 (av:0<=1+o)
 (uAHE:JeJ g yy restG)
 (ucp:J4t e o d g)
 (aq:J6n xr uu restM yr)
 (aw:0<= -(xr+uu-restM+(-2)*(yr))+(0)\/0<=(xr+uu-restM+(-2)*(yr))-(8))
 (uCrl:0<= -(restM+rA-restD)+(-8)\/0<=(restM+rA-restD)-(0))
 (ap:0<= -(restM+rA-restD)+(0)\/0<=(restM+rA-restD)-(8))
 (aA:0<=1-i)
 (ubg:J6J rA)
 (aB:bZZ d)
 (plushirestD:0<=4-restD)
 (plushirestG:0<=4-restG)
 (plushirestM:0<=4-restM)
 (plushirestX:0<=4-restX)
 (pluslorestG:0<=restG)
 (pluslorestM:0<=restM)
 (pluslorestX:0<=restX)
 (plusmixB:0<=4*fee+restX+yr\/0<=4*fee-zz+yr+restG)
 (plusmixD:0<=4*fee+restD\/0<=4*fee-uu+yr+rA):
 0<=3*k-l+9*i-R+v+4*fee:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD)
   jF7
  (jP 45 (jP 23 (ab (n75 ["'~tL=j%#__UI4i{;w@sy","1<[J0?JH}9N2`F+aR?WZ","nr&QuRY3i}bg@55}}_m6","<*<\\w=yUZoqTjP>$M$gz","g*w/J<.*L{[H\\{OfQUNz","IV4iI=QN~()/O1n}@H/`","8e[H,I`#G#p7lwdnk;B{","n@A}J:#G<;^FKYPb#xjj","rD'ucZs|$K$KMZYsz`Bc","RWhw)8.NC?(II.9hU,=q","'p2T1IB@|0o0W6<R4sa]","AwzheWY<ocu}o7bV<7LL","sKlC^]^gY=Q6f*JgVAo\\","|;h/VHB:3dPX8Z>'uF]h","/y[l[9_gbeubI=PKuhVr","5whf}Zy|_9Wu9$wp2<>1","aVa_BXXT[g0y/iU85a22","S]#uxmNx|rnU&IV8awdZ","LUzJ,Q8k,}m)fDbtLb[U","~l\\$6[&'0h).zbyS)ehW","q2`jMtv?#`}\\+PNL%Mj'","ko5a%$8d+B{js+S9`EM7","x3xr;nk^j6kl6ZoOuY9.","xxLCI8m@8tM@2]#&I87Z","I=6i%YY>iZ{g'9UTwH]z","e.;m`#ie~pkJ9,UJY1G.","VJTegK|t;%K,Qgpo*$d(","WvpLpW~N9NV]q_Jm:YE@","^+B&hWQ\\y,4`^.1}t8Ib","6/5\\=i0pjHid#B[S><VI","^5+2d)~Bz9_Xos<.yBPz","N/v(UAPF/SU^ggs`Byv?","P|#R5G@|g&P8eN]M#\\qc",".#f,zAzy>fY^XOx[E8iS","9I=P*BWGl6EY?(\\us(:7","Nr[IZ,IVW_x;6h[xy>|I","~L&sd3sV;Bi0JP_%MpF:","}P/pIl8[sx(_vMc46_%&","2=7);^FtV#~0?r|>rE?8","1AoH3#9T^xcI==:89.sj","NKm`h;,,do>&kfO|7Ny|","]@yf+=b`NPNjjr:GTz#|","XOY&/Gi=}=Gt{c[3kytl","H2Be/^AQ/}j.d987;TfM","G0cuH4koSGZ4?u<cOAPO","rG$Hry_1;AfA}yk@1;iw","~R||CG0XCy/>Z7eX_/R&","#`:x~u.tjx)$O}\\Qk_Pq","v^u?_bIw@1/([9DK&th}","VX9^[4YH,0Ipm$AChQ^m","5Y|v<61ZgLAn5Ze%q0r_","w:an'b%E]fy;u}O'C~m#",";E{gZ4O5#P#|x'9GFEjR","THWmiY)r8ruH+XUblUE&","[j>C{^]@c|B(~ao]j|P{","J/)3VF:4M1du)I^6F3,r","lg;Mwzq*YARy}$VPx>3%","OB3Wkb{)"])) (ab (n75 ["%Eha;e<.sPoitW'56GoL","r%n&~1e2{39aR^XSd%,#","oX[iba^n_O3:H0$w3Cfl",",G`GR%ro.sL3P`t+y)2'","(+V'l(>i8|`Wq=,/b_L#","}Elk`[ol7<l:d9<?$Wji","xg^5}'WT(~}3N[1+%,Ee","SHvo>cj>[j|<[#<TW)ag","<D&rx|4kCr#'@pxPSdW(","@.2IToXoB]G%?CKbbIiS","F}I[dB*K*)mdSHe.E&+M","]:qSLcl[Hl3FTynx0^3/","I[6:Bn64WAh9:ACI,[8k","0eYlO(eXxao^Bd4q*Woz","[z$eNJd=xQjZw]hbJ`Lf","*2a)`Ywl,_MiOuYd)X0&",":R+H&l$BVOSwKIAD5[CR","w/2#:LU(+dmpWz+^:OET","LWr'1/?a\\:yo@0)3$2CC","+6OA*DYB"]))) (jP 55 (wFL 0x899f0ff7) (jP 53 (ab (n75 ["'zsaM}g9M|d~0*p}J#J","pPR\\T6Y]%*m;}FpA86\\","H0r`)}qW'q6bTEVPP?f","*C{sqwBTX*[,>XtqB%l","@+Jv,Ys,mS{bW$FsG=S",".F=y+X=tB>ae=E.XTs2","ZvF=0F+&a[BRg);7F/*","\\x)o6kG,utBb35'|6Zh","C2\\Gw@<V&R}qnzRS5</","{^c68|hXyfsw3dC(u}~","gYElp}5p$sR}FD6fKxd","TV+Sjw*^M^BbdmdLqN"])) (jP 68 (ab (n75 ["?pQkc_*D4lSYkC%=\\v&q","W`_:]kik$$j'\\X,9}N;C","z4%`4|C9q2OF|(]f`n_B","SHDVik^5.4Ht((%6?ny1","fR)2B_^L&;//:7P@P8sf","ju&fL{yFMEx&s+ExRTSa","79RTYV)p,C^M:jHR3'D;","#8?>IIh7HFXV]yjw$e;e","E*Y>2oMMZB4:SB]HDl'+","RPZW'@bgUBok;c(v'*=A","~m3Zl#>L*c]sTW9\\}x:6","$dBCDZxWu0kcu27QF4b4","ZU6i}e2g4<9KrF%,=u[}","+7}\\Xpk,rCwLS;tU'w~n","BHSuL#pK#We:FnJPJR|*","0p)~Pl*eF]bfAS6}?1mC","Lg~G4c.$OuLrB/AQAr;Z","B'l}w3/VD%|zV~P)(wK(","7$7v,.KJ~3v8JN~3oVGB","TMl8PvB&YU{m[W3gm9'Y","/EX6IxyXw3in/hPQG,I2","rff}+fo#{`$BwY.z3d9I","tSuwe3K8wAqLJNdV{pSG","UE=,T9+dOfyM3C.Q^;rs","S,sVRd+u&]6?=cU#/K6R","%SZQUUJR/jvXGhp/;$F~","#oLl>7('E^`WG=ThjAz^","dVKM'm'VC}rrE#}*1^fu","I7:JoyhK.=j7&hF2kvBL","JNBt';YXp&qCy\\j1Cjno","mjK.exO5zkPye+*5~lKV","0l(vgidi~J\\:SD:cL,dd","[7g#2XmS9)4Zh~v9.%t+","L=&oM=3vtLf0*(HrhUw7","Y)U&_lqL=.6@D}P<ru~;","JfZVB{t'K>cvzuZ~9D65","gEhe8h%{^nUimgS^f|;1","jHd4hx@yBnG}DC^p?~@Y","PMJ05T}Dftqe8cwcwF#R","seXl(v,#}Q(X~xH:k:[`","b/g=>ct9aEPZ:H[xP2K(","vw6*?}B8@~m}a~J:%[s.","In|>v@p<jY(V+U>@kprm","(|F.U_P{0^Nf{x]7%X8,","y8#2^Cx3/Weh:qefGp`#","=#^K?D`/V#SuM(w:B2yC","+[3v{I7;SZFT/|qE`$Qj",")\\>]q);L+RGT]U7g|FZB",")\\dCt>C,N0}*G&TI0)B#","/+&mrb_FSyhOPGN/+c"])) (ab (n75 ["%3%D<P(_3*L;Y''JklIJ","[*gNwAujyz=@oMVY4UE%","v_8aS,vwYxRD`)O&_iUK","9w@Zb0&)Du9f{qh3GKLr","1g/H@OM=^x(.l#^+e;xP","a;Y=@+POrAz&^]u?IupX","+#e7m{HX5I98\\=rdR5Vr","/lY92O'QA(lw/c[8mP31","pX&&y)Z~ajzHD&dyBq^W","Xw715=3hziM1oK3_juT*","O(\\\\hNchO/cJ<#[:=f^7","wJ64@H`{%v.1a\\#^zo|i","+^q&~RRxx\\|=ULw[Q^\\_","lLU7aaG6B[C5.,=WM|/y","g*hYIVQwTX+'^LAY1x5{","Qh<c0t@7hG48;Z/>tss,","MT%HOk_)'GSt2k39\\`V^","Sh4=i/J|L.41m8qyyCt?","U0`%)uG0]%sMp*,}HFvi","=oHfQAo(^K)&AsP>+(&X","@VBV:VsB.gBv4gA{HBA~","LW/t&S%'X5b|g/r?miQ@","?8{nKurG3GVVw'&<CqBY","JO1vqiMs*#J|UbL}D#)P","mTyW<.xseHv7`0o$K69Q","hcShA\\]SMDhDwx\\od9i_","XGz2R']d=R/lkX&Y>{mb","\\C{:zyU0ay1NZ.=dEY/F","L/fn9DZk]ho}d]`08eob","xT0;6Gl$'t+r[XV=\\^Bv","]6y2(P{<+uE4:\\@#+35a","}MOQ%%vVDUaHDqZBc8;k","GE>\\t30h<{>9f4%YLj[s","pu>t<X>\\FuvDn+"]))))))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨f7,t⟩,⟨p9,f3⟩⟩,⟨⟨C,d6⟩,⟨r,⟨b6,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨f,g6⟩,⟨J,u⟩⟩,⟨⟨b7,b1⟩,⟨S,⟨h6,ao⟩⟩⟩⟩,⟨⟨⟨I,a0⟩,⟨A,P⟩⟩,⟨⟨c0,N⟩,⟨k6,⟨h7,Q⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨g3,b2⟩,⟨L,a5⟩⟩,⟨⟨h,p6⟩,⟨b0,b4⟩⟩⟩,⟨⟨⟨a2,d0⟩,⟨g0,a7⟩⟩,⟨⟨k3,am⟩,⟨uCri,⟨av,uAHE⟩⟩⟩⟩⟩,⟨⟨⟨⟨ucp,aq⟩,⟨aw,uCrl⟩⟩,⟨⟨ap,aA⟩,⟨ubg,⟨aB,plushirestD⟩⟩⟩⟩,⟨⟨⟨plushirestG,plushirestM⟩,⟨plushirestX,pluslorestG⟩⟩,⟨⟨pluslorestM,pluslorestX⟩,⟨plusmixB,⟨plusmixD,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K7W (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .four k l s a d o i b yy P R H T v)
 (av:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=3*k-l+9*i-R+v+4*fee:=by
 have ap:=kEq r pr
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
 have aq:=r.data.second_source
 have aw:=r.data.denominator
 have r18:=r.data.second_factor
 have aB:=r.data.second_wronskian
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
 have am:=r.par
 have r31:=r.s0
 have ao:=r.ke
 have r33:=r.boost
 have aD:=r.h0
 have r35:=r.hc
 have aF:=r.tp
 have aA:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,r46,r47,dy⟩:=r.ze rfl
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=av
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine ak (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) (restM:=((xr+uu)%8)) (restX:=((xr)%8)) (restD:=((xr+uu+R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aD;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aq r18;omega
 ·clear*-aq r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aw;omega
 ·clear*-red;omega
 ·clear*-aC;omega
 ·clear*-aF;omega
 ·clear*-aA;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 aB r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ap;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r0;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-ao am na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourM63
end ProofsCompanionFourM63
