import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:= @RArray.leaf α
private abbrev b {α:Type}:= @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev JA:=s 4 8 10 0xc2602b4e601070232a60
private abbrev JB:=uA 0xa7404a
private abbrev JC:=jU 9671187 0xae4e871882a738f57c4cc98b39bae2b952d52d143d02b56159140a8
private abbrev JD:=s 4 11 17 0x66026090ec0247580b016090120284cb19682c058560ac0
private abbrev JE:=uL 0x2ce4
private abbrev JF:=uL 0x21fe
private abbrev JG:=s 5 10 11 0x5011c2588e8a09222084202911f
private abbrev JH:=s 6 7 4 0xab07343
private abbrev JI:=uB 0x541008c
private abbrev JJ:=jU 6331022 0xae8f4bbf87f2169d1d3922b4131bc9e7d5b
private abbrev JK:=uAB 0x805c5c672125215d
private abbrev JL:=uA 0xa2625f
private abbrev JM:=uDN 0x1388e91bc14bbf87db5a253fc9cfd37e026bfc8267
private abbrev JN:=uIF 0x20082a804818c4213503
private abbrev JO:=uBx 0x8082958741629f
private abbrev JP:=uAI 0x435f833e3f
private abbrev JQ:=uDi 0x88c691044013503
private abbrev JR:=uAU 0x8d3f2560422a892121404823
private abbrev JS:=uW 0x46dc29222681426c242534
private abbrev JT:=uA 0xa27c42
private abbrev JU:=d 66 JL (d 66 JH (d 66 JO JP))
private abbrev JV:=uAZ 0x4280c297c483a522c6815425d4
private abbrev JW:=uCc 0x810aac74acd55f
private abbrev JX:=uHT 0x52ca04762902644210894c73b
private abbrev JY:=uCN 0x104a02330e11014244a2643
private abbrev JZ:=d 98 (uAU 0x4441d54d238881426c279521) (uCc 0x8306ac74af9ea1)
private abbrev Ja:=uE 0x80b94a5e40
private abbrev Jb:=uDO 0x33a14a1dff4674c082cccae0291c8000b8b1bcdb
private abbrev Jc:=uBc 0x4230184578220dca22832584b14
private abbrev Jd:=d 74 (uDM 0xd0f7a678fe63de19e87888db185c3a8f0c5794da7) Jc
private abbrev Je:=uAu 0x67cdfc66cfcb7360cd2704555182e0fc723d1c8a5a55bcbb
private abbrev Jf:=jU 6396559 0x34a14a1dff4679417665fe570bcb9bcfb
private abbrev Jg:=s 5 7 13 0x22818abe4879a0e682de174
private abbrev Jh:=uAc 0x14b20249048051
private abbrev Ji:=uBc 0xa59408ec69810484211298e6e43
private abbrev Jj:=s 5 10 11 0x201770c621823621817090c39d97
private abbrev Jk:=jU 5348108 0x9e3068f919dc2cd3ade2e2c37f3
private abbrev Jl:=uG 0x100349048051
private abbrev Jm:=uBw 0x33c872270c410113658450250a015ac3
private abbrev Jn:=uBb 0x108808c31cc2e7442458e97
private abbrev Jo:=uAU 0x446062378443864186594294
private abbrev Jp:=jU 5315215 0x5208a1bfd13d91d92fe6f4b2cde7b
private abbrev Jq:=jU 5317387 0x13ce821f8519744f31018b14f
private abbrev Jr:=uCN 0x211202140e02468cc088451
private abbrev Js:=uA7 0x8020d809f
private abbrev Jt:=jU 7479949 0x57c57a4a1fe774da2c28740a009513ded7f
private abbrev Ju:=uDi 0x87c6d1004313102
private abbrev Jv:=jU 7479954 0x57c57a4a6c761b078ac16374da2c28740a009513ded7f
private abbrev Jw:=uAc 0x20a41541049664
private abbrev Jx:=uAB 0x9b4b4a223d252231
private abbrev Jy:=uK 0xa4ea41405040
private abbrev Jz:=uUn 0x707a3c8207067a02363
private abbrev J0:=uNo 0x618ff5fe8982b694cf40fc048e8ab148f
private abbrev J1:=uQu 0x3cee17287afbb815de765196da6423f185d066712001365b6f37b
private abbrev J2:=s 5 10 16 0x805d560d81600c26018222988605c241c2439d97
private abbrev J3:=uEj 0x558381804280898388814f2782212031
private abbrev J4:=uEU 0x5f57f5533f85b99f1673e7c551ae5b8202251f15f3eaa8667b744448f
private abbrev J5:=uW 0xc04644308777244145617d
private abbrev J6:=uHW 0xb74140445542454251
private abbrev J7:=uA7 0xa0a05249d
private abbrev J8:=uMY 0x8f7c4aee91c1809472e3490703f83b9a80c04b10cf80
private abbrev J9:=uLj 0x91480251034288223503
private abbrev JAA:=d 127 J9 (d 128 (uBw 0x200814428178e353b8d40886c1018afc) (uIg 0xecce3708dffa95a572f78658bbe44f1844c13df))
private abbrev JAB:=s 5 10 13 0x80402c81089859ad01b0a2202d708421
private abbrev JAC:=uAC 0x402384814285213f203a
private abbrev JAD:=uAB 0x852149332a2d283b
private abbrev JAE:=uAc 0x1210520ad88e5c
private abbrev JAF:=uDg 0x518580428083212a26302380212532
private abbrev JAG:=uAB 0x88903082213f203a
private abbrev JAH:=uAZ 0x9932802121202d4e2025222d43
private abbrev JAI:=uEP 0x19d0a50e1c374674c8810191e0291c8100b8b1bcdb
private abbrev JAJ:=uT8 (n75 ["<wrZ<LDquq+^A(/C","XwWj`U(]=q#.ZRK7","}P~bft]jz#ds.`Y8"])
private abbrev JAK:=uLZ 0xfdac7b7c8ed1fb88dada1391fb146cfdc046e8e1381e2e0b86788a4b1c46e7df3
private abbrev JAL:=jU 15014553 (n75 ["(*pu.`h(:0AgW`$5$","*}gZhI_+@y_&==.hX","W>O9?}_I)2).D1@S*","+Ft,sP0?#TPTP2"])
private abbrev JAM:=uBc 0x4c62c528154120a446249089a83
private abbrev JAN:=uUo 0x797ca559576252a05a209228e1a02
private abbrev JAO:=uA0 0x12c222158a8042a6d089e
private abbrev JAP:=uEF (n75 ["4%([D~ZVv2HXaaO^","$dR?8m?+dxon)3:)","G`@:oLt)~O+N,Xd8","?tfgvXNo9.h,d."])
private abbrev JAQ:=jU 8526485 0x12d91cfdc56e49e87e49e48e3cc114e56e30356866668ee2ec37cb75aa7
private abbrev JAR:=uE 0xa8674b6642
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def av:=tree85 d (fun i=>[JA,JB,JC].getD i JA) (fun i=>[(uA),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 9 17),(uEg),(uHR),(uAQ),(s 3 9 19),(uAI),(uBH),(s 4 9 11),(uB7),(s 4 9 10),(uBk),(s 3 7 19),(s 3 7 18),(s 3 11 17),(uQ7),(s 3 9 18)].getD i (uA)) (uA) 6 2 5
theorem qRI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:x92 x16 x8)
 (r1:x_z x17 x16 x25)
 (r2:0<=x18)
 (r3:bZx x18 x25 x8 x6)
 (r4:xce x18 x10)
 (r5:x_w x19 x16)
 (r6:J8u x19 x16 x6 x13)
 (r7:J54 x20 x6 x19)
 (r8:J5y x21 x23 x28 x0 x3)
 (r9:xcH x6 x9)
 (r10:xb9 x6 x9)
 (r11:0<=x6)
 (r12:0<=x13)
 (r13:J4n x6 x13 x22 x26)
 (r14:xAz x6 x13 x22 x26)
 (ap:x9j x25 x22 x11)
 (r16:0<=x16)
 (aD:x92 x16 x25)
 (r18:x_s x8 x14)
 (aH:x85 x15 x17)
 (r20:xAC x26)
 (r21:0<=x0)
 (aM:0<=x28)
 (r23:xvq x22 x7 x0)
 (r24:xK7 x22 x7 x0)
 (r25:x9j x1 x7 x12)
 (r26:xvw x22 x11 x6 x2 x10 x1)
 (r27:x85 x23 x20)
 (r28:xKG x23 x3)
 (r29:J5T x24 x21)
 (aB:0<=x11)
 (r31:0<=x3+x14)
 (aK:xKG x23 x2)
 (r33:xAB x11 x27)
 (aJ:J4q x4 x14 x6 x2)
 (r35:J4K x4 x14 x6 x2)
 (aF:x_v x5 x22 x11 x15 x6 x2)
 (aL:xAB x4 x5)
 (aN:x9g x11 x12)
 (aG:x9g x26 x0)
 (r40:x85 x26 x0)
 (r41:x85 x27 x28)
 (aq:0<=17*x14+(-22)*x24+6*x7+10*x9+x27+2*x2)
 (r43:0<=8*x14+(-1)*x15+(-8)*x24+(-2)*x6+9*x7+(-4)*x22+10*x9+2*x2)
 (r44:0<=17*x14+(-3)*x15+(-16)*x24+(-1)*x6+10*x7+(-5)*x22+12*x9+2*x2)
 (aI:0<=9*x14+(-12)*x24+(-10)*x6+(-12)*x7+8*x22+24*x9)
 (am:0<= -1+(-8)*x14+10*x24+x6+(-1)*x22+(-8)*x9+(-2)*x2)
 (r47:bZV x3)
 (r48:J4Q x18 x10)
 (ao:(0<=x6+(-1)*x22+2*x14+(-3)*x24+2*x7+x2\/0<= -1+(-1)*x6+x22+(-2)*x14+3*x24+(-2)*x7+(-1)*x2))
 (r50:J4r x6 x9)
 (r51:J6a x9)
 (r52:JeS x2 x9 x6)
 (aA:J5W x3 x16)
 (r54:(0<=(-2)*x22+(-1)*x11+(-1)*x3+x14+(-2)*x24+2*x6+3*x7+(-2)*x9+x2\/0<= -1+2*x22+x11+x3+(-1)*x14+2*x24+(-2)*x6+(-3)*x7+2*x9+(-1)*x2))
 (r55:(0<=(-1)*x6+x22+(-1)*x7+4*x14+(-3)*x24+4*x9+x2+2*x3\/0<= -1+x6+(-1)*x22+x7+(-4)*x14+3*x24+(-4)*x9+(-1)*x2+(-2)*x3))
 (aC:(0<=(-1)*x8+(-1)*x4+x14+(-2)*x2+x24+(-2)*x9+x3\/0<= -1+x8+x4+(-1)*x14+2*x2+(-1)*x24+2*x9+(-1)*x3))
 : False:=by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (ef5 yKv y_7 Jh3 (l (o JhZ (q y_8))) (l yMM) yFf (l (o (q yFh) (q (a (a (a jVi Jgc) (v 6)) jVk)))) (l (o (q yEv) yBP)) (l y_9) (l (q (a (v 6) xKA))) (l yMN) Jle Jng (l (q y_a)) (l y_b) (l y_c) Jim (l (q (a jVr Jie))) (l VzL) (l yZW) yC1 JgS JiS (l y_d) (l y_e) (l yMO) (l y_f) yKt (l (q (a Jkm Jgv))) (l y_g) Jrx (l (q (a (v 3) jVK))) VwC (l (o (q jVJ) Jk1)) (l yMP) (l (q (a yVZ JgK))) (l (q (a y_h Jgk))) yBZ (l yyp) yVV yKu yBb (l (q (a (a (a (a (a yyr (m (-22) jVf)) (m 6 (v 7))) JnC) jVX) jV7))) (l (q (a (a (a (a (a (a (a Jrb jVo) V3u) Jgh) (m 9 (v 7))) JmW) JnC) jV7))) (l (q (a (a (a (a (a (a (a yyr JjI) (m (-16) jVf)) jVQ) yys) y_i) JZp) jV7))) (l (q (a (a (a (a (a (m 9 jVK) (m (-12) jVf)) (m (-10) (v 6))) (m (-12) (v 7))) yEG) (m 24 (v 9))))) (l (q (a (a (a (a (a (a jV2 Jra) (m 10 jVf)) (v 6)) jVb) JQr) jV8))) JRw (l (o (q (a Jp3 jVB)) VzF)) (l (o (q (a (a (a (a (a (v 6) jVb) Jg9) JQn) Jgm) (v 2))) (q (a (a (a (a (a JYz jVO) Jge) JS4) Jgb) jVH)))) (l y_j) (l yE8) (l (o (q (a yCm jVQ)) (q (a (a yw7 jVC) (v 6))))) (l (o (q (a JoI jVr)) (q (a (v 3) jVc)))) (l (o (q (a (a (a (a (a (a (a (a JgH jVJ) jVP) jVK) JgN) Jgi) JS9) xKA) (v 2))) (q (a (a (a (a (a (a (a (a (a jV2 JgT) jVG) (v 3)) jVq) JgU) Jgh) JhG) jV6) jVH)))) (l (o (q (a (a (a (a (a (a (a jVQ jVO) jVF) Jjg) JQn) Jhw) (v 2)) Jgt)) (q (a (a (a (a (a (a (a JjS jVb) (v 7)) Jlk) JS4) JhI) jVH) Jgd)))) (l (o (q (a (a (a (a (a (a jVA jVY) jVK) jV8) jVf) xKA) (v 3))) (q (a (a (a (a (a (a JhB (v 4)) jVq) jV7) jVp) jV6) jVP)))))
  (av (n75 ["DG>hzBl\\DM$bU:)k3j@0","pa5b1b|bhPM+0)O',$N0","WZ6s(d#`|=7/A7zl7VbY",")2)y;D/}[Vl?b{?NJ{QS","W5*u1in<7Vjix{*]]8+F","Q;,,82D6L+yr{NJ0Wv#}","X'%1iip]{..lP31Th,2{","64P%1mxDf).Q(}A0n):L","m6WTCar7>GnL7>lMsN9i","$BC>gN\\,J4LQ'O}zKw,:","%ix/>)D|&*t'FcsDO4ys","@@krODQ%fQvEc9{v}Ps5","xtOBpe2H]~Z6eo]_PiOO","#GNK{_&:xt;Pj_Z&Vhg]","e2aF[Q/.[[#^[~t^7m'H","upKIu%l_[Un#gUG/LQq+","/&K7*6JBEBYtk/#'Ioiz","PUwsQD7m;xwexy,GRO2A","HA|z=jqt%,HDf2V3Fs9>","RE7oZLYVsB580'y#`l%|","L1C,a\\)nFXeO_w~oXZc1","=}a{R^5btS5O83@/+DV;","BfrVZ9V6|s{JvtamaDCE",".ysN{:HTt8u}p\\f`q/%Y","EFN{;<qhQ^c#Wc&T9vaa","y7?%cq63SbkBQtEo0|(q","zn;Rj7UE`LKx]U/t@\\u_","d'8ef>[,q[4`i*5F3V{(","`|DZ0lrQ@Dv>\\%f?8Pzq","`eS`hv]Atx}s?abcl\\>Q","jh;N&nFTA({X.=>Gpq%V","<e9a?cdt;hCCofE1]]o0","\\9znrlbko7Gqu<R:fU_@","j^v:.BI9tVoei@[=<8k%","Qz\\050ldSXS>oc59fZ,M","`El<T+h=3&N@aW&vN1&T","|Bm2U)*f{Sp/&zu>6pPl","+60@M'H'@x<bXrXbV7+;","\\$rJDO.=M;hM7$o<vl0O","bChZ*^j@<aO\\;Lpay~:f","nfM@ZXL_NKew^M(ymp.b","%<fB.:eR7%jZ*SR@pe]M","9JA1<V*=FY_uIzFI#6c<","b>U]BI4]rO05_K.X@b%M","O"]))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨ap,r16⟩⟩,⟨⟨aD,r18⟩,⟨aH,r20⟩⟩⟩,⟨⟨r21,⟨aM,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,aB⟩⟩,⟨⟨r31,aK⟩,⟨r33,aJ⟩⟩⟩,⟨⟨r35,⟨aF,aL⟩⟩,⟨⟨aN,aG⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨aq,⟨r43,r44⟩⟩,⟨⟨aI,am⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨ao,r50⟩,⟨r51,r52⟩⟩,⟨⟨aA,r54⟩,⟨r55,aC⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def aw:=tree85 d (fun _=>JD) (fun i=>[(s 4 14 12),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 11 16),(s 3 11 15),(s 4 14 14),(s 3 14 19),(s 3 14 15),(uA),(s 4 9 10),(uZU),(uKB),(s 3 7 16)].getD i (s 4 14 12)) (s 4 14 12) 6 1 4
theorem qRJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:ℤ}
 (r0:x92 x13 x6)
 (r1:J5r x14 x22 x13)
 (r2:J4V x14 x6 x22 x13)
 (r3:xK9 x15 x22 x6 x4)
 (r4:bZx x15 x22 x6 x4)
 (r5:xce x15 x8)
 (r6:J6M x16 x13)
 (r7:J5N x16 x13 x4 x11)
 (r8:J6d x16 x13 x4 x11)
 (r9:x9g x17 x4)
 (r10:J54 x17 x4 x16)
 (r11:J5y x18 x20 x25 x0 x3)
 (r12:xcH x4 x7)
 (r13:xb9 x4 x7)
 (r14:0<=x4)
 (ap:0<=x11)
 (r16:J4n x4 x11 x19 x23)
 (aB:xAz x4 x11 x19 x23)
 (r18:xcJ x22 x19 x9)
 (aF:x9j x22 x19 x9)
 (r20:0<=x13)
 (r21:x92 x13 x22)
 (aK:x_s x6 x12)
 (r23:xAC x23)
 (r24:0<=x0)
 (r25:0<=x25)
 (r26:xvq x19 x5 x0)
 (r27:xK7 x19 x5 x0)
 (r28:x9j x1 x5 x10)
 (r29:x9j x14 x4 x2)
 (aA:xvw x19 x9 x4 x2 x8 x1)
 (r31:x85 x20 x17)
 (aI:xKG x20 x3)
 (r33:J5T x21 x18)
 (aH:0<=x9)
 (r35:0<=x21)
 (aC:0<=x3+x12)
 (aJ:0<=x20+4*x2)
 (aL:xAB x9 x24)
 (aD:x9g x9 x10)
 (r40:x9g x23 x0)
 (r41:x85 x24 x25)
 (aq:J89 x12 x21 x4 x5 x19 x7)
 (r43:0<=17*x12+(-22)*x21+6*x5+10*x7+x24+2*x2)
 (r44:0<=9*x12+(-12)*x21+(-10)*x4+(-12)*x5+8*x19+24*x7)
 (aG:0<= -1+(-8)*x12+10*x21+x4+(-1)*x19+(-8)*x7+(-2)*x2)
 (am:JeY x4 x12 x21 x7)
 (r47:J53 x8)
 (r48:(0<=(-2)*x19+(-1)*x9+(-1)*x3+x12+(-2)*x21+2*x4+3*x5+(-2)*x7+x2\/0<= -1+2*x19+x9+x3+(-1)*x12+2*x21+(-2)*x4+(-3)*x5+2*x7+(-1)*x2))
 (ao:bZa x0)
 (r50:Jds x0 x13 x21)
 : False:=by
 exact Gap74.uci (jYB x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25)
  (efz (l (q (a jVk Jgi))) (l (q (a (a jVq jVO) jVk))) (l (o (q (a jVK jVQ)) (q (a (a jVK jVb) jVL)))) (l (q (a (a (a jVM jVb) (v 6)) (v 4)))) (l (o Jjh (q (a (a (a jVo jVO) jVQ) jVY)))) (l (q (a ywE xKD))) (l (q (a JZh Jid))) (l (q (a (a (a jVc Jga) jVY) jVG))) (l (o (q (a JnV Jir)) (q (a (a (a jVr Jg6) (v 4)) jVJ)))) (l (q (a jVT jVY))) (l VzM) (l (o (q (a (a jVn jVS) JYB)) (q (a (a jVn jVj) JgA)))) (l (q (a (v 4) Jgb))) (l y_3) (l yw9) Jrx (l (q (a (a (a (v 4) jVG) JgB) jVR))) (l (q VzN)) (l VzO) (l VzP) Jng (l (q (a jVk JgT))) (l y_4) yN4 JgS Jhp (l (q (a (a jVh JgC) jVj))) (l (q (a (a jVi JgG) (v 0)))) (l y_5) (l (q (a (a jVq (v 4)) jV7))) (l (q (a (a (a (a (a jVi jVC) (v 4)) (v 2)) (v 8)) (v 1)))) (l yEC) (l (q (a Job Jgv))) (l (o Jis (q (a Jsb jVZ)))) JmY Jia (l (q (a (v 3) jVI))) (l (q (a jVS Jgk))) (l (o (q jVC) Ji0)) (l (q (a (v 9) jVD))) (l (q (a jVU jVj))) (l (q (a jVp jVv))) (l (q (a (a (a (a (a (m 15 jVI) (m (-20) jVW)) JgP) (m 6 (v 5))) Jgu) Jgm))) (l (q (a (a (a (a (a (m 17 jVI) (m (-22) jVW)) (m 6 (v 5))) yys) jVf) jV7))) (l (q (a (a (a (a (a (m 9 jVI) (m (-12) jVW)) VzE) yyJ) yNx) (m 24 (v 7))))) (l (q (a (a (a (a (a (a jV2 Jly) (m 10 jVW)) (v 4)) jVi) (m (-8) (v 7))) jV8))) (l (o (q (a (a (a jVY jVI) jVx) (v 7))) (q (a (a (a JPY jVN) jVW) jVF)))) (l (o (q JhB) (q jVA))) (l (o (q (a (a (a (a (a (a (a (a JgB jVC) jVP) jVI) JgI) JgP) Jni) Jgb) (v 2))) (q (a (a (a (a (a (a (a (a (a jV2 Jgu) (v 9)) (v 3)) jVN) JgX) JgZ) Jla) Jgm) jVH)))) JjX (l (o (q (a (a JsJ jVk) jVW)) (q (a (a jVj jVL) jVx)))))
  (aw (n75 ["2q{JVoyyTkwTX3T52%GP","Df~@Y)&.U8[5<I;71Ver","a%.;%x17,/#6qQUS>G<{","DD92L~.u`]Dq>64WCb(`","oV>r9s}g@_gf4%Rq#t~4","HAe>aJDB0~:9v{2nl)Lv","%.zu>}G;7Tss&,*m|YfG","7=e}s%dK'`Xhy]V7(bSi","qjR,}wtfl:jLj##a?gR1","R#)G_/QN>/mb65c>4Asj","RH5.W^qc{%c1gYtZ%syb","M%wZm2P(pi:,55<*|_/K","GA;^ETpDsC2GgbJ)u34:","P2\\ZOevON;ahsB3u8Yvq","AQxW6%lulq&:UW9{%eA9","Uy7x&i<+%zmNrR~=[zu\\","A|K,:9z.JZ*b\\&6C0Yn5","B<YCIg`e8UYu}^}H<k=<","ti4#LHuZNQ~6+u}F=i3G","\\wJ@<[K^h|QPe^5jPVh^","KK7^O=nJus*c~)HL6jo8","_URRjL`Zw3_)c}^Lbjj:","rV*tGm45V|GFsBage9Km","pHUFpI>bP#IU/n?X]v:#","\\c=%Cbf/Dn|`xVK&pZUu","SY(e?*O.6~Fw6EN>PvB)","N=AI#)xY[p%dhA_NIMx/","S+X:k,?9n(C9RZZ;%P>n","H*:'|6ij1e_edkw,3WEe","nrnN:WBK2OP%\\<r3@HU`","JEBj6$lxQ@\\+JGZ,Y6,X","4Ss5^PcP]iDH]VA*}M2<","_`K4(Y$w(O\\7Eh3m.>li","@s{'`b?ki5LF]n,z9<7M","agZNcbM`K,t9d^0O5h$J","GZ|]U+b6$1v0De|6(y&u","|D(o^~k4g(LkVZ~iuD9Z","%}%@gREN~`P9(9|9ys~,",":ut5#zl$X65fd`10sZjx","Yi1Ymj;GF/KX/H|7?QNC","eN6kj?D*H/$&jGlDI^@>","=f9c2~`"]))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨ap,⟨r16,aB⟩⟩⟩,⟨⟨r18,⟨aF,r20⟩⟩,⟨⟨r21,aK⟩,⟨r23,r24⟩⟩⟩⟩⟩,⟨⟨⟨⟨r25,⟨r26,r27⟩⟩,⟨r28,⟨r29,aA⟩⟩⟩,⟨⟨r31,⟨aI,r33⟩⟩,⟨⟨aH,r35⟩,⟨aC,aJ⟩⟩⟩⟩,⟨⟨⟨aL,⟨aD,r40⟩⟩,⟨r41,⟨aq,r43⟩⟩⟩,⟨⟨r44,⟨aG,am⟩⟩,⟨⟨r47,r48⟩,⟨ao,r50⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem qRK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ}
 (r0:x92 x19 x10)
 (r1:bZx x20 x26 x10 x8)
 (r2:xce x20 x13)
 (r3:J6M x21 x19)
 (r4:J6d x21 x19 x8 x16)
 (r5:x9g x22 x8)
 (r6:J54 x22 x8 x21)
 (r7:xcH x8 x11)
 (r8:xb9 x8 x11)
 (r9:x_w x6 x12)
 (r10:0<=x8)
 (r11:0<=x16)
 (r12:J4n x8 x16 x23 x27)
 (r13:xAz x8 x16 x23 x27)
 (r14:x9j x26 x23 x14)
 (ap:0<=x19)
 (r16:x92 x19 x26)
 (aC:x_s x10 x17)
 (r18:xAC x27)
 (aG:0<=x0)
 (r20:0<=x29)
 (r21:xvq x23 x9 x0)
 (aL:xK7 x23 x9 x0)
 (r23:x9j x1 x9 x15)
 (r24:xvw x23 x14 x8 x2 x13 x1)
 (r25:x85 x24 x22)
 (r26:xKG x24 x3)
 (r27:0<=x14)
 (r28:0<=x3+x17)
 (r29:0<=x24+4*x2)
 (aB:J9A x5 x17 x8 x2)
 (r31:x_v x6 x23 x14 x18 x8 x2)
 (aJ:x_u x6 x23 x14 x18 x8 x2)
 (r33:xKI x4 x23 x14 x3 x8 x2)
 (aI:xKF x7 x23 x14 x28 x8 x2)
 (r35:xAB x5 x6)
 (aD:xgy x6 x4 x7)
 (aK:x9g x14 x15)
 (aM:x9g x27 x0)
 (aF:x85 x27 x0)
 (r40:J8j x25 x18 x23)
 (r41:x9g x28 x29)
 (aq:J89 x17 x25 x8 x9 x23 x11)
 (r43:J4E x6 x12)
 (r44:0<=3+9*x17+(-1)*x18+(-10)*x25+(-1)*x8+4*x9+(-1)*x23+6*x11)
 (aH:0<=7*x17+(-2)*x18+(-5)*x25+4*x11+x2)
 (am:0<=1+4*x17+(-2)*x18+(-1)*x25+(-3)*x8+(-3)*x9+10*x11+x2)
 (r47:0<= -3+(-8)*x17+10*x25+x8+(-1)*x23+(-8)*x11+(-2)*x2)
 (r48:J53 x13)
 (ao:bZa x27)
 (r50:J4r x8 x11)
 (r51:(0<= -2+x23+(-3)*x9+(-5)*x17+x6+x18+x8+x2+5*x25+(-3)*x11\/0<=1+(-1)*x23+3*x9+5*x17+(-1)*x6+(-1)*x18+(-1)*x8+(-1)*x2+(-5)*x25+3*x11))
 (r52:(0<=x12+x23+(-2)*x9+(-1)*x17+x18+2*x2+2*x11\/0<= -1+(-1)*x12+(-1)*x23+2*x9+x17+(-1)*x18+(-2)*x2+(-2)*x11))
 (aA:(0<=2+x10+3*x17+x6+(-1)*x12+(-4)*x25+(-1)*x8+6*x11+2*x2\/0<= -3+(-1)*x10+(-3)*x17+(-1)*x6+x12+4*x25+x8+(-6)*x11+(-2)*x2))
 : False:=by
 exact Gap74.uci (jYd x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)
  (ef2 yxX (l (o Jk4 (q (a (a (a jVl jVV) jVD) jVA)))) yyO (l (q (a Jlw Jnf))) (l (o (q (a JnO Jo2)) (q (a (a (a jVx Jgu) (v 8)) jVr)))) (l (q (a jVO jVA))) (l VzK) Jou JkS (l (q (a (v 6) Jlj))) Jgw Jim (l (q (a (a (a (v 8) jVc) Jgy) jVm))) (l (q (a (a (a jVA jVr) JgJ) jVX))) (l (q (a yMI Jg9))) Jh9 (l (q (a jVi Jhd))) (l VzC) (l (q Jri)) JgS JiE (l (q (a (a jVU xKA) jVj))) (l yMx) (l (q (a JkV Jg2))) (l (q (a (a (a (a (a jVR jVq) (v 8)) (v 2)) jVL) (v 1)))) (l (q yKr)) (l (q (a Jny Jgv))) Jl6 (l (q (a (v 3) jVT))) (l (q (a jVf Jgk))) (l (q (a (a (a JRl jVg) xcf) Jgk))) (l (q (a (a (a (a (a Jgi jVR) Jge) jVZ) xcf) Jgk))) (l (q (a (a (a (a (a Jgh jVU) Jg9) jVn) xKD) JgK))) (l (q (a (a (a (a (a (v 4) jVR) Jge) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a (v 7) jVR) jVq) jVz) (v 8)) (v 2)))) Ji6 Jht (l (q (a jVK jVo))) (l (q (a jVX jVj))) (l (q (a jVm (v 0)))) (l (o JhN (q (a (a jVZ Jiq) jVU)))) (l yPu) (l (q (a (a (a (a (a (m 15 jVT) (m (-20) jVv)) xcf) Jig) JgJ) xnV))) (l (q (a jVQ JiZ))) (l (q (a (a (a (a (a (a (a (k 3) (m 9 jVT)) jVn) (m (-10) jVv)) jVA) Jhw) jVR) Jlf))) (l (q (a (a (a (a (m 7 jVT) Jgo) (m (-5) jVv)) Jke) (v 2)))) (l (q (a (a (a (a (a (a (a (k 1) JhA) Jgo) jV9) Jld) Jkc) yyo) (v 2)))) (l (q (a (a (a (a (a (a Jg7 Jsp) (m 10 jVv)) (v 8)) jVR) Jrw) jV8))) JSd (l yKU) JR9 (l (o (q (a (a (a (a (a (a (a (a JRf Jkc) yPp) (v 6)) jVZ) (v 8)) (v 2)) yCQ) Jso)) (q (a (a (a (a (a (a (a (a JnP JnB) (m 5 jVT)) jVQ) jVn) jVA) jVH) (m (-5) jVv)) Jsc)))) (l (o (q (a (a (a (a (a (a jVI jVU) xKA) jVg) jVZ) jV7) xnV)) (q (a (a (a (a (a (a Jl0 jVR) jV6) jVT) jVn) jV8) xhL)))) (l (o (q (a (a (a (a (a (a (a yFt JlC) (v 6)) jVN) JYB) jVA) Jlf) jV7)) (q (a (a (a (a (a (a (a yEk JlB) jVQ) jVI) ywm) (v 8)) JQz) jV8)))))
  (d 40 (d 35 (s 4 10 12 0x29021f10a41606118771dd0e199f70) (s 3 10 14 0x5a053207c450ca35150942681a10d9e5e80)) (d 35 (d 36 (jU 6394383 0x8426d1f8d46f85dbe2f69be5f4d0f47f2b) (d 6 (s 3 8 18 0x40211ac0bbc010c161084344c2b1b61945b0) (d 4 (jU 7508499 0x2e1650a3c893e3c6323d4770023c24e3eaf8d06a262a3ebc) (s 3 12 18 0x7482f0060493b3120a2841401931934b96c141420d20807820b410)))) (d 36 (d 6 (jU 7473807 0xb62b69c0c01e28ece370d9d61cfd3e4112a0d) (d 1 (d 4 (d 48 (uA 0xad4041) (d 49 (d 50 (s 3 9 20 0x50a00842351402050041b8410084020502821091c120c) (d 51 (uGX 0x20a44a85021408d2b6) (d 52 (uB6 0x1049326e488132c85499) (d 53 (uBb 0x200814120cc48456a050291) (jU 7508374 0xc8885adbf54de4d4c9d32020d8d96358e316a611369090f60))))) (s 3 9 21 0x1804030946a0c0c01008142184100840207082122c84120c))) (jU 9669138 0x1875f1591c7e6cf2fa9872fb68a5071d838909db9e4a70e789c7)) (d 4 (uCD 0x270fbc7e79f8dc65b85cf5e8001f0fc7cdaf01078e18) (jU 6392218 0x523e606c79cc8fd55075495e28f8843e3e2fe32941191f38c)))) (jU 5247505 0x502af965424b2e2e29f75ec2c8ae449163))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,ap⟩⟩,⟨⟨r16,aC⟩,⟨r18,aG⟩⟩⟩,⟨⟨r20,⟨r21,aL⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨aB,⟨r31,aJ⟩⟩⟩,⟨⟨r33,⟨aI,r35⟩⟩,⟨⟨aD,aK⟩,⟨aM,aF⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,aq⟩⟩,⟨⟨r43,r44⟩,⟨aH,am⟩⟩⟩,⟨⟨r47,⟨r48,ao⟩⟩,⟨⟨r50,r51⟩,⟨r52,aA⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem qRL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ℤ}
 (r0:x92 x16 x8)
 (r1:bZx x17 x24 x8 x6)
 (r2:xce x17 x10)
 (r3:J5H x18 x16 x6 x13)
 (r4:J5I x19 x6 x18)
 (r5:J4x x20 x26 x2 x12 x3)
 (r6:xb9 x6 x9)
 (r7:0<=x6)
 (r8:0<=1+x13)
 (r9:J4n x6 x13 x21 x25)
 (r10:xAz x6 x13 x21 x25)
 (r11:x9j x24 x21 x11)
 (r12:0<=x16)
 (r13:x92 x16 x24)
 (r14:J5F x8 x14)
 (am:xAC x25)
 (r16:0<=x0)
 (ap:0<=x26)
 (r18:xvq x21 x7 x0)
 (aA:x9j x1 x7 x12)
 (r20:xvw x21 x11 x6 x2 x10 x1)
 (r21:x85 x22 x19)
 (aF:xKG x22 x3)
 (r23:J4p x23 x20)
 (r24:0<=x11)
 (r25:0<=3+x3+x14)
 (r26:0<=x22+4*x2)
 (r27:J4q x4 x14 x6 x2)
 (r28:x_v x5 x21 x11 x15 x6 x2)
 (r29:xAB x4 x5)
 (ao:x9g x11 x12)
 (r31:x85 x11 x12)
 (aC:x9g x25 x0)
 (r33:x85 x25 x0)
 (aB:J8j x23 x15 x21)
 (r35:0<=31+9*x14+(-1)*x15+(-10)*x23+(-1)*x6+4*x7+(-1)*x21+6*x9)
 (aq:0<=17+4*x14+(-2)*x15+(-1)*x23+(-3)*x6+(-3)*x7+10*x9+x2)
 (aD:0<=59+17*x14+(-3)*x15+(-16)*x23+(-1)*x6+10*x7+(-5)*x21+12*x9+2*x2)
 (aG:0<= -30+(-8)*x14+10*x23+x6+(-1)*x21+(-8)*x9+(-2)*x2)
 : False:=by
 exact Gap74.uci (jYK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)
  (efn yKv (l (o JiG (q (a (a (a jVg jVf) jVA) jVQ)))) (l (q (a JQm Jar))) (l (o JYQ (q VwM))) (l VwO) (l (o y_2 (q (a (a jVl jVN) jVP)))) (l yMN) Jle (l (q JRg)) (l (q (a (a (a (v 6) jVL) JgI) jV9))) (l VwQ) (l (q (a (a jVp jVW) xnV))) Jim (l (q (a jVr JgU))) (l yVY) yVR JgS Jk3 (l VwS) (l yMO) (l (q (a (a (a (a (a jVx jVJ) (v 6)) (v 2)) jVB) (v 1)))) (l yKx) (l (q (a Jl4 Jgv))) (l (o Ji3 yKs)) Jrx (l (q (a Joi jVK))) (l (q (a jVO Jgk))) (l yMP) (l (q (a (a (a (a yJR xhL) jVM) Jgi) Jgk))) yBZ (l yyp) yZX yVS JYO (l (o Ji3 (q (a yz9 jVW)))) (l (q (a (a (a (a (a (a (a (k 31) (m 9 jVK)) jVo) (m (-10) jVU)) jVQ) Jom) jVx) Jig))) (l (q (a (a (a (a (a (a (a (k 17) Jjg) Jg5) jVR) Jog) JhG) JnC) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 59) yyr) JjI) (m (-16) jVU)) jVQ) yys) yBM) JZp) jV7))) (l (q (a (a (a (a (a (a JsR Jra) (m 10 jVU)) (v 6)) jVx) JQr) jV8))))
  (d 23 (d 4 (uY0 0xaf29d1707d7d102c3d0f7c) (d 3 (jU 5280270 0xaf29d1707d5d10343d027c) (jU 5280270 0xaf29d1707d6d182c3d027c))) (d 5 (d 29 (d 34 (jU 5280268 0x8f9d392f0858510243d784) (d 4 (s 3 7 17 0x181470888250492880a60c561009c0) (d 3 (s 3 7 18 0xc0a388480a822944053256b08020548) (s 2 7 20 0x383928622203110cf08413a58328201031c)))) (s 3 8 19 0x726133c063a0a4c0a091200828103131a0a420)) (d 34 (d 4 (s 3 8 13 0x13a70c0d088181090830410b80) (d 3 (jU 5280142 0x9f3fc99707d5d10343d027c) (jU 5280142 0x9f3fc99707d6d182c3d027c))) (d 4 (jU 6394384 0x7c6396f3f4d86e3f1f8045cf478bf213) (d 1 (s 3 7 17 0x2824c053462c9830d39448980c8c19) (d 3 (jU 6392340 0x1f3386de2dc6fc001f1f1f19f4f1d86fc00738c) (jU 6392342 0x7cce1b78b71bf0007c7c7c67ce4e28106fc00738c)))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,am⟩,⟨r16,⟨ap,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨aA,r20⟩,⟨r21,⟨aF,r23⟩⟩⟩,⟨⟨r24,r25⟩,⟨r26,⟨r27,r28⟩⟩⟩⟩,⟨⟨⟨r29,ao⟩,⟨r31,⟨aC,r33⟩⟩⟩,⟨⟨aB,r35⟩,⟨aq,⟨aD,aG⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def uABV:RArray Formula:=(efBM (l yUM) (l (q (a (a JiX jVU) JfS))) yJL ywn Jhp (l (q (a (a jVv Jgy) xed))) (l (o JhN (q (a (a jV9 JgJ) JfV)))) (l (q (a jVs jVG))) (l (q (a (a jVs xed) jVR))) (l (o (q (a jVV jVJ)) (q (a (a jVV JfV) jVU)))) JjN (l (q (a (a (a jVX JfV) jVG) (v 8)))) (l (o Jk1 (q (a (a (a jVm xed) jVJ) jVA)))) (l (q (a JnW Jgl))) (l (q (a jVm Jgs))) (l (q (a ywi Jn0))) (l (q (a (a (a JUV Jgy) jVA) jVS))) (l (o (q (a yBg Jo1)) (q (a (a (a yxk JgJ) (v 8)) jVl)))) (l (q (a y_l jVA))) (l (q (a jVd jVz))) (l (o (q (a y_t (v 8))) (q (a jVw jVu)))) (l (q (a (a jVa JfR) (v 2)))) (l (q (a (a jVa jVh) (v 3)))) (l (o (q (a (a jVy Jgg) jVH)) (q (a (a jVy jVi) jVP)))) (l (q (a (a jVt jV4) (m 4 JfR)))) (l (q (a (a jVt (v 0)) Jgv))) (l (o (q (a (a jV1 jV0) yMe)) (q (a (a jV1 jVj) JgA)))) (l (o JhZ JRE)) (l (q (a jV3 JfX))) (l (q (a yCE Jck))) JXs (l yPv) (l (q (a Jjc Jra))) JYu JYi (l yUR) Jgw (l yxQ) (l (q (a (a (a (v 8) jVS) Jk0) Jap))) (l (q (a (a yJN Jj6) xmJ))) (l yYm) (l (q (a yxN Jgq))) Jh8 (l (q yDb)) yMb (l (q (a JRe jVv))) Jnt yz1 JgS Jn9 (l (q yPw)) (l V3z) yBp (l (o yYn (q (a (a (a JQ5 jVR) jVA) jV8)))) (l (q (a (a (a (a (a jV5 jVn) (v 8)) (v 2)) jVT) (v 1)))) (l (q (a jV0 jVw))) (l (q (a jV4 jVd))) (l (q (a JoM Jgv))) (l (o Jo7 (q (a JfY jVa)))) (l (o Jo7 (q (a JQj jVt)))) Jh3 (l (q yD2)) (l (o (q Jhr) (o (q JhB) y_u))) (l (o Ji3 y_u)) (l (q (a Joi jVW))) (l (q (a jV0 Jgk))) (l (o (q jVA) (o (q JnZ) (o (q (a Jg7 jVx)) (o (q Jlw) JZ7))))) (l (o JhZ Jpd)) (l (q yJS)) (l (q yJT)) (l (q (a (a (a (a (a Jgi jV5) Jgo) jVO) xcf) Jgk))) (l (q (a (a (a (a (a Jgh jV3) Jgq) jVb) xKD) JgK))) (l (q (a (a (a (a (a jVY jV3) Jgq) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jV5) jVn) JfW) (v 8)) (v 2)))) Jje JhX Ji6 Jif yBq yBr (l (q (a xmJ jVj))) (l (q (a Jap (v 0)))) (l (q (a (a jVb Jik) jV5))) (l (q (a x8Q Jgg))) (l (q (a JfW JfR))) (l (q (a JjW Jrb))) JYx JYo (l (q (a (a (a (a (a (a (a (a Jii (m 7 jVW)) jVb) (m (-7) x8P)) (v 8)) JnB) jV5) Jg6) (v 2)))) (l (q (a (a (a (a (a (a (a (a Jih yz8) jVb) VzD) xKD) JQB) Jpe) JS7) jV7))) (l (q (a (a (a (a (a V3A Jld) (v 9)) jV5) JkM) (v 2)))) (l (q (a (a (a (a V3A Jld) Jkc) JS7) (v 2)))) (l (q (a (a (a (a (a (a (a (a (a (k 26) (m 15 jVW)) JQk) (m (-13) x8P)) xcf) (m 13 (v 9))) (m (-7) jV3)) yyu) (m 13 x8Q)) JiT))) (l (q (a (a (a (a (a (a Jj0 JRW) (m 10 x8P)) (v 8)) jV5) Jnv) jV8))) yOD (l (o (q (a jVK (v 5))) (q (a Jnl jVE)))) (l VzH) (l (o (q (a (a (a Jlo jVT) jVN) jVn)) (q (a (a (a jVR jVg) jVI) jVZ)))) yJz (l (o (q (a (a (a (a (a jV2 jV6) jVO) Jij) (v 8)) JnT)) (q (a (a (a (a xKA jVb) Jik) jVA) JoC)))) Jnm JhL (l (o (q (a (a JRa jV7) jVL)) (q (a (a ylu jV8) jVk)))) (l (o (q (a (a (a (a (a yK0 (v 8)) jV5) jVn) xnV) JfY)) (q (a (a (a (a (a Jlz jVA) jV3) jVZ) xhL) x8P)))) (l (o (q (a (a (a (a (a (a Jnh Jo1) jVl) jVH) Jj9) (m 7 jVK)) jV4)) (q (a (a (a (a (a (a JUV Jn0) jVS) (v 2)) Jja) (m (-7) jVK)) jV0)))) (l (o (q (a (a (a (a (a (a yJA jVL) Jap) JgX) jVE) jV8) Jij)) (q (a (a (a (a (a (a yJB jVk) xmJ) JgI) (v 5)) jV7) Jik)))) (l (o (q (a (a (a jVN jVW) jVH) JfY)) (q (a (a (a Jn6 jVx) (v 2)) x8P)))) (l (o (q (a (a yCb jVW) JfY)) (q (a (a yKH jVx) x8P)))) (l (o (q (a (a (a (a (a (a (a (a JoD jVJ) jV3) jVW) (v 8)) jVO) JfW) JfR) Jij)) (q (a (a (a (a (a (a (a (a Jrj jVG) jV5) jVx) jVA) jVb) x8Q) Jgg) Jik)))) (l (o (q (a (a (a (a (a (a (a (a yKZ jVI) jVA) jVW) jV8) jVQ) JfW) JfR) JfY)) (q (a (a (a (a (a (a (a (a yL0 jVN) (v 8)) jVx) jV7) (v 6)) x8Q) Jgg) x8P)))) (l (o (q (a (a (a (a (a (a JYz jV3) jVZ) jVA) jV8) JfR) jVR)) (q (a (a (a (a (a (a (v 6) jV5) jVn) (v 8)) jV7) Jgg) jVU)))) (l (o (q (a (a (a (a (a (a (a xed jVJ) jVg) jVn) jVO) Jij) (v 9)) jVk)) (q (a (a (a (a (a (a (a ywg jVG) jVT) jVZ) jVb) Jik) jVC) jVL)))) (l (o (q (a (a (a (a yPw (v 5)) jVH) jVQ) jVk)) (q (a (a (a (a (a (a JRi jV6) (v 0)) jVE) (v 2)) (v 6)) jVL)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 1) Jgy) jV3) jVZ) (v 9)) jVP) jVW) jVA) jV8) jVQ) JfW) JfR) Jij) jVL)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a JfZ JgJ) jV5) jVn) jVC) (v 3)) jVx) (v 8)) jV7) (v 6)) x8Q) Jgg) Jik) jVk)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (k 1) JgJ) jVG) jVz) Jj6) jVN) jV8) jVO) JfY) JfW) JfR) JnT)) (q (a (a (a (a (a (a (a (a (a (a (a JfZ Jgy) jVJ) jVu) Jk0) jVI) jV7) jVb) x8P) x8Q) Jgg) JoC)))) (l (o (q (a (a (a (a yFy jVN) jVC) Jik) Jgy)) (q (a (a (a (a yPq jVI) (v 9)) Jij) JgJ)))) (l (o (q (a Jl0 (v 9))) (q (a jVI jVC)))) (l (o (q (a (a (a (a (a (a (a (a Jkm xhL) jV3) jVA) jV8) jVQ) jVZ) (v 3)) jVq)) (q (a (a (a (a (a (a (a (a yz2 xnV) jV5) (v 8)) jV7) (v 6)) jVn) jVP) jVK)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a yz2 jVG) jV3) jVI) jVZ) jVC) jVi) (v 5)) jVx) jVQ) x8P) (m (-7) jVK)) jVk)) (q (a (a (a (a (a (a (a (a (a (a (a (a Jkm jVJ) jV5) jVN) jVn) (v 9)) jVh) jVE) jVW) (v 6)) JfY) (m 7 jVK)) jVL)))) (l (o (q (a (a (a (a (a (a (a (a (a (a yJC Jja) jVK) (v 5)) jVx) (v 8)) Jgg) Jik) JgJ) jVk) jVJ)) (q (a (a (a (a (a (a (a (a (a (a yUJ Jj9) jVq) jVE) jVW) jVA) JfR) Jij) Jgy) jVL) jVG)))) (l (o (q (a (a (a (a (a (a (a (a (k 1) Jg6) (v 2)) jVK) Jgo) (v 6)) jVO) Jij) jVU)) (q (a (a (a (a (a (a (a (a JfZ Jga) jVH) jVq) Jgq) jVQ) jVb) Jik) jVR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a yE3 jVx) (v 8)) jVQ) jV3) jVZ) (v 9)) jVk) jVR) jVD) jVN)) (q (a (a (a (a (a (a (a (a (a (a Jnb jVW) jVA) (v 6)) jV5) jVn) jVC) jVL) jVU) jVB) jVI)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a JPO jVI) jVA) jVL) jVH) Jgv) jVK) jVG) jVx) jVQ) (v 5)) JjI) JZs) jVC) jVR)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jV5 jVN) (v 8)) jVk) (v 2)) JgA) jVq) jVJ) jVW) (v 6)) jVE) Jlu) JQj) (v 9)) jVU)))) (l (o (q (a (a (a (a (a (a JRa (v 8)) jVk) (v 5)) jVM) jV7) jVQ)) (q (a (a (a (a (a (a ylu jVA) jVL) jVE) jVo) jV8) (v 6))))) (l (o (q (a (a (a (a (a jVI (v 6)) jVn) jVO) (v 3)) Jge)) (q (a (a (a (a (a Jl0 jVQ) jVZ) jVb) jVP) Jg9)))) (l (o (q (a (a (a (a (a (a (a (a JnM (v 8)) jVk) jVG) jVW) (v 2)) jVn) (v 3)) jVo)) (q (a (a (a (a (a (a (a (a JRd jVA) jVL) jVJ) jVx) jVH) jVZ) jVP) jVM)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVA jVL) jV8) Jj9) Jg9) jV3) (v 9)) jVQ) jVZ) JQj) jVr) JgX) Joe)) (q (a (a (a (a (a (a (a (a (a (a (a (a JhB jVk) jV7) Jja) Jge) jV5) jVC) (v 6)) jVn) JZs) jVc) JgI) JRq)))) (l (o (q (a (a (a (a (a yz2 jVJ) (v 8)) jVk) jVP) jVD)) (q (a (a (a (a (a Jkm jVG) jVA) jVL) (v 3)) jVB)))) (l (o (q (a (a (a (a (a (a (a (a JPO Jgh) Jlt) (v 5)) (v 8)) JiY) Jgy) jVD) jVk)) (q (a (a (a (a (a (a (a (a jV5 Jgi) JnU) jVE) jVA) JiQ) JgJ) jVB) jVL)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 8) jVk) jVQ) jVc) JSa) (v 9)) jVR) Jgd) Jg9) jVW)) (q (a (a (a (a (a (a (a (a (a Jhr jVL) (v 6)) jVr) yyv) jVC) jVU) Jgt) Jge) jVx)))) (l (o (q (a (a (a (a (a (a (a (a (k 2) (v 8)) jVT) jVk) jVQ) jVH) JgX) JSa) (v 9))) (q (a (a (a (a (a (a (a (a Jg7 jVA) jVg) jVL) (v 6)) (v 2)) JgI) yyv) jVC)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) Jgy) jVm) jVA) jVT) Jgd) jV3) jVZ) (v 9)) jVQ) jVH) JQj) JgX) Jg6) JY9) jVD)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a Jg7 JgJ) jVX) (v 8)) jVg) Jgt) jV5) jVn) jVC) (v 6)) (v 2)) JZs) JgI) Jga) JsH) jVB)))) (l (o (q (a (a (a (a (a (a (a Jp4 (v 5)) jVx) jV3) jVZ) JfY) jVr) jVD)) (q (a (a (a (a (a (a (a jVk jVE) jVW) jV5) jVn) x8P) jVc) jVB)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a Jhr jVR) jVX) Jgl) jVM) jVQ) Jgc) jV3) jVZ) JgB) jV8) Jgd) Jij)) (q (a (a (a (a (a (a (a (a (a (a (a (a (v 8) jVU) jVm) Jgs) jVo) (v 6)) Jgj) jV5) jVn) Jgu) jV7) Jgt) Jik)))) (l (o (q (a (a (a (a (a (a (k 7) jVG) jVn) Jq1) (m (-5) x8P)) Jir) jV7)) (q (a (a (a (a (a (a JgY jVJ) jVZ) Jsb) (m 5 x8P)) Jid) jV8)))) (l (o (q (a (a (a (a (a (a xnV (v 5)) (v 2)) JfY) JjI) jVL) jVB)) (q (a (a (a (a (a (a (a jV2 xhL) jVE) jVH) x8P) Jlu) jVk) jVD)))))
private theorem ab {c:Context} (h:known c (follow uABV.get 58 false)):False:=
 Gap74.udp (d 66 (d 62 JE (d 62 JF (d 76 JG (jU 7445136 0x176c7f13ab1fbfbaf3f23233084186306014c37ff)))) (d 62 JE (d 76 (d 66 (d 20 (d 74 (jU 10754705 0x35114819b4387f343f687c21f4b4408243f3b9c882ff15ff87f90e20a7) (s 5 11 12 0xa5011012c044ca051402704209485234)) (d 74 (jU 10492687 0x36a09c06f898087c084c82d20087a59ec827951fa1e5743ca1f2f) (d 17 (jU 5317263 0xa5f9112e11a719009b40e7d42c031b3) (s 5 11 15 0x349c21c280089bc0a280c511030a8561488916c43)))) (d 62 (d 66 JH (d 66 (uRK 0x140470862328e8a09c210951f) (d 74 (jU 10754833 0x5411c12669a08367defec3ec8f8f4cf328fe0d9f41f43ec60c60d2f) (s 5 12 10 0x524042028834e328a02702102511f)))) JG)) (d 74 (jU 7510801 0x4cded10720c5fda18f8afae3f8f2e320100432e1705927) (jU 7510801 0x1337b441c90e5fda18f8afae3f8f2e320100432e1705927))))) h (by decide +kernel)
private theorem ai {c:Context} (h:known c (follow (follow uABV.get 58 true) 59 false)):False:=
 Gap74.udp (d 62 JE (d 76 (d 62 (d 66 JF (d 66 (d 20 (d 74 (uDO 0x1931ff02cfd9f07d1b0173a0a4a1f0e07ce1c870a7) (s 5 11 12 0xa5011012c044aa091402704209485234)) (d 17 (jU 6333070 0x3ebd484b3ca889fa4e7e86889022163f3) (d 74 (jU 10689172 0x64ab42b621e0dce87ed0f843e9488411978dce905373a1110e4dc93b70e81208f) (s 5 11 15 0x349c21c2800897c12280c511030a8561488916c43)))) (d 66 JH (d 66 (uRK 0x140470862328a8b09c210951f) (d 74 (jU 10754833 0x5411c12669a08367defec3ec8f8f4cb3291e0d9f41f43ec60c60d2f) (s 5 12 10 0x524042028834e228b02702102511f)))))) (s 5 10 11 0x5011c2588a8b09222084202911f)) (d 74 (jU 7510801 0x4cded10720c5fda18f89fae478f2e320100432e1705927) (jU 7510801 0x1337b441c90e5fda18f89fae478f2e320100432e1705927)))) h (by decide +kernel)
private def a8:=tree85 d (fun i=>[JI,JE,JJ,JK,JF,JL,JM,JN,JH,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jc,Jy,Jz,J0,J1,J2,J3,J4,J5].getD i JI) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uM6),(s 5 10 13),(s 5 12 15),(uEj),(uW),(uMC),(uNo),(uHU),(uAw),(uKp),(uV6),(s 4 13 25),(uYd),(uFw),(uL6),(uAA),(uJA),(uVC),(uBw),(uVy),(uIB),(uA5),(uFG),(uBT),(uGl),(s 5 11 12),(uAU),(uZI),(uBc),(uA8),(uMY),(uJ3),(uCt),(uBp),(uVG),(uBo),(uBb),(uEk),(uIg),(uCs),(uA0),(uEU),(uEy),(uWo),(s 4 12 22),(uVJ),(uYT),(uYP),(uQ0),(uOG),(uRD),(uTz),(uG8),(uGj),(s 5 10 12),(s 4 14 25),(uKf),(s 5 11 14),(s 5 10 17),(s 4 16 23),(uFr),(uDg),(uIv),(uCN),(uVd),(uOb),(uAQ),(uIU),(s 4 14 27),(uJp),(uA2),(uFS),(uNW),(s 5 12 16),(s 5 10 19),(uD2),(uKH),(uNn),(uHm),(uM0),(uQ9),(uDd),(uEJ),(uNG),(uFT),(uOe),(uE3),(uC5),(uEl),(uWV),(s 4 12 23),(uDO),(uCo),(uGD),(uNs),(uGm),(uU),(uHW),(s 5 12 19),(s 5 11 19),(uD0),(uFJ),(s 4 11 25),(uSP),(uEt),(uIG),(uAI),(uFA),(uXB),(uQC),(uNm),(uDG),(uRK),(uKj),(uDM),(uJe),(uDn),(uR),(uGo),(uHf),(uMX),(uNh)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 7
private theorem aj {c:Context} (h:known c (follow (follow (follow (follow uABV.get 58 true) 59 true) 76 false) 26 false)):False:=
 Gap74.udp (d 23 (d 94 (d 12 JI (a8 (n75 ["?e~WZPru}ib1on@[;}Qk","w=.O@~T}uL=;`={9$2@R","e0hZ:5OUZ#O|Mo~wyU't","d]::{[a95/7Ps}Jc}pE<","l@v31F%Yuy[mhXSuoUFj","Fwn6|eAHsiLt~959s#|r","i6v[},65U3BV(u<CLg?>","g5)e[/=aWEW@ioj6.54I","<r#x.=>bTJ$mjm^DYD^]","ng2:R4;yIj{<=\\gS=+]^","tqn47v[?/^l8tqo?^g~(","5~_N*LDp'|L4?5.KK7@I","\\ngRGg6LD'2qV[;_9hTa","q6T/NNfI]b#5~)N\\@p/+","`e7;\\7|&{u^}.XeToi.Q","v+jn]EP0YmhhVlmi&zu{","@bF.Er_n02Q3Y4Sq3m*L","f]aB:kNzHJ{a)^&&LQ)m","<P8/kEDpR%4Rh81)n|W`","q;raK]H[z&(>YH1M5m\\<","(o4U?J#=AGe<,g:C`gp)","C0W*_c7vx<[T9||2%8N0","&gydxbf>*84svVMY+rL%","GQ;l&mx}:v:VIXM}.2%:","CR>J&>lX}l,$VutDoimH","\\t}c.mPKszu:cvw,.2ht","2uNNoN<2oo`M,i^w&S6G","UT]qoHRx[4<02L`C~[G_","w=GAT5l#y0;ip_h@aMq^","E,f[t',0#b3'S)MW;x[q","l4rHE[iRO\\}?I6+|K4%>","aj2y^_q[P3SB^Ne+eAhu","$uQMvDKgA:u[1Z$pLT/S",",h+s&O.NHJ1<G44CV~~R","KQ|3ULvlb:tp[H3l)|s~","cO<(|J=B=2'(C0_/jh=R","nMKR15i^"]))) (d 62 JE (d 62 (d 102 (d 74 (jU 10754708 (n75 ["%^&I>K=B.qOOxKb","#H`fBi?:lWhW$e6","6/NBruWALr.hY"])) JJ) (d 53 (d 27 (a8 (n75 ["@RvL8fh3mLlmz^($CW8j","}Kc=5Nw97Svq^_JJ7%AK","|2:T\\n]_J582~tDp8C0]","P_j<1Oh70}AcXP^5as[1","c)]3m^8u&]wbJ2B(lOrk","uHybQacuzL?fF04Russu",":^?2t#YJ89)olVvX;4d0","<26N]4aQMp1L7<CmF{]Q","(0`&oEjr3NdO44g[}tB{","^ZjT)p^uJKbVC'V8f%PJ","B&r9FhG|A_x8G`fbP$md","+()7z,V[l/r#rjXpGr[p","[&$V`\\EL<;a9~XY64?_H",".WQ9JJzV[T<s(Fkh|3zt","+gwb&{^=0Y~p&c/z'?js",";);7`..k9NGem%VCy@$8","'yZ(B|WH:P&G($W\\:UkS","C1,OHWa\\@I7yr._J;_1J","+5:~<Ef%wy5d\\tGs@<'=","ccBl^KeQNE?|MiCCh1@v","CAw)Q~rCE]lGY|t7lzow","WT0gO>sFDt3/F]V.7`s?","cowd\\zL<QME4rRgc'?ef","SWWC%UuFp6h'Z5L:GM5q","?x9qz)1[R\\vH:<=sqVT?","A8>)z^eqJYQU*+d,1/Z5","f}^_$_pmAj^@P`8y@dp=","ka]9,/ewNqY5uu>S[DNO","rUp{IwQ*$OR@T7kmAq/J","GVQeQ%Zb(?ag8Kr%z3Z(","e3lX0wJ1>aT2p_h{rq~w","%HGX(q1ukRzCtLW(r^nJ","CBZ;tcZI|(&(x;7,DRYI","CR1@<^Xk\\$j8VP|i]{$)","EdU9~R6v2TgEN+tvPs`H","R+IaSK8I$=\\fE?'K5mD6","GR:>$^%Vb7(7m048(6Kh","f>8\\'LwcW"])) (a8 (n75 ["$%v`3eYyH+MuWY6P7n#=",",Y(qT64igGxc:d6d*4p$","A'%EkcJ^'|,1Yu+=X$v@","FLBpeFP7yT\\;ko^++^s4","g$@f~r3</)zs\\&b_f,p8",",a_gNw/'kr=&z2z1d[l3","7`&Km[%:H*lv3`jg9}@x","F>gDp],|oKos5iWDsw2W","XKR&R]&MAf3~%=Kt<B(K","|)jl9G='QK}94.1E`Z5;","[IMtn;_V[1M:pph;g<O3","+Vi4&azs0Cx]8&QyckYv",">g,\\v?nK+O\\O.D68=(5b","YHH<8USqz>;k.2$h<1B.",".up~#z>5\\,rX6FhG&,DL","@bmB_sZ7OHWRc_Ye6`p[","fI/#G551qq|kls|qah*=","I#_XS1$G+n4G=N:y'CGj","ND~ppIJ,aQJz5`yB:Ql+","dk:xr?\\|Y9]SLEmHw/<k",")mfzDAZ{"]))) (a8 (n75 ["Q7/{h+8&txa~eK+BS,H0","L*C;p{pR@3]&5V*}{x7:","/zBwShvI@>u)tl5}M0rz","5$*{)1S,;rrXTGJ<*Ei}","&>.Je|l_Xbe6V#cw^;}~","Wp)~yQ8S,KWpKZjsfQ_q","\\Y/W{El11J~L|kwh+c_>","5PCj?^iu<QmyqkaITFx,","l;dK^#[lS`dEikf9x3mj","[|\\mk*N_D{X_~c@2Tl5@","iQ9j:KWe)]TNSM{xLd6|",">9_Fr+neL?r@T;5l<#`(","6NzX5_'i\\,:nv6Pb~mkZ",">Gj)ji|5bSJFb+,*i<`H","Gg)_;|UrM+Y;%3Ch8/c*","B.6Rb6e#]jb]er5:.g+z","`Yy9{'A:Pt9kQp~sRV&j","psR%(g'vpz=fHL<T4&<z","X|BGch%W$FxGF{jt}ot+","F{Bt+|+i=N>,,wFz2+/o","KB(<\\\\o)|qpJX0A/7AVJ","m'rh4?s8S55#j/Zl\\%Fp","IilzYJWO{?Ss)5h`RC1D","Nn;3)7x9oE5+y,B6HpcA","ECqVYl\\%xwlPYZ~;DjHP","_'LQGD]3:kE3R?SI/0CW","xW1>IKEkE9%O@;h#c9h,","oFSTc2V<S>wIi(p3GFU`","TX@'9*/`lUY;;tZZ=eb&","}GPqc<@QC>k5=4,dmqN(","ndJA_9n+NU~':$"])))) (d 9 (a8 (n75 ["&?*_Qy3h7GTQWE*H.MvI",">l)Q&<RH:r>k#Rq+eJ%%","1k<Fd`e1/uW}~Of)1fHK","d8m{}4p|\\~v}S93`T>u)","%B~|Y``QT*YW?=Y$q]~,","FsLOPVG:xOB`wMm)\\g.x","Q0BSrY,*@O,PkT,hM?K}","fVSC`.r2M,;x+s#.8PA6","B10}cjvUhbsv[HZLMrq[","H`P+JKTsWwp<=m=D~IN/","[]N>[U>sjsI8OnkQa#r(","@^K1UbWMke*1yidOV7jd","\\futQ`PJ`9|xfX28`fYM","xN4O[CnDi~JKX|d)8XAV","XSp.^jvUrxp,7HIBh;[U","C`M6~M'K;+xkh#UM}@YD","Hx('0IosVV2.Mz\\F=|z7","(57<apVO^\\7`/rK#$&Z`","&{07{e[ez*`>ySblJT}D","vFrQ})BVB@K2NqGJM(_}","F}.^swqDjFGU>N|J3Tcm","8Y+sJ._$Dh~':M*Z8]+M","A{j9p3Qeq\\HtG.yuV0mM","Q9}.I#\\b=lL(<Q<BngmO","J\\(@TlyG8|*`zZ6EFAsP","jadL.\\G\\970K:7]1>1o)","eJyqcFTAW]x:v,xG)by]","3p]+?$ggie]JbQ999U42","o>K5*aCZm+p][mZiY+Eb","=(U8j4B**@A~j40[eeHb",")*&7>c}g_G|}Vn#s{l'C","<5H9~'8k*EYfJ'[Wqv)}","_B1,xs`4}^nLG?g`r@l%","meqq7`ufBrDS$*nj?7CF","i]g8^^TS|r;4DGf,yp~`","zZt$TKCcGoV2h$J.s{af","9\\On;#<5T,}J$1+I*u6e","f=ZzwS*ecvD?XaEh.u}#","82h/|I@#kpM~DdoH(F5d","{BU;d0\\@U`3~NT{t}wj9","<Y@yN<'G:M9w|<<lIrRy","F)54d9>9@np]drY6HuK%","J'"])) (a8 (n75 [":O7U605Fm6mE7>&%B<$N","rqD>;l`6@P'dnZiH.A/'","s;{t[P7WnWsMOKI/Gwj4","RNSIUka.@D~jd'.E{*;Y","s's5mx[c5IAWoZLG3,UN","*(<M2,_ADIVKU86~0q*Y","<gx3*Omj<,WQv>v/GlDz","IXTqnSBf`uAIL1F9hTcz","WVJO#YhB]02QM,r*NkO*","t#*=/aIEj8l:yM]kh&?z","&begKU?e,^|$4dD|Y4Yx","yyAb1n.^wcD|71:JA}_N","K^ix;YR0BwN^h5ubR%~\\","KHS<qB>eG$O@7clYBqz@","S)i#b~/w,`xm895=Sl)O",";im4.EZSO>k:,l1$S|hQ","<h@8hzn\\BAV}[Q|aPWJt",".:iN"])))))) (d 66 (a8 (n75 [".\\3lJ<.ztTeC9p.c_@Av","TgA9PcD\\_*lz4aH%MNJ4","OIS5<:MEZaFoRH+DYsOG","HLd*avjw&aR5M~ttT7&m","VB%rR9[D6C*&%bag1HPP","Kpmj8mV,%OL<@n/10}mb","xSzft2s3;tdy_e;U)?k8","Y`z\\ndPt/GTh8^pS~_<x","aY\\P<a4Aw>asYL9JnM(/","#qnOCU,#,YmJgzK0liCw","(r_^zBuy^>DLu@XY:T1I",")(}yG+PqXcVSv<=X64[C","5N(2cNJ.h_1_3x*`APzj","{n^53XK'.k5YB1w0q$,#","?Y&;>CB5?v)VKI?HV'Zi","jjBc+G(FL>)Cdb:d(q@P",">|l7=iYIAf\\kj**z}5FK","tK3$F^ZjUGK,p<=r71gl","WnWieBTrVR3]5[cfAuC}","7_/3H'8^*faD"])) (d 20 (a8 (n75 ["%9pWFoqLkknwLUJQuX#`","I1l+uSMk`|^Ex\\D;Wvad","24WQrvBYGQLQ_aK00t#Q","x30&B:ome$s)=C:MNn&>","^DoMUt1J|eBR4e|+<B?p","4a0IGBsW&M1l]Y'2'1*S","K`fgSlYO$o2>A';4j;ex","}|.58330OleeH2nC>f4v","lCGP\\{$~Z~`Mg{w6Y4HF","*WIc,OG7#^gp7VK2mBxS","]k;I>LKD9}1r;hg4v])v","rePzg=?je66Vy)`htp9#","ZEs/<w^fpWRYHb.@1qmA","#hOh3Qh3rhx+{)K&Gy9B",":<*+;L$6v(:$c.d||Q9'","$DJ^{fR`sWodhaiK^)H&","[slh>*q@&ej3F?BbWiF8","OE,NaGNZ+U}Bt{]<q1aI","USu'HqfG'Atvz#>5=Z3K","jzcUiD'/=681TT9Q.ni0","j,*nd3/NapUXOtoJKJ4S","AjgP597If9C_o+%y1~(8","a@8QZkx2pEf6r8qXhL6d","{npNcv|d:~3M1XezhJGg","lm)AvEZ\\t4%JU%+6L(DJ","Tk8:~bSEHDFD]]/^zQFS","`ijj$lNz2GZy<*.~d_{\\","\\GgU@sG{n4Uv6nh'tbF;","|Or^TM.},l]_GiiLk5VB","7%'#9R.3y?iC{O3]GJaW","mSRs1l:o`NB&9o6$g^O6","sITwvDH3zu>ctdw4U.gf","e*A_Polg;m#iW1vE=%x+","',}{)_9H@(h/e_FL16x*","N6?x'HJ1h2Gw9zTE3g+J","m14d*^E1i6zSF+RE7z+C","{(~]bjwE85dQpdOECI;'","n;E+iy%)gBb$*(.or&~h","=^Pv/laGpbXN+;j*]J\\)","]aC)xHI1LV{jcx>tek\\t","wJ\\7?;bZP:%1XH58QFY(","cm$3OuL9Lm|K(1|:[O(E","f@1xU;}<THiy`Doy:S}U","D?9~q5MdxT#a\\63}wWuI","_7<,s4+4\\GsOC.[=UGOo","gev0q1Hi^fwh^"])) (d 62 JE (d 108 (a8 (n75 ["E&%mXRwA8;wt],Y%#k/D",">jd>|o3n2C,QJt0,HPE3","[9H(?<Itn#|{1Uw?_CH2","ySYt36#}8@fq,_+,GOrQ","q9F:H_R)@X|r9eB5:y%p","dUb`CO}8Kt6keRZ<c;oS","Vgi%^(t#$tB4xvgKR#m]","FMG?^[0^(}U*&L>f0F3a","wz7&M6I#[twJCaZuK\\^>","N2}\\)E#_3/XYPRFZ59r7","d<)%2Z`1v&I&FoG:bW50","QAuKO*/P}(5W4<Mdk#]t","^KMrv;:=^}t$'.jJ4V)H","cH+XG~_>8q8M6cEk{s22","sZoOpI>C)8FIYU=$^+8#","bEn?mh]c&aDlysM@}Q@#","cH3u${c@Qz5d}eOsb%tE","Nu`j4QreC@N2qK.b&RVS","/Dkq{a,[kxeD@;:#U;r0","&Cb|2S<Us2=s?Tq?dn+4","=5,MVg;`T=IT\\dcIjEj}","fqwaJbX>#Ys.1)APFr)v",",O;A).aTAk`XhoOs=1F)","Z2Uz8]l=a&#lWxPJ{4JF","`G.b1QzijnEEM?bIj%8_","Yr(IR`{]>dQSA:*RLn}h","`YUEmV^^j(%W*M7]jh??","02jn`X|s+agT^cl=E.+U","i1N[5>8\\6;wR?Mw9]~N+","svTdq33Y'yqpDGuX$(Qs","ekzH[ohOX@mN\\k.`=nJ_","GN>&5k.\\49a=\\+'aI7)\\","1#3MYq^<.N34zo;GJEd,","~_[V.k2Q|TwGcodvjG^0","+ZPFv;>=8T?I?pxVX?Jh","<1Axk3il2k*VMJoA5A4|","9\\6s&^nZ__F_.tl*8TL7","e[P.Qm|<UNMP`6v4L)w:","#<X{1tJ^+@UF4DfB\\4Fo","iMGO/gMF9IEP+?=cSD&d","k?Z%[#wiTy/llJURkOR.","z1#m_x<7K89}Qo[ct+M<","LYNRL,w&3czBY3SYSo,i","VI4s=Y4'A,E*zt*7H\\=i","^:M+m8eWDz?OqVx:^.Py","k1Nlix$X={aFp$5yv}VK",">/OQ`+2+$*<ZaO]MU'oC","78ipyq\\V[>[HCX6tYF?i","}4eWq<m/L.UbF/]?PCNI","4bsOatpfVLB0:7eFTC(r","S`uXVh{>D9Ff`m1w4rC>","zV6&:JQvkQpneglNQ}=%","W.1y6M:Ghg;q@=*Vaab9","FHY#A63vQ1sqh2Hft%6{","01pMl(hApoRPF8Xq6FlE","Ivq~}*)$1z17D%}^Nyjs","vTq9(:e*B}a0w6^'C%s7","Lrv`ybyh.ai$Y%2&O\\b%","IZ}NI@URc(DiNc&8#7AL","4Ri#20t'td~_~;Tp\\si4","(.s_Y@9}wfBW2nvN\\v`q","dARs2M,iROXkdNFb:13[","+#3Wh"])) (d 74 (a8 (n75 ["Z2oPH*w<6jzPqJ=PG@)J","%Dv};];W|gn79ER~8.[e","sm,aV.l`3JqGEQ;H7ct)","$BLdw'|d3nc)D2:oE^|C","J7frmuE>j9FrR@)rDmAh","4WEu\\H'TT0MD'@fg(vw1","qJHW&,LtNewfY<.}unfD","[DB{I5w'(#K31t4sv}fj","3[|Y^ZlF\\P\\cxiI(6FKh","kMsYHG7e73)U8f2"])) (d 53 (a8 (n75 ["*@zu\\dS3B%S)AXV/z]\\%","kdQ^MkEmwEUxW\\=uj_b5","qJKB%4{U*^N{&M}4(4:K","^R3vEg4,w_~'b]=c#p0&","dZa^*4A+1nx\\D<pG$jO2","cHNK42U4K|eB*{rt^KGw","v\\E`*?Y'kLR'o@g`0Y]J","DTl;nk(`Ji/H^Fc19_15","$D5WcT`MTsMZukahQ^;l","{Fitf9b6|DP#(Mn\\gm(~","lewLZt7k13I56k{;vvEO","J>ow8vnc\\tb.A4L;[s{~","Kad^$|OL.}?559jOUj$:","KTQ*(EL}?vqCgf6'dWjG",")l\\d'013d8$'i@PdJ1S;","dfVt>7s.4<tE)YeC~@rc","0'+xHx$fHWHNixL+|9#w","A%Tq\\#hV9UF%E}X_*lax","*),@Z^MRS/RLupE6Y\\AH","k1YA\\J?`xS)uz(_2JG@[",".B9*yV=cCSHbn:L9^h2x","4eg&~sLrgi`EVDL}+LO&","dM}Qlz(?/ylv0d8ZNl|%","$v{d,DOizqQ$~Iu)[|T6","p/Pf'X),\\WI440yOcREA","rM+E`P|ke6CjRW>'I;0%","m>JZlPK%j.&%^5DN}&%}","s?W~`J*kdQnk:]Z:7]l\\","Di?\\&IP^uzT]Fu?ZW2pH","Gg?Ys;Lg*:4E/>?`C*XA","c&?^|1{Q*YZ'mm[Lyb.o","WrV`VNSGWlwK%?p3}[M)","p*MALxX\\Fr:Z9/JY<hT9","noh.Y&Powk]9kfOVPxn[","X7;}B:#[>0d673ebkKfQ","lzn{JlP]*N^%'XDz^b[7","@]v>P%w'>:>8f10)ynQo",",37XR#HtPdBj')f9.U~I","00rM,F\\([sk.v>GH.v^#","?&M$,{b{(~oe^z5j:G,1","zySN&TQ}'R>`7zR';{}p","Nd?Aq/%+pc>jN0webb8V","OcvHS03<hU]RG^kxgx$o","mF]If%H{=~Xi={pKPuV"])) (a8 (n75 ["8Xj,R7Z8V@pdp#eeobY<","rElFI6/o)X#9zX<7^_D7","j_#nB{P_\\2KkPFdXE$|B","k+K~,:KQVwq0F0]^tk5x","XV?ibp`UP`UKXu([ov<)","kw(+9tlruh9M'VWw{g,4","cnpDib47(#.9Q7;YZu<G","dgw$KBRWT~#O':e=WY5]","Fy1S6O=4GrP06w$03%[v","0tpx%artP9qOKTgf(*w'","<qKay/#4f<>A.]+ma?Su","YM}P%@oHSnAi1/TR=f&L","q}<[nD?phrq:FqMt,$\\|","DHr1]HvM)@18S)]U9^1M","jz{n#k;ew~PDztnIe`$(","RN@=(y]q~D$~EY;O1b/.","Hl,.'bZ1xM}LX=_Wetz=","6Xf7'Dp$h.cdWu{U@8e?","201jp$4K~EUtdL6fR5s$","E:o/4R[Qp+(~jwh0;.Zy","9CB3s@DjS)7A2q?HMg#>","&oRW:t3Jtmpj]kLjkMh{","T(cxE?8>+>2C+Dct*EEr","8+w>aSJOHy`cq+X.*^im","ks~kniiGaO#taAE}nAu{","i9qmJ=I2ou*_N*U$xpwG","BPbQJJK?I7iaMO\\t3xPB","0wGVn}+%?O><9\\Bl2bro","TL+{24xwZCyaq3HM,4sN","n_/W{8J'M+]98q/g7KOx","L#1bCw@V'36~XpeEN9/^","P~7XqIY0ChMv3mBw]7YO","n~>JJ]Z$Z0W#?|vn~D2y","4J8|e:a;%|b3e`LN>:`l","&rVnFgFh['EwXu]Lt'63","*.GWfFZL$=3Iva]YSgY,","(rKZ2j[gE.ZO%|20j%{b","zp<S1NV{G31/tWRZtI5H","lVPU~ylK72KyTQ%bVX12","&r^2T^U6Kw]F?W(0(]Hc","@H`h"]))))))))) h (by decide +kernel)
private def a9:=tree85 d (fun i=>[JE,Jt,J5,JK,Jw,JI,J6,J7,J8,JAA,JAB,J2,JAC,J9,JAD,J4,JAE,JR,JF,JL,JH,JAF,Jh,JAG,JAH,JU,JW,Ji,JQ,Jz,JO,JAI,Jy,JT,Jl,JP,Js].getD i JE) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uE),(s 4 10 16),(uCs),(uKA),(s 4 15 23),(uD6),(uJM),(uS8),(uGJ),(s 4 12 24),(uLQ),(uHW),(uDN),(s 5 11 16),(s 5 12 18),(uJV),(uEl),(ua2),(uYz),(uAd),(s 5 15 20),(uCR),(uTz),(uOG),(uEt),(s 4 11 21),(uAe),(s 5 12 21),(uBB),(uLD),(uOf),(uC3),(uEy),(uXg),(uEU),(uLm),(uMY),(s 5 10 11),(s 5 10 13),(uCI),(uLH),(uG7),(uKe),(uM5),(uOH),(uEw),(uI7),(s 4 13 21),(uAU),(uID),(uLZ),(uVe),(uBc),(uJe),(uFY),(uUn),(uA0),(uYf),(uSX),(uME),(uMB),(uMM),(uCd),(uYj),(uA2),(uPq),(uFT),(uIu),(uVd),(uYd),(s 4 13 23),(uHT),(uW),(uEA),(uCt),(uD1),(uOt),(uEP),(s 5 12 17),(uKL),(uGc),(s 4 13 27),(uA5),(uMh),(uGf),(s 4 18 24),(uWv),(uCo),(uPP),(uAc),(s 4 11 22),(uDP),(uT3),(uGE),(s 4 14 23),(s 4 17 24),(uM7),(uRd),(s 4 13 25),(uC2),(uCN),(uXh),(uVD),(uHC),(s 4 18 23),(uGT),(s 5 12 14),(uO5),(uQ0),(uRX),(uGH),(uHl),(uYF),(uJb),(uNX),(uFr),(uBw),(uM6),(uYY),(uHf),(uKD),(s 4 7 22),(uLe),(s 4 17 26),(s 5 8 20),(uAC)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 7
private theorem ak {c:Context} (h:known c (follow (follow (follow (follow uABV.get 58 true) 59 true) 76 false) 26 true)):False:=
 Gap74.udp (d 62 JE (d 107 (d 104 (jU 9577105 0x272cfe850f0ddf55928e1c052400e4296b83adc081f065eff) (d 96 (a9 (n75 ["72:fcL[IfZ:c&ND5D5:8","~@?Sc)6W;~hGT{d%NNP[","{R5N0[k'V2i0TX;}1D}r","K9nZYmt/F|EfDoML}i<%","<C;TdBNRv}@^~'2{Fy~?","xDd/t56ux3/pj8+jc<b_",":%I>jXk\\cRuO*aQM1)_~","DtQhN,I/Y~aCPE+W*cB1","Z4oLx4Bx{`U:uWm"])) (d 20 (d 105 (d 98 (jU 5284496 0x1f8dd2b1fe282050f1cf414f02c80272b2) (jU 11770516 (n75 ["+r[5^<x7:4AKXl?","rC<vtig1OU*Eshe","X<ei9D$w%Vk7F"]))) (s 4 10 16 0xf06883385b52451140588fd44154e024c9c78061)) (d 106 (d 98 (d 105 J5 JK) (uCs 0x80c7c14230875447414581792121)) (d 27 (d 77 (uKA 0x133454cc1267301814c0986620318d5304384e2057507300988d40a02042e8a2) (d 105 (jU 9609875 0x7c267d8ea4507d066915e17195e22b88ff15424a30f9bc80081257855af) (d 74 (a9 (n75 ["887y>^DxF$+^;O/gfku%",")D5R#Lzt0,17a^VLK?;v","ScNY$HBAYkx69&|dvFv(","d6ipKlzh1$4oj~UXerxZ","FNJ\\`j&aj\\c(ihfwgkTe","DgSj6|SnQsLox\\:|9>6x","{ji/osVi(07KWaCSQ[rV","(P*]5:XCLztlR4_JS+{@","d%pIWb:SG9BLJ}r&cPw;","g{q\\D,`@[k%\\w0m@r}{>","b:z={43PV=H`TKsCb#dN","ByF#K78@#HH#7.}zH\\^}","8#/k2FA:BJiOdss747pA","fHDyiRB=V=6YU2*s?hl]","<W~xbTQkUd)8dAccFs$N","<8ve`ZUjW9e4sXb32P''","0wl4B^A0C+SQO_F&u?>y","m|0Z$=AEP,Wo_6<ccA+;","QR~p)1=Yp;N@O'|</*&w","Swb~_gS,F\\A\\'J61o%*X","WE*J/$HZ|WEw|n=rMZN]",">Gc*qZjI,leTd;]@FBwZ","'>_l&szYogH<%bV\\E/;t","cX{pv/^KMd6`&~6Bw/jK","SdNxNk~UG`_f^ZXJ[TYr","Bt>0Hw_FI~ae@A02KS<q",":L457%H1)^%#/AF$Y&tB",";6h6_q/'#yv}zw3(#D$~","BVl&]v&K6;mt|mtOX]`{","&b7[nH.8\\TUq`f=d{pvz","Fb_(DaSX`q')emGhZ(ls","i+5q7//^h<=fN,8Ma0fC","_9y9ZylyK+'hga<#,;TB","tjgLmd8sXq+]#@U[,T>I","(/uCJXq]${U{L|J[pT?*","nLoQhnF_9Kgf8^BJF_xK","~fJ1cOLZpj?,32Ue#@x,","<g..}kZ$fA^{p#oqD*~0","u[P}3{mn*u,h;7/<gm|5","AJSDVti=VILV)TlakuYp","&y>y2\\H\\rswNs;Cs>1fs","b0L%84QJJDUu3`3f:xUW","X&.xTlLG:vPx(b)>MkUj","#@K^F(WNnGtb{YW_.~WJ","^90o<rsn7N9x6gy$l/md",">:;C_V+:<m^xLV'?.zWB","B&rK,k[@x[X;sqk:jcvv",")={@S`cY#3Q%6\\N`omLg","~ZCrsDy91O9;F0S<>E6T","W'.$)R}?.]RdX>^vJ9'L","onR0H;Y;ROx.~YA`\\c>[",">*D:79K^^X/}cqP_F;Y)","1W[nS)(FXh[SBFpR0zfE","iOsPJ"])) (a9 (n75 ["*{=:gEiQtkguI?bxj_Us","3ah.K}y,>/u+,cD?s`U)","WStvIp}yDQp}<E$DFlkl",")nL)'u]@&#O_yYD6,0^2","D|c^J9U{X^%5eCryD.[C",":&]~1>J4~gkf{>:aD;CM","sF'_,?JB/m;3W<obi(iE","F\\&YDQ5z{7&S.G<HG0]K","DVh:Z]IAu'uFd#vJpDEe","jj'6Hn]Ibs1Ofy9#dg4.","F~O`H}cNAnun'e%HDZ6k","8%N%+\\XJsPxhwZ0EqD9w","wb<b0c`;9w}2|q#y5Zy0",")mm3q.][8q~6SN6UHzxK","qYEYRmG{R'SqTA9_C`,(","ur}M@|YnqOOk^=sO/a'l","s4&y6,xLJ)Kn_5xGR~_5","gGZ55bS4x_R&%n,)PPt8","M}&ND+sE5P*nkmj*=W\\j","=&]xnbl*'[9;\\$|OrT[H","A+&J\\D]N'|4r&w%8Aj\\>","WFvf&*{3U^4CWa)'=uXI","3d#WOM@kWB3vPYmDCs:V",".Dx#,pQha[A<WiZ8,VZ1","2pvDu,W\\Hpq;:hM4S`5;","O|ws\\<s'gbqy4'qDfu|u","G9;(Q/2O+S/Wl7SV]scO","8F*mi|@j>dbF3Z8m<6}D","Odb~bS};Od*#?8q2%&3,","lDmwM0L;@\\FjD<#,EBp}","]`oofosrSev4V(x*3[s$","Zps/vxuJ2cR\\`h|a&'2+","deX5f?R6_8'PvckvNqEA","6~zPRB(Ude&wk'0JJN>+","NOOq~],N{)VV$N,1jFZz",",Zkvw|*27rdQ{aH}P&h;","PqV]6Z2bUM.*DB%hypuE","T&wu_7r~+%;Io^?aRW%z","{+`q|=IUG<lowH4@gVc+","h|V#.vZ|n+/%_b&BApoh","s3^^=w?CT#Zv?=57mC'b","1TRO9vJ{#,<FW;WtoVm}","n]yb=xkPYof>;QJC&[5q","#.XQpzKql9;cfHWGc~so","_OYA{BPIgMAd8e<wzGo(","_E*B6Gj5edVZJ8[K]PY0","ct8mV]vb:&dJW,R;FOt%","|f.7+H|;h[ct&}=@x0iM","h[1KoA%[Gtj{KJ?):Q])","F"]))))) (a9 (n75 ["kn6?1LQS@C?ew~a7T66_","U@F8aXIRE*]]3.{'&Hop","URjSR:eDfoQ@6lpoEDn,","@~X1}@Nj.YH<K#K:>{V}","QhN|gNiT(Q`35ob#6)@C","kCxZBa>jXDwS5^)Sa]O.","N2fe.`/Z|ghV'8.^Hc?3","lak'04Ujww$Qvr`Re+AO","\\SHQxwNL8me'XF|R'1U~","YxI<1lgO[hk%4=vg8}YG","rR$bQ?6]$Ct5rB/M9>4c","bmy?.2L:H9'F#k~8?~PV","vNjo[taueoI8kL;*]5x0","=e[4}EB)+[J7rC``'8X]","gxJzkYVm@4(%oV)nC,Lq","DhUssANsX+.OA:%C54O\\","7&{D9IpCxh#S|Xx*_48w","lzk.rWirrjNk++u*Dn`6","'aDq@'A_~S~q)3>kl\\(r",">;b;uz*fH^&|//IL?T<"]))))))) (d 94 (d 27 (a9 (n75 ["$,Y@q87Rp>Jm3W<@YejX","vz9S0Nmg]t]D17~=DoVc",",t\\YFE7'5D3~e.2ol16b","O$@mFo4+b)agP<To>T#N","&+;]72zut/JS^[1OM#KF","8LzF};0\\p2Szh55Ys1uh","Dg]Yn2^=\\&?u{9hC(0gr","SH6i1bf+aB${oB|=%(*z","iK34'F#WW^e~eoUVZ}68","`WD%s=F%D5;ZW)OaF|g|","6&EJ)plIGFnJIURqk<]t","D<d@{Vi_H|nB$Q\\D%}+P","oy(9SWt'gBbP]El^9[u'","YutAgu6M?+?i}K<DFK@H",")CV=.t]5UfY}%AA0@NaG","HshWC_Ec[r3g.TM'$v{d","TRcV@f/Izt^QY4CWEO7U","<szR&@bKi;L'ez0<.5<;","\\IqqF(2Q,;O`c&jykX3i","/SYnLPRdsbHV?O~Vt[V7","`n(`^MfIg4mgPS<T4,UF","?yz~OZjU~8oG`WH)\\ykX","3c<V]P2EmW?9$zFfI<0X","/_gbyATDE`AC.2<:dbWf","]w{`sUMANi@myuD'Vuj_","?DK^vn4.pCBsJ\\<kn5ry","UfSUC[ivk~n7XLfu)4ZW","&8Hfh=yX2X.xqv}&bsw=","/}sA{x1#Z1&[`^hnILuD","x1s;1.IvU60O9n(i|oTG","X&&C9J:^p>f6u#K9oFw?","m,eOsTL8QnGT1(+v6%[E","&i21Q@1@j<vjLNMR=p'{","BEwnj<YSonK|8xLnx*_n","uxQx&,LJF(i1H(MjAH{j","gw;}KZ[ht346yaI3UYKK","r867^4k$#KRktP'l*&#[","QT[7mSK/Gs.Byn(Rt|DW","sL$bHn=pu34lY~Hz0XBo","_XKmcIt0eic=K|6ADx;V","nsQ_SNL4iQB[jUCMm1g'","WQ3u_`e*h.Eaf*^GmF%2","f]1D+stNnJ.GsqH=P(H'","SQK/?wVkFKubpqW[N_by","QHk4xT]f<x0Z\\[%d])"])) (a9 (n75 ["B:zt,;&=2d29(s5+6:^v","%aRpDJ5+VFN/&pO)lvlV","D@ZI$|ULfUV6/MO_)fv[","F[=#KtB?3swuQ9;2~PLi","?g(u*FFx+}aXGPt;_k\\3","P20Q@MaHwc}SaW5GF{ee","/7U3AX1L`6%[o`i$}LpO","p<.{A}/uC?gm%sl~hUy&","O1Y$B9:w?:,'iCWKbJ%v","kS8A]G76|Mk'A~}%}[)K","g&'qP)*khDeRKC5dh3xc","}j#Y\\rX3Spg<:5)s3,pc",">z~&bSG|zB\\^i+w/FuxF","}+WPFBL&u&~TUA^XMF=>","qES*B8k:^;_GmAE4'obz","gjz%^/4@g./7VaFc9/_I","c6J7+'PPXTlHEIDxz^hD","u}\\1f4~t^W8z,\\p>xU+`","+/'iscv]En\\1Y*Qn$X.Y","w|p/jbdU.A+E)}YUqr{`","2Nme}eR7n)MU>1ZW<5NO","yG>c:'WHdqZlqprGtY++","\\@Y1+nuU2,rV9=eYZuQ\\",".sOhLZhFB|>:s;Az|:c:","e]%7rz[sV{t`74=`4?_M","sGNnr;wE6eeEEK)A#M:8","+)&D1320U<R9LpLpk:.^"]))) (d 124 (d 118 (a9 (n75 ["A][@#8:_%t;'Wvy6W[#q","YC_cq=_pktCs>67}bglR","xq/$Bv=UuAOrLD+`3kM~","evbn|3TQcZOEE;^tNRll","j%<~M83D)R@lm7@M#/bZ","1^8]wf4<Lb94|+p{E6zu","QA=E]tu*B(97>i>YONsx","LBC<aAC]]>$XZkw<omB*","&TQ+Edsk\\[c4voa?O_%w","&UC#KtKiZI#koGbG(#Gs","*?w'ZDw]'=kYXw>S?Gwi","?xGS&{;fi<TZOls:ZDZ+","*{/ndJ}o=5v{76WS.^Dc","f3E{aKvE2f(0FO'PJFRi","Qe,)d.oX44XxPY&OF=(>","z#=%gYDfq5WG.Oytm_jt","|0VmvrJ2D}wGPj]Qbee^","jwtOO)F|veW%h}}9,_+,","O<ymD,H(Yz,zEhimQT~_","SJjE_4RA)/\\h0K'VQE*Y","4jOkQW4`8X/:MlZ4kzQh","b?>WD@<)$>%>_m]bRZZt","KWZlt`[$l0C\\|aNfRwHJ","ub)L_N8)>{]q9m_aI)Rw","K4g~rZ9jl$fudk|wZFS,","i3PcY]*EkamLv6b}__li","FP0hQ3k9?R<Y`?3X?\\JX","C9LA~ub>\\DBLw}..5QxU","Ey7vbLCi_Q%%*G@@44.{","#6Nck'_sfoNltEa3p~ng","DjVb;p8IS)?&Q%@V5Ae/","M#L7gzTuo},lV|]Y7xLW","quTLa9wOed.g2]j@6E4p","?=#_Eho/8AmIv4#h$HsG","|v^OJ?.L<7#_<dPNQ@VV","D~kM{IKPv=dfNgz+a?/O","*gkVG90#1BK\\Es8<]4sr","y|P[$%7[YXb8?Ev=(G;~","|CD{bSv3ZfkTD/bTf(m0","h@Kv}o#QLRBS0>vw;IUo","_4;9Z?W|ZG8r3r{~[>W>","m#'~6u#RKZt9t5jq`mcL","`,qXxP:)7%{yVlH#bIZO","Gy='$gp:V/?$9b;;kmd0","IdHZ4I(L2fKO`QKtEJQ?","/wm:UkgF;cq&Z7y^RPoP","Qq>Xp>Cco,I>R$jRjihO","JK}4d%x{F?T4[@jR6^`1","m4NWDeu]gcNkqD[n$7en","Px]4B4j~DYM{(~V5^^%e","]jChlvN5>sat<?I0/QA@","lM3|fMB`f.1y+/9V#0lb","bqn.uI|{7>]]EweIk6Q0","qaCo.KeuXrbJ5x=btZnX","%90qD/0@T&V\\?EmJD^Ui","4=q8^(>~T1Fo+1u)o4$]","B2XqrQl=To\\N}4kg2Za[","Z;.heJP@KFi1N>?=JoKy","=uoc}+2VwOIK?8_ukBH,","&m4XO7*)IGX%t$0/[0LH","](6)b_$Ew4C5[N,g3)|W","(,GdqK]RBBVrJKD/J=HT","V%K2+&,na)2#j"])) (a9 (n75 ["?_|U[994k==@|kR`NeS'","0yl&W2d&.*gJVg[Dl10z","Npj2bx+G7u8Dp|L[r<A&","X=AVlR7*e'pA5\\pCV~W+","=1]+n%GqdIum|KmWpE[i","*8'HZpz0VlLe{C}0M:9g","{F%M9@*>bGic#+_lJyXy",".w(9mWei7Az?2z~n<E1N","o^S(\\hWq0]fPu({G[WD^",",rFZ:;{'aYJKhYb4OG%r","c^\\:iOdX|c*SQ~=0I>E)","L$s;vz\\2JbLtT<+lR}<U","wW*?;lJ;r:;dJe~CN.)_","hCWkcf=8m`d+(Va1(/q5","H%Pn2m`~lwkZAASg2AEN","klD+G\\gv9&XAS`DIwHlW","&VRlAdstK`#1/CWP2c(`","&<{lH_Es$d5'd)hW0I3)","5>VazulVOl\\C\\q9bOYh*","Q=)fDRmifAcTk9GAAA(s","]%qKa@WVsYY`|jaQVAMM","HFRCDM~P<4J,sM01#.~C","qJ(xSuYed8,,_IdUd{Em","ao|tPl+euCzl)7?JL<U9","]|p'5D#LD(Cp^Ntxf81<","@PVbxxg+uMV5i0[A>Tkb","yUDA$\\Q^&8IGek/q|_Tg","s}h1dOCPKas`]dDw}LOG","kTUb2.<2o9t}(S19gOPz","E`KWS=<jj}b*N6I5SR8.","0O}W.nHkR{?Rf|T*h<$n","&,>1nw9$D&KqVoT}p<VH","biHlqiJvHrl_7Ka2IxiK","7Fx[V(?aFk53{[4#Wo_&","c5E?h%}sBQvsrqkLIB|O","Vvdz`w8lNbk%dzL*,bsH","5|>N2PQN%l=_gMo'b.(p","BMa1noBO3sw@V^AtX{c\\","dYG#cW0QX3tZZ1s:I9gR","Uq1vLt+iKbvJCTX1k]\\,",";c~<=iB(]*d]UO:^V+s[","W?3u:nu3f3C]s9awrmpm","3Q^X9tGVz>~xsOA`wfMw","YVz(W2ejw]cDZeR,I8K)","fr#d_vW@8k=}e*%ee*:k","]2s++]K:\\3/,tWti[\\&g","6*Rl^o~trLF5Ry>J,_,*","Lye)#j5>x?@zkG|&Fjun","~Uw;/*(m9a@b<<7vd%ks","$'N.H43d64lb^y7gIYK|","0445a$Y7comSYVkMpJ/S","iWc7,We)N@c?W}q@^I%8","c_CW$cI'nC/[cSHFJ'(Y","kGV*he.t)tZKM^Bhz0yC","2/+)fGfiEEDDEC4VL@/U","qKr?_Tx3TtEd&}zw%kVN","x6|ySNG+?e:Aht_uf#(d","8d>qA~O:P.@3pK9JWfPU",">GEb|_S+^.ELc|zDi4Dk","YXmEWzm<W/\\5CB"]))) (d 120 (a9 (n75 ["$@%r8/QG(e&C#2r(JmAq","c2s1_,&}`@@/bnB9}0L=","KTo@I%DG)9F~ZGdgi>Y3","&mhf.XX{N`z(USxs_Myn","??a4Vkf7d#':{D}{aoQ>","ci^90p&13M)mY]Jo&P,h","EHS/|AGj#5u2^*VyjYwf","F9FHqP>b`ONQ{a'4vxz{","+'oQfy&Z+?bNvu8@S5qr","2z>{fK;td16gR~9K}9+*","dPe'nC=Aop&xV0p0~$XD","_C'_X@?<8lSY0ukTXVE,","+vV$?XwAU|l2_3Wi7}{b","wUfS3aKy>:qjyTc(bDBQ","@Tz|}:hC@\\9gT^L<_]'&","0#rxHiRIc)&=z\\9,z[>s","a8WKO+Gr+@OW0%0Q{%ni","ekZPD$d>/`n7&ze~vtVx","S@f*)uzcYp}N0\\k~[NX5","W[s47N~Ru+,`\\lnT}nrB","\\^y$CJu1N]_|HL0v9/f8","J@A0>F:p$X%&r5S6,gU2","Vxo40RB4<0YVNH%v8uGQ","^kYOSe(Ttl**vrC1[Xbg",">v&7(8/kzQcWsnxXTZA[","#E}5q8T*drka2Hk0o3?U","V^&X13DmGf8#fT4xU7c1","4uu8H2KN8+IlL:eF'p}Z","GrQ6wJ}IU398]GwGIbbG",",x\\r`?RGI:R==.jm8T[5","fW%}zqek3x{8tQXfzs,d","H8eM.#/vFPSIjU9OZBkk","UX;k9K|I_C./i&lX.$W%","ucIQj`$N0w{jD+B`IofW",",7vod9[r2]ty:f5.z_+(","?Cxupr_W}tstgwGpnheF","='GGmVpOH/<4\\MSL%[lU","=4:]JF\\YLMQq5?`38]^j","S);%y5SZ4jfrfL<z^3x]","h\\Owp/pm<Yv5/%OXi,Q5","o@od?[~AGP&d;^sIdZg\\","ZR([*bXA+[m^synB*~nn","dlR49[:(z%:ERMm5s\\q9","o=b%tFhN69.^qhkm\\GQU","rydJ?GH2)t7K:e}h*)S(","nkkM0ikgJ&UOySd*g2:O","UN8W`,..tBZJ<Hj*dnt<",".A{f=]8q1nwMzLQr|c|a","3egn7inhC)PkI8P8HM3j","T0/N6rtX%puX0ysLi7%^","[Lt00<C`3/J\\[NXV*E[c","j+'@/;8%q9]R2{7D7guj",">;(UH)vcSuR0FtjP::?E","A?o>`$}(?v7{*r}uI+o8","F/7iQ*pQS[?Iq}*aC`QJ","Dq%&J~mJoC97n}dnliyW","}oVJbWJ$kwwG77>rx%/B","9REf:*'Q*m8HoE)0&+N%","N|^1xG&~n;Ut~ZESkB&#","Ra%S\\wB;TA^]VTQ7\\k.4","s4ile)>gpV@0(u5Pc3c6","AW.p(uwM$:ujX$k89rpX",";0w`Em/?O+{mAd7Y*%*T","OZYaw&[glt%M,3T4<tw;","%6hjjrb+?0E\\*5QJzb?Z","GzbL,d>fOS24@yiL$+Gr",":1u5],,=Eo@6CN+b4H3L","[e/]C6|OC>lzZY+Qm2O^",".VrmIrgJB|kGP?QH[LI\\","AiVIEF^RnD~LcS(B&lnJ","mT+p685YOCb*qk{m?M#F","nNV)vk:<Bd*,lw#t=f&}","b:^Xg|aGm$nxi`XNL3zV","3<@5q:LO:1*9Eg'yf,d/","hyOO2BDV?9t:r+v7noWy","l=WoFbIZ3s^5B4kFvO7?","wea7:R^@3IJ%XapA9e:I","tW4N'q0sd9'MhB0fC=s#","48oTy4roagjz'Xy(%ARZ","l7.GUOK?qav@]2S4N,*&","ncGOjwUCzx^}tSqTZLDc","ig;_:x$g<U_KZ}U<:bI[","8Dn>wEH"])) (d 74 (a9 (n75 ["TtnB5<^56A]WlqA\\rZy6","KeHa8{O\\pcGij8Z/(/5f","g/vao1f<6'|F4U4MM+\\\\","{~s00ESP5,gRX|DzPZuY","gE&H}*]bm#eA$GvCS*yq","8g2s,Y;5m@ePfmZ08L9L","Lrpb:qdhi/{5jpK{f9%W",")>\\,7)>:RnW#y^cJQmw4","\\[GOePD/vl~YvM1A2OO9","uTjlf;SiwsF55z\\^^L|e","o(Cj'Ic^.avVsc|Ed\\ix","wHm:w2;=kWYrTy>Y_Bc:","}zf~\\NM,]_>xLZWUs;3)","O%Z2]&P|I6::r}Ik/C__","hz(pda@h7<#h8ENt^r<E","TL|+V)iu8~D}0z$_YlU8","\\>lXmk&?r^x0f8x5UG$)","o]@ZLqkH+oKUF~sP12F}","~6Z':{)Bj{+P$kfiGk1T","x.DfR<P:~ZVpL/\\8s}G6","cYbXfw&.2c(^4j,~1+~f","Tt\\eFxvI_$'PL61oU/(N","R8e%FE2=h^ti<_OBbO8m","qU4L7+Flobip5cb*$a,'","5yK>hL?+v1GN4]Z{A*S;","iW6s43Qk6$}9BghAVY}P","aG0uI@m8RzS}JNG8P`RC","y%^;b4s.<8D"])) (d 20 (a9 (n75 ["6t9p#0q;K.XgotexS/2B","'vD*\\*e_%xQnaHT}>~k%","I5v}ClS@O7Q5Vr~}8t[M","\\?:rY?)2Yr=tO##])N.<",")vjU4jHEEOkK2A|nTqS,","DFb,/q[\\)'v@UV'|7HJ4","D)bqGqXPg:iviX*KPgM\\","Kh=qJJ)@_w/eEfZw77&,","PMwR%V5;%}c$}2$]VIwA","l&VdaOAI*f9RZQyS$t9P",")6i`*1%h4isrzWzg#55g","J(v]+28tk@8bNu*9v1Hh","T7)SSs\\:',]qp$K9p(\\v","A<ex)\\gE9Ea(#\\J:Wa>e","=kAxZ]5k%Su[YsdyiLOT","_Ek]8N:'HYge[{Sm8.@U","Ww`|HFW)f?R>*g{@|omu","}Y[_\\h29U[dYHJWN[ecl","Le[K/=Ak2ruqoXlK)C_'","F{Ubcsr3zM{?,o5:lBaZ","E?uer{o+eyq?uHfFn*e0","iJNWwFVs]5j4gP[<Elw)","M>bURVm%B>%}:^"])) (a9 (n75 ["%)83O'1#1cf)PK(TyA]s","X}SogG\\0':(q:k_XqLx2","J=etI:,:+0P@0y|'IB9>","M[55`BGUdN/7$eOls,H0","[wca+EIIqj6~G2FQ#e]K","{dTvU)Di3N~'VKLPOc_o",">>9PI,ey_H9K=_?bjw3V","T95]HB?@y9DwUyfg?*Vv",";e,yBo%`.gN;t#u).oSd","(~]sUNxv]\\G\\cKJ^Ml1g","oqTy^~<$$CiZ9E*_o%&=","En=xX:NeFe\\M@L{,Ck;M","2MldJ1b'/uZB,6K[<In}",";{u4:xObUv*j)g5V>R/%","ZH<q6NkcIX(\\^rr*S*=_","{~n0Okq=ERQ$b`cQYkCv","X/Q(DIB>0'7?JH.Jz;8g","\\Z>nC2lN=B+PX?XO%K,$","=pS(R({p;v1hs%REUc,$","&2AoAF3#bB)\\6*,Y#IK5","cBF.]9S8~&;sW8WbPoli","+2qowrkW]=:mJlxk4Ngb","hm)Re.L?Ow1;B)XP}QWw","lIyv/Pydw)VO#CQ8=K#s","hSku_K@LQ&[0pul1<C:y","hi<45Xq1_rjs$C%jJdJF","|9'E$[%f)|g$X9,[QMUE","MQ_Y{>G,Wz.'FNeVYd~2","},eAKhc1U=DJw\\neJ]xN","xBAOc'M&ITaaykWf~n;e","dixe.bKoD,$cdqSc84WC","iy^(95pM3^K1;81L\\^yE","Vs/hZ{jNBMcXLY?*v)}e","pBme>7aE#Qf.ix(Rq/Q6","iT#q8NR\\e]^ls|bl0g/7","x$5<KtU|>6dQ#ptEk>HE","*eKwlA_.zk^6^t*gmxtO","<O\\[>#BUseuKA|%8^9,S","_jW;8>*o83smu8TFQ[Q0","#C_?3Vtqy;Cc;C<i}Bm_","K*|GZ`&QI+Q3,0LT@OFC","IXHDMj])fLPGc#e'`4_V","F(@j*KeQR6q(^So1{{bZ","wVW4t`Y*]8uFTv;"]))))))))) h (by decide +kernel)
private def a7:=tree85 d (fun i=>[J7,JAJ,JAK,JT,JAL,JAM,Jx,JAE,J9,JAN,JAO,JAP,JI,JAD,JAQ,JAR,JAC,Jw].getD i J7) (fun i=>[(uGL),(uD0),((fun t=>jU (t%268435456) (t >>> 28))),(uPI),(uGS),(uLZ),(uTz),(uCs),(uVz),(uat),(uMm),(uBD),(uNG),(uKr),(uDH),(uRs),(uMr),(uNz),(uDI),(uH7),(uNY),(uBE),(uAg),(uR2),(uPG),(uIT),(uLt),(uEZ),(uAp),(uTf),(uD8),(uIQ),(uHn),(uIl),(uE),(uKL),(uME),(uM1),(uC7),(s 4 13 23),(uHu),(uX6),(uKM),(uH0),(uC3),(uC2),(uG4),(uXZ),(uQF),(uFY),(uSq),(uMl),(uRB),(uOD),(uRU),(uXb),(uDU),(uNF),(uRX),(uYt),(uHI),(uNs),(uCR),(uE6),(uFD),(uBX),(uGE),(uRW),(uSA),(uLC),(uFJ),(s 4 8 24),(uF4),(uIG),(uET),(uBp),(uOH),(uK1),(uV6),(uLQ),(uDg),(uI2),(uRY),(uVb),(uGr),(uEV),(uAi),(uHj),(uGQ),(uVd),(uB3),(uSf),(uak),(s 4 14 22),(uGP),(uAo),(uCY),(uID),(uKA),(uI6),(uBT),(uEU),(uXg),(uLb),(uYP),(uU9),(uIR),(uDw),(uJH),(uFr),(uId),(uEt),(uQ1),(uQK),(uHl),(uGA),(s 5 14 20),(uEO),(uK),(s 4 13 25),(s 5 10 17),(uGT),(uXh),(uQC),(uR5),(uIc),(uFN),(uF6)].getD i (uGL)) (uGL) 8 5 7
private theorem al {c:Context} (h:known c (follow (follow (follow uABV.get 58 true) 59 true) 76 true)):False:=
 Gap74.udp (d 77 (d 26 (a7 (n75 ["/.,t7u*o)5oq2Kb*x>PX","c}ARleiL*<8QyVlX#FeX","~mS>fZK0S8M&RT#xf1YK","smlSL]BWke6]fjfgE$%^","l>(;Me3XX?u>JV9tkBQ.","6OoVhZBiX+YYfyeo*[?(","ljzPOzxw83:^8i\\@QH%_","2TF%^RjK9Ts7V\\z3@:WI","s6+aH)Onvia*X\\d)lUQp",":|^[_IVq}`AxQ7JxI&>~","3imGYZN7W9F8a=;[D<Lq","akn=Ok2S(No]t}feQ6A`","0UHQrCD\\P}Nd|hFL/yS5","B^#5ECEF0gLr8{D;<Lbd","O{zc(51)K^SJCxqk#hw9","^XF3mxQV|pUmlw_j]Wew","ASM2&mleK8:zO=`RAS.l","|s6$<d=oD<*4KSi?MXR+","2onU).f{1^YIa<$+lXu#","ou<L^%:1;Jvcuj=Ju394","]\\\\dG_2cC}Yx;6v*A#BQ","_HVRlwd.OF$)j.GfkU{;","qmyntZIc)1FH`O&o}AOZ","~cd:hfD4aYUh/6XIvtG*","J]Qk\\SkR]P|%Rk~{6+[&","h^+>GsK<=(3]pBVr<.{T","Gd'Gw#yj;90#]Ab;16G]","D/a*#S00'IysjN9AL/4.","V$@bQkkN&{Uo*0*c5N;.","^*m.qS{'yg&BoQ>h}OEl","`_oQwPWqUlj5eaemR@(Y","u@cpAcU5~v`NPnn,I#jK","91sG0}i=wQ?:Ed8Qd^4r","*WK*uRrI@&RxaideS&]j","`:i[;T4GY1:`JV^$7RDx","pbx`#ABFV}ZL@MF^C>~i","M._$\\C5Vz|C%M[)QtG^5","KkUFEJ13I<.sMNC]*].W",";Wckme]n%O*wq/Rc9`}S","y'`/fe&wjJdu?zW0aa_;","[U?fF<x@bdW>&H9AIHsb","\\|ZmTe:EVr'0$t8=*DKa","IzzJs}D(DPR}NLLa9XAB",".6A6>F{gq}/^18e3G5C~","}v|}J$<j1h~J]xo~rKn?","d]y).R(AeFHi=|x0%eXy","AL+FgD<\\k;f?0KCqOsR(","Mf+7M?DSGcrQxuC{`s]F","*SNV8oxkgS.RJXwPM$;j","2TMyYP9hZVy43sD@nb]k","`#X~(69l#_sa.w9DqC=&","<A}=:6'N7=(p.ni#+WL>",";hA8t^I_iDL8Cy0H)@$y","a[4/4IV7@mU{x|cs*x\\p","@U}'6@rM(VdGk*mu2?{Q","7AmKyJ:@(~$sJ`aFvXEl","{TY)>|@>0x.Ybm<64654","AB_V@k~oC=Jx}TZ$4qr^","IrmtWi0cU?Te$I0DJ}/j",")[Q:}bS[\\1eqtD~P8TzA","Ea'A1'\\r|0L`\\*5Y1W=T","AbgfY3,`(6l~IN1rR#6B","G*wYXC9ZFYXr.:N'4BSY","uxjt)@umx3?x>hCU/?fa",".K$+[HNXvx)SGY|g=H(o","#T'gL~D=O>TL}FW%+@+)",")|$;yYvU_^4Kc^S$1(1^","<(vZ1BG(+]:Nfr4UJwY<","~G+#6L,sBENCEF=.]?]i",")vt2Mcu7x9Of[^$B;VJR","AyAnH&c48N>~d8*EA^)T","=q~E=kY&rWz;;BH,iN}2","SG?RScp+51e?i5S.Jtee","eP~|dCT9uw#L#cz/SL`d","dB{Ubj`Ueo+Fg0wK877\\","#'ah.m_^S2BhQw)g_t|W","w9`w%5W7j<])SdS4jJ|I","19'?#^@8)8$T%b,A*]xp","}>h`D5625ognl94JxVkV",":E*75k_1{)B_K}}]&y}C","J1hnB:|*:z|2e;+y|f;$","Szl(tsfI5+g?cGj62%7:","P@T`j<FDVC4{Bd"])) (a7 (n75 [":V=#[1^uLi5zJ4k`7jG;","+)k,Y+9]?%#]^F`>B`i~","pT,1ew=hEi=5KtUq8_yx","T~$aZ0VJl)^sku'PXqXR","3b(O8giky)p<H,F(+2Hf","Em\\5\\rfn'I)'k,\\2W_K(","2Gu_VB80`O`)Nv&P`WBo","UgunRvl{d~ya\\^k=k}O+","M0BvAQ^D,QD#<4=)bv,f",";w8_Ip?SDeKiVEN`Extt","^Sq%{Wi2JmuJ5tsG/jLi","'amLerB1*e)I7PafB^]$","^d*#|4a'q^(%8Q9NW'Wo","b2aS)}?`&p3:YA:{T(p7","28+iE8b<wzWt_(TN?TmD","O|q)jN0Ied[^]~y.U*0`","U{F8F4Sh9eEe^/X4JP29","WBFPfi&'?9\\rBMX2Z@k*","Aj3(#CCu0n=^1PVq,Wka","%xN~xS?S*u:G<`mc6g'/","Mka\\mkP3:I6H>Wyl$z=t","/SY7ad''BHNNVt;sHL<f","3qX$G*;36,*FWvrUTM=w","cDN)SL8?xJg<FzqD4lxm","kEaBgVk#uGg7<(B{q[ws","P.p@%kdAt31VGN@N?=~<","}DQ)GuDqtV]n7[Di[s9^","*u@G}=+8F_4>#ixx(~)|","eZH?cTj|e9_DESSshX@]","KjKwNl$Zmqw;O*l(nKr=","H0m?QXqNS~)zI#:sti<+","erH4)4Dk1=utMMSXf48@","lPih9T(fd<},8eelE^A5","*/;%z3ObPPCMN]*%~*>p","^o)@[8n|AzpHNf{=dVxC","pA:sBwQ0D~st'PDOnH,p","w4nA\\0yy)0CeydCdVQo}","&'=p4{Gwf])5sI/7c5u3","P0<fILl~6_s\\?IrC/hW6","*Z]M.4,;K;%n'G4tI~OV","Lp55/zLbHImY@:npKH\\O","Tx&/oTbM{]S94=t@m*b>",",#ERcSj?Qptr4+}k'lQu","g~bXUe'xI.'0X`T%TrpX","ydG~@d$<(xTteCH#O,h4","d(WB+]y2g=k't?`Zr7Y^","aJ{]*vQ/3~a|Yt]%iI;U","^:cWaWV64s]Us=fW+D3O","d`*?H>s>]g:+?KV*i'YK","pw%LLveV@d]*KFee7[<y","ZBE;8tJ^,x;)dZe\\Xt3@","4p~Fz|O@~eA@ies^cQHi","n|HPVE(i:4o^X?N=2H>_","H4TpW9Qbx#RM&u3rME:t","+4GcAppnb24g;<=)L^=P","8@EodmoKu52}yd+9:P.&","<5<d(ON&\\LI9[Sw|jGqN","hFO;ld^0e[R#[$M,[N6D","st1Kkc)C'P}W8~S)W38V","4}60u#&nWLY=g)W,CoMp","mM4egaK`7+4zWo`\\o%g'","i,u;EwUCco^}n1ya|b^o",":GO0GmMc'3d},}HKw9'X",",_PN[)2hl2%=k3toC_f?","ObD_$/iCIKc9J12$f0Vv","=(pU1k%J^ZmvrV~5]m$F","rDk|oy?$B42zoob9tKmi","IU8Y))30crPcQrPHq$_s","kxVG]cy;$;m:BfO2ijFS","155NCD;HqWWbs45{P9t?","PBKJ[4bO/)&Ivt~GWrh*","w+hou|@]@hG'GnGweW0n","v>)Df5~jUfsRG62jjv79","|1yLKpq0*gNZSCdN{cs$","m_[k@4g>T(v(v5&13TvE","ACvQ+4i{>i"]))) (d 26 (d 116 (uE 0xa25e43505d) (d 20 (a7 (n75 ["4'vtDq>Ll}+H0;mz%6_c","r]);Bdvm.1>'JI_lL+8/","=u2NZ6iE4>.y*y/gstlO","j2>[_=A<BE=QFn}Y+$&P","~1C4Yx:Ct=[5_h0dl*%?","Y1(DRXfVq@6ZopA^r1E(","8;f$<)?2hNKL:3505eBT","Cl?s^=)z&4R$(P}FD7uS","sT(vssk4XFotQ_p=yNXI","ahiPLozq$pyAk:S.6"])) (d 23 (a7 (n75 ["$?iaE'NX'dnuMo8mVKlS","ZqTg_+6S;QdQOjrN6FKY","xaB{Y(s;>pE\\kR(@r5H1","@VhpT+@?[Ar7TD{D&E<^","P&%}Q8dgrlvz{C+]39%?","O*f2Q5Q9%\\(<s3UThZ:#","&xhD~ZhtPIU@Lv.fyt}J",",i)(Ro[)u9@hqh{>GIBk","L[AF4L/*s,s6B3gjWjY1","2U2_,nAPX}ZC]bb%P{YX","qDD]XGxeyj6c,t&bOcXR","P}U@8}JzTQh6cJa_mG\\H","_i;QGzbmbPj}gpH(b'{t","Qs+@ranAULHKlN:4Da8N","V|TwX2cU)<;qcg_\\?(p]","JR0%jF81SMfV(e22J3ig","P4Lmv>\\/toWhS@SFj|sN",".0]a:\\{6ZIsFwng9CkI;","vSc]'%R61X}Y(A{Laqvl","UT@Qamw&_8mGcI4hRsrx","+KJWh5Ch0HL`HD&+ry#(","KGF4@klPO29N$l]M$]4I","j{diI<4JI@Y?ulJ;gXx'","Qji@N9[b{.Qn(0uiu<r|",")}H]$:waLYssEY129J<*","9]}(y(/JwjIH^5/%lkTj","WZ<#6Y{7B(wbmSxucfyz","pQj#c%Z\\tpN>2A3Mh{'Q","y7j+n_'>oP#uDpC+O@;w","b+D>2G3pG4l&M>s5`v(Y","Efn[x~m"])) (a7 (n75 ["T0zGBqd7gGM;1jmKG>.]","P}NQMijD#W0&dXM'rR'F","qGR/y]g<YU5Jnl3D[hoQ","(X$AJ'nZGIJF3)V4XY4S","K`BSmr@]@YLR2BCsd;\\u","L3m'pwOP~]JB/Qb?y&s%","aC?S/nIb9/v&l9AIc5y:","|?TG|.C9x2)XS\\4M*GlH","foQYD8sr0>&q|ca]123:","{hLXD0G6d}=x8NuM_>r'","QG=UdW2+~a/{`@T$f^l6",";0f=0#+5jzV%H|HT##;v","Yw?;Oh2:t}qya1oYFmG*","^~AgFyxIBI/ZmCf5h|q&","{@Mi@wd+j4WI2)UB.scX","x+D)IXf&U$3]Pq{1|^@x","He][KDnB=B'wjp\\yKS/8","g%R[Yt~^1XO:#:9?mvc@","&{MMUylE|92~mrb>RlbY","eN;;/}HlQV90)neK?wFU","X?@*H}%j#9V+\\M,m=uW}","BFIiAh^lWt91zk2t,Z1<","+R=p:.4s{*o77>C,O:`k","{nl4^P+^s%rJ2w,FX>zP","=ks4aH5\\]=#5C^{A<XuA","p\\k+5e>vE9}q#mX4]aP#","yWiO2lS9dQTIEXO9O@}r","<%;pCIkKWaB&[yl'_j&S","|[|t6lRaTxt6n>zq*:lt","eiQ~^OehEa&3CPrw%*yJ","#<O,4,WiwyT74Vph\\s.X",",wu;;Owl7ylil0O*5:N8","^,0EmrGHL,&)/,,|i\\n3",")X=]\\:ybq]gY6SsDTHid","`2kf+2A[H#YHu)U4nkb3",",d~:,o)Rx=k_Wd'm2Y=*","{vcW5VJUsr>+\\NW6sC{O","KCGYjUP32x9B,>@Rhe?d","rm|bl<Gju<;8K>5*LuEc","%j7^s;+s$DsCa#ehfRA/","B[TFO0_61SkLo,hxPoBp","q&#L']MGk18z:Q<VngLM","jXQyNmg03@N\\g(B$&H9b","[L`6*UR(7VuPRJQh/\\:t","6}w6s0/XVb13C$Ad+&|d","_|j'j.l\\o;P>G7n0FSD[","iYKo.D)/Fz>H*E*,/E(>","%9vWGY'c&kl;GXZ#r~_W","n/C<IY,AYQ)j'9';oneO","v{pWVVn`g=:Iu9EC}L#J","4j[s|~Bv;DwJut\\~$V$~","[@relNXOa8[l)l:|L@cV","]YVG{lT`.5Loa:/unl]F","meS>'qfkI9W'g=_#jS$D","+6hCtk;nZ/belB$,7@\\s","qVyL@MY"]))))) (d 23 (a7 (n75 ["xp}{xrN4Y~ffIO<[|u$]","%(Z.`D'^0fGw%{@%p7+<","7.LG)G9O}G@Otcx?>(Rf","=o6%6N6`Ic$7*qfOp)is","N9uR%e=LbqpQgE(Zbc|\\","'=9r{xqfT{3ZH3BKMq~l","/6tGic?T0=/Ul|0_8sKr","RZ~FIr/[.dsfV)_v<P/,","bcO]ig]/e{#E[4O,\\b{_","*hdF]]y`E\\A+XJEDOmjb","=`|kiIWa%.n@bPn9ARA}","gsM(X0h2WxVL$?:%N,Q~","E\\OtUTvwfKqOqiqJS0Am","4(kntQPf|,kU4.cWA}L<","GhGuQB(IY8mVYHqe]#MZ","Ml9&}I,+new6JL1dRU5,","Km_Y,QtRVw/LuIZRm:M/","[;\\e]P)o{RaBaC`HRdz|","4F:_]+Sr}G(3H#\\Ha6_t","Wtw75ko]`X(0})bm@AST","?PLg502fwW2zF[WE6g}M","D$I=)g5j%UZ"])) (d 74 (d 35 (a7 (n75 ["*=U9'<mn;O^I#2bct7","Cm{E,BA13^F:wR)79Q","_v/W;88M;X9o~asZjY","zwS$gj7SRbA(pLO(jK","Ut)1J4\\@K*{U4Kaf{/","zAJtK@g,J<xf:i[`^S","xaWhMm~(Eg]hunxg"])) (d 20 JAQ (d 63 (d 17 (jU 10656405 (n75 ["8wqB:?jxUe90V;","kB2vy2t4@H<;%i",".qu{=.v_F1FmU)"])) (uHI 0x12d91cfce2b724f5f12792387980764a72b70c06ad0cccd1ce356db2dd349a8f)) (d 6 (a7 (n75 ["Y@K3uB_NZ8[CIyxscBN","s#r<x&fV8$Y.$XA:?Vl","7TDsf/\\tF,3*|}3GYJ5","SFa/06TZ&tDk<d(2VJL",",:Z)#uhjAoF1hy?Z7e|","URic#s..).ag`qSz%<5",";c351BiB[__^k9Nh0P8","jjEMMWSQ%J_B\\~g~>/t","44A#6bP04a+)$vFDZ&l","zND>V|)s+Beo=TSKfa{","z/?5w]Wnyj}dncg_cl,","])XYN[J|q?Yvi$w6WF$","vGc8{^/\\Flfzcc&TmI^",">9a$+$3FX445Z2&<Q;>","QQ;?VLZ>@{\\@]9s+HG:","d.1Hyyp)$NpmL_^Dtk"])) (d 121 (a7 (n75 [")GLjO8;Vr_jT&mpB%THz","nvN=2w*KNZZ44HVp7)v=","sHPLRTTgAvhB(~46>?=7","34mLi2MsL8YtV^IBt0Y+","8V)E8c$Jm/M]QSq{a';N",")~\\:cv\\.3KhK}oEW+7`<","$`pGBrJ#CZ&]Fk7<y{Rs","i%Gr[^rZMM25q@D/b#hr",",<1tY3s(s_SL\\`ALwz,A","DPd2=SO;Zj=q+PJ+G2&E","zQpVL~tEc{3qlaSC.i`V","9H\\`;DX&|>#7|{sy$%v+","@#L;#gU#o#ZQT/yH<&\\d","O}.iMx`}8_\\B]cD2_zKT","4fq7sKXSc:cLhDsBNJB_","E2dS_]2OlvObdT:U}dfO","#X2L?9x8yp#c}G]kZpKw","4gC)VR{\\YL42Ji71]?~d","%yNfO,~)St?\\*@=ZO9dj","__c@G`8y,3~ZKwQ3+o@r","$ABwy%bE;$tPCDM)k:qH","862&&p&jJ/yo2gjqAe_Y","Q`o$[){q;=]c{t}>8?{r","fW9nO92a$1mA574f7tmt","&\\MrASPRUtWKebOXs8(>","H<XKE,MW@{J@}H@FJWu%","kp&kmgmw6Pz,ie&rVi7$","<nQCEeFix7/7(^0pp0s@","V>^B<W|0Ht8_w=~y8oBe",")PRzLSx~b/27#TzM#S4\\","RMA'undh^zp:?gJMp0Lk","VjOQg7:$q]L(A5.Cs9Ko","LppnJ,yw$'Vr_1I;<7k9","/CIn4c4/hFLR)o9}G8}D","){mp>@%bgg0VV.T.;p4^","*K%]K~'b}NC;?~PGtB}p","[[<8GcgdQu0w1Jw*j~0C",">9*J@q]uwQ(tZmob`EK2","<JqtCT"])) (a7 (n75 ["%Ng7t*?L<(&L`5IbOK#0","~L,T)\\o*5;/9%f,4VrO0","yt2b\\'zmSsrw_tq#Eo$)","fkDg%d_3WW`#eBv{fi'L","DtevrcR;Bx=dHZ\\(@,1q","#Eo~L#m@o$I\\6E(^U]@H","]`za&]#*v6<~+T/k,[TY",".b<^1)\\Nv#QyDS&C'yK'","=C4M<m.(mY3x)5?0XbNn","\\hbUG*3<:*oR<\\>jBCZj","Z.t/}PhX(m\\f3/ZC+5rQ","S:)SX_aY?_Jdn^a;lHIV","<aCBZ1XJYu~]VgdpCWI&","xV_2\\}}ND\\LvQvES/l^6","(PHGb`mmD)zcU/4;4ajX","'OM<AS|zW7MX,?IVDG1G","l1hN}l@<3x,.IJEgc3LT","yQ5&Aomu68r_x/'}eDO2","D.WnCT8h0b$S%V`WR8S_","im/4F{,.XS%2K/ls]Ppv","yM3?XZ$8q;U.kNCy?YV|","A\\qU=4&f^:1hl3,7XI6B","TbTl8_}q0.:;TeDDOjCT","zaLhcyC0ocy1[,j$;tK%","qwWCANsufVv(&L([8Xx>","Tn*3vUpPPsWq{t\\5^1D<","s0f@k(4=Icf$u1b3\\Tfe","A;KFf?/6C#m86$:vpAY)","PFSK82UuJ(owX5>;Nl]1","ou4_\\z7lr=m<cci6f1^t","Ay=)A>'z3)%v<[(rLs}J","D(#b{%|]?p`=Kgc~H'iA","oR`~VV>.M^dy+'ylX%Lw","mmQ*VfKmT116bmTX6=Ze","7vQ{H9dqwz5rOYZgx_sc","n]dPxgDHrS>~VR1=q4%'","M9Rks%IOR<g5':yexXE)","P/*30W',d2*vBt1`*`b:","m}7.~68N6XqQm[|f>3IJ","1`)U&^=O`q4N|ZH:9Xrq","P$b`(:mgWxG7(i:F+E~~",";Pyd\\YIeSQ'{,>Iap#*$","yX3ALeZDpyD{hF{;<;KD","$G.ZntUXhq.i~RLWbcO`","hHQ%F7y:x?'Y^?2%C3fk","x}i/{JKWOG=>3~}/P%IW","gC#FVgh%kk"]))))))) (d 20 (jU 10754707 0x1227164f54e75c0fc57c75c62c0bcc492ec55381e03159d6675c7b9b2a7462a7) (d 9 (a7 (n75 ["$GH9~~+BIg,cQff(~=je","9Dk*wPvA{lCKaeH{hP5S","gJYNt>>;K_4%QN{]{u9n","5/>t+zha`5~Cu:aWGO6]","B4`^vA.<151iTsu{w*jf","wyUuunZ{XM\\0j8i5e9)o","2}Cc>vD`&4p28q,Y5xI9","j`f>abJ5S*MgQ<E90Y|Q","h<,=2ejjP)tC)vG#[pS`","QZ2jDMVoLHE\\smhwmcQh","K7jBigk#qbJT7VL0t]ba","Q6G2MR2H%.uZKyT&z/8g",";IR4+w?5bNO)EIN.U{9,","=o9t7jECA>P`/G`q'_6}","J5%K\\eS$*(O.*uaB?<TP","A'/96~UKV~.>6Av8;6Fx","id&d.r_ffF_MHIC]E[ob","9}cxZ?6\\EToPm\\jVpbwK","__z2U2x[^Tw$7{,Es{QX","j&^EF{wxl?F+jL*jn70$","w*SlhqFtVG2]}w:dmar<","&3WB`0eU/B<7k%[T,2W]","%V.\\O}zQq8:}NS<:XaT,","s.l6jh1~j*K_epY?:Gg(","ar4Xhwh*0wB3:wn?:}2y","=4l[jnLw0Xg_GzXI]R;f","Mmyq)EKt=F<FtVlMw9+5","k#Z\\Yy~bxxV%L>vMsIMk","*ARr?ZNFC?)iWjW;cpO4",">3[<WFlAz,)Jtga:\\.8M","[0se7+CpevCVeJb,FTxB","*P|HiGKVQGLZPyxvy@z\\","RO__>S~B4.yj4s^}Sp'^","c]:1135tKo617Xc>:00,","/f%/)~v0JZ;A&^$'4Rl^","LVR+$BebI{Q$Y3`sQ?L6","1c+\\LPjHli6NKy7V]*vz","'\\M%rh2$ThCE/GwHdfvi","#R0:lDVL%29M=:TIn9~b","xingJVe9Whj`:p/={TI;","Dv9C&{42k;{=+$%nWcvq","Nh@#Bkh[s`+Bna2RxLim","ol@0u]zw;APu+}}"])) (d 63 (uID 0x4324a050881230c8828790c9c5246468844812) (d 6 (d 105 (uKA 0x62ce1969702e0031b813e23106116170f8c7189801282245338d10220049842) (uI6 (n75 ["4vA2#DUx7[6HTCN","bwxZiw5(5B1wxmV","(R;D;GK#qI&So"]))) (d 12 (a7 (n75 ["%H$>pLxE@j|.Ah4}M^z}","#11V&x'yrMMF;gm:(aK]","^ry(B8>>N^(3GW[RM5fR","SIi4LyAhs~ey?%}%=4:I","Cl&?.15~i3H\\\\9M4<1RA","u}.40?{~pa8,0:iWZ+Rh","HZ[4r.:dsCg1SPbO[Kx9","g.}4/RB$<@/N:KTE3G6s","5S:7~lQ?%^@Og=FKoSfI","luo4{Jmv|dd:lqsmp4u2","@uR[@_uRWDH<)'\\A\\$i_","]GG~7r.Tx5QyzM#\\5xO2","|@Dpy]ATFy`*'86_26pJ","#ORdVlcw0=EAfU?j#I#g",".Q<v3>Q7HBX4gTr,7j0o","P';^Q}p&8~2ZUD\\GPqe2","fIObj{N<I5+N+xs&uT,K","w&5ugc_fE1T_s?2x@+9M","21z49ncMmJRMX5NMyIsk","w&m@1.:q&J{$lkfZtaR:","zAc2)2#Rej}mZbqX@Z8.","7R#1/2#?F0bJwpY7a<H\\","PzS4@zr:j(QQ{+.h~Q}o","@dUx7#7~>v];'3G)5G>M","m0;%={Fhc*y%KVPxU7v0","@&1@`*VRq~?f8ju]m2U/","+AfZ`K0exHtqgL]4Jf8H","TXq<cQ&W>42W[foW5WOw","%fu)ul$rU|Ud_]pYK6#K","=lMXnXh~GWG&_AB_#ucw","/EGQ]5RgYVR?8+>AUY5C","[+'2yE@~*t.xOa+ox\\bx","6F}/gMIv];CY_i3M\\Xn4","mgd$]`gvUr*J*[^,[vZh","`p5|SZ{Z1@26M7>J7OYT","U]`eboMN,)BDp.|z\\tXq","?af?f(_7q)bZQVzB1.2a","?CjMYxLtNDGE#~5Z8.FR","^C}536|6frI7q?+$eynx","z0JG:q6$]pB/xG[m;w6^","4}<rT3{>W:?RwE$6'iJ*","TH0&V|l=%hk8[Iz6K1`,","{7Sz_G>Gn%@W1vNlcIKM","9^A@TJvY[diPbi.&vb@e","I,lF[;7{c+:jAP_?Kqal","}FiS8eO:d}8ur)PA*?rR","3gW4'2~x+9@N+>h+I>(w","Zk{y.p_i[=p7JpLQ<8(a","K<6`bn=7WOqUY(P.88\\G","~~)>i;Kg5y(#(e[,]'(z","$W2\\bhl>J]lE+z|04tB(","#TEV(ek}]xP7S#fL\\hJ@","H0jY]`.PP~5o?xlgM<ei","80mkFEhfQ'W"])) (a7 (n75 [">i;=hWu73(9=w^IK7[};","t^E5x]P4tp`x*n[{Z&w'","EPe27'%.b)8el'^Ej&|:",":_I_Fnt[sWowq|U*J'5T","kdY(ZUOFGt$IT.z)q=&b","@pT{.2dGjG9su<^>790|","XKrq2^=eSR%.1.e+0Xo:","BNU+[MtK`rNZ6,_>G15+","s7]%=?f_xksw3bOP+wro","/8$clyMG4ZS*~a;%J2ld","p~ie6J/0>BiT.O*gd?)E","Kc.TI=52>A%+0XtaoNPS","/tv*n]9rUH|7QKT]zUw;","0LwWMj~}s+%cg8^IdvLg","xt:k)=I(fYf:<&|{}dIO","`IyH>DTs:a)ha:iWbt>I","iXWTWT/hp^x>aU%)@O<F",",YZsTFtgw5$TK3l_4C~L","(D7+P>{t8ORKx]Gqg+(\\","V`H.@hiF(q)uDKLhLn(u","5;/rFcQ<Az#`i[,}CRGf","_93tAEQGjeH|OCXQM>sY","'enD38=Jr*[G>SNwYH~j","B)&)NjR?*cA.6Nbqzn>A","k51>c6:Cr^&kd~4x4z8M","MCo'(Q'%N0JNm9)^N}HJ","1sTF*4v|[ex;x*i:.>=M","~IdZmk<OA$OivMxXc=;>","02BTUa9itWVv(B&yRVj#","Rd7uX{'])d@}}<{uTVuJ","IJ(vcFC;jhw#_rCP_?0o",",lEVV93HaJBvvm+NDiCw","K@h3zmxeCK&n'2[BUWDe",",M2=h/7'j#nQSO`ntvY*","1QNr44@ZD8)/$vqla\\69","'\\psxXXKg8'rmL1kW1bv","9nON,v2:RsUd8M5(*m/:","PnFRiJ3CW5|"]))))))))))) h (by decide +kernel)
theorem qRM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:xcJ x8 x23 x10)
 (r1:x_A x8 x23 x10)
 (r2:xce x23 x11)
 (r3:x92 x23 x11)
 (r4:0<=x25)
 (r5:J4C x25 x23 x35)
 (r6:x_z x25 x23 x35)
 (r7:x85 x26 x11)
 (r8:J5r x26 x35 x23)
 (r9:J4V x26 x11 x35 x23)
 (r10:0<=x27)
 (r11:xK9 x27 x35 x11 x8)
 (r12:bZx x27 x35 x11 x8)
 (r13:xce x27 x17)
 (r14:x92 x27 x17)
 (bl:J5U x28 x23)
 (r16:J6i x28 x23 x8 x20)
 (bI:J5H x28 x23 x8 x20)
 (r18:J6L x29 x8)
 (bx:x9g x29 x28)
 (r20:J5I x29 x8 x28)
 (r21:0<=x30+x38+x2)
 (bB:0<=x30+x19+x3)
 (r23:J4x x30 x38 x2 x19 x3)
 (r24:J76 x31 x33 x38)
 (r25:0<=x31+x0+4*x3)
 (r26:J5y x31 x33 x38 x0 x3)
 (r27:J5d x18 x24)
 (r28:xcH x32 x12)
 (r29:xb9 x32 x12)
 (bV:xcH x8 x13)
 (r31:xb9 x8 x13)
 (bN:J4B x2 x3 x14)
 (r33:x_w x5 x15)
 (bX:x_w x6 x16)
 (r35:Jav x23 x8 x10)
 (bW:0<=x8)
 (bO:0<=1+x20)
 (bQ:J4n x8 x20 x32 x36)
 (bu:xAz x8 x20 x32 x36)
 (r40:xcJ x35 x32 x18)
 (r41:x9j x35 x32 x18)
 (bT:0<=x23)
 (r43:x92 x23 x35)
 (r44:J5F x11 x21)
 (bJ:J6c x22 x25)
 (bF:0<=x36)
 (r47:xAC x36)
 (r48:0<=x0)
 (bG:0<=x38)
 (r50:xvq x32 x9 x0)
 (r51:xK7 x32 x9 x0)
 (r52:x9j x1 x9 x19)
 (bH:J6y x35 x23 x11 x8 x2)
 (r54:xvw x32 x18 x8 x2 x17 x1)
 (r55:x9g x33 x29)
 (bm:x85 x33 x29)
 (r57:xKG x33 x3)
 (bA:J4p x34 x30)
 (r59:J5T x34 x31)
 (bM:0<=x18)
 (r61:x9g x36 x24)
 (bZ:JeH x8 x23 x21)
 (r63:JbG x23 x21)
 (bE:0<=3+x3+x21)
 (r65:0<=x33+4*x2)
 (r66:Jez x8 x21 x2)
 (bP:xAB x18 x37)
 (r68:J4q x5 x21 x8 x2)
 (r69:J4K x5 x21 x8 x2)
 (r70:x_v x6 x32 x18 x22 x8 x2)
 (r71:x_u x6 x32 x18 x22 x8 x2)
 (bo:x_y x4 x32 x18 x3 x8 x2)
 (bY:xKF x7 x32 x18 x37 x8 x2)
 (r74:x_o x5 x6)
 (r75:x_o x6 x5)
 (r76:xAB x5 x6)
 (r77:xgy x4 x7 x6)
 (r78:x9g x18 x19)
 (bq:x85 x18 x19)
 (r80:x9g x36 x0)
 (bL:x85 x36 x0)
 (r82:J6j x22 x34 x32)
 (r83:x9g x37 x38)
 (bS:x85 x37 x38)
 (bK:J5a x2 x3 x14)
 (r86:J4E x5 x15)
 (r87:J4E x6 x16)
 (bU:0<=15+7*x21+(-1)*x22+(-7)*x34+x8+3*x9+(-1)*x32+2*x13+x2)
 (r89:0<=14+8*x21+(-1)*x22+(-8)*x34+(-2)*x8+9*x9+(-4)*x32+10*x13+2*x2)
 (r90:0<=9+4*x21+(-2)*x22+(-1)*x34+(-3)*x8+x9+(-1)*x32+8*x13+x2)
 (bC:0<=9+4*x21+(-2)*x22+(-1)*x34+(-3)*x8+(-3)*x9+10*x13+x2)
 (r92:0<=26+15*x21+(-3)*x22+(-13)*x34+2*x8+13*x9+(-7)*x32+6*x13+13*x37+3*x2)
 (r93:0<= -15+(-8)*x21+10*x34+x8+(-1)*x32+(-8)*x13+(-2)*x2)
 (r94:J53 x17)
 (r95:JcO x14 x5)
 (bt:J7i x8 x10)
 (r97:Jfz x23 x17 x12 x18)
 (bD:J53 x11)
 (r99:(0<= -1+2*x9+x22+(-2)*x34+x8+(-3)*x13\/0<=(-2)*x9+(-1)*x22+2*x34+(-1)*x8+3*x13))
 (aX:bZa x10)
 (aO:bZa x13)
 (be:(0<=1+(-1)*x11+2*x2+x13\/0<= -2+x11+(-2)*x2+(-1)*x13))
 (am:(0<= -2+x17+x8+(-1)*x32+(-1)*x18+2*x11+(-1)*x34\/0<=1+(-1)*x17+(-1)*x8+x32+x18+(-2)*x11+x34))
 (aF:(0<=1+(-1)*x28+4*x23+(-1)*x20+(-1)*x2+(-3)*x3+7*x14+(-1)*x33\/0<= -2+x28+(-4)*x23+x20+x2+3*x3+(-7)*x14+x33))
 (bf:(0<=3+(-1)*x8+x13+(-1)*x36+2*x21+(-1)*x5+(-2)*x2+(-2)*x34\/0<= -4+x8+(-1)*x13+x36+(-2)*x21+x5+2*x2+2*x34))
 (b9:(0<=(-1)*x12+x21+(-1)*x2+(-1)*x34\/0<= -1+x12+(-1)*x21+x2+x34))
 (aq:(0<=1+x11+x21+(-1)*x34\/0<= -2+(-1)*x11+(-1)*x21+x34))
 (aC:(0<=2+(-1)*x23+(-1)*x11+x32+x21+x8+x22+(-1)*x37+x38+(-2)*x34\/0<= -3+x23+x11+(-1)*x32+(-1)*x21+(-1)*x8+(-1)*x22+x37+(-1)*x38+2*x34))
 (a_:(0<=2+(-1)*x11+x12+(-1)*x8+x21+(-2)*x2+(-1)*x6+(-1)*x37+x38+(-1)*x34\/0<= -3+x11+(-1)*x12+x8+(-1)*x21+2*x2+x6+x37+(-1)*x38+x34))
 (aJ:(0<= -1+(-1)*x6+x32+x18+(-1)*x8+(-2)*x2+x38+(-1)*x23\/0<=x6+(-1)*x32+(-1)*x18+x8+2*x2+(-1)*x38+x23))
 (aZ:(0<=x35+(-1)*x11+(-1)*x17+(-1)*x18+x22+(-2)*x34+x9+(-1)*x13\/0<= -1+(-1)*x35+x11+x17+x18+(-1)*x22+2*x34+(-1)*x9+x13))
 (ao:(0<=x32+(-2)*x9+(-1)*x0+x5+(-1)*x2+(-1)*x6+(-1)*x13\/0<= -1+(-1)*x32+2*x9+x0+(-1)*x5+x2+x6+x13))
 (aM:(0<=1+(-2)*x23+x32+x18+x9+(-1)*x3+x21+(-1)*x8+(-2)*x2+(-1)*x6+(-1)*x37+x38+(-2)*x34+x13\/0<= -2+2*x23+(-1)*x32+(-1)*x18+(-1)*x9+x3+(-1)*x21+x8+2*x2+x6+x37+(-1)*x38+2*x34+(-1)*x13))
 (ba:(0<=1+2*x23+x11+(-1)*x28+2*x32+(-1)*x12+(-2)*x2+x22+(-1)*x34+(-1)*x37+x38+(-3)*x13\/0<= -2+(-2)*x23+(-1)*x11+x28+(-2)*x32+x12+2*x2+(-1)*x22+x34+x37+(-1)*x38+3*x13))
 (aL:(0<= -3+x32+(-1)*x12+(-1)*x9+2*x34+(-2)*x23\/0<=2+(-1)*x32+x12+x9+(-2)*x34+2*x23))
 (aY:J4Q x12 x9)
 (aR:(0<=1+x23+(-2)*x11+x32+(-1)*x8+(-2)*x2+(-1)*x6+x18+x3+(-1)*x14\/0<= -2+(-1)*x23+2*x11+(-1)*x32+x8+2*x2+x6+(-1)*x18+(-1)*x3+x14))
 (aG:(0<= -2+(-1)*x23+x11+x32+x12+x18+(-1)*x9+(-1)*x19+x5+(-1)*x21+(-1)*x6+x34+(-7)*x14+(-1)*x13\/0<=1+x23+(-1)*x11+(-1)*x32+(-1)*x12+(-1)*x18+x9+x19+(-1)*x5+x21+x6+(-1)*x34+7*x14+x13))
 (aV:(0<=1+x2+3*x3+x14+x5+(-1)*x21+x8+(-1)*x38+2*x34+2*x23+(-1)*x13+(-1)*x11\/0<= -2+(-1)*x2+(-3)*x3+(-1)*x14+(-1)*x5+x21+(-1)*x8+x38+(-2)*x34+(-2)*x23+x13+x11))
 (aB:(0<=1+2*x13+x2+x14+(-2)*x18+x6+x22+(-2)*x34+x23\/0<= -2+(-2)*x13+(-1)*x2+(-1)*x14+2*x18+(-1)*x6+(-1)*x22+2*x34+(-1)*x23))
 (b7:(0<= -2+x5+(-1)*x21+x8+(-1)*x6+x32+x18+x9+(-1)*x13+(-1)*x23+(-1)*x10+(-1)*x12\/0<=1+(-1)*x5+x21+(-1)*x8+x6+(-1)*x32+(-1)*x18+(-1)*x9+x13+x23+x10+x12))
 (aD:(0<= -1+x32+x12+(-1)*x8+x13+(-1)*x2+4*x3+x14+x11+(-1)*x21+(-1)*x6+x5+(-3)*x15+4*x34+(-1)*x9+(-1)*x23\/0<=(-1)*x32+(-1)*x12+x8+(-1)*x13+x2+(-4)*x3+(-1)*x14+(-1)*x11+x21+x6+(-1)*x5+3*x15+(-4)*x34+x9+x23))
 (aA:(0<=1+(-1)*x11+x8+(-1)*x13+x5+x15+2*x2+(-1)*x6\/0<= -2+x11+(-1)*x8+x13+(-1)*x5+(-1)*x15+(-2)*x2+x6))
 (aU:(0<=x12+x6+(-1)*x18+x22+x3+(-2)*x14\/0<= -1+(-1)*x12+(-1)*x6+x18+(-1)*x22+(-1)*x3+2*x14))
 (aH:(0<=1+(-1)*x12+x8+(-1)*x13+x11+x21+x2+(-1)*x18+x3+(-1)*x15\/0<= -2+x12+(-1)*x8+x13+(-1)*x11+(-1)*x21+(-1)*x2+x18+(-1)*x3+x15))
 (aN:(0<=(-1)*x8+x13+(-2)*x2+(-3)*x3+2*x14+x32+x9+(-1)*x6+x18+(-4)*x34+(-1)*x16+2*x21+(-3)*x23\/0<= -1+x8+(-1)*x13+2*x2+3*x3+(-2)*x14+(-1)*x32+(-1)*x9+x6+(-1)*x18+4*x34+x16+(-2)*x21+3*x23))
 (aT:(0<= -2+(-1)*x23+(-1)*x11+x8+(-1)*x13+(-1)*x3+(-1)*x10\/0<=1+x23+x11+(-1)*x8+x13+x3+x10))
 (aQ:(0<= -1+x32+(-2)*x6+3*x16+x5+x8+(-4)*x15+(-2)*x23+(-1)*x10+(-1)*x13\/0<=(-1)*x32+2*x6+(-3)*x16+(-1)*x5+(-1)*x8+4*x15+2*x23+x10+x13))
 (aS:(0<=x8+(-1)*x13+(-1)*x6+x16+(-3)*x34+x9+(-1)*x23+(-2)*x3+2*x14+x21\/0<= -1+(-1)*x8+x13+x6+(-1)*x16+3*x34+(-1)*x9+x23+2*x3+(-2)*x14+(-1)*x21))
 (aI:(0<=2+x8+x17+(-1)*x13+(-1)*x6+(-1)*x2+2*x21+(-3)*x34+x9\/0<= -3+(-1)*x8+(-1)*x17+x13+x6+x2+(-2)*x21+3*x34+(-1)*x9))
 (aK:(0<=2+(-2)*x23+(-1)*x27+(-1)*x8+x17+(-2)*x3+x32+x18+x9+(-1)*x6+(-1)*x2+(-4)*x34+2*x21+2*x13+2*x38+(-1)*x10\/0<= -3+2*x23+x27+x8+(-1)*x17+2*x3+(-1)*x32+(-1)*x18+(-1)*x9+x6+x2+4*x34+(-2)*x21+(-2)*x13+(-2)*x38+x10))
 (aW:(0<= -1+x13+x5+(-1)*x21+x32+x18+(-1)*x34+(-1)*x16+(-1)*x10\/0<=(-1)*x13+(-1)*x5+x21+(-1)*x32+(-1)*x18+x34+x16+x10))
 (ap:(0<= -1+(-1)*x8+(-1)*x23+x27+(-2)*x17+x15+(-1)*x6+2*x16+x32+x18+(-2)*x19+(-2)*x2+(-2)*x3+(-2)*x34\/0<=x8+x23+(-1)*x27+2*x17+(-1)*x15+x6+(-2)*x16+(-1)*x32+(-1)*x18+2*x19+2*x2+2*x3+2*x34))
 (aP:(0<=7+x11+(-1)*x18+4*x21+(-5)*x34+4*x13+2*x2\/0<= -8+(-1)*x11+x18+(-4)*x21+5*x34+(-4)*x13+(-2)*x2))
 (bj:(0<=2*x11+x5+x2+(-1)*x34+(-3)*x15+x13+x10\/0<= -1+(-2)*x11+(-1)*x5+(-1)*x2+x34+3*x15+(-1)*x13+(-1)*x10))
 : False:=by
 have r:present (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38) uABV:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨bl,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨bI,r18⟩,⟨bx,r20⟩⟩,⟨⟨r21,bB⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,bV⟩,⟨r31,⟨bN,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bX,r35⟩,⟨bW,bO⟩⟩,⟨⟨bQ,bu⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨bT,r43⟩,⟨r44,bJ⟩⟩,⟨⟨bF,r47⟩,⟨r48,⟨bG,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨bH,r54⟩⟩,⟨⟨r55,bm⟩,⟨r57,bA⟩⟩⟩,⟨⟨⟨r59,bM⟩,⟨r61,bZ⟩⟩,⟨⟨r63,bE⟩,⟨r65,⟨r66,bP⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r68,r69⟩,⟨r70,r71⟩⟩,⟨⟨bo,bY⟩,⟨r74,r75⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,bq⟩⟩,⟨⟨r80,bL⟩,⟨r82,⟨r83,bS⟩⟩⟩⟩⟩,⟨⟨⟨⟨bK,r86⟩,⟨r87,bU⟩⟩,⟨⟨r89,r90⟩,⟨bC,r92⟩⟩⟩,⟨⟨⟨r93,r94⟩,⟨r95,bt⟩⟩,⟨⟨r97,bD⟩,⟨r99,⟨aX,aO⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨be,am⟩,⟨aF,bf⟩⟩,⟨⟨b9,aq⟩,⟨aC,a_⟩⟩⟩,⟨⟨⟨aJ,aZ⟩,⟨ao,aM⟩⟩,⟨⟨ba,aL⟩,⟨aY,⟨aR,aG⟩⟩⟩⟩⟩,⟨⟨⟨⟨aV,aB⟩,⟨b7,aD⟩⟩,⟨⟨aA,aU⟩,⟨aH,aN⟩⟩⟩,⟨⟨⟨aT,aQ⟩,⟨aS,aI⟩⟩,⟨⟨aK,aW⟩,⟨ap,⟨aP,bj⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 58 ab (bk 59 ai (bk 76 (bk 26 aj ak) al))) (load r)
theorem Kew {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r11:J7l zm zi zk)
 (r12:J84 zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (aH:(zF>=0))
 (aL:(zzd>=0))
 (r18:J79 zo zd zF)
 (aJ:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:J8N zm zth zi za zR)
 (aK:J6Z zo zg za zR zth zm zQ)
 (r23:J7s zpi za zi zm ze zh)
 (r24:J5L zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (be:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (b9:(zs>=0))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (aO:J93 zT zk zi)
 (aP:Jag zpi ze zR)
 (a_:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0)))
 (r43:J5z zg zyy)
 (r44:J8e zX zk zH za zR)
 (aG:J8d zY zo zg zl za zR)
 (aW:J7q zU zo zg zT za zR)
 (r47:J7K zZz zo zg zyy za zR)
 (r48:J7Y zX zY)
 (aX:J7h zU zZz zY)
 (r55:(zg=zg1))
 (aC:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (aN:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (bf:(((zR-zT)%8)=0))
 (b7:((zX%4)=0))
 (r65:((zY%4)=0))
 (r70:((((((((((9*zk)-zl)-(10*zs))+(2*za))+(4*zd))-zo)-(3*(za%2)))+(31*zi))+(3*zH))>=0))
 (r71:(((((((((((17*zk)-(22*zs))+(5*za))+(6*zd))-(5*(za%2)))+(58*zi))-(8*zb))+zyy)+(2*zR))+(5*zH))>=0))
 (aZ:(((((((((7*zk)-(2*zl))-(5*zs))+(2*za))-(2*(za%2)))+(24*zi))-(8*zb))+zR)>=0))
 (r75:((((((((((((7*zk)-zl)-(7*zs))+(2*za))+(3*zd))-zo)-(za%2))+(23*zi))-(8*zb))+zH)+zR)>=0))
 (r77:((((((((((((8*zk)-(1*zl))-(8*zs))+(3*za))+(9*zd))-(4*zo))-(5*(za%2)))+(31*zi))-(17*zb))+(2*zR))+(24*zH))>=0))
 (r78:((((((((((((4*zk)-(2*zl))-zs)+za)+zd)-zo)-(4*(za%2)))+(17*zi))-(8*zb))+zR)+(4*zH))>=0))
 (r80:(((((((((((4*zk)-(2*zl))-(1*zs))+(2*za))-(3*zd))-(5*(za%2)))+(17*zi))-(8*zb))+(1*zR))+(1*zH))>=0))
 (ba:(((((((((((((15*zk)-(3*zl))-(13*zs))+(5*za))+(13*zd))-(7*zo))-(3*(za%2)))+(50*zi))-(24*zb))+(13*zyy))+(3*zR))+(23*zH))>=0))
 (aY:((((((((((((17*zk)-(3*zl))-(16*zs))+(5*za))+(10*zd))-(5*zo))-(6*(za%2)))+(59*zi))-(16*zb))+(2*zR))+(7*zH))>=0))
 (r86:(((((((((9*zk)-(12*zs))+(2*za))-(12*zd))+(8*zo))-(12*(za%2)))+(40*zi))+(144*zH))>=0))
 :0<=(((((((((0+(8*zk))+((-10)*zs))+(3*za))+(1*zo))+((-4)*(za%2)))+(29*zi))+((-15)*zb))+(2*zR))+(2*zH)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let am:ℤ:=((1+zm)/2)
  let aI:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-am-za))
  let aB:ℤ:=((1+ap)/2)
  let ao:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let aA:ℤ:=(max (za+3*0) (ao))
  let aD:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let aq:ℤ:=((za)/2)
  refine qRI (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zX) (x5:=zY) (x6:=za) (x7:=zd) (x8:=am) (x9:=aq) (x10:=aB) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=aI) (x18:=ap) (x19:=ao) (x20:=aA) (x21:=aD) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zth) (x26:=zy) (x27:=zyy) (x28:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-aH;omega) (by clear*-aL;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aJ;omega) (by clear*-aK;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-aO;omega) (by clear*-aP;omega) (by clear*-r43;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-aG;omega) (by clear*-r48;omega) (by clear*-r55;omega) (by clear*-aC;omega) (by clear*-aC;omega) (by clear*-aN;omega) (by clear*-r71;omega) (by clear*-r77;omega) (by clear*-aY;omega) (by clear*-r86;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let am:ℤ:=((1+zm)/2)
  let aQ:ℤ:=(min (am) (zth-zm))
  let ap:ℤ:=(max (0) (zth-am-za))
  let aB:ℤ:=((1+ap)/2)
  let ao:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let aA:ℤ:=(max (za+3*0) (ao))
  let aD:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let aq:ℤ:=((za)/2)
  refine qRJ (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=za) (x5:=zd) (x6:=am) (x7:=aq) (x8:=aB) (x9:=zg) (x10:=zg1) (x11:=zh) (x12:=zk) (x13:=zm) (x14:=aQ) (x15:=ap) (x16:=ao) (x17:=aA) (x18:=aD) (x19:=zo) (x20:=zpi) (x21:=zs) (x22:=zth) (x23:=zy) (x24:=zyy) (x25:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-aH;omega) (by clear*-aL;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aJ;omega) (by clear*-r21;omega) (by clear*-aK;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-b9;omega) (by clear*-aO;omega) (by clear*-aP;omega) (by clear*-r43;omega) (by clear*-r55;omega) (by clear*-aC;omega) (by clear*-aN;omega) (by clear*-r61;omega) (by clear*-r71;omega) (by clear*-r86;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let am:ℤ:=((1+zm)/2)
  let ap:ℤ:=(max (0) (zth-am-za))
  let aB:ℤ:=((1+ap)/2)
  let ao:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let aA:ℤ:=(max (za+3*0) (ao))
  let aq:ℤ:=((za)/2)
  let aF:ℤ:=((zY)/4)
  refine qRK (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aq) (x12:=aF) (x13:=aB) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zl) (x19:=zm) (x20:=ap) (x21:=ao) (x22:=aA) (x23:=zo) (x24:=zpi) (x25:=zs) (x26:=zth) (x27:=zy) (x28:=zyy) (x29:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-aH;omega) (by clear*-aL;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aJ;omega) (by clear*-aK;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r28;omega) (by clear*-aO;omega) (by clear*-aP;omega) (by clear*-r44;omega) (by clear*-aG;omega) (by clear*-aG;omega) (by clear*-aW;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-aX;omega) (by clear*-r55;omega) (by clear*-aC;omega) (by clear*-aC;omega) (by clear*-r59;omega) (by clear*-aN;omega) (by clear*-r61;omega) (by clear*-r65;omega) (by clear*-r70;omega) (by clear*-aZ;omega) (by clear*-r80;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let am:ℤ:=((1+zm)/2)
  let ap:ℤ:=(max (0) (zth-am-za))
  let aB:ℤ:=((1+ap)/2)
  let ao:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let aA:ℤ:=(max (za+3*1) (ao))
  let aM:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let aq:ℤ:=((za)/2)
  refine qRL (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zX) (x5:=zY) (x6:=za) (x7:=zd) (x8:=am) (x9:=aq) (x10:=aB) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=ap) (x18:=ao) (x19:=aA) (x20:=aM) (x21:=zo) (x22:=zpi) (x23:=zs) (x24:=zth) (x25:=zy) (x26:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-aH;omega) (by clear*-aL;omega) (by clear*-r18;omega) (by clear*-aJ;omega) (by clear*-aK;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-aO;omega) (by clear*-aP;omega) (by clear*-r44;omega) (by clear*-aG;omega) (by clear*-r48;omega) (by clear*-r55;omega) (by clear*-r55;omega) (by clear*-aC;omega) (by clear*-aC;omega) (by clear*-r59;omega) (by clear*-r70;omega) (by clear*-r80;omega) (by clear*-aY;omega) (by clear*-no;omega) <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aV:ℤ:=((za+1-1-zm)/2)
  let am:ℤ:=((1+zm)/2)
  let aI:ℤ:=(max (0) (2*zm-zth))
  let aQ:ℤ:=(min (am) (zth-zm))
  let ap:ℤ:=(max (0) (zth-am-za))
  let aB:ℤ:=((1+ap)/2)
  let ao:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let aA:ℤ:=(max (za+3*1) (ao))
  let aM:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let aD:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let aU:ℤ:=(if 0<zg then 1 else 0)
  let aR:ℤ:=((zo)/2)
  let aq:ℤ:=((za)/2)
  let aS:ℤ:=((zR-zT)/8)
  let aT:ℤ:=((zX)/4)
  let aF:ℤ:=((zY)/4)
  refine qRM (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=aV) (x11:=am) (x12:=aR) (x13:=aq) (x14:=aS) (x15:=aT) (x16:=aF) (x17:=aB) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=aU) (x25:=aI) (x26:=aQ) (x27:=ap) (x28:=ao) (x29:=aA) (x30:=aM) (x31:=aD) (x32:=zo) (x33:=zpi) (x34:=zs) (x35:=zth) (x36:=zy) (x37:=zyy) (x38:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r4;omega) (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-aH;omega) (by clear*-aL;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aJ;omega) (by clear*-r20;omega) (by clear*-aK;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-be;omega) (by clear*-r33;omega) (by clear*-r33;omega) (by clear*-aO;omega) (by clear*-aP;omega) (by clear*-a_;omega) (by clear*-r43;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-aG;omega) (by clear*-aG;omega) (by clear*-aW;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-r48;omega) (by clear*-r48;omega) (by clear*-aX;omega) (by clear*-r55;omega) (by clear*-r55;omega) (by clear*-aC;omega) (by clear*-aC;omega) (by clear*-r57;omega) (by clear*-aN;omega) (by clear*-aN;omega) (by clear*-bf;omega) (by clear*-b7;omega) (by clear*-r65;omega) (by clear*-r75;omega) (by clear*-r77;omega) (by clear*-r78;omega) (by clear*-r80;omega) (by clear*-ba;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
