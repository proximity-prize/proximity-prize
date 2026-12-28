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
private abbrev JA:=uA 0xa9424a
private abbrev JB:=uAQ 0x994143202155
private abbrev JC:=uDa 0x4241808b05d890432517692
private abbrev JD:=uIZ 0x138b2322885ef88e345c14955e3bd32
private abbrev JE:=s 4 6 8 0x9517984157d2
private abbrev JF:=jU 4262420 0x1e8a20e2203c79211d0362559edbae2799
private abbrev JG:=uIZ 0x138b2322885e798e345c14955e3bd32
private abbrev JH:=jU 4264464 0xd6b176193842379bcf33797b93f
private abbrev JI:=uA 0xb44047
private abbrev JJ:=uSC 0x38b360014bbddb4e80987cf72
private abbrev JK:=uCM 0x57568d1a14291034
private abbrev JL:=uDc 0x4220e01040302ee2a41245ad12
private abbrev JM:=s 4 6 12 0x4504724975329d5cdc
private abbrev JN:=jU 7346711 0x1b7ed3a42111580e85a1385ad682d5d0428592a858385440810b4f3c5a
private abbrev JO:=uU3 0x65c4b795a78e48b429ad5ccaa3d89e946aa52e1179aa
private abbrev JP:=uBV 0x8bc5908c22070f11047a0371963dbbd289f33
private abbrev JQ:=s 3 8 25 0xb01272606180508070838045a0622142201972711063773922
private abbrev JR:=uB7 0x1610aa46a1b22
private abbrev JS:=uI 0xa6544c44
private abbrev JT:=d 34 (uF1 0x4df61709a1ab5e0571f7868a63e2782244a) (jU 4198932 0x97ccb0550eb705064e5c28643d27516246)
private abbrev JU:=d 34 (uF1 0x4df61708e286ae7815c7e68a63e2782244a) (uCT 0x137d85c238a1ab7c2414c7648a83e27a2a44a)
private abbrev JV:=uYl 0x1a42c0c12b59359370f169e2
private abbrev JW:=uYl 0x1a42c062095cc9ac997169e2
private abbrev JX:=jU 4229775 0x3965802a5664acb14e18092305
private abbrev JY:=uUr 0x4560002893c0b870fa1190e2
private abbrev JZ:=uMJ 0x4e2c8c8a216ae3b319cab8292b1d32
private abbrev Ja:=d 38 (uW 0x74226e60c2216042255144) JS
private abbrev Jb:=uMJ 0x4e2c8c82e2216afbb319cc292b1d32
private abbrev Jc:=uBa 0x219
private abbrev Jd:=uA 0xaa404d
private abbrev Je:=uA 0xa54053
private abbrev Jf:=uA 0xb54243
private abbrev Jg:=uJ7 0x86810a970418b360fc511404990a62e5d3064fcc31
private abbrev Jh:=uDl 0x4bd0c14ea30e042923e58d47d01
private abbrev Ji:=uAB 0x8d3442482024434b
private abbrev Jj:=uR 0x874221605829666821
private abbrev Jk:=uBO 0xa76231906f42112012321696972031
private abbrev Jl:=uCc 0xc49e122b082c21
private abbrev Jm:=uBk 0x25a042458a0408d01a64f1b3a
private abbrev Jn:=uAU 0x8a53224061412521232a2543
private abbrev Jo:=uGW 0x6097020a1c5050a22f9d936c0ab1b1
private abbrev Jp:=uBv 0xc0604b404121624121221767323660286531
private abbrev Jq:=uEx 0x1b797a3db7a65738f65a211722965f1aa933d9971ab6ec29
private abbrev Jr:=jU 2101900 0x52bd1469444d7043
private abbrev Js:=uAm 0x12797a00414eb8c42148409634d7d01
private abbrev Jt:=uCc 0x831a02152a913d
private abbrev Ju:=uL5 0x1d7c4582ac443e056b2fb
private abbrev Jv:=uKe 0xa0714a5d500046d4dea31
private abbrev Jw:=jU 5345807 0x3a61f173bf2bae98879b5dbddf019
private abbrev Jx:=uB7 0x1511274ac1421
private abbrev Jy:=uFI 0x488609040a91445640caa
private abbrev Jz:=d 54 Jy (uDa 0x244306020548a22620416aa)
private abbrev J0:=uHd 0x2d7a885879caa27e4e856dcd9709
private abbrev J1:=uBa 0x21a
private abbrev J2:=uA 0xaa404e
private abbrev J3:=uA 0xa54054
private abbrev J4:=uBx 0xa5414440464145
private abbrev J5:=uDl 0x31352b37e2cbcd2b493d7244cb7e29
private abbrev J6:=uA 0xb84046
private abbrev J7:=jU 4264344 0x79af90c10b56f58dde219f9ea9243242a7c29
private abbrev J8:=jU 4198935 0x1d753526034555669d171219673e055c781f345
private abbrev J9:=d 49 (uBI 0x32eb9ba5908c3dcc21253a6be276979f3e322f8fcdbe7b9) J8
private abbrev JAA:=uUp 0x53520480d105182b45c48659cf89c7a1f345
private abbrev JAB:=uM3 0x219a6660c3166c1f8836cc5163460d142240489
private abbrev JAC:=uCM 0x4a80858284cc50a1
private abbrev JAD:=jU 3150478 0x19f63480b31ae36c02a6eaf
private abbrev JAE:=uBg 0x3872e4ae3c61f05245e04a79381e0139
private abbrev JAF:=uL5 0x26c0052975417013ba71
private abbrev JAG:=uAr 0x8e392537
private abbrev JAH:=uFs 0x102b6b
private abbrev JAI:=uA6 0x4c8701020c14904a852912669491
private abbrev JAJ:=uFx 0x1fb80ab892a97a92f918939
private abbrev JAK:=uSO 0x3e1e1e6f1014260f9f088cf359c015789631
private abbrev JAL:=uAC 0x8741c02080604d8a3a21
private abbrev JAM:=d 1 JAL (uSU 0x267cb6320b8885b75dd085215d31)
private abbrev JAN:=jU 4266516 0x7dd1d0998529145195c2173c92107c4bc36
private abbrev JAO:=uAQ 0x97414320204f
private abbrev JAP:=uAr 0x8635252d
private abbrev JAQ:=uA 0xab4144
private abbrev JAR:=s 4 6 8 0xa117d2492751
private abbrev JAS:=jU 3183118 0x723e3e422ce66e6855a3
private abbrev JAT:=uB7 0x16d12246891aa
private abbrev JAU:=s 3 8 23 0x445032221032905211113b31a121e308212b12d0113309
private abbrev JAV:=jU 5345688 0xe9a654d1154627124e3e99d6777800c3facc269441
private abbrev JAW:=s 4 6 15 0x309268524208e1518454858
private abbrev JAX:=uJ8 0x302053304652406211122a401043a308318e80114309
private abbrev JAY:=d 1 (jU 4231694 0x8d80052cf6d50b814db1) JAR
private abbrev JAZ:=uEg 0x4220e01040302ce14519a611
private abbrev ao:=d 1 (jU 4262540 0xc2a2c1909398eb62c4203) JAR
private abbrev aj:=uA 0xa44046
private abbrev ak:=uA 0xa1404a
private abbrev al:=uAQ 0x98424320204f
private abbrev ap:=uR 0x8341c0216050833021
private abbrev aq:=uCM 0x61868a13087017c1
private abbrev av:=uDK 0x1d97d0f9e1c88f80f999794d2529c1e30
private abbrev aw:=uCi 0xead0ebcc91a8b223e03e652dc49e75e9c567
private abbrev aA:=s 4 9 18 0x20261623894a402190046a01898164b3489d0f0e1
private abbrev aB:=uAN 0xb6b132a
private abbrev aC:=uLg 0xc08622444820c0a0920cf
private abbrev aD:=d 6 (uAD 0x606c39bce48885a517ee7a63d85d57deb17e29055575eece58f20a5) (uAf 0xe72fc20269661789282208429567856c212ebc309e4f1)
private abbrev aF:=uDb 0xbd09080888102e850e04a96018
private abbrev aG:=uDa 0x43438081060a20492050d91
private abbrev aH:=uPl 0xe7d5c885878c3e4f1e90f8279
private abbrev aI:=uAC 0x8341c0208060498a3021
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def a8:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb].getD i JA) (fun i=>[(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uJf),(s 4 6 8),(uBv),(uDF),(uAm),(uDa),(uA6),(uGW),(uLc),(uBV),(uAG),(uDm),(uIi),(uY4),(uSn),(uIr),(uEJ),(uA9),(uIV),(uBJ),(uPx),(uMA),(uDn),(uCQ),(uDY),(uVS),(uEx),(uCB),(uSY),(uOr),(uAt),(uSC),(uIf),(uST),(uBP),(uIq),(uZ0),(uBm),(uIX),(uOs),(uEH),(uA4),(uDx),(uS4),(uLB),(uVZ),(uC8),(uG7),(uDL),(uDl),(uIW),(s 4 6 13),(uCD),(uEi),(uBz),(uM3),(s 2 7 28),(uBg),(uGX),(s 3 7 25),(uQr),(uJW),(uPw),(uL7),(uAJ),(uAd),(uVt),(uCT),(uB0),(uNh),(uDK),(uSc),(uG8),(uQh),(uDs),(uAV),(uU9),(uCR),(uMB),(uZe),(uIZ),(uCi),(uKn),(uDr),(uYJ),(uPm),(uU8),(uB6),(uAw),(uKg),(uPl)].getD i (uA)) (uA) 7 5 7
theorem qRy {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ}
 (r0:0<=x21)
 (r1:J4C x21 x20 x26)
 (r2:x_z x21 x20 x26)
 (r3:xce x20 x10)
 (r4:x92 x20 x10)
 (r5:0<=x22)
 (r6:xK9 x22 x26 x10 x8)
 (r7:bZx x22 x26 x10 x8)
 (r8:xce x22 x12)
 (r9:x92 x22 x12)
 (r10:0<=x23)
 (r11:xK9 x23 x26 x10 x18)
 (r12:bZx x23 x26 x10 x18)
 (r13:xce x23 x13)
 (r14:x92 x23 x13)
 (am:J5w x3 x4 x14)
 (r16:xb9 x17 x15)
 (aT:xb9 x8 x11)
 (r18:0<=x8)
 (aM:0<=x18)
 (r20:J4n x8 x18 x24 x27)
 (r21:xcJ x26 x24 x16)
 (aO:x9j x26 x24 x16)
 (r23:0<=x20)
 (r24:x92 x20 x26)
 (r25:x85 x19 x21)
 (r26:0<=x27)
 (r27:0<=x0)
 (r28:0<=1+(-1)*x0)
 (r29:0<=x29)
 (b7:xvq x24 x9 x0)
 (r31:xK7 x24 x9 x0)
 (aW:xcJ x2 x9 x17)
 (r33:x9j x2 x9 x17)
 (ba:J5G x26 x20 x10 x8 x3)
 (r35:Jb1 x26 x20 x10 x8 x3)
 (b9:xvw x24 x16 x8 x3 x12 x2)
 (aX:0<=x17)
 (aZ:J6A x16 x20 x8 x2)
 (aL:x_v x6 x24 x16 x19 x8 x3)
 (r40:x_u x6 x24 x16 x19 x8 x3)
 (r41:xKI x5 x24 x16 x4 x8 x3)
 (a_:x_y x5 x24 x16 x4 x8 x3)
 (r43:xKF x7 x24 x16 x28 x8 x3)
 (r44:xgy x5 x7 x6)
 (aU:xgy x6 x5 x7)
 (aQ:J8L x16 x3 x13 x1)
 (r47:J6k x3 x4 x14)
 (r48:J7b x1 x9 x16 x29 x17 x28)
 (aR:x_s x15 x25)
 (r50:JeD x8 x18 x24 x28 x16)
 (r51:JbK x19 x9 x11 x1 x25)
 (r52:(0<= -1+(-1)*x17+(-1)*x15+(-1)*x24+x9+x0+x2\/0<=x17+x15+x24+(-1)*x9+(-1)*x0+(-1)*x2))
 (aS:bZV x11)
 (r54:JeI x11 x0 x9)
 (r55:J4Q x23 x13)
 (aJ:(0<= -1+(-1)*x26+x16+x0+x9\/0<=x26+(-1)*x16+(-1)*x0+(-1)*x9))
 (r57:(0<=(-1)*x26+x15+x25+x9+x11+x1+x3\/0<= -1+x26+(-1)*x15+(-1)*x25+(-1)*x9+(-1)*x11+(-1)*x1+(-1)*x3))
 (aN:(0<=1+(-1)*x24+x29+2*x9+x3+(-1)*x14+x15+x25+x11\/0<= -2+x24+(-1)*x29+(-2)*x9+(-1)*x3+x14+(-1)*x15+(-1)*x25+(-1)*x11))
 (r59:(0<=x15+x8+x11+(-1)*x26+x16+x20+x9+2*x3+(-3)*x14+x25+x29\/0<= -1+(-1)*x15+(-1)*x8+(-1)*x11+x26+(-1)*x16+(-1)*x20+(-1)*x9+(-2)*x3+3*x14+(-1)*x25+(-1)*x29))
 (aV:(0<=(-1)*x10+x15+x25+x9+x11+x1+x3\/0<= -1+x10+(-1)*x15+(-1)*x25+(-1)*x9+(-1)*x11+(-1)*x1+(-1)*x3))
 (r61:J53 x12)
 (bf:(0<=1+x15+(-1)*x8+(-1)*x24+(-1)*x16+x9\/0<= -2+(-1)*x15+x8+x24+x16+(-1)*x9))
 (r63:(0<=2+x3+(-2)*x14+2*x15+(-1)*x24+x29+2*x9+x25+x11\/0<= -3+(-1)*x3+2*x14+(-2)*x15+x24+(-1)*x29+(-2)*x9+(-1)*x25+(-1)*x11))
 (aP:(0<=2+x20+(-2)*x10+(-2)*x12+(-1)*x16+(-1)*x2+x9+(-1)*x8+x3+2*x15+x25+x11+x1\/0<= -3+(-1)*x20+2*x10+2*x12+x16+x2+(-1)*x9+x8+(-1)*x3+(-2)*x15+(-1)*x25+(-1)*x11+(-1)*x1))
 (r65:(0<= -1+2*x20+(-2)*x10+(-1)*x17+(-2)*x26+x24+2*x16+x0+x3+(-1)*x12\/0<=(-2)*x20+2*x10+x17+2*x26+(-1)*x24+(-2)*x16+(-1)*x0+(-1)*x3+x12))
 (r66:(0<=2+(-1)*x3+(-1)*x19+x9+(-1)*x6+(-1)*x8+2*x15+2*x25+x11+x1\/0<= -3+x3+x19+(-1)*x9+x6+x8+(-2)*x15+(-2)*x25+(-1)*x11+(-1)*x1))
 (aY:(0<=2+(-2)*x10+x8+(-1)*x12+3*x3+x14+(-1)*x17+2*x15+(-1)*x24+(-1)*x16+x19+x9+x0+x6+x25\/0<= -3+2*x10+(-1)*x8+x12+(-3)*x3+(-1)*x14+x17+(-2)*x15+x24+x16+(-1)*x19+(-1)*x9+(-1)*x0+(-1)*x6+(-1)*x25))
 (r68:(0<=4+(-1)*x3+x14+x24+2*x16+(-1)*x19+2*x29+x9+(-1)*x0+(-1)*x2+(-1)*x8+(-1)*x6+4*x15+2*x25+x11\/0<= -5+x3+(-1)*x14+(-1)*x24+(-2)*x16+x19+(-2)*x29+(-1)*x9+x0+x2+x8+x6+(-4)*x15+(-2)*x25+(-1)*x11))
 (r69:(0<=4+(-3)*x3+x14+(-1)*x17+3*x15+x26+x24+x16+(-1)*x20+(-1)*x19+(-1)*x0+x29+x9+(-1)*x2+(-2)*x8+(-1)*x6+2*x11+x1+3*x25\/0<= -5+3*x3+(-1)*x14+x17+(-3)*x15+(-1)*x26+(-1)*x24+(-1)*x16+x20+x19+x0+(-1)*x29+(-1)*x9+x2+2*x8+x6+(-2)*x11+(-1)*x1+(-3)*x25))
 (r70:(0<=3+(-1)*x12+x23+(-1)*x13+x3+2*x14+2*x15+(-2)*x24+(-3)*x16+x9+x25\/0<= -4+x12+(-1)*x23+x13+(-1)*x3+(-2)*x14+(-2)*x15+2*x24+3*x16+(-1)*x9+(-1)*x25))
 (r71:(0<=1+x15+x0+x16+x3+(-2)*x14+x25+x11+x9+(-1)*x26+x20+(-1)*x10\/0<= -2+(-1)*x15+(-1)*x0+(-1)*x16+(-1)*x3+2*x14+(-1)*x25+(-1)*x11+(-1)*x9+x26+(-1)*x20+x10))
 (aK:(0<=1+(-1)*x20+x10+2*x14+(-1)*x17+x15+x25+x11\/0<= -2+x20+(-1)*x10+(-2)*x14+x17+(-1)*x15+(-1)*x25+(-1)*x11))
 (be:(0<=3+(-1)*x23+x26+(-1)*x18+x3+x24+(-2)*x16+(-1)*x0+2*x15+2*x25+2*x11+x1+(-1)*x20\/0<= -4+x23+(-1)*x26+x18+(-1)*x3+(-1)*x24+2*x16+x0+(-2)*x15+(-2)*x25+(-2)*x11+(-1)*x1+x20))
 (r74:(0<= -1+(-1)*x26+x16+x0+x9+(-2)*x28+x20+x3+(-1)*x2\/0<=x26+(-1)*x16+(-1)*x0+(-1)*x9+2*x28+(-1)*x20+(-1)*x3+x2))
 (r75:(0<=1+2*x14+x9+x17+(-1)*x20+x15+x25\/0<= -2+(-2)*x14+(-1)*x9+(-1)*x17+x20+(-1)*x15+(-1)*x25))
 (r76:(0<=x15+x25+x9+x11+x1+(-1)*x2+x3\/0<= -1+(-1)*x15+(-1)*x25+(-1)*x9+(-1)*x11+(-1)*x1+x2+(-1)*x3))
 (r77:Jau x20 x10 x11 x2)
 : False:=by
 exact Gap74.uci (jYd x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)
  (efAQ Jia (l (q (a yDv jVV))) (l V1a) JRG Joc Jhs (l (q (a (a (a jVO jVs) jVB) (v 8)))) (l (o Ji7 (q V1b))) yEH (l yOZ) Jh8 (l (q (a (a (a jVU jVs) jVB) jVZ))) (l (o Ji3 (q (a (a (a jVR jVV) jVD) jVn)))) (l y_S) (l (q (a jVR Jg6))) (l yP0) (l yP1) JkS Jgw Jh3 (l (q (a (a (a (v 8) jVZ) JgN) jVm))) (l (q (a (a jVV jVp) Jgj))) (l (q (a (a jVs jVf) Jgc))) Jhn (l (q (a jVl Jhd))) JQl JjN JgS Jh6 JiE JRH JRI JZf JZg (l (o (q (a yDn jVD)) (q (a (a yDn jVA) Jgd)))) (l (o (q (a yDn jVD)) (q (a (a (a jVs jVS) (v 8)) Jgt)))) (l (q (a (a (a (a (a jVp jVr) (v 8)) (v 3)) jVI) (v 2)))) Jhc (l yZ0) (l (q (a (a (a (a (a Jgi jVp) Jgj) jVh) xcf) Jgv))) (l (q (a (a (a (a yDj Jgc) jVi) xKD) JgA))) (l (q (a (a (a (a (a (v 5) jVp) Jgj) jVY) (v 8)) Jgt))) (l (q (a (a (a (a (a jVE jVf) Jgc) (v 4)) jVA) Jgd))) (l (q (a (a (a (a (a (v 7) jVp) jVr) jVz) (v 8)) (v 3)))) JlD JlZ (l (q yP2)) (l yP3) (l (o (q (a (a Jn4 Jgj) Ji9)) (q (a yMV Jhv)))) (l (q (a Jg5 jVv))) (l (o (q (a (a yCS JgU) JrV)) (q (a jVr jVu)))) (l (q (a yP4 JZc))) (l (o (q (a (a (a (a (a Jnc jVo) jVp) (v 9)) (v 0)) (v 2))) (q (a (a (a (a (a jVT jVM) jVf) jVC) jVj) jVH)))) JhY (l (o (q (a (a JkW (v 0)) (v 9))) (q (a (a jVG jVj) jVC)))) (l VzB) (l (o (q V2I) (q (a (a yM9 jVj) jVC)))) (l (o (q (a (a (a (a (a (a jVs jVM) jVv) (v 9)) jVG) (v 1)) (v 3))) (q (a (a (a (a (a (a Jrm jVo) jV9) jVC) jVJ) jVe) jVP)))) (l (o (q (a (a (a (a (a (a (a JQ1 jVd) jV6) (v 3)) jVq) jVM) jVv) jVG)) (q (a (a (a (a (a (a (a yx7 jVw) xKA) jVP) jVK) jVo) jV9) jVJ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVM (v 8)) jVG) jVs) jVc) jVS) (v 9)) Jgt) JoB) jVv) jVd)) (q (a (a (a (a (a (a (a (a (a (a Jna jVA) jVJ) jVV) jVr) jVl) jVC) Jgd) JnS) jV9) jVw)))) (l (o (q (a (a (a (a (a (a jVD jVM) jVv) (v 9)) jVG) (v 1)) (v 3))) (q (a (a (a (a (a (a JkX jVo) jV9) jVC) jVJ) jVe) jVP)))) JRX (l (o (q (a (a (a (a ywE jVA) jVp) jVr) (v 9))) (q (a (a (a (a ywD (v 8)) jVf) jVc) jVC)))) (l (o (q (a (a (a (a (a (a (a (a (k 2) (v 3)) Jge) Jg2) jVp) jVd) jV6) jVv) jVG)) (q (a (a (a (a (a (a (a (a Jg7 jVP) Jg9) Jg5) jVf) jVw) xKA) jV9) jVJ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a yLI Jar) JfX) jVr) jVH) (v 9)) jVA) (v 3)) Jg2) jVv) jVG) (v 1))) (q (a (a (a (a (a (a (a (a (a (a (a yLJ JfS) Jck) jVc) (v 2)) jVC) (v 8)) jVP) Jg5) jV9) jVJ) jVe)))) (l (o (q (a (a (a (a (a (a (a (a yEh Jar) jVg) Jho) jVf) Jgc) (v 0)) (v 3)) jVN)) (q (a (a (a (a (a (a (a (a JgF JfS) jVT) Jhd) jVp) Jgj) jVj) jVP) jVI)))) (l (o (q (a (a (a (a (a (a (a (a yCq jVi) (v 9)) jVQ) jVA) Jg2) Jie) jVG) (v 1))) (q (a (a (a (a (a (a (a (a yCr jVh) jVC) (v 6)) (v 8)) Jg5) Jiq) jVJ) jVe)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a JoE (v 8)) jVN) Jja) jVK) jVg) Jg2) jVp) jVr) jVh) (v 9)) (v 0)) (v 6)) jVv)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a Jg7 JfS) jVA) jVI) Jj9) jVq) jVT) Jg5) jVf) jVc) jVi) jVC) jVj) jVQ) jV9)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jVP) jVK) jVf) Jgc) jVi) JhF) (v 9)) jVj) jVH) jVA) jVQ) JiQ) Jie) jVG)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a JgO (v 3)) jVq) jVp) Jgj) jVh) Ji9) jVC) (v 0)) (v 2)) (v 8)) (v 6)) JiY) Jiq) jVJ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) Jj9) jVK) jVg) Jlu) jVV) jVf) jVc) jVl) jVi) jVj) jVd) (v 9)) jVH) xKD) jVQ) xnV) (v 1)) yDu)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JgO Jja) jVq) jVT) JjI) jVs) jVp) jVr) jVS) jVh) (v 0)) jVw) jVC) (v 2)) xcf) (v 6)) xhL) jVe) JZc)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 3) jVN) jVU) jVk) (v 3)) Jg9) Jg2) JgN) JnU) (v 9)) jVv)) (q (a (a (a (a (a (a (a (a (a (a Jgx jVI) jVR) jVL) jVP) Jge) Jg5) JgU) Jlt) jVC) jV9)))) (l (o (q (a (a (a (a (a (a (a (a (a (a ywE (v 0)) jVc) (v 3)) Jge) jVv) jVG) (v 9)) jVs) jVS) jVD)) (q (a (a (a (a (a (a (a (a (a (a ywD jVj) jVr) jVP) Jg9) jV9) jVJ) jVC) jVV) jVl) jVB)))) (l (o (q (a (a (a (a (a (a JoJ jVB) Jg9) jVg) jVM) jVv) jVG)) (q (a (a (a (a (a (a JYV jVD) Jge) jVT) jVo) jV9) jVJ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a JsO jVV) jVn) (v 3)) jVf) Jgj) jVj) Jg2) Jie) xnV) (v 1)) jVl)) (q (a (a (a (a (a (a (a (a (a (a (a yB4 jVs) jVZ) jVP) jVp) Jgc) (v 0)) Jg5) Jiq) xhL) jVe) jVS)))) (l (o (q (a (a (a (a V2I Jhv) jVS) (v 3)) jVH)) (q (a (a (a (a (a (a yM9 jVj) jVC) Jhg) jVl) jVP) (v 2))))) (l (o (q (a (a (a (a (a (a (k 1) Jg9) (v 9)) jVT) jVl) jVM) jVv)) (q (a (a (a (a (a (a JfZ Jge) jVC) jVg) jVS) jVo) jV9)))) (l (o (q (a (a (a (a (a (a jVM jVv) (v 9)) jVG) (v 1)) jVH) (v 3))) (q (a (a (a (a (a (a Jna jV9) jVC) jVJ) jVe) (v 2)) jVP)))) (l (o (q (a (a yCX jVJ) jVH)) (q (a (a yCY jVG) (v 2))))))
  (d 52 (d 53 (uA 0xa24051) (d 54 (d 45 (d 55 JA (d 48 (a8 (n75 ["=2OF%lnJZz:OCov|Ke5~",",<,R9ih{d.g%2K1n39sz","@J9Y|Dxr*2)%{<.Q3MQ`","=C9#Ovb5HK)]\\rJ=nz11","eL~*XPd]nKgFr@L&OJR;","'K*^TC+SY26xOUR'B#:c","1VReM6~t3JD?qjGsYL|~","h2rqYU,K~L3D/Bd5K{|%","Z~,vE8Rqq@}DgT^2OlDu","A+k#{,T'Wc4eU.\\J+j+H","spDjQ9=GZdsBPrRg@R3r","5oe7M@bCuh[JHf,{bMKx","V`;q_R($Gp]#\\px$UOlY","P^Fmtv(sSQoaIk+g\\Z~b","SFb*F7o7U,48<J_'Z[&D","\\H<_nbnt]o||*G@U\\(J$","_YJQjYM&dWg{P7mTG+7x","4?[CH@JCj{#MA1[UCyDX","ZE6+'}\\6:j#MTH)ihynO","l6QfX}5ZnM3~gxVS?qW.","]+oJ/hoQ`y;PRRcwtI3o","i7TCglBRS'D]F>JV#u58",",5(>3P\\:fB1,_^`%X^kQ","niMPmn42nklOI5,Zc[/1","dl<8(gf8wtQ]CPOWB9Ki","QpZV%<K6kJS2w1y@`C06","l|$..M9>o0rz{Bb@('}G","mWEnWzEHK=QzF+I]XTtE","\\0UkV|UD~^Ao`l8LmR/b","^PkM>zo0U11c`C_Rv2#q","K\\*LO@nO`hbHON'(L0&=","|e@tRz~loL(GXGO:'oQT","O9HCMaURhiT0Rd2;P&B/","pt|?illQd80QGtWDGCCt","q;G+sv8MB{`/i\\uzivY2","t'Z2pGo4+;:[3P.e{uC>",":3RW'WT}:_4[~4]QpkdS","IQhm3MJKOuWr+r`DG?o|","p,^_,RC*mUp5s2@3&i@Q","R(>}G`T\\2Ge"])) (a8 (n75 ["9`Pcaq8[a9Khr^Q6gDZ[","f>,,VBp:WpbgvS8BG/sK","pT7^Mky]EY%<Vt]Wg^y2","|<6rb[mA;/<NcURCio.Z","1QK~@NqUcz*heI<v*5IV","at}W$=*g*B6Cm$dPay>i","e(t$XFW,MaJI`5Oe\\[Os","dP&T]P3q.ur<Z1L[y2W,","XJhxS=R]d%iLg~xy*ANd","_@,@zq8~qC[o=j);^(uH",":9g/E>Me|zLw[gwAmXz$","W,>n~mu}3}7ek_/uiTp6","X4{aq:n#eUd_p)6v8/[y","~}ORX0OoSXz4\\uT*mY<7","Uh#k+F6%2P`r*5O>J~i*","9rL=WLH58dq?h6L?,gb1",",MHk@deLQ(WBUp(X2/}o","Eb6|F]I<mT@h/S/W{s&w","JSMK;tK=xK<PER7*,qPB","Z;{X?|t\\Np_0]x5YnL@G",".>F<e>Bm+cM7&>NROCvy","Xlywt8dK$G>AIZ,X${p&","tH(c^C`c,^Y)fYJK+UbJ","<A)@zOP@FPO8FMaGNBDu","s`w*zIg/?$KMxEm5&Av_","p[cOPffO')*n.\\F6&w#k","XxIO5z'^G#[TBAvkGoSh","xRwq$%Z+y/3m&CK`tA;~","J=n*<ufs35>?UrC#[#Rt","nyYRFy0]2Z~osVtJ9l^.","+S`s+A~iH0^=#Z:bJ[c'","(M+F9X~|Wq?|}x:y5LNk","1}G[26y[x_K>~p*OScL*","n~y>'^w#7"])))) (a8 (n75 ["'zxze]FlTt`]b`W{OIr@","W(1Oiooo|}iNV;te8>o`","nx&1;aD[COz;9JV3WI1M","hs5(]f3K#AqJ&D4Vd3Jj","P#j/#Ubtl4tw0:YIb@_M","pWTuFUJ]1'%AoUR$$zoj","oxXKWdlZ/H4@Gs;kNm_g","~I=g(O_leCd}.9nO:JNB","XR@\\bRnvDW^K'a@f<6:(","/$v@F~RKDl3YMj\\rFVRu",",3DOLoZ}a%wP<sMq#_;Z","eg{?@6YMFe/}lG#a*&7)","u'CCGZE{4IS+2*K{8E"]))) (d 55 JA (d 56 JB (d 48 (d 2 JC (d 34 JD (d 57 JE (d 60 (s 4 6 8 0xa1179859d452) (d 12 (a8 (n75 ["$W/A&gFxsu8&Z.07r<WI","_WV#nMkvZcY6~0q8nq~^","oi]rxBeA)\\M./uBVgk9b","&fP*A~Nxdk@E5f;O\\x&0","4ST0d~#*'G2UM`+Mpt4l","Osnx@#&#TeO~U[uZi(2V","Y%K\\uV6,k*6?^m<|b*eH","U$oUIjnn*(c=a3j.L(B;","t{JhD}Nj4Mq{Vmhui9,U","AOn5i&=[&~jVS4(+Kw3G","~]Rp6{;#ZzBzc17%^,On","e1:crbz`I{jM[1OfCnNL","onmR3n~%.MNw%+%0BVm]","$4H)Xb%J${QRT+SF>g(I","Z2v+']2`Z[R%fp#e>.Sg","`IK9`(Oxy3%xc2P;Sv]:","*E3Khk:C,jT@g<{qYDN}","Hv~mXpSmAq~9MJjWPV<W","s@ype\\'j:cvA;g%mj'Jv","[`oF6of8D7h~[LN.3&Rv","P[_|{t||UHh&1,qI1l^f","6v.T'b(0#+DD2An=|wAj","cya_RESL^V49M(C[}g8~","Yfq#OQF47_/w2)A'=WHR","_w=Wu_}Bi#+;zGi':5<_",")bk:7qE0&wskS]2N]pa'","jf1eCri)qD36X5z/==9B","MxWDSt0PF2wIuW(5o&F#","vOgIKeP\\zM5pk$@p)6Uk","ov5\\co[m2CDp6=Kxv;e0","b\\A2Hi^tgcxUd2#$Zi$X","'*gga$N$R(aSK3wf{/fJ",")$RR23*GqKxVhtly0Y.g","fx>N_glMF0iJUe^c}>rh","SUnzX[#+"])) (a8 (n75 [")a8|^QUJpTB$.sAY3IyN","d{65.5v`/;R=}]LwQq.x",">#BW4}'qx67Vy]1lbu~5","Q7QRC1o|C~;HRw+q8IMh","Hg`<q{vs^}=/mL8G5DF@","',&u2.<a':yAmva/9SIk","yfMZH3Dox=wO`,3tP8e'",":RAeWiez+KM4Yi:UrD8e","H%_vor:F4r0n9JZ|f{;/",")kz>(u*B~5\\TRC?Mvw>R","GFY*mX=,/#,>nK^`m;zg","J^?(1DLbB#p}+RQ}]7Sv","&i#{CLu)ZKS/;y\\~hD8n","GX5G^,xDt|NL13KsrkPF","6z1wKSyZ_y0pfnTUa`gi","iJDxtx*Fvm^2DY+j$|6U","VE`|.CH|F\\FJ/rds*Btl","&2#MM`ybJ7>h%Pk)}QV&","l;`dIe^M'KY*(bk8p<:Q","UYn*_,(;ZnD5`X.1&6?C","ZFRCTSY@S>q}E)?:O3EK","/GYd=;2TeH:uJt[^l$dC","F|2&d4^f|r6<h[w6jFb$","X%0kM{Xpe9fd@.%$Wsm;","Z5jZe9Z]&W*G^:o6ECMT","i'7rj)p<}WicUw:8VCe[","^I@$AT0;nF,2pHw8J)F\\","tv&K|tuA49rr7;d,1tcV","j9zQoE_Hv]UFOKLq1&ve","O*)R3c})aB(R&NgNu79A","6?%}OA,7ASzOgZ4,~.ZP",",}8;Z?Qy3B%"]))))))) (a8 (n75 ["qo12#=8;ZDYeb*=9sS:g","=R+5_bE$^h?@*WDO<'UI","\\aV3?v'oVyqJhg~q*5()","MTp,TXbL6PP1M:PmRV=5","Pd5vL}x*2k~)6T]v>X*/","4(Nh@]%~wVHI2:&7u*X9","f_=J7>}U+`]3vP1vF7Y$",".giP%Ihlh7vffp>(MH/P","rhQx3,`A0&ICy`%)u*r7","Ip.ef8]xxm]tlK;jzL%J","'~#c6*.C01h6;]xtax>@","CLfCUQ3tzcYwdC?Kjf%J","uVl#;aOm4<EU%oCScTc?","1eOvONy%2Q4Oy^si:{w(","L9O_.jB|CH*@]63Y)B44","v^A]n%]18Q12`Z1gB2@)","CBPTGH0^BI[%67{y`+K.","gurRk/ca+*l^G*&%nQ_0","jXAzelKh(b_yv7frps0r","pKofxX?{LZU[KmUjog,^","3BTGkeWkgF%?8t1,%Tv$","&{/UjdanCDN5c*.,YB&W","pH0eS_P:qX{8IRUG6/mo","?4=G#fKt5o5S_'hr?3oD","iJ,^_Re[hG~q0c+Yg~=l","ngb}1DC#'FCv{]CNDxw.","8s.M^AM4bi*T*++.t&NC","G>~kHG^HpPp}SHyhH}I/","]'_?dOl~I\\b)~@oVBp9l","lof<VN|*P6V`5bLQv0xg","e_O_ZNL}j4cALW>fYHt(",">xD/,DaXY>I3QGi8%=tp","zCIZ+$&CX`b[\\Z498Z@9","~qmI,/QBub`hSvfb@@Xf","wA$^&M<<#%J=)gYK=`J;","TOkk'4|;`r*S&mBb|)s4","XSsR3Y`K@gd9ok49x'+G","0xAT4v:YMqq7v0kwG0'L","GO{;I?TUa9A<t,I[|_}{","Z%G?Am2S[jzlJ.?7>%de","UfRgiu`b\\7cy^2;C"]))))))) (a8 (n75 ["$_~sta>fza}3bLD,cUc<","v1#C=ovX@`w|v_UDFkP:","5fi9)(Yo~uGo3Y4YVWZ]","mWH\\B=(a\\]']h)b=^WC(","*/t|6D>8(q8lAw)dJj<c","ufM%5dCI;}V+ck${Fzo3","XDGdSaQ~*H&:cXm.f>s\\","{[dKoKVA]DPO,~;P_;k:","Z89[jR`o_E~ERJ]<|o:o","sF.33K_HxiE`LCbiuGA;","*UCQciD#c1aUpr$7',)G","<%&e6:$QEUMJ{=>lN[ag",")~fyJ.\\GD7R]F`7$E{D3","/}D_IgX9X8smB~%Bejiy","qMdw?@?}||EpI>cbhYQ|","%J^]8eaYPesLr&p6nLs$","W/[p)J/?`c@prPYSGS(f","1}).c9fJ,e#bP+zdz8G.","gLj]afqFC7ZymN#4U$G7","NK[}BGq9M#<K+9c9<5DB",",~_{ebDZl#A*L?H58T3)","H<@iI%ScO)93s;fxfRF<","gSQtdlKiwcD%:m.U>W*R",".mQl_b}KRGKxbE/gorDb","ld(W?[gz_$J5p2TEj=VG","znYm](6z;oqJpu^4[47D","g;,lKa#s|cI~}JiN+Nz1","ZrA+w.tO5`K}9&\\3I`6&","b7Ioc@]^k~7.fh*v]G=J","GJY*N.Z505p=f,Gf7&Wm","v[D>Hy.$+#d9(M6_'((i","*L|a3$O3NwvfsdZ'yh^Z","imBTN7oHVxnok"])))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,am⟩,⟨r16,⟨aT,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨aM,r20⟩,⟨r21,⟨aO,r23⟩⟩⟩,⟨⟨r24,r25⟩,⟨r26,⟨r27,r28⟩⟩⟩⟩,⟨⟨⟨r29,b7⟩,⟨r31,⟨aW,r33⟩⟩⟩,⟨⟨ba,r35⟩,⟨b9,⟨aX,aZ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨aL,r40⟩,⟨r41,a_⟩⟩,⟨⟨r43,r44⟩,⟨aU,⟨aQ,r47⟩⟩⟩⟩,⟨⟨⟨r48,aR⟩,⟨r50,⟨r51,r52⟩⟩⟩,⟨⟨aS,r54⟩,⟨r55,⟨aJ,r57⟩⟩⟩⟩⟩,⟨⟨⟨⟨aN,r59⟩,⟨aV,⟨r61,bf⟩⟩⟩,⟨⟨r63,aP⟩,⟨r65,⟨r66,aY⟩⟩⟩⟩,⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,aK⟩⟩⟩,⟨⟨be,r74⟩,⟨r75,⟨r76,r77⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a9:=tree85 d (fun i=>[Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jz,J0,Jy].getD i Jc) (fun i=>[(uD),(uYL),(uJY),(uR),(uDl),(uQV),(uaE),(s 3 7 25),(uN0),(uQW),((fun t=>jU (t%268435456) (t >>> 28))),(uKg),(uUp),(uA6),(uR8),(s 3 6 20),(uDF),(s 4 6 10),(uAU),(uBv),(s 4 6 15),(uFs),(uR5),(uHd),(uEA),(uAF),(uBk),(s 4 6 14),(uBg),(uCT),(uW),(uBH),(uDb),(s 3 9 27),(uF1),(s 3 10 25),(s 3 11 27),(uKh),(uCQ),(uIB),(uCb),(uCX),(uHR),(uDk),(uAm),(uDm),(uL5),(uIW),(uJf),(uIV),(uAB),(uAA),(uQB),(uL8),(uEf),(uBV),(uL7),(s 3 9 28),(uBI),(uSd),(uBr),(s 3 10 29),(uAG),(uNe),(uDr),(uEs),(uMe),(uDn),(uAx)].getD i (uD)) (uD) 7 5 7
theorem qRz {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:J4C x21 x20 x28)
 (r1:x_z x21 x20 x28)
 (r2:x92 x20 x10)
 (r3:0<=x22)
 (r4:xK9 x22 x28 x10 x8)
 (r5:bZx x22 x28 x10 x8)
 (r6:xce x22 x12)
 (r7:x92 x22 x12)
 (r8:J5d x16 x23)
 (r9:J5d x17 x24)
 (r10:J5n x17 x24)
 (r11:0<=x25)
 (r12:xK9 x25 x28 x10 x18)
 (r13:bZx x25 x28 x10 x18)
 (r14:xce x25 x13)
 (am:x92 x25 x13)
 (r16:J5w x3 x4 x14)
 (aT:xb9 x17 x15)
 (r18:xcH x8 x11)
 (aM:xb9 x8 x11)
 (r20:0<=x8)
 (r21:0<=x18)
 (aO:J4n x8 x18 x26 x29)
 (r23:xcJ x28 x26 x16)
 (r24:x9j x28 x26 x16)
 (r25:0<=x20)
 (r26:x92 x20 x28)
 (r27:x85 x19 x21)
 (r28:0<=x29)
 (r29:0<=x0)
 (b7:0<=1+(-1)*x0)
 (r31:0<=x31)
 (aW:xvq x26 x9 x0)
 (r33:xK7 x26 x9 x0)
 (ba:xcJ x2 x9 x17)
 (r35:x9j x2 x9 x17)
 (b9:J5G x28 x20 x10 x8 x3)
 (aX:xvw x26 x16 x8 x3 x12 x2)
 (aZ:0<=x17)
 (aL:x9g x29 x23)
 (r40:x9g x0 x24)
 (r41:x85 x0 x24)
 (a_:J8Q x16 x20 x8 x2)
 (r43:x_v x6 x26 x16 x19 x8 x3)
 (r44:x_u x6 x26 x16 x19 x8 x3)
 (aU:xKI x5 x26 x16 x4 x8 x3)
 (aQ:x_y x5 x26 x16 x4 x8 x3)
 (r47:xKF x7 x26 x16 x30 x8 x3)
 (r48:xgy x5 x7 x6)
 (aR:xgy x6 x5 x7)
 (r50:J8L x16 x3 x13 x1)
 (r51:J6k x3 x4 x14)
 (r52:J7b x1 x9 x16 x31 x17 x30)
 (aS:x_s x15 x27)
 (r54:JdM x8 x18 x26 x30 x16)
 (r55:JbK x19 x9 x11 x1 x27)
 (aJ:bZV x15)
 (r57:J53 x13)
 (aN:bZV x11)
 (r59:JeX x11 x18 x26 x9)
 (aV:J4Q x22 x12)
 (r61:(0<= -2+x8+(-2)*x11+(-1)*x9+(-1)*x30\/0<=1+(-1)*x8+2*x11+x9+x30))
 (bf:(0<= -1+(-1)*x20+x13+2*x8+(-1)*x11+x19+x9+x6+3*x3+(-3)*x14+x27+x1\/0<=x20+(-1)*x13+(-2)*x8+x11+(-1)*x19+(-1)*x9+(-1)*x6+(-3)*x3+3*x14+(-1)*x27+(-1)*x1))
 (r63:(0<=x27+x9+x11+x1\/0<= -1+(-1)*x27+(-1)*x9+(-1)*x11+(-1)*x1))
 (aP:bZV x9)
 (r65:(0<= -1+x19+(-1)*x9+x6+(-1)*x16+x8+2*x3\/0<=(-1)*x19+x9+(-1)*x6+x16+(-1)*x8+(-2)*x3))
 (r66:JdB x9 x16 x31)
 (aY:(0<=1+x9+(-1)*x13+x27+x11+x14\/0<= -2+(-1)*x9+x13+(-1)*x27+(-1)*x11+(-1)*x14))
 (r68:J9N x13 x9 x30)
 (r69:(0<=(-1)*x28+x9+x27+x16+x31\/0<= -1+x28+(-1)*x9+(-1)*x27+(-1)*x16+(-1)*x31))
 (r70:(0<= -1+x26+(-1)*x9+x16+(-2)*x14\/0<=(-1)*x26+x9+(-1)*x16+2*x14))
 (r71:(0<=(-1)*x22+(-1)*x28+x20+x9+(-1)*x2+x17+x3\/0<= -1+x22+x28+(-1)*x20+(-1)*x9+x2+(-1)*x17+(-1)*x3))
 (aK:bZa x12)
 (be:JfC x8 x17 x3 x6)
 (r74:JeS x26 x9 x30)
 (r75:(0<=1+(-1)*x21+2*x20+(-1)*x28+(-1)*x14+x9+x27\/0<= -2+x21+(-2)*x20+x28+x14+(-1)*x9+(-1)*x27))
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAO (l (q (a yDv jVu))) (l V2J) Joc Jhs (l (q V2K)) (l (o Ji7 (q V2L))) yEH (l yOZ) (l yDA) V2M (l yDB) Jhp (l (q V2N)) (l (o JhN V2O)) yz6 yFr (l yP0) (l yP1) Jou JkS Jgw Jh3 (l V2P) (l (q (a yCj Jgj))) (l (q (a yCl Jgc))) Jhn (l (q (a jVl Jhg))) JQl JiE JgS Jh6 Jip JPZ ywO JZf JZg (l V2Q) (l (q (a V2S (v 2)))) Jhc (l (q JPP)) yDC yDD (l yDE) (l (q (a V2T Jgv))) (l (q (a V2U JgA))) (l (q (a V2V Jgt))) (l (q (a V2W Jgd))) (l (q (a V2X (v 3)))) JlD JlZ (l (q yP2)) (l yP3) (l V2Y) (l (q (a Jg5 jVX))) (l V2Z) (l (q (a yP4 JRB))) Jkl JSd JhY (l (o (q V30) (q V31))) (l V0g) (l (o (q (a (a (a JnZ xhL) jVC) jVy)) (q (a (a yAZ (v 9)) jVa)))) (l (o (q (a (a (a (a (a (a (a (a (a (a Jn5 jVL) xcf) jVJ) jVh) (v 9)) (v 6)) Jja) JoB) jVX) (v 1))) (q (a (a (a (a (a (a (a (a (a (a jVS jVk) xKD) jVG) jVi) jVC) jVQ) Jj9) JnS) jVm) jVe)))) (l (o (q (a (a (a jVX (v 9)) jVG) (v 1))) (q (a (a (a Joz jVC) jVJ) jVe)))) JkN (l (o (q (a (a (a (a (a JjY jVC) (v 6)) jVr) (v 8)) Jgt)) (q (a (a (a (a (a jVi (v 9)) jVQ) jVc) jVA) Jgd)))) (l (o (q (a yDF jVt)) (q (a (a JlA jVr) jV1)))) (l (o (q (a (a (a (a Jru jVk) jVX) jVG) jVK)) (q (a (a (a (a yFk jVL) jVm) jVJ) jVq)))) (l (o (q (a (a Jls jVC) jVy)) (q (a (a jVL (v 9)) jVa)))) (l (o (q (a (a (a yLZ jVX) jVc) jVt)) (q (a (a (a (a JoL jVC) jVm) jVr) jV1)))) (l (o (q (a (a (a Jrm jVC) jVc) Jge)) (q (a (a yDi jVr) Jg9)))) (l (o (q (a (a (a (a (a (a jVb jVz) jVS) (v 9)) jVH) jVT) (v 3))) (q (a (a (a (a (a (a Jll jVu) jVl) jVC) (v 2)) jVg) jVP)))) Ji1 (l (o (q (a (a yDI jVP) jVQ)) (q (a (a (a JhB jVT) (v 3)) (v 6))))) (l (o (q (a yDi jVy)) (q (a (a Jrm jVC) jVa)))) (l (o (q (a (a (a (a (a JsN JgW) jVz) jVq) (v 9)) jVX)) (q (a (a (a (a (a yJg JgF) jVu) jVK) jVC) jVm)))))
  (d 56 (uD 0x145a31) (d 52 (d 10 (d 9 Jc (d 57 (a9 (n75 ["9RbALI,q5IQ[{eziItHd","IT[k[Jx]SBg'Ax_+Qzt9",">5S,/r|'$gwC6ka<qSPI","sA_0b@;+7v*}p(e2;Ngf","@t`O5]}JHgQ%w7,Be>5y","paWZ&I74M|9enMd;XznP","E\\~*zE6__`<3L$;QiMzZ","MiP,0LtAJmw)d43nVUnM","C@T`WjarFmBzF(khk/&E","{'fv|Z'.XBF67F=g`&U`","1Dj'U%A)W&$j]EzH}v=5","+MCqW9H?,Ah{fB.:]k94",",dHTzDp3NVW(i3\\LvhZa","d(`<HuS.UZ/X]784EtAY","=qlR{6e.J|]k.H)9O39L","45BmgaHA6#rXzu3OQO@h","A[CRo63hR(l{_5l9R%_T","]tVD&jwdHLQxd{4:02:_","4n(~%;;&\\B{U:W.;:TMU","$}F\\g=e`I|H[$W|u@Ckn","(%mF|RDcZbYc6x\\'Q|*h","m"])) (a9 (n75 ["vo?$(Zjk82LLj;z:^d%z","WVl,Ok{7ZNeR'aNRkCns","Lk#Y})kA\\;JWwL27:;h^","m/{=~V4{4;bhhtkaOT[r","1n*We&a,/v3z\\Yu6M.Ik","0Z^}VU>VyMk]os_=`:|8","/oUJSgHL,EXLat:,RZAi","*KmgU:Q3zU'%lx2PE5b)","3l0>DodJYBg/8Dk5bYUx","Jv5~IzriEp=_[AgS\\g=s","wh%PV=z5HJ[+KyYhzYXp","}*dEaZTjF4LU4k%;|kfk","K14F.DCyHo|r:[E_+&y^","Hy*Bk^^f?9Te/57%+ri?","9:LIW#~*M^1=9$@fsM+e","Iz&F7O5.j<573)xXi,>d","Oar7N6H"])))) (a9 (n75 ["&F|Nu3Hx6Bkc}R[ew+N8","ToEZ:63UL5+0nMFQu[/|","k(M$l>EA~<@[{LP(]Jl)","}[eG=O_UD*5,nZMvxOpW","BfDa+4:<awuW]&k#?};=","Oq7d`7)@M`b'qnGo6V"]))) (d 60 Jf (d 5 (a9 (n75 ["[a<_/54`+A_cd86^+wd/","b\\_:.)>|s.].YHuB`+Z0","+*\\hd\\Rw<*El[id))}5Q","FUNx0iQ<>RpQoCLB$Z7W","}?l<1+@gxiiTkh{1]l<|","e|kLMLD8%xeEcs9>]B(C","12m&.BJ@.vC]s0{?o*tO","VS?9&LasQFDp|{jSpPoX","UH<a~b5e<>}9bqbv5l(j",">K\\IL/P\\Qo<y::~)o:**","b(2yWz&MjOsb$nE`UV,j","4a<pwx{2AhlN*^#2L7+@","U{ZaIhv\\.Qxd8V+u#H;]","3,2fy2_~A3KI$Lss~(U+","Bi~(zqGti\\wKK6?aY{u5","F<Z>rc=|6L~]k@a$e*nk","IC[3n<B).e94K6bji+L'","@a@HG`'w%p2]<O_02sOQ","[$2$jJ@+3Ye+#iH1HdZ%","opb51C1+hw@iiE2HlC/d","c[IwfB>n)%NBaRZBFzK&","@DFezEU<DqBwtug0jlpu","YKz^B4R6,j&X)1OJgqDb",">sIl2GwK{vjG^wYP>zmx","9(0jy\\]I%ps*N]5X4d:p","uH2a/|bR=6>8+eiYa$C0","2=]Ds4yFeROJ4X*y^Osm","XbWH15H.@'3k0`;59Z:Z","waSwpA:4ndg]F4|>$nN`","Y`/9__<#rRTH`[oX%[W2","]16\\5{e.\\TAdNKyBvSwm","^Shiu4|DiZf*SiRmG:d.","i/AqeN?x?gUY5;{b693~","jGAu]J1:%)/P[u6r=JU<","=`NOgd]sBKT8ySBI\\}6*","D1w26i{XsC,=N?|1#s~F","..E|CVJV'kv/*oB^YqgM","WcWiIEvE*+Ml:2[a/MkA",".ej(WT^e;RSKow:1jn46","yF#Dc3(0cG~2?tGk*Bnw","W,@%Wv46OXwodsQ%OUPE","`c4}y)I.p]ksQlpCuAw3"])) (d 58 Je (d 59 (uAB 0x8058424125206133) (d 10 (a9 (n75 ["(zFz46h&8/'TgThnkxw;","yFVwsMJWk[s3,#`8>l`5","DEalA0UBT~A=K`XtEwBD","6\\c9u.IpD?0nhFAMq&1u","xO6gL8rUfU$E,sH&,;te","P|}gA/WJo5EUM&ce8eu2","HxKA#8`A$kqUv^`i2=YX","%W}~B|$,`i%X68AKo30d","*)<D8P&kW?[0Vlg5NvsL","o7b6%$v*:9qjK=9:q6X=","8]A8{gV7k[||{<?:|wm/","E2jljTk{^EA&(AqRIT[h","{'ApbaJ7x8ehO+V[Ycgr","p+bwURrHvSQ)+9Gf^|1v","n+VepY8M@zU*6e_D7%+S","&V'MPpj:y(0T^v>VjxrW","#P~$^$EnJ/\\rLQKHG#Rf","vgtJw=I$&&*M44~m3(]|",":tde4kxUh1`6~atA1$_W","_}'}{#DfUH&0JVaF]yYM","l`x)KFmL,UyqvR%qlDa^","_cCan;MQrTFV+;?G]0z,","q)Z,QO{FIVB2I'y|.AHv","uI6=nC?KZZ@).}#%}`A^","[3G+e#DCX0p6]r}B<C0[","P7m3^l\\a=R?1M:U_]rdx","JvqSbwu;_vIomT:qcvM~","aRsEw}puh:%UJ,f<ZuK~","KY}M)JG/,H\\*`1mH[c\\f","Wp;\\KSk[cL41[EN89V,_","V#'6m)M0XAExvr/t]Nc.","N&R<Fj`r7d@Hi)xt6k}>",":b+B+H5M4`qX^p\\m[ds;","ey.e/[KFhI+Ens4CWHgO","Bod<lU..i_'3m3'TG]+p","Q:wB4dz8,<ZVZwKh4HZ/","6vanTiIN}F"])) (a9 (n75 ["CpmkWtkmP9FLy2Qy_Gt","}y6n|yHr(,V+a}_eBT$","(t+_:/?+I{'D%SO5f|5","R4JxArM?j,6T|*j2pE4","^#J^uP'aP\\(K,hmb/+6","7v0MGO^U.Vd<rqccwA0","g3GR<=O43i&A28)ai:Z","J+BzEca4h+^Wl:socf_","2j^3)=rt'K+<E;U,6Nw","i1QtoUif%/,xo5^3Q;o","H4DHVY_`)XY,Wbx[yZH","lwk]5Vz.]7kC\\Nn28PB","u('~zPO2q3X>~@4MC]%",")dru}+{I|eTZJ#2duBo","l.o,Y/SN8Q.&^AjRtpA","~Ux=&hCZupbO/_B5;"])))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,am⟩,⟨r16,⟨aT,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨aM,r20⟩,⟨r21,aO⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨b7,⟨r31,aW⟩⟩⟩,⟨⟨r33,ba⟩,⟨r35,⟨b9,aX⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨aZ,aL⟩,⟨r40,r41⟩⟩,⟨⟨a_,r43⟩,⟨r44,⟨aU,aQ⟩⟩⟩⟩,⟨⟨⟨r47,r48⟩,⟨aR,⟨r50,r51⟩⟩⟩,⟨⟨r52,aS⟩,⟨r54,⟨r55,aJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,aN⟩,⟨r59,aV⟩⟩,⟨⟨r61,bf⟩,⟨r63,⟨aP,r65⟩⟩⟩⟩,⟨⟨⟨r66,aY⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,aK⟩,⟨be,⟨r74,r75⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a7:=tree85 d (fun i=>[J1,J2,J3,J4,J5,J6,J7,J9,JAA,JAB,J8,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAM,JAL,JAN].getD i J1) (fun i=>[(uD),(uYL),(uJY),(uDr),(uAC),(uQs),((fun t=>jU (t%268435456) (t >>> 28))),(uKy),(uAc),(uBO),(s 3 8 24),(uCB),(uDl),(uDb),(uBk),(uDn),(uCT),(uA),(uIZ),(uGt),(uCP),(uCx),(uEs),(uDK),(uDQ),(uEJ),(uGW),(s 4 6 19),(uOr),(uHu),(s 3 7 26),(uPv),(s 3 10 24),(uKs),(uF1),(uL5),(uEO),(uDL),(uBW),(uR),(uBg),(uEv),(uDa),(uA6),(uR7),(uAx),(uOs),(uIt),(uC9),(uHd),(uJ6),(uLB),(uJv),(s 3 10 29),(uUh),(uVE),(uNl),(uLd),(uPj),(uIU),(uL8),(uC8),(uIi),(uDs),(uER),(uUy),(uK0),(uKz),(uHg),(uAt),(uSY),(uG7),(uJz),(uH1),(uOY),(uYe),(s 3 9 27),(uI),(uCQ),(uVj),(s 3 9 31),(uV0),(uAm),(s 3 6 18),(uHp),(uKg),(uBV),(uNo),(uHe),(uGX),(uBI),(uE2),(uaF),(uVF),(uGx),(ua6),(uBm),(uLe),(uHl),(uIV),(uP7),(uKo),(uCA)].getD i (uD)) (uD) 7 5 7
theorem qRA {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0<=x21)
 (r1:x_z x21 x20 x28)
 (r2:xce x20 x10)
 (r3:x92 x20 x10)
 (r4:0<=x22)
 (r5:xK9 x22 x28 x10 x8)
 (r6:bZx x22 x28 x10 x8)
 (r7:xce x22 x12)
 (r8:x92 x22 x12)
 (r9:J5d x16 x23)
 (r10:J5d x17 x24)
 (r11:J5n x17 x24)
 (r12:0<=x25)
 (r13:xK9 x25 x28 x10 x18)
 (r14:bZx x25 x28 x10 x18)
 (am:xce x25 x13)
 (r16:x92 x25 x13)
 (aU:J5w x3 x4 x14)
 (r18:xb9 x17 x15)
 (aN:xcH x8 x11)
 (r20:xb9 x8 x11)
 (r21:0<=x8)
 (aP:0<=x18)
 (r23:J4n x8 x18 x26 x29)
 (r24:xcJ x28 x26 x16)
 (r25:x9j x28 x26 x16)
 (r26:0<=x20)
 (r27:x92 x20 x28)
 (r28:x85 x19 x21)
 (r29:0<=x29)
 (b9:0<=x0)
 (r31:0<=1+(-1)*x0)
 (aX:0<=x31)
 (r33:xvq x26 x9 x0)
 (be:xK7 x26 x9 x0)
 (r35:xcJ x2 x9 x17)
 (ba:x9j x2 x9 x17)
 (aY:J5G x28 x20 x10 x8 x3)
 (a_:xvw x26 x16 x8 x3 x12 x2)
 (aM:0<=x17)
 (r40:x9g x29 x23)
 (r41:x9g x0 x24)
 (b7:x85 x0 x24)
 (r43:J8Q x16 x20 x8 x2)
 (r44:x_v x6 x26 x16 x19 x8 x3)
 (aV:x_u x6 x26 x16 x19 x8 x3)
 (aR:xKI x5 x26 x16 x4 x8 x3)
 (r47:x_y x5 x26 x16 x4 x8 x3)
 (r48:xKF x7 x26 x16 x30 x8 x3)
 (aS:xgy x5 x7 x6)
 (r50:xgy x6 x5 x7)
 (r51:J8L x16 x3 x13 x1)
 (r52:J6k x3 x4 x14)
 (aT:J7b x1 x9 x16 x31 x17 x30)
 (r54:x_s x15 x27)
 (r55:JdM x8 x18 x26 x30 x16)
 (aJ:JbK x19 x9 x11 x1 x27)
 (r57:bZV x15)
 (aO:J53 x13)
 (r59:bZV x11)
 (aW:(0<= -2+(-1)*x22+x12+x13+(-1)*x11\/0<=1+x22+(-1)*x12+(-1)*x13+x11))
 (r61:(0<= -1+(-1)*x10+x28+(-1)*x8+(-1)*x17+(-1)*x18+x26+(-1)*x2+x27+x1\/0<=x10+(-1)*x28+x8+x17+x18+(-1)*x26+x2+(-1)*x27+(-1)*x1))
 (bj:JeX x11 x18 x26 x9)
 (r63:(0<= -1+x20+(-1)*x10+(-1)*x22+x13+(-1)*x26+(-1)*x16+x18+x3+(-1)*x30\/0<=(-1)*x20+x10+x22+(-1)*x13+x26+x16+(-1)*x18+(-1)*x3+x30))
 (aQ:J53 x12)
 (r65:(0<=(-1)*x17+x8+x19+3*x3+x6+(-3)*x14\/0<= -1+x17+(-1)*x8+(-1)*x19+(-3)*x3+(-1)*x6+3*x14))
 (r66:bZV x9)
 (aZ:J5W x16 x9)
 (r68:(0<=(-1)*x10+x27+x9+x11+x1+x3\/0<= -1+x10+(-1)*x27+(-1)*x9+(-1)*x11+(-1)*x1+(-1)*x3))
 (r69:J4Q x25 x13)
 (r70:bZV x30)
 (r71:(0<= -1+x12+(-1)*x16+x15+x27+x11+x1+(-1)*x30+x10+(-1)*x2\/0<=(-1)*x12+x16+(-1)*x15+(-1)*x27+(-1)*x11+(-1)*x1+x30+(-1)*x10+x2))
 (aK:J7i x17 x27)
 (bf:(0<= -1+x22+x12+x17+2*x8+x11+(-1)*x28+(-1)*x26+x3+(-1)*x13+(-2)*x30+x10\/0<=(-1)*x22+(-1)*x12+(-1)*x17+(-2)*x8+(-1)*x11+x28+x26+(-1)*x3+x13+2*x30+(-1)*x10))
 (r74:(0<=x12+x25+(-1)*x13+x8+(-1)*x26+(-2)*x16+x9+2*x3+x6+x27+x11+x1+x14\/0<= -1+(-1)*x12+(-1)*x25+x13+(-1)*x8+x26+2*x16+(-1)*x9+(-2)*x3+(-1)*x6+(-1)*x27+(-1)*x11+(-1)*x1+(-1)*x14))
 (r75:(0<= -1+x8+(-2)*x11+(-1)*x18+(-1)*x30\/0<=(-1)*x8+2*x11+x18+x30))
 (r76:(0<=2+x10+x8+x18+(-1)*x26+(-1)*x28+x16+3*x9+3*x17+(-1)*x1+(-3)*x14\/0<= -3+(-1)*x10+(-1)*x8+(-1)*x18+x26+x28+(-1)*x16+(-3)*x9+(-3)*x17+x1+3*x14))
 (r77:(0<=1+(-1)*x20+(-3)*x10+(-1)*x22+3*x28+x8+3*x3+2*x14+(-2)*x26+(-4)*x16+x19+x9+(-3)*x17+x6+x5+2*x1+3*x27+(-1)*x30\/0<= -2+x20+3*x10+x22+(-3)*x28+(-1)*x8+(-3)*x3+(-2)*x14+2*x26+4*x16+(-1)*x19+(-1)*x9+3*x17+(-1)*x6+(-1)*x5+(-2)*x1+(-3)*x27+x30))
 (r78:(0<=1+(-1)*x22+x28+(-1)*x10+(-1)*x8+2*x9+(-1)*x14+x27\/0<= -2+x22+(-1)*x28+x10+x8+(-2)*x9+x14+(-1)*x27))
 (aL:J7i x10 x17)
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAS Jia (l V2J) JRG Joc Jhs (l (q V2K)) (l (o Ji7 (q V2L))) yEH (l yOZ) (l yDA) V2M (l yDB) Jhp (l (q V2N)) (l (o JhN V2O)) yz6 yFr (l yP0) (l yP1) Jou JkS Jgw Jh3 (l V2P) (l (q (a yCj Jgj))) (l (q (a yCl Jgc))) Jhn (l (q (a jVl Jhg))) JQl JiE JgS Jh6 Jip JPZ ywO JZf JZg (l V2Q) (l (q (a V2S (v 2)))) Jhc (l (q JPP)) yDC yDD (l yDE) (l (q (a V2T Jgv))) (l (q (a V2U JgA))) (l (q (a V2V Jgt))) (l (q (a V2W Jgd))) (l (q (a V2X (v 3)))) JlD JlZ (l (q yP2)) (l yP3) (l V2Y) (l (q (a Jg5 jVX))) (l V2Z) (l (q (a yP4 JRB))) Jkl JSd JhY (l (o (q (a (a (a (a JfZ jVb) jVI) jVL) jVJ)) (q (a (a (a Jl4 jVN) jVk) jVG)))) (l (o (q (a (a (a (a (a (a (a (a Jnu jVu) jVA) jVg) jVn) jVV) jVH) jVX) (v 1))) (q (a (a (a (a (a (a (a (a jVB jVz) (v 8)) jVT) jVZ) jVs) (v 2)) jVm) jVe)))) (l (o (q V30) (q V31))) (l (o (q (a (a (a (a (a (a (a yCX jVb) jVL) jVs) jVr) jVZ) (v 3)) jVy)) (q (a (a (a (a (a (a (a yCY jVO) jVk) jVV) jVc) jVn) jVP) jVa)))) JRX (l (o (q (a (a (a (a (a jVg (v 8)) jVh) Jja) (v 6)) JoB)) (q (a (a (a (a (a Jo3 jVA) jVi) Jj9) jVQ) JnS)))) JkN yLH (l (o (q (a (a (a (a (a jVD jVX) (v 9)) jVG) (v 1)) (v 3))) (q (a (a (a (a (a JkX jVm) jVC) jVJ) jVe) jVP)))) (l yFs) (l yOC) (l (o (q (a (a (a (a (a (a (a (a Jn6 jVr) jVM) jVX) jVG) (v 1)) jVy) jVB) jVH)) (q (a (a (a (a (a (a (a (a jVN jVc) jVo) jVm) jVJ) jVe) jVa) jVD) (v 2))))) (l (o (q (a jVg jVX)) (q (a Jo3 jVm)))) (l (o (q (a (a (a (a (a (a (a (a (a (a Jll jVI) jVT) xcf) jVG) jVz) jVs) (v 3)) jVk) JhW) jVB)) (q (a (a (a (a (a (a (a (a (a (a jVb jVN) jVg) xKD) jVJ) jVu) jVV) jVP) jVL) Jhb) jVD)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVI jVv) jVk) (v 8)) jVs) Jgj) (v 9)) Jgt) (v 6)) jVX) jVG) (v 1)) jVK)) (q (a (a (a (a (a (a (a (a (a (a (a (a Jl0 jV9) jVL) jVA) jVV) Jgc) jVC) Jgd) jVQ) jVm) jVJ) jVe) jVq)))) (l (o (q (a (a (a JhB xhL) jVn) jVy)) (q (a (a (a jVA xnV) jVZ) jVa)))) (l (o (q (a (a (a (a (a (a (a (a (a yFt (v 8)) jVZ) jVs) jVz) jVc) JnB) JlC) jVe) JoB)) (q (a (a (a (a (a (a (a (a (a yEk jVA) jVn) jVV) jVu) jVr) Jkc) JlB) (v 1)) JnS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JoJ JSc) jVb) yNb) (v 8)) Jja) Jg9) Jho) Jhu) jVh) (v 9)) JlB) (v 6)) (v 5)) Jh5) yEy) jVy)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JYV Jrq) jVO) Jrs) jVA) Jj9) Jge) Jhd) Jhf) jVi) jVC) JlC) jVQ) jVE) Jhl) JRB) jVa)))) (l (o (q (a (a (a (a (a (a JoH jVu) jVD) jVA) jV6) jVq) jVX)) (q (a (a (a (a (a (a Jrd jVz) jVB) (v 8)) xKA) jVK) jVm)))) (l (o (q (a jVD jVT)) (q (a JkX jVg)))))
  (d 57 (uD 0x145a32) (d 53 (d 11 (a7 (n75 [")/X\\)@bSzj$A<Fgd(j1O","^(YS>aa$5uY27b&{Pb&b","7c0=p7~>xs@ZNeW31R#t","*f#/+F]*HOI+t'J67T$i","fo.?\\EmTQTvjoW6cTxkm","<}*FPE*}O#j%A<Gm7W@k","PBSZ9Ra+<?rW06UJ3[^E","Lt$U/2y',(MY^OC~7]@z","qZy<(M.NI(I%5#I|d}K>","l'/rNV87H3$hFd3a]>eh","bYh3+8N|j\\7#^P@2&[W4","uReGr+P;LJA1hEhqLflM","wTF3RU?\\='~#:{/}7ywz","p,\\\\)U<w\\Y|<Qoatcx6L","JB]Qq7Bn*SamD;uujPk\\","?})m*Rbnh2DCY%^froNf","EeM(Z^L;v9?|JIIxiA1G","w*+v\\f*IQw2=rzw.|uQ<","Y@'G?Qp_6QzC0Q)b`;vJ","/[|X0?PU{'VAPG\\'XAh4","#q90P0x;a8UE&d7H/<PK","lMla.tl\\}ARn6c=#P]*=","iP7rB.8OFZSsC(e_2`v6","/ko9z(Qe.7\\I7pJC.,u7","km59{b6IUpHNmkAf3=(M","v>U;]YfR<BgI%E<~<:w|","o:A0*lZE9Z(&<xpzg]uV","',\\9tOt=4Z?qVN{Kt}\\n","G=X~/#u<rJXB,p(d+%kX","7zbzMEb39$pyt$*YoO~$","U@'zbtn|m"])) (a7 (n75 ["}A8RT#$^;((iB6&ATE:","/@26dD:^7a\\&PwUiNg~","POFooIVw.y%EeX9Y+d5","9M1*T]TVwP4aM{D}:&,","]^\\P0G[_P?r`2UL.ef$",")7b2zUxe)BC>a5"]))) (d 67 (uAc 0x24082419008099) (d 59 J3 (d 63 (d 55 (a7 (n75 ["?$9;J}7,cz}6Uh[uvN{`","sKC(qb{f@NNjr&jS0,&/","u#wwS):\\?BtQnt/:lsH/","#YCZ_Ms}C\\*D?mj>Y8%Q","p`(FIxRPZ(E]S=0HPza|","8e??jlKNmIv[8WVB_Ma&","}|NAJAVSS4}m.E3xEtcz","l`)xtfUuO9xd;P&.;;B5","t6hJp`0m<'(wo;IQ2wOK","s9kO^eJ}A4;oW|Yh<G^`","9+wbt1o$;0]xt{+kYuvS","<YVb}G+'jZn2LF'YCb3_",";,duFx7hS7{cjnX{W'M,","3oK%A&W~CchvD~)7E8</",".)Kw<TLkJD&Fan]kRwgN","$VIGeYK_(2B8&+TPsfQ$","ty79T`YWWEq[^|W_)6%3","#.Q9R2\\@7xtKM6'law`A","si}g@2w}e']bc3NEuI4A","~sd/zsNh=D]&?@IOi}/;","KTDext/DjUE~0op'Boo8","RwL@jv^>+?jHLaeFEtl5","%pQNPB$nUORLc1fz7|aw","`i*j`s@<YXP=]}Tj){LN","mtlW{DwbZ=lFCR}GOX57","'aZ{4A1c6}:oHwE81}&S","t(fLo;qT^36/A^I3}B'=","T1^OtR'~/wzDMTrA72\\s","R~3d2*cx:F8+|H)&9l|[","qQld~FLC=3pKv3#p%P^o","_WNAq&~j8o6[b7's1~]'","p*$~$$7g.|{EvVXN5)?R","LCn&&iDA]YsF(6"])) (a7 (n75 ["$I]]+iI;B?Z\\I5)=@mm1","iak^+rNZb<5>|Q7JEuH8",";}75bPxX9b3~Z~qBkq9T","l@npX*^_X[G;lD9q\\>0p","`r1,bVgF\\YH'JRKkgvh@","MU=eKlf)vqg_ggn^I:}4","jh:>gyLS>dKP;C4ri0XT",":JXsomYW@P#t@jBV,8\\g","VJOM<T\\AuKrV/~)\\*o1E","[aKk#XDrjsJM9>tpv:pF","S:'8RN{uP7=/"]))) (d 58 (d 14 J2 (d 9 (d 6 (d 1 (uDL 0x19e8788c4288475fd12460870c6024c9868bad21) (uBW 0x3938e47294633d7f27d73452017684ed268c469afba869)) (jU 3183243 0x2e64121f009bc200f)) (d 62 (uR 0x825225424720612a29) (d 55 (d 61 (a7 (n75 ["%3,Z'y|fbME}OR~:*7%|","DBhyRq[2qkmAAh/+PP7X","Ggx^ruMwS#G|R4;7(A`;","8i3qBx;Sx^aXK6jw.y3S",">MV<_m0,<**}g<f$wN56","_Mx6]1i|b.e`'m,dztXL","70u7aIMU4Q1skBS,?t<i","Co0=cra1*?/NLj0B'gA[","f8hZMrT0:YN\\s^@t>[,)","u>V%TXx3Q[(*T+6hSKfw",",3$)|0@E%*nC7X<Z],A2","{5*v:>cLhG(=c\\W2Aoc?","F$<6b@}\\44J9Y~4WVc|e","O;b.X[Ts;%z)Juw`NkyO","Rhvxf0#3)hd?kZqQd&d5","DO4dH<1}XJ'.m88VLsbO","6<o5|Wp}u9[zNn*o$CCk","t5<^U*cG.BnZA8&7.zj)","f(fePS2)}swCdWw`{4?K","n5AnUqVf)%%oN)%vd^Dy",">RQR'[;s*mt}_f>5~:FQ","SKVAa^$HKA\\1Vt{D)W{#","mfGAfkAH9c~Qy>}:2tq5","u^Yc.~;~%V6nby\\n{&8J","iqO|A#DxiTYZE<Y^PHFK","Ah7ZdRCY:(b?GNZsQ~`w","rN]iqVihCJ>|k#^gQv8U","ql/{28BWMw2WLFYhh3Z6","RrtN86^M5);eR68_>_iZ","0=FQJA?([bX:p`'=VXs5","3JanUfc{n`Ia>&r^.Emj","8Sq*Iftn5p)Tpy,mtzk~","&jj(,*V2|U=|G6afPg78","N`tMF'PqQx?%B?~V|)m~","ay8wuZjR.u*oMil2zQ)c","=^@8_N}Nb}Kh6,=W1'st","OB@C@<HL.Iv89d#Xd6G=","Y|wzZP;XFj|>nNC+UE=<","w.;PO_X37^dl+o~jlZ9$","'j;O#63xcLR(jyW_=I)'","fJZF1kA]J<g^`SE?k{'u","R:MI5T4xb}F'&/[(S)c_","syOXtxQ/ygYkao6+XpOK","8Id=lE9r[IaB4bp\\x#N,","w>yQLYrbcD[1v\\+g67Mq",":I=&v%%a7G.nIh=5E:9:","p$hQYW@i>'rG{OL_wvc"])) (d 1 (d 11 JAF (uHd 0x9839302121ebaa997179b8aa71)) (d 6 (a7 (n75 ["9F?t,8R<yOu$(<Q7hL^%","Y8<,n5>Ns2pTa{9n=)fa","m#.jpA9$/.:SA,6lTdcc","\\u`=Y)b~h:&=Tl~|L}^j","?Q5nW[dZXpbq\\4najb<[","v)Jm=m36[X7wZz8&AVW`","5pp$iR*pLXBB@<f'X]5W","Br7,xU+TSm8k>pLU@21f","r{>xLaA9[K,fgn4mpSW.","wvnUtbiaqiPVA\\w<,B?;","^]W:7@Qq2$%w~sb?ZFwb","J[ij(_?r(92(^dR5|4b%","CndCA.P)/<)&hvkI]?/]","jZ_c:n??^0<<;~a%~Zhw","lWwehWO_9cL(@5PYTK:$","px'wE&p48C9c9ZijO^*A","V/{E&qz;PUw'o.2Nm~?T","a,X.I_w?M#)W$sZ[lz%I","pVcLll6nu%C'_u|dGSY$","hi[g(KX[:y#^kJJL#4]E","VnII/rR41;xjUO}yS`uD","o6G\\)f3?M'd()Br`dDo?","'?tjlH\\/AF2iESaP"])) (a7 (n75 ["p6F=Bxg8}/xS>1#u2frE","p;vhc+zI*~@,.7:ke;b2","vT7Ii=_mt5'=t2Q.^%0H","]^gDPl\\uo^=,d43O~l{j","wZ[ABK]'gO)a6/UBhoWo","A68Hq;FW).0dRe..[gFM","//.@{svtt2{R46>]qk^b","/r?h#vu2x/0CmK24_|NY","L[YkDyC>c/uedP9J8MLT","{M1bcb~/,Rz?i/&>2'<\\","kCs~@H[m3S7(f?[/)]z?","_<dE5StGj4j'hs:H`vak","5)v^>40EW^;:J0WYD'I_","B<kX;%4L.WL>D)l\\3J%7",">g2(|2vZ[g)'4jL;G)[b","#VS{k0eisJg[{l:.f=_w","#dZ4&ZDC1,?oDe7i3P\\g","^druA}:T{i8gLz%Z;*WR","~?}IjY)K`iU,]%oTr,B%","J38pXu;S4R0{R8:;CeeX","BI6<'}miw<&t#>WO`'vG","`GEh9Z@ZL42)~_)H9T;<",",ghvq2*h9+pfBxUAG=N#","~bYz(z8A<36,j]IK0_q|","Xe%Qq\\B%[RMEf9<KN/&L","`X[,I#;#{.|[.O'PY}O+","y#G)#JajmWdVC,@zK5jv","<5BAtR/>n\\c9PIPDs'4R","?Ap6(`@P=wwHZG<JuBp]","b%f6Hj)V/1<;IHG{X'M^","VS+OR,^HC2cyO<K~SmD>","BQ>FI*KT.]3'|qQ3?+e,","|Q3MpoT?0,A9s`YM$Qtn","gWkfaq0G'R%,+ig6a|mi","%*GIPt/+'_QQ7:=$'{e0","z=|7?{<SGjca_#+lPXuY","Oo_Ko0$|WLpK#{&c}KoL","y&=}[Q/^oCg~pONZ\\$L<","y`&+C,)&Ir}1%4V\\DP/)","Eapo^ZfFIxgOI'|z|f9X","pjlZPr,^\\)@h~B`W2#HN","+He^_x}$2f}_\\H:\\:POy","N,pQ`K~6&~tn>+cOFsw7","?M3:Jp4[Z<43cA+byu{N","u2B`NYExgjo$3ITo*)|Z","/$v.%oPz9hkB$<91xtK.","`gKzOghZc6pMTXaO?t*q","rsNX3*9&y|#giAz*|_^=","}V.[dZY&i+M&Er~s*yhl","@^U/1^8D?v[fZEX+G*>0","neJrY<ew$CEy`5zB0Vc6","$|zj[+zc_z$vY=E~8MW=","&pxQh$%3e=,#b&pHB[wx","@.e<Jn#f63'8{&T'<ul,","8~cQ91dR%x]mr=_#i8[M","j[uK.Sw`$.8Q2))K@wPr","Kyl8{.4D'WFezs.bDcQ'","]mp$)/I$Ed]VOwzAdVHg","#?)_.Q401\\GI\\u%8/t9i","]4sQv[2*}7Eu:pjVCt=Z","pk)s5IG*v>"]))))) (a7 (n75 ["))a%AhH_+iD[bz4F@YMG","za,dIe/cX$qN2xs1)NsU",")Gtn\\<iYD+q(49&s`93K","@m2}zUh<J7uTLUIN/"])))))) (a7 (n75 ["(jG0uKw?(`e&=fch9Qja","ah|=={lk+iJ:mml#d<rT","^3,B,QdD5yWFHx'cH&Am","j_*H~~I=4.9=KPQoOu)9","^exu$MJRjfUI3S,Tl0)V","/ZJ^.m$B|D0b<HhiYrgZ",".vJ:GqJ,Z=>ohy<eH_ko","AWwbqU#e/ocSy>ifpSv:","9J?[mZ7R6>}z?,h,[Zq)","9AJJN$)NI{RNViN>VSeJ","zBSx8S;&OJYB*iWu1MA>",")N7$imH3V`QvOzX;V(<S","nABWNTZ5&S6?'`k#}+a=","Z[~]er`@L|~U>=}Nhsdy","^hQQph1YXT8rOg1uO`b^","WBI]WKnd~h_MWB[urx:C","E;4nt@h7wc##%={c:Qk/","c,(IO78Lei7EYYH[}r,p","S`?s2;d~urM6K3;5_&zI","~Xl4cW=7%2_77m1v]VV<","Ao_}V,[k?h/~B*9*2k#@","{vtU)vX9H#*=jZIGHq]L","6z.x7bIq(RFRxvw7OC(E","4(F3P]1/'ogdUhoZBP3$",":)IdEXKHMQZQ44,2J=+w",")VPtv*$7<{o.VP_nbm,J","xL>Hv*nw~@$?s1{6(4mO","5*65ib<Mp`AGVT14`*^$","TKQ@F_b?4S$uZ.;Kha4~","0k>AzNhYOcl|z,cVMj$W","u_wMsh86c,_RG0zr1^}7","#{j}RBs0rl@IS&Y\\{e.5","j?/_xiNS*h;rcT0<)fJ'","<^mC)f#8X<jl3i_>beE)","t`@~.U'}rmCg3TJ;jFtZ","s0t]'6TLlm,84;}4\\?1e","R)E8%V(kko5gI/JtXe7~","ld|yi?D59stj2<`dRvUO","Xh|MgHF^9k#;<;pok9's","FYFxOr>*[0cG=`cuE)Jp","(~L\\Jx3@$Ht[~<u,$?Ox","sn+lIt"]))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨am,r16⟩,⟨aU,⟨r18,aN⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨aP,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨b9,r31⟩,⟨aX,⟨r33,be⟩⟩⟩,⟨⟨r35,ba⟩,⟨aY,⟨a_,aM⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨b7,⟨r43,r44⟩⟩⟩,⟨⟨aV,aR⟩,⟨r47,⟨r48,aS⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨aT,r54⟩⟩⟩,⟨⟨r55,aJ⟩,⟨r57,⟨aO,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨aW,r61⟩,⟨bj,⟨r63,aQ⟩⟩⟩,⟨⟨r65,r66⟩,⟨aZ,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨aK,⟨bf,r74⟩⟩⟩,⟨⟨r75,r76⟩,⟨r77,⟨r78,aL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ab:=tree85 d (fun i=>[JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,ao].getD i JAO) (fun i=>[(uA),(uFI),(uIZ),(s 4 6 13),(uSB),(uAN),(uEA),(uDb),(s 3 11 23),(uIq),((fun t=>jU (t%268435456) (t >>> 28))),(uJ8),(uJW),(s 3 6 22),(s 3 8 23),(s 2 8 24),(uPl),(uST),(uYU),(uDa),(uEH),(uR7),(uAm),(uAA),(uCw),(uMS),(uGV),(s 3 10 19),(uCT),(uQE),(uMe),(uZ7),(uIA),(uQI),(uJ9),(uFV),(uCx),(uCP),(uBH),(uAC),(uKC),(uBm),(uHd),(uOx),(uL7)].getD i (uA)) (uA) 6 4 6
theorem qRB {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:J4C x20 x19 x24)
 (r1:x_z x20 x19 x24)
 (r2:xce x19 x10)
 (r3:x92 x19 x10)
 (r4:0<=x21)
 (r5:bZx x21 x24 x10 x8)
 (r6:xce x21 x12)
 (r7:J5w x3 x4 x13)
 (r8:xb9 x16 x14)
 (r9:xcH x8 x11)
 (r10:xb9 x8 x11)
 (r11:0<=x8)
 (r12:0<=1+x17)
 (r13:J4n x8 x17 x22 x25)
 (r14:xcJ x24 x22 x15)
 (am:x9j x24 x22 x15)
 (r16:0<=x19)
 (aR:x92 x19 x24)
 (r18:J6c x18 x20)
 (aL:0<=x25)
 (r20:0<=x0)
 (r21:0<=1+(-1)*x0)
 (aN:0<=x27)
 (r23:xvq x22 x9 x0)
 (r24:xK7 x22 x9 x0)
 (r25:xcJ x2 x9 x16)
 (r26:x9j x2 x9 x16)
 (r27:J6y x24 x19 x10 x8 x3)
 (r28:xvw x22 x15 x8 x3 x12 x2)
 (r29:0<=x16)
 (aY:J6A x15 x19 x8 x2)
 (r31:x_v x6 x22 x15 x18 x8 x3)
 (aU:x_u x6 x22 x15 x18 x8 x3)
 (r33:xKI x5 x22 x15 x4 x8 x3)
 (a_:x_y x5 x22 x15 x4 x8 x3)
 (r35:xKF x7 x22 x15 x26 x8 x3)
 (aZ:xgy x5 x7 x6)
 (aV:xgy x6 x5 x7)
 (aW:J6k x3 x4 x13)
 (aK:J7b x1 x9 x15 x27 x16 x26)
 (r40:x_s x14 x23)
 (r41:JdM x8 x17 x22 x26 x15)
 (aX:0<= -4+x18+(-2)*x9+(-2)*x11+(-2)*x1+(-3)*x23)
 (r43:(0<= -1+(-1)*x16+(-1)*x14+(-1)*x9+x2\/0<=x16+x14+x9+(-1)*x2))
 (r44:bZV x11)
 (aS:J9t x8 x17 x9)
 (aO:(0<= -1+(-1)*x8+(-1)*x17+(-1)*x15+x0+x9\/0<=x8+x17+x15+(-1)*x0+(-1)*x9))
 (r47:Jfs x22 x15 x0 x9)
 (r48:bZV x26)
 (aP:JaY x24 x15 x14)
 (r50:J4Q x21 x12)
 (r51:(0<=x24+(-1)*x15+x14+x23+x11+x1+(-1)*x19\/0<= -1+(-1)*x24+x15+(-1)*x14+(-1)*x23+(-1)*x11+(-1)*x1+x19))
 (r52:(0<= -1+x14+x8+(-1)*x11+(-1)*x22+(-1)*x15+x27+(-1)*x26\/0<=(-1)*x14+(-1)*x8+x11+x22+x15+(-1)*x27+x26))
 (aQ:Jau x19 x10 x11 x2)
 (r54:JbC x11 x19 x24 x2)
 (r55:(0<= -1+x8+(-1)*x11+(-2)*x24+x22+x15+x19+(-1)*x9+x3\/0<=(-1)*x8+x11+2*x24+(-1)*x22+(-1)*x15+(-1)*x19+x9+(-1)*x3))
 (aJ:(0<=1+x16+(-1)*x8+(-1)*x11+(-1)*x24+x22+2*x15+x19+x27+(-1)*x2+x9+(-2)*x6+(-1)*x18+(-3)*x3+(-1)*x13+x23\/0<= -2+(-1)*x16+x8+x11+x24+(-1)*x22+(-2)*x15+(-1)*x19+(-1)*x27+x2+(-1)*x9+2*x6+x18+3*x3+x13+(-1)*x23))
 (r57:(0<=(-1)*x16+x24+(-1)*x19+x2+(-2)*x13+x1+x23\/0<= -1+x16+(-1)*x24+x19+(-1)*x2+2*x13+(-1)*x1+(-1)*x23))
 (aM:(0<= -1+(-1)*x20+2*x19+(-3)*x24+3*x3+3*x13+3*x16+x14+x8+(-1)*x15+x18+x9+x5+x26+(-2)*x2\/0<=x20+(-2)*x19+3*x24+(-3)*x3+(-3)*x13+(-3)*x16+(-1)*x14+(-1)*x8+x15+(-1)*x18+(-1)*x9+(-1)*x5+(-1)*x26+2*x2))
 (r59:(0<=2*x19+(-1)*x10+(-1)*x24+(-2)*x22+(-1)*x15+(-1)*x2+x14+2*x8+(-4)*x26+2*x3+(-1)*x11\/0<= -1+(-2)*x19+x10+x24+2*x22+x15+x2+(-1)*x14+(-2)*x8+4*x26+(-2)*x3+x11))
 (aT:(0<=1+(-1)*x13+(-1)*x24+x9+x23+x1\/0<= -2+x13+x24+(-1)*x9+(-1)*x23+(-1)*x1))
 (r61:(0<=x9+x16+x14+x26\/0<= -1+(-1)*x9+(-1)*x16+(-1)*x14+(-1)*x26))
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 31 (eff (l (q (a yDP jVf))) (l V32) yxW yxX Jia (l (o Jis (q V33))) V34 (l (q (a JjJ Jid))) (l (q (a Jne Jg9))) Jou JkS Jgw JS0 (l V35) (l V36) (l (q (a yKr Jg2))) Jh9 (l yP5) yDJ Jhp JgS Jh6 JjN (l V37) (l V38) yDK yDL (l (o V39 (q V3a))) (l V3b) Jim (l yDO)) (b 46 (b 38 (b 34 (b 32 (l (q (a V3c Jgv))) V3d) (b 36 (b 35 (l V3e) (l V3f)) (b 37 JlD JlZ))) (b 42 (b 40 V3g V3h) (b 44 (b 43 (l (q V3i)) (l (o (q (a (a (a JnV jVq) jVC) (v 2))) (q (a (a (a jVc jVK) (v 9)) jVH))))) (b 45 JhY (l (o (q (a (a Jhr jVg) (v 9))) (q (a yDQ jVC)))))))) (b 54 (b 50 (b 48 (b 47 (l (o (q (a (a (a (a Jhr jVg) jVo) (v 0)) (v 9))) (q (a (a (a yDQ jVM) jVj) jVC)))) (l (o (q (a (a (a JiO jVo) (v 0)) (v 9))) (q (a (a (a jVO jVM) jVj) jVC))))) (b 49 (l yKV) (l (o (q (a (a jVp jVM) jVK)) (q (a (a JnA jVo) jVq)))))) (b 52 (b 51 (l (o (q (a JnO jVI)) (q (a jVW jVN)))) (l (o (q (a (a (a (a (a (a jVf jVo) jVK) jVU) jVG) (v 1)) jVi)) (q (a (a (a (a (a (a Jn7 jVM) jVq) jVR) jVJ) jVe) jVh))))) (b 53 (l (o (q (a (a (a (a (a (a Jp2 (v 8)) jVJ) jVb) jVo) jVX) jVs)) (q (a (a (a (a (a (a jVq jVA) jVG) jVO) jVM) jVm) jVV)))) (l (o (q (a (a (a JjY jVD) jVJ) jVH)) (q (a (a (a jVi jVB) jVG) (v 2)))))))) (b 58 (b 56 (b 55 (l (o (q V3j) (q V3k))) (l (o (q (a (a (a (a (a (a (a JhB jVJ) JgN) jVO) jVM) jVh) jVC) (v 3))) (q (a (a (a (a (a (a (a jVA jVG) JgU) jVb) jVo) jVi) (v 9)) jVP))))) (b 57 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a JZh jVA) jVJ) jVp) jVO) Jg2) jVh) jVX) jVH) (v 9)) Jgh) jVn) Jj9) jVk) jVU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JfZ jVr) (v 8)) jVG) jVf) jVb) Jg5) jVi) jVm) (v 2)) jVC) Jgi) jVZ) Jja) jVL) jVR)))) (l (o (q (a (a (a (a (a (a jVr jVf) jVi) (v 2)) Jga) (v 1)) jVU)) (q (a (a (a (a (a (a Jr9 jVp) jVh) jVH) Jg6) jVe) jVR)))))) (b 60 (b 59 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a Jn5 Jgu) JQn) Jja) JoC) Jlt) jVK) (v 8)) jVo) jVZ) (v 9)) (v 5)) jVV) jV8)) (q (a (a (a (a (a (a (a (a (a (a (a (a yDP JS4) Jj9) JnT) JnU) jVq) jVA) jVM) jVn) jVC) jVE) jVs) jV7)))) (l (o (q (a (a (a (a (a (a (a (a (a (a Jgu jVD) jVp) JgH) jVo) jVH) jVK) xcf) Joa) Jgt) jVJ)) (q (a (a (a (a (a (a (a (a (a (a yFb jVB) jVf) JgT) jVM) (v 2)) jVq) xKD) Jrl) Jgd) jVG))))) (b 61 (l (o (q (a (a (a (a Jnk jVp) (v 9)) jVU) (v 1))) (q (a (a (a (a yJk jVf) jVC) jVR) jVe)))) (l (o (q (a (a yDF jVK) jVV)) (q (a (a (a JlA jVr) jVq) jVs))))))))))
  (d 39 (d 43 (d 44 (uA 0xa0404a) (ab (n75 ["$en1MK1D=ERf=JApNr?^","U*WR/[V1c&\\e7*,pTr'.",")M_B*lIIIXBqde[n}cwR","`([~N#frM'lV:LighXJy","X|e9^=_3OzZb=,|`)jYg","eX$yJ^Gw/;l(7TVjky`F","s]9Yr>^s3\\Cs?,fdg1ax",")<e#lkzsH9w6@$bM]d+^","EP?c9hbPit%TX4S)x&3f","5}ld65sNxtWd9\\U#M#al","dF@^=4$h?z4Y\\;jy17^t","wa)s6da55B2CAhu=/)u@","%|<N(<mJIq`&]/P*/e9e","pOOcv4{h182p@5qA,+'/","e=Sc%>$)j6im4SLyz}*0","FL=:_tIFW9k]?Y*7M5d[","wq:e#U?[tOs[yG:GFdkl","6[it<X`JsTXd'AVjWl~z","AS5lc~M[_yFU%SEsBh'q","|bH'm7]9wHc56z7z}@JU","nt@CPiqjsXmv)L#[*o/#","q\\uWR>*5tUOpO?Y|Q36z","M5]wz]p:{]hif695|M53","+L{VJ#t,];AQ2xj3g7})","=(#_7fWqQ'QyrRNq2zeu","^U2N,K&(<eb;@z~N|$}k","<gl<j0vIrWysPc78B}2j","8Rhcy;0jSn&'QCS=F<Dr","0fDCDJk,}w~'8wyK>*'?","U?YwK5Aa$`*3k4^Hi^2A","Rj?y(3@h<~kukGZ/7o9?","5A>:Q_X$_aJ4$kCs9[+r","Ge$rngC}htbM<jO.=g]u","24m3"]))) (ab (n75 ["$?2/pB?K/)MVkpEq}T","nmKP'E0pu8TSKFmD)C","AGpomi?ys((7tg`3{u","ZZ95^uL$|StS<7zFin","ne|;B)dD+YAf<JRA"]))) (d 44 (uA 0xa0404a) (d 50 JAQ (d 43 (ab (n75 [".39||b<*1|`7{gbh+wfr","SWY}op(9h0xA5KJyW]Sx","\\UNnWqeWtZ2$cSnEk%l*","?UuFim61%*M|7m8jbkq<","vn4$1,l8W`8(U='Gy~;1","L{^Ne9Z1@G`zW=k;MM{S","_zgTcU7s&]h+%^W'2bR;",")E3<;}:}/8KR^VY4w{*m","mTyP^<b*.;9(=X){kD<F","_HS#t7V:L=dH#REtOd?g","J>YFrBhw@8_H2=79%#z9","]veCqi]T1$L+`<8lN3M|",",@>@Z6UZbz#DW:?sbCgn","chvko';ksmB]T3o}Qnx2","1j|1[l;)K{gX.}^e^Edp","6],^>IeWe@B[6cc(XlDX","M2<t\\0?~,BAaU$AJoT<X","YHJlFT~vp=jV\\u0kp#rf","<.rP9cfw^*s*20l^o@P7","8_3:nkw=n@OlS9{@^(pS","(_\\3a$0j<+]u)LTavLvj","cZpkQ+pD?PvDt+7ibY7v","*CTQlP61t*B?s.`hbQ,4","SOfeXf%RVAp~e<[VWbl{","sdt4?4TiVmCITIu@CetB","+Z~pRwCw|;hHdXXUSDkf","TS&jJdho_:{11iJ1,GFs","+6pphU^)#=0VQ=j+pa]N","1)M7kFfDOg2Pf7j=tASy","i]rKAnf|hrJ+:2?u'gl1",",n?GQAc$G1F`chGHWzmU","1l1/%:A1>$0(B>'hd3g4","upVh}R*kx.)A(8J']T=G","j*B1X_E.;=)[l5b/\\K3m","U#SJ>#fj?>TU&kT=kh\\u","dFh|Dw';:pAm*pP{;b2/","Tne?N:+@P\\5xQaZsNSy*","3t`im>m}o[BJF1+dpc9i","E$*6mBx)>r0Pa_y5IC9{","cAR3Z=>~Lt?"])) (ab (n75 ["%(0|IFYxJkR<1._Mpk~?","Pg.qKs[<(,zsn5_)L|7@","?NAF?P|~tD/Iiew0LxuC",",L~jk*#LxR(v</o0M6gG","baK}gnXf{nW/\\t[GUW\\.","PF0hy5?z+Ogn$z_`|Ux&","?dF\\WMQWxr4n*IhqF~I8",")N?>Jq6<MAtW^q`:7q#R","Td:{0|,[vkE@<'Szj~<K","IZTE:A,:}#T*0Cu8ML^l","^e',yYjwoNsfgVwtFn?r","ep4'Z/qW@$>Vn<`Q.{Ru","%?vSA+bD+JhP}BX/(j5D","hsoHugE7#F7kldx:rEgk","5M_[\\IuQ,.5t;M%a1@lq","wH9T2uVe4p*<vbBb@:]@","CNNUG"]))))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨am,r16⟩,⟨aR,r18⟩⟩,⟨⟨aL,r20⟩,⟨r21,aN⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,aY⟩⟩⟩⟩⟩,⟨⟨⟨⟨r31,⟨aU,r33⟩⟩,⟨⟨a_,r35⟩,⟨aZ,aV⟩⟩⟩,⟨⟨⟨aW,aK⟩,⟨r40,r41⟩⟩,⟨⟨aX,r43⟩,⟨r44,aS⟩⟩⟩⟩,⟨⟨⟨⟨aO,r47⟩,⟨r48,aP⟩⟩,⟨⟨r50,r51⟩,⟨r52,aQ⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨aJ,r57⟩⟩,⟨⟨aM,r59⟩,⟨aT,r61⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ai:=tree85 d (fun i=>[aj,ak,al,ap,aq,av,aw,aA,aB,aC,aD,aF,aG,aH,aI].getD i aj) (fun i=>[(uD),(uFx),(uIW),(uAm),(s 4 7 7),(uBO),(uKn),(uVL),(uBX),(uKk),(uCG),((fun t=>jU (t%268435456) (t >>> 28))),(uKo),(uQB),(uBk),(uQc),(uSh),(uEr),(uCw),(uAA),(uM3),(uIV),(uBg),(uPi),(uAN),(uDa),(uEH),(uEs),(uAJ),(uP),(uFI),(s 2 7 25),(uLG),(uJ9),(uIq),(uAr),(uA6),(uHd),(s 3 9 22),(uHG),(uGV),(uNk),(uNm),(uF5),(uUx),(uP4)].getD i (uD)) (uD) 6 4 6
theorem qRC {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:J4C x20 x19 x24)
 (r1:x_z x20 x19 x24)
 (r2:xce x19 x10)
 (r3:x92 x19 x10)
 (r4:0<=x21)
 (r5:xK9 x21 x24 x10 x8)
 (r6:bZx x21 x24 x10 x8)
 (r7:xce x21 x12)
 (r8:J5w x3 x4 x13)
 (r9:xb9 x16 x14)
 (r10:xb9 x8 x11)
 (r11:0<=x8)
 (r12:0<=1+x17)
 (r13:J4n x8 x17 x22 x25)
 (r14:xcJ x24 x22 x15)
 (am:x9j x24 x22 x15)
 (r16:0<=x19)
 (aR:x92 x19 x24)
 (r18:J6c x18 x20)
 (aL:0<=x25)
 (r20:0<=x0)
 (r21:0<=1+(-1)*x0)
 (aN:0<=x27)
 (r23:xvq x22 x9 x0)
 (r24:xK7 x22 x9 x0)
 (r25:xcJ x2 x9 x16)
 (r26:x9j x2 x9 x16)
 (r27:J6y x24 x19 x10 x8 x3)
 (r28:xvw x22 x15 x8 x3 x12 x2)
 (r29:0<=x16)
 (aY:J6A x15 x19 x8 x2)
 (r31:x_v x6 x22 x15 x18 x8 x3)
 (aU:x_u x6 x22 x15 x18 x8 x3)
 (r33:xKI x5 x22 x15 x4 x8 x3)
 (a_:x_y x5 x22 x15 x4 x8 x3)
 (r35:xKF x7 x22 x15 x26 x8 x3)
 (aZ:xgy x5 x7 x6)
 (aV:xgy x6 x5 x7)
 (aW:J6k x3 x4 x13)
 (aK:J7b x1 x9 x15 x27 x16 x26)
 (r40:x_s x14 x23)
 (r41:JdM x8 x17 x22 x26 x15)
 (aX:0<= -4+x18+(-2)*x9+(-2)*x11+(-2)*x1+(-3)*x23)
 (r43:bZV x14)
 (r44:J53 x12)
 (aS:bZV x11)
 (aO:bZV x9)
 (r47:(0<= -2+(-1)*x20+x18+(-1)*x13\/0<=1+x20+(-1)*x18+x13))
 (r48:J5W x11 x2)
 (aP:J5W x15 x9)
 (r50:J9M x16 x11)
 (r51:(0<=1+(-1)*x19+x9+x11+x1+2*x23\/0<= -2+x19+(-1)*x9+(-1)*x11+(-1)*x1+(-2)*x23))
 (r52:(0<=1+(-1)*x16+(-1)*x11+(-1)*x13\/0<= -2+x16+x11+x13))
 (aQ:(0<= -2+x8+(-2)*x11+(-1)*x9+(-1)*x26\/0<=1+(-1)*x8+2*x11+x9+x26))
 (r54:J9M x13 x11)
 (r55:(0<=1+(-1)*x22+(-2)*x15+(-1)*x9+2*x8+3*x3+x5+(-1)*x4+(-2)*x13+2*x23+(-1)*x11+x1+(-1)*x2+(-2)*x26\/0<= -2+x22+2*x15+x9+(-2)*x8+(-3)*x3+(-1)*x5+x4+2*x13+(-2)*x23+x11+(-1)*x1+x2+2*x26))
 (aJ:(0<=(-2)*x11+x22+(-1)*x19+(-1)*x9+(-1)*x2+x18+(-3)*x13\/0<= -1+2*x11+(-1)*x22+x19+x9+x2+(-1)*x18+3*x13))
 (r57:(0<=1+2*x3+(-1)*x13+x24+(-2)*x15+(-1)*x9+x18+x8+x14+x23+(-1)*x11+x1+x5+(-1)*x19+(-2)*x2+(-1)*x26\/0<= -2+(-2)*x3+x13+(-1)*x24+2*x15+x9+(-1)*x18+(-1)*x8+(-1)*x14+(-1)*x23+x11+(-1)*x1+(-1)*x5+x19+2*x2+x26))
 (aM:JbC x11 x19 x24 x2)
 (r59:(0<=4+(-1)*x24+x27+x14+2*x23+2*x9+x1+(-1)*x2+(-2)*x13\/0<= -5+x24+(-1)*x27+(-1)*x14+(-2)*x23+(-2)*x9+(-1)*x1+x2+2*x13))
 (aT:(0<=3+(-1)*x10+(-1)*x21+x24+(-1)*x8+(-1)*x13+2*x14+2*x27+x9+(-1)*x2+x23\/0<= -4+x10+x21+(-1)*x24+x8+x13+(-2)*x14+(-2)*x27+(-1)*x9+x2+(-1)*x23))
 (r61:(0<=2+x14+(-1)*x24+x22+(-1)*x2+x23+x1\/0<= -3+(-1)*x14+x24+(-1)*x22+x2+(-1)*x23+(-1)*x1))
 (b7:bZV x26)
 (r63:(0<= -2+(-1)*x19+(-1)*x8+x24+(-1)*x15+x18+(-1)*x2\/0<=1+x19+x8+(-1)*x24+x15+(-1)*x18+x2))
 : False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (b 32 (efg (l (q (a yDP jVf))) (l V32) yxW yxX Jia (l (q (a (a (a jVW jVp) jVB) (v 8)))) (l (o Jis (q V33))) V34 (l (q (a JjJ Jid))) (l (q (a Jne Jg9))) JkS Jgw JS0 (l V35) (l V36) (l (q (a yKr Jg2))) Jh9 (l yP5) yDJ Jhp JgS Jh6 JjN (l V37) (l V38) yDK yDL (l (o V39 (q V3a))) (l V3b) Jim (l yDO) (l (q (a V3c Jgv)))) (b 48 (b 40 (b 36 (b 34 V3d (b 35 (l V3e) (l V3f))) (b 38 (b 37 JlD JlZ) V3g)) (b 44 (b 42 V3h (b 43 (l (q V3i)) JjO)) (b 46 (b 45 JRX JhY) (b 47 JkN (l (o (q (a (a (a JfZ jVl) jVZ) jVk)) (q (a (a Job jVn) jVL)))))))) (b 56 (b 52 (b 50 (b 49 (l (o (q (a JkW jVH)) (q (a jVG (v 2))))) (l (o (q (a Jna jVC)) (q (a jVM (v 9)))))) (b 51 (l (o (q (a jVr jVJ)) (q (a Jr9 jVG)))) (l (o (q (a (a (a (a Jo5 (v 9)) jVG) (v 1)) JgJ)) (q (a (a (a (a JPX jVC) jVJ) jVe) Jgy)))))) (b 54 (b 53 (l (o (q (a (a Jne jVJ) jVk)) (q (a (a yK7 jVG) jVL)))) (l (o (q (a (a (a JnZ xhL) jVC) jVs)) (q (a (a yAZ (v 9)) jVV))))) (b 55 (l (o (q (a jVk jVJ)) (q (a Jp4 jVG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a JoH Jg5) jVC) xcf) Jja) (v 5)) jVY) Jga) JgJ) jVJ) (v 1)) jVH) Jho)) (q (a (a (a (a (a (a (a (a (a (a (a (a Jrd Jg2) (v 9)) xKD) Jj9) jVE) (v 4)) Jg6) Jgy) jVG) jVe) (v 2)) Jhd))))))) (b 60 (b 58 (b 57 (l (o (q (a (a (a (a (a (a xhL jVO) jVi) jVC) jVH) jVZ) JnT)) (q (a (a (a (a (a (a (a jV2 xnV) jVb) jVh) (v 9)) (v 2)) jVn) JoC)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 1) Jgt) jVk) jVf) Jg5) jVC) jVZ) (v 8)) jVK) jVU) jVJ) (v 1)) (v 5)) jVi) jV8) jVs)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JfZ Jgd) jVL) jVp) Jg2) (v 9)) jVn) jVA) jVq) jVR) jVG) jVe) jVE) jVh) jV7) jVV))))) (b 59 (l (o (q V3j) (q V3k))) (l (o (q (a (a (a (a (a (a (a (a (k 4) jVp) jVX) jVK) JgJ) jV6) (v 1)) jVH) Jga)) (q (a (a (a (a (a (a (a (a JgO jVf) jVm) jVq) Jgy) xKA) jVe) (v 2)) Jg6)))))) (b 62 (b 61 (l (o (q (a (a (a (a (a (a (a (a (a yFu jVx) jVf) jVA) jVk) Jg9) Jhq) (v 9)) jVH) jVU)) (q (a (a (a (a (a (a (a (a (a yFv jVW) jVp) (v 8)) jVL) Jge) JhE) jVC) (v 2)) jVR)))) (l (o (q (a (a (a (a (a (a (k 2) jVK) jVp) jVO) jVH) jVU) (v 1))) (q (a (a (a (a (a (a Jg7 jVq) jVf) jVb) (v 2)) jVR) jVe))))) (b 63 (l yKV) (l (o (q (a (a (a (a (a yUq jVA) jVf) jVo) jVZ) jVH)) (q (a (a (a (a (a JYd (v 8)) jVp) jVM) jVn) (v 2)))))))))))
  (d 39 (d 43 (uD 0x1359a9) (d 37 (ai (n75 ["W0%7/+jq/A>6U$?[q_Kf",">9o#QFlxCiqV@hiy'9.a","M6p2jGWa=rE2P~)J<20.","qs0^N_t2`1hhw7aGcKt*","0@.<MH4AIkzDvKFk]9_M","41FWS(H?`{p(1nVJp.+L","/J\\1)j>wl{8J]EH693(/",".WZ[k{K>X}ttsjdYr[}I","YnBCbYm$S?pH9$yn=J/@","MCBS:Q+@lAm.9t+FIW<m","r'Oj4eiNtl8eP6_<h~.Q","unnXtyDc&[E*qExciEsc","4cpo#BkIvr*]pt&TXjN{","vkM<KU_l9`Y/{66(v~}s","3SJM8{uZ:]c&>H6K@<Sb","gK5zQCW2.Cy|2`mZ$$MB","Ne5K6V@>r/Km362CXSBT","\\(gUGHPxsRGYHvn)M%wk","[99^`eMn4wDeH7q^IB^r","*>RRK6vXkq\\'oRiaugA_","80#TKzT+ME01.\\?U%FVa","+cWBqF#+w`BgvV.etXD4","muk+0^{/Ol|Sm~vQ9K66","F5e\\bSR)&z+)z{=K6z+c","cTgQLdt(I?u[4'CEV\\u~","Ia&ON3xsf#PDH/>|F8'`","2/MdzzDXB+,k<?D&w)4/","33|?qHBJh5N["])) (ai (n75 ["$$uS.&RjgNYku0Uc)H","[5SCxw0blvIQbH9KMC","v7l9>Z2/NcGPGOw4]G","N[XijG_6Q8i~]F`]id","lk#w&0=RC~$>(X5$k=","n(;>&a%;v+BN=<L+mD","ZMI2LZQ#Rp?4>ohgK,"])))) (d 45 ak (d 49 al (d 43 (uD 0x1359a9) (d 41 (ai (n75 ["(L,idE?]0/RKUPc]*1z6","?KKu87i<3SPL4+,L)Vu6","Kzu[oRw$@gJ4~5NHp.XR","I&v]f(N=m)xqzTaFK~V&","_f3k=57M`mJvEO`#YDSV","]n$t.%Fn1'&g[A.Cw]KK",">5Q2kskIRRA9Mj^}1Xc]","y.}%)9ikL<Pgj|iT/dp<","PEEDd3R9lWQSyn3^kO2R","nfEVl|3N(b3?W38X'{=O","Szh~5VtxY7Y+hT)cTPQB","M0|5KbJ#]tU@]}6x?Xr9","IIc`9Obg*EvF<N'J?/z#",",e}+gY*Qb*9@b4Q/G#bp","[OaWlXXQ%k)bNu?8y%rH","Y/wMpcYA_C{,R5dvd~M=","fWJR{u3Mi|I+pAfV|ZM$","SC<%('z4rm<&:p_e+^Jx","9Qpv<9r`JsaE@OOouy;j","Q0rT=<BC_*`v./]mjJQ^","i_WHs~eNS2w<p4RG5mVn","~5)uOk/u[e4?K5hYWuy=",",pjdH.]O1aX#CBMYIHHa","=kg*]CC$BfT?JArFvhi4","4b@bOXvOcuP6wem7lWDL","tF)$Z$*Jp1wMu6#4I[gV","m7:g]Ip*>=yI]K08'dv#","@EU0\\c}$YzoW]o=]i_[`","]9dLbG|8Xe3>?q:d;C7G","dD8pM_HPEgq]^%9L2&VV","u,BV_X##s`T#u,''d,g;","|MH/2;dPx<%RCGOE/]ud","tb,yHpNgIKD4[HA7eOac","j;S*zKN){B+@l<]2`:*?","YROEZ0Lc)bcKw~.4(Z|r",".~_:I+3M'v<:850O<FyG","_zq/'mk|KO\\$:=v|pWGT","]J9ii(&u2V8VT.h?#j}I","pKj~SOP@Ic=0j]po`)J'","%y]iD+v'~53Mg9`;a41_","Yzxe6fN7$S|a@AED>AW#","%R<^3G]KH*.mw[K*+NB\\","VK5%knmXIsHlUJAcjx5C","|Y'd},5C3aTbCj:kb[n2","azBlrgL#:;bXuN%[Asrb","NgR'^xDz;kv$FZP^B&1J","LEN`<2sJi6T\\.FDB(duw","985m;TNj`#F.//M|Art9","7NAf9d#yQme9p'B+g8Te","#'/3tS*F*?^,U(]bh*)"])) (ai (n75 ["$`;Y7rAty&2d0,sJL","=M@3E\\A6w5~\\7f|?T","eR:k}WJXpWuG0E`~L","\\1\\wd41,.[_qm1KTA"])))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,am⟩⟩⟩⟩,⟨⟨⟨⟨r16,aR⟩,⟨r18,aL⟩⟩,⟨⟨r20,r21⟩,⟨aN,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨aY,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨aU,r33⟩,⟨a_,r35⟩⟩,⟨⟨aZ,aV⟩,⟨aW,aK⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨aX,r43⟩⟩,⟨⟨r44,aS⟩,⟨aO,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,aP⟩,⟨r50,r51⟩⟩,⟨⟨r52,aQ⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨aJ,r57⟩,⟨aM,r59⟩⟩,⟨⟨aT,r61⟩,⟨b7,r63⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Keu {zF zH zP zQ zR zT zU zY zZz za zb zd ze zg zg1 zh zi zl zm zo zsec zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r12:J84 zl zm zth zi)
 (r13:(zy>=0))
 (aW:(zF>=0))
 (r16:(zF<=1))
 (aY:(zzd>=0))
 (r18:J79 zo zd zF)
 (aQ:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (aX:J6Z zo zg za zR zth zm zQ)
 (r29:(zg1>=0))
 (aV:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (aT:J8d zY zo zg zl za zR)
 (aR:J7q zU zo zg zT za zR)
 (r47:J7K zZz zo zg zyy za zR)
 (aS:J7h zU zZz zY)
 (ba:JaW zg zi zR zth zm zh zP)
 (r61:(((zR-zT)%4)=0))
 (r80:JaT zP zd zg zzd zg1 zyy)
 (b7:((zg1-(zg1%2))<=zsec))
 (aZ:Ja1 ze za zh zo zyy zg)
 :0<=(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let aM:ℤ:=(max (0) (2*zm-zth))
  let am:ℤ:=((1+zm)/2)
  let aJ:ℤ:=(max (0) (zth-am-za))
  let aO:ℤ:=((1+aJ)/2)
  let aP:ℤ:=(max (0) (zth-am-zh-0))
  let aU:ℤ:=((1+aP)/2)
  let aN:ℤ:=((zR-zT)/4)
  let aL:ℤ:=((zg1)/2)
  let aK:ℤ:=((za)/2)
  refine qRy (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aK) (x12:=aO) (x13:=aU) (x14:=aN) (x15:=aL) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=aM) (x22:=aJ) (x23:=aP) (x24:=zo) (x25:=zsec) (x26:=zth) (x27:=zy) (x28:=zyy) (x29:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aW;omega) (by clear*-r16;omega) (by clear*-aY;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aQ;omega) (by clear*-aQ;omega) (by clear*-r20;omega) (by clear*-r20;omega) (by clear*-aX;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-aT;omega) (by clear*-aT;omega) (by clear*-aR;omega) (by clear*-aR;omega) (by clear*-r47;omega) (by clear*-aS;omega) (by clear*-aS;omega) (by clear*-ba;omega) (by clear*-r61;omega) (by clear*-r80;omega) (by clear*-b7;omega) (by clear*-aZ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aM:ℤ:=(max (0) (2*zm-zth))
  let am:ℤ:=((1+zm)/2)
  let aJ:ℤ:=(max (0) (zth-am-za))
  let aO:ℤ:=((1+aJ)/2)
  let a_:ℤ:=(if 0<zg then 1 else 0)
  let b9:ℤ:=(if 0<zg1 then 1 else 0)
  let aP:ℤ:=(max (0) (zth-am-zh-0))
  let aU:ℤ:=((1+aP)/2)
  let aN:ℤ:=((zR-zT)/4)
  let aL:ℤ:=((zg1)/2)
  let aK:ℤ:=((za)/2)
  refine qRz (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aK) (x12:=aO) (x13:=aU) (x14:=aN) (x15:=aL) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=aM) (x22:=aJ) (x23:=a_) (x24:=b9) (x25:=aP) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aW;omega) (by clear*-r16;omega) (by clear*-aY;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aQ;omega) (by clear*-aQ;omega) (by clear*-r20;omega) (by clear*-aX;omega) (by clear*-r29;omega) (by clear*-aV;omega) (by clear*-aV;omega) (by clear*-aV;omega) (by clear*-r41;omega) (by clear*-aT;omega) (by clear*-aT;omega) (by clear*-aR;omega) (by clear*-aR;omega) (by clear*-r47;omega) (by clear*-aS;omega) (by clear*-aS;omega) (by clear*-ba;omega) (by clear*-r61;omega) (by clear*-r80;omega) (by clear*-b7;omega) (by clear*-aZ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aM:ℤ:=(max (0) (2*zm-zth))
  let am:ℤ:=((1+zm)/2)
  let aJ:ℤ:=(max (0) (zth-am-za))
  let aO:ℤ:=((1+aJ)/2)
  let a_:ℤ:=(if 0<zg then 1 else 0)
  let b9:ℤ:=(if 0<zg1 then 1 else 0)
  let aP:ℤ:=(max (0) (zth-am-zh-0))
  let aU:ℤ:=((1+aP)/2)
  let aN:ℤ:=((zR-zT)/4)
  let aL:ℤ:=((zg1)/2)
  let aK:ℤ:=((za)/2)
  refine qRA (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aK) (x12:=aO) (x13:=aU) (x14:=aN) (x15:=aL) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=aM) (x22:=aJ) (x23:=a_) (x24:=b9) (x25:=aP) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aW;omega) (by clear*-r16;omega) (by clear*-aY;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aQ;omega) (by clear*-aQ;omega) (by clear*-r20;omega) (by clear*-aX;omega) (by clear*-r29;omega) (by clear*-aV;omega) (by clear*-aV;omega) (by clear*-aV;omega) (by clear*-r41;omega) (by clear*-aT;omega) (by clear*-aT;omega) (by clear*-aR;omega) (by clear*-aR;omega) (by clear*-r47;omega) (by clear*-aS;omega) (by clear*-aS;omega) (by clear*-ba;omega) (by clear*-r61;omega) (by clear*-r80;omega) (by clear*-b7;omega) (by clear*-aZ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aM:ℤ:=(max (0) (2*zm-zth))
  let am:ℤ:=((1+zm)/2)
  let aJ:ℤ:=(max (0) (zth-am-za))
  let aO:ℤ:=((1+aJ)/2)
  let aN:ℤ:=((zR-zT)/4)
  let aL:ℤ:=((zg1)/2)
  let aK:ℤ:=((za)/2)
  refine qRB (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aK) (x12:=aO) (x13:=aN) (x14:=aL) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=aM) (x21:=aJ) (x22:=zo) (x23:=zsec) (x24:=zth) (x25:=zy) (x26:=zyy) (x27:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aW;omega) (by clear*-r16;omega) (by clear*-aY;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aQ;omega) (by clear*-aQ;omega) (by clear*-r20;omega) (by clear*-aX;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-aT;omega) (by clear*-aT;omega) (by clear*-aR;omega) (by clear*-aR;omega) (by clear*-r47;omega) (by clear*-aS;omega) (by clear*-aS;omega) (by clear*-r61;omega) (by clear*-r80;omega) (by clear*-b7;omega) (by clear*-aZ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aM:ℤ:=(max (0) (2*zm-zth))
  let am:ℤ:=((1+zm)/2)
  let aJ:ℤ:=(max (0) (zth-am-za))
  let aO:ℤ:=((1+aJ)/2)
  let aN:ℤ:=((zR-zT)/4)
  let aL:ℤ:=((zg1)/2)
  let aK:ℤ:=((za)/2)
  refine qRC (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=am) (x11:=aK) (x12:=aO) (x13:=aN) (x14:=aL) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=aM) (x21:=aJ) (x22:=zo) (x23:=zsec) (x24:=zth) (x25:=zy) (x26:=zyy) (x27:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r12;omega) (by clear*-r13;omega) (by clear*-aW;omega) (by clear*-r16;omega) (by clear*-aY;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-aQ;omega) (by clear*-aQ;omega) (by clear*-r20;omega) (by clear*-aX;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-aT;omega) (by clear*-aT;omega) (by clear*-aR;omega) (by clear*-aR;omega) (by clear*-r47;omega) (by clear*-aS;omega) (by clear*-aS;omega) (by clear*-r61;omega) (by clear*-r80;omega) (by clear*-b7;omega) (by clear*-aZ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
