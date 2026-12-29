import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
local infixl:65 " ~ " => Int.Internal.Linear.Expr.add
open ProximityPrize.SubmissionBinaryLower (rL8)
noncomputable section
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
private noncomputable abbrev s := Gap74.Tree.s
private noncomputable abbrev d := Gap74.Tree.d
private abbrev JA:=(s 4 7 7 0x138e316885630)
private abbrev JB:=(uAC 0x8441414340422b613320)
private abbrev JC:=(jU 7473557 0x1e78efcfcb0c5f3b2986b209b657480ccb1b84fb1c)
private abbrev JD:=(jU 5310992 0xf5be3cc33cb8a8e7cd3009249f94c)
private abbrev JE:=(uP 0x594c81031)
private abbrev JF:=(uD 0x149aac)
private abbrev JG:=(uAC 0x8641414440412c213520)
private abbrev JH:=(uP4 0x3e7db3e4eb22bc04268fce8f20)
private abbrev JI:=(jU 3181071 0xe73c86e78a6c4004bec1c)
private abbrev JJ:=(uUr 0x38b8942277219d3c1323c30)
private abbrev JK:=(jU 5280149 0xabe3c015e214159e06cb0d4dd89281f2d34)
private abbrev JL:=(uSi 0x7f0f3193efce05a9c805c02c2693801d687c5a4c)
private abbrev JM:=(uML 0x327da089f120455208c24514547870)
private abbrev JN:=(uBc 0x8ca08862013b018287410844ec0)
private abbrev JO:=(uOo 0x5e3080a6e898e6e8b3fa9462730084a3e48768b1347d47c8e2391215594f8e3f5d7860e12708)
private abbrev JP:=(uD 0x13da2c)
private abbrev JQ:=(jU 3183119 0x1d75c8875d6270011baf10)
private abbrev JR:=(uOw 0x2321488511a62e9530)
private abbrev JS:=(uZE 0xe52bd2485c628a59009a8d2babd2)
private abbrev JT:=(jU 9603476 0x17dd5f57e15c2b995f752acaa14ba873d53338ae9882a0f519c)
private abbrev JU:=(uab 0x3cf6f9bf36364df76a1a3032ed0f3da66a67ec18ccb0f6978)
private abbrev JV:=(uAa 0x31e7c7e6323dd6342426c21b47e14e0)
private abbrev JW:=(uR5 0xd4ee0c4bd40f7461363cb18)
private abbrev JX:=(uD 0x1419ae)
private abbrev JY:=(uPw 0x7e7bc891d9389701b9701a81278)
private abbrev JZ:=(s 4 6 14 0x8915d94154164184506d0)
private abbrev Ja:=(uPy 0x1d7be4c1e41e4cb245e2483d70)
private abbrev Jb:=(uR 0x9b2640422245484145)
private abbrev Jc:=(jU 4229650 0x58e57cd690e6926431671d255ef3ad6)
private abbrev Jd:=(uA 0xae4244)
private abbrev Je:=(uHF 0x346b291f57367614ef57404a108751c87920df484da54912c)
private abbrev Jf:=(uCA 0x34bb9b7c2c3c4c3db4174909b4525d29750af44)
private abbrev Jg:=(jU 4229770 0xfdd628833965b6b438)
private abbrev Jh:=(uIW 0x4ffc2d5894a14b429f8a5384132ff)
private abbrev Ji:=(jU 5278221 0xe1ff3a1c3d71617064cec92)
private abbrev Jj:=(jU 5343765 0x3ff5cce738ec3e10d71b3c098d72ee180006da67)
private abbrev Jk:=(uDh 0x425a08a100808891)
private abbrev Jl:=(uZE 0x6aef28a573c8a8905a362185db76a0)
private abbrev Jm:=(uHR 0x311158361094a2102414020310a134a470)
private abbrev Jn:=(jU 5343760 0x6adea50d74d150ed145000303b6d0b4)
private abbrev Jo:=(jU 3183251 0x786e44b914ec503a37150bccbde0)
private abbrev Jp:=(uD 0x13db2e)
private abbrev Jq:=(uA 0xb04243)
private abbrev Jr:=(jU 5311119 0xfb12791078887441bacc0e1fa18)
private abbrev Js:=(uP 0x48408df2f)
private abbrev Jt:=(uIZ 0x12847c66507a00b8bf11938cf30)
private abbrev Ju:=(s 4 6 10 0xa504d341e5924dd)
private abbrev Jv:=(jU 4262416 0x7b4f30f331f3151623d7d8591c)
private abbrev Jw:=(uKu 0x7c6f5fbaf319ce633f1aaf420bd5e170bdcbecbd7d948b85e6dc)
private abbrev Jx:=(uAB 0x9a22606041202034)
private abbrev Jy:=(uB7 0x1258ab40851b3)
private abbrev Jz:=(jU 6427153 0x194577cb1657da2c7806329f0222272dd162)
private abbrev J0:=(uAA 0x96404026202034)
private abbrev J1:=(uBk 0xd46a0410304c48da32ef08a0)
private abbrev J2:=(uMf 0xebdcb939f3cb84f6c7b8922bf46820422a3b4e9f4e8)
private abbrev J3:=(jU 9636372 0x766ff5b3ebc3bc33d78679cc76e1df672828fc4643cd1cc5485491c4)
private abbrev J4:=(jU 10719766 0x364cf9337efc373f8fe4ffc347f4fc8626fd1a069b7e3c1f01fab6e06a7b67c0)
private abbrev J5:=(uTp 0x2c9d72677dfa6e1470a3aa3e2e0a3d448b277d1c071ba2097d455bb05c081e209dd24bc)
private abbrev J6:=(uAC 0x9441414440412c213820)
private abbrev J7:=(uYW 0xed1e63ce4ea45702279959d0)
private abbrev J8:=(d 5 (uNu 0x1f8e845e3df53530fa384c7a54886121422e7983cfaa38) (uNv 0x1f8e845e3df53530fa384c7a54886021421133cc1e7d5124))
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD].getD i JA) (rL8 [(uP),((fun t=>jU (t%268435456) (t >>> 28))),(uS4),(s 4 7 5),(uEs),(uIZ),(uCD),(uD),(uAa),(uA),(uAI),(uPl),(s 3 8 24),(uNk),(uS5),(uCw)] (uP)).get (uP) 6 2 4
theorem uClL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x22 x10)
 (r1:wk6 x23 x22 x30)
 (r2:0<=x24)
 (r3:wiO x24 x30 x10 x8)
 (r4:bZx x24 x30 x10 x8)
 (r5:weu x24 x12)
 (r6:wjT x25 x22)
 (r7:zFz x25 x22 x8 x19)
 (r8:wdH x26 x8)
 (r9:wqK x26 x8 x25)
 (r10:woy x2 x3 x13)
 (r11:web x18 x14)
 (r12:wwQ x5 x4 x15)
 (r13:web x5 x16)
 (r14:whw x17 x33 x11)
 (r15:0<=x8)
 (r16:0<=x19)
 (r17:wik x8 x19 x27 x32)
 (r18:weQ x30 x27 x17)
 (r19:wed x30 x27 x17)
 (r20:0<=x22)
 (r21:wdV x22 x30)
 (r22:wgw x10 x20)
 (r23:wdf x21 x23)
 (r24:wgY x32)
 (r25:0<=x0)
 (r26:who x27 x9 x0)
 (r27:wed x1 x9 x18)
 (r28:whN x27 x17 x8 x2 x12 x1)
 (r29:wdH x28 x26)
 (r30:wdf x28 x26)
 (r31:wiF x28 x3)
 (r32:0<=x18)
 (r33:0<=x33)
 (r34:wnn x5 x20 x8 x2)
 (r35:wqo x5 x20 x8 x2)
 (r36:wlJ x6 x27 x17 x21 x8 x2)
 (r37:wmP x6 x27 x17 x21 x8 x2)
 (r38:wki x4 x27 x17 x3 x8 x2)
 (r39:wk9 x4 x27 x17 x3 x8 x2)
 (r40:wj1 x7 x27 x17 x33 x8 x2)
 (r41:wfS x6 x4 x7)
 (r42:wsp x2 x3 x13)
 (r43:wgw x14 x29)
 (r44:zhS x5 x4 x15 x31)
 (r45:zru x5 x16 x6 x31 x7 x17 x33 x11)
 (r46:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r47:(0<=-1+(-1)*x28+(-3)*x3\/0<=x28+3*x3))
 (r48:zga x14)
 (r49:bZV x27)
 (r50:xQB x5 x16 x20 x2)
 (r51:(0<=x10+(-1)*x5+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-1+(-1)*x10+x5+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 (r52:woo x24 x12)
 (r53:bZa x13)
 (r54:wyk x33 x11)
 (r55:wyk x3 x22)
 (r56:(0<=-1+(-1)*x2+2*x13+(-1)*x16+(-1)*x8\/0<=x2+(-2)*x13+x16+x8))
 (r57:(0<=-1+(-1)*x24+x10+x12+2*x13+(-1)*x14+x17+x9+x29+(-1)*x22\/0<=x24+(-1)*x10+(-1)*x12+(-2)*x13+x14+(-1)*x17+(-1)*x9+(-1)*x29+x22))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (ef6 jpt (l VJV) wyf FAx (l FoM) xQx (l jViz) (l (o jVi3 (q jVjt))) (l jVju) (l jXI) xWl FBM FYS VgZ VkC woe wss Fuz FW3 Vxk zcZ FCi xkr (l jxc) xgR wmc qSU qCt FS7 (l (q Xlr)) FLo xWC wtP zgQ qIY xOI FiI VpA xSD xR6 FiO zlT xSP Viu Vol (l FRm) (l jVjw) (l (o (q (quV~zkd)) (q (jVu~zim)))) (l (o (q jVK) (q qBl))) jEb (l (o (q (a (zEw~jVr~jVl) (v 2))) (q (jVE~jVc~jVS~jVH)))) (l (o (q (a (a (a (a (a (jVB~jVE) (v 6)) jVY) zky) jVM) jVd)) (q (a (a (a (a (a (a zHs (v 5)) jVQ) (v 4)) zuz) jVo) jVw)))) (l XaS) zjV (l (o (q (qin~jVJ)) (q (jV0~jVG)))) (l jVu2) (l (o (q (zPx~whA~jVr~jVA)) (q (a (a (a (v 2) wir) jVc) (v 8))))) (l (o (q (a (a (a (qcQ~jVB~jVI~whA~jVq~jVT) (v 9)) jVd) jVb)) (q (VLt~jVN~wir~jVK~jVg~jVC~jVw~jVO)))))
  (bKA 0x162c9804f68ac067f9a9650fa941ee308f0e9d0011e54688039ff55ad8e4e1ec49ea1b843c8610081251a0d8f1d6f1c8672c50e79880093e440408a1008078edc73bee8d2de7ea608bca400c98ca91a754892652700afb92d1bb8721031a7ee119801012378cf02a3c217ef4058116f2011c063417071e5390e6060303138681a0c61c0156238680c33c8a98a28b918022827a9aa09a88810090a8443fc9b7b1275caac0e792d5d460701abf2e4068424e0557ae424201a7ff27cf318fb5603533a5879707a603084c88463cbe8f97a9417102e4815f1802362eb860208ea2b0990205e0487c9804f68ac067f9a90fd7d6585e970b9d10c978d0aba41048bbd1d1c04edf15a25b071f343ee327b8ce35c02e1ca80b611bc02888ca04c3de9e1f7193dc67197007f6610de01b5fb7b65a60b808456c2308d85c319003623803c9f53d89d2c60093e3893c79bf7c5830beda306b9026ed09e40098b2e0892f61c05a5e492f1cdfb62cafb6b99e409bb7dcb8b360892f62c03908c985c3e56132040bc090ea23d)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (rL8 [JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO] JE).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uL7),(uad),(uBO),(uNg),(uAa),(uZP),(uA),(uBo),(uOx),(uCX),(uGt),(uQs),(uEf),(s 3 10 26),(s 3 13 27),(uLc),(s 3 13 25),(uA4),(uSh),(uTH),(uBq),(uCi),(uAG),(uQu),(uGV),(s 3 12 24),(s 4 11 17),(ua5),(uCw),(uac),(uWk),(uGx),(uDx),(s 4 10 11),(uCT),(uP1),(uNi),(uAV)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem uClM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x22 x10)
 (r1:0<=x23)
 (r2:wk6 x23 x22 x30)
 (r3:0<=x24)
 (r4:wiO x24 x30 x10 x8)
 (r5:bZx x24 x30 x10 x8)
 (r6:weu x24 x12)
 (r7:zfW x25 x22)
 (r8:zbD x25 x22 x8 x19)
 (r9:wdH x26 x25)
 (r10:wqK x26 x8 x25)
 (r11:woy x2 x3 x13)
 (r12:web x18 x14)
 (r13:wwQ x5 x4 x15)
 (r14:we7 x5 x16)
 (r15:web x5 x16)
 (r16:whw x17 x33 x11)
 (r17:0<=x8)
 (r18:0<=x19)
 (r19:wik x8 x19 x27 x32)
 (r20:weQ x30 x27 x17)
 (r21:wed x30 x27 x17)
 (r22:0<=x22)
 (r23:wdV x22 x30)
 (r24:wgw x10 x20)
 (r25:wdf x21 x23)
 (r26:wgY x32)
 (r27:0<=x0)
 (r28:who x27 x9 x0)
 (r29:wed x1 x9 x18)
 (r30:ww0 x30 x22 x10 x8 x2)
 (r31:whN x27 x17 x8 x2 x12 x1)
 (r32:wdf x28 x26)
 (r33:wiF x28 x3)
 (r34:0<=x18)
 (r35:0<=x33)
 (r36:wnn x5 x20 x8 x2)
 (r37:wqo x5 x20 x8 x2)
 (r38:wlJ x6 x27 x17 x21 x8 x2)
 (r39:wmP x6 x27 x17 x21 x8 x2)
 (r40:wki x4 x27 x17 x3 x8 x2)
 (r41:wk9 x4 x27 x17 x3 x8 x2)
 (r42:wj1 x7 x27 x17 x33 x8 x2)
 (r43:wjW x5 x6)
 (r44:wfS x6 x4 x7)
 (r45:wsp x2 x3 x13)
 (r46:wgw x14 x29)
 (r47:zhS x5 x4 x15 x31)
 (r48:zru x5 x16 x6 x31 x7 x17 x33 x11)
 (r49:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r50:(0<=(-1)*x5+x20+(-1)*x8+(-2)*x2+(-1)*x6+(-1)*x21+x15+x29\/0<=-1+x5+(-1)*x20+x8+2*x2+x6+x21+(-1)*x15+(-1)*x29))
 (r51:bZNs x22 x24 x13 x20)
 (r52:bZV x27)
 (r53:bZV x14)
 (r54:woo x11 x14)
 (r55:(0<=(-1)*x5+(-1)*x30+(-1)*x27+(-1)*x17+x20+(-1)*x8+(-2)*x2+(-1)*x6+x14+x29+x16\/0<=-1+x5+x30+x27+x17+(-1)*x20+x8+2*x2+x6+(-1)*x14+(-1)*x29+(-1)*x16))
 (r56:(0<=x8+2*x2+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-1+(-1)*x8+(-2)*x2+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 (r57:woo x24 x12)
 (r58:(0<=-2+2*x22+(-1)*x10+x30+(-1)*x8+(-1)*x26+(-1)*x3+(-1)*x13+x5+x4+(-1)*x15+(-2)*x16+x20\/0<=1+(-2)*x22+x10+(-1)*x30+x8+x26+x3+x13+(-1)*x5+(-1)*x4+x15+2*x16+(-1)*x20))
 (r59:(0<=(-2)*x10+(-1)*x15+(-1)*x8+x20+x29\/0<=-1+2*x10+x15+x8+(-1)*x20+(-1)*x29))
 (r60:(0<=-1+(-1)*x22+(-2)*x10+x2+(-1)*x3+x5+x4+(-1)*x15+(-1)*x16+x20+x14+x29\/0<=x22+2*x10+(-1)*x2+x3+(-1)*x5+(-1)*x4+x15+x16+(-1)*x20+(-1)*x14+(-1)*x29))
 (r61:(0<=2+(-1)*x10+(-1)*x24+x30+x8+(-1)*x21+x5+3*x2+(-1)*x6+x14+x29+x15\/0<=-3+x10+x24+(-1)*x30+(-1)*x8+x21+(-1)*x5+(-3)*x2+x6+(-1)*x14+(-1)*x29+(-1)*x15))
 (r62:(0<=(-1)*x5+(-1)*x30+x27+2*x17+(-1)*x6+(-1)*x13+(-1)*x31+2*x16\/0<=-1+x5+x30+(-1)*x27+(-2)*x17+x6+x13+x31+(-2)*x16))
 (r63:(0<=1+x22+(-1)*x10+(-1)*x24+x2+(-1)*x5+x29+x12+x16\/0<=-2+(-1)*x22+x10+x24+(-1)*x2+x5+(-1)*x29+(-1)*x12+(-1)*x16))
 (r64:(0<=3+(-2)*x24+x2+x13+x14+(-1)*x5+x16+x30+(-1)*x10+x20+x12+2*x29+(-1)*x22\/0<=-4+2*x24+(-1)*x2+(-1)*x13+(-1)*x14+x5+(-1)*x16+(-1)*x30+x10+(-1)*x20+(-1)*x12+(-2)*x29+x22))
 (r65:(0<=1+x13+(-1)*x5+x30+(-1)*x22+x20+x6+x29\/0<=-2+(-1)*x13+x5+(-1)*x30+x22+(-1)*x20+(-1)*x6+(-1)*x29))
 (r66:(0<=-1+x22+x5+(-1)*x15+(-1)*x30+(-1)*x20\/0<=(-1)*x22+(-1)*x5+x15+x30+x20))
 (r67:(0<=2+(-1)*x3+(-5)*x13+2*x29+(-1)*x5+x15+x20+(-2)*x22+x30\/0<=-3+x3+5*x13+(-2)*x29+x5+(-1)*x15+(-1)*x20+2*x22+(-1)*x30))
 (r68:(0<=-1+(-2)*x22+x10+(-1)*x3+(-1)*x18+x30+(-1)*x27+(-1)*x17+x21+x9+(-1)*x12+(-1)*x5+x6+(-2)*x29+x15+(-1)*x31+(-1)*x16+x24\/0<=2*x22+(-1)*x10+x3+x18+(-1)*x30+x27+x17+(-1)*x21+(-1)*x9+x12+x5+(-1)*x6+2*x29+(-1)*x15+x31+x16+(-1)*x24))
 (r69:(0<=1+(-1)*x22+(-1)*x2+x20+(-1)*x5+x14+x29+x16\/0<=-2+x22+x2+(-1)*x20+x5+(-1)*x14+(-1)*x29+(-1)*x16))
 (r70:(0<=(-2)*x10+(-1)*x24+x30+(-1)*x8+x2+x13+x5+(-1)*x16+2*x14\/0<=-1+2*x10+x24+(-1)*x30+x8+(-1)*x2+(-1)*x13+(-1)*x5+x16+(-2)*x14))
 (r71:(0<=(-1)*x24+x12+(-1)*x20+x21+x8+2*x2\/0<=-1+x24+(-1)*x12+x20+(-1)*x21+(-1)*x8+(-2)*x2))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 36 (b 18 (b 9 (b 4 jVu3 (b 6 (b 5 FAx (l FoM)) (b 7 xQx (b 8 XeJ (l VWA))))) (b 13 (b 11 (b 10 jMZ (l jXI)) (b 12 xWl FBM)) (b 15 (b 14 FYS VNU) (b 16 VgZ (b 17 VkC woe))))) (b 27 (b 22 (b 20 (b 19 wss Fuz) (b 21 FW3 Vxk)) (b 24 (b 23 zcZ FCi) (b 25 xkr (b 26 (l jxc) xgR)))) (b 31 (b 29 (b 28 wmc qSU) (b 30 qCt (l (o (q (jPt~jVD)) (q (jPt~jVA~jV8)))))) (b 33 (b 32 FS7 FLo) (b 34 xWC (b 35 wtP zgQ)))))) (b 54 (b 45 (b 40 (b 38 (b 37 qIY xOI) (b 39 FiI VpA)) (b 42 (b 41 xSD xR6) (b 43 FiO (b 44 zMC zlT)))) (b 49 (b 47 (b 46 xSP Viu) (b 48 Vol (l FRm))) (b 51 (b 50 (l jVjw) (l (o (q (jVE~jVS~jVA~jV8~jVQ~jVx~jVM~jVd)) (q (a (a (a (a (a (a (zEw~jVl) (v 8)) jV7) (v 6)) jVW) jVo) jVw))))) (b 52 (l (o (q (jVO~jVp~jVL~jVl)) (q (zzp~jVf~jVk~jVS)))) (b 53 jEb zl5))))) (b 63 (b 58 (b 56 (b 55 (l (o (q (zwu~jVK)) (q (jVG~jVq)))) (l (o (q (jVE~jVy~jVm~jVg~jVS~jVA~jV8~jVQ~jVK~jVd~jVc)) (q (a (a (a (a (a (a (zEw~jVa~jVX~jVT~jVl) (v 8)) jV7) (v 6)) jVq) jVw) jVr))))) (b 57 (l (o (q (a (a (a (a (a (a (v 8) jV7) (v 6)) jVY) zky) jVM) jVd)) (q (a (a (a (a (zj1~jV8~jVQ) (v 4)) zuz) jVo) jVw)))) (l XaS))) (b 60 (b 59 (l (o (q (a (a (a (a (a (wh9~woi~jVD~jVa~jVA~jVs~jVP~jVk) (v 5)) (v 4)) jVo) wjk) jVS)) (q (a (a (a (a (a (a (a (a (a (a (a (a (k 1) wlj) jVB) jVy) (v 8)) jVV) (v 3)) jVL) jVE) jVY) jVM) wiR) jVl)))) (l (o (q (wfP~jVo~jVA~jVS~jVd)) (q (a (a (a (jV2~wgg~jVM) (v 8)) jVl) jVw))))) (b 61 (l (o (q (a (a (a (a (a (a (a (a (a (zzp~wfP) (v 2)) jVP) (v 5)) (v 4)) jVo) jVr) jVS) jVK) jVd)) (q (a (a (a (a (a (a (a (a (jVO~wgg~jVH) (v 3)) jVE) jVY) jVM) jVc) jVl) jVq) jVw)))) (b 62 (l (o (q (a (a (a (a (a (a (a (a (jB6~jVp~jVa) (v 8)) jVx) (v 5)) zpa) jVQ) jVK) jVd) jVM)) (q (a (a (a (a (xUQ~jVf~jVy~jVA~jVW~jVE~zxP) (v 6)) jVq) jVw) jVo)))) (l (o (q (jVE~jVy~jVX~wkN~jVQ~jVk~jV1~wiR)) (q (a (a (a (a (zEw~jVa~jVm~wjq) (v 6)) jVL) jVt) wjk)))))))) (b 67 (b 65 (b 64 (l (o (q (a (a (a (a (a (zRy~jVD~jVp) (v 2)) jVE) jVd) jVI) jVc)) (q (a (a (a (a (wh9~jVb~jVB~jVf~jVH) (v 5)) jVw) jVN) jVr)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 3) woK) (v 2)) jVL) jVK) jVE) jVc) jVa) jVD) jVS) jVI) wuL) jVb)) (q (a (a (a (a (a (a (a (a (wmT~wpd~jVH~jVk~jVq) (v 5)) jVr) jVy) jVB) jVl) jVN) zdo) jVO))))) (b 66 (l (o (q (a (a (qTH~jVE~jVa~jVb~jVS) (v 6)) jVd)) (q (a (a (a (a (a (a xZt (v 5)) jVy) jVO) jVl) jVQ) jVw)))) (l (o (q (a (a (a (a qf4 (v 5)) jVo) jVy) jVl)) (q (jVb~jVE~jVM~jVa~jVS)))))) (b 69 (b 68 (l (o (q (a (a (a (a (a (a (a XfU (m (-5) jVL)) wuL) jVE) jVM) jVS) wlj) jVa)) (q (a (a (a (a (a (a (a Xl0 (m 5 jVL)) zdo) (v 5)) jVo) jVl) woi) jVy)))) (l (o (q (a (a (a (a (a (a (a (a (a (Xdd~jVB~jVP~jVn~jVa~jVm~jVg~jVW) (v 9)) jVN) jVE) (v 6)) zdo) jVM) jV1) jVr) jVf)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (woi~jVD) (v 3)) jVZ) jVy) jVX) jVT) jVx) jVC) jVI) (v 5)) jVQ) wuL) jVo) jVt) jVc) jVp))))) (b 70 (l (o (q (qEW~jVH~jVS~jVE~jVK~jVd~jVc)) (q (a (a (a (a (a (a xmi (v 2)) jVl) (v 5)) jVq) jVw) jVr)))) (b 71 (l (o (q (a (a (a (a (a (wfP~jVp~jVa~jVA) (v 2)) jVL) (v 5)) jVr) wiA)) (q (a (a (a (a (a (a (jV2~wgg~jVf~jVy) (v 8)) jVH) jVk) jVE) jVc) wiI)))) (l (o (q (a (a (jVp~jVI~jVl~jVW) (v 8)) jV7)) (q (qFf~jVN~jVS~jVx~jVA~jV8)))))))))))
  (d 50 (bKB 0xc0d4d008d8aa2d8ace06923972a24f444c4e9e049f200b09e020d01060d08b481004140923485001e0f822b4352c023772ff08b2720eec4c53084c53b07c79d0c8ce55bc087c05817358e6108d6b84073a0114f9ad2003012130880ee0f3c173b314214e0247346200b83c97c70e441d9f2f1139bb0040920d06c0e2821d) (d 56 JG (d 2 (bKB 0xd420ac68a307f0f3193efce05a9c805c02c268f809d6822e2d2605237abe3c015e214159e06cb0d497909280972d3405091970b00ec0eb2287d1ecfb8629803605951f2045c4b00a234201201d81d567d7e3e7af958cc3d09b2e194cc65dc27cba640945ec8a13) (d 52 JE (d 53 JF (d 54 (bKB 0x3c728458273ab1f008352a524cae2044cb15a3980816ef8f4f01514cd1d1948d8a0c720a58ca2fcfc52d80f4391392fb3b0d0d241347f3dfa936378e3691484ce086af83953f50563594fc1189093f072257bc81842a73b5741813a8194380dd4e2f8c3c8cf4e9f661faf42d746151184422c4f8a9e25274725ea6481b27da3587a3d26df1eab3d9af845da8fe82edf27f3f0f0f26f0b723633f882ff46f6c0424bc4420b78d300043843d1c45618a14e19c40b4207d42025c10866d030d2bd4ac58c009abc40d226d13680a28f8e2b67b9eb9a5047c66f40534495db4f98448d4cb34b32c1611852891b84770b3812e59c32093119a13c0f1828fc2024d322f790f9067c98935bcef21f99bd934f2566a1a034d95d856722a7b443ef6b0345ec301834576917816823342e01e0a18e0732a28d0652c088c403f50141405028860a48d29500aaa20c9403643f03055a1d0d0105055080b57088ad103c1f19148c2540452180e0868a29131a081c40680341404a00280140a1816c44a55a1280034006903514090c28c0160fe8b420e886561ee6f4830fa8307519858330580b02ca01712ba152c00eb8480d50209dc5b4d137f07535b383375a25a074647483c624a315fd4310c651fcc3c08c08c48c5d4bd462402d06860520389d0fbedf93879bf87747afbe927b1b9e78a67d1a26be2ac2f88f11e4ddc043f5534377beaeaa65b9a6ef05a08cd0b8071410109efceb3f7aafec21fa72d9a9bf42d2a0a9bc20faea84a3d4a36bf0a8aa5f0945c09391981280e15186f7c799edbfef41de616f059e9c8746d060183f12c3f07c1f3ec4f6d59e9b9fc862189f08fdecf70127233a2b81e742d89b93110c91162072c15264b110245a153002837e783163ae7a8df5d51a57e6ad4d70964645cdc2c2cbe678551702d0c2f8c19395b4f96be0906710cf5e4f9f4d46f8978bd257599e8c535ce038df318db445f9c657838ff3241c0a3919611c0eb9898544f3aa0bd289462f809d87c25cf26f184981497d83d397a8e539e4611aeeb9232c8292ea4c84b483d423c66d190b60342b91e14c4c4c09848a1115052ec2a0903a4f1410be79f4ff1fac78134085a70561392e90034e78214bc5580b88f2974ff4fedfc98d3c8508089c9bc6454ac7907ecbc08fbce4039490a06e07b242430187ec08c239) (bKB 0x33302a14f8b026dc86019c36969624402e7c26f1e6a97d67012afe2a00c99fd66e7f9f18e1831e604c176759c330cdd0ab1b9e9e91be33d79127697f03f9bbc1e464752bd13ee8d94c223a08da9b4d9475762da3640a214241501e20b1ec10840da22e20243694b33c85202097c8f67d4cbb009a802512e11c031271410d1f67acf6453006413440871c81151580411a1409c0ef4b3b6b85795bd7a380f8278dba681ae9c6ec470473711802b719bcfb01a43847247259ab5b11b31814024322b01f8609bccf5541f4d1252f82a43e145241b661e0268f887e0c84098630e2420200882c600391717b7a8e7ba5f86344f6e129332604095a7b0f46a9d0e5c47a5ab80d61fae3f323ce70478726e1899732604098023f2ca844872e22d41701a41d60efc741fe3e0cf0d0598ef878ecf64f1a11cf69ca565432349a4d37cff8a583d7fabe9fd3f84b321fe1c1cf38b3f33309092516288a2496e413ee90938a3074f7846054f1d051634f8a4a0f73849834e8809f2a34c01c77880c9f4c9635f6fc8261e0bea44bc83dd44020b89e4314427139cdc1c2e2f919c07ee776787c8ad7fe9d3f4f5e3353c01dc3f1dc3b0eee18ecf2f5aeef01c113b63f7c07092170fc0ee504148ef6f88d49ed3f52e7dcdb1e22daf23ca44a27f272e65c2584b29c51728f634be0a979749c50b014824322a81c53df84530e7b9e9f7c0d7c60d5512724da7b9dc361b29d1b481bee9be12bee93ab6020c46684b03aa11000c4aa181ce148108411061324729a98b73821a1a905edfb242430187fc75f1a9b067b19501d94c1ec7145532c75768aa61a80e414261901c51640031cc05980a80f012116045480883e03f9451b49085c85d041803e43ecc05445b00486bdedf62e969eeae2ef960b2f0000ee9a2270b39e30b07eea2ce030090b072078bf9e507bd78a30f0797ae79a40b2bb299ca116f89bfc90e320924a672be809311961100ebb05e5e1823d1c4793906032443c28cd8c168a0552aa809e50019b3c6a794d61cdc0e170b8b0e5c882b5da1241adc92e311bb5c4924de03663881e0fa7f8fce5c5ab4e0c0a2007c792049c58030c0c9052076056114958157e7d3e7a127ae5a087a137074642c3574a6a13f1740a97e45)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (rL8 [JP,JQ,JE,JR,JS,JT,JU,JV,JW] JP).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uAa),(uIY),(uCA),(uR),(uA),(uPp),(uJU),(uC8),(uAA),(uGC),(uML),(uBO),(uHg),(uIZ),(uI),(uB0),(uEH),(uBW),(uUx)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 6 4 5
theorem uClN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x22 x10)
 (r1:0<=x23)
 (r2:wk6 x23 x22 x30)
 (r3:wiO x24 x30 x10 x8)
 (r4:bZx x24 x30 x10 x8)
 (r5:weu x24 x12)
 (r6:zfW x25 x22)
 (r7:wvy x25 x22 x8 x19)
 (r8:zbD x25 x22 x8 x19)
 (r9:wdH x26 x25)
 (r10:wqK x26 x8 x25)
 (r11:woy x2 x3 x13)
 (r12:web x18 x14)
 (r13:0<=x5+x4+(-2)*x15)
 (r14:wwQ x5 x4 x15)
 (r15:web x5 x16)
 (r16:whw x17 x33 x11)
 (r17:0<=x8)
 (r18:0<=x19)
 (r19:wik x8 x19 x27 x32)
 (r20:weQ x30 x27 x17)
 (r21:wed x30 x27 x17)
 (r22:0<=x22)
 (r23:wdV x22 x30)
 (r24:wgw x10 x20)
 (r25:wdf x21 x23)
 (r26:wgY x32)
 (r27:0<=x0)
 (r28:who x27 x9 x0)
 (r29:wed x1 x9 x18)
 (r30:whN x27 x17 x8 x2 x12 x1)
 (r31:wdf x28 x26)
 (r32:wiF x28 x3)
 (r33:0<=x18)
 (r34:0<=x33)
 (r35:qbX x5 x20 x8 x2)
 (r36:qvm x5 x20 x8 x2)
 (r37:wlJ x6 x27 x17 x21 x8 x2)
 (r38:wmP x6 x27 x17 x21 x8 x2)
 (r39:wki x4 x27 x17 x3 x8 x2)
 (r40:wk9 x4 x27 x17 x3 x8 x2)
 (r41:wj1 x7 x27 x17 x33 x8 x2)
 (r42:wfS x6 x4 x7)
 (r43:wsp x2 x3 x13)
 (r44:wgw x14 x29)
 (r45:zhS x5 x4 x15 x31)
 (r46:zru x5 x16 x6 x31 x7 x17 x33 x11)
 (r47:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r48:bZa x13)
 (r49:bZV x14)
 (r50:bZMl x22 x17 x11 x27 x30)
 (r51:(0<=1+(-1)*x5+(-1)*x27+(-2)*x17+x20+x8+x2+x6+x14+x29+x16\/0<=-2+x5+x27+2*x17+(-1)*x20+(-1)*x8+(-1)*x2+(-1)*x6+(-1)*x14+(-1)*x29+(-1)*x16))
 (r52:bZV x27)
 (r53:(0<=-2+x5+(-1)*x16+(-1)*x20+x2\/0<=1+(-1)*x5+x16+x20+(-1)*x2))
 (r54:(0<=1+x2+4*x13+(-1)*x5+x8+x6+(-1)*x27+(-2)*x17+x15+x29\/0<=-2+(-1)*x2+(-4)*x13+x5+(-1)*x8+(-1)*x6+x27+2*x17+(-1)*x15+(-1)*x29))
 (r55:wmN x12)
 (r56:(0<=(-1)*x15+(-1)*x30+x27+2*x17+(-1)*x8+(-2)*x2\/0<=-1+x15+x30+(-1)*x27+(-2)*x17+x8+2*x2))
 (r57:(0<=-1+x15+(-1)*x16+x8+(-2)*x27+(-3)*x17+(-2)*x22+x21+x9+(-2)*x3+x6+3*x2\/0<=(-1)*x15+x16+(-1)*x8+2*x27+3*x17+2*x22+(-1)*x21+(-1)*x9+2*x3+(-1)*x6+(-3)*x2))
 (r58:(0<=(-1)*x22+x2+2*x13+(-1)*x16+x21+x6+x14\/0<=-1+x22+(-1)*x2+(-2)*x13+x16+(-1)*x21+(-1)*x6+(-1)*x14))
 (r59:(0<=(-1)*x10+4*x13+2*x14\/0<=-1+x10+(-4)*x13+(-2)*x14))
 (r60:(0<=(-1)*x27+(-2)*x17+x14\/0<=-1+x27+2*x17+(-1)*x14))
 (r61:qfJ x27 x17)
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (efAA jpt wv8 (l VJV) FAx (l FoM) xQx XeJ (l (q jVjx)) (l VWA) jMZ (l jXI) xWl FBM (l (q (xX7~wiq))) FYS VgZ VkC woe wss Fuz FW3 Vxk zcZ FCi xkr (l jxc) xgR wmc qSU qCt FS7 FLo xWC wtP zgQ (l (q (xTj~jVl~wf8~wmr))) (l (q (FE6~jVS~wgA~wtK))) FiI VpA xSD xR6 FiO zlT xSP Viu Vol (l FRm) (l jVjw) zjV zl5 (l (o (q (qf4~jVg~jVJ~jVm~jVy)) (q (jVb~jVT~jVG~jVX~jVa)))) (l (o (q (a (a (a (a (a (a (qpE~jVm~wjq~jVS) (v 8)) (v 2)) (v 6)) jVK) jVd) jVc)) (q (Vws~jVX~wkN~jVl~jVA~jVH~jVQ~jVq~jVw~jVr)))) jEb (l (o (q (a (Vws~jVr~jVl) (v 2))) (q (qpE~jVc~jVS~jVH)))) (l (o (q (a (a (a (a (a (a (xvz~zuz~jVE) (v 8)) (v 6)) jVm) wjq) jVM) jVd)) (q (a (a (a (a (a (a (a (xWF~zky) (v 5)) jVA) jVQ) jVX) wkN) jVo) jVw)))) qwm (l (o (q (jVo~jVy~jVX~wkN~jVA~jV8)) (q (a (a (qIi~jVa~jVm~wjq) (v 8)) jV7)))) (l (o (q (a (a (a (a (a (a (a (a (a (qIi~jVr) (v 8)) wxt) qfZ) wlj) jVW) (v 9)) whD) (v 6)) zpa)) (q (jVo~jVc~jVA~wvm~zVg~woi~jVx~jVC~wj3~jVQ~zxP)))) (l (o (q (a (a (a (a (a (a jVb (v 2)) whA) jVr) jVW) (v 6)) jVK)) (q (qf4~jVH~wir~jVc~jVx~jVQ~jVq)))) (l (o (q (jVD~zuz~wiA)) (q (zss~zky~wiI)))) (l (o (q (jVm~wjq~jVK)) (q (xtW~wkN~jVq)))) (l (o (q (jVm~jVg)) (q (xtW~jVT)))))
  (d 46 (bKC 0x60d18846a2010a325ef6f9bf06e0dd37df52a60cbe893f4c2f3c6e318307e990104232a1b83eca889473dbcdf3469377568d4298336ebca93f431924bb807211940c01dd34214e9daa133a64e4c0e8e0f478e7c4000d0807c8ed80984ade2ce380380281f200a145857681206114281103d0252020c389880b1b1091a0088bc003cce3f5f0c4fa9ac8015307b4d2e5778022a64f0122fab50a1a3e3f3381e8f07d8f1e8037a7d6021fc0421f51f8fe73c0fa3e0fdcf1f482983cd413eb82400df0152b9417cfc5dc62f3e5e75a12d85f78f8cac434b632e06189950b81dd902b6164414e600393f50428419ddc390c0c7cbfc3f89e27b3ebc480bfc7c3434c4268443452973f8747129a0708e3e1e71784b19ce70fce75185f40d1f8f873b900d091e9d843f802a6f6280880317aa63dfa3cc60faea138b04b949a34e840b701107c815b01033252021200244e09353104cc33bb9c2ee3261cf8306824001146bf268108f8ba36226920e2cc107671f260f22a40ac50908a62bc54901e1732dc7e6705cc6b42bc0d46a6946bf2340803c20a3c6f1bd98f5acaa688109bae868082142011038249) (bKC 0x268c590c989ec8929e9483ed1a091e43ddbb01120188484029079c3d4274a19811989edc2805a7c127462c9b2a1ecaf5095cc60b7204971c8d3af90391e53c7a20d7bf78e4fac72c51fc8009804735004f2e082e4f014cbb5efb8c9ee338c7e401bcfe5c21fc03b1f008e84e2043fc3e3d0d7bf78e4fac72c51fc800980473d000f2e0f93c0510f008e84e2043fc26993c7dc64fb4b3460d205a67ee9c038ee0921f))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨r15,r16⟩,⟨r17,r18⟩⟩,⟨⟨r19,r20⟩,⟨r21,r22⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,r30⟩⟩⟩⟩⟩,⟨⟨⟨⟨r31,⟨r32,r33⟩⟩,⟨⟨r34,r35⟩,⟨r36,r37⟩⟩⟩,⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨⟨r46,r47⟩,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,r61⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (rL8 [JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo] JX).get (rL8 [(uP),((fun t=>jU (t%268435456) (t >>> 28))),(uIf),(uGt),(uKm),(uSr),(uCw),(uCx),(uB0),(uOA),(uAd),(uGV),(uAC),(uBg),(uZ7),(uBV),(uJZ),(uA9),(uQ9),(uaH),(uCP),(uQc),(s 3 9 27),(uL7),(uDl),(uDK),(uD),(uJW),(uCQ),(uMf),(uMi),(uFA),(uF3),(uMH),(uLd),(uZb),(uIV),(uP5),(uCX),(uID),(uIB),(uEh),(uHR),(uSZ),(uC8),(uHF),(uAx),(uAB),(uLg),(uAw),(uDs),(uF),(uCT),(uYa),(uEx),(uE2),(uBX),(uP7),(uS5)] (uP)).get (uP) 7 5 6
theorem uClO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x22 x10)
 (r1:0<=x23)
 (r2:wpb x23 x22 x30)
 (r3:wk6 x23 x22 x30)
 (r4:0<=x24)
 (r5:wiO x24 x30 x10 x8)
 (r6:bZx x24 x30 x10 x8)
 (r7:weu x24 x12)
 (r8:wzr x25 x22)
 (r9:ze5 x25 x22 x8 x19)
 (r10:wyq x25 x22 x8 x19)
 (r11:wdH x26 x25)
 (r12:wye x26 x8 x25)
 (r13:woy x2 x3 x13)
 (r14:web x18 x14)
 (r15:wwQ x5 x4 x15)
 (r16:web x5 x16)
 (r17:whw x17 x33 x11)
 (r18:0<=x8)
 (r19:0<=1+x19)
 (r20:wik x8 x19 x27 x32)
 (r21:weQ x30 x27 x17)
 (r22:wed x30 x27 x17)
 (r23:0<=x22)
 (r24:wdV x22 x30)
 (r25:wwq x10 x20)
 (r26:wyB x21 x23)
 (r27:wgY x32)
 (r28:0<=x0)
 (r29:who x27 x9 x0)
 (r30:wed x1 x9 x18)
 (r31:whN x27 x17 x8 x2 x12 x1)
 (r32:wdf x28 x26)
 (r33:wiF x28 x3)
 (r34:0<=x18)
 (r35:0<=x33)
 (r36:wnn x5 x20 x8 x2)
 (r37:wqo x5 x20 x8 x2)
 (r38:wlJ x6 x27 x17 x21 x8 x2)
 (r39:wmP x6 x27 x17 x21 x8 x2)
 (r40:wki x4 x27 x17 x3 x8 x2)
 (r41:wk9 x4 x27 x17 x3 x8 x2)
 (r42:wj1 x7 x27 x17 x33 x8 x2)
 (r43:wjW x5 x6)
 (r44:wjW x6 x5)
 (r45:wfS x6 x4 x7)
 (r46:wsp x2 x3 x13)
 (r47:wgw x14 x29)
 (r48:zhS x5 x4 x15 x31)
 (r49:zru x5 x16 x6 x31 x7 x17 x33 x11)
 (r50:0<=-4+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r51:bZV x14)
 (r52:bZV x27)
 (r53:zga x9)
 (r54:woo x24 x12)
 (r55:(0<=-2+(-1)*x10+(-1)*x24+(-1)*x27+x17\/0<=1+x10+x24+x27+(-1)*x17))
 (r56:(0<=-1+(-1)*x30+x10+x2+x29+(-1)*x31\/0<=x30+(-1)*x10+(-1)*x2+(-1)*x29+x31))
 (r57:(0<=1+(-2)*x30+2*x10+x6+x8+2*x2+2*x29\/0<=-2+2*x30+(-2)*x10+(-1)*x6+(-1)*x8+(-2)*x2+(-2)*x29))
 (r58:bZV x16)
 (r59:(0<=-3+x5+(-2)*x16+2*x10+(-1)*x20+(-1)*x18\/0<=2+(-1)*x5+2*x16+(-2)*x10+x20+x18))
 (r60:qjE x5 x31 x16)
 (r61:zeo x13 x14)
 (r62:xiN x33 x11 x27)
 (r63:(0<=-2+x22+(-1)*x3+4*x13+(-1)*x15+(-1)*x30+x6+x29\/0<=1+(-1)*x22+x3+(-4)*x13+x15+x30+(-1)*x6+(-1)*x29))
 (r64:(0<=-2+(-1)*x24+x30+(-1)*x8+x12+(-1)*x16+(-1)*x27+(-1)*x17+x9+(-1)*x2\/0<=1+x24+(-1)*x30+x8+(-1)*x12+x16+x27+x17+(-1)*x9+x2))
 (r65:(0<=-1+4*x13+(-1)*x14+x29+(-1)*x22+x10\/0<=(-4)*x13+x14+(-1)*x29+x22+(-1)*x10))
 (r66:(0<=1+x5+(-1)*x4+x15+(-1)*x30+x8+2*x2+(-4)*x13+x14+x29\/0<=-2+(-1)*x5+x4+(-1)*x15+x30+(-1)*x8+(-2)*x2+4*x13+(-1)*x14+(-1)*x29))
 (r67:(0<=x8+(-1)*x27+x10+2*x2+x6+(-1)*x17+x29\/0<=-1+(-1)*x8+x27+(-1)*x10+(-2)*x2+(-1)*x6+x17+(-1)*x29))
 (r68:(0<=-3+(-1)*x15+x10+x21+(-1)*x8+(-1)*x2+x27+x17+(-4)*x13+x14\/0<=2+x15+(-1)*x10+(-1)*x21+x8+x2+(-1)*x27+(-1)*x17+4*x13+(-1)*x14))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 34 (b 17 (b 8 (b 4 (b 2 XaT (b 3 (l (q (VNs~jVa))) (l VJV))) (b 6 (b 5 wyf FAx) (b 7 (l FoM) xQx))) (b 12 (b 10 (b 9 (l (q (VOo~zGC))) (l (q (jVu4~jVh)))) (b 11 (l jVu5) jMZ)) (b 14 (b 13 (l jVu6) xWl) (b 15 FBM (b 16 FYS VgZ))))) (b 25 (b 21 (b 19 (b 18 VkC woe) (b 20 xpL Fuz)) (b 23 (b 22 FW3 Vxk) (b 24 zcZ FCi))) (b 29 (b 27 (b 26 jqX FFe) (b 28 xgR wmc)) (b 31 (b 30 qSU qCt) (b 32 FS7 (b 33 FLo xWC)))))) (b 51 (b 42 (b 38 (b 36 (b 35 wtP zgQ) (b 37 qIY xOI)) (b 40 (b 39 FiI VpA) (b 41 xSD xR6))) (b 46 (b 44 (b 43 FiO zMC) (b 45 zq7 zlT)) (b 48 (b 47 xSP Viu) (b 49 Vol (b 50 (l FRm) (l jVu7)))))) (b 60 (b 55 (b 53 (b 52 zl5 jEb) (b 54 (l XcA) (l XaS))) (b 57 (b 56 (l (o (q (XnV~jVp~jVm~jVT)) (q (xuR~jVf~jVX~jVg)))) (l (o (q (a (a (a (qUR~jVB) (v 2)) jVd) jV1)) (q (FKj~jVH~jVw~jVt))))) (b 58 (l (o (q (a (a (a (a (a (a (k 1) zay) wgg) (v 6)) (v 8)) jV7) wuL)) (q (wh9~wsQ~wfP~jVQ~jVA~jV8~zdo)))) (b 59 zSb (l (o (q (VZo~wjk~wgg~jVl~jVn)) (q (FcI~wiR~wfP~jVS~jVZ)))))))) (b 64 (b 62 (b 61 (l jVu8) (l (o (q (jVk~jVK)) (q (zM5~jVq))))) (b 63 (l (o (q (qin~jVJ~jVm)) (q (jV0~jVG~jVX)))) (l (o (q (a (a (xmi~jVP~zuz~jVo~jVy) (v 6)) jVd)) (q (a (a (a (a (a (a qEW (v 3)) zky) jVM) jVa) jVQ) jVw)))))) (b 66 (b 65 (l (o (q (a (a (wh9~jVp~jVa~jVA~jVI~jVr~jVm~jVg) (v 9)) jVH)) (q (a (a (a (a (a (a (a (qgE~jVy) (v 8)) jVN) jVc) jVX) jVT) jVC) (v 2))))) (l (o (q (jV2~zuz~jVq~jVd~jVb~jVB)) (q (zky~jVK~jVw~jVO~jVD))))) (b 67 (l (o (q (a (a (a (a (a (a (a (a (a (k 1) (v 5)) jVY) jVM) jVy) (v 8)) jV7) zky) jVK) jVd)) (q (a (a (a (a (a (a (a (a (wh9~jVE) (v 4)) jVo) jVa) jVA) jV8) zuz) jVq) jVw)))) (b 68 (l (o (q (a (a (a (a (a (a (v 8) jVm) jVB) jV7) (v 6)) jVg) jVd)) (q (zj1~jVX~jVD~jV8~jVQ~jVT~jVw)))) (l (o (q (wh7~jVo~jVB~jVW~jVA~jVH~jVX~jVT~zky~jVK)) (q (a (a (a (a (a (a (a (a (a (k 2) jVM) jVD) jVx) (v 8)) (v 2)) jVm) jVg) zuz) jVq)))))))))))
  (d 49 (d 43 (bKD 0xb4d8dcf018e908e4cc0cd50c59c80660835a8f28f00f821b09f2a380fb3e6da53785b84a94b429f8a5384136fc1e6391f9bcce1775a07e5d0986837af91603c3780bdc9059e54e2acf0479179e00697e058578bc3621031bd0643060bc95033301806032cc02043628130180c63a8603d5b830cf58a8267b0ac22d86620c8299840a6a8278982604812a0027241fbb1684eff8b8e20502040090d8a00f17eb1934751cb8b85a59b82947568fa914c8f93968e4d8b3a9140d15f1a6353916d2ba53463485ce042abae96fa2a3c013a9daa119819c8eebb5249283cb152b8e8661a0d0d4b01a4f5d7e4506874d30528649f5fa23c39c7e0474779b898e2e17212c586e8e498617562171bb6422249b0ed2e0418ff5889129cd7319c3f11e474fc2357d473e44a909e488d52d9123ccc277ed27d004247afdcfdf1a9eaf1f8bcd657899ee7e34896c9248cd4205a3d1ffd4b786e876606842eba6dc67de56570df635182ca28c11ae8844b2383cb4c91192db24125959808311991141fb3cdc5ab1e2359426397427104a9bd7ea0111fe107af6db9bf2d27ae51c70eb44175cc1933094aea1cbb6a1499bc333bbf3a5ab0e1ca9382b65c052ac5876ebd278446f02948123b5e0481e6d8c85018180b1010c801433996678747a18140ab10018ec0d0455f747c34f5401544b3c300464c104683c20078fc63b5f190f7a2198028b69e980230f0903080c98520f1090287e0140a2a12a140a2130c0608044630c564100c86c8a600d0be3f9cf98c8fb2797000783cc6b4793e6022c65f01395c8bc29537bc92613b2247c89428811bb36a8c882249ec0564f5f41f6f108873484470b0494162be00609a120941ee030fc345144506df8463e9f4d084523e086f087a8980408627c02b239ccbf4db97fe6384be4707bd33ee7f4052e0b8d903129f66e5a5c5727276051c90a0860f7e1a246053eb9e2e2f64f07ae00d9e166720555c5e08ac241fbeb9e2e2f64f07ae00d9e16274bab8bc1158463717c5eaf5baecd762f0599d3ce334b9e582cd9b1a8d4667989dc5b307012150f41ef43028147a737bc91253b24e44a14408dd9b53a841124f602817bf3de448ec9c4b80dcc98d417c034271814fe2eff1c9f18e4f8e92001b2a913c004d9e084e540a43efe2eff1c9f18e4f8e92001b2ae2649b3c109ca81385dfd67dc39f061c9b87448001ba344c0e8f05f4018848482d07a52048ed781207025f) (bKD 0x199b1d1f8316a181a10542ddc7c797841b555052681546f181e52f5254f121047020a484c3607aa477967b6b652222b2aa334aa796160a0ab6004aaed922ef973722030090c87c0f885a386c29184734860346c483ed7b8006025241183d48d5a6e8606788480a5c51c38e541eb0a01133108dc58f22602091b0005d780be6e6f7eb19b9978d8fcfad87b4af9f8c21188c24f57dc63d70f7f51c481bcbc4d9e3b910716d510518159173de4701e93bc4235a35b3826582fa5dc98267095a25a85126b0030cd090580f4d711b38f5a34484299e91bd78f12dd180bcf0959e5a9b7cc60b0f7d427412e52e5c684ab0100ddf8f48f3c4c41e654a4d0a7e28a7081b1f1a6c2553a51af030280c5431b7e11583fb001278017e3089c3e100185a7d601547cc4c5bb960d583660519b160c5b4082c0208b83413d40062d127cf3e24c228f0f478e7c4000d0807c0ed80b920510f2ab1fb7d1f1867a64d97000e3861a68d93e30081fcbb01491c7f3ef8c311eb4c9200616f4cb0043c34c0228391705a68b2ff8da49692c3f891b5b2513421b21012f10511c8caf0484dc51440ddff0c194778e5ffbb4a067370b10a84867c20884fb45a160b1f002162b36185bfed5e26a810623342483d4778e5ffbb4ce67370b10a84867c20884fb45a160b0b4780116958da2d3c30b7fdabc4a7020c46745007946784fc74784bb0b00f020d4d200c298b4fdca9a771709ab845d8406ef7332fa6d97fcc612f230e937c20804f70204489c6e55f7227409312120e01fc8ad1f4eba88d6388608b8037495e04b11e359e5791cefc1e18bbdfbde30d3d50054334b1cb00464c1046840220795431b7cc48eda0883d04bb15b8a14114da6534028c8cb05c0f12283034bb9b7c2c3c4c3db4174909b450e50a5d4254e8814b9d08309a4dbe31471cfa4538147a4575e8914028c90884e0f18144b36f84982c3f6090802e82dea91a80236a2c09dbe844e74c0066b99024d)) (d 55 Jg (d 51 JX (d 65 (bKD 0xc30f4190cf90452f4fd5df3d7c769d1d962684b9b1224488b58018848442c07ac08adbe7ec429190e202826284ce026183faf7a75ec7be71cf27d71fcf83d120010756d1243012e9e19f20ac0a525315f3e19ed5464a09593491e2e234a26490404f9f7f3bf3191f6758fc8018c2101c98000d0f3011212f80af2ef5ad0f01818591898da580408091a9144020c79e3bfd664c3b9331523ccf209261060a408109b6915603945098660f7213b8f738d1e79c17bc822e58325e963190a474e84607189950c41ef913360cd8b1c9c1020c3a20ae1da1ac344a2269590a118918217f0c82dd4365202221824141050ced6c46180c0c2c8c4c6d2c04268d4c42222115de12215860513e47eeff09e93c38fd998fb8f40413497935c9121c5326f1050ac35b793e47eeff09e93c38fd998fb8f40413497923c90904ba64de20a1586d6f9a6fde9ce8984818f6898494959993031349896f921220263d2c3330decf98e5ddf68a389673b28465b34353dc7c24371c714723ce00e4142c1b03c31f158e8779c72f8d11cb0d01c8d71160991cb2f5e8026afb98631115836418890623808c404a10880c47008aaeacc02bd80e070c81846070b018430746822c6070b2f4615d3c6b47020414682141231c8b24240830949822a3ab4c8ddc793132ae1d144c9c25104d1f460ac847ccad19414f52c066f77c72e0d0d4c2f465e697a78c0005bf5ec3c1444a34200788028f00e0f0b0c41e270847d2d0582c0c9ea5304f3f623f) (bKD 0x42362d3839352b43034834625e3c70e50d15205012128e050f01ee448a7844605bd7885b154c42baa1776c04a11cfc0942c18189ea3f921a8a2823d33e039050b0680f060c862ce4033005a947947807c10994f951c07d9e66c375c1049a512e024fa304d041297e08025241383ce8a8ae0224201042c109120454434cae18411788dd9eee16610ba784a4397c6894d5f1eb33408c7e0c4f1bc618af320f5411832136f88b00ef3e29f8db88d3ae238dbd71ca38b9cf92ed2aab0820ae7b32a05c470c6043c060c164c263c96020502340ca453008aeec08780c182c984c792c080a049948a201063c1a18a186df39452cd2aa090a8e022781f495f11b0250bb4182fde3cf0a242d922d2991e8829f424b194081029b765e063c730bf72e90e45f4964c8a29266606019b6b98a620720a120b81e6419a9b1e91cf9e6cc34d38a8f9e0980e001b68a48144284c2707ad064fbe8aa387c4e3f13952b5385576ab3e8ab06251455ae18607e2efd4c622079bf13efa2a8e1f138fc4e54ad4e155daacfa2ac18945756b86001f8bbf531a80f37e726fd698c50b9414cd08d2cf818309b080000c95f930166dcc9b3cdc59843c47e5098e5d09c412a4f6fa80467f6233)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (rL8 [Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8] Jp).get (rL8 [(uMS),(uPw),(uWo),(uSr),(uPx),(uJ),(uJg),((fun t=>jU (t%268435456) (t >>> 28))),(uS5),(uaz),(uEB),(uMf),(uBb),(uFA),(uAC),(uF2),(uF1),(s 3 11 25),(uBP),(uQu),(uOP),(s 4 10 15),(s 3 10 22),(uZ6),(uBW),(uQv),(uIB),(uGy),(s 4 6 13),(uCx),(uJf),(uR8),(uHd),(uBg),(uDQ),(uCG),(uD),(uHS),(uYs),(uCP),(uDx),(uHF),(uEf),(uAo),(uNH),(uAX),(uKu),(s 4 11 20),(uS8),(uDK),(uCD),(s 3 12 24),(s 3 10 23),(uK3),(uVQ),(uCB),(uVM),(ua5),(uU6),(uKy),(uAG)] (uMS)).get (uMS) 7 5 6
theorem uClP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x22 x10)
 (r1:0<=x23)
 (r2:wk6 x23 x22 x30)
 (r3:0<=x24)
 (r4:wiO x24 x30 x10 x8)
 (r5:bZx x24 x30 x10 x8)
 (r6:weu x24 x12)
 (r7:wzr x25 x22)
 (r8:ze5 x25 x22 x8 x19)
 (r9:wyq x25 x22 x8 x19)
 (r10:zkP x26 x8)
 (r11:wdH x26 x25)
 (r12:wye x26 x8 x25)
 (r13:woy x2 x3 x13)
 (r14:web x18 x14)
 (r15:wwQ x5 x4 x15)
 (r16:we7 x5 x16)
 (r17:web x5 x16)
 (r18:weQ x17 x33 x11)
 (r19:whw x17 x33 x11)
 (r20:0<=x8)
 (r21:0<=1+x19)
 (r22:wik x8 x19 x27 x32)
 (r23:weQ x30 x27 x17)
 (r24:wed x30 x27 x17)
 (r25:0<=x22)
 (r26:wdV x22 x30)
 (r27:wwq x10 x20)
 (r28:wyB x21 x23)
 (r29:wgY x32)
 (r30:0<=x0)
 (r31:who x27 x9 x0)
 (r32:wed x1 x9 x18)
 (r33:zkw x30 x22 x10 x8 x2)
 (r34:whN x27 x17 x8 x2 x12 x1)
 (r35:wdf x28 x26)
 (r36:wiF x28 x3)
 (r37:0<=x18)
 (r38:0<=x33)
 (r39:wnn x5 x20 x8 x2)
 (r40:wqo x5 x20 x8 x2)
 (r41:wlJ x6 x27 x17 x21 x8 x2)
 (r42:wmP x6 x27 x17 x21 x8 x2)
 (r43:wki x4 x27 x17 x3 x8 x2)
 (r44:wk9 x4 x27 x17 x3 x8 x2)
 (r45:wj1 x7 x27 x17 x33 x8 x2)
 (r46:wjW x5 x6)
 (r47:wfS x6 x4 x7)
 (r48:wsp x2 x3 x13)
 (r49:wgw x14 x29)
 (r50:zhS x5 x4 x15 x31)
 (r51:zru x5 x16 x6 x31 x7 x17 x33 x11)
 (r52:0<=-4+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r53:bZV x14)
 (r54:woo x27 x9)
 (r55:woo x24 x12)
 (r56:xiN x27 x30 x17)
 (r57:xQB x5 x15 x8 x14)
 (r58:bZV x16)
 (r59:(0<=2*x5+(-1)*x20+2*x8+4*x2+(-1)*x13\/0<=-1+(-2)*x5+x20+(-2)*x8+(-4)*x2+x13))
 (r60:qjE x5 x31 x16)
 (r61:bZO7 x13 x17 x11)
 (r62:(0<=x3+4*x13+x10+x29\/0<=-1+(-1)*x3+(-4)*x13+(-1)*x10+(-1)*x29))
 (r63:(0<=-1+(-1)*x22+x10+(-1)*x3+(-1)*x5+(-2)*x13+x14+x29+x16\/0<=x22+(-1)*x10+x3+x5+2*x13+(-1)*x14+(-1)*x29+(-1)*x16))
 (r64:(0<=-1+(-2)*x10+(-1)*x24+x30+(-2)*x27+(-2)*x17\/0<=2*x10+x24+(-1)*x30+2*x27+2*x17))
 (r65:(0<=-2+(-1)*x27+(-1)*x17+(-1)*x3\/0<=1+x27+x17+x3))
 (r66:(0<=-1+x17+(-1)*x33+(-1)*x11+(-2)*x30\/0<=(-1)*x17+x33+x11+2*x30))
 (r67:(0<=-1+(-1)*x8+(-1)*x27+(-1)*x17+(-1)*x18+(-1)*x31\/0<=x8+x27+x17+x18+x31))
 (r68:(0<=x5+(-1)*x16+(-1)*x33+x2+x14+(-1)*x30+x13\/0<=-1+(-1)*x5+x16+x33+(-1)*x2+(-1)*x14+x30+(-1)*x13))
 (r69:(0<=-1+(-1)*x14+2*x5+(-1)*x15+(-1)*x16+(-1)*x27+(-1)*x17+x2+(-4)*x13+x29\/0<=x14+(-2)*x5+x15+x16+x27+x17+(-1)*x2+4*x13+(-1)*x29))
 (r70:(0<=-3+(-1)*x14+(-1)*x27+(-1)*x17+(-1)*x22+x21\/0<=2+x14+x27+x17+x22+(-1)*x21))
 (r71:xqQ x23 x2 x14)
 (r72:(0<=3+(-1)*x26+(-1)*x8+(-1)*x3+(-2)*x2+(-1)*x6+x27+2*x17+(-1)*x21+(-1)*x4+x15+x29\/0<=-4+x26+x8+x3+2*x2+x6+(-1)*x27+(-2)*x17+x21+x4+(-1)*x15+(-1)*x29))
 (r73:(0<=1+x8+2*x2+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-2+(-1)*x8+(-2)*x2+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 37 (b 18 (b 9 (b 4 jVu3 (b 6 (b 5 FAx (l FoM)) (b 7 xQx (b 8 (l (q (VOo~zGC))) (l (q (jVu4~jVh))))))) (b 13 (b 11 (b 10 (l jVu5) (l (q (xAi~jVA)))) (b 12 jMZ (l jVu6))) (b 15 (b 14 xWl FBM) (b 16 FYS (b 17 VNU VgZ))))) (b 27 (b 22 (b 20 (b 19 (l (q (jVT~jV4~wf1))) VkC) (b 21 woe xpL)) (b 24 (b 23 Fuz FW3) (b 25 Vxk (b 26 zcZ FCi)))) (b 32 (b 29 (b 28 jqX FFe) (b 30 xgR (b 31 wmc qSU))) (b 34 (b 33 qCt (l (o (q (jPt~jVD)) (q (qNr~jVb~jVA~jV8))))) (b 35 FS7 (b 36 FLo xWC)))))) (b 55 (b 46 (b 41 (b 39 (b 38 wtP zgQ) (b 40 qIY xOI)) (b 43 (b 42 FiI VpA) (b 44 xSD (b 45 xR6 FiO)))) (b 50 (b 48 (b 47 zMC zlT) (b 49 xSP Viu)) (b 52 (b 51 Vol (l FRm)) (b 53 (l jVu7) (b 54 zl5 (l (o (q (a qfH (v 9))) (q (jVX~jVC))))))))) (b 64 (b 59 (b 57 (b 56 (l XaS) (l (o (q (qfH~jVy~jVg)) (q (jVX~jVa~jVT))))) (b 58 (l (o (q (zEw~jVo~jVA~jVK)) (q (a (a (jVE~jVM) (v 8)) jVq)))) zSb)) (b 61 (b 60 (l (o (q (jVu1~jVk)) (q (jV2~wkw~jVS~wgA~wtK~jVL)))) (l jVu8)) (b 62 (l (o (q (whA~jVg~jVG)) (q (VY5~jVT~jVJ)))) (b 63 (l (o (q (a (a (a (v 3) zuz) jVB) jVd)) (q (qse~zky~jVD~jVw)))) (l (o (q (zzp~jVB~jVP~jVE~wir~jVK~jVd~jVc)) (q (a (a (a (a (a (a (jVO~jVD) (v 3)) (v 5)) whA) jVq) jVw) jVr)))))))) (b 69 (b 66 (b 65 (l (o (q (jV2~wfP~jVp~jVa~wxt~wjq)) (q (wgg~jVf~jVy~wvm~wkN)))) (l (o (q (wh9~jVm~jVg~jVP)) (q (a (zMY~jVT) (v 3)))))) (b 67 (l (o (q (qqc~jV4~jVJ~zay)) (q (jVg~jV0~jVG~wsQ)))) (b 68 (l (o (q (zj1~jVm~jVg~jVn~jV1)) (q (a (a (a (a (v 8) jVX) jVT) jVZ) jVt)))) (l (o (q (a (a (a (a (a (a (v 5) jVr) jV4) (v 2)) jVK) jVy) jVL)) (q (zTT~jVc~jV0~jVH~jVq~jVa~jVk))))))) (b 71 (b 70 (l (o (q (a (a (a (qBl~wlU~jVo~jVr~jVm~jVg) (v 2)) zky) jVd)) (q (jVK~wkw~jVM~jVc~jVX~jVT~jVH~zuz~jVw)))) (l (o (q (wh7~jVq~jVm~jVg~jVb~jVW)) (q (a (a (a (a (a (k 2) jVK) jVX) jVT) jVO) jVx))))) (b 72 (l (o (q (a (a jVR (v 2)) jVK)) (q (qeG~jVH~jVq)))) (b 73 (l (o (q (xII~jVA~jVP~jV8~jVQ~jVX~wkN~jVx~jVY~jVM~jVd)) (q (a (a (a (a (a (a (a (a (a (a Vdb (v 8)) (v 3)) jV7) (v 6)) jVm) wjq) jVW) (v 4)) jVo) jVw)))) (l (o (q (a (a (a (a (a (qT4~jV7) (v 6)) jVY) zky) jVM) jVd)) (q (a (a (a (a (Fl0~jV8~jVQ) (v 4)) zuz) jVo) jVw)))))))))))
  (d 46 (d 47 (d 53 Jp (d 51 (bKE 0x6e187874127204166c18fc70bdb0be893028bcb425290172f25dcb932d4940bcbe4504818340204810181f010283381e14342484d204724889c2f2bb93f3b0517e8be9ccfe12e0be6c25e99ef27c25e35eb0b03938181a2be3b62fa30f0b16563ce996e0904f3ee73b8987889d5de989d0d08670852a056cf8f1128fd354051119c0dc7fe3cfd71fde79f0be9f9e6e79433c811fd0a6cdb9b448919581891c7a511d1648311a759654588f7f616470104284c271fbb213e053f1d32a7df5410aec3e089f882280284128014dc4b80144fa9d00a323361a8fcac8f021b9f62527539f0c94aa0415f1af3e1c674888508ec05e371fde3cbce781f381f3c9ce60cf411fa29173f93179248e80bc5eec24fae79123b1f14fc03f2e051f044700e89de1c9cf24494ec8f91291c408fd9b55a3c41224760290f891ae4e808f0371dc273f3c1be7706fcce698262898802316e0bb16abc64781465216e4bb01f05c6bc111aecfae79123b1f14fc03f32651f05f00e03c49fa7c30c1f4b9edce78fc3232613139ee6653d99850070a31) (bKE 0x78701884047a17a4c58f11ac511ca28761a90ca10119d041040bceacc06460c57e246b6dbc6808b7624024bf81404204a6a7ea2a983400c43426180fd0a461f40340d168cd21ad81060190d068340311ac361801a07869340365b9a91f4bc12c2297690211c3b8490394188d08fb92495c0408d088683f6529b4034031689500cc9036d6330c52179620955e961011d6d9fc78189f92f2625e3448d4158430603595153c47002e53bd76d1f047071479379389bc7c4c6d06b0c383c0fb351a9e31e00689f4a85c02a08553e3ca9c81953551b195521859cc8a4d99ab65a202a4bc20c0978144aece80746593a52232d0e91d378428055398c84e4219bc4aec29053282508500888ff01498da10108e7284a9473a2124276082805a771909d83b3b098d82a056504a10a01111e6e8fd3f832c300998108f98892000a3351a118feb5d73f1b821b5a4c6e249c734593f1aaba6a402643824240413105f5ca1455b0145180c48c13987462708665c031094985c3f1218274d9b7c639e3fa680e6085f18214dc177a23e288e00acff38404a444040824050580a1dc6623ee6e5e12c3da973cf779141de328302b9f005477966ca0aa28c7203a378c2e09e52d8d80c1821b110610320d5b027d6b00c098a5e963a89a26936040090a8843f4b0108a529c74d30ec181603418102b002e674231))) (bKE 0x211b1a9b9e0122a51b9b9b08580aee9d085910d46024139f200013006515c9270328fb84005462c493357ac4aa51b8834e940c50ea303a4c00094857ce64ec063171fdc4dcd07c7cd4354a96225cf1d35007e1f0d18b1a9f7c90504c309529822653181481468001e65e1f7480a024301a8fc7f7137341f1f350d56a589b3c74d81d83890fc000380a88c6439848622cfa838ff569c37e5caca34689d2a578287c97060fa2aeb5e48a2ac0b9ee85c21a2868f37b85a87dc1e61488e9cf232f559ec0227790b49a6a24da6b228369028e70a2dbcd4141427891504ead14255454fc882cd3a7154f52f1200c5be334360c184022c141562cc9b3a485cb2241135d0c0330548f6edbf1c477d2723ce48c78cca1330663daae4b83109090603f04426313bb4bc12c12c5c12ec96a445023c5a480aee06474b0ba7c4a43900e19e628abcbc4a128a5dca491c685a24129a071b7a2490b2010634221a0fd48d36e33e9b601c09c20c810ad89f34deb118d8a195ab1bd340bd8e140ad1fb9d10569a1c001e70408a8a0647e2d)) (d 56 Jx (d 54 J0 (d 53 Jp (d 55 Jq (d 58 (uD 0x12de31) (d 66 Jy (d 71 (uHS 0x1c5021410a2ab4f116c1) (d 72 (uYs 0xf9fe1c68b0e0870238108d94c80) (d 61 (bKE 0x48617a2a21d93fb87c658e78e3a6a6e73045cb6405eec89c8826c7c2064654321fb3027fdfb9c67cd8cbad3a73005809c4418c05ec050d23e030c4cc0643fffbf738cf9b1975a74e600b01384e3180bd80a1a47c06189980c87e0979b3a6940293d5a17b1a02222f77a1e8aa1e455140537a01a50a13e852e8888aac0a429bd04d2814723362a8fc41b59a10113e0998285019ed86c4d9e91440236b8d8d810422b1505302211b5cec020c466c4a1f8a562f9e4e984d265755aac2e978496eb3a01755b3e6caa33a065c7cfbefe12ace5094ae8047841f002789ca04270977efc9d1dfa799f23cc7840f4a3cf2672dc928f1e03c7da4289a34be3d7cd192f08c97c8c1bc90168242e280fe21f1d87f73e6703d1e6879a77427d09d6be712c8da025dbb30232a687f9708c2351ec11c2284ed42d8884204a2329a83c52d88a4206daf6c914cedfe1b9fc7f27fe363fa7e4313468d035b7e3c1b81fa1a98d4dc0d435b7e7c00a391991307e084f39c4bfe79adbecbce8913cc65765e77e679b501d1f6440c2ccbccfcd7125f32f9b501cd1e4168132e298fc94c6035210901902c2302819364195340d62c2a18acd52c8d2358b15e03ad3ed3a4f1b5e713c46b2ff9753c6236a71e88223f243f3fd5d2ffcc90f95d278f849c90b08c3f3838c4264664520381380821a838c07012518c120820f13070154266554108058a6610df1233ecc0905e823c3e14f4a289e708b43310f0410bc99c457920078264d2a057975e597264ce1d895ab8a8de7029253e574aeb208f1ebe7e3f47f09e4e1f1b9dc162f5fd85c262b3b21c6e08041a13641a61d8c42f139b34f0b2707cf20c8be0f3ba4e950506055d16059b6e080a4044e5f4abe578169db920209367786aafca4e7310244d87a342b4129339729d24811bbf1c89448a00c89907080c418991912705202445e44c4e08900d270836bfb3020c7ff7c2e1757c82f0b429d00b80585412e40086be04362d2a0617782303687a1befe371f87e27fbfc9f337c8c0333e1f8c60fabb60310cdd8fe0126342a208fdebc2f0c027577f7f3e5e6f0cf57eafc0ce68117f48041b0c621937975fd99bc20903619c4041890c88e3f1ab8f7e7c2348c4f51d470927808f5046c825045235d1e2748ccb1b24940eedf10084ff627e0d3acd3b5f0a1dde143d9e67a4e4c9e10046c8dc2532894ebcf5bc930cc2e3d72646e929816723342b8fc7e6cff9348d2767c28ed50a3dfe7fa7e4312fe8d034de304e52723f2ffd552dc0d4f8c93904ab39e3cfeda7df78595827a4f49e1cecacc7d0002329853263dc49e7cccec41987b5f7c187e0a763ae5da38685010230499024f10a020484092c8a017486028abb9320935f73727cf0bedc39de8f98c132f2a851385c8c875c0c78c99552881bd3da950462bc30341e9d4e2adbb7910a427453b49a40c704c053d7da3a480156a80e20038d9e7b01062432240fc55b718a44f798342f1bba7401e4a1ba000fa552b7a98ac097a5034a38c0d59edce630787b8fc69400f96a9cf841bc9604b3fd5e91271c70e347971ee1d121027e8d27d429ccd00a5ee5d) (bKE 0x6692045e9baf3dfbcc65753a109d10241010841e7ace24812f9e4c5787e5e92049b262c9023b21055778fb472c6b21cee7b8b2bcca39623a244a02f4ef2d46b23d36c48a7e03944cc8823f39efde5ea684e93c809dccb9c1728a60609cdb342f2be5e8780cbbe3b3ece2303cce0236d0021ca31ab84701075df6facf38e3961db800c8d90601422838201f9be7bd1e93f68f2b279544aaf502808000537a6c7eaf51680414d0986e3f8b240830257ecafcff3ed3742f62f6a6e3e7de6e458dd8edb4748b4a917af6bdebb5db6b4a76821f3c7ebae173c1ad264813507dd264d1126a3c014668482a1f9053afef802513ba4220b5d3409a68a051b84690fc81f40840a4f8162038090b0803f9314118c9498a29)))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨r46,r47⟩,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩⟩,⟨⟨⟨⟨r55,r56⟩,⟨r57,r58⟩⟩,⟨⟨r59,r60⟩,⟨r61,⟨r62,r63⟩⟩⟩⟩,⟨⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩,⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcT {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zsec zth zw zy zyy:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r29:(zg1>=0))
 (r42:(zyy>=0))
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r62:(((zR-zT)%8)=0))
 (r65:((zg1-(zg1%2))<=zsec))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 :0<=((((((0+(1*zk))+((-1)*zl))+(3*zi))+((-1)*zR))+(1*zw))+(2*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zdq6:ℤ:=((zR-zT)/8)
  let zdq7:ℤ:=((zg1)/2)
  let zdq8:ℤ:=((zX+zU)/2)
  let zdq9:ℤ:=((zX)/2)
  let zdq10:ℤ:=((zg-zyy)/2)
  exact uClL (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq3) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx4) (x26:=zmx5) (x27:=zo) (x28:=zpi) (x29:=zsec) (x30:=zth) (x31:=zw) (x32:=zy) (x33:=zyy)
   om5
   wlh
   wog
   wnx
   wjO
   wjP
   zas
   zaL
   zAh
   zaD
   wpE
   om0
   zex
   om0
   wlI
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   r29
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wnT r49)
   (wsy r62)
   (zhz r65)
   (ziM r67)
   (wtx r69)
   (by clear*-no;omega)
   jrn
   xvY
   om8
   jd7
   (by clear * -;omega)
   wy4
   wsv
   zP5
   zg4
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zdq6:ℤ:=((zR-zT)/8)
  let zdq7:ℤ:=((zg1)/2)
  let zdq8:ℤ:=((zX+zU)/2)
  let zdq9:ℤ:=((zX)/2)
  let zdq10:ℤ:=((zg-zyy)/2)
  exact uClM (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq3) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx4) (x26:=zmx5) (x27:=zo) (x28:=zpi) (x29:=zsec) (x30:=zth) (x31:=zw) (x32:=zy) (x33:=zyy)
   om5
   wqp
   wlh
   wog
   wnx
   wjO
   wjP
   zha
   zdr
   wqV
   zde
   wpE
   om0
   zex
   om2
   om0
   wlI
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r29
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wsy r62)
   (zhz r65)
   (ziM r67)
   (wtx r69)
   (by clear*-no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zdq6:ℤ:=((zR-zT)/8)
  let zdq7:ℤ:=((zg1)/2)
  let zdq8:ℤ:=((zX+zU)/2)
  let zdq9:ℤ:=((zX)/2)
  let zdq10:ℤ:=((zg-zyy)/2)
  exact uClN (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq3) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx4) (x26:=zmx5) (x27:=zo) (x28:=zpi) (x29:=zsec) (x30:=zth) (x31:=zw) (x32:=zy) (x33:=zyy)
   om5
   wqp
   wlh
   wnx
   wjO
   wjP
   zha
   zki
   zdr
   wqV
   zde
   wpE
   om0
   zXq
   zex
   om0
   wlI
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r29
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wnT r49)
   (wsy r62)
   (zhz r65)
   (ziM r67)
   (wtx r69)
   (by clear*-no;omega)
   wsv
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qWc
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zdq6:ℤ:=((zR-zT)/8)
  let zdq7:ℤ:=((zg1)/2)
  let zdq8:ℤ:=((zX+zU)/2)
  let zdq9:ℤ:=((zX)/2)
  let zdq10:ℤ:=((zg-zyy)/2)
  exact uClO (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq3) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx4) (x26:=zmx5) (x27:=zo) (x28:=zpi) (x29:=zsec) (x30:=zth) (x31:=zw) (x32:=zy) (x33:=zyy)
   om5
   wqp
   wri
   wlh
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zj4
   wyR
   wpE
   om0
   zex
   om0
   wlI
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r29
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wnT r49)
   (wsy r62)
   (zhz r65)
   (ziM r67)
   (wtx r69)
   (by clear*-no;omega)
   om6
   om8
   zRj
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   xHW
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zdq6:ℤ:=((zR-zT)/8)
  let zdq7:ℤ:=((zg1)/2)
  let zdq8:ℤ:=((zX+zU)/2)
  let zdq9:ℤ:=((zX)/2)
  let zdq10:ℤ:=((zg-zyy)/2)
  exact uClP (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq3) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx4) (x26:=zmx5) (x27:=zo) (x28:=zpi) (x29:=zsec) (x30:=zth) (x31:=zw) (x32:=zy) (x33:=zyy)
   om5
   wqp
   wlh
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wpE
   om0
   zex
   om2
   om0
   wyp
   wlI
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (wrn r20)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r29
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wnT r49)
   (wsy r62)
   (zhz r65)
   (ziM r67)
   (wtx r69)
   (by clear*-no;omega)
   om6
   qLc
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   xHW
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev wtR:=(uGY 0x22310059)
private abbrev znH:=(jU 5280518 0x1f20488cf)
private abbrev zeG:=(uA 0xa64057)
private abbrev zqN:=(uZW 0x7fb2fa0f53b0f53d82fdea7ac2)
private abbrev zae:=(uAD 0xbf293f79e05ca4827841265594911f90f6fbf94bd05360)
private abbrev wvD:=(uA 0xa5405d)
private abbrev zF4:=(uCR 0x19dc2308e382e3307179a38227a4f23887427179)
private abbrev zEI:=(jU 3183369 0x7155464144cd7a)
private abbrev zEu:=(uF2 0xa639ce187de784393e3d87d64a25fa8f8efe8c823d985)
private abbrev zEA:=(uD6 0x6fe1010db821c18e794a4f71dc691340d1dd2a16c542504df4a1c62cb57fba3b7e1bf6f4b)
private abbrev zD7:=(uOx 0x1c2a0a0d81c443140a44f26948b302)
private abbrev zGN:=(jU 5313291 0x3dc1ee707ce67090728579)
private abbrev zMZ:=(uBb 0x2c0603098546c5550bc7542)
private abbrev zva:=(uA4 0x19ba471cbc297c97d777d333101b2733e70d4d24f9a5a3caf3434bcd39cb955)
private abbrev zoL:=(uAU 0xd641414340a1468686ab4f21)
private abbrev zeR:=(jU 6331022 0x527a389a2579201206235a971fc29)
private abbrev zD4:=(jU 5280404 0x1f8ef91350f9118e0c4c463603242b9)
private abbrev zKc:=(uAB 0x6085892a4f5a4061)
private abbrev zCZ:=(uA6 0x4585a412ec889226754114e73151)
private abbrev zCf:=(d 4 zCZ (uGW 0x22c2d209764449132b9d4114e73151))
private abbrev zzZ:=(uAF 0x49d048022100805e)
private abbrev zD2:=(uZt 0x1fc0f33a42441b4e101300ac263f)
private abbrev zyZ:=(uZt 0xfe633ad040a3d64d2a309a9579)
private abbrev zL5:=(uU5 0x28ae0bc92a5180602101)
private abbrev zGD:=(uJi 0x398f23d658e5a08236b9edc13081fe85d)
private abbrev zNp:=(uCW 0x34b7cc390ee701e63c423d07a22263134282620fe855)
private abbrev zOe:=(jU 5345937 0x7ceba7f2c70d351413e1ed73f827142b5d)
private abbrev zF0:=(uJ 0x3a7e3f98f23d658e5a0823658e3daf04c2819be85d)
private abbrev zMF:=(jU 8458898 0x6877f04e05d0bc0f331063790b99ce6f09e6f9)
private abbrev zGK:=(uBL 0x1b7b31722eb971e4c19142847997067c8b771262af50b5)
private abbrev zEx:=(uJi 0x3bb9f27d658e5a08236b9edc13081fe85d)
private abbrev zF9:=(jU 8458900 0xd0dfe05c07a0fb194821bc83cce2795a272c8479)
private abbrev zKA:=(uAP 0x6decc5c8bae5c79306450a11e65c19f2258558931427f50b5)
private abbrev zTE:=(uG 0x12420180844c)
private abbrev zJo:=(jU 7379597 0x24d13e3e0c80240c46b52e3f829)
private abbrev zMi:=(uR 0x9f2640472022264142)
private abbrev zSA:=(jU 7410317 0xcbe7c0f33ac3f0008f57c8833)
private abbrev zNT:=(uLF 0xd0dfe05ce7a619290db21721626cad001e93208d9)
private abbrev zOU:=(uBd 0x4a8030415462)
private abbrev zF3:=(uDy 0x87ce3cfc6701e63c4ea0e4344a6d0a1fe835)
private abbrev zMH:=(uFh 0x776df23eb2c05c63c27281e432124d90507fd065)
private abbrev qeW:=(jU 8458772 0x5f8ff7380b98f0be3d4107a15129c9a143fd055)
private abbrev zVr:=(uAC 0x45424f902f3222214221)
private abbrev zXx:=(jU 7377424 0x7f03c0741e89101ba01302b133f)
private abbrev zK7:=(uU5 0x60b9c1000820628a91)
private abbrev zzS:=(jU 10719762 0x1ec892727fb82651a41cce7388271008b39b126e5a3929f3b382b89)
private abbrev qaG:=(jU 9572884 0x1ff0273cfab064cb063663c458f11255199364e411d9)
private abbrev zNa:=(d 84 zoL zJo)
private abbrev zMb:=(jU 7410318 0xcbf81e67389e469c28004ff47)
private abbrev zUw:=(jU 8524306 0x2fe0bcb368c38f04887ba7361c9bb3226489599)
private abbrev zDm:=(jU 8524431 0x2d8efe0bcb368c38f0436e9d209b9992599)
private abbrev qbF:=(uAP 0x3fbfc9897fae5c895165c79916865121f50909b9f74623046bc1)
private abbrev qpu:=(uaK 0x646ff66ffafe13c13a2703e07c6a13f484f9e37c7512d9)
private abbrev qpd:=(uFh 0xc2fc7facb01718f05d8f281e10c08f68c3f6b9)
private abbrev qfl:=(uCJ 0xe4cd7197e97a2744f28d02083922666cd8b1209e7c892ea4c9392447cbf1fd)
private abbrev zYc:=(jU 9638422 0xbc99265f04422b68cbaf4343a07cde3f43620f39526c932a7d088adf5f1)
private abbrev qnZ:=(uJi 0x398f23d658e5a08236b86ec13081feb9)
private abbrev zSN:=(jU 6328853 0x1c5e918bc4b40281e022e149bab1f238a21)
private abbrev qeN:=(uJj 0x19c3e18ef79e789f0002c958c9448f90d0fe1f47f908078e83a5d1)
private abbrev qd2:=(uWk 0x94dcbe088456d1975224d0e81f35011686c424938125f472a7d088adf5a1)
private abbrev qnr:=(jU 8458899 0x1a1bfc0b80f41f63298437a4e2795a272c8479)
private abbrev zVq:=(uKB 0x4a206e0c320b4ec1)
private abbrev wwB:=(uGY 0x22210055)
private abbrev zkO:=(uaK 0xbf1ff30cb017989b5434c11c8562096a75054)
private abbrev wyE:=(uA 0xa04058)
private abbrev zlf:=(d 57 wwB (d 3 (uaK 0x17e3fe619602f30f61f434c11c8562096a75054) (uLF 0x17e3fe619602f30f61f434c11c211104b53ab8)))
private abbrev zqK:=(uGY 0x2021904e)
private abbrev zkH:=(jU 8458772 0x5f8ff3f380b99707e14107a15149c7a13623d054)
private abbrev zsO:=(d 3 (uTS 0x5fc7fcb4e5c05f38f11f604798f04031149832ebc51da0ac) (uTS 0x17f1ff2d397017ce3c47d811e63c40c0a4c1975e28ed78))
private abbrev zv9:=(uOV 0x17e1fef1c02e33043c140790a8491cd050111f20a8)
private abbrev zsE:=(uDh 0x41918201e8884a80)
private abbrev zpJ:=(jU 8456597 0x675f9fef8f02edb9712a307802a53a74e7db9426)
private abbrev zyG:=(jU 7445136 0x1d23c47b62c38b4040d971e8f040828b8)
private abbrev znC:=(uE 0x8541424568)
private abbrev zyk:=(jU 6357514 0x313f15800361cb34460)
private abbrev ztH:=(d 6 (jU 6357514 0x313f1d800367da082e0) (jU 6361612 0xd3f56600de51e19b882f8))
private abbrev zxu:=(s 5 11 9 0x8080e2282288114a14c210a0)
private abbrev zxV:=(uBS 0x8062110053)
private abbrev zyz:=(jU 6357514 0x313f1d800361c938460)
private abbrev zqZ:=(jU 6363658 0xc9f9d9c01b6ddc2170)
private abbrev ztD:=(jU 6361612 0xd3f76600de51e09d882f8)
private abbrev zBS:=(jU 6359562 0xc57fd00dc3c905b11c)
private abbrev zvk:=(jU 6359562 0xc57fd00dcd45b050bc)
private abbrev zp0:=(jU 6359564 0xc57fd00dc347005b050bc)
private abbrev zsw:=(jU 6359690 0x31f9f9545e042d4e85c)
private abbrev zAW:=(uE 0x8541424469)
private abbrev zAl:=(jU 6394260 0x4fba753a7c69807d0794e74faedf1d304f8105d8)
private abbrev zBm:=(jU 8491414 0x7fa4f78fd13a2703e07c6b89c001eba7d73c4f71db138105d8)
private abbrev zBM:=(uGY 0x22810053)
private abbrev zw7:=(uSC 0x7ae74f44790c9c817033227)
private abbrev zqp:=(uZV 0x1edf9c73d30001cb0550cf57c02444)
private abbrev zxQ:=(jU 6392213 0x13ed39a733e6901f000f8cfb2797b79d2067c0a16c)
private abbrev zBQ:=(uSC 0xf5ce9e88f101a017033227)
private abbrev zqW:=(jU 5278104 0x5f6b9ae67a4e0f00cb33c4871cc17a38790cf0a5c)
private abbrev zoj:=(jU 4266637 0x1e73c71db34704800147e57)
private abbrev zcK:=(jU 7410191 0xfcf0f70ff6718cb84d420017e33)
private abbrev zlg:=(jU 4266509 0x7cc31cb5c92d0657f6480)
private abbrev zyc:=(uZW 0x7ef27e73caeae2262a74848)
private abbrev zqj:=(uHd 0x43d33874f140f1012ba9b222913)
private abbrev zpR:=(uGY 0x20218c4e)
private abbrev znV:=(uQr 0x7fbce7cfd999878781af3080827473f03273de1e668e0edcc21217f8)
private abbrev zod:=(uQr 0x7fbce7cfd999878781af3080827473f47470f0f3347076e61090b91c)
private abbrev zvm:=(jU 3185166 0xabd8c6d30c094f000b57)
private abbrev zdV:=(uGY 0x2241045d)
private abbrev zuB:=(jU 6365836 0xfe3021448d08017b7ef4debe1)
private abbrev zkR:=(jU 7442959 0x1fc219698f04848dae7974cc1f79af9)
private abbrev zmb:=(d 11 (uZR 0xfd3e12a44d000bf6b104f9) (jU 6328975 0xfd3c4d44e005e1d87892c84e1d))
private abbrev zhf:=(uSv 0x1fe3c6758f0a247a0f5d2b30dbca97d7c3d)
private abbrev zwJ:=(uFh 0x3fca39ea8289a29b23c00fa1f80063327de7587d)
private abbrev zzy:=(uEW 0x17e3fd6580bcd02f47b4811c8562096cc177fcf5055)
private abbrev zuu:=(uFh 0x3fdf5fccb0179a05e8f6902390ac412d987f5055)
private abbrev ztw:=(uGY 0x2061a456)
private abbrev zna:=(uS3 0xfe9af062cd871028133243c9a3c33cb798c18f1)
private abbrev zpp:=(uIC 0x8690486406004022301a2190eca08859a6d9)
private abbrev ztk:=(d 68 zdV (uCU 0xfc7ea51944d1348f0085d4b7e9d59))
private abbrev zr7:=(jU 9568665 0x717fd06fdc5c181d046c349ccc5c0c7c1482f6e210b7616d3d47211)
private abbrev zwb:=(jU 9568664 0x717fd06fdc5c181d0474349ccc847c1482f6e210b7616d3d47211)
private abbrev zpy:=(jU 7410191 0x1fcf1f5d19d680184bc3df95842f3b)
private abbrev zsf:=(uHR 0x43482432030422201a20c848766059a6d9)
private abbrev zxb:=(uFa 0x197f3d2e1e67397c21369c243c0aaf4fa529c35)
private abbrev zp1:=(uWg 0x2c1fe2ff3efeeb03b8b2b3d65618184477e047967dd5d359ef2b5d67ad313144641d399)
private abbrev zkC:=(d 68 zdV (uES 0x165fd3bf9fd2f2cd87165ec3061e295292f04a8f1364ed3da64c9cbd))
private abbrev zsC:=(d 71 (jU 6331021 0xff07c58824621c6700822) zkC)
private abbrev wvu:=(uAd 0x12fe6e8f338c65f108da923d7563d0a7d084e3d)
private abbrev zni:=(d 68 zdV (uAo 0xfe9cfe7fa4f26661e1e064e614146ce8e49f1d1d4c79c1d3cd2929395d))
private abbrev zwA:=(uOW 0x3f73fc0021c7807cf3244baf20f86d99cac0d40f720f9)
private abbrev zs0:=(uU1 0x59ce08e6914d04a5b6ca44ff4e38fc1)
private abbrev zeb:=(uD 0x169035)
private abbrev zpK:=(s 5 9 4 0x80c784032)
private abbrev zdK:=(uZX 0xfca2862928b62262974448)
private abbrev zsz:=(uSm 0x3f28a18a4a2d8012297470)
private abbrev zpX:=(jU 6361613 0xfe4254a480479c989c578)
private abbrev zsb:=(jU 7445007 0xfe883164c80904acb8f44a0d2bf0)
private abbrev zxt:=(s 4 10 10 0x8004f701f07d44a719c10c5f9)
private abbrev wxE:=(uGY 0x22d10052)
private abbrev zxl:=(uZO 0x86736b40d82e8788f1630516d939516)
private abbrev zi2:=(uar 0x1a90ffa295e8d89e04e84e78f063e0db97227ce5d4270ea0d2b15c)
private abbrev zqS:=(uCn 0x1ff4a57a1fa989e09d139e3c18f836e5c93e72ea13875069595c)
private abbrev wy3:=(jU 7408145 0x5febf9f05d8f86e3c8870f487b4ddf8707227e)
private abbrev zjc:=(jU 6392336 0x39bf7c761731d8ac421f93dd61a0d22c)
private abbrev zwe:=(uCM 0x2986b2040a11a1c9)
private theorem wyU {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def u72 : RArray Formula := (b 43 (b 21 (b 10 (b 5 (b 2 jVl8 (b 3 VdK (b 4 (l (q jVlW)) (l jVlX)))) (b 7 (b 6 zcZ (l (q jVxg))) (b 8 (l (o zrf (q jVxh))) (b 9 Flh (l (q (jVb~wiA))))))) (b 15 (b 12 (b 11 (l (q (jVU~qew))) (l (q (jVU~wj6~jVQ~jVT)))) (b 13 (l (o (q (jVR~qnR)) (q (a (a (jVR~wj7) (v 6)) jVg)))) (b 14 (l (q (jVf~jVQ))) Xmh))) (b 18 (b 16 (l jVxi) (b 17 (l (q jVl9)) (l (o jVxj jVmA)))) (b 19 (l jVxk) (b 20 (l jVxl) (l (o jVxm (q jVmB)))))))) (b 32 (b 26 (b 23 (b 22 zfR (l (q (a (a (jVW~jVy) (v 8)) jVT)))) (b 24 (l (o zpZ (q (jVx~jVa~jVA~jVg)))) (b 25 (l jVmC) VPS))) (b 29 (b 27 VUA (b 28 (l (q (jVc~qmz))) Xnd)) (b 30 Fn8 (b 31 zMS wwZ)))) (b 37 (b 34 (b 33 (l (q jVla)) (l jVlb)) (b 35 wss (b 36 (l jVlc) jMM))) (b 40 (b 38 xpT (b 39 ws5 zrI)) (b 41 (l (q jVld)) (b 42 (l (q jVle)) VYh)))))) (b 65 (b 54 (b 48 (b 45 (b 44 xTx (l (o jVlf jVwx))) (b 46 Fna (b 47 (l jVlg) (l (q (jVu~jVp)))))) (b 51 (b 49 (l (q FTE)) (b 50 (l jVlh) (l jVxn))) (b 52 (l jVxo) (b 53 (l Xiv) VkB)))) (b 59 (b 56 (b 55 VnQ (l (q (a (a (a jVo (v 4)) (v 9)) (v 1))))) (b 57 Xlq (b 58 jOH (l (q (jVr~zUO)))))) (b 62 (b 60 (l (q jVwz)) (b 61 (l (o (q (a (jVZ~jVL) (v 5))) (q (qCJ~jVk~jVE)))) (l Fdo))) (b 63 (l FcY) (b 64 (l jYw) (l (o (q (qFj~jVk~jVY~jVD~jVG)) (q (a (a (a (jVl~jVL) (v 4)) jVB) jVJ))))))))) (b 76 (b 70 (b 67 (b 66 (l (o (q (qFj~jVA~jVa~wkC~wiI~jVX~jVF~jVP~wiR~wi6~jVN)) (q (a (a (a (a (a (VXx~jVy~wkI~wiA~jVm) (v 7)) (v 3)) wjk) wkl) jVI)))) (l (o (q (qdS~wf8~jVS~zBi~qoC)) (q (jVh~wgA~jVl~zye~xmz))))) (b 68 (l (o (q (wgA~jVS~jVa~jVQ~wiI~jVY~jkY)) (q (a (a (a (a (jV2~wf8~jVl~jVy) (v 6)) wiA) (v 4)) jxS)))) (b 69 zh8 (l (o (q (xGX~wgA~jVS~jVz~zCy~xNA~jVG)) (q (qIm~wf8~jVl~jVu~zh7~qtk~jVJ))))))) (b 73 (b 71 (l (o (q (xZt~jVS~jVY~jVD~jVi~jVE)) (q (a (a (a (a (qTH~jVl) (v 4)) jVB) jVh) (v 5))))) (b 72 (l (o (q (qFj~jVE~xNA~jVk~jVJ~jVi)) (q (a (a (a (a (a jVl (v 5)) qtk) jVL) jVG) jVh)))) (l (o (q (VV0~jVi~jVk~jVE~Xk1)) (q (a (a (wlS~jVh~jVL) (v 5)) xBf)))))) (b 74 (l (o (q (a (a (jVh~jVY) (v 5)) zsX)) (q (a (a (a qdS (v 4)) jVE) zwM)))) (b 75 (l (o (q (a (a (a (a (VV0~jVy~jVK~jVY~wfP) (v 6)) wir) (v 8)) qoC)) (q (a (a (a (a (a (a (wlS~jVa~jVq) (v 4)) wgg) jVQ) whA) jVA) xmz)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 1) wf8) jVQ) jVp) jVU) zCy) jVr) jVm) jVn) VtU) wi5) jVP) jVS) jVY) jVe) zBi) (m 7 jVG)) jVk) xtr)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (wh9~wgA) (v 6)) jVf) jVR) zh7) jVc) jVX) jVZ) xrA) wiD) (v 3)) jVl) (v 4)) (v 1)) zye) Xf1) jVL) qV8)))))))) (b 81 (b 78 (b 77 (l (o (q (jVO~wiI~jVr~jVa~jVP~jVe~wi6~wfP~qfk~jVk~jVQ)) (q (a (a (a (a (a (a (a (zzp~wiA~jVc~jVy) (v 3)) (v 1)) wkl) wgg) xVd) jVL) (v 6))))) (l (o (q (jVS~jVY~wfP~wgh~jVk)) (q (a (a (a (a qhO (v 4)) wgg) wf1) jVL))))) (b 79 (l jVw0) (b 80 (l (o (q (jVN~jVJ)) (q (zCP~jVG)))) (l (o (q (jVQ~jVY~jVE~wfP~jVa~jVq~jVA~jVi)) (q (a (a (a (a (a (a (a zPA (v 4)) (v 5)) wgg) jVy) jVK) (v 8)) jVh))))))) (b 84 (b 82 qTZ (b 83 (l (o jVmD (q (zTe~jVG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a zMX (v 8)) jVS) jVy) jVK) jVY) (v 5)) zye) jVP) zsX) wgT)) (q (a (a (a (a (a (a (jVi~jVA~jVl~jVa~jVq) (v 4)) jVE) zBi) (v 3)) zwM) wgF)))))) (b 85 (l (o (q (a (a (a (a (a (a zMX (v 8)) jVk) jVP) jVr) jkY) (v 5))) (q (a (a (a (a (jVi~jVA~jVL) (v 3)) jVc) jxS) jVE)))) (b 86 (l (o (q (a (jV3~jVF~jVr~qfk~zNn~jVd) (v 5))) (q (a (a (a (a (a (a xcx (v 7)) jVc) xVd) zyX) jVw) jVE)))) (l (o (q (zTT~jVi)) (q (a (v 5) jVh)))))))))))
private theorem uCpG {c:Context} (h:known c (follow (follow u72.get 60 false) 50 false)) : False :=
 Gap74.udq (d 61 (jU 5280518 0x7c81203ccb) (d 62 wtR (d 64 (uPp 0x9958590822322d1ecbd73a) (d 4 (uSL 0x4c64688483c6f22f7a15) (uMI 0x4c64688483c6f0077a9))))) h (by decide +kernel)
private def wdv:=tree85 d (rL8 [wtR,znH,zeG,zqN,zae,wvD,zF4,zEI,zEu,zEA,zD7,zGN,zMZ,zva,zoL,zeR,zD4,zKc,zCf,zCZ] wtR).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uBA),(uCn),(uQ7),(uCq),(uH4),(uAJ),(uUZ),(uAV),(uB4),(uCG),(uNW),(uAP),(uAL),(uEb),(uJK),(uJ9),(uDc),(uQs),(uD5),(uDx),(uJf),(uKu),(uBL),(uQ9),(uPH),(uF7),(uCM),(uWU),(uRJ),(uKz),(uAo),(uW),(uQW),(uGp),(uBO),(s 4 7 22),(uFv),(s 4 11 21),(s 4 13 20),(uK3),(uAG),(uMv),(uX5),(uN0),(uVn),(uCc),(uAX),(uLG),(uF),(uAk),(uDz),(uAw),(uWk),(uH6),(s 5 10 12),(uFI),(uHO),(uJ),(uSz),(uBr),(uRS),(uBc),(uIe),(uAf),(uWz),(uIC),(uNi),(uSD),(uEh),(uEH),(uOx),(uFA),(uHX),(uDX),(uHe),(uGI),(uCd),(uBW),(uWf),(uYQ),(uPK),(uPx),(uWE),(uS1)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 7
private theorem uCpH {c:Context} (h:known c (follow (follow (follow u72.get 60 false) 50 true) 64 false)) : False :=
 Gap74.udq (d 62 wtR (d 61 (d 51 znH (d 52 (wdv 0x303c515fc9fbf3f02bdf033872c0c4c59ff570203fd9020f2cfc6726c4c47907fc1e05f5fc9fbf3f02bdf03387240c4c59ff3f1f0203fd9020f2cfc6726c4c47907fc1f04e507fcff9317370f31052528084479e51e21b1e20224dc652686637c125242a1e00effcbfbb3b1f390126250c48f9e13b01000379e00029bc6626c666fc1b83e3c51fe7f9e2cd875605e1120488e7da82eac791e32264891d8f41802ffe7f9e2cd875605e1224473ecd8b2eac791e32264891d8f41802e505fd3f2c79f166c18306542a359e63c009e1008e7199354000f8827c1b81f1fe6fe87f43f823d0f6481f40d80ee50e7c87f2007f9e4afe303e983b808cfb9214124302400e0f) (d 17 (uAJ 0x7e9f04ca682aaa4c5cfa68a1023d04446faeda) (d 23 (wdv 0x1fa087860ff225ff262e6e1e224a0a6e101087d56509076904a49b5c4044ee50908d60698401dc3a1218a222324a3a4250226a65ba5eaca30d1d39e10a48279b65244243cafedd1042b1bdf1c10c2ba3ea6841024c241601ea05b1fd4a844e1fd2a199b0706a440404186da444c63945c05174c498ce779a744113d2ae98133258f20d62a379f08d2c9833e6dcaa523f9479aff6ea20706a339d4323f4d7cdf87dfa3e3ecfd821f97e4ec1d9fb04e909d326fdd7363af97c7abdd0b4ff649d313a4f5f0be3d7c1bfc1722f0be56222a323a424a502259d4234e554990a8ff122d8858b94da3430258115d042d3604806af32baa00c2e2b90ab83ed8060032c091e5006b695b49f8d554435446786e01f3221fb9af14e4d835e00cdae24ea4e2be35ed54554a4ee051ded956044e55551af7053781181293c17b81433c33a1bcc280467c6701c7e06fc71d871e7c38e8fc2ffd4cd32fc9304cd323938ed8a7c7cf264193ddfd32390e7e1ee58f42ce46685501dff0ab1154bd48d3c02e4ad7e7e6e4e0e7e6de569647f963d0f3c677fe8cff0ff3d173c4609d095a54966ec30922f9f096593067c9b172a949fca3e97fb750ff0662b9df844541452f688c9eb9b860892829b94567ad59424117e40f7defb94564563403a1084f3254aa74fe1efcf793d9f79f783d8f793f78aa0aa17785cf6de6defeb78f7bf41e9fde6a8aa8a2de8b79ee269c8b742d2486c6101c41a5e59437cf8472c9833e08122f5caa527f28f37bfc92246a1dd7f03811d3e1eff26b373fb3599ac3de26b273585502a852b064bae59b26be72c7a8ae8269e6b2aa25507a6a2a90b9af7c12ce2e64610fc88d1233) (d 65 zqN (d 63 (d 68 wvD (d 66 (wdv 0x303c252c7dc5b79bc56150682c166f0c0611baae4a4512fe28c65274ca0517bcb0984e7ec2293effcbfbb3b1f0f0406063b0c0c487ad2747237a6072729ba67072fb2c6677c1e89f0c1c3d1d1519253d77efdfc66c0c13689f7ab74cf4c66ce34114114f4c8c09a2cdba7b6452bb4fd32304304e1b4169242c2900e23faec283159285d2db811e5c0d5c5cdcc4985f6c2fb775f731514e74145242c2000f38413f503d59f02bb66c52b046c9c1530a0af6c97dbb341615f13f503d59f02bb66c50b446c99152488af94a9826a14bdbb941914e7e1e30878f1f29d399c321d24824ce4878ed532723893f1c4e280a67038bce4878879c642413e2fb0f56e35dfcfbe7e1ce5c9c1cfc3b581ef2b4b27f96564e9ac2d7fa81f02b716f367c2392f048248488c20245e5a243302c00d11e3e9ffd2fdecf63f360381c7b0e07121f5d363bd389a77bfb2e1b7c3e4ccfc146242c2200e3c27149dd523673386c0e1504824ce160b244a64341913f0643221e6180d79cac963e7139f39e146233c2900e2feb226ffec1cc1c2fc07c2d40c40c4c1c25425487c0fca0db20fc1f3e0e9b6036178394aa6c06c20786405c1f3f4189233a3200f1835518bca2b32c160261223018b18c24a24e0892491a1209ac78d46ee41c90e3d212bd61f478c7e2faf1f27753b8ee11fa3606ca772684d15f04e7dcdcefafcc79d3216a3c47974eecd29a6614824382e00f1434b14d5551a84eb3db41d02209e4c0307415367d5b2db472729ccee8449c275f41536536416415ebcc127233a2c80efe8d1d5f07ee2fa647becfd84bf2fc9d83b3f60f444453e75cd9f7cbe57c93ba1697c2f97fb2889113bffc2b0fe743f382939f1f7b4305df67059e0b0742382c9f058b0416085b2c2e79a6b369327c0c5358f10d4a0e69c1438297e0b36089c14382a31aa5c20c24363b80e21) (d 15 (jU 6328845 0x56ef89de04cff6e7879e03c7c788d) (d 20 (d 74 (wdv 0x63ebfcbee739e291dbd22e643e487a8f342a09f20b67c8c1f43051e383a62427a324962704061e406bc1ee3a21b1afc087223921998e55d4006639409c47ee398750391c414fc21a0838f41f42a5e192214446cd12f600ed11a088d17ae8a2083a26a58843a4dc87f0b94bebff9dcfd1662d398f8b0500a07d7817368bdbaf2867fcfc59284503ebc4ba67f3e7429048605401c6ffa395ae5c588fbeb7e51ea8f3203fe9a8f4d49b1cff5fcd1fbf9fe647bbd7f1fcba8f8cfd85acf3f6ce94574bff48cf35ee97ffd7b99e61d89e9f307243932ef5194e93939f2729cb3743a4e13afcc9c98e4bd1a68c9f7428e46745c01e82984a06f214fd142490200c21965b5f11d04d1042545cc48211982c58512080a312c59323ae62843a3042749c5c6fe6596ae57580dc65c287a05e6027ba63da3818f8a0f66c17424648603c01e318c9191ce4cf073b7395c85e2c6c1c5cec44186683810639a388204136220a1059a18b88490d0c89403a020a1c1a68922a00c240809890d4083c8fc64b50484f4939fd7234c173897a1099e67ebf87d82704251a71f826c64e994f734cd79bd32e69f04e99fb92e49a85a090c0ae03ac5214f7db78c1e6bc587a388aa40a7b2a941b023811c6a92e3c8c04bc645ab8f19bf4dce43c033f54978cd8f207926018128a872890d0d203b5e513fef370360e36647779978a3d28f12810fcca3ef000dcdf9a717e52be8730e6e0cfa8710eb947a6edc00805d69d0b4119d19407489e918ff4ba4012038211b6584b4fc4743347109d1763210c742f744620ca39d28319f04fa206689440c30b4d14d8da29a48d7294c52296c73140aba2636ccf876fe14623382d00fc5f4304ebd2ef11279eaab972a9ba69691bd3624448c2a2601025dce3f4bd8a1fa1ecac300c0c712549eb480c20b20f0d21253c1134a784755f7cbd78d9d839e821843761c1c4fe6c9ed94efd97270f382b9e73121f1feb02f8bc39064b7266c34851234a8dfd5a4851fa472e0baa8171efc0c29409aed916259140080225af80132cc088e2a3979e1682191de5fe4cce67f3e3ecce6b10a854e61209135cdb3db54ae53efe65249134d77ed5a201ce3e2c18e25248a62c4c919b87238d00a115201200f3c10b148797bf023c9a5fb83682a0790a8020104b30663505dc4669204406711012026a4c801017a846801011828c22b0fed4dfafd241a69779d59ac0c670180cd65d060e6d5ed865b4f5b341cf1420c48503f01cdfde89064d579aac6b0186700c031ad87657e0c5b4fad9d069e2420c684c3c01c22835123e6c0efa88b55a5380910e3f2181388a9fa8540094f0000663c04c50293902453d317a010a428c467c5501d951c2451d54f70901037e7a22c6a45e2404006810866c591a3f08f031114842935d8cf57f1a7f27e9a7f16e96f13e2c2c96e70709dcdadedac8af396ef17127f27e9c1e8820fce4855f8fd07025eff3bd083af12eb702ae371efc8606c863bd671e0d774dc7bb1f0c98646d002191cb229e8a6678f7e7be1ee0f7176d89eeffc2d02e4896bc07bd319ef1fc1e3f1788b945cbbd508063b7f223e23ec90027ba55cd780de3cbd44bca4984792027df47272164f70383a4849794a4a34112e85149100ac03c3452ee1a6229f9d6c79f166c1833e4d331d736276d9f7f934c69ac48685fc92db65c74e4441c30587490301b0c06807cbf926a3624d9d435e4e0a7050521900c8a706e44669f355c82e4f4e28822411468a3616201040825720b90a706e457224c92649de2d0c511a01cc07193f77739cf0a242de9c247c94979a1427293160b85a4d0b8b75257) (wdv 0x430754504f4d66a263d21a04eb9d9c91e0472238e06c4e05111f3c5a4d468b44c8d06a88f1e21130188adb9147b4d903ee9bcd36ba61afe7f153a54e0f383ce3c089153b714f95e4aa7de4f91e207791e4b953fec1e859c90c8b803a6244f8253c99263290090311ad4b8fe148304d4805203844f0c41ee59dd29862a41cb85239373c97a96e1dec464ce17460d70e2e7972a545dced062122011807a4f84f42765d87a40400108104264b168be19e1210a4f79c8e909e19e485e654d74c3b0dd61b07d807361b3cc8a4259bee030aaefd88d70badce955105afa4fc4e4226498f2404006083162af0fc23c08475710a8f79e1883190d42c2a28742202220c2263a30323d441034e7e66d7c573e3cfc7b38fd605415b1fac87c79477f22b0abf3f77a1ab3f50efd5486d5f01fedb5441c04088a22241e4ab2b0f37c91f8392054124342a1f00e30c44283c4884c20251a233a2433040e32ea4638647ec73865a682099767d9e8c13099478e7c2563e7a4054e5e12efdf9edcbc49493125e4924626a885a49ec88953dcc81124b8b1fbfd5944261e8a3235fc05edd6f5953f3e7ee786fbae41f01a1f6c1e6c00790827bf8355fc5b4fc2dfbcbe0dfcb673a79298b665253c1f252b6e454428a429725314fcdeb141c446744801e129748902440fc0e5dee4e3f875770737271afd1811e0c78c81209dd1c0478e6ce8d00e3d0903ee2e8ea6428a486c4a01dc8c37b1fa0d3321dce03ccf1089de9c243e4c4b668509883c44117a786ab789ecddbd6e677381e678848de9c247c94ab9a142620f22117e7866b38c47c2c4647c459f38b68fc8fc8fc781808cc191956c7d3fc106f1fd07ce74a3ce88c8d6e07c07d4183fc88cc195f49d91b0c68c8afc8523ff3c7f662e3e2e0e0e021a1a6e5427b2322b8e3b43232d13181a5051b952515f4884abc64f5e9e33e3d33eceb1f911e027c79b0072211f1e9ae852a7d43d728ce30c68b86d4d332725c2a6c597c3c229b3004585b25c5d73a0a1243c1d00e21cddcb707ed252a691da23f0e8ef682125524e0043a0ea91d8765795de4275a0e2233e2380e3b)) (d 12 (wdv 0x4754494d0c6d6e3e48d6ed5d13966c49902ac2041331b34bb2890ad4841094a06e03c64f48525cdbe9a47f15a0e8ce640b66449656438389dcb5341899819195e4b9393a41887e27ce504a0d4b11578b127977e4a128f5be8d4ebfc8431b872c0c524c05c1a3619af086232198d58e68188dc70c06385717c92fc71e3c4f7c7cf166c1930eac40836e9cb9b7369ecc2827e3d78f0d80f08e3d48fa49f2b02120f09d1c4e1fa9a107e279ab010783819514d6260100465b52132799e80fc3f364c04297178b45073210881c22316920522ec10490bbd5b2811453934736a39e446a3b1ba2797370e13235704042672949274929369092f7244457021f89f193d40c8f4d231575dcd7573cf78adbc43521a0f3079a6221ad8ad6d0dde1f07f0bc1e1721b9f8957a2641e2b3d98f265b5f4ddb4d736053e586327190574981905563299d4ab5add389812c099c0d2a9810c0af8cbe4e1c4e1a663c6a5a1aa23363600ef7f2e78c79f4f3e473a667d507790194062d5a40690182512128944382d5ea673701d0431ee0c8334e80c92898944d7bd5ef3f4d10674396486c7201e327a68e9e9613f3d28d3f61f762e6e1a2e4ee0c0c4ce6e69656564d6165ee4c8cafa43f13e8285480fa452f198479c9537277bc8fd9a7344e8cd4f35b286ccde662cc4d8a92660ccbe6be5e8bc97a3f742d0466c5c01c803983302a26cbb845cdca99204fb9fb83649f74153f74d222c45bd727d97d9cc1cfa7d87daff77cc6f18dd401c85b4312466c6601de9fae01f3cdfdef791bcc33ea13cf182c982c470c182d33058f370f37114582387a46b6d82e8896460a55224066860a060ab982cf9b979b964556454efed716c88348cf10c03a5be4d33e7f3d32c10d02c9f24a793844e8822156c825dbf2286503cf3fac73763d638e9a669223d228e3899082bb3bf5a4854ffc8451d13fd0a24283cb009c3364c6276eaf0fd8c287e09a05c848cd0a06a03c61d13f4783c0f287930791e53009c3364c8797dba5d90f2c794742c848cd4987a03a0506834022c4036448884f0280836fb9d09fd3ee1ffd3df980270c103a64c20423fe7b763ff7d8c289f03d050cd0a87c03d007484f462c04520e4e8f75a7487d14bd0441a04400827271442f683924d132511324d241e4c132f111b50d52448089cf7cc0dff472b5cb8b11f7d6fca3d51e6407fd351e9c8f0fd91cff5fcd1fbf9fe647bbd7f1fcba8f8cfd85ad79d28ae97b54e4e8fd7431a725aa5d40e8d98d814083909a8d9b13941a41946f9065063d469061065e36ce7299550b492181600721c9ebfd327388dd939e9c9d7847c68f4d1e420181d21a347af390873815812d1fb0270267275eb023025cd1f1ce44e4bbca50c4921c1b007131f736e4a2cc3dfebc774ee98d4a3ba723338582efb0705be7a06060b9de35c8b93d72afd129e76389a7fa26313658c826239149acd66c5ca3083c20030b1df8b9fe8f5bbcf3c794ed123f32c999e430d15e320c9e6609c173af49f3dfcf3fd9c463b1183c1e0307a8c2814137c8e872fa1c8e36381c5e32a250af322139f20110d9532588988129eb4917480ab8f193ca1778c6c3bb87a78b509e363b0d86d368f16b3c9a2d3d9341abb7f97c7a45b210503342300ef475be1d76f1a143a6229c0f07c75361e113ad01791f0ff917418246703801c85205054118b080364242209e028041e6fe2b9525f) (uOx 0xe1c14ac20125688586490908430e1)))))) (wdv 0x607877e5273f773b8ec524d069dc341a4f8ad951284df9430193efdcb4a0229b503460c44427c8940f4649074447484a04501ddaeaa62c132cb8fc56d8fe39cea734e1c83f92704e69cdc79b29f8fc7809074f4e7c9512925460a8a347bb04eaee551fc50c40825439502d8f8a84ce1f72a18db0706a44040418db489318e52e0288cc498f8908ccb3428873fa56174d253744520bcf094a48279b65244fc8795fdba0fe0b677c0818342847581400426f2a478eebadef38e2cd83300811b36a6fcd8befb4e290530a4a418cce268f718618e382198b36902f49cd1c43a2f2124bedfdb8c5fe862f37833c8c960b3783c43c680d5ca29125bc88f86efbc9e31e31a215705223caefc533f04e59b06142a2240970f226688788e32264bc869201802e3d151151193c3fd58ece1b983ee1f19c9e001ac564b2fa7c3028458e0e3142c1980ef44dbcf10d0413c4431bb3d823262495d827a159969a996130477cc0f5a77f64acc5663601cf84b93dc95326fc099fb7371b011545240a4f93c06e004bf007c3e329352f0061a001c48e27))))))) (wdv 0x44cc1c5759ca773817b58f41aa994101f010933bf4600990c15b3e505759ca773817b20b9b8fd4101e3d093346238fc0e225241700e303c4fb3e6fbcf04f72032090c2938b18303f00c42bf184c840780078076020e3243e2080f5ec799ef3c13dc80c82434a4e2c60c0fc030cb3c61320d80078086801c54e23d7796f79e05f75c7b05b59aa8603e02430495efe4c828824c66221bd3e4d58b442482eb471b5eb3c08125180e80f5a989b303d526d9f310039e02cdf767c1052e0d))) h (by decide +kernel)
private theorem uCpI {c:Context} (h:known c (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 false)) : False :=
 Gap74.udq (d 61 znH (d 62 wtR (d 4 (uSL 0x26323442487722f7a15) (uMI 0x2632344248770077a9)))) h (by decide +kernel)
private def wfZ:=tree85 d (rL8 [wvD,wtR,zzZ,zeG,zD2,zyZ,zL5,zoL,zGD,zNp,zOe,zF0,zqN,zMF,zGK,zEx,zF9,zKA,zTE,zJo,zMi,zSA,zNT,zOU,zF3,zMH,qeW,zVr,zXx,zK7,zzS,qaG,zNa,zMb] wvD).get (rL8 [(uDp),(uRS),(uXO),(uRW),(s 3 12 26),(uMZ),(uVn),(uBL),(uID),(uAP),(uIE),(uH2),(uBr),(uML),((fun t=>jU (t%268435456) (t >>> 28))),(uFy),(uDz),(uE4),(uJt),(uEz),(uCY),(uDX),(uAo),(uJ),(uZw),(uKF),(uDs),(uX9),(uDL),(uKQ),(uGn),(uIt),(uGR),(uER),(uOj),(uWt),(uQ7),(uV2),(uGG),(uS),(uPU),(uQl),(uPH),(uMj),(uAe),(uWz),(uWp),(uad),(uKR),(uBi),(uUq),(uFv),(uM0),(uF),(uTR),(uFa),(uD5),(uCI),(uGH),(uCU),(uDR),(uE0),(uYz),(uGI),(uDC),(uOh),(uCx),(uNH),(uCA),(uKJ),(uGP),(uI6),(uWk),(uI5),(uEX),(uJF),(uWE),(uQk)] (uDp)).get (uDp) 7 6 7
private theorem uCpJ {c:Context} (h:known c (follow (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 true) 80 false)) : False :=
 Gap74.udq (d 68 wvD (d 62 wtR (d 81 zzZ (d 63 (d 20 (d 23 zeG (d 78 (wfZ 0x10d2010f51cdf860f8de297510d904de1819220e9ee303c2fe12da2af5cf43ae0bbb1ee9f27c2d07c78755cfcf057ea50fd0f0940ebb7b46d55c4f1f5d575187c604ef0bda2d9dec1329d5123c2e63ce9fa079d304f160b4826ac70368b2169ce3cb134453cd0a7b17f113f974b72fcc97efce3533a98a4c6a684a3a994fc992a93f04ffd5fa6a4b52674313a6a435293f09f9d4ca7e93f45fa2fc97ebf42381be2d7e6fcfa2cce11a4e41e0f069514c7485003910ae2159af3ca7cd1accd63e8814c10a0498992158242ba409eb03561839b000a449132a5428213c13a1242444280efba6c2edd1367cf452693493a48c3ce1e301172a942e93078a1d0ea180c6923218faea422399f90989f8e9df82778e01e330830b98e01e90c07f0b81742041f8fa1b21c18e985e92ce80bc3f4ba6cfc1e3e7c04ee278657041f143e6f721897e4c17dfabbaf83fb2f4ce7d27d209ea89a8105bf8fa4848f60113049b37cf21e96f503cf4304a5a302b34453c45d193c7d3c23e0328d99cc40731f997c9889f07fc67b6f990dbe1f3997d3e7e047aa2295f55251450949bc0a38b2878e540470a6a640c92421a56c28e2026c4c7e25e212434301f0ee3a2ff527727e93d300bc3049d31032b889cd977f090a27c9e13f2123342a1e0eeeabf0e03f647ae3f17f360e16762040ce360e0e02f6e0ea68080407e3f44f21f14e530efebe68932a47c81028e48051e06c4fc914400dba921607f7a67df3f3f73ad0847a1f58f4c2620faf93a1213ef42ec5c8bbcf01f1868a2d93c121f46a13ca64145360a2d85e16a1992efe0799d21220da7081245e134085e0e91ed0f43c304a4234b7cc390ee701e63c423d07a2a25313428262bd0aa1590e3c30ffeb5e71c9040b01099e47c04d8e2042be2118fe443a31ffefe67e52be70c70c97c18c095c0f02388f2639e19187e25760e83c48e23c43c7e7e5be2168342e290ee3ffad79c724102c0426791e543638837e2110de3c31fcf5fb52ff465789e4ccd0c3c45c22215fdf1f326611d6e8e89d4551099110f9fe3aa228cffcf5fbf2ff467f89e4ccd0c3c4fc22215fdf1f326571fefcfc9fc7d1099110f9fe3fa228ce5f9f1f696ef84bdb86cb61f2384c6dc191463f5e8315936a96b653a13944a8a018f295beba2258bef44720b0288551f90440090ae3c302d29717bfeb3e38b363cda2507d411ef2aa0f2380a3e14271fc1989e4415618cd04844385c20490c04026120cc05001308e23ca5c5effacf8e2cd8f564941f5047bc8bd3e470147c331fc1907e30f410323c282d8b27dce03ccf10da7090f44c4c44d0a1310949d0ba1706ea0b62c9f7380f33c4369c243d17129134284c5d49d0ba1685e3c2a2315343c5e10ee3e356896458258658216454c5825805805b0b065b058a4881685445700335655660a11822704f0f501c1ff9e9ff10f10c619c312023c1023c31407101a206dfa104206300941080ca7f49fdbf0fe22803e3c7b50c47fce2ff53f9fbc773dc771dc79d47cf811fc821fd3b0090126ec3b47c011e7d5e0f88bfc2fe98fda2b02fbad223fcffd57f3e78866186e1b816882208e194c1ba36132204cd836881320a10847fafe4c85a2701e647b935dbece17b21d4fe718c1e3f19588ef9ba1380e5b) (d 65 zqN (d 85 (wfZ 0x3c301138f9fc1c407ee436f37c49272eb1c1c271e7070dacf075a957b72eabceabc4442d3f2c8f75530dcb69248924dedc1111fedd7b742e478b911eead0e913ea1ab2440418eef48a82d0103fb34da15b53acf05c0bd811157322f647348bd90caa13640d8054e153a2bb157611e5519ccfbd958328d7c97a9b2f505eaabb09d762aec3fb269493a1cc243c400ef34f47b5052443a4d40e3f1dfce4cbd13666d4d9223367c1d7ca7956627fe42e822244088fe3ab62188242a240ee4cf8df1f47d38cc6047b1a21108f2f1a11ff904d827860fee863a14624241e0eefe7a78bf7ecfcc5c7c5c2c2cac2f95552bf2fa537053b2e0d694d9415549d5555b6a221fef41032726a19) (d 76 (wfZ 0xd03c1d3410307d70f99e32801f27aa1ebca639f1511f454167c5e4a0812434190eeb158452d483727da7a3c987664fee71f80b49f8270bcc6118fe362569f25c1f22371725cc6265c172ff8872e1d0721d0a5a2c9df3c8fa2e14c9f5293b84a319349abd28f1f212e9f49e9215acef4b2605e3b76799f4ec1933768cfa172204c8f102ddc98be621807e288fb5fddd204611e4124a34a013900bcd2260fa0892923f56219abf3d483927d27a3df87249ee71d80a49d8270bcc6118f6362369745c885c5c972f899705cbf63e1d0721d095a29aae2f71524f0657d3c907cf30f8ed4866a8d662cc5e9832a1508d211a11913a621f29e81fbf706715f5e91270324b03b38b18b1f4c21501836554c11355f4282664171e6606654c14c261234c45c20a4b043823028ee77564873b5877b95678841cfa61e37e0ebc1db39ed455ec12c72600ed04a412aee7a39db6ad70e6bb2332aa16124362f8ee92689ad809333a0afee3627d72ba01ee3ee65524cb61606b985cfae542655307c6ee62e63ee6ae68b233dcc21e363a1892434318eef4311ddcf93eb2c7241210364b04f227040f826103fd0ba15a7e7a3082453d1ff6f98fdfc66730f9bc0603398381c4c73739b0cc69f327238fbeb72126242c200ef51589a923af7f9f9f173757401325462b842f563265043325453ef57212524281b0ee11a4987940109d0e159f88d783239083496902154b03a9b010804207b4a9040072079e2c8190fce1084ef9218824362e0ee30622f9cbd3e780fac3251447b3c321f44b15649944f86e16a1826f1f9cfa6cb1cb41046d73db826103fd0ba0e32420140ee1134311f26f8facb4695e339f9ad3e791f247c08728cf94dc1791f264be3f59b52644e1f23f5f1cb45372e023d5a7169d49912647c995db0ad20ce7a7a57ccdba1ab2440410eeb03f0bfffef8e1b2d81c3dde3240c7d4197a2421ebd42df48e9fa3d48024f4120972c3193fa41a106233c298ee33ed711e79c54344ce2e5ad59229e1fcba5aa48e3d4149e1e1f7574f2e031baf36a21a5f19b644952b5678a161079e1198c09923359b95124831820d0a4229cf4d0a7053ee418909584aa2699e3064bcdd38dda0cfd6667f0f7e3d5ace192fd325f84e773ef66cece992d192ced8fe6d8fb609264bf2c125c165a641f536d8247cbfd3ef43ef5192c9992d192c9d067e3affd9ca220d243e4a0eec97b6fdcebf73d654fe2e71e8b7e12e3a4b8e0f7f8325ec5bfa6491923519f2a33b92c92e3992cae724d4307fb92c788f3d92c64b4648999246489bf73c609f78121eb243e450eef411b272f3e31e328b973a7b0727377192746c0f23363036f1413d4e21aa4e36e1bb1b91bbe7c07e187064d19b53e1487e8ba091362051933561bc2ea1242432210ee6a1c10f51ae6ffb51ccd67b3ec3d2f43d4f79b1aee3878f1278bd0789d2aa6a9e29d26a26bfae77b2507b22823e3c30bd1abefa077e6f45f979bc569bf31f800016fc549beae6f0b8f3649bd60ac5f4b85cf808026afc55c6ea2a22ebd1abefa0f7e6f45f979bc569bf31f800016fc549beae6f0b8f3549bd5caa5f4b85cf808026afc55c6ea2a22e32546bfcbe914c44f9548c95192e64a725154a7914d8fe07803c5eb38f5959239286487a07254f2b2441e30e26483247c1e3ebfcc6f9c81ca1aa243c3c0eef5cd897fdf8f0e5c3876c872f4e91ee4cc4f78f135c39bd16e313321aa1e3c30693d9d67bf087233180c166719821105743984c62121aacc84226d86d104c84420c965d1224a0e3ef8e9ee5ff2f0d96c0e1731823c190c6f4795cb61723a23d9c9e9ce27432632190e575db2126233c288ee7cd9e4f7713f041e041d0838188c7e2f0f8608c1f2e78c4841cc479021288f3d22114c137cb9e7c82186243a2c0ee4d) (wfZ 0x124f4ba303cb2343bf82702e85e0799963790f809739be00fcdf21022524178ee3c44103bf7c7feae20e1c0c8c1041a633d5b3f5d0efb8484f1a080ae8e919eaeadad93bde2105233c258ef3c4f163f84ebe5e697e92fced9ed8979d98fed84a04a13139baba3b1a7ed94a24a1713997a203a189242c298ee5e23fad799b109c716023960c9918164ec7daf7e44ed597b26817a144242e1e8eeaad0f7f06703743782739c40e37c86e70430f25f84fa2093b2123252a1b8ee10f4330c3c305f9daf03f72eb97065d098148dd7931bb7e3d093a5640b8de17a1a09eb134453d593cbc1185c19599599a8a920c8104412720da021906219202807b3480202f2158626527223b4e93727e82c50bf4ea04e202e9c83d404ec07ed64d3f8ca7597482e08a10224381e8ee7b77997e08f023a11df818f08e8079d3c84f204de6e8e862e2e8000423a0403ef4b21452436258ee5f568e75eaf3851e2a0d936368363c3216978f1a5782450a1a6f9bbe2fa16020f16859f20751226b3ffaa7b796008e0fce20fdea20bb2ea2303cd9b5c1f73acb4d028346d7267dbe3a04dae58a3e83e970ba1831ea23c4489ec392f465ae93f843f693b6e6dc2da8756e1107e132dfadc2dfc5bef95827376e2dcdb9fc5f8887e27f78d2afa2e30e7d7d3fd797a7a1018405a37afab19312195a5afaf932fa172fea2303cf48ab48d1df2e7c36118c64b8162408405b163181635a16a1a10859167ef97621e2eef4726af43c42db8aeeae6ae85e85e0be300f8cd54dd217948be90a14641549d441362bc46a1232434228ee3c44b9b9c99678c9fd0fdecf68719a8c080437395c4e477bf382ca67e322210f93f8c7a21ade7d63f3f179bd5e8211820168ef4fab0c984a325a2cfbeaf214624261b8eed933d7bffc0eb8107420e9e015e36602108cdc6420e465b43a31c0ea0271a1c0e9df21862430260ee3d)))))) (d 23 zeG (d 52 (wfZ 0x1341d5810f432b0453c39b7fffa17e93c13a272c5971e44e78900271613e383fd60c2e278c0017621eb9e52be853d56ee6472c300a4602986961fa4469b15a4d08f3065d99aaa21cc1ebd19edcaf7bf270d96c7b6372da18863db4a13d366b2e18ac56862306d0c3c64190c26a7224c0edaf4ca375fd7bfdf82f2cda30e3c1277484dc9b9f256e9cfab216bfef41035f3f1fc9e5695cd6942820e225140e8eed23c305b1e7f027809c84eac1c3c105c1d9c891c5cae88e4e8e2e662124352a1c8ee923fc0f80f41f02c8039313736167273f31e21012424150ee30103c8a9b7cc4e870c0e1e292d2127e3472308681b27092153ef1a4edf1c27ab61a1d5a26d18467f9638116444727c13216bdef4ca3c52fe1c0b33a42301426d414a12ab09a940f02b213bce297f0e0599d21180a136a0a42c5984d2e0f02b21390ef411a1a1797c9e57a9802b0054006920dbbe576e171ee53d6580d8c782e47940f451f1d03fc720e1c84e0da19baeb03c11593c4439b7fff217e93c13a272c6951644e7891026d593d363fd58b2e278c0017521eb9e2f467b723defc9c365b2394c4e5b43175d204f4b99cb862713a188c1b430f18b9ea3222b8f1ebd214fd25bc2639cb436029c6c0e9b1b8189d24014918992b0281b40208666000092a621662438280ee92ff7933f81f9e7c7f80fc32a14784f7ab27e4fd384088c9aaa083e0410fed21242436220ee3d7f03cce3f01e0401bd44f31bc68262009d212b7e3d97f03cce3f01e0400f56a2794da141310ad21237e3ecfe09e04e84f02e700f90c10df489f47c7509f08c1d3b21836e110f9c79d30cb1c31e13940b28134dd1507ed6212b5ec239) (wfZ 0x10f4a18baf26566c340d8381430060a1151c100ee303d1dfcf059db3ea729c0727409224ad0b4d891e104f1e101576ec8b284935aa613c118f460a1b447722801ea23d590c453504b13d482323f67c70e4c7b1c4e1b04e05c1f2b82e3385c38ba47a1e6aa1e4794c263c0f179c661d5d225c5e31e6b8b7755e9e6718c9e6d4e947e9097d9a921344f02da2b297dfb0e83afc1ea761ea7b084bbf4fc8820c13522160ee24972176259ddace616f880364d8fc0d93363c68764690c8314c8a1d26f48d25cdb327b6222543ec75c7661a3c4e671c10f025d09777098f09792218f6d104f4d9bcdde2f4914804bc90f48baea7216624382a8ee8aae4fcd4b33c09c8bf3f2f0f474e7267f8e50a68410108ead9b335a277a1e16e92a3343cf4ca30fb592445513cf29a3aea31edc67d7b9c7e44fa820f3d0a524c7ebcda1242e92f4d2e2c22f)))) (wfZ 0xf41032517e0f30e727ee701b31e1747a820f43e2cc560f004e0da16cde3c3057e1f38b39af79e05671e51447b3c321f4723255926514910008e1aa1c4ce37e1e62fcef7381731e2123d38487a362cc2621292270da17bce57e1f38b39af79e05671e51447b3c321f4823664992e910008e1aa1b3ae443c5031e8613bbf83781ba1b860271d31912372883c04992b6139529d2810f421242530200ef3d3897ffe30f7d31e6338c4718c9e30401022d0b2ad2b438b74354b4f8c904410d43498c223cbed151589a923a709ffc9af817280994104008534208f5d3f7f4a495b2164ae303d0e677f06f367606260e8c44123693b090f0049495984d2928e8a021e421e49f593d0974c4bffe21ef4c7313888c624f11e2a14aa954196d1aa54f89f1878c3c921f48ed1022ebe27fe43af82ea04d421008a1d1f8bd3efd7d861031428180ee9250f43cc77f0378d8ec061303918520964908e809339912a722804c821b47fe8798efe06f1b1d80c26072308812c91d824e809339912a722804c821c46f0a25))))) h (by decide +kernel)
private def wnm:=tree85 d (rL8 [zzZ,wvD,wtR,zD2,zUw,zTE,zyZ,zXx,zDm,zeG,qbF,zoL,qpu,zK7,zJo,zzS,qaG,qpd,qfl,zSA,zNa,zYc,zF0,qnZ,zGK,zGD,zKA,zMF,zMb,zMi,zSN,qeN,zOU,zF9,qd2,zNT,qnr] zzZ).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uA3),(uJ5),(uWg),(uLG),(uXD),(uH6),(uCq),(uIr),(uHq),(uKE),(uB5),(uPH),(uRT),(uNP),(uAt),(uCm),(uFk),(uTC),(uGD),(uCA),(uO2),(uIp),(uXP),(uH5),(uWB),(uWd),(uFh),(uEW),(uE5),(uAL),(uBQ),(uOh),(uHw),(uE6),(uCc),(uJv),(uNZ),(uQR),(uZe),(uWk),(uP7),(uSv),(uGO),(uIO),(uT9),(uF),(uaV),(uLv),(uCJ),(uJl),(uDR),(uEb),(uPK),(uS),(uAD),(uLR),(uMf),(uM0),(uJB),(s 4 11 24),(uAV),(uC8),(uSK),(uAJ),(uAG),(uDt),(uE8),(uHX),(uBJ),(uW2),(uD5),(ua0),(uKQ),(uHg),(uGI),(uBX),(uAX),(uSj),(uJK),(uCX),(uGX),(uWz),(uS4),(uAd),(uWe),(uIn),(uB4),(uDW),(uMG),(uJi),(uCW),(uCC),(uTB),(uDy),(uMy),(uML),(uOL),(uCG),(uEH),(uXK),(uVB),(uCY)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 7
private theorem uCpK {c:Context} (h:known c (follow (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 true) 80 true)) : False :=
 Gap74.udq (d 81 zzZ (d 75 (d 68 wvD (d 62 wtR (d 61 (d 20 (wnm 0x3c3032d01d3445553d5948213ebdf26ecdfd23084a0423991c3090aa4c8e5400bcf0006d1a852430951ee1c7b9b22308e5c31f6fc6f9f3573243aef0f032ee2f32b223347271343bc7074e0e2642e56321f07f76f6a0dec2f47d638601f31973845d6590fac32821c8191f10f20e234361d80e2a3a1431f3d1eb7ea61607016c1c0a21011c7cfa821ae8096843c147e875ba6202888c622306ecbe98fa9f33eecfc2c71978b1c1f2dbc4b0f1cea1ce58aa793e9f08dec9eda878d8a93e79cf5262a78781f21e3e87a2f05e8e122ddb7eb04e79f5e057be2bc80d3c00024cdf158a457802360fb21c04fa9f18f3e7cbdce33a108f43ff09881e8ca3c7a1301f34b05c4bd66db16f0ef9f22f4c18350649f4548795c82216cf1fe2c5a80899183caa157e104233c2480e6fcf2f6e6ddbeecec8aef310871b932c3a281a23ca910df13ee2a2a980a980b8f21c21fe2403efd4fecfedb73f1c6338c3f2b38ef8ef8615627f309fd3f9a3dbfb68d1d624fe7985589e7c530cc9ff22902fa9f9cf97b9c674211e87897d184c40f425c5a1281eb01c97e6bb653f7ebd11e88f8702bc2be22913192f6166d56929e18469d5a7fa68ae2944f2a61537ae44ca14623382c80e5c65cced8cf1aa5db9b9f9e5452b2518321412378a352f373ea1e1e8ab8494f1c41c5e3242125233c2780e6fc3b1db0f3b1d888ecc4615895e06231180c47f131b9ecee1108919402631ec0f6ce612503382680e221a23) (wnm 0x3c30835950b05d34441d3c1148755ba6cbe38d2576fd1980b2998290dcae5985c68ba4da3667a364da1a1e6c1b17cc663508ca2617f30ed96fc24fb667cb3ebd2ccb3049cb2ecc824a0480a5f202814b0b489080202f2d1a027652d6c22682e2aa1c534f8f3e55d3101d39798a90f4d40fa25e9ea83a0c124361a00e7a73a99c7b0ef3c78f4e6c4ac3124447c21a2c79d060d791c740ed821a16eed19e4f6fd7c23e7e7f018fc1e8c05a0899e0f3ef97c0e471ef87d1e421d8bca43c2562315e62fc441d3c4be1faf2683e4a526979083a1094ea3425e21214e72d4ce1f830ef3c78f4e6c4ac3124447c41a7ce8ff91c740ed421913e55eb2e6cb93fe655e09fc09fa13f058fe1ba2c21a204ba2e13932e0f97ecd3920022e472a07905618724342b00e4a1d2934453c10f6449393fdc1328d20e6739c413880459cbc1024dcb47253e7670571214724262000e7a72291f494312316f75782c59773775620465772e4a2074f921805b1e180182e453f8f0172312ea40fe2591e3e21a924342f80edebbe89f496e7eade45e45e03e44628d6e54d017da04311eaff0ea5f21c92e6fbf1fa4b73f4df22f22f1e2230a2ac8f4a6405f64042898eabe8f08f8ff3e01f91f244427256fa668d2800aac02c2fa17e93e0441920e335201580e6afd6d17f5cf1e5408961144c00fb00079842be430441f21690e5d34b010441cd05bc7f5d1ab6e7acb24905d63cda8ca6fa3685930002ed1950add521a0fe3b44c147c5dfd43b8ce338c9e31e22e95393cb89031e283dc090ecf51f5c310c4be3463a60e9c5d1e2290eee66ddfc604de774d9364d9336a3afa7988e6b9381b82c28d0702a44d6ee0681aa398e1778add8e3e39777f0422c8ded0445a2bf9fa3a5683e678cf2460ac08399ed5ce7913fdd0c79fcf11c238071fbf2ce2147342a2380e5bc7f47736ffdd9da389809e18dcd4d3086fa6a64ce4ccffe847a14524281e00ed0445a9ded9f27cdb53721e0e7845e91781c67233e1f18b45f3652ead1e30167ccc0c1009c4a6cc334b55f47d9a522b8ce4262b0fc441cd05a5238a49205fc3f475b3d1e8f4c0193d8962222041dc4478622bba00b2471ec0f74c2210be2727a3d9ae4ef377c17e66733780d183ca26785c86870595d9ae4a178bc943ca56210ae4ad15efcacb9f9c307e9f8c326e419c6e057787a0ef1093e9322047a590a1c09e422a3a55)) (wnm 0x5c1051cb3c87acb01718f09ca078620249b20a0ffa08a139ce301c6ac2f68f3a76cd813cd0289115426c3724062499224d83222e0487902413c1ca12424382380e3c3abecb9b92cece6701be5e3c94492d0649278248578e00911d309349ae17449305123c502acd05ba166243c2b80e3abecb9b92cece6701be5e3c94492d0649278248578e00991d2f9349ae174493050e3c502acd05ba166243c2b80e1c36c27bcbe6eed9b0279a051222a2c8b61b862849e69b0644b8190c8812741ca124233a2300e3b7b5e5f9bbdb9b813e6c0d1514ac5c8db0de28544cf6a6d0d455c2661a8a0a9e836a145233a2600e50e59e43d6580b8c784e503c864249b20a0ffa0ca139be301c3b633f65bb949d79780de5cf1a295a1a09e13d0fa44c48d3585a280a61253ca0aa6832a145233a2700e3c3abecb9b92cece6701be5e3c94492d0649278248578100f91d309349ae17449305123c502acd075a166243c2b80e3abecb9b92cece6701be5e3c94492d0649278248578101011d2f9349ae174493050e3c502acd075a166243c2b80e1d9b0bcf33339bfb66c09e78f24454411208086e84652370e88b81a0e88128421a201ae66c2f3cccce6fed9b0279e3c9115104482021bb6291b8a2408b81d1488128421a124243c2400efc50108ac2fc7fb9c05cc785f1ea083c005447e8c7fa09a1399e1c30cdf27437cbbacb01f2924246864a2800ba212801928d024c143d0a50f0aa103243e2180ee6c2f4ec37e5deb9701f964c8a5361c9a34202f0005658102ad419312a3d44931e14a124243e2600e303d2675fb1739dfb3330319b1e423092b072326022f8a033932937465001e1491e6062e26a2398f2675fb1739dfb3330319b1e423092b072326022f8a037932737465001e1471e6062e26a2398e59b51f61426e4fe9930178a64828211ca9d2009c51a2c204208e03932303e041772124243e2500e4a27)))) (d 68 wvD (d 78 (d 62 wtR (d 61 (d 20 (wnm 0x3c307f319d684a30f03934a8d00f52af20eaaf244559553cb010dd7d363e3b92c430431cbb7a2849f33e810a9eaa102f264997c1108ada32ebd0d0e81f378fd0bbe041e72a4d92654fa1115bebe21f28eaad0a2588b979a1c3a8428000f66ac270fdbf20e225221380ed15026270bdd3e3b4132aaa0a60997365dfc54c50ad1a14a7e5ae3fd0dfd65a647c0811b5c33c3f918130815f21326e2a9ab05cd04411353c2cdb67f332dd7e717e993c233a4672e608cf0c8919d3f8f5f832a3f8ffa9fa8c98c9861b3a8c88ca3f83f9233a7f47f3ebf5cc233a5e24fe4b17dff1fd86049e4330d4b038072e07dd012f9480e3c10f00142509723cb84210a701490e5c2707efa098a187243e3100e369a172955acee98c1131080b271211e2054119504525302650541013127413e25922224e92369a877f82797373713b908f847d1d2ca0a84d61682026e4288044ed212525302000ee82f0dfe05ce79e83e12020f627d30485d6789b0d1134915d210325301c80e1d26f2450817214a0723efc44ce1f830ef3c78f4e205895862458211f1069f3a8000f1040c740ed421c22f180bf28a782918c7f318c63198807888622e46423c2a289d66ba0847888421de17aae214634342680e4a10d044e4cd7197e97a2744f28d02083921e5f0cd9b162413cf9125d499272488f97e3fa20a1fc998f197f63e8ae8af08e3980e60797f3915c70e0af3dc397b2709cc283e5fc87a2120ed632fb5d1745e13118943cce48b892f93f1389ca3e5f24a179fed04493c99bc67f6fa2e8bc2f01c8462eb05e7b36c985c8503367f27a191eff86fe70cb4c8f8100fe26cb0fe1ae4604c28193b2149de1a39) (wnm 0x3c305f3eff809c78f9f898b0331988598848a91cd189c408f6212435281b00f59501134b0d05d3c44fe4e64bbf8badcfcc1fa4de5d9bb0f62ed081bb2e7e084d9fa5d2ba4b8bba5d0ba5eed99fa6e226b5f9273490f7fdf8319b3b3b27b4349432b45022d2d2e30d0d43231b431e32ef4c22034ed57526f5f1a0216d9e2319ee603d666571e61b80028d30829e04bc592caa3c80582d184db5702088a18624382c00e441d03e85ce2edbfb9ce83971712e80f90a07e11849e8c3c0f5e218b3e35338f61de78f1e9cd8958624888f8834f9d060d791c740ed4219b2e309ca40effbe0c4d3a749ea14884aa20858f8860c8488d423c4bba221c31e43be2f9f7f7fb3331f308784373534e227827a439fb1e72647ff427a12524281f80e453c762048cbf804213576b19773f41a63a60fe37e7a641c4fe02621c930c3032ec1c21c1a620881cafe5d822a30e72e7e20eff5f1a12325272ae92200a60c27f28000ce522162fe8f811f9cf9e032c728021381e060d001587fd6213aee453c762048cbf804213576b19773f41a63a60fe37e7a641c62621c930c3032ec1c21c1a620881cafe5d8228ade72323ea377d4bf3c1198d340851a20b903ce050f38105c3264120468842808bbe9a2210aed0445a1cbe627f7c63f51f8ee1bc7793b0660c4779313062c4cc067330c9d188b1018f15c5891803033c04fccf36e22b2ce23f7f5fcb37e4cf267a281861af0f013d24d1f3936033e1e4c060baace9914809e92691783d45f227abe54fe437f0065a4001f013813c19e1f88c25e20e325221600e2a3a29)) (wnm 0x50105f8ff59602f320bd1ed20470842412d187f572131ce5f8ff59602f320bd1ed20472154825a30fea0aa139be103c31cc791eb2c7241210364b0401c3048055826103fd721537eba731e47acb1c904840d92c10070c32005609857d7214b6e303c731e47acb1c904840d92c10072268055826103fd0ba15b6fcc791eb2c7241210364b0401c8ba005609857d0ba149ee3cb22f3899fcc791eb2c72d0411b3471f504609854537d0ba169ee11))) (d 73 (d 62 wtR (d 4 (wnm 0x14c50f436f65ae45d3262d1904e688b9d2e67c1fdad210424221600e2c9a3c67f4f862cd8fb249ed41277ed19327e7f23a0e424221880e44f4303c747356e1ad95656b7272045d9211121267352715219d13b052c04d85448504f87b852a14524382680e747356e1ad95656b7272045d9211121267352715219d14abac04d854485587b852a14524342500e743925bca5c5912d44a23548a44d8e4d468044676208f14029d1260804ddaba2200ae3c7d1f36511253b18dfd206fd3f5011a57d36c4eb2d46b23a6fa701c9c3ff49156447184a16724302700e50dfc0f33a42440da709383e0987e0e2251e1200e3cfcf470c4791eb2c70c9b464b04f000c85fb67d0ba12c0ee25d28f430d2cb2f02df9b351f5743a463f663c5a0dbfe1c2c7cb9247be2d9eb2b044b4b46b2b0b3727639276162eb4696259ee180321e3eef431c7b4e1f388791779e03f7251447f3c721f443536c3449944790504e14a10324382080e28fd4e7e1b98e71aa545a54a8d4a85364d8813d1a5d49b064c191ad21c3df4d2751b02ecb845347d551d3452269d2e4514bd46824d0ba1837e4af4c2da1c44d047fcfb323279447cb27b57711f1771f770a4eddc7a8d52cb45344aefc513eaa2fddd1b0f8c3f0242bdbbe216924322e80ec106a304470600601821e0241409838400c4933026a4050c3988720e4d60010682213cf08f50e015a1e908c206bbe57e6b0e09cb36ac7dabb46ac4fda320a481a5210424221680e3fe9a3f3942ccb40b337a0fc7a5a80f5e87c7f1f1fe93d723f7f2624ffa470f90f9ffc3eecc0263aef450dbe58e41dce02f642f8fd441e85f71f83e0ba10224221600e3c30d2cac250f3e4d2e3f5def9f1fe4d3fab27e0275266bdc3a3b34a6a1739e3c30fa6b1173253647af51bed301c534781c251145c388844dc88447e6517429944d622878f03d4707c8bba167233a2d00ef93be8b9157c623fa29e865c0e032f6313cb24c8b871dc889cee45ff5bf26c89ca4c878f15c4722ff339223a18724382f80fcf9395fd782f81fa1fde3cba737e43f3cf824e24dc9b9b3068409c21bb8e3f) (d 63 (wnm 0x5c1cf450dbb60598cdc86e9e4f1792c06432e48f0c9be4ec3760b106cc5228c898322146242e2200e305f8c815214485041840951e3dc0f91e47acb1cb41046d727cdf1d026103fd0ba13aee70564791e9930e4d0204669c9d1ba1480981f0202c98b21750e44b0d1353d303b65bf093f047cb3ebd2ccb3049cb2ecc824a0480a5f202804b4b489080202f2d1a027652d6c22682f4834fd233fd5c9fbbc628c698a328a5742e9a32fc82ec912222c6888911051e220881117a347182312ba2e22acfeaae14c9fc7a55c942326974a149d250a1f212ea752b2164eef230e5de3dc7b0f52ebe5f228440e072f97e01e42411fd04422e0808045df4780c10ea822347efdfc992feb2c7b1cb1e48a84a48f508049b0002ed188822bc2194de4e93658d1eaf7cfa11abc7b9491cca927f1938487fd1a0448f33a1accee874c7e076046846f0098f08d1b2118cd4ce283c8c30b8468d88407f212325302000e5134f4edfc37c8fa64c5831e09c50172804c9b91281fbac2154beb0453c38fff07b133272e2c434323512f4712e210cae3c31dc15fb5dbef333eab0ac2b2ac78a23c0f2548a28548a275d20388bb31344d42898f450843184655d42229c9e3f89fffb3dfb31313331e30302022b2378b232627cf37331ef1717434322421e25825af3224c8e66897dcab7af5329924123d304824924b309373a24de914f8bc5e5d3249b783c897a522347fbf0ff2ffd7cbe5f0f1016021313f1e873fa3cde5f0f6c5e2f439081647b8dc5df22146ece31e4ef7ee71f90d8fb511f5a4c5e85689a1245ecb0ee7946fe0f9ecb153213b48f27cdf1d05e414d09a161ee443d34f471b235e439a79bbb33302b8727531e3472d2b0d223ae05225b625825af323361015f43aa2418e304e2f1fda717ec5f6b35a0c4e4a24850dce6b13915e98af5cb178bd144d453948bde86fa23c4eb0338760c77ae5cb89b80004c95864509f4a64b87a89122ee41007f0e17721dc3e603d93bf3ce39e21064d638623dfa4a081088223d1721642e24de235d2d5cc384767f67b01e75ebb1e5a5cea631a90d785223b1a3c47411d5fb259b281483f5680aca166243a2d80eeaf5b80b2121420508260f0802938dc22e3388221241ecb2613f3ee0b9cf2cb5d1d3c52d134b81452fd1904bc216b7e4a39) (wnm 0x50b0f48b34443c303fdf62ff80bc58d8d990a0218669488945464bc9d0910a45143f8124342e1e00e1cd13c38fff07b133272e2c4345034f4712e20fd9ef252fa6e9914cee6fed9b2e4ec2011fa0cba4227289933504c890b2a4ccb8fe17a1e31e6613f8c1c07c71e3d3a9263c192168481ff676813dde2f1e11af331c1e6710c3c275082998a6105cef4e186790f59602e31e13940f10405987fd7210324241500e531b8b3ce78b366c791bd4a88ba53e04c9fbae20e424241700e3cb03134f53ee46799eb2c70414101f902c03c620854f826103e4f72174de3fdecbfe05e59b363c88841e19ca6c2a52a657a72644d14942e1fa61bb8e47e73e23f380f10a103c41c043cc4022b09883e1f07a165bf34f47773e4facb1cb41046d70dd826103fd7210dae441cd13c38fd72707b133272e2c434454f4712e21059e38beb0f109a80503c045c2937563e4714420c1242a1500e52faf6fb3df8379b3b3b27b00001e94d3b0d492d4127433fb20403ef261b58f1f9cfa6cb1cb41046d70dd826103fd720e324201380f28f43036fb0311b91baf2f1f03070323431fd452f053f2288123563263433fb42ea1ed7fcc791eb2c72d0407f26d73db826103fd0ba11d6e30f5de05f9a533997dd9d9389a3231e23c33b03237c326263ce99933233ff449a1fd5e35181365cce131b7998cc6664221e4923304893d25c48442111de469210503302000e301c2f05a6bcf7e9e709d0847a1e993ac26226914b90d561359c1854f34f42c08f3ab313793fbe7c07e19b268c787769f1a43f459049ab32668c7983413c2aa12424382480f608f3826ce664ef9f266c9a31e3bb4f8d23f540932ec4cc99a31e60d09e2aa1f21ec46f9cde18ff3e03f0c383268cda9f0a43f3850126acc99a33e1bc1fa12424322000ef4bace6e7f8739ed9b2e0d1223c9e3360c97c6f8a6499227fd21a18d3ef43b7dc0e23791bd7cbe3f0383c0e47439b2cbe0b3f8c086cc7263ab176ca2c21f52ffdc9f4fcf7e0de07e87ef217bd7360ba1f80bbc22d9f27d592462123242e1e00e41)))) (d 20 (wnm 0x3cf4f90212f8d0311a45593cb010aebe9b1f1dca10c10c72e7fae527ccf9621160f121025372f822115b465d489343a07cd4045a177c084927024be8e54fa1115beb421fdff12a22a9a310ab0fbefc0f338fc0781443f59c64f5a709ca6611dee2212f4f90212da21) (wnm 0x1343c10f4f90212b01cf93c44de4fafb47f3be9424a5247a4bbbbed2f62809233e947b1b5f260e524281d00e66cbcb83d878b8f9693b61fa289a00e2141e1200e3f0bf227263eae6f167261606a06444f062686b62e4e862440843e1e42f81e66e127acc95fde1d34719290f8659e00d65f55494fe7eeb75638f16f04bc14f04be9c6e651e1afc6e437d12f022dfd385c8e13a486b326197fd097a27e4ef8312245593c43c9a5ed31b88c130f8ba7d472799aa21063ed0a29c3a97f1f4f80bc583859d8780189393922399c844c4c48e62124352a1c80e2a9a13486a0f9eba5dd88f3b021ced1a15278f092e17379dc38574f182c9a4424a1308baebb22244ef8d03123593cbe373cc3869d9dfa4e13a4e39b546dc39b406cd9a3a26eadd17a1a62f516c2204b97085032b2cd88300ea6001560419a02a18c99be3240a805e8614514302080f421e678a4584e978db26607c198245e1b47620ae7a31e658fd0ab922521d61e2a316871fc0ee047423de0139e20d8b0f7409ea369cd95c09dab2bf2144252a1d80e2fe0bc0ba1798e03e22821fd7509f6689a495b210324241700e12f8f5023122d158453c73b4bfb13576b19773fe1a63a60fe37e7a641c626226408326c2632ec1c21c1a620881cafe5ce216834322a80ea26a2abf82f02e85e6380f88a08df509f6689a48ff1cb2141be12f8f503a1dfc1381742f03ccc718de839cde13cdf210225221500e12c2ddf23d7be0c580ba62159b247cde14e0e3351e1400e47))))))) h (by decide +kernel)
private theorem uCpL {c:Context} (h:known c (follow u72.get 60 true)) : False :=
 Gap74.udq (d 12 (d 15 zVq (uKB 0x4a206e2a05a48d41)) (d 15 zVq (uB6 0x12881b82888105a48d41))) h (by decide +kernel)
theorem uClQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x30 x19)
 (r4:wqZ x20 x8 x30 x19)
 (r5:0<=x22)
 (r6:wiO x22 x30 x8 x6)
 (r7:bZx x22 x30 x8 x6)
 (r8:weu x22 x14)
 (r9:wdV x22 x14)
 (r10:wjT x23 x19)
 (r11:wvy x23 x19 x6 x17)
 (r12:zFz x23 x19 x6 x17)
 (r13:wdH x24 x6)
 (r14:wdH x24 x23)
 (r15:wqK x24 x6 x23)
 (r16:0<=x25+x16+x5)
 (r17:woR x25 x32 x4 x16 x5)
 (r18:zsu x26 x28 x32)
 (r19:0<=x26+x0+4*x5)
 (r20:zbz x26 x28 x32 x0 x5)
 (r21:0<=x21)
 (r22:wiO x21 x30 x8 x17)
 (r23:bZx x21 x30 x8 x17)
 (r24:weu x21 x9)
 (r25:woy x4 x5 x10)
 (r26:zQR x4 x5 x11)
 (r27:0<=x16+(-8)*x12)
 (r28:we7 x6 x13)
 (r29:web x6 x13)
 (r30:0<=x6)
 (r31:0<=x17)
 (r32:wik x6 x17 x27 x31)
 (r33:wed x30 x27 x15)
 (r34:0<=x19)
 (r35:wdV x19 x30)
 (r36:wgw x8 x18)
 (r37:wgY x31)
 (r38:0<=1+(-1)*x0)
 (r39:0<=x32)
 (r40:who x27 x7 x0)
 (r41:wiS x27 x7 x0)
 (r42:weQ x3 x7 x16)
 (r43:wed x3 x7 x16)
 (r44:ww0 x30 x19 x8 x6 x4)
 (r45:wed x20 x6 x4)
 (r46:whN x27 x15 x6 x4 x14 x3)
 (r47:wdH x28 x24)
 (r48:wdf x28 x24)
 (r49:wiF x28 x5)
 (r50:wkO x29 x25)
 (r51:zf2 x29 x26)
 (r52:zeS x15 x19 x6 x3)
 (r53:wdf x7 x1)
 (r54:0<=x1+x7)
 (r55:zB4 x15 x4 x9 x1)
 (r56:wsp x4 x5 x10)
 (r57:wsF x11 x2)
 (r58:0<=(-1)*x16+8*x12)
 (r59:xJE x18 x29 x7 x13 x1 x5 x2)
 (r60:VzP x18 x13 x5)
 (r61:zga x11)
 (r62:zsL x10 x11)
 (r63:wmN x9)
 (r64:Xgo x20 x13 x4 x10 x11)
 (r65:(0<=-1+x20+(-1)*x8+x30+(-2)*x6+(-2)*x14+x27+(-1)*x7+(-1)*x3+2*x16+(-2)*x4+(-1)*x12\/0<=(-1)*x20+x8+(-1)*x30+2*x6+2*x14+(-1)*x27+x7+x3+(-2)*x16+2*x4+x12))
 (r66:(0<=-1+(-1)*x19+2*x8+x20+(-4)*x10+3*x11\/0<=x19+(-2)*x8+(-1)*x20+4*x10+(-3)*x11))
 (r67:(0<=(-2)*x8+x20+x30+(-1)*x6+(-2)*x14+(-1)*x4+5*x11\/0<=-1+2*x8+(-1)*x20+(-1)*x30+x6+2*x14+x4+(-5)*x11))
 (r68:bZV x13)
 (r69:(0<=-2+x19+(-2)*x8+x20+(-1)*x28+(-4)*x5+(-3)*x10+x11\/0<=1+(-1)*x19+2*x8+(-1)*x20+x28+4*x5+3*x10+(-1)*x11))
 (r70:(0<=-2+(-1)*x13+x20+(-1)*x4+(-1)*x10+(-1)*x19+(-1)*x5\/0<=1+x13+(-1)*x20+x4+x10+x19+x5))
 (r71:(0<=-1+x20+(-1)*x5+(-3)*x10+(-1)*x13+(-1)*x11+(-1)*x19\/0<=(-1)*x20+x5+3*x10+x13+x11+x19))
 (r72:(0<=-1+2*x20+(-1)*x19+(-1)*x13+(-1)*x5+(-6)*x10\/0<=(-2)*x20+x19+x13+x5+6*x10))
 (r73:(0<=x19+(-1)*x4+x5+4*x11\/0<=-1+(-1)*x19+x4+(-1)*x5+(-4)*x11))
 (r74:(0<=-1+2*x20+(-1)*x30+x14+(-1)*x4+(-2)*x10+x6+(-2)*x13+x8+3*x11\/0<=(-2)*x20+x30+(-1)*x14+x4+2*x10+(-1)*x6+2*x13+(-1)*x8+(-3)*x11))
 (r75:(0<=1+2*x8+(-1)*x6+(-1)*x24+x23+(-4)*x5+(-1)*x16+(-1)*x27+(-1)*x18+3*x32+2*x7+(-1)*x3+x20+(-1)*x4+(-1)*x1+(-4)*x10+7*x11+(-1)*x13+(-3)*x19\/0<=-2+(-2)*x8+x6+x24+(-1)*x23+4*x5+x16+x27+x18+(-3)*x32+(-2)*x7+x3+(-1)*x20+x4+x1+4*x10+(-7)*x11+x13+3*x19))
 (r76:(0<=x22+(-2)*x14+(-1)*x16+x30+(-1)*x3+(-1)*x1+(-2)*x4+(-2)*x10+6*x11+(-1)*x13+(-1)*x6\/0<=-1+(-1)*x22+2*x14+x16+(-1)*x30+x3+x1+2*x4+2*x10+(-6)*x11+x13+x6))
 (r77:(0<=x20+(-1)*x4+(-2)*x10+2*x11+(-1)*x13\/0<=-1+(-1)*x20+x4+2*x10+(-2)*x11+x13))
 (r78:zvb x6 x13 x27)
 (r79:qfJ x12 x11)
 (r80:(0<=(-1)*x6+(-1)*x4+(-1)*x5+(-2)*x10+x30+(-1)*x14+(-1)*x8+(-1)*x19\/0<=-1+x6+x4+x5+2*x10+(-1)*x30+x14+x8+x19))
 (r81:bZV x7)
 (r82:FYL x12 x11)
 (r83:(0<=-1+x19+x8+x20+(-1)*x30+x14+(-1)*x4+x5+4*x10+(-1)*x3+4*x11+(-2)*x12\/0<=(-1)*x19+(-1)*x8+(-1)*x20+x30+(-1)*x14+x4+(-1)*x5+(-4)*x10+x3+(-4)*x11+2*x12))
 (r84:(0<=-1+x19+x8+(-1)*x13+(-1)*x3+(-1)*x16+5*x11+x5\/0<=(-1)*x19+(-1)*x8+x13+x3+x16+(-5)*x11+(-1)*x5))
 (r85:(0<=x32+(-1)*x7+(-1)*x16+6*x11+(-4)*x12+x29+x5\/0<=-1+(-1)*x32+x7+x16+(-6)*x11+4*x12+(-1)*x29+(-1)*x5))
 (r86:wyk x5 x19)
 : False := by
 have r:present (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) u72:=⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,r72⟩⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩⟩⟩
 exact (wyU 60 (wyU 50 uCpG (wyU 64 uCpH (wyU 51 uCpI (wyU 80 uCpJ uCpK)))) uCpL) (load r)
private def wkF:=tree85 d (rL8 [wwB,zkO,wyE,zlf,zqK,zkH,zsO,zv9,zsE,zpJ,zyG] wwB).get (rL8 [(uY0),(uCF),((fun t=>jU (t%268435456) (t >>> 28))),(uLF),(uZX),(uA3),(uWD),(uK6),(uEW),(uOK),(uTF),(uQk),(uJ),(uBL),(uAS),(uF),(uJt),(uOV),(uOI),(uZM),(uWH),(uTS),(uZt),(uFi),(uCX),(uFh),(uHv),(uVL),(uBQ),(uGH),(uBA),(uAP),(uKm),(uas),(uLR),(uO),(uGY),(uBJ),(uTK),(uP),(uSv),(uSx),(uFa),(uCV),(uGG),(uZN),(uAv),(uKE),(s 4 9 11),(uE4),(uMj),(uA),(uDy),(uPp),(uJi),(uGp),(uF7),(uVm),(uSu),(uK3),(uMZ),(uVn),(uU6),(uEX),(uAa),(uDz),(uF8),(uLG),(uKy)] (uY0)).get (uY0) 6 4 7
theorem uClR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:wdV x18 x7)
 (r1:wdf x19 x7)
 (r2:wuj x19 x29 x18)
 (r3:wqZ x19 x7 x29 x18)
 (r4:zfW x21 x18)
 (r5:wvy x21 x18 x5 x16)
 (r6:zbD x21 x18 x5 x16)
 (r7:wdH x22 x5)
 (r8:wdH x22 x21)
 (r9:wqK x22 x5 x21)
 (r10:woR x23 x31 x3 x15 x4)
 (r11:0<=x24+x0+4*x4)
 (r12:zbz x24 x27 x31 x0 x4)
 (r13:xJ0 x15 x25)
 (r14:wqA x15 x25)
 (r15:we7 x26 x8)
 (r16:web x26 x8)
 (r17:0<=x20)
 (r18:wiO x20 x29 x7 x16)
 (r19:bZx x20 x29 x7 x16)
 (r20:weu x20 x9)
 (r21:woy x3 x4 x10)
 (r22:zQR x3 x4 x11)
 (r23:0<=x15+(-8)*x12)
 (r24:web x5 x13)
 (r25:0<=x5)
 (r26:0<=x16)
 (r27:wik x5 x16 x26 x30)
 (r28:weQ x29 x26 x14)
 (r29:wed x29 x26 x14)
 (r30:0<=x18)
 (r31:wdV x18 x29)
 (r32:wgw x7 x17)
 (r33:wgY x30)
 (r34:0<=1+(-1)*x0)
 (r35:0<=x31)
 (r36:who x26 x6 x0)
 (r37:wiS x26 x6 x0)
 (r38:wed x19 x5 x3)
 (r39:wdf x27 x22)
 (r40:wiF x27 x4)
 (r41:wkO x28 x23)
 (r42:zf2 x28 x24)
 (r43:wdH x0 x25)
 (r44:wdf x0 x25)
 (r45:xNu x26 x8 x18 x5 x16)
 (r46:wdf x6 x1)
 (r47:0<=x1+x6)
 (r48:zB4 x14 x3 x9 x1)
 (r49:wsp x3 x4 x10)
 (r50:wsF x11 x2)
 (r51:0<=(-1)*x15+8*x12)
 (r52:xJE x17 x28 x6 x13 x1 x4 x2)
 (r53:bZV x4)
 (r54:bZa x12)
 (r55:VFj x26 x14 x6)
 (r56:zga x11)
 (r57:zsL x10 x11)
 (r58:bZV x13)
 (r59:woo x8 x6)
 (r60:bZa x7)
 (r61:woo x20 x9)
 (r62:(0<=-1+(-1)*x13+x7+(-1)*x3+(-1)*x10+x11\/0<=x13+(-1)*x7+x3+x10+(-1)*x11))
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAB (l (q (jVn~wi5))) (l (q (a jVi (v 7)))) VqL (l jVxp) (l (q (qi4~zMR))) (l jVxq) (l jVxr) (l (q (jVO~jVE))) xLu (l jVxs) (l jVxt) (l jVxu) (l jVxv) (l (o xuh (q jVv))) (l FBj) (l (q (jVV~wgA))) (l (q (qEl~wf8))) ww3 (l (q (a (a (jVS~jVw) (v 7)) jVc))) (l (o zs7 jVxw)) (l (q (qNb~wgb))) (l (q (zs6~Fco))) (l (q jVxx)) (l (q (jVM~qmz))) VaZ xHz zec (l (q jVxy)) Fat jR4 wtP VeR (l jVmE) xpy ws5 zjZ (l (q jVmF)) (l jVxz) (l jVx0) jPk (l (q (zMY~wtN))) (l jP4) (l VFg) jUB xGf (l jVx1) (l (q (a jVQ (v 1)))) (l (q VKp)) (l (q jVx2)) (l (q (zBT~Fdf))) jOH (l (q (jVo~zUO))) (l (q jVx3)) xLO zh9 (l (o (q (qpD~jVK~jVQ)) (q (a (jVs~jVq) (v 6))))) (l Fdo) (l FcY) zh8 (l (o (q (a zj1 (v 6))) (q (a (v 8) jVQ)))) (l jVj5) (l (o (q (a qhO (v 9))) (q (jVS~jVC)))) (l (o (q (a (a (a (a zWY (v 7)) jVP) jVD) jVG)) (q (a (a (a (jVL~jVF) (v 3)) jVB) jVJ)))))
  (d 53 (d 41 (wkF 0x25c3906bf1ff30cb017989b5434c11c211104b53ab80901f141183ea011140035427711600a1341c0d82fd062fda292a80036b7085c01509c9ddc390617e3fce586580bcc4daa26471060c904b53ab80981f5f8ff39619602f3136a8991c1019192096a750540a01f05fb0c790d1d25222c300490c00d76470184284c2605f8720cbe3f949049151132908a00190500012a69301201e282fd0242e003732e764700980e1b) (d 58 wyE (d 9 (wkF 0xa8738724c18c2fc3fde3805c660878280f08034248e6828088f90440408d0b0640b93f2ff31cf02739ec94450cf41f100e8d33cf61a6c9457a846040c8cd0720b98767e5fe639e04e73d9288a19e83e8a4699e7b0d364a2bd42903021cc0617e1fef1c02e33043c14078801a14cd050111f20780a88f17e1fef1c02e33043c14078002a14cd050111f20980a88f0c9f97f98e78139cf64a22867a0f9007469f3d869b2515ea0f81890e9f97f98e78139cf64a22867a0f840a469f3d869b2515ea1281890e0987f85c658f651068a58f239e8825a7442a8f80907f1fe171963d9641829659239e8825a7642a8f809467d9cb77030c869f97f3c9872e04f38f142253931e20707260cbaf1425e5780c0779f97f3c9872e04f38f142253931e0c0c47260cbaf1425e50a40c877307f9645e3971ee3c4d8b223cc782025149832ebc55a3f0168de3f9c8b8cb1ec783051ec91c102632412d78551f0140ce98c700d7e3fcd6701732e0fc6a20f000b3d38f426c47a088148beaffd61cba5023c4c08223c079f4000baf1508fc04c2bf00c4f97e52432c098d7080421621e6904967905b082e90881689e4fcbfcc73c09ceb94450cf0c87d148d33cf61b6515ea14810323301b02e3fcc32d3260a0c7b5cf2ed784d1f00e3241e1202fc0c065f8ff02f32c05c65c0f63ac79658f63c826c236b80a44717e1fe32c700b8d43c32841e4277341611f20980811a130b8170c9f2fc1348658131ae100862c63cc28f67905b082e9701607e9f97f39639e04e75ca228e78e43e896fcf61b6515ea1281706e51fcc3f0b986c764b2943a2d09c3c1908ac63909eca8e01c628603305df89c2529b42129427397478046851e01f0bc14781afd02426203732e764700980e3f) (d 42 (wkF 0x19c0d1f500888101aa13b88b00509a0e06c17e1c831fcbfb09407c87a1f85201843c4a3803ac0444ba3f9cfe0ae69d023ed1fa3c239ab43006e9b2d76e5c706211e0b6051090a8780b82317ed14944401b5b842e00a84e0b) (d 14 (wkF 0xd85390ce0197f1ff47f5cb80be726eac3a7063c28f3105c3b37085022b5e03245c5fc7fd1fd72e02f9c9bab0e9c18f26638b8766e28d0a5682b03243df4f00485c006e5c40cc085e01841d31f8ff9fe18f3e3c79bf1020ba723f9d3af4e1d1f88505c8e0607f9f8ff9fe18f3e3c79bf1020ba723f0cb97f4e1d1f88505c7e0627f83bb87230c86189f97f3c9872e04f38f142253931e205072614baf142854af0189ef7e3fce586580bcc784054c91c40832412d784105570159de313f2fe07d639e04f71e51013b9603e302939629ebca28a09c290333bcbf1fe72c32c05e63c202a648e08088c904b5e1041541502e3bc11898fe643cce7378c63f41e011a0b71e851e35971102739df921c999b888fa0e0054c7811c54b8702037d31f5fe72c73cf37c4107f41f09e99761a3e2285c460526bfd7f9cb1cf3cdf1041fd07c67a361a3e2285c3e04e23f2e060317e3fcb464c5a31e03d44a8021c89502049af046a9c0563797e3fcf6580bcc781f434811c8562096bc23a82a050678617e5f85729516949aa8042a8210858fa0408ab7537444500bcc7193f2ff31cf027b8f288099cf1c301f443314f5e514504e1481817effe63fc11e6cec07fdb1e64600fe6cec6c34037a6d5b5e64e271c0d20ff057816524302302e986181ffd587cbe470a804f140e20101148e401fa0c80252f9e180db148e20502e20c0a3119a11c173fd8ceb261863f41ebe75e2d65c3c074b77ebff18f3e7cdf88105cf8721fce9cbb8747e2141711c0b4af18333f066d893265b90e1c88d902344ef73dcf4181df90e9d7f01914fd7e54ccdc00cc487bc08e085c380d93e0a237) (wkF 0xc31c3906bf1fe7b2c05e65103e863c8e1088825a74423ab80a0d7bf1fe7b2c05e65103e863c8e42b104b4e884750540a44707c1f6fef1cf1841821cd00f88079d3e10a20b320388d0a0580b9c7bfc2e32c7b2883452c791c991cb4e885552e2e05233f0e4193f2ff31cf027b9e4a202673cb01f20c98a7a7e4a28a09c1f03165c9f97f98e7813dcf25101339e580fa2198a7a7e4a28a09c290313bc11fec675a88b1e3f07af9d3c711d65c3c0818fdde0d2024941040248420a3d06120b032c3ece5c031831f25f912d0b2b018e58f10fc010f28b881412a5af1201003029c2b80a292180fc1711fccfe4e5f0994c08f931e221046932489c36532480ca6bc4422280a635380f97f3050f90bf1499a0d93602871b1e187d001878d0dd142351b5e191826026034e5050ea018724302582f2fe7bf80de85f9b3b025f6c7991804bdb2d00df6cb56d79968cc0288d219e6c86b816524322502e5133e1f8fe0b8fef3c30cb27c410b903e23c90c13d1051f1142e42066bbbe1f8fe0b8fef3c30cb27c410b903e33c90413d1051f1142e3e066bba6190f5fcd6739bc211fa0f03a4ba1478525c340955790ebf2a666e003e838346047042e140796f04808651340849e1e5c0c063fcbfcc32c07e65103f863c8e18f29a74417209eb80a9678ff39fe0773676047ed9a130f08f363da01bd36ada7a1327978e86908f82dc0b29217114170dff95feb899980ff4ccc91107c4ccca404f1e3d20e669e648888c027e827814524342182effe63fc11e6cec07fdb3b264600fe6cecb4037a6d5b4fb264e271c0d20ff057816524322382f6ad5a31ebf9f9c7e1110c238f407a6955c4528b87811abe3d7f3f38fc232144739407a6955e4528b878122ae63c19bfbc73c02c420c10e6807c411d3e10a2942c04ca7c3fcfceb3848a1e2f07bfa74c1328b8780fa8fd9350266cb8094fcd27a6668968129fec2898b8278ff0fecfd999878791a730a0a5c209f1c842404cd1c1d2d7985252e5703e4dcb8278ff0fecfd999878791a730a0a5c209e0c9c840404cd1c1d2d7985252e4f020a46704705d31e03f5ff8c79f3edf88107fa0fe74ebb874ebf8850b88e04908ca86a0bb197e29294da000f56bc024ba0417c03c979010ca2681093fb78068f824d)))))) (d 58 wyE (d 41 (wkF 0x1c397a4c1b71ac3f8fe6b380f337a4b87801135949efd42604aafaf97c272285285d24228687c0f4a70910030c9488500bfc148c46c208944788bde280509a8b070179c585b0822512ec7eba75b059af0db86b0fe3f9ace03ccde92e1e4044c9a4f7ea0f02569d487e3f07c946136a00984b8f8784d7f1440230bf70d61fc7f359c0799bd25c3c40a99349efd42204ad38d61fc7f359c0799bd23590f445749efd422048d3d4212880ccf8297e8120b88e6ef00a125140b02e15) (d 56 (wkF 0x150c3cbfe178e5d2811e24c4780f3e80000662bfc04109088580b921852ff70cb4c98407b5cd1e085e1040bf01036e72ff70cb4c4c201ed72d1c2080bf00e3251e1202e52ff70cb4c98407b5cf2e178411f00e3241e1202e97e8120989e6ef00a125140b02e09) (wkF 0x3d724c1aa18335f87fbc700b8d43c12041e000684b1d3611f20980a88f25f061719f1722efe780f8c34ca249e090fa210aa4a6db28a289205a040c8cd0740bdc7fc75e75e7ecec0deec999183d6d0df9bcbc99919583cbd12e049490a8760b8c38688de6f7b2c70d7080a09609e092a1c9b6c2082aa80b227341e3f8fefce03cd710109c243e52ded88504a84c0a5d7dda43f8fe6b380f35c405683c0109a727b6209359509815bbe2d28bf97f0ff59b02f2d72441412db04b45ef19be13b6c970b564968fcd01e43fb8d61fc7f359c07997c7a5c3c0089aca4f7ea1302657c5f17c13485051488d042834e1a53c121002285ea1c30efc2430f4e3c8f3f380f50948829c803d1380af4884171702983e91e9c791e7e701ea12910539007a2f005e9108c5c0a0e72430fe6fc7ef0e87079142409410f0f8a53bc09891125a018246683205c5e9cf279f9c0f726201fb43df3f788423f602481c4f9af17bc3a1c1e450902d043c3e215ef026245d6bc18246603205cc2bb0a2fc7fa3f7380b99bd614907a15149c690a3cde82a040890b0600bfc24305e71722efe780f8c34ca249e090fa250a649e416ca28ae2d020646603805e9174e2e45cfe780f8c3265124f0487d16851247904d94518b40c5ffae26137180e2d26406011d082cb011eccb089f747e0a462361044827c45ef140284d458380bce2c2d841120d763f5d3ad82cd7940c72a18335f87fbc700b8cc10f0501e20068534d0111f20780a88f2430690fe3fbf380f33d220213a0f101628327a691084a0f02d7bcd61fc7f7e701e67a44042741e230a6a7a691084a0f02b79c690fe3fbf380f33d220213a0f101e29c9e9a442ea0f02c77c4907e1fb450c13053004c00c0411415c2c0236fd9d7e7fbe3c0bb6e5c4a8c1e80694e9d39f6e507820426542f05ea1c3066bf0ff78e01719821e0a03c00150a69a0223e41301511e4860d21fc7f7e701e67a44042741e003c5064f4d2210942205af7b587f1fdf9c0799e910109d07800b14d4f4d22109422058f38d21fc7f7e701e67a44042741e004c5393d34885d422058efca732c1fc3fbc700f19a39a0a078004c28a68aba42202853e50dbaa1838ebf9ff18ae1b8179cb11dc127c638525c973451717c0920a140d0172433487f1fcd6701e6b880ad07900d34193db1084a0f02977cd61fc7f359c079ae202b41e4024d353db1084a0f02975f487f1fcd6701e6b880ad07901134e4f6c42ea0f02873cc5c7f3fb170f03d978e961e81164a4efa28781c4284c2c05d1df17c194850504c8907141c69c34891d34121002871fe3d8f1e8f3e1e07b371d0f10c3c03253d1d31703885098580b93c66bc2f78e03c6d92f08e088f0000a2f9a3ecbd852df835084a20333e5f)))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨r15,r16⟩,⟨r17,r18⟩⟩,⟨⟨r19,r20⟩,⟨r21,r22⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,r30⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r31,r32⟩,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩,⟨⟨⟨r39,r40⟩,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨⟨r47,r48⟩,⟨r49,r50⟩⟩,⟨⟨r51,r52⟩,⟨r53,r54⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,r58⟩⟩,⟨⟨r59,r60⟩,⟨r61,r62⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wjQ:=tree85 d (rL8 [znC,zyk,ztH,zxu,zxV,zyz,zqZ,ztD,zBS,zvk,zp0,zsw,zAW,zAl,zBm,zBM,zw7,zqp,zxQ,zBQ,zqW,zoj,zcK,zlg,zyc,zqj,zpR,znV,zod,zvm] znC).get (rL8 [(uSm),(uGY),(uA),(uEH),(s 6 11 5),(uQr),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uAo),(uKm),(uBh),(uAS),(uAe),(uAd),(uAP),(uAX),(uZW),(uAQ),(uJi),(uBJ),(uGI),(uKt),(uFV),(uKC),(uTF),(uAL),(uTK),(uAk),(uSC),(uQE),(uO),(uIf),(uP),(uQn),(uS5),(uOA),(uU0),(uIW),(uK7),(uOK),(uSl),(uP7),(uCs),(uBg),(uZH),(uSv),(uOJ)] (uSm)).get (uSm) 7 5 6
theorem uClS {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:wdV x18 x7)
 (r1:wdf x19 x7)
 (r2:wuj x19 x29 x18)
 (r3:wqZ x19 x7 x29 x18)
 (r4:zfW x21 x18)
 (r5:wvy x21 x18 x5 x16)
 (r6:zbD x21 x18 x5 x16)
 (r7:wdH x22 x5)
 (r8:wdH x22 x21)
 (r9:wqK x22 x5 x21)
 (r10:woR x23 x31 x3 x15 x4)
 (r11:0<=x24+x0+4*x4)
 (r12:zbz x24 x27 x31 x0 x4)
 (r13:xJ0 x15 x25)
 (r14:wqA x15 x25)
 (r15:we7 x26 x8)
 (r16:web x26 x8)
 (r17:bZx x20 x29 x7 x16)
 (r18:weu x20 x9)
 (r19:woy x3 x4 x10)
 (r20:zQR x3 x4 x11)
 (r21:0<=x15+(-8)*x12)
 (r22:we7 x5 x13)
 (r23:web x5 x13)
 (r24:0<=x5)
 (r25:0<=x16)
 (r26:wik x5 x16 x26 x30)
 (r27:weQ x29 x26 x14)
 (r28:wed x29 x26 x14)
 (r29:0<=x18)
 (r30:wdV x18 x29)
 (r31:wgw x7 x17)
 (r32:wgY x30)
 (r33:0<=1+(-1)*x0)
 (r34:0<=x31)
 (r35:who x26 x6 x0)
 (r36:wiS x26 x6 x0)
 (r37:wed x19 x5 x3)
 (r38:wdf x27 x22)
 (r39:wiF x27 x4)
 (r40:wkO x28 x23)
 (r41:zf2 x28 x24)
 (r42:wdH x0 x25)
 (r43:wdf x0 x25)
 (r44:xNu x26 x8 x18 x5 x16)
 (r45:wdf x6 x1)
 (r46:0<=x1+x6)
 (r47:zB4 x14 x3 x9 x1)
 (r48:wsp x3 x4 x10)
 (r49:wsF x11 x2)
 (r50:0<=(-1)*x15+8*x12)
 (r51:xJE x17 x28 x6 x13 x1 x4 x2)
 (r52:zhZ x5 x13)
 (r53:bZa x12)
 (r54:zga x11)
 (r55:wmN x9)
 (r56:zeo x10 x11)
 (r57:(0<=8*x11+x17+x13+x4\/0<=-1+(-8)*x11+(-1)*x17+(-1)*x13+(-1)*x4))
 (r58:bZV x8)
 (r59:FYL x12 x10)
 (r60:bZa x11)
 (r61:zsL x10 x11)
 (r62:zeo x6 x8)
 (r63:bZPN x8 x29 x14)
 (r64:(0<=-1+(-2)*x18+(-1)*x7+(-1)*x26+(-2)*x4+x0+x28\/0<=2*x18+x7+x26+2*x4+(-1)*x0+(-1)*x28))
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAD (l (q (jVn~wi5))) (l (q (a jVi (v 7)))) VqL (l jVxp) (l (q (qi4~zMR))) (l jVxq) (l jVxr) (l (q (jVO~jVE))) xLu (l jVxs) (l jVxt) (l jVxu) (l jVxv) (l (o xuh (q jVv))) (l FBj) (l (q (jVV~wgA))) (l (q (qEl~wf8))) (l (o zs7 jVxw)) (l (q (qNb~wgb))) (l (q (zs6~Fco))) (l (q jVxx)) (l (q (jVM~qmz))) FI3 VaZ xHz zec (l (q jVxy)) Fat jR4 wtP VeR (l jVmE) xpy ws5 zjZ (l (q jVmF)) (l jVxz) (l jVx0) jPk (l (q (zMY~wtN))) (l jP4) (l VFg) jUB xGf (l jVx1) (l (q (a jVQ (v 1)))) (l (q VKp)) (l (q jVx2)) (l (q (zBT~Fdf))) jOH (l (q (jVo~zUO))) (l (q jVx3)) (l (o (q (zEw~jVk)) (q (jVE~jVL)))) zh9 (l Fdo) (l jYw) (l (o (q VYn) (q Xma))) (l (o (q (a (qKu~jVT~jVL) (v 4))) (q (jV2~qXG~jVg~jVk~jVY)))) (l (o (q zj1) (q (v 8)))) (l (o (q (jVI~jVD)) (q (zTe~jVB)))) zHD (l FcY) (l (o (q (a jVQ (v 8))) (q (zPA~jVA)))) (l (o (q (a (a (v 8) jVw) jVK)) (q (zj1~jVd~jVq)))) (l (o (q (a (a (VLL~jVF~jVs~wi6) (v 0)) jVu)) (q (a (a (a (a (a wkZ (v 7)) jVV) wkl) jVj) jVz)))))
  (d 40 (wjQ 0x19c9b1c08ad120c52950816870726c22182474a89192a04fde08a18aa92b8898a9d21201803b63811721a05c8484850225) (d 13 (d 53 (uGY 0x2021904d) (d 52 (wjQ 0xdcf4d80ce4fde4fee5757002553e9600aa1d4862c89060fe797bc3fc3e8f9c71c9b4cb23e33c22d32d5b4d34491805e7fff3c5ef87fbe04e89cf1e0c9a242e44e39f065c9fab44890bf80ccee3f3cbb87f0f4798c64d4948f138009126ab528f0141bd8b90fde4fee575711354fa4240308d4503a375218b22418fcf2ee1fc3d1e6319352523c4e00052556a525f01419dfe793df0ff7c0dd1b9e3c59364c5c8dc73e9c9fab64c993872270352f9f9e5dc3f87a3cc6326a4a4789c8d126ab525d0912054576224e42450329f1f66a5e006e5c46ae085e018278ff3ce5e67e7c4ccc3c3c0cbcc20209d1cfc0c9c9fccd5cc2120bfc06e47aae41450f3dfb9d21278005480b801fabc09c1d1fd57a44e4d8e04418c1f8db575718d15105bd212018468341f1b8d12121548603048522d19a2428ecf53f7ebdfd999878781af30a0a274724f8e8e2626668e0edcc292972b81c0bdeb9922f5d7578f31f1847404bade580812e0f07c304852297dd7574f22781e896ae160f1d02f6383cc4f08bc02848cb86037822428ecf0f5fe1ff73f09e4ccc3c3c0d79850513a3927c74724f668e0edcc292972b81d0bdea002054401002981c2772d6f5d7578f31f28e5730975bcb01025c1e0fb1a440510182e57) (wjQ 0x3a0339383611120c3a64ae0fde795d5c009153a5802887527a18120ccad8ff9409edfb62cd8f3008790f7044cc19f3364891ba301629c8851fef39f3f3e26661e1e06bcc20209d1cfd1d1c7d4d1c1db984242e47038178de7ee0fa7d1e0fb9f000c64f99c275b78db3e085a16058ef143fdce79fbe4c731e3c1ae62040ce538fe0c673fcb329c3b6620a85fc08289990fc6ede7ee0fa7d1e0f5cf8006327cce33a7c66cf8216b01519e1e9c1d3c503c404dc6c889c17738906422020a1220909a411148909108a038df7014223fde73e7e7c4ccc3c3c0d799413923903f47471f5347074d010261090b91c0f5ae7fb9cf3f7c98e63c7835cc6819c647407f06339fe5994e1d28104c4150bf81051336220dc89fba79fe49cc9cc7cd64e607c65e119e5eb673a400270285b01c6265c381b9f9e9e3fa64e93a3e32e4e83c9782333d1b1c7260004e040d862cfe1fe7f8b363cd932441d5af065dd7922449d780998f08408284882426963224320b2fdeb10c727a126cc275b30957a28243cf7e633acbe0033523578124260dadc79df930f172f007c35704c1657dd147a127fbeff07e79f1e7cbf870e1cb8fdb18deafc410109d11c0b94e7efbf0799c672f84212e3d229eb5784ba8881227deb938361112f9afd13c999a9979850503a9a13dbf931a39852523a15c09292130d46ffb7ef0cb4cbb0821ed73c9c26d1b091f010a5cc1fbcf2bab8898a9d21201846a281c1bdd9925202027500311e4b))) (d 57 (wjQ 0x149d1e8604831f871a32b6110fd87a7f58e1866088b0092c82408be0041773f3c3e7fb38c63c2134b800a742823307edf00327bf9a0c59b23b4ea0721c083a00e3351a118ddb3f0871e7c51286041e75682a423a251428a4026b3b50a4522a3d748f5deb9d3d11e20340347029cf110d83d5f7e1c7c534cc912d0260eb0b0b0fb8e78210820039aa8a9f08410c0dc9dc200a947eee11fce8f48a17091052e60011e000031570afe0024a6848351bc9a03090b032a2a02530913132a00395722bc7fcc4e89cf1e0cf8228502174fd3a6e9b87445122c0e989c0ca1fc74c7c7f98ba2e71c32c428a08f4fae9b4d86a14924bf0174fd450266ab80983f97806f76a1422e3b48a4f5d23f103ee39401820022e47df450410c0f53e68906380fde0fe639680809e5aa2ab8492b803b47227e3fcc9d2738e04c27c50d24e50074c8026b4d869c5145c4c0c67e3f1fe64e939c702613e2869272803825902969b0d38a28bf018cdd61616070f5f38fc23220e72974a9f22106c1b978a3ee39e09e0003960aa2a7e7804303727066f5dbadeb1e1d10f241c796e787263ddb91f048938f0ae3e47ae8ea3c4e787483ca071e51cf0e5ddba1f08913a301645db089fef27cff86e8dcf1e2cba64c5c8dc73e9d3974dc3a6c9932e27034879fef27cff86e8dcf1e2cba64c5c8dc73e0cba6e9b874d93265fc0690f1feceb3a0a21fa0f7f562945c3c071120f0886e38f8a6999225a04c1d450266ab80983b5110a716a29b53d74ea74f8c9807d0794e74cf4fc72609f0206c277fe9f2f00def05ecc92901013a80188f625d) (wjQ 0x700c6c2224a508936114ad8450832d1a11))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wgU:=tree85 d (rL8 [zdV,zuB,zkR,zmb,zhf,zwJ,zzy,zuu,ztw,zna,zpp,ztk,zr7,zwb,zpy,zsf,zxb,zp1,zkC,zsC,wvu,zni,zwA,zs0] zdV).get (rL8 [(uA),(uZS),(uN3),(uCU),((fun t=>jU (t%268435456) (t >>> 28))),(uSm),(uDz),(uFh),(uad),(uLl),(uCW),(uCV),(uO),(uFa),(uJt),(s 3 12 25),(uAj),(uCX),(uOO),(uE4),(uIn),(uZ3),(uTF),(uTS),(uAN),(uCj),(uSP),(uS3),(uCR),(uVy),(uCI),(uG0),(s 3 9 27),(uBz),(uOW),(uCG),(uHG),(uSl),(uDs),(uD1),(uDL),(uK4),(uQd),(uIC),(uP8),(uAy),(uCJ),(uN2),(uCH),(uVp),(uP7),(uOJ),(uGp),(uGJ),(uA4),(uBX),(uFb),(uFA),(uDT),(uCQ),(uOf),(uOr),(uJr),(uM5),(uEw),(uBq),(uAx),(uaq),(uDW),(uAS),(uCq),(uGH),(uMf),(uG1),(uCS),(uML),(uaO),(uDR),(uSv),(uHv),(uBd),(uWz),(uQU),(uAe),(uOc),(uQ7),(uEW),(uGI)] (uA)).get (uA) 7 5 7
theorem uClT {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:weu x20 x8)
 (r1:wdV x20 x8)
 (r2:wdf x21 x8)
 (r3:wuj x21 x32 x20)
 (r4:wqZ x21 x8 x32 x20)
 (r5:0<=x23)
 (r6:wiO x23 x32 x8 x6)
 (r7:bZx x23 x32 x8 x6)
 (r8:weu x23 x15)
 (r9:wzr x24 x20)
 (r10:ze5 x24 x20 x6 x18)
 (r11:wyq x24 x20 x6 x18)
 (r12:zkP x25 x6)
 (r13:wdH x25 x24)
 (r14:wye x25 x6 x24)
 (r15:0<=x26+x34+x4)
 (r16:0<=x26+x17+x5)
 (r17:woR x26 x34 x4 x17 x5)
 (r18:zsu x27 x30 x34)
 (r19:0<=x27+x0+4*x5)
 (r20:zbz x27 x30 x34 x0 x5)
 (r21:wpJ x17 x28)
 (r22:xJ0 x17 x28)
 (r23:we7 x29 x9)
 (r24:web x29 x9)
 (r25:0<=x22)
 (r26:zJ3 x22 x32 x8 x18)
 (r27:zuX x22 x32 x8 x18)
 (r28:weu x22 x10)
 (r29:woy x4 x5 x11)
 (r30:zGy x4 x5 x12)
 (r31:zQR x4 x5 x12)
 (r32:0<=x17+(-8)*x13)
 (r33:web x6 x14)
 (r34:0<=x6)
 (r35:0<=1+x18)
 (r36:wik x6 x18 x29 x33)
 (r37:weQ x32 x29 x16)
 (r38:wed x32 x29 x16)
 (r39:0<=x20)
 (r40:wdV x20 x32)
 (r41:wwq x8 x19)
 (r42:wgY x33)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x34)
 (r45:who x29 x7 x0)
 (r46:wiS x29 x7 x0)
 (r47:weQ x3 x7 x17)
 (r48:wed x3 x7 x17)
 (r49:zkw x32 x20 x8 x6 x4)
 (r50:whw x21 x6 x4)
 (r51:whN x29 x16 x6 x4 x15 x3)
 (r52:wdH x30 x25)
 (r53:wdf x30 x25)
 (r54:wiF x30 x5)
 (r55:wkO x31 x26)
 (r56:zf2 x31 x27)
 (r57:wdH x0 x28)
 (r58:zeS x16 x20 x6 x3)
 (r59:wdf x7 x1)
 (r60:0<=x1+x7)
 (r61:0<=1+(-1)*x16+x4+x10+x1)
 (r62:wsp x4 x5 x11)
 (r63:wsF x12 x2)
 (r64:0<=(-1)*x17+8*x13)
 (r65:FOK x19 x31 x7 x14 x1 x5 x2)
 (r66:bZV x14)
 (r67:(0<=3+(-1)*x25+x6+x12\/0<=-4+x25+(-1)*x6+(-1)*x12))
 (r68:zsL x11 x12)
 (r69:bZV x7)
 (r70:zhZ x9 x7)
 (r71:bZa x13)
 (r72:bZa x8)
 (r73:(0<=1+2*x20+x8+(-1)*x25+(-1)*x32+x29+2*x16+(-2)*x5+(-2)*x11+4*x12\/0<=-2+(-2)*x20+(-1)*x8+x25+x32+(-1)*x29+(-2)*x16+2*x5+2*x11+(-4)*x12))
 (r74:(0<=-1+(-1)*x6+x14+(-1)*x4+x11+(-2)*x12\/0<=x6+(-1)*x14+x4+(-1)*x11+2*x12))
 (r75:(0<=3+4*x20+(-1)*x25+x12\/0<=-4+(-4)*x20+x25+(-1)*x12))
 (r76:bZV x12)
 (r77:bZa x11)
 (r78:woo x22 x10)
 (r79:(0<=2+4*x20+(-1)*x25+(-1)*x14+x8+(-1)*x3+(-1)*x17+4*x12\/0<=-3+(-4)*x20+x25+x14+(-1)*x8+x3+x17+(-4)*x12))
 : False := by
 exact Gap74.uci (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34)
  (efAS (l (q (qNb~wgA))) (l (q (jVl~wf8))) (l (q VCZ)) (l (q (jVx~jV3~jVl))) (l (o (q (jVW~jVA)) (q (jVW~jV5~jVS)))) wv8 (l (q (a (a (jVU~jV5) (v 8)) (v 6)))) (l (o ziO (q (jVR~jV3~jVA~jVQ)))) (l (q (zMz~wiq))) (l (q (wh7~jVf~zMt))) (l (q (FcB~wlS~jVQ~jVZ))) (l (o (q (Vf9~zMn)) (q (a (a (VQY~woT) (v 6)) jVn)))) (l (q (VOo~jVQ))) (l (q Ved)) (l (o (q (a Fxx (v 6))) (q VKa))) (l (q (a (jVV~wf0) (v 4)))) (l (q (a (jVV~jVT) (v 5)))) (l (o (q (jVs~whp~jVY)) (q (jVs~jVg~jVE)))) (l (q (jVX~jVy~xQp))) (l (q (a (a jVX (v 0)) zh7))) (l (o (q (jVm~jVa~qJn)) (q (jVm~jVj~zCy)))) (l (o ziE xRS)) (l (o xcm (q jVu))) (l (q (jVd~wgb))) (l (q (xsA~jV6))) zcZ (l (q (a (a (zRy~jV5) (v 8)) jVZ))) (l (o zrf (q (zzp~jV3~jVA~jVn)))) (l jVk6) (l (q (zrb~qXG))) (l (q (zrb~xrs))) (l (q (a jnG (m 16 jVI)))) (l (q (jVT~qQt))) jbk zMS (l (q qhD)) (l (q (jVQ~jVn~wuL~jV0))) (l (q (jjf~wjk))) (l (q (jBh~wiR))) ww3 (l (q (jVl~zuN))) (l (q (Vqv~jVh))) jhW ws5 zMw (l jVx4) (l jVx5) (l (q (a (a (v 3) jVF) wjq))) (l (q (a (a jVP (v 7)) wkN))) (l (o (q (jV3~jVl~jVA)) (q (qUS~jVl~jVQ~wi6)))) (l (q (a (a qSG (v 6)) wkl))) (l (q (a (a (a (a (jVw~jVr) (v 6)) (v 4)) jVM) (v 3)))) (l (q (jVa~jV9))) (l (q (jVy~jVv))) (l (q (qon~zh7))) (l (o zpw (q (jV1~jVV)))) (l (o zpw (q (qSZ~jVX)))) Xmq (l (o zs9 (q (XmI~wj3)))) VkB VnQ (l (q (a (a (a qvb (v 4)) jVB) (v 1)))) (l (q (zq2~qKu))) (l (q (a xrs (v 2)))) (l (q (jVg~zJp))) (l (q (wrF~wj6~jVt~jVF~wiI~jVe~wkw~jVH))) zl5 (l (o (q (a (a Fxx (v 6)) jVI)) (q (wmT~jVv~jVQ~jVN)))) (l (o (q (xES~wgT)) (q (qBx~wgF)))) qTZ (l (o (q (zHg~jVF)) (q (a jVC (v 7))))) zjV qtX (l (o (q (a (a (a (a (a (a (a (a (a (k 1) woT) (v 8)) jV9) jV5) jVd) wiR) wkw) wf1) zyX)) (q (wh9~wlS~jVA~jVv~jV3~jVw~wjk~wlU~wgh~zNn)))) (l (o (q (qTx~jVK~jVY~jVG~wgT)) (q (a (a (a (a (v 6) jVq) (v 4)) jVJ) wgF)))) (l (o (q (a (a (a (k 3) zMn) jV9) jVI)) (q (wmT~zMt~jVv~jVN)))) zre zHD (l (o (q (zzp~jVB)) (q (jVO~jVD)))) (l (o (q (a (a (a (a (a (a (a (k 2) zMn) jV9) jVq) (v 8)) jVP) jVg) zyX)) (q (a (a (a (wh7~zMt~jVv~jVK~jVA) (v 3)) jVT) zNn)))))
  (d 66 (uA 0x9f4061) (d 56 (wgU 0x861c16889694981051844d43e405e1cbc92ea4e1d060928f088271f356d041118ef1adff10509a8c06c2708909882043f46538805f0f634bca5f0609a8e08027fd8b6fd4601cceb238706b9e410609a8e0842779b3f07e514314d548f8087e54b9fa3fc94090711a910b02790981488407c49bcf1793cde28041351feb151bbc4a2cd40929a110c8277cc4b71a082232c47a4f40509b0c0702711e6d183e42088cb23d4fd39f47f49f90609a9009c270a062258207ce7f820507170f17375723f81b225dfe9ff9cbc42086a443009cf5cff08120e2e1e2e6eae47f1f925dfe9ff9c84e42086a403009c2818808fc7ea51943d1748f0085d4b7e9d590741f3f0fca28629aa91f11354bbf4f484907817023f109521e9005f9c5c537aaf20c81e23) (d 4 (d 20 (wgU 0x10d10dc382d2d252130ff204cfd6758f128c3c087cacecd013d69f2120bffcf1f3dfece03d42842c7a708007a604ecc2e20de92158ae77cf3f87f73807a850858f4e10007a6041bb30ba0640b7a81a10224301c84eafd92a9995fcff04aefe8f94fe2bfa50ffe7f8fe1f83fe7c951f82d2ff667cbf45d0dca262489e46624089d2387f4e7f3fdb89998799939850523a327be7137734a4a36745743211dfe3feb00f866c188120939b2e7ed9c2a249fc420668482d09dfdea1e31cf00f20a13638621eb478b14d8621e41c46a542e09ff6584654800459077e7f908c20e418268482309dfdf5e0c5933024111d9753854489e2e41c66a3c2709cf97dfe21473c07de3ca2b97e83efc664bc50df42742a0fc7f1fdce03d42842c7a708007a27003b30bc0cfa1342a0dc72606fe7efd22862a2891f113573a424836179f87e5143151448f889aa5dfa7a42483c0b811221) (wgU 0x219b870b25a505a621407c965a6800504bf97a5ab0417aaa7e42229e23fd0b9753ccb0179a04ed20473d10484d984be42064a482d09c0c41f659753824c98b268003b73f2ac08177fcff9dc841090885e13818816984fe87f1f9f5e8c19c18b5187ee0fc084ccd9932f8b0dea1350c4bfff5cbb3e3262d1a02f23cd1010e71081760fe5610a0b7463866ae4e0d81304628c358a32100216791e3a5c408858ff51ffa796f10b39a931082703204454e9111cfe7cfe7fb713330f332730a0a47464f7ce26ee63cd279a533a2ba1a88e7f3bfd6c0f98ec60006844f379ed70034f273cbf8610314261884e052ba4f1cefd3d8b362000a049dba5c01780d52ea4fc5c84e57a94a7e8b08ca90008b20efcff37adec10720c134241304e3fdc5f865a68005045fd2c1036f23de4f8ba0e325201584e551d242d2d310a03e4b2d34002825fcbd2d7800bd553f21114f107409fe3c675a00612f0f5d2af006de54bebe1e8464fc44b0fa5b5fe28143cbc05f5e86065ee8fe7d8bc6065dffcffdbba0ae8514909878139117e685fd259d07170117474047f2a40077773a9753008ac85e4be3fcf7b083c458c5945911007825909083a388bd77a0399d9f910110890259dd15dd160390c9c8620d0b8a813819022881624dfd2ec8b362cd93b14292a32f3e481616eed02036a8ad0bc8f97f37719c67278849463cf47a377a106d43d09087032c6c2cc0360022c4c24c05804ca4c0d30c042c62641329873a24624c826026c1321304c420420c2c8258feff4affe780a9d7e05e0aee7b4487de4f59e6261b6491d34e69efa61b0eedfefcbb7971cf3cf1f21cf2fcf12fe44bd031ee74732e7e7ee39f032144e70e736732731cf67eb0e72af216924322e04e3fc97c675a0e20a5187beaf00418f7b3ded3507a140deffcede9bf07bcf67d8fe7da3c0f14f22799fa33de7bfffcf03c6c829e41537e9f3a147242a2504e860d40319e20c81881c981a74c812a55)) (d 55 (wgU 0x10d2c2c39113020a3089a89c00bc397925d49c3a0c1251e1104ffcfdfd3161c5a34647e119b9c4cd0820e3351c1304e0568e440f9cff040a0e2e1e2e8e8e47f03644bbfd3ff39788410d4886013815bfc604289220002f6fde9bd7c20c245181004e3f10952268005f9c5c537aaf20c81e11) (d 78 (uA 0xb14259) (d 73 (d 27 (d 70 (uAN 0xae899b7) (d 72 (d 20 (uCj 0x1f10e8f18e18e609104d2b90f011f871b04b44909) (uSP 0xa3e2fa781c8e0710985309a190f02767d8c4811304b9)) (d 21 (wgU 0x593050382dfec4fb8f2a0488d0ac4c007e00099ece569044a3fa215a2f3c72bf5762cd8800281276e97005e028aa154f1721395ee8a58838fe5ede31cf0bc000c10de5707e3d5ffc11996c85c2efc2d43ca008e0cca4020904223080844603178a00a2144010608750b058e6703c1fc3d41cfedaf062cd87102811b264879347854489fc4253fdc8b65ff7811a64ecd83061c792f467f308bc05a6cd973423fc61fb367d88707b8e3a3fd79c7e32289879e2e243dfd78f9049ca4e1e84c4fcf72bf57313332022473b01174f9782014a2a27d884e77b1071fcbdbc639e17905086f2b83de47abe3c665b2170b9f85873b865fbfaec32cb5c8489f499d105ee09373abb5f840af0f838ef830c8ce076138fedaf062cd871048d931171479347a0288913f88506fff31f5418716305205c1087bcc80927038810784c1394356306a018ce21) (wgU 0x14310e4c0b0c5fd8fd431c740608d24810f49049976162092a7852c7914d074d8e882c5fe5fa7f25e2c6c1c2d6c1818c494944bc10aada5a7d93131880a1690e9870314617e1fd8dec70171a0b9a40878854d761ff2041c468502d09e0b568f88f63861a02984f2409e026debb0b826d38e880a50f9a74167ecfbfc72c8004a82af3f1ecfbd70d001849c48cf0a57f9e228e981ce6fe9cfd32782744eb9b1e273060f95ebc2827c654a9138e3f42a313d8b1394d101777f38f8fd29878b93912e1ef8ddc59d0710a0f094274010b02085d02d6f881c3897edfd17d3017866c40014093b74f800a154154f0b90819a930d027631307bf1195fa123a47012b8473472111ae0ae30a06311520300a08f3f100a21550a00a511520674810c41a1a1682702347f618e186b8221148648e089edb6ae9f99acd892215acf0d2090c80c00804460344321d96100b34db2122bf113e7c09bdb50b2b014b17223010400c4b48371e41e06627e055219aae0583fb1f02798b0170d00f0e4c291203cc6db56c1b9f466401c606603609d88726058c5fd87d0b18e3a028469238221e92845d858a4fc42953c8a683a6c7498a30b70de9017d8e02e34082cd1c110f136bb0c1899020e203301904f0588d1f11ec70c3405109e47044f0136f5d85c1369c744056a3cd443a0b0bf6460edbb9f0b1b3b221e0237e5636160a05ec8c291af87a923c8ca78749fcf110e4720f9e17f3b4799c2128fc421ea94003d308727011e94a71e8609b8e25fb7f45f4602f06664022048e664ea705a2a27d88410d49064138fd9fc8639660930563e43d9f7338b00f63e784a978d11f3e04d76fc3cbcb4049bc404079918bc18fc7a4f84b53bdfe886c93bd13e790a6f695966c0ab05e91d04300c566c592f3d0783327e08ad0d51f0260fec7c09e62c05c340383930a445811e636dab60dcfa33200e303321c04e4b)))) (wgU 0x11459213c51302cffdf027b773707070d01453f1f3651e002f9fb001d3726303365478383ed21ec6e38451d54725fc9fd3013833333020247675f9951513ec42086a402d09d2ff38599ca12784281e1c043e1242ea7d293621142915dc9cbff06ff72e183a62746a73cd09f0282f5cb9085eed8b7a7ea6e9484908cc87c13cc0b3fef0236ecd83061c791c1e6c4d8122f3f4e9b26204d923b367dc86b178e4d1147551c97f2ff4c05e0ccc8044091ccc9d4e0b4544fb10821a910bc27f89fe713c999978193985051b39983913e3a39718383a79a5252715d0e227616e1bd202fb1c05c681059a38221e04c75d860c4ca107101990cc27fe63ea830e2c605048c41ef302ce071020e08c271cbff06ff72e183a626c6a73ccb833e0505eb97210bddb16f4fd4dd290e61f880e9a2274c18882414340a24030348687af4393972108a17622a64f1a1d318d2d1ed0639a181849ee0449110ed164f2134af68f40f4098997d11060f3ed18d92c6382581eb0341a51c118a13de63fe69a000a590be076b137c1a4854999793a06822d040f10b8840271682981a783598a9080921c0f4273f9e00f911bd99843f1e1c3831e0071228d08c272862213032090884d0088c0638160209868262329a21669b4180c70c9ff74527adf85fdb1d85cb611e4c2fa1f4dc5dc1c6e5016f6bed1f399985b08585c16c1fbeee8f58a19588488404284286705810841890ac9459545506055ada1819c347bcf55f8bd9b16c1726c11e462f8571ec0715c7ee13e773bce367f8375c0f002c1702d84479c0940f99ae799c67400a62728cf3df9d2a086cb9193536854ef9f19d3c63863982884d2b91edf9e8a831690d126c85287c7110b517cdfdb1b0b09014b03b07680d0904bdaa9213616660a9f6646684e6011087aebc40e5144cfe7ba4b266626265e624246d29249e79ca4804c7a4253cd01991d0e1cf03112c2c7fa6fefe34fed7f9ff08dcff2ffe231918e8d1efe7fc3f97fe032dc6ae37fcbffa7ff2ee25c49c6a86214824342d04e39a7f46d347b380f32f80d036c7a7090f042ee72fa7d38ce2dea219b8e3614a3fb38fbf0fcc3f138c36103749c3f0aae8aaecb8079b030fc1b0287f825d477ab6130fcbb614f0fd15e4eb8106821ab24323404e29fe30b339424f08503c38087c2485d4f8f7b3ded3108a170ae050ba47444d110b7f3ecbfc9ec872e3dc7b8b166dd3831e3ec18a241ddb9762c7e4868df8e5144cfd187ba4f266626265e624246d6960009e79c00294c7a4253cd01991d0f1b7167fbb42799071737370b0b671707030f3b030a12375f756163f910d1af1c1fb51b91e31c75c20991c111f56414fc8213c7909da74fcf11c63dc64f4c398732e64891ab0e62c004f39c00a35225398a0648e30828a1810c271fde63f846fe61e83c658e1807c0b1d7f3d340959f023f22e07a13e328084023e0c136160e04e33bf077b4165d2eb13d209858ebe92ae1032e5d)) (d 20 (wgU 0x5a1872225a426204107b79d63c2891e83d7cecc2fad3e4209dc7f3c3cf7fb380f50a10b1e9c2001e23c09d985c41bd642d9bdef3cfe1fdce01ea142163d384001e23c0837661740c816f507420448643a09c881883f8fee701ea142163d384003c405c00ecc2f033e83d0ac5702247218b2225acc84f471167e7093e3fdbf3bfd8bbcdde2bb37793bbc86a8f1361a92efc1e0e124cf11e3af0d406a7c726bab3c51d9286a890c0ba1391fcfc0aa11c6c765b4da257641bc107e8933afece1fb87f1242248514d0a07a13f35f960c2feb93017866c8104e6cb93478652b529f85c85b33ba3f70ccf58e782e4210f791eb45f38cab5678472fb1073f707d9e6f18e785e4206f2b83de47ade3c655aa170b9f85d2b9677b5f7f035ef28dceeb7259cb01a8d286d23a0b3ac1ba1be50520cc7ebcf6ec26b70adf0ac21a10df85188ce0b413ff2c39f1e0c59b0e2081b262c18f2e8f0ceadd4ff885527bfaebc18b266048223b2ea70cf2de4fc5c838cd4785213818896b245351c6ac992ff4eb61cb832e4dc98a3f0064988776ecc514a1648e863f57f8ce1656047564d6488e6c86e066ceafe48087e665753d754ceae43a89c9029fea080256378ef2de9bd13aef20df8263fd1219f5fde70ff70ff89c847e430e68504709c0bf9432d31e09091b5cf8660b92fa14fc838c90804e13c3447f8ff79e03ed0514571e4f04001f1809c17664bc0e0017e83e8651f811237) (wgU 0x218705a5a621e11f42e5d281425429b11e03c980e2ecc4bead4fe42bafe20ff7d7f32c05e6817a3da408e1088825b30feae427adc08ff8c2673d50513453647801f4c0853326de6b2fb7c3e85b5b9b444b0c9ffcbf9e1c7805e18332a09b280f84251ad12855ff5058aa09a094848c0cc07e13c8114d31472a5a9a97fd417e1e5e0606164de8c2827eae829e3c2029defcae86893ba342f4f4dff2b2ac3c0be3c7bc3d3cb947cdfd749a47ad7bd994940ae87157a8b1bb3b13a9bf0f2f252913231b326241fa28c506133928d8d2cc286f53c72a5a9a97fd41761e5e065e4de4c2027feaa4c21eedecc28ae86223ba4f7895242b73fa2a53809e1cdcdc14153dbd7ee7f0bc8490d4806213dde5a68263e8bc32c3d8e40db4d23d138e12f906192920ac27185f97f437b1c05c682e69021e014b1d7619fdbfcca107101970cc274a7f90be3aa1ac6c762d06a6c8c2033206f41b51c406b0281d8c260d9cad72b60084490a2819b134273fd07e87c71e540911a1589800fc0000379679b79bf1790b91703112cc9f9cbf8201071700bc18198ac98a78288a329b0abfe9ffd25e2124032e1d84ec4e53f38923e0e2e2e82c846423e42168822ec2d25725802002b2104032e1d04ee92045353c551ce5168b5fd451e674847e5c4a4007c2d08726011efcaa1653fe25490addfe8a94e02f8737110115054f6f4f880a5c2f212435241a84e3c6a495ea94e2e6e6e0a0a9ede9f4f6e7f2f20e4351e1604f75735e6b5062c900004d8b72a81fd9d1ba37e2a426a5cf53fdbc5e5f70d96c9e0b26da190e87401dd6e8cb279b188c1b1f2b4f95aff6440a3d0a04180604040ca1d7f462f2cda30e3c918101ee9d2117ce8e4376d1f6d3e3742084a4c3609c0c40bf1feb2c05e6817a3da408e1088825b305dff3d5c8553f812a3b))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,r76⟩,⟨r77,⟨r78,r79⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wpk:=tree85 d (rL8 [zeb,zpK,zdK,zsz,zpX,zsb,zxt,wxE,zxl,zi2,zqS,wy3,zjc,zwe] zeb).get (rL8 [(uZX),(uSm),((fun t=>jU (t%268435456) (t >>> 28))),(uZR),(uVm),(uVk),(uZs),(uBQ),(uSu),(uVl),(uDz),(uWC),(uWD),(uOJ),(uA),(uGI),(uAQ),(uBA),(uJ9),(uWI),(uDr),(uAL),(uL8),(uWJ),(uAP),(s 4 10 10),(uCT),(uCX),(uHG),(uER),(uWy),(uCF),(uDW),(s 4 8 7),(uEX),(uFi),(uas),(uTF),(uQn),(uCJ),(uDY),(uKs),(uOh),(uFv),(uO2),(uH4),(uQ7),(uDy),(uSv)] (uZX)).get (uZX) 7 4 6
theorem uClU {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:wdV x19 x8)
 (r1:wuj x20 x30 x19)
 (r2:wqZ x20 x8 x30 x19)
 (r3:0<=x22)
 (r4:wiO x22 x30 x8 x6)
 (r5:bZx x22 x30 x8 x6)
 (r6:weu x22 x14)
 (r7:wzr x23 x19)
 (r8:ze5 x23 x19 x6 x17)
 (r9:wyq x23 x19 x6 x17)
 (r10:wdH x24 x23)
 (r11:wye x24 x6 x23)
 (r12:0<=x25+x16+x5)
 (r13:woR x25 x32 x4 x16 x5)
 (r14:zsu x26 x28 x32)
 (r15:zbz x26 x28 x32 x0 x5)
 (r16:zuX x21 x30 x8 x17)
 (r17:weu x21 x9)
 (r18:woy x4 x5 x10)
 (r19:zQR x4 x5 x11)
 (r20:0<=x16+(-8)*x12)
 (r21:web x6 x13)
 (r22:0<=x6)
 (r23:0<=1+x17)
 (r24:wik x6 x17 x27 x31)
 (r25:wed x30 x27 x15)
 (r26:0<=x19)
 (r27:wdV x19 x30)
 (r28:wwq x8 x18)
 (r29:wgY x31)
 (r30:0<=1+(-1)*x0)
 (r31:0<=x32)
 (r32:wiS x27 x7 x0)
 (r33:wed x3 x7 x16)
 (r34:zkw x30 x19 x8 x6 x4)
 (r35:whw x20 x6 x4)
 (r36:whN x27 x15 x6 x4 x14 x3)
 (r37:wdf x28 x24)
 (r38:wiF x28 x5)
 (r39:wkO x29 x25)
 (r40:zf2 x29 x26)
 (r41:zeS x15 x19 x6 x3)
 (r42:wdf x7 x1)
 (r43:0<=x1+x7)
 (r44:0<=1+(-1)*x15+x4+x9+x1)
 (r45:wsp x4 x5 x10)
 (r46:wsF x11 x2)
 (r47:0<=(-1)*x16+8*x12)
 (r48:FOK x18 x29 x7 x13 x1 x5 x2)
 (r49:bZV x13)
 (r50:zeo x10 x11)
 (r51:(0<=2+(-1)*x23+3*x19+x6+(-1)*x27\/0<=-3+x23+(-3)*x19+(-1)*x6+x27))
 (r52:zga x11)
 (r53:woo x22 x14)
 (r54:wmN x9)
 (r55:(0<=-1+(-1)*x24+x23+(-1)*x19+x29+x32\/0<=x24+(-1)*x23+x19+(-1)*x29+(-1)*x32))
 (r56:(0<=-4+7*x12+(-1)*x24+(-3)*x5+x29+x23+(-4)*x19\/0<=3+(-7)*x12+x24+3*x5+(-1)*x29+(-1)*x23+4*x19))
 (r57:(0<=x4+2*x10+x16+2*x11+x29+(-1)*x19\/0<=-1+(-1)*x4+(-2)*x10+(-1)*x16+(-2)*x11+(-1)*x29+x19))
 (r58:(0<=-1+(-1)*x22+(-1)*x6+x9+x27+(-2)*x7+(-1)*x12\/0<=x22+x6+(-1)*x9+(-1)*x27+2*x7+x12))
 (r59:(0<=(-1)*x19+x9+(-1)*x5+x10+(-1)*x16+(-1)*x6+x27+(-2)*x7+3*x11+(-1)*x22\/0<=-1+x19+(-1)*x9+x5+(-1)*x10+x16+x6+(-1)*x27+2*x7+(-3)*x11+x22))
 (r60:(0<=3+(-1)*x19+x6+(-1)*x30+3*x4+(-1)*x5+8*x11+x16+x29\/0<=-4+x19+(-1)*x6+x30+(-3)*x4+x5+(-8)*x11+(-1)*x16+(-1)*x29))
 (r61:(0<=2+(-1)*x19+x9+(-1)*x6+x27+(-2)*x7+(-1)*x16+(-1)*x5+7*x11+(-1)*x22\/0<=-3+x19+(-1)*x9+x6+(-1)*x27+2*x7+x16+x5+(-7)*x11+x22))
 (r62:FYL x11 x12)
 (r63:(0<=-1+x20+(-1)*x19+x12+(-2)*x13+x8+(-1)*x4+(-1)*x5+(-4)*x10+4*x11\/0<=(-1)*x20+x19+(-1)*x12+2*x13+(-1)*x8+x4+x5+4*x10+(-4)*x11))
 (r64:(0<=-1+(-2)*x19+x4+(-2)*x5+6*x10+2*x12+(-1)*x30+6*x11\/0<=2*x19+(-1)*x4+2*x5+(-6)*x10+(-2)*x12+x30+(-6)*x11))
 (r65:zsL x10 x11)
 (r66:(0<=x11+(-2)*x12\/0<=-1+(-1)*x11+2*x12))
 (r67:(0<=-1+x19+(-1)*x8+(-1)*x13+(-2)*x12+(-1)*x3\/0<=(-1)*x19+x8+x13+2*x12+x3))
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAG VSU (l (q jVlW)) (l jVlX) zcZ (l (q jVxg)) (l (o zrf (q jVxh))) Flh (l (q (qXI~qew))) (l (q jVx6)) (l jVx7) Xmh (l jVx8) (l (q jVl9)) (l (o jVxj jVmA)) (l jVxk) (l (o jVxm (q jVmB))) (l (o zpZ (q (qqD~jVa~jVA~jVg)))) (l jVmC) VPS VUA (l (q (jVc~qmz))) Fn8 zMS xPN (l (q jVla)) (l jVlb) wss (l jVlc) (l jVmG) xpT ws5 zrI (l (q jVle)) xTx (l (o jVlf (q (qNr~jVi~jVQ~wi6)))) (l (q jVmH)) (l jVlg) (l (q FTE)) (l jVlh) (l jVxn) (l jVxo) (l Xiv) VkB VnQ (l (q jVx9)) Xlq jOH (l (q (jVr~zUO))) (l (q (wrF~wjS~jVd~jVF~wir~jVe~wkw~jVH))) zh8 (l (o (q VYn) (q Xma))) (l (o (q (a (a (qOq~qV8) (v 6)) jVm)) (q (qXI~xtr~jVQ~jVX)))) (l Fdo) (l jVyA) (l jYw) (l (o (q (qcQ~jVU~jVi~jVd~jV3)) (q (jVf~jVR~jVh~jVw~jV5)))) (l (o (q (a (a (a (a (a (a wmT (m 7 jVI)) jVp) zI9) jVd) jVU) qew)) (q (a (a (a (a (a (a (k 3) (m (-7) jVI)) jVf) qc8) jVw) jVR) qnR)))) (l (o (q (a (a (a (a (a (v 4) wgg) jVc) wgh) jVd) jVi)) (q (jHq~wfP~jVr~wf1~jVw~jVh)))) (l (o (q (a (a (a (a (zzp~jVQ) (v 9)) jVX) wiD) jVN)) (q (a (a (a (a (a jVO (v 6)) jVC) jVm) wi5) jVI)))) (l (o (q (a (a (a (a (a (a (a (a (a jVi (v 9)) jVE) jVB) jVr) jVQ) jVX) wiD) qoC) jVb)) (q (a (a (a (a (a (a (a (a (zMX~jVC) (v 5)) jVD) jVc) (v 6)) jVm) wi5) xmz) jVO)))) (l (o (q (a (a (a (a (a (a (a xYi (v 6)) jVy) qei) jVE) qKu) jVc) jVd)) (q (a (a (a (a (wmT~jVh~jVQ~jVa~qw5) (v 5)) qXG) jVr) jVw)))) (l (o (q (a (a (a (a (a (a (a (a xXd (v 9)) jVQ) jVX) wiD) jVr) jVE) (m 7 jVG)) jVb)) (q (a (a (a (a (a (a (a (jlh~jVC) (v 6)) jVm) wi5) jVc) (v 5)) Xf1) jVO)))) (l (o jys (q (zwu~jVI)))) (l (o (q (a (a (a (a (a (qFj~jVi~jVI~wir) (v 8)) jVY) jVE) zBi) zsX)) (q (a (a (a (a (jVl~jVh~jVN~whA~jVA) (v 4)) (v 5)) zye) zwM)))) (l (o (q (a (a (a (a (a (a XeX (v 4)) wkw) xBf) wgF) jVy) qfk)) (q (wj7~jVY~wlU~Xk1~wgT~jVa~xVd)))) (l FcY) (l (o (q (jVG~wgT)) (q (zwu~wgF)))) (l (o (q (zMX~jVA~jVk~wgT~jVP)) (q (a (VQl~jVL~wgF) (v 3))))))
  (d 39 (wpk 0x1899059a05123fa26a3e008c3b424e2461c060920f0782efec25487a0011e86108f00a87da05fe42548f400479c989c578061120d0742e087e514314d35b002452e8e00b03ff28a18a69ad8898a5d11201603820f) (d 51 (wpk 0xc8c4d028b280f0ff39099cf54124d1532a00fbe0852e4fa796c3e0505f7f338ceb4144be501ef4255c3e3c6c3c071119309c2e7e2709529200f831e33107f00c2241e0f85d4079fc0e33a80430931003d0d44ae1f21f0f02117aa88208a03c2c3fb9c07b008401d0801e22200e5c1e23c8781215dfdce03d804200e8400f10128b5c3c42f90f024138b43fb9c07ba1073f200f10916b87885f21e0444ffee701ec0220e8180003c404a2d70f10be43c0948e6a80f0b0fee701ec02100742007a1a803970788f2260483f3fb9c07b008401d0801e88a2d70f10be44c08c6e2d0fee701ee841cfc803d0b45ae1e217c898110bdfdce03d80441d0300007a228b5c3c42f913024139223) (d 49 zeb (d 50 (wpk 0x4501e1612fee701ea121007490003c46409d70f08de43c0948ffe11cf01f68249209e8a003e30c800e5c9e496f90f810323301905dfdce03d424200e920007880b401cb83c4790f0262b8b097f7380f50910748c2001e23204eb87846f21e04a47fee701ee841cfd078853d70f08de43c07111920982efee701ea1220e9184003c405a00e5c1e23c8781315cd501e1612fee701ea121007490003d0f409d70f08de44c0944eff08e780fb4124904f45001f42e800e5c9e496f91381599cfee701ea121007490003d13401cb83c479130251f890b7f7380f50910748c2001e87a04eb87846f22604a273fb9c07a84883a461000f44d0072e0f11e44c0947e2dfdce03dd0839fa0f42e7ae1e11bc8980e223221305ffb9c07b00883a06021e88cf5c3c23791302227921d) (d 52 (d 9 (d 11 (d 40 zpX (d 15 zsb (uOJ 0x7f00e18e50020c12061e4362a1c223878))) (d 40 (uZR 0x3fb095292008f4308478) (d 53 (uA 0xae4243) (d 15 (d 41 (wpk 0x446c7074767c1a78727e0482bed0d694d53963e9a18a4612288b8ca40d47c4740a1fee8982cf39a781d25eccccf9809f28292ccccc84fa696666eda8a9bd8380fe078f75f2fa769cefa7966c351c9875428df1cb972be71f3cb007e8d270d1defc08708f49f1dd3bf9e7271e70f3b1f747272f474f270e1227b57f3301ab9d20b365fd4d1bd9327c809e2044d499213d294c9b6c8937a43f0248465c3a0b8e17d744e38faf8fc72e3dc79b1ee9cb9f4e5d0013b2eaec060df3178fc3f1b861063d8e6135d659e9a68e1caf8099ae6eb99b3b785e59b364dc102425438522f04aa146e5892317818b1c28887f817a57eb896f9d1c3a302bbe3a320bcb731b9c03840e055f2d6c55f02ac0e302acf4758ed0ab3c93a0707af820e12af0b7d3116f03d64674740bafff77f29e78dfcd714607be5194f2a629c042081ee6fc7b923428f06cfb9e6e8dd041f104213d87b4c51e06208ce0ba171179fc9f297891d478fc1f02c1f3cf87ea80a012377048cdc7717eb42dc7cb6f81a09853de0093919b1482e7c74cfc703f8bfd4fe38303fc33cc3a81003fa19c0fe78f7c7ae823de3de13f78613f1c9de14423362885c6a0f041c07c205129c4045c382419678b3bf47e0bcb366c9d860c84a8b0a45e095423cc9d962c8c5e064c7206e1a700a7c7804727e586bced17dc3becd9f605f00026acd917d645f58a0405e0be6040f3263c95c0f97e88d4e4db3c984d07a2620cc9e8f694731e21e12adcfd278dd3afb8658f639173c7e659e9a658c31317ac7de02e5789ec7ede8bce2187c0138826a86109d0f0214d925ba43205c673778f63f7b8658f639e104975967a69a3e7148f80a14e2e1ba079c7f1384c78133d3139093e530f80c866751a0cf1d308a099e0f4ef012623322305dc811d1d9e1e9f1f9c23e6687ebfdee5cf71e4c0814dcb9f4e7d386043c7a32245b72370374fc46cea5b2c984d07a25f4c9e9179404e6f882048cd05417252014e831cb451bd02d51e815ce823d0864315a88cf4747d3528be288c72082099b1102fc72b1bf9cdc5c41df59ac36ab0af840205c21d5c46632afb729f6b3d3e27e62110f4d21d7f8106233a2905c7a103c060f8503414c2a1305a4c4dba2190ccc932b14dac168c542620394ba7723f1baa614f25f5e75b96e7b71bd781e029ed30a7cf7a45d6e5b8465b86e1ba7e0f83d179a2e049c8ce0ac1722fc6583f0478d7ccb3ce1822e3398e5c3008f306f047a1fce1fcdca09e70ff20ae87f43fce0f0e0de89f90b2099d1742f33d220fa53cc89999f3013e686848a8c048717109f60f327b6d2d3d2aa432814523342285fec8cfdd904a38cde8ff0fe16b8fe7bf8ff3666253494250d85b0ffa922d89a251b0362b32b3fbd2526ccc29046705c0bb273bf47e0bcb365c98736183137161c8be72e4cc3875658b231b81a23e3888d49180a40c43d2202800c77bfc2f2cda30e3c115109cb8b0e45f3a721f06118dc0a8fe45) (wpk 0x1b9c111f06a088291fe58af87cc61781742e70174e13269a45e13513151543958bc0ce2ee906eb98fade13c09d09df063fc30626e3c3913e72e5dc3af345918ae06d271baec7ede1781742e85d3e10489a38a45e135127455ce2918bc0ce3f083504412a621fed8af8d8bc0ba17380ba709934d22f09a898a8aa1cac5e06717762e087c705040700e87c2f90434083fd4a6a8f52ae131983c66683381d49f8e08640a91ce257010534261b85ffd4a6a8f52ae131983c666833b13f1c10c815239c4ae020a6848340b826f44cd51c72ae131981866683381c90427e39fa0548e7115c0494d09870176f44cd51c72ae13198186668339a084fc73f40a91ce22b80929a120d82eec00d420221b2b1b2e84fe633040cce27303a89fa611092c4428f3115c0494d0987017d4b8a6a9ae131994cd067613f1c100f540a91ce22b80929a110c82f0c5c10f8e0a080e01d0f841aae938ef6c189e2633299890ea4f7e2068150430572b80829a110cc2f8d271936c184f131994cc48721109f1d405410c15c57012534221a05e11a6482bf7e04f26665e063e614144ce260e44f8e4e4c60e0ea654548c5703683d7efc09e4cccbc0c7cc282899c4c1c89e0c9cd8c1c1d4ca8a9189e06d078e22352460290310e33)) (wpk 0x29360d2243423e404121e0cb1efdcd3f0be5cdc4c5c9dc28289acac8be0cac9dcddca8a918be0750775f5f7cb5f970b4b4b4cb1e1ea14545570145a14b574cb5e5e8d7034a789f9fbf7ec98bcb366c9d860c84a9522f04aa1361cbd962c8c5e068c7c6d8684707c67578179c761bcd9d97858f5133939391be393507975182b1dc09292140e82f8eb93b602f40de363b1782cd4871389c437a3a281eaa182b877014534281d85f5c6d79afdf813c99997818f985051338983913c1939b193995152313c0d6ee344108e0f9054bb052bbac3636d2202800c7720afdf813c99997818f9878513391113e393931838382020995152315c0e2df5fbf02793332f031f30f0a26722227832736307070404132a2a462781c5bd12002a11f0106a09ec62ab9e4f08c830314011b03e541822300c1383707e4c8922d03463bb8ea7d1b204641806a008d81f2a040822300c2f83f2644916818b1e644f9fef6e0e266616a604f0842025ea65c44fa63de5c83c2426de45f03ab7bf2f9eff1ae3f71581be561755815e144a050dd6e0f22115f08f3cf2e50f28948f13931ae0936746745ab0e17bb9c5f0bc11f178f5e2f8164f03c2393e238163efaa66c1a163cf13c8f84e4f98132bef80835044f8e5bf3dfcfb363d5817b60001b566c8bc7363ec59bb2040dd91781ba3dd1cfa787df366c1ab017b60c01b566085e39b1f65c810b2040dd90bc0deae7fa7f596d8e01821e02eb28f4db5d070c7c73cf010302301785df9a7fc75e8fcc5815f91609d4581178444f81f0af2462bc19910222f0fcf18f8b2e443cf89f0faf2622f0310486c5c0b8d3e3ebf3bf2e16967962e963c3d369696ae0e973696ae996bcbd1ae0694f0a5ff7fe27098bc263d3138001e100807ca61f01908cea3418f1d004f281411e0f27781128e27f78fc50e04e38f71e5c3061a60680207c11e1e88c9b962c98313f01c4fc137e8fcf166cfb02f6c30626ac58b22f1cd9e68d3b2c59b322f0329b97e67e0f63cf81e791273318781edd38e1cd441103884cb85e1717f85e59b461c78230213972845f3a721f06118dc0a65e4d))))) (wpk 0x2ca03c3f81467500861130787b2cc5c1f1d187810dfdfe4675a0a22fa0f5518b83e3230f01dc39fd135520461da1271230e030490783a17501e3f81467500861130787a23062e0f888c3c08afeaa20b)) zpK)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,r58⟩⟩⟩,⟨⟨⟨r59,r60⟩,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcU {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r14:(zy<=1))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r58:qlA zg zi zR zth zm zh zP)
 (r62:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))<=zPay))
 (r85:((zg1%8)=0))
 :0<=(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx11:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zR-zT)/16)
  let zdq15:ℤ:=((zg1)/8)
  let zdq16:ℤ:=((za)/2)
  exact uClQ (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq12) (x10:=zdq13) (x11:=zdq14) (x12:=zdq15) (x13:=zdq16) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx11) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx7) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   zbl
   woX
   wug
   wuf
   zdj
   zhH
   zbE
   wxG
   wxy
   wpE
   zho
   zYx
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   (zsV r41)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (wsy r62)
   (zgT r63)
   (qbt r85)
   (by clear*-no;omega)
   (by clear * -;omega)
   qv0
   zRn
   qbJ
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jBj
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zg4
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zmx11:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zR-zT)/16)
  let zdq15:ℤ:=((zg1)/8)
  let zdq16:ℤ:=((za)/2)
  exact uClR (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zR) (x4:=zT) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq10) (x9:=zdq12) (x10:=zdq13) (x11:=zdq14) (x12:=zdq15) (x13:=zdq16) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx11) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zzd)
   om5
   wvW
   wuv
   wrq
   zha
   zki
   zdr
   wrT
   wqV
   zde
   woX
   wuf
   zdj
   qhw
   wqM
   om2
   om0
   zhH
   zbE
   wxG
   wxy
   wpE
   zho
   zYx
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (zkD r21)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   (zdl r30)
   (wrj r30)
   (qqZ r51)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (wsy r62)
   (zgT r63)
   (qbt r85)
   (by clear*-no;omega)
   om8
   xDP
   (by clear * -;omega)
   qv0
   zRn
   om6
   jEd
   wui
   qbm
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zmx11:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zR-zT)/16)
  let zdq15:ℤ:=((zg1)/8)
  let zdq16:ℤ:=((za)/2)
  exact uClS (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zR) (x4:=zT) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq10) (x9:=zdq12) (x10:=zdq13) (x11:=zdq14) (x12:=zdq15) (x13:=zdq16) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx11) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zzd)
   om5
   wvW
   wuv
   wrq
   zha
   zki
   zdr
   wrT
   wqV
   zde
   woX
   wuf
   zdj
   qhw
   wqM
   om2
   om0
   wxG
   wxy
   wpE
   zho
   zYx
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (zkD r21)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   (zdl r30)
   (wrj r30)
   (qqZ r51)
   (wrE r55)
   (zkQ r56)
   (wx8 r58)
   (wsy r62)
   (zgT r63)
   (qbt r85)
   (by clear*-no;omega)
   qvT
   xDP
   qv0
   qbJ
   jsS
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   zPH
   zRn
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zmx11:ℤ:=(max (0) (zth-zdq0-zh-1))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zR-zT)/16)
  let zdq15:ℤ:=((zg1)/8)
  let zdq16:ℤ:=((za)/2)
  exact uClT (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq15) (x14:=zdq16) (x15:=zdq3) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx11) (x23:=zmx2) (x24:=zmx4) (x25:=zmx5) (x26:=zmx6) (x27:=zmx7) (x28:=zmx9) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zy) (x34:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   wug
   wuf
   zdj
   wrx
   qhw
   om2
   om0
   qIy
   qRg
   qcx
   zOc
   wpE
   zdC
   zho
   zYx
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (qqs r23)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   (zdl r30)
   (wws r41)
   (wrE r55)
   (zkQ r56)
   (qci r58)
   (wsy r62)
   (zgT r63)
   (qbt r85)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   zRn
   om8
   qlc
   xDP
   wui
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zKN
   wsv
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx11:ℤ:=(max (0) (zth-zdq0-zh-1))
  let zdq12:ℤ:=((1+zmx11)/2)
  let zdq13:ℤ:=((zR-zT)/8)
  let zdq14:ℤ:=((zR-zT)/16)
  let zdq15:ℤ:=((zg1)/8)
  let zdq16:ℤ:=((za)/2)
  exact uClU (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq12) (x10:=zdq13) (x11:=zdq14) (x12:=zdq15) (x13:=zdq16) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx11) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx7) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zzd)
   om5
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zj4
   wyR
   zbl
   woX
   wug
   zdj
   qcx
   zOc
   wpE
   zho
   zYx
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   (wjE r16)
   r17
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   (wws r41)
   (wrE r55)
   (zkQ r56)
   (qci r58)
   (wsy r62)
   (zgT r63)
   (qbt r85)
   (by clear*-no;omega)
   om6
   jsS
   (by clear * -;omega)
   qv0
   wy4
   xHe
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zRn
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev zkB:=(uA 0xa1405a)
private abbrev zdh:=(uGY 0x22810455)
private abbrev zEL:=(jU 7379603 0x3f0fea318401d839a56209c0012be51)
private abbrev zZw:=(uZX 0x307e1fbd32bab96226aaf4849)
private abbrev zM7:=(uAA 0x9a42402520203b)
private abbrev zkT:=(uMI 0x29f228406686f37b9)
private abbrev zUS:=(uAQ 0x984a25554221)
private abbrev zhY:=(uPy 0x4cbe3e4c4022686f37b9)
private abbrev zSv:=(uCU 0x34fdd2509ce9000bf4b10579)
private abbrev zEP:=(jU 5345806 0x5ef7e412b64f86df889805f9e58)
private abbrev qkg:=(uW 0x918647244020414d212544)
private abbrev zJy:=(uE 0x8641404571)
private abbrev zMk:=(jU 6361739 0x65fb9cbc011eb4b10579)
private abbrev zE8:=(uaK 0x50df2be71f0d8f0f9bc1e8d0831405030ca57ca9)
private abbrev qtS:=(d 12 zMk (uY0 0x97caaf023a9712b22b9))
private abbrev zXM:=(uAr 0x94217a34)
private abbrev zQU:=(uBS 0x8162710455)
private abbrev zyU:=(uA 0xba4245)
private abbrev zT3:=(uAA 0x9c607e62624147)
private abbrev qbO:=(s 5 11 8 0x1c101c72033290594a2a95)
private abbrev zXp:=(s 6 11 7 0x100911a0240881c20855)
private abbrev qpq:=(uW 0x60c02678616069696b2345)
private abbrev qgw:=(uU 0x819018e8161915e2c7)
private abbrev zO2:=(uOy 0x8111f42506408210c104)
private abbrev zYP:=(jU 5280270 0xa7c14a101916379bb3f9)
private abbrev zMO:=(uLF 0x171ebf1fe4d96180b9cf209da408e7a20a22612f9)
private abbrev zJH:=(uCU 0x34fdd2509ce5200bf4b10579)
private abbrev zV2:=(uDh 0x4551c201f0885481)
private abbrev zMJ:=(uBx 0xc945457b408081)
private abbrev qpL:=(uAz 0x939319e54)
private abbrev qm7:=(uG 0x12a20178844c)
private abbrev qoY:=(jU 5317258 0x8c95fdb02d720a5d25701)
private abbrev qd7:=(jU 7475856 0x234d7dc53935001429b060928db8dda1c9fc9)
private abbrev zWC:=(uPI 0x11d8fd1e3a98510a0140880b40a90cd492902802d0a00f1e22443ab41308011a19511)
private abbrev zHj:=(uYW 0x275cebcf00ac27013320fcc1d)
private abbrev qng:=(uIE 0x4aa170a331788c4030)
private abbrev zGA:=(jU 4264586 0x5ddc27bc01e2ce33a)
private abbrev zJC:=(uA 0xa2405e)
private abbrev zGg:=(uO 0x874)
private abbrev zWM:=(uAQ 0x964a265c4020)
private abbrev zHp:=(uGY 0x22c10459)
private abbrev zG6:=(jU 5282575 0x3e20f898800ac423ce343e50)
private abbrev zow:=(uAQ 0x874e2033316c)
private abbrev zuT:=(uP0 0x9be26201a223ce35bcdf0)
private abbrev zx2:=(uAA 0x9742402621203f)
private abbrev zBj:=(uDh 0x4150c30770adc02f)
private abbrev qek:=(uBK 0x3f3dfe3f07c5f5a6182f7d88213799e1ae3a174c5d6ad1e8a1f37b8)
private abbrev zzC:=(uDL 0xfa3c1e5f9961a6780012eb43d2f71c8f99e210ae78)
private abbrev zqo:=(jU 5282575 0x3e20f898800ac027ce343e50)
private abbrev zAn:=(uG0 0x3f8e0fe39b260c3af004185df168f08080ff970)
private abbrev zqd:=(d 14 (uS 0x1fce1fc63da618e5f80813245c201e7a043304c2beb8) (d 11 zAn (uAD 0x7f387f18f6986397e0204c91708079a812cc13081feb8)))
private abbrev qd8:=(uE1 0x1f841f826d2410ce126140e0cf39027c878a0)
private abbrev zHB:=(uP0 0x9be26201a027ce35bcdf0)
private abbrev qdZ:=(uDL 0x797d1e1f2fccb0d33c000975a1e97b8e7f9e210ae78)
private abbrev zHI:=(uas 0x7efbfe7f8b562c06efd860c4d5911cb4178e6cb9b3b4c98f9a0bc)
private abbrev qeP:=(d 75 (d 6 (uB 0x50d0086) (uAv 0xfc3f9fd35f3869860bdf62084de277827b8f173c9e6ad1e8a0f1f07e3787c)) (uA3 0x7e29fa67ec7a78e1043150763a7898e9e2777f4a3ec4f))
private abbrev zUe:=(uJ 0x1fd7f3865869863971f020593173f8f6fc13081f6b8)
private abbrev zwn:=(uF 0x83efc60249046e940004c11102a6ab48d2ade8)
private abbrev zDz:=(uIv 0x1fe587f8e0d3a70e3c5fc0a1228c8bc35e4431c44c4af5084)
private abbrev zAj:=(uaK 0x2fc61feb4d30c05cbf004da6784b909c707fd04c)
private abbrev qga:=(uC5 0xefc70848902403450102a004520aa9928244892bd0)
private abbrev qsK:=(uAX 0x1fc61fc61a6986397e0204a245c240e70f0dc13081fa844)
private abbrev wwK:=(d 53 zHB (d 19 (jU 7445009 0x337f1cd9306dc00802c2ef8f62ae12b7f0) (uBL 0x58f7f963dd38737e049022627c81f3e808115624f9bf8)))
private abbrev zhv:=(uAB 0x825442402621223d)
private abbrev zmj:=(d 6 (uAu 0x2fb7e5f86e0db2edbc78102845343163c4a6667bea143408a2b) (uBX 0xbf3dfd7f27c4f3cbcf6f8e448b116d81423e929a64f9dfd2a47a8551710))
private abbrev zi9:=(uM 0x408d256)
private abbrev zdD:=(uMI 0x10f7c87901550ce6b7378)
private abbrev zkV:=(d 3 (jU 5280527 0x1f21f20f2009aa0ce687a8) (jU 5280527 0x1f21f20f2009aa0ce08ba0))
private abbrev zfs:=(jU 5280527 0x1f21f20f2009a90de687a8)
private abbrev zpH:=(jU 5280527 0x1f21f20f2009a90de08ba0)
private abbrev ziq:=(uBL 0x2fc70ff4cd183165d3902628d1012e61091660fe540)
private abbrev zjI:=(uFA 0x6fc27a6f77e3c6d6c6c6c9bd7d83031393d8f37d66faf69c4e1c7cbf1dc)
private abbrev zhs:=(d 19 (uBh 0x3f323d7eeb18c8f4c204de3c7b934a47c613527f43c) (uAe 0x7e647afdd63191e8828558f726948f7c013527f43c))
private abbrev zst:=(d 6 (jU 6361502 0xfe1ebf11ac6323d0fc21080a44c7811788ff8b4a4f00843c) (jU 7442846 0x3fc3ebf9c75c71c8fa4fe18618259298f8095d91ff95d34cf20a2884))
private abbrev zpM:=(uL 0x31d7)
private abbrev ztJ:=(uP 0x5444adb35)
private abbrev zcw:=(uP 0x5656d10b6)
private abbrev zqJ:=(jU 4264716 0x1e6fac617d62120f528578)
private abbrev zqb:=(jU 5278345 0x122fa4c42cfc89d8)
private abbrev zzW:=(jU 6365838 0x687e79806043a5181c80842afa0)
private abbrev zvE:=(uMS 0x11f7ca884904aaa51002ba6d10fd24ae8)
private abbrev zjH:=(uMS 0xfdb2e9f4dc6986b90390df9b2f58209978bd6bc)
private abbrev ztj:=(uZR 0x3237e691fd67f8d844b08468)
private abbrev zlr:=(jU 5282321 0x7d7c1f263c80e8012df90b27f3d087e5b)
private abbrev zve:=(uVB 0x19be6f1a07a01ae67d1f9bf3)
private abbrev wz5:=(uM 0x404d659)
private abbrev zuA:=(uAF 0x45d0480231048062)
private abbrev wyC:=(uA 0xa74061)
private abbrev zjp:=(uAQ 0x89522034312f)
private abbrev zbr:=(uGY 0x2341045c)
private abbrev zm1:=(uZW 0x18bf0fdff3ba99e2272e74849)
private abbrev ztS:=(d 83 zbr (d 4 zm1 (uJV 0x8be1f4fad056182710904f25c51)))
private abbrev znp:=(jU 4231943 0x2f8f03c49b1)
private abbrev zdO:=(uP 0x5f4ce102a)
private abbrev zs2:=(jU 8528526 0x785fe0ff793fb9c9e3f4123e814021dc4271)
private abbrev zkE:=(jU 6357642 0xc27e7d20007c3da020ac1)
private abbrev zit:=(uO 0x837)
private abbrev zum:=(jU 6324750 0x10bf4bc90c810294e0c0081)
private abbrev zdP:=(jU 8458770 0xfb7f4f7f9700719cedc1f05d7c03df107f59)
private abbrev zaC:=(jU 9540236 0x4ebfe7da5801747e81f76101fe99)
private abbrev wxL:=(uL 0x335a)
private abbrev zk1:=(uP 0x4746b5b38)
private abbrev ztP:=(uDa 0x4e5a8cb11528a4912281320)
private abbrev ztp:=(uW 0x8e4d47204d504042404220)
private abbrev zut:=(s 4 9 12 0x8723510843c224201308a010c40)
private abbrev zdR:=(uO 0x877)
private abbrev zcz:=(uP 0x4a5ad10b9)
private abbrev zt3:=(uCU 0x7e7f394a1589e9000bf6b10579)
private abbrev zyl:=(uCC 0x3f1fa7ca508ce3e89a479126d1fd4d425)
private abbrev ztb:=(uEM 0x7e1fa7e28a08647554cf11392be8f4849)
private abbrev zpI:=(uCU 0x1f9fce52849d2007f0fd3f1b10579)
private abbrev zwv:=(uEz 0xfccda07c9429d200fe3f22db0deac6e2d)
private abbrev zqs:=(uP 0x4b5ad1137)
private abbrev zx3:=(uMC 0x1e7efd8e1a860803bc21420b3cf1)
private abbrev zpt:=(uXK 0x1dfcbff7db2595cae1701df18a3cb3da447b06f06a7c303c9561be224b265930306fb579)
private abbrev zk3:=(s 4 9 12 0x22a00843b83140a4400aa050240)
private abbrev ztW:=(d 24 (d 23 zit (uP 0x4746b5bb7)) zk1)
private abbrev zmm:=(uE 0xae46404161)
private abbrev zmE:=(uB 0x53d0485)
private abbrev zz1:=(uVM 0x7efcccc55c01108b083822e571f443e41d)
private abbrev zxW:=(uJU 0xfa79c6578843ef1ef32f3f99ea515bd)
private abbrev ztf:=(jU 6331023 0x3f49e1d3a1f1bab80716699b88b94b8867)
private abbrev zCu:=(uCz 0x1fd67c7e6718c8fb27800b1f8c78f3f2791efe079fa107f43d)
private abbrev zv7:=(uAU 0x9527278a414723202422412a)
private abbrev zpO:=(jU 5280524 0x97c9e440a1390ee69b9)
private abbrev zk5:=(uN2 0x775fd7ec5b4504b14b144882355d94f55d6b5b1f1)
private abbrev zBd:=(jU 4266639 0x35bb7c7ed04b9df1fe4f8b1070d71)
private abbrev zqO:=(uIF 0x82d09448401984212901)
private abbrev zsB:=(d 83 zbr (uHX 0x131f1bca8e9c63d34994c263733aa078840001dd6e63273a34d1d0047a217409e105621d))
private abbrev zmQ:=(uDi 0x8f4521044012901)
private abbrev zEY:=(uG0 0xb983a558b065c517104766478f22859184ff1)
private abbrev znt:=(uAB 0x8b2b424721202b36)
private abbrev zp4:=(jU 6324871 0x5c17fe220ac84)
private abbrev zps:=(uAC 0x85974420304e4622412a)
private abbrev zud:=(uJV 0x48be1f3f0fea1b12710807723c51)
private abbrev zKU:=(uE5 0x5cfbf976586b9448e411b17e7a260e23691013f9)
private abbrev zAG:=(d 82 (d 83 zbr (uaL 0x18dafc7faf658602ef28b1c817a98bf21598791f4980875055)) (uS3 0x5cc1d2ac5832e2848710476bc79142c88804ff1))
private abbrev zE0:=(d 82 (d 83 zbr (d 4 zm1 zud)) znp)
private abbrev zyT:=(uUz 0xfa79c69e3e0f338845ef01113183f2383f51bbd)
private abbrev zL3:=(uMF 0x3d68fc70c9e904f0821c50c5478456514f6453ca293579)
private abbrev ziR:=(uPt 0x1f4f38d3c7c1e67108bde02098ac7e4707ea515bd)
private abbrev zvY:=(uAC 0x85884e6420306e66226c)
private abbrev zmF:=(uD 0x17d035)
private abbrev zxa:=(uGY 0x22410451)
private abbrev zqi:=(s 4 7 8 0x90650a62040b1f)
private abbrev zqq:=(uM 0x408c250)
private abbrev wyM:=(d 4 (jU 10654102 0x7fe7d4ccc4df9860611a980ee4c84f126698d2cf99626263414d) (jU 9572758 0x1ff3d59b16fd860c4d5811cb2178e6d33467d964c99a0bd))
private abbrev zxK:=(uZs 0x3f81e0fb9c6fe212780f321e075f5f329342445)
private abbrev wo5:=(uIq 0xfe3f9e17db362c3b7618313560bcb25e39b4cc5af65932668bd)
private abbrev wp7:=(uAB 0x874a422520202550)
private abbrev zCE:=(jU 9605524 0x1ff1ff0a7e1e5e1e3edbcfb9e2fdf7d8bfc3ca8a8293ba15d)
private abbrev zFt:=(jU 8491413 0x1fe13c32c33cfe58412ed724f45267b2927f9)
private abbrev zqU:=(uD 0x179037)
private abbrev zlk:=(uAB 0x9441436059404020)
private abbrev zpz:=(s 5 9 3 0x421f835)
private abbrev zxq:=(d 59 zpz (uCU 0x3f5f994a118fa26ad6449753c5c24))
private abbrev zsP:=(d 59 zpz (uQR 0x9f67ce61820133f04e1004c044cc409c4f19a8))
private abbrev zgK:=(uCU 0x3f5f994a118da2ead6449753c5c24)
private abbrev zRE:=(uQR 0x9f67ce61820133705e1004c044cc409c4f19a8)
private abbrev zN1:=(uM 0x418c452)
private abbrev zLS:=(uA3 0x7ee1284e6d0009a500ce80177e66c578)
private abbrev zBR:=(jU 6359445 0xfcf11a23da80251a0690012fdb428fc)
private abbrev zLC:=(uAj 0xfdc2509d2348004d40ce80177e26c578)
private abbrev zRR:=(jU 6359446 0x7e788d11e54ca802528690012fcb428fc)
private abbrev zFg:=(jU 6359445 0x7e788d11ed40128d031a5056fdb428fc)
private abbrev zLz:=(uVQ 0x1fb84a13a46900135032a02bbf16c43f8)
private abbrev zXG:=(uR 0x87484a426560612452)
private abbrev zIv:=(uWH 0x1d7bfba2cd8b22f9c11eb1021373c5ea9f040fbf8e7da850f8bc)
private theorem zwW {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wcZ:=tree85 d (rL8 [zkB,zdh,zEL,zZw,zM7,zkT,zUS,zhY,zSv,zEP,qkg,zJy,zMk,zE8,qtS,zXM,zQU,zyU,zT3,qbO,zXp,qpq,qgw,zO2,zYP,zMO,zJH,zV2,zMJ,qpL,qm7,qoY,qd7,zWC,zHj,qng,zGA] zkB).get (rL8 [(uAQ),((fun t=>jU (t%268435456) (t >>> 28))),(uSK),(uCF),(uZT),(uNp),(uS),(uE),(uSm),(uA3),(uJ),(uOI),(uJc),(uaL),(uAG),(uKm),(uAd),(uAa),(uBh),(uLc),(uFi),(uCc),(uFY),(uY0),(uAS),(uHv),(uaq),(uEz),(uRK),(uBL),(uGI),(uar),(uFh),(uEW),(uW),(uPq),(uMC),(uAB),(uHT),(uBH),(uBb),(uB7),(uF3),(uU),(uEv),(uLR),(uAZ),(uBO),(uDT),(uYc),(uZV),(uAv),(uJq),(uGA),(uDS),(uSv),(uDW),(uOL),(uPy),(uAD),(uCV),(uAj),(uMI),(uON),(uHp),(uE7),(uI7),(uCq),(uaU),(uUz),(uDh),(uY1),(uF6),(uSz),(uNH),(uEY),(uHX),(uNP),(uZ3),(uOc),(uAJ),(uQ9),(uIv),(uBc),(uBB),(uRD),(uHh),(uAX),(uI),(uFb),(uNr),(uBK),(uGC),(s 4 10 19),(uOy),(uAf),(uLm),(uBQ),(uLF),(uKw),(uDX),(uJl),(uH4),(uaT),(uJk),(uGy),(uD3),(uEh),(uK8),(s 5 12 11),(uG8),(uD1),(uAV),(uAu),(uaz),(uAL),(uMQ),(uHw),(uVZ),(uWf),(uBC),(uQF),(uFW),(uFj),(uD0),(uG1),(uMy),(uOX)] (uAQ)).get (uAQ) 7 6 7
theorem uClu {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:weu x18 x8)
 (r1:wdV x18 x8)
 (r2:wdf x19 x8)
 (r3:wuj x19 x28 x18)
 (r4:wqZ x19 x8 x28 x18)
 (r5:0<=x20)
 (r6:wiO x20 x28 x8 x6)
 (r7:bZx x20 x28 x8 x6)
 (r8:weu x20 x13)
 (r9:wdV x20 x13)
 (r10:wjT x21 x18)
 (r11:wvy x21 x18 x6 x16)
 (r12:zFz x21 x18 x6 x16)
 (r13:wdH x22 x6)
 (r14:wdH x22 x21)
 (r15:wqK x22 x6 x21)
 (r16:0<=x23+x15+x5)
 (r17:woR x23 x31 x4 x15 x5)
 (r18:zsu x24 x26 x31)
 (r19:0<=x24+x0+4*x5)
 (r20:zbz x24 x26 x31 x0 x5)
 (r21:woy x4 x5 x9)
 (r22:zGy x4 x5 x10)
 (r23:zQR x4 x5 x10)
 (r24:wjT x15 x11)
 (r25:we7 x6 x12)
 (r26:web x6 x12)
 (r27:0<=x6)
 (r28:0<=x16)
 (r29:wik x6 x16 x25 x29)
 (r30:weQ x28 x25 x14)
 (r31:wed x28 x25 x14)
 (r32:0<=x18)
 (r33:wdV x18 x28)
 (r34:wgw x8 x17)
 (r35:wgY x29)
 (r36:0<=1+(-1)*x0)
 (r37:0<=x31)
 (r38:who x25 x7 x0)
 (r39:wiS x25 x7 x0)
 (r40:weQ x3 x7 x15)
 (r41:wed x3 x7 x15)
 (r42:ww0 x28 x18 x8 x6 x4)
 (r43:wed x19 x6 x4)
 (r44:whN x25 x14 x6 x4 x13 x3)
 (r45:wdH x26 x22)
 (r46:wdf x26 x22)
 (r47:wiF x26 x5)
 (r48:wkO x27 x23)
 (r49:zf2 x27 x24)
 (r50:0<=x14)
 (r51:0<=x15)
 (r52:zeS x14 x18 x6 x3)
 (r53:0<=x30)
 (r54:wsp x4 x5 x9)
 (r55:wsF x10 x2)
 (r56:znE x1 x7 x14 x31 x15 x30)
 (r57:woF x15 x11)
 (r58:xJE x17 x27 x7 x12 x1 x5 x2)
 (r59:wyk x14 x7)
 (r60:(0<=16*x10+2*x14+2*x7+x17+x12+x31\/0<=-1+(-16)*x10+(-2)*x14+(-2)*x7+(-1)*x17+(-1)*x12+(-1)*x31))
 (r61:bZV x12)
 (r62:zga x5)
 (r63:zga x10)
 (r64:zsL x9 x10)
 (r65:(0<=8*x10+x17+x7+x12+x5+x14+x31\/0<=-1+(-8)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x31))
 (r66:bZV x7)
 (r67:woo x20 x13)
 (r68:wyk x12 x4)
 (r69:zeo x9 x10)
 (r70:(0<=-1+(-1)*x26+(-3)*x5+x27+x31\/0<=x26+3*x5+(-1)*x27+(-1)*x31))
 (r71:(0<=-1+(-2)*x13+(-1)*x28+x25+x18+(-1)*x7+(-1)*x3+x15+x4\/0<=2*x13+x28+(-1)*x25+(-1)*x18+x7+x3+(-1)*x15+(-1)*x4))
 (r72:(0<=-1+(-1)*x8+x28+(-1)*x6+3*x9+(-1)*x14+(-1)*x7+(-1)*x10\/0<=x8+(-1)*x28+x6+(-3)*x9+x14+x7+x10))
 (r73:(0<=(-1)*x23+(-1)*x15+(-1)*x4+2*x9+(-1)*x6+x8+4*x10\/0<=-1+x23+x15+x4+(-2)*x9+x6+(-1)*x8+(-4)*x10))
 (r74:(0<=-1+(-1)*x18+x8+(-1)*x5+x4+3*x9+(-1)*x25+(-2)*x14+x31+(-1)*x10\/0<=x18+(-1)*x8+x5+(-1)*x4+(-3)*x9+x25+2*x14+(-1)*x31+x10))
 (r75:(0<=5*x9+(-1)*x28\/0<=-1+(-5)*x9+x28))
 (r76:(0<=-1+x20+(-1)*x13+(-3)*x5+(-3)*x18\/0<=(-1)*x20+x13+3*x5+3*x18))
 (r77:(0<=5*x9+(-1)*x14+(-1)*x7+(-1)*x15+(-1)*x13\/0<=-1+(-5)*x9+x14+x7+x15+x13))
 (r78:(0<=-1+(-1)*x14+(-1)*x7+3*x9+(-1)*x10\/0<=x14+x7+(-3)*x9+x10))
 (r79:(0<=(-1)*x8+5*x9\/0<=-1+x8+(-5)*x9))
 (r80:(0<=-1+(-1)*x12+(-1)*x28+(-1)*x4+3*x9+(-1)*x10\/0<=x12+x28+x4+(-3)*x9+x10))
 (r81:(0<=1+(-1)*x23+(-1)*x5+(-1)*x12+(-2)*x9+4*x10+(-3)*x11\/0<=-2+x23+x5+x12+2*x9+(-4)*x10+3*x11))
 (r82:(0<=1+(-3)*x11+4*x9+(-1)*x14+(-1)*x7\/0<=-2+3*x11+(-4)*x9+x14+x7))
 (r83:(0<=2+(-1)*x4+x5+6*x9+(-2)*x15+2*x11+(-1)*x6+x12+x25+x14+(-1)*x7+(-1)*x13+3*x10\/0<=-3+x4+(-1)*x5+(-6)*x9+2*x15+(-2)*x11+x6+(-1)*x12+(-1)*x25+(-1)*x14+x7+x13+(-3)*x10))
 (r84:bZa x8)
 (r85:(0<=x18+(-2)*x8+x19+(-2)*x9\/0<=-1+(-1)*x18+2*x8+(-1)*x19+2*x9))
 (r86:(0<=2+2*x28+(-1)*x8+(-1)*x6+(-1)*x4+(-1)*x9+(-2)*x25+3*x7+x0+2*x10+(-1)*x18\/0<=-3+(-2)*x28+x8+x6+x4+x9+2*x25+(-3)*x7+(-1)*x0+(-2)*x10+x18))
 (r87:(0<=-1+(-1)*x8+(-1)*x13+(-1)*x23+(-1)*x5+x9+x11+(-1)*x12+x14+(-2)*x10\/0<=x8+x13+x23+x5+(-1)*x9+(-1)*x11+x12+(-1)*x14+2*x10))
 (r88:(0<=(-1)*x5+(-2)*x9+(-1)*x15+x11+x6+(-3)*x12+(-1)*x8+(-1)*x7+x10+(-1)*x23+x18\/0<=-1+x5+2*x9+x15+(-1)*x11+(-1)*x6+3*x12+x8+x7+(-1)*x10+x23+(-1)*x18))
 (r89:(0<=-1+x0+x27+x5\/0<=(-1)*x0+(-1)*x27+(-1)*x5))
 (r90:wyk x5 x18)
 (r91:(0<=-1+(-1)*x11+x9+(-2)*x10\/0<=x11+(-1)*x9+2*x10))
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAe jVlH FuC Xd8 (l jVwe) (l (o (q Xir) jVwf)) ww3 (l (q jVwg)) (l (o zs7 (q jVwh))) jY6 (l (q (jVl~whA))) (l jVjz) (l jVwi) (l (o jVj0 jVwj)) (l (q (jVO~jVQ))) xLu (l jVwk) Vw1 (l jVwl) (l jVwm) (l jVlJ) (l jVwo) (l jVlK) (l jVlL) (l (q jVlM)) (l jVlN) (l (q (a (v 6) wgT))) VFu zMS zec (l jVwp) (l jVwq) (l (q (VGA~wiA))) wtP (l (q (jVn~wsb))) (l (q (wgA~jVT))) xpJ ws5 zjZ (l (q jVlO)) (l (q (a (jV9~wi5) (v 0)))) (l jVlP) jOT (l (o jVlQ jVwr)) (l (q (VRY~wkl))) (l (q (a (jVws~jVL) (v 3)))) (l (q (jVV~jVb))) (l (q (jVs~jVO))) (l jVlR) (l (o zrk (q VJP))) (l jVwt) zdm zgf (l jRk) zpo (l jVlS) (l jVlT) (l jVwu) (l jVlV) (l (q (XhY~jVX~jVF~wgT~jVe~wkw~jVH))) (l (o (q (qBl~jVF)) (q (a jVK (v 7))))) (l (o (q (a (a (a (a (a (m 16 jVB) wiA) wi5) jVT) jVI) jVt)) (q (a (a (a (a (a (a jV2 (m (-16) jVB)) wiI) wiD) jVg) jVN) jV1)))) zre (l (o (q (v 5)) (q zTT))) (l Xct) (l jVwv) (l (o (q (a (a (a (a (a (Fdf~jVT) (v 7)) jVI) (v 5)) jVK) jVt)) (q (jV2~Fco~jVg~jVF~jVN~jVE~jVq~jV1)))) qTZ (l (o (q (qhO~jVL)) (q (jVS~jVk)))) (l (o (q (zTe~jVY)) (q (a jVI (v 4))))) (l (o jVj8 (q (zHg~jVD)))) (l (o (q (zII~zI9~jVX~jVt)) (q (jVV~qc8~jVm~jV1)))) (l (o (q (a (VY5~jVz~jVv~jVZ~jVF~jVP~jVM) (v 4))) (q (a (a (a (a (whA~jVu~jV9~jVn) (v 7)) (v 3)) jVo) jVY)))) (l (o (q (zj1~jVu~jVQ~qpI~jVq~jVF~jVD)) (q (a (a (a (a (a VKR (v 6)) zNE) jVK) (v 7)) jVB)))) (l (o (q (a (a (VHQ~jVY~jV6~jVQ) (v 8)) zye)) (q (a (a (a (a (a (qeG~jVM) (v 4)) wgb) (v 6)) jVA) zBi)))) (l (o (q (a (a (a (a (a (a (a (a qCJ (v 8)) jVE) (v 4)) qpI) jV9) wiI) jVt) jVD)) (q (a (a (a (a (a (a (a (jVZ~jVA) (v 5)) jVY) zNE) jVv) wiA) jV1) jVB)))) (l (o (q (a (m 5 (v 9)) jVz)) (q (a (a jV2 (m (-5) (v 9))) jVu)))) (l (o (q (qFj~jVk~zI9~qTY)) (q (jVl~jVL~qc8~qv4)))) (l (o (q (a (a (a (a (m 5 (v 9)) jVq) jVF) jVo) jVk)) (q (a (a (a (a (a jV2 (m (-5) (v 9))) jVK) (v 7)) jVM) jVL)))) (l (o (q (qBl~jVF~qpI~jVD)) (q (a (a (a jVK (v 7)) zNE) jVB)))) (l (o (q (a jVA (m 5 (v 9)))) (q (a zms (m (-5) (v 9)))))) (l (o (q (zTe~jVz~jVY~qpI~jVD)) (q (a (a (a (jVI~jVu) (v 4)) zNE) jVB)))) (l (o (q (qnb~jVE~jVN~wgb~zye~xmz)) (q (a (a (a (a (a xMk (v 5)) jVI) jV6) zBi) qoC)))) (l (o (q (a (a (a (a (k 1) xmz) wwG) jVq) jVF)) (q (a (wh9~qoC~wzs~jVK) (v 7))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVY) (v 5)) zy3) wiq) wgh) jVQ) jVI) jVv) jVK) jVF) jVk) qtk)) (q (a (a (a (a (a (a (a (a (a (a (a (a wh7 (v 4)) jVE) (m (-6) (v 9))) whX) wf1) (v 6)) jVN) jV9) jVq) (v 7)) jVL) xNA)))) qtX (l (o (q (jVZ~wgA~jVh~wgb)) (q (qCJ~wf8~jVi~jV6)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) wsb) jVA) jVQ) jVY) jVC) wzA) jIy) (v 0)) wgg) jVn)) (q (a (a (a (a (a (a (a (a (a (wh7~wt1) (v 8)) (v 6)) (v 4)) (v 9)) zco) zar) jVj) wfP) jVZ)))) (l (o (q (a (a (a (a (a (zj1~jVk~jVR~jVE) (v 9)) jVG) jVN) jVK) wfP)) (q (a (a (a (a (a (a (a (a (v 8) jVL) jVU) (v 5)) jVC) jVJ) jVI) jVq) wgg)))) (l (o (q (a (a (a (a (a (a (a (jVE~wgb~jVo~jVG) (v 6)) VCY) jVA) jVF) jVB) jVR) jVZ)) (q (a (a (a (a (a (zEw~jV6~jVM~jVJ~jVQ~FzS) (v 8)) (v 7)) jVD) jVU) jVn)))) (l (o (q (a (xih~jVX) (v 5))) (q (jVj~jVm~jVE)))) (l (o (q (zTT~jVn)) (q (a (v 5) jVZ)))) (l (o (q (a (a zwu (v 9)) wfP)) (q (jVG~jVC~wgg)))))
  (d 48 (d 56 (wcZ 0xecf0f4fd00110583f0fde995d5cb002555e9620c08f0c82808ce00507f041b0c82808ce00507e0a3e8055c84f620a125100981e02f4f83c3100fc10123f97f12cb0c71ecb26c793410052604295b2c33ed721586ef9502036004752e25645720b05e0afc11fd4630a039a56209c001103cbca20e135241181effa9a68add0004d7aabe977c900bed7210323241381e3f7384a11b40023d69620af20c04efd0010123f97f12cb0c70f6589b0f268200a7a0014aed721383e0af95020360047532e566f20a82e401100d8ac84f6204025160b01e032684844040be0600e29) (wcZ 0xf41108311100fc3af83d4f91e20334005f2e25645720b8fe29f133c200a507a084ad08fc285648a4de74120ee2a0a52f83cfd0037caf9c3d14100d94d013509e0f4906280a06194af952168de0a424b00fc65f8fdd2508c671944d1f061e810c00dab2118ce2a0a22f910fd0163d7c7f10f4a101667491a900ce80217f2110be0a3c303f82e7b2c33cf4c410db4c11c991cb5715211f2138af084222fc1e7a509ce9108da900ce80155cdf20f89e32fd0109103a32220b082a220237)) (d 59 (uAQ 0x93424220205f) (d 66 zM7 (d 56 (d 62 (wcZ 0xf504fd001030c1f87e56cc7e57103145000115e9621016e1a0abc0158cc84f6208125140a01ec50045091a1408d13e620715efc5010717f4ff3c7ce05ee1789c8c17767a709794836b63270018682ebc612313341e81ffe5fc63d96180f9fc01e4f1ed0047217882597449328fa0ba1894e103c3031f9fbe63cccf8142ab1e619d011ab12147a5c60c213301701ee0ff0ff7e1636161e84444ea375e06cea48444ee5e210403281901f208040c40a15028046a0150a82ac11408ca02a0a8b0a02a17144841b13f103c30d61f8fd3ce318fc083691e20195013e1310af21312e67187e3f4f38c63f02118fb6e1310af21011e6b0fc7e9e718c7e041b48f100ce801f098df21290e3222f81840615c77211e0a135140c81e0a5a0223) (d 61 zkB (d 15 (wcZ 0xc450fd00107fcdfcb3cc98301fbc4f00f13e79a0121cff12149ae44508346dfa721c1ae5f8ff4d96180b9fc02f47b3c20472158825970fea0aa1619e0a3f82e7b2c327c034536cf0811cf4412cb8275bf2140aefd00113f3feb398cc302770dc0502c9cc7618c39e461466b04880506c95c612413341f01f3f2fe18f72e1c09cff028548f722f1c18f2298c1972e24c55ca14a1b18e0a3f82e7b2c327c030536c8b8c11cf4412cb8275bf2148af04fd00118bf4fdcf0b9c3eda390d84631e8c4195400506d1586103142a1901e70bf1fe31f0b8fe3743d9e182390ac412d5ea0aa10325241781e0b12f95f4047532e566f20997e5a19) (d 49 (wcZ 0x10510fd002ec2f8fe23e163f2b4e100ce80217f20e225221301e0a721100fc6a307d97ea75e0165f5849844d620feb20e9be620a325a11) (d 12 (d 4 (wcZ 0x1110500fc362ec87ed7e09ef10e7d9b31da1ec68636499b28651818d98a12c614514281e81fe5fe58f6ec18db9f0e7d3bf64c7dc3913a10424201481e0a5114fc831964dcbfdf566c5a3636e5c11f4ead0a264c7dc3913a151efe4dcbfdf566c597622d18dba03e9d5b1364c7dc3913a161ee7f9e5c4e7b970e3c989a0c6dd09f4ead49a64c7dc3913a171defd007ff63f823ddb1b63607fbee0c518bf9db18539b0d3749a56d6324e18e381adfca15e616613322601e0b19e4d737fb7a8cc6232e2250dae4a71737a5d5884d44a1f5c2e7b212624281d81e7b0291c10044882141104e811020c9ce17) (d 42 (wcZ 0x100fc502fe9fd673198605efe02ec7298dc20c7398653583cc36d96c612413301c81e4fc7fcb3cc983013bec020521d19b060839e2091ae0982304dcab21b1ae451831b7f8c07ee78e3c2070feb9169c87eedc1cb2b13a1521e51f6dfe301fb9e397a45a61fd74487eeae93cb2b13a14a0e7aff81b9ebcf8f37e38727017de45f3c87f793747e7971f742ba191fe0a0d) (d 20 (wcZ 0x101151c1c45111fc0aef87f4d7cfc7dbf8c0c179f879b90fe5c87f827beeb8cff9c2c1e7075c43a14523342481f3539454d310c3a37c8b80b030cb0cc22a67500a00400d55020b5825048eb3862033d490b2ac2147342c2381e8a4e7fa3e0786edbaf9eefbab2ac2b11d7562108487af5d5749db96d957612849b743d73214723322701e89995fb435d42030d622b218067402d2d973ca213b1e37a4b8ef72ca4d68298d0d02bba2854880be8dda1a2a02129842445150a23d21fb0f9089049a202644c4c442ca468a24380f2ff8a8308a04042828113130a44580d2ee3fe9b7f05f59b166ec306463ec88e590bc5369cc7d964c4cc983419a1c2df0d21292d3135393d4045454900008234642cea28212a82e59f8334ce16211acf032031d82c2233c58e092bfc25157a94280558917167935b850606114261201e2080b23772163b0c104b22a450b7ea3cce9092132ae222a68a53354806a9e4888cc1211d4e8cd30190c20ba8e4254e11247e05a7e90110c2c1211ccc26064b25aa0ca6e930088be864490a6420825ed97a5347e6f78269334f430cf2cbf500fa4eba3c7c380725a5c5b5d3d111e1f220ea3e8b3482c280c4c4424662c6ca0b22e8ffb3d09f233188c08f9908c51a6181ef08f0f419f1ae600cf3118fc6847a146232c2201e0a31) (wcZ 0x10c1d0140fdbf84e7d702f9ace3021d307a41f9fa080fb57147a3d40fd07e03f817a14224302001f2538451915118f47f8c5834746c98f043c99b602091257e21236f4d453520e3f9be87a4e4bf8a3e362d83613ab60601847aee5b90ed5b16e4c2312723c887212603322401f307d131751232675a82a52be206e2c8ac82c841aac91608119625995529607499609601e5a2c32c17d3022215216803382f81e2392ff3f31cf1efcff267cdd9761d8cebbb1685a43d7eebba8edeb6cfbb695a4e3a1e8a3a14723322801e5e6f4af34ecdef0da0d14bab712e9dee6cb5d87de5a4d2acbe52e3cf210625282001f311d2328ceca1d8eb500d440405ac22aa348e3daa3a8a82929218b5e5fae5e369e5de63e584716161e2eb10104717baba3a390504727475b21cb4edfe19f8f07c287c197e3f87edf820080adf138adf63fd0ff627e9bf4a1dfe281205394e3390d7214634342a81ee4ed78c6f6c27c03fbcf8f0332f9a06f3ec981fd68c285b362c9a32610e84380df047a16424322681f2617447c1bd32c300981c0a88b243209f5158422a487808b89a19b3e2722b7f755fa2dfd8338318311326270e30a40a44e71e2723ebc307c2756274e32a44a426e72e70e7437ba1a924322e81e62fefc37f003c8f47c3da29ea10ce0a2341e1201effdd3f7b57dc8e0b74b70b7d96f0a2d1f1b4902a7e7456f8dd7c4378c0a452f3a29e2ab57ca6212623382a01e3fffff20c3ffb94051574ffd7cf2e5114275cd715d2b2127241e1a01e0b312d153934fc833d45484541004e1c1ce91e89bc77cc1c0c023b84428643a46689104a5909014a2325423321eb0e0aba2c8129121e590c104b24a450b7f23ccf10b21232eb2795892ede505884276414b21d1134215919528208103321701e4888c61219d0e8cd30190c20ba8eaaa23cc053fb7ff97982fdefe37f0bf8128ec4c705f35f88946e3e668017fd1344d057f58f8afcd7e46802b2894685ff21a903343201e9a928a3b)))) (wcZ 0x11100fc505cebf3fd2c36302e7e04d87c413924a292412c3635786103142c1a01e26e7c5f826c5830137c0106622e1810e84290408c50357e21839e517f9b42397371726305381836522fa002f81232019372e527858562fa1c38e3f9a0f338cb861a31783d7ce5c27ad587a1137e0a1052320d)))))) (d 4 (d 61 zkB (d 68 zUS (d 62 (wcZ 0x100fc442cf5f1fd34a1016642e51a900ce8020faff2123cec450ca303dcb2fe3fa6cb0c71cf210364b0401cd4013e098415f215bbe72cbf8fe9b2c31c73c840d92c10073d000f8261bf21506ebacbf8fe9b2c31c73d3464b0401cd40793ec98013f21586e997c7c988044c8ee6f720a3ae44c234f904203345653767f20a05e0a11) (d 15 (wcZ 0xc518fd0050ca267cf97e11ecb0c099cf21036cb0c11cf4414098261bf2173be0b36fc167a509ce3c11b4a100ce80155cdf2113de50fd00ca0a3f82e7b2c33cf20d14db4811cf4412cb8275bf2138ae7afd0163d7c7f10f4a101667293a900ce80217f2110be0b4f91e20332205f32e566f20b05e15) (d 49 (wcZ 0x11430fc834f91e20332205f2e25645720b8fefc82d27c98f88044c8ee6f72093ee09) (d 70 (wcZ 0x3100fc50cb2231f1f2fe4d4a850232cd912752a1410b36881221314bb21852e505c9ff13378bc1e3f1f88c6010619843e81098bd4690288811fe21a51e74fe31ecb0cf3c828346d72ecb2e09b4d5f21250e0b2d513968516500fc6a711b8f8df8a6c5830118e3cbecc8742709e0402024fe2103352a1b01ed11559a0e511f8a5159a4979371707088e9e97904788743d004045caef0f3c21ccff1d604502a2d2ebf69e1000408b4257c4c8ecf1e00772212cef454c45307134d113c4035650672fa7c4f11c471038e2f1fc4ddf2e800e3cbca0080880a14d8c5c7c47ab0ac8f9a29cde1d6c52b069b609187793b8f3f79bc5e2702fd3bc9a43e65304c0bf802984c79db6c91c6000124869a26ccefaf12e9ac378c257bdb920812120c02792ccac0274c2c0c2398e29e531a3a1a22f220cbf5479afabe8659fc48a4123344a0cce2228380c2683019b8b4622822f8caa212534302201f6debc4126a2e6bf7d1f473fb8ee1b89bb252005d19256eb266ecfd63c1158711f002bd6b59468b9a274aefa4f15fbbf944d2d65e23b9c60f90fc921d347df134fb91484618c9f31a367f8d9f5597c64d96182388195d24e4387b0822d0cfc7c9e21ac8e5045ddfc64f450403c638fc34c0d001547880e235241581e5026537da101889784e8d60320cc7e0aeac9a5046781298cd40846ef2a2da50fdd73e0dc0018d3030a04180e304140e01f15454c45695c1d5500bb39d2ee5dd220846329937d66eb478d69211c5e0ae31ef0f74fb793b0e2c58702f47e913ba40205f591025c5c9791d8d02746915a1f44f01383edd1fd24dcb495703909a7434141d029a746710299e511112b232b644e630323aa21c3e2b69c7ce4b78b5ee9a9cb5d370b81c138e49b8cd01ca14a0102b1e8d94398a05250a2242e0af22e5ce5cf7d750bd3595859b9358404230a75d3c50533c298508483e7073b2145242e2201ed15045555d65685e293325d3efd34e5c39f0a2908dd9513f0f11724e1ea3e284ca721b41ef2ea53f07e4bfbc3f47f17e9b2c33c02e7b0822617afc71f3f9c7213aebd2fa74b89253fd3fb612324382801ee2de9d75af99e3abaf31918193a6302026f64619b273f69ec043899bc6182ac1212dad95859e145233a2881edb51a9bfbd32c33c71c82821b691e995813490fb0cf21440eda972ee2fbf1793c7ac38962c97a43588105e5f1dfc8503ee1c9ba1a3feeb3f85cfe3204bf8c890ff871620e335181101e7a5f) (wcZ 0x31695100fc5023ff1d7e7fa586c605dc3e182c8ec54139242787c9210314281901ecfe1e7cf97e23f38c0981e87a2103f38c203d3447c2620f8921959e6dd36fc47a509ce4d36942019306556a888d21290e0a8b2af8820458efd0050ca99f3e5f847b2c302673c840db2c304735109026098415f217d7e0b3e393f0200c68238a2308ae215e20e56f516100fc508ff73fbb3b636c6c11f6e3dc632c23ddb2a81a6e934adac649e33c7435a11ea16e616613302501fffcc7f023ded96c3603fcdcee46432fcf6cb61b068dd33536b8c99c470e035bfd057a16623342601e44d1b47b4bb87af230182308c48f0a9902d2566d111e8e28fe41689a2bf221cd5e36e8dbfbd32c33c7023028db2833d36e0a48fb0cf21506ee657de4d8f9602161622f305024566e2390e0602f8606c26331004447f64621f4be0b20fd0ad0451565696cbb82b8321ea55ba7f9118844120478a42198d00476a040206225dca33bc14241220d4f00fa0af3204941514439321252c1132bc820dd3e23d7f69a1a207b0c2ca920e8a819201692b2120e214281681f1ffa3f88a08e8a0688b0801a002b8b1af8811aaf8c7960ef8395793d93fd3a71331311307b044f0a2e1396319579b609578609227cc1276b21846af4af3fc91c9359218924363201efd0ad114456c8feb9ff0c64fab676362606f041fb0f0f49251b1bcfb091e6f65e9e3e943ca125252e2281f00fa0a5041f4ea47aba4ca61333a641290ebf6a77c74e03f01382914f8eab2146232c1f81e70f0bdde9e08e5ec3dcb870369e42b9c8ed5851e26a14891212d372124252c1f01f63f15e398cddf747bd79bc5e45f835c1a3166337c98c7245fdc930c848e3519fc462469a244ceda3f))))))) (d 61 zkB (d 62 (wcZ 0xc450fd6501b1afc7f93658602e73c7e87b0f2384222096af57214e2e0aea2d3fc179e9cb873e7c89388780f3e800001b14bf210425261801f1104fd0103c78f0990c84f6208125140b81e0a5e0095c84f6208125120981f0044fcb3d7c7f3f094202cc85cb3064280083eb34a221361ec32d6c91ffdfb123304d014f0903202407002472421359024c091b4e04c099923d219f38d30ce22460efc430213c9e9b2c31073c42c992e09107b04156d9b2432165fe8dc0a2285a17846100600a5ee41343282a028340a84a214e5096008a805014ca1d00a5948185de0b00fc30523c73cbf8ff3658638e79082ebb5c36fae13083fd72145ce4ef2fe3fa6cb0c71cf0c0410daec81c5440008dae098563772195bf2f81345a0a1160a0781e0afd0110997c7c988044c8ee0e73020b5aeb65f1f26201132171d1c46c7ae3d20ec7e0a53e45080cc8ee6f7208bee2d) (d 49 (wcZ 0x3c315114fc83f1f4fc9a509ce5200bf174a56248560f63e3fdbfd9fce301e07a1ee5f1ea4003c47813b7085f2615e1f12fd0037caf9c3d14100d94d01310be0f4906280a06194af952168de0ad24a0f) (d 65 (d 12 (d 85 (wcZ 0x12c3d50511100fc7dd3f3fee7636302771f18164eca8473911da43d09a4bc612313321b01ed1156c3fd6ffc85d71135c7870e03ec8b064cc9801f8000a11f65193572721be8e45616902f2fb1b81fbbef9e4ee5c381e9e7c88b987ba5063c4cc18bb114b321867ef077e326ffbb4f2f0f031f1f1f232a0a36f4b3f4f56326a4a46f22ba1c66e0a3fc3fbde6c58301f1c780f80b1ed920a1cf850a3069903ff28f21a65f14fc82d1696c7e64d7fa1f6759c6303cf1092fa1efa479e1310ac9a1592e450160eebd7fe29f27703171722f8f420b2213f87ad0bedc4b644845627a125252a1e81efa0b1af237fcbc7bd32c33c71c848db22e53d356811e9246c8ba1606ff1bbbdfe9c78e3db2d86c7e373b9190c9f1e396c0e031b930c065b2e313190cafb221e4e43e3ec99e639992721120221e4010c531f80ce2105451c1701ef5bf1f30f8f102423f0268c837f18a018ba35fc0c425201701e21f25fccf8f327088043c0072d82bc16e2102451c1481e2b) (d 67 zyU (d 7 (wcZ 0x124a83d312d413d3900fc50dfcafe4c7acac2c06f2e6e027822fb1eb480f1703530f0f2b2e27fb57214524302081e9fcdfc79eb2b0b0279737070242533d656160e2e0e860e0e56b8931213f35721ff2e45451535496d4e397150a3924768d0a05c179529fa02ee82042857e2f9e917219f1e2fac43a347e8ccb34d42850a1459351f64c59721694902288d53d97721cf0eb2abc88598f493bfb8e2e0e041e8e782818a61e482606262ade9f8be21aefede4445aed2f30f5969c429911110e23a711f307332e408f249010a4cf747347472216efc3c9d1c2f1e547cf1f0f0c00fe79f979f89807e9c4c0c6cd13d3fd42f212434322081e0aa2cb1443800ce3b0568a9a5405420c4542106deba9a92f5bbf5f6ea020c59934187e6be0c4cde7e00c4351e1501f143c4530fc83610032fa47473c5393a00a2917496a2ec7c5e189a7618989a16ece0a6585b0210717102210088902a7713cc46eb8381d10215ebe923fe7c7e8aefc7c3c47f3c28289c1df3c5d3c1c1d87ecbe07e28a87f0f68701eeae4a3bfdfe67e26db10ec10806a9e00309b600e3341e1401e3fb6069e4e2e0e3e8e760a36a41e0a2a2404086ba2f8f64a818e9e31) (wcZ 0xd03d516900fc50e0ca7f91fe0379a9cb87013e78f126e011d7223c87a3240881716609e81f808f023a16424362581e60cafe4fe785464c180bc73c1013124cf3201d0900041704c102765c4ad2124233c2181e45256c9384987a2e60667f8f0e02b0764f83cc09317003b848003c4926c729cd0a26a1ffbf6102fa7f14e4c5831e08da51adc12e568bdfa80a334221381e263e9fba4a1389a270b8bb4316647184a2117ae0af2db22503d6cffb97719c6303c1f050a43d411f22e81e3c1352279c289a17f9efc63ebf811c02f32c33c7409b00ad64a07aa5c90bf0660dd05e02b815a14324301f81ea85fbf09bfe7a4b0582c16370b9085209188a822224b9514421128091249338257822178f506a6fef4cb0cf1c720a083da691e9958134915f21383edb22a83d14452cfc835c53bca6fd3cbc3cfc7cf786061b968b91a19fad9e15c67bcb130f585ae25a1f77e3ffd3db658678e7b08534992a419fca3ccdd38822cd553aba21976f2f40d0f04a5429b163d47802203d10203f244a7f894664812221998e27ff3eb97f2e1cb870293c7a1425c1971eebc4974684498a12764c0be121df5efd6fa777e03831d4e7afe0318c5b8ee1f9c60106351a1601e3d14fc8351a9bfbd32c33c71c82420f699619e9958134915f21440e272cbafdd0f4783d3e1f0faa83d4a8e92b801f28ac9a1674e7ffbfb62e73c32c33c71c83051e7e9b5db827553e7e7f01773f2237)))) (wcZ 0x110a83d3c516c4fee7fa95e3e09c62709c7713ce85b8f62b1213cee4922884f3a3ee2b86104142e2101f14fc823f3d3f63f18b063c7881409992021d08716a111514ae167ffbfd72fe9c5c61d3037c989817e9c1897823c20b6c3a614e1b270f18d8d8f10fc60c7230616615322781efd00ceff5fdcec6c607dc7c0b814169d8d8c873d214656120a1f4bc610313381d81e0afd5ce4f53fa6994c26271399c888436594c1605139314167c4262214808c721f7efff0f59dde078e737cec9faf14e242ce338562106351a1601e4a3d5100fc50cfe53f958f4ca613019e4e67015e085f303a4d1c1f138fac3e1f299711fe6ab216624302381e53f1ffcacf4ca613014e4e67010e08845481d2653098684e7c21a0f94d71131108fd2ab216623382781e507e9dfe3160c78f102813324043a10e2d4222a28ae14fde3f4eff18b063c788120998b06043a10e2d4222a28ae15fce0b124a5221)) (wcZ 0x3d00fc6a720a4a07))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,r79⟩⟩⟩⟩,⟨⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def whl:=tree85 d (rL8 [zJC,zGg,zWM,zHp,zG6,zow,zuT,zx2,zBj,qek,zzC,zqo,zqd,qd8,zHB,qdZ,zHI,qeP,zAn,zUe,zwn,zDz,zAj,qga,qsK,wwK,zhv,zmj,zi9,zdD,zkV,zfs,zpH,ziq,zjI,zhs,zst,zpM,ztJ,zcw,zqJ,zqb,zzW,zvE,zjH,ztj,zlr,zve] zJC).get (rL8 [(uCd),(uF3),(uBJ),(uAj),(uE1),(uAQ),(uCU),(uHh),(uVP),((fun t=>jU (t%268435456) (t >>> 28))),(uC4),(uFY),(uO),(uM),(uFI),(uS),(uBQ),(uCq),(uBA),(uB),(uDL),(uCW),(uSz),(uAL),(uHv),(uBK),(uK4),(uAv),(uFi),(uJa),(uBL),(uAA),(uUr),(uSM),(uIv),(uBh),(uAS),(uEX),(uAk),(uCD),(uHy),(uAf),(uA4),(uB4),(uJB),(uAD),(uTH),(uAo),(uFa),(uCY),(uI7),(uHx),(uLG),(uTF),(uaT),(uQW),(uFA),(uAP),(uJ),(uR),(uGp),(uOX),(uLR),(uC5),(uAX),(uDW),(uFW),(uBr),(uA3),(uZU),(uCz),(uML),(uBz),(uAu),(s 3 10 21),(uGD),(uLF),(uCn),(uTS),(uMS),(uPl),(uBi),(uEL),(uCI),(uMI),(uQU),(uCB),(uNq),(uWI),(uIY),(uHd),(uN0),(uD5),(uGt),(uL7),(uOK),(uSm),(uSL),(uHF),(uTR),(uAw),(uHp),(s 5 10 13),(uBc),(uYl),(uOh),(uTK),(uS0),(uZw),(uAe),(uKE),(uHG),(uE5),(uES),(uWE),(uH4),(uQF),(uDC),(uVI),(uKp),(uJF)] (uCd)).get (uCd) 7 6 7
theorem uClv {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:wdV x19 x8)
 (r1:wdf x20 x8)
 (r2:wuj x20 x30 x19)
 (r3:wqZ x20 x8 x30 x19)
 (r4:0<=x21)
 (r5:wiO x21 x30 x8 x6)
 (r6:bZx x21 x30 x8 x6)
 (r7:weu x21 x14)
 (r8:wdV x21 x14)
 (r9:zfW x22 x19)
 (r10:wvy x22 x19 x6 x17)
 (r11:zbD x22 x19 x6 x17)
 (r12:wdH x23 x6)
 (r13:wdH x23 x22)
 (r14:wqK x23 x6 x22)
 (r15:0<=x24+x33+x4)
 (r16:0<=x24+x16+x5)
 (r17:woR x24 x33 x4 x16 x5)
 (r18:0<=x25+x0+4*x5)
 (r19:zbz x25 x28 x33 x0 x5)
 (r20:wpJ x16 x26)
 (r21:xJ0 x16 x26)
 (r22:wqA x16 x26)
 (r23:we7 x27 x9)
 (r24:web x27 x9)
 (r25:woy x4 x5 x10)
 (r26:zGy x4 x5 x11)
 (r27:zQR x4 x5 x11)
 (r28:wjT x16 x12)
 (r29:we7 x6 x13)
 (r30:web x6 x13)
 (r31:0<=x6)
 (r32:0<=x17)
 (r33:wnY x6 x17 x27 x31)
 (r34:wik x6 x17 x27 x31)
 (r35:weQ x30 x27 x15)
 (r36:wed x30 x27 x15)
 (r37:0<=x19)
 (r38:wdV x19 x30)
 (r39:wgw x8 x18)
 (r40:0<=x31)
 (r41:wgY x31)
 (r42:0<=1+(-1)*x0)
 (r43:0<=x33)
 (r44:who x27 x7 x0)
 (r45:wiS x27 x7 x0)
 (r46:wed x3 x7 x16)
 (r47:ww0 x30 x19 x8 x6 x4)
 (r48:wed x20 x6 x4)
 (r49:whN x27 x15 x6 x4 x14 x3)
 (r50:wdf x28 x23)
 (r51:wiF x28 x5)
 (r52:wkO x29 x24)
 (r53:zf2 x29 x25)
 (r54:0<=x15)
 (r55:0<=x16)
 (r56:wdH x0 x26)
 (r57:wdf x0 x26)
 (r58:0<=x32)
 (r59:xNu x27 x9 x19 x6 x17)
 (r60:wsp x4 x5 x10)
 (r61:wsF x11 x2)
 (r62:znE x1 x7 x15 x33 x16 x32)
 (r63:zsc x15 x33 x1 x7 x16 x32)
 (r64:woF x16 x12)
 (r65:xJE x18 x29 x7 x13 x1 x5 x2)
 (r66:bZV x13)
 (r67:bZa x12)
 (r68:zvb x6 x13 x27)
 (r69:bZV x7)
 (r70:zga x11)
 (r71:Fb2 x8 x20 x13 x4)
 (r72:zsL x10 x11)
 (r73:(0<=(-1)*x24+(-1)*x33+(-1)*x16+(-1)*x5+(-1)*x10\/0<=-1+x24+x33+x16+x5+x10))
 (r74:Fb2 x23 x6 x13 x5)
 (r75:wmN x14)
 (r76:(0<=x19+x4+4*x10+(-1)*x16+x12+x6+(-1)*x27+(-1)*x15+x7+2*x11+(-1)*x24\/0<=-1+(-1)*x19+(-1)*x4+(-4)*x10+x16+(-1)*x12+(-1)*x6+x27+x15+(-1)*x7+(-2)*x11+x24))
 (r77:(0<=(-1)*x5+x29+(-2)*x19+x33\/0<=-1+x5+(-1)*x29+2*x19+(-1)*x33))
 (r78:(0<=(-1)*x4+x5+7*x10+2*x11\/0<=-1+x4+(-1)*x5+(-7)*x10+(-2)*x11))
 (r79:(0<=(-1)*x19+(-1)*x8+x16+8*x11+x18+x7+x13+x32\/0<=-1+x19+x8+(-1)*x16+(-8)*x11+(-1)*x18+(-1)*x7+(-1)*x13+(-1)*x32))
 (r80:xqQ x27 x7 x9)
 (r81:(0<=(-1)*x8+2*x11+(-1)*x13\/0<=-1+x8+(-2)*x11+x13))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 41 (b 20 (b 10 (efK VSU VdK (l (q jVlW)) (l jVlX) zfR (l (q (a (a (jVW~jVy) (v 8)) (v 6)))) (l (o zpZ (q (jVx~jVa~jVA~jVQ)))) (l (q (qi4~wiI))) (l (q (jVx~wiA))) VMN) (b 15 (b 12 (b 11 VRT (l XdC)) jVww) (b 17 (b 16 (l (q (a (jVf~jV0) (v 4)))) FML) (b 18 (l (o (q (jVp~jV4~jVY)) (q VnC))) (b 19 XnY (l (o (q (jV9~jVu~qkn)) (q XhP)))))))) (b 30 (b 25 (b 22 (b 21 (l (o zs9 jgn)) (l (o qys (q jVV)))) (b 23 (l (o qys zl9)) (b 24 (l (q (jVX~wgb))) (l (q (qRB~jV6)))))) (b 27 (b 26 VPS (l (q (zrb~xjy)))) (b 28 VUA (b 29 (l (q (jVc~zNn))) Xnd)))) (b 35 (b 32 (b 31 Fn8 zMS) (b 33 wwZ (b 34 (l (q (VFn~wxt~jV1))) (l (q jVla))))) (b 38 (b 36 (l (q (jVa~jVm~wiq))) (b 37 (l jVlb) wss)) (b 39 (l jVlc) (b 40 jMM zjZ)))))) (b 61 (b 51 (b 46 (b 43 (b 42 xpT ws5) (b 44 zgQ (b 45 (l (q jVld)) (l (q jVle))))) (b 48 (b 47 xTx (l (o jVlf jVwx))) (b 49 Fna (b 50 (l jVlg) (l jT8))))) (b 56 (b 53 (b 52 (l jVlh) (l VNy)) (b 54 (l jVwy) (b 55 zgf zec))) (b 58 (b 57 FKJ VGx) (b 59 zrI (b 60 (l (o (q (qfH~jV6)) (o (q (xtW~wgb)) jVli))) Xlq))))) (b 71 (b 66 (b 63 (b 62 jOH (l (o (q (xUg~zrU)) (q (Vt7~zQ5))))) (b 64 (l (o (q (a (whX~znR~jVe) (v 7))) (q (jVM~jV0~jVr~jV5)))) (b 65 (l (q (jVr~zyX))) (l (q jVwz))))) (b 68 (b 67 zh8 zh9) (b 69 (l jVw0) (b 70 qTZ (l Fdo))))) (b 76 (b 73 (b 72 (l (o (q (zj1~jVS~jVk~jVY)) (q (a (a (a (v 8) jVl) jVL) (v 4))))) (l FcY)) (b 74 (l (o (q (jVp~jV4~jVr~jVE~jVD)) (q (a (a (qFf~jV0~jVc) (v 5)) jVB)))) (b 75 (l (o (q (a (a (a qx1 (v 6)) jVk) jVE)) (q (a (jVU~jVQ~jVL) (v 5))))) (l jY8)))) (b 79 (b 77 (l (o (q (a (a (a (a (a (a (a (a (a (a jVh (v 4)) zye) jVr) jVI) (v 6)) jVm) jVo) (v 7)) wgh) jVp)) (q (qdS~jVY~zBi~jVc~jVN~jVQ~jVX~jVM~jVF~wf1~jVf)))) (b 78 (l (o (q (jVE~jVd~wj6~jV0)) (q (zEw~jVw~wj7~jV4)))) (l (o (q (a (a zq2 (m 7 jVB)) wgh)) (q (xsJ~xCd~wf1)))))) (b 80 (l (o (q (a (a (a (jVi~jVA~jVc~qKu~jVZ) (v 7)) jVL) jV3)) (q (a (a (a (a (a (a (a zMX (v 8)) jVr) qXG) jVn) jVF) jVk) jV5)))) (b 81 (l (o (q (a (a jVm (v 7)) (v 9))) (q (xtW~jVF~jVC)))) (l (o (q (jVA~wgh~jVk)) (q (zms~wf1~jVL)))))))))))
  (d 62 (d 52 (whl 0x1085919200d1c3f183f8920864a2c8e7840026f52f920100be131c3f183f8920864a2c8e78002426f52f960108be121a39282c66fec83260cda3000118f3e0459c107ecfe1457e0148ae33bfd8ae2e570b9dd2e0a0525c45f62f858dd068f73f71395c5f012534281e09e2b298efd28a88e929a878f8024b69fb780e88e2a51111519200c7cbe20100800a8e4649c427f8a00d87f1c22121b282c391f7c266a5089a45b0005d02e80b5e669794ac581383e3238fcd614846f28003787ec620af00d06e322b00ac8494427a0605f15191d200c3f083f04da48219c24ca61c19e7204f90f1401284e221a12382df83c5290934e5000ba31f949864e9710af01183e7e1734a424f394002f8c7e8f4f9710af01082e3f03c24920a238a000a8678ed27aa37e01081f0082a884808c82c00800e0a023b) (d 72 zHp (d 21 (d 69 zx2 (d 20 (uO 0x834) (d 67 (uM 0x408d455) (d 68 (whl 0x1191c0cd44d7e10ff0367b4c30173d915809c1e8724f1f8124a4ec07f960189ce382c3f843f8367b4c31c7a246040a1e80ba0f1f0024a4e8026103f1601a9be3f97f03ef2c300f788f8081cf01761ef4d3f01020ff20f0179aefe30fe0f9ed30c71ec93810247b02e83c7d008253b0098575501999e6ad44c5f8171feb4d30c05d7e01f678419e7a65b30fc2f701518e625a122c38d44cfe0b8534c3268f00a08b91c7f249a313a009a495f01517efe0b8534c3264f00908b902e7f249a3139009a495f01597ff83c5290934e1200ba31f949864e9710af01183ed44cfe171158ac64a0f803422c9c7e1f3626804a6f81396efe171158ac6490f803222c82e7e1f3626404a6f81416e3f03c24920a2382200a8678ed27aa37e01081e38d44c45240cbd304a52fe0f81e0fbac64f1f8849580f3c3c0e5c3dcfeb52958881715ffc3e0f0f9e5cd39f225e07b8781eb0f3df972c59e88c440e213321a89e420cbf83f3d5ab164d10070c1898f303f3c5e39b2e279d00174c98f9a1781c12f3f83f9f53531326e42070c0c231eb02f9e2789332e23cee02274c4c3e342981f11ebc45252d300c4b6bcdf94bfdcdf0fbe7dc3bbd45a458458699f459881c3978828b8f6f93c3993a38808808bfa9b1105104df4df38756b0189243a3389ff4b85c9f32c348f10975a1e97b8e47c8000c215cf01514e189eadc9ba711f11e3ccd4c4c1cf2abe6580e8e4df327d75cde8df2a8c0c0df98987dc5d7338105233c2889ea1a010c0393e420cbf83f3d5ab164cd0070a1898f30473c5e39b2e279cc0174c98f9a1781c12f3f83f9f53531326b4207090c231eb03b9e2789332e23ceb02274c4c3e342981f11ffc1f03ed6327a0a24ac0b9e1e072e1f3e0272958881510e3f84e0bcd30c9d4c904bd1c83c12c81e273d2e52013f0168ff035ab44991b94a40890540a8ee41) (whl 0xd51c2d28391844267ecfc988877a94909132f32906064e813211e8215d57d33084857301caae0cbf8e2fe13cf56ac58179ee50ed8fd1ee08f00179e2b419bab2e040b8ae1381e92e4cb2c245f7ce202ea482260d28104b815214ba268f8492495d015a9ebb180c4d1f925fe14cd1562ac58239d61916112c1d05c7b8f67560890001c05d859012514302189f7f1e17f05f0e56561602f7627f0444267604762f627ef604860060a275e01e28e4cb2aa4507df1800ba9208dd280009834054d4695a55bd013a7ea3089848404a46244624924ec022320e26f0929180c4c5f88ff05d0303158c0b9d062b0260e4e3f1f3a80fe170103142c1a09e389afe63f86c8303158ce3a0c9c050191d02e7e3d750090ad1680e314301b89e4c5f9c3fc63da6180bafc026513c000f390760f800d84e08817a5e3892ff3c3fcb1ee9c38f2fe05093122f0401f3a81d89314000dfaf019a4f24384cbc0d3845308a7a827f3a459ac66f01425591e4878955b75c26a4fa87814a3e5fc742f2d58b1b704604170e5c8bc442f9d0c84e140fba1b818a2f7f1d0bcb562c6dc118109cb9178885f3a1909c282b1b810425281a09f3538bd300c448a82fc2637bf8f9c2693098dc8c60313c26533d84d4e93130d0c6430f9eaf0126252c2089e7a2c6efe3a1796ac58dba2049cb9238e85f3ab9222b1b810425261989e0df246229511b8b949650e08adbae4380f21e3c14320080695cae6f6d78a00c20f2e4240bc488496071fe4cf1eff2c7ba70e6fc091024c4f903e7503b1262380027f0171eef1eff2c7ba70e6fc0a126245e0803e7503b1262380027f0179ee422a02131d180c6a5b08382cfcc250a423784801bd0328789620af00f9defcd614846f09003787ec620af00d06f28722a02125d))))) (d 74 (uAQ 0x96203220516c) (d 66 zJC (d 76 (whl 0x1151d182c7d7df7863dd3871e4e009d74764cf810a0c9932e4999bbf01939e391124442c28fdf9b154d4d0d2ed132d080837b4c1b01234c0176d4e4e57b01a38ebc5052182d7acf7d874e1d313dc2040e743914fd11dc49273c452b4890f306b9181d37edd0fa8f9cb874e7c1020625e18f41f45f78e21f7c31b1448c8151f00e303361f09e5fc742f2d58b17b0e6c4084e5c8bc742f9d2ed4282b1b81736e2c37e5610a7ac07e09670511d9cace46726c65bb9c84c82646c7edd0f019ce0ea4eb50f01d478de9093f64aa51528ac67381ca24343409e7f4beb6fea9912b9d6bac759ba73d61c03813ab24872ad0ebc6b3ae5cac8fa4b3f969c1382b1d7818824322b09e2d47e67862c9874e1c59340375d1cfcff268c97c9fff016b5e440c2c58bde2fe58556ac59ea6d588109ca917bc5e49b3e0b3ea9da850ffaf01ab4f51f1fa7151111f131033107074f31223a0223cf203e263f12715d5d562b81e11ea7bf037065a5a1ac273a1010c3763702267c387fa9a5c5cae3701a33f2538bc507a18b939d5be0e033584d2613079f4c20100f94c3e6e751bfad7690480f3c1e5ef01fb2e6f8e55f86460605f666608081e361e268e56a68e60375648486e0eae01cb1e3f81e671ac65f588491e1e78781cbecf529588813b0e43d3a27df1f0f271353132f1530a0a564f166e5ee429fef99e5252b2781d2fe7fafe0bcb262d58b0e4ed5860c4c9abcf178e6cbfb733ac98f9a1781ba4e2cd44c58567c7f9c6a3119ed21c104f07a71911e82447cf904fa4d7da4427daedf7c3e457814623322489e49c7e047032894422db1882814c23b11d0ce82e78a44a8547180c44b0125032e2009e677f03f06565616c2f04200ea606762fd636aec067656ae2f0192ee91f1f0461a85020dc882204d88cf11c63ecabfb567cc19138189eefe714d0d30cbb4c208df20f4c81ed9b49300db0c89815ade2d2437e5610a7ac07e09673f3959c8ce4d8cb773909904c8d8fdb4692339c1d49d646937f1a208de9093f64aa51528ac67381ca24343389e0c583f44cbf9d5450d54cd0414e963411731641443f53a0fd28be27600e323381e09e43060f412b805e072ce587b0fa4400452362aa32634e2607a43f500a124321409e43060f412b805e072cef2f9f82799291b5b1b47b0c0c364fa223791223a21e23a3473f70b2c4f024e37820abeca123a3f) (d 69 zhv (d 68 (whl 0x11d180c444f887f98f5210134c1603d47a6c38120211982dd7ea0102242e1989ed44d1f8d17f911eb4b0b023ae298226a4237253707480525245627f85001bc1e2c383f8c3f9c7b4c31cb8b8102498ba0f051009255826103f5501840eff3c3fcf1ee9c38f2e2f0509b17a27c2a30241989320080dfa701a24ffcbf8e1c993061d58b3a82e50f062451f676a81352e0163fe7d1f41c0a042e04e0f08b0500a1161e0f89ed44c5f8e1fe99a3062cbb802628cb82025cc2122cc1fca80161ee625a2c44396447e5e05e5910a08a850a4e1289126ec7d9bb323c238c23ad5abb01bbee624e1e3832200481028888204ccd8f64751e946f60153de3850d44c677f03f065656168c22f042e0ea602f62fd6369ec049656ae2f01a33e677f03f065656168622f04280ea604762fd6369e6049656ae2f01a33e277c13094504888b10802a02d8bd0c9eac52b8b0143ce5911f5bc05e5910a08a850a7d4489360ecfb3766478475e1023ad5abb014424302089ecad4384c0c44db7f05651416ac59f00e183134047e78bc7365f958174c98f9a1781a24efe059109358cf861130879e1e072f2b09ca3e848881510e0c44db7f07e7ab562cf807021898f30673c5e39b2e27ad01874c98f9a1781b24e7f05c0f71ac67c517413a10fb20f0bae08f960378c8981695f02b08c865e40424094093be383f9c53434c33ec904df20f04b207b7e52013f0133ae3f9c0da2634c33ec904df30f04b307d7e54113f0143ae1233) (whl 0x1180cd44c5fd7fcb164c3a70e02f5c47049da13e3fc00432fc5fdaf017cee382cfebf9c52434c31cb8f8102c98bc0724b21b826103ed7016ade9a3fd7f9e24a874e1c797238284b93179fe50cbf1262ae488e018cde7cbe20100800a8e0849c427f8a00d87f1c444f843fd28a2080993a1921e51453313e965ed4013cced44cb22c38c2aa3f8e0fe19b260c3af1664888b820078e20876a00309a11017cbe5a131c58500a440c382c30211e0a31984608c6140529118c19184240520b188c109427a461acae187ebfacf95520418132c2b02a6d1e8b23e891320489a0016c9e3ebf53ca5000409284c14623c291e820c008961348e3ebf53cb14c004b5b010e623e87a15cb610c7e382c64d13cf4202842b324212ace3f225353e4c5ca4fe8481646e72f3e7f0c12c30d73530c33573c7f28b947c98bcd33f50a81840e73c7cfa6c12c30d73530413573c7f24bdf262f09d750a8170fe0dacfa1a4a3e48e8002a3a68c5b7e60e45e87ea94847ab28f52499f913da742cd9e84811c4f0c5044382cf2fbf4227e542d2c2c1cfac40409cd4c805c041c0d003c791eb33b7105057701fc3e0c8af2f5fc5f827935313073f310102b5b2279b427852b263535623d0503eb42d81f11e797df8733f2a1696160e5ce5620204de9eae49ed8091eb33b7106f701c38e382cba0d3883fc63cce358cd9f7000e4cb9e3cfd3b77f420fe8781483e43f3485211bca000d8b1faba840fab00fc2ea29311ca8038dee21243))))))))) (d 52 (whl 0x1091d15282d2118f23823ef951092095552000574da21fa495d010cfeea1b2118f2383f3585215ad20015ec620af00c06eea1a2ad2120217) (d 69 zx2 (d 66 zJC (d 14 (whl 0x11d29384519200c2fd7f9c7b4c30177a0b9cb1f4d93c008b0492d9b6f57016a5e5faff4cd183165d5a31ea8d1812e6909126ccdbaaa0159ee1ad44d66ff166e4e0e5e5e22240482603e2234062ae29e00409fe01833e337f1cd93065cb88100599f1ec55c256fe011d5e21ef90f202a91bcd6e6f00ad4f2118d40c3fcf0ff3c7ba70e3cfaf1e5c79937267c2a70641dba20488d89e701b53e4d0afe70fe31ed30c73d7210264b0403cf4086609857d7015ade0d02fb7da6ff19a4820533aa000c0b78ec3382c6337e010234281709e1a0c45f9fac8f3f58d0f8b99c004611e0228086dbbfa135e85816d2efcf699e3da61aeb8e58f24d927800160926dbbed3575501751ed44c3f3da658f6986bae410013280079e8106dbae09c56d7016a9e3f3da658f6986bae4204c9608079e8106dbae09c56d7016a9e3cf218f202a9379af6d656500c50e2a1227) (d 71 zWM (d 21 (whl 0x510d20fc2d280c443f126dbeeb18c8f622dc2121f263df24c4bfe5a52fc868175be3f126dbee718c64bb116e0018f9047bc4814c4bfe5a10f898680c2233c1d09ed51abc197a4003266f361f6e43e500cdae2a440d22f923b79151123af00563d65d7443f4381059e0c5f8648ec7db362c58b24754fb0408c9ea98bc34a9c923fd55a244fea1581dd8f12442c0cf923b7b51123af0056382e225d7443f4281157ef923b7b51123af00563b26225d7443f4381157e0d223fe1fb7f0467af1e3c8fd7f0e1cba31fc6c4bf5fa82020fba2381a4de0cf89cdea518424f5d1e9b0e04808425d7859ea01356e2cd51a3f29e5fad30c33c9904000d91fcd26083d594103f5701629f121a811a8aa038df068018ce27) (d 74 zow (d 76 (d 3 (whl 0x1391920c3e7c633c61ed30c73d0a8cb2b2796892490c6d7014e5e1a2c4544583d5efd3b562d0bcb247ac4082763d48bd353e4cfd93b50a4823f01ab9ed5c798fd6341ebe211352021e98729f174f52958581510f0c6844e02420244464384c7c246474c01064f7efbfe74434c3053bcbb082360b9fc9268a660b9ca495f017e3e450cfe13def9713531344f5e614144e8c9f19c9dc7a79a5251f3a2b81a62f10593d413aececed5248df4436103270bd0cae00ae1f332b42e2eced3cec323bf1823b01966f0740c77a00ce0f4b4340593ae3332aafdf7ff274b84d261304cece5d3050288e4fb1f3a31d9f62725228f8eab0166242c2189e2cd44c3fbdae45dfd71d0fc3e92824c9e08fa503c94dbee53cb3fd0f819dfe4bd7309891de2784e09e27c4b1c2265c40dd224f99112b645446ec04b9f5efb2278104233a2509e3cf218f202a9379b1b6d643e500d5eed44cfdb67a61a61ae40e4120abeddb9e0826513ed7013a7e3f6d9e986986bae41009b63fb76eb826513ed7013dde23f572493d57e265309913711ecc4402231493716451e091541f1ae4e4a014d960b253823dce37) (whl 0x2d211987cf8c678c3da618e7a15196564f043c92490c6d501565ed53d6a4d4595719cbc7be9f0fafd7e030395c2e4c71e21fc782042e14958e4d74b9f048231020eef62a3be133f58d0b8598145d05cf167aa32b823e51f4a05816edf5a1b3d4459413b2118ce7ce7bc32c300f21e111559a49a21e1145344555d05920f018eceececed529e470eae0e19e4ec3c9e2649287daba00e3251e1389f332a1a510d20bc195cf7f88d7f28eb8e192369fc20832c335323aaf491feae923c82b9181c6be3e7bfe27b1f66a62689eccf9830303998399a64fa6bcc95ff33d64c8c78c0d7278216ae9ef1ebfc33aff8139ebc78f233ae3fc1834a9c98ce0172fe4877dcb9a3562c81fe9e1ae20a7ef27ea79feb9ff1f4868a08ad380c325181189ed44cf6fac62620c273082728af00be8f0d412010e21201992e24311a9000de7e60844304c030ec094059082272449530010e6e2f)) (whl 0xcd44521197a2d733c192d0cf83e9ffddcbdf3b8769d876279ee5dd8401003e1393e6fbabe6aeda4090134e5384e88b82478fe347c637a3deb9000618e57d1e7a081fe61177f78acfaf9f4a59edc62020291228a4a36a2ea5f7c2421e686d14301af6f0d7e7bff4e59f2709a4c2609f672e9848240f04fa789d4ea709a9cdb6ace792490f1c0e89fa7025f5e50f2efc49f122c7e51b00319c2948128e3e101e856801674f421b384d19211f8d17f911eb4b0b023b757110226a421e53707480525245627f85001c73e1a2c5fdf26a1ff80dcf50654282bed9750c18b9305718b049c98224cc15cc98fea8014424382389e5fb6717f971eb4b0b053b72eb02022726239f7073e766239722423ef5301dc1f21182c3f8c3f9c7b4c31cf5c3010249b20f051009255826103f550181be5fc38bf971eb4b0b17375722422726b1f7073e7562262423ef5301aefe2c20fdfc99628fe049cf5c1e570b83bbb7975c2424298f4404fe605e3df2c02ca2ad1088057d2290fbea90186243c2d89e3f6c87f8133da6181bbc792c8287801f3f828134ac0002e72103f1601c72e1b7ef93928e7c83322513ce11d91e66999a849c4466214284e5df33dd1ee01df1e4519217a1a2d723f3585215aca4015ec620af00c06f1921021a47d0e0a016244e1e14c998500a1151e0f89f2118d44d0a2c3f9c3f8c7b4c31cf5c840992c100f350259826103fd7016c0e3f9c3f9c3da618e7ae42036c3f968e04c203fd701470efa2cd53d6a4c445945723474fa7353134238c223a42e0e2711e8223a6837253ec4426e4e57901d41f627df05c094242d7821562db8a7c8a7294ac581202e2260ff2c7ba70ebd41124089896207c981822ac4b062e9cfb2f01a53f8fbf9f1eb4b0b57572220072e31b41172e10929566031eb4b57701ab8f5a453d40593b0cff4fe13def971353130f24f5e614144e8c9f19c9deb9a5251f3a2b81befee2ececed8343f3cc0316d039010756f400c2451a1009f4b332b43091f98f5215a128c49fa717892220f89b01102e1a5d))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨r38,⟨r39,r40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨r53,⟨r54,r55⟩⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩⟩,⟨⟨⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩,⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,r72⟩,⟨r73,⟨r74,r75⟩⟩⟩,⟨⟨r76,⟨r77,r78⟩⟩,⟨r79,⟨r80,r81⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def u75 : RArray Formula := (b 48 (b 24 (b 12 (b 6 (b 3 jVlj (b 4 (l (q (jVl~jVt~jVi))) (b 5 (l (o Vzc (q (jVS~jV1~jVh)))) zfR))) (b 9 (b 7 (l (q (a (a (jVW~jV1) (v 8)) (v 6)))) (b 8 (l (o zpZ (q (jVx~jVt~jVA~jVQ)))) (l (q (qi4~wiI))))) (b 10 (l (q (jVx~wiA))) (b 11 VMN VRT)))) (b 18 (b 15 (b 13 (l XdC) (b 14 jVlY xAm)) (b 16 (l jVlZ) (b 17 (l (q (a (jVf~wf0) (v 4)))) FML))) (b 21 (b 19 (l (o (q (jVp~whp~jVY)) (q VnC))) (b 20 (l (q (VZs~xQp))) XnY)) (b 22 (l (o (q (VJC~qJn)) (q XhP))) (b 23 (l (o xuh zl9)) (l (o zs9 xIq))))))) (b 36 (b 30 (b 27 (b 25 (l (o qys (q jVX))) (b 26 (l (o qys zrk)) (l (q Xis)))) (b 28 (l (q (zUP~jV6))) (b 29 VPS (l (q (zrb~xjy)))))) (b 33 (b 31 VUA (b 32 (l (q (jVc~zNn))) Xnd)) (b 34 Fn8 (b 35 zMS wwZ)))) (b 42 (b 39 (b 37 (l (q (VFn~wt1~jV5))) (b 38 (l (q (Fq7~wsb~jV3))) (l (q (jVt~jVz~wiq))))) (b 40 (l (q (Vn4~whX))) (b 41 wss (l (q (jVi~zd3)))))) (b 45 (b 43 jMM (b 44 zrI xgR)) (b 46 ws5 (b 47 zMw (l (q (jVu~wiD~jVj))))))))) (b 72 (b 60 (b 54 (b 51 (b 49 (l (q (a (jVz~wi5) (v 0)))) (b 50 xTx (l (o (q (jVt~jVi~jVA)) (q (jVt~jVi~jVQ~wi6)))))) (b 52 Fna (b 53 (l (q (a (a (a (a (jVz~jVo) (v 6)) (v 4)) jVK) (v 3)))) (l (q xCf))))) (b 57 (b 55 (l (q VUa)) (b 56 (l (q (qzK~zh7))) (l (o zNd (q VNE))))) (b 58 (l (o zNd (q (xAT~jVv)))) (b 59 zgf zec)))) (b 66 (b 63 (b 61 (l (q (jV5~jVV))) (b 62 (l (q (a (v 0) jVm))) (l (q (jVj~jVX))))) (b 64 jVlk (b 65 zgQ (l (o (q (quV~jV6)) (o (q (qf9~wgb)) jVli)))))) (b 69 (b 67 Xlq (b 68 jOH (l (o (q (xUg~zsQ)) (q (Vt7~zrU)))))) (b 70 (l (q (jVr~zyX))) (b 71 (l (q (VLL~jVa~jVF~wir~jVe~wkw~jVH))) zh9))))) (b 84 (b 78 (b 75 (b 73 qTZ (b 74 (l (o (q (a FI1 (v 7))) (q (qf9~jVC~jVF)))) zh8)) (b 76 (l (o (q (zzp~qV8~jVg~jVu)) (q (jVO~xtr~jVT~jVz)))) (b 77 (l (o (q (jVg~jVG)) (q (qqc~jVJ)))) (l (o (q (a (jVA~jVq~jVM) (v 7))) (q (zms~jVK~jVo~jVF))))))) (b 81 (b 79 (l (o (q (qV8~jVR~jVg~jVu~jVG)) (q (jV2~xtr~jVU~jVT~jVz~jVJ)))) (b 80 (l (o (q (zss~jVz~jV5~wi5)) (q (jVD~jVu~jV3~wiD)))) (l (o (q (a (a (a (v 8) jVq) jVz) (v 7))) (q (zj1~jVK~jVu~jVF)))))) (b 82 (l (o (q (a (a (a zUP (v 7)) (v 8)) jVo)) (q (xPK~jVF~jVA~jVM)))) (b 83 zh3 (l FcY))))) (b 90 (b 87 (b 85 (l (o (q (zWY~jVE)) (q (a jVL (v 5))))) (b 86 (l (o (q (a (a (qKu~jVZ~jVL) (v 5)) wf0)) (q (jV2~qXG~jVn~jVk~jVE~whp)))) (l (o (q (a (a (jV2~wf8~wiA~jVz~wiq~jVY) (m (-5) jVB)) jkY)) (q (a (a (a (wgA~wiI~jVu~whX) (v 4)) (m 5 jVB)) jxS)))))) (b 88 (l (o (q (a (a (a (a (a (a (a (v 8) wt1) (v 9)) (v 6)) Xk1) (m 7 jVG)) jVK) jVo)) (q (zj1~wsb~jVC~jVQ~xBf~Xf1~jVq~jVM)))) (b 89 (l (o (q (qqD~jVK)) (q (jVW~jVq)))) (l (o (q (XeX~jVI~jVk~jVY~wkw~zBi~zsX)) (q (a (a (a (a (wj7~jVN~jVL) (v 4)) wlU) zye) zwM))))))) (b 93 (b 91 (l (o (q (zWY~jVg~jVu)) (q (jVL~jVT~jVz)))) (b 92 (l (o (q (a (VX4~jVL~jVo~qKu) (v 7))) (q (qf9~wgT~jVk~jVM~qXG~jVF)))) (l (o (q (a (jVx~jVQ~wgF~qKu~jVL) (v 4))) (q (a (a (a (a (a qfI (v 6)) wgT) qXG) jVk) jVY)))))) (b 95 (b 94 (l (o (q (a (a (a (a (jVx~jV1~jVu~jVM~jVF~jVE) (v 4)) xCd) jVI) jkY)) (q (a (a (a (a (a (a (qfI~jVt~jVz~jVo) (v 7)) (v 5)) jVY) (m 7 jVB)) jVN) jxS)))) (l (o (q (a (a (a (jVE~jVI~jVo~jVF) (v 4)) xCd) jkY)) (q (a (a (a (a (zEw~jVN~jVM) (v 7)) jVY) (m 7 jVB)) jxS))))) (b 96 (l (o (q (jVS~jVA~jVr~wgF~jVk~wfP~qfk)) (q (a (a (a (a (a (a qhO (v 8)) jVc) wgT) jVL) wgg) xVd)))) qtX)))))))
private def wiP:=tree85 d (rL8 [wz5,zuA,wyC,zjp,ztS,znp,zdO,zbr,zs2,zkE,zit,zum,zdP,zaC,zm1,wxL,zk1,ztP,ztp,zut,zdR,zcz,zt3,zyl] wz5).get (rL8 [(uM),(uBx),(uOO),(uHt),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uFc),(uN3),(uDN),(uBO),(uW),(uAk),(uFV),(uHM),(uIo),(uMH),(uGI),(uAe),(uSL),(uHp),(uGu),(uA3),(uAj),(uFY),(uN0),(uAd),(uAx),(uSl),(uIm),(uF3),(uEg),(uHF),(uCX),(uBp),(uZx),(uMQ),(uKw),(uSj),(uCz),(uES),(uEL),(uCD),(uR),(uSC),(uB0),(uFW),(uDs),(uJ6),(uJb),(uBh),(uQS),(uUr),(uAZ),(uAw),(uSP),(uBX),(uHr),(s 4 9 14),(uHR),(uCF)] (uM)).get (uM) 7 5 6
private theorem uCqa {c:Context} (h:known c (follow u75.get 56 false)) : False :=
 Gap74.udq (d 68 (d 25 (wiP 0x4748170f554a4b4d070c60a9750e8989b10e0b888831b0331803c4fa6a44a1068ef8df965a3aba805acc601a7a60ee07e020006a0a4c5421807f4ef9be4d568fe9db223a096a25f3260c3c81265e41c84a4c30139d18a4193f99239bf2001fe7b0223c20d055107c8f4c108be1f941ed043e18273213cee010820a134261289d8bf0fe1384ee3f2794cf23ac71204a50201f9da44b4c11c5fc3fbf23d7a32eccd873e6d127b3f02001fb2e2148dd09d18a41a7f3ead2e00da340ca3c4a74f8857907c5e469a906eb7f07fffd5819bc06ec6efd353fcfe04420bcbd08e420868483413841a3be37e1a6aea416b31c069e9c2327c1f8888090908b1708601f1a3be37e4abea227b1a069e9a2327a1fa0a0212120b11390bc2e74c898c8141404881780381f295551485488d8c8141404881780381e25272395c070385023b) (d 73 (d 85 (uW 0x8e41404445474620204d59) (d 23 (d 74 wyC (d 77 (wiP 0x2ca898a42b4c10c5f87b4147fa83b299e28a0185711e96210afdc9d3f7bbc6123e1e10409b080544e303d2d109c4840604282944c44d80b15cc8d301ea44a10b5a8d5231483dfbf8f4a126974002e9c872a0a9d59b10af211addfbf8f4a126974002e9c873a089d59b1be422579853040be5f26c6d1410a2604d07b00b20524d388049288c0e3a385c864a71fc7f26c6d9618e4ec3d825ae49e45624964fc74728550b53e754984850545212fa79101589e1f347a9c82a97a67e3f4f369423269347eb28c873a07a8d03cd3804e2d0ad1e747a918bf9cb21778e1a6b8412e21ec3e1f2da28ae2e41c46a502e138412fd2338cc2651f23908304945834276236a29046c7d73f260c085709c46a9119e6153af19cea149a327642f43d33e3e9147880498987d4848c99980e0b3813c8487f3a3d313948c724a831177468542b41025222e588bb60d7c90de4489934172199dc21696dea207f471334361e0b05af00e0d90fd0838490a85427193bf8eae5d72b358ac16a34581aa0d5c30b92fe2e6f15fd33f1c6237bfa05d021e4f6118defdce52855a001fc7e6dfe79b10af20e99c6c26496919aa01894960808a122108385f5249) (wiP 0x70c4726a421881c260888a02310030f71ea44b4c62fc3f9967fb7e59679682b8f7e0801e1ae2123bcecd2c981e96a618c4fec183f07213fccf49f98bb9607a73d0fd87e7a43c1fcf3968a1171c80edce114894c5f87eff3fd41d94cf3407713c0192c4206fd08e288894ac20890c290c89a829202118044d73a64229a5911fb6e07c0e89fcd6c9e9bbc25b33980f50ec75b47b8740ed5b0b686ae01c268644213993b247860671e0fc55e600170e3c0871c110fa4103c19c184084c2c13b43f1d2f001f1e67f3f042b0830914583e2733e3c7eebf21d002f9c7e0004860cfa0d86f19f09d9e31160a0a08fbc2ede3e5e6189e2bfbc3d965814428382213d30f0feedf664c18312bd7300009a31e5cc974e4c937fcb89fb0407f8f6d403108ce080273fbcfde718c1795df000eb0ad1e9947ccca65df568f33ec6d58af65c0e18e74c20a97a33))) zdR)) zcz)) (d 72 zuA (d 74 wyC (d 4 (wiP 0x4d074b0c40a14f902d21a0231002557ac32a6a41eb2fd33f32c92414cf4d10002fcbb5c9e47d3837c73e14d3c6b399d33f63d2846724ed27c99e1d6442e32798058cba42ea39d8ea61e1fafa1e8f1f99c6323dfc004a5287b84f8ffc40f42943d0ba6ffd7b5e7c3f8e5c3873e7dc08146952af3c14ffbf136a151ae2194fce811f5e9a9a4a48489a9934e249b28d3501f262e77c7e664106012930d44e769f9d0559e6236006125160b89cca4c7530f0c0fd74e9b71f99c6323d73ee0024f807ca1647fe2079309d847865373f5d5d9563f338c647ae6dc004ad687d9748ffc40f2a158598f0ce5e3f5d1c9663f338c647ae8dc004a31f1c47fe1b221192616b3ce81a62c9232ab1c3c30fe7c171f99c6323dfc0049f00f469e2c8f3d5e20fa88a16a3ffe3c9f87f8f2f0f0f3f3ef03034747f4623f7e824083e74474327fd27efa707c4a159f4005f9cd877e37c83a2f3f1fa7c1f1284671f44d23c89369dad42508a4e06907863f7f1a4a158f0690017e54151a3c36215e4225bd97efe34942b1e0d2002fce82234786c6f90855ff8fcfa34942338783489a479130420da1e23a84a1447ea262925f27910284e8379a6e41424c301a1387491955bb595d9d78a73fc32c70c03c879fe7823b07915cb9d215214c5dc194712ed2e4c5830e3d39342d4789154db757922242b87968c0c7025d993061cbc74727097301c8f3b8752a08200d4b86227327c75717100992a1320f19900f1f2bb012905092190a44f750fdf7108054906f8d1f87c41426c341e13cb0f194e0c10b81fe1fec8ff95c81040a6c3fe1fca025098f6053027ec88848cd4807227a4b3387f8ff9f63e0fab002e8fd1c203fd32123251a1389dabfa7702ed8b065c597260812b5ecd3dabbcb08fc42a1bc70c371fe3237c3f8e5c3873e7dc408468fcdc1c3efe141f344686107987fc6477e1fe3cbc3c3cfcfbc20211d1fd19cfdfa120f9d11d0cdfe046993a5b) (wiP 0x268387a5863e693fce0f90109702031f0ecc01466a342113d352597f1fc989dc91acb0c73c4f813589b23e3e19e08a10210b3be74c994d2ea019d5422850a11c27180cc6230192c5621008bae40a090a46a1d085a438c0663240a11801073e8cb4e0c160f534c191fe1c87308a79b160c38f1412823841968c906f360837d0520e3d240f59c8394cca4089c7a464ae864d952a1558f12e541025f63cc08f03f684d9223e64c490cf7ef82d92497108011992532423cc904b1fc89c4a25f92474176dc4da67e528563c8983ea002fc78f08b9d55916cac55f1e8f830c79da064222b21c92226602e262025303261620835f24c4c243011642e852884c405ac00d69e987e3e9f0fd1420131e848468991cc1410a461e85b3f5879b0182486837139d1e328b1c3e4398b0782057c991d8e87d9e07d3e8c5f8fb3f1f7a110c3ce80c123361d89c0978fbf940c3bdf42400ac2f2c0339fa6a41eb3f931f24ba942b13c0f5000bf2311c1bc63e11dbcfc7e4c59326a508ce27816a2691e01f58e1250427c39d7f197b29175961ae27c32c104ac0e2e00212decb9045e90bb2e6698c07a5a7062b290b14cf26be528563c8983ea002fc78f08a4d55916cac55f1e8f831c794cf26be528564f48009c8b8f1e1149aab3ed958abe3d1f05ecf1ace673f9ca508ce27a4df02dcf0fc0b458250970e2ff1f2fbfb6fcbf0fc7b3fd27eff0fbafc000012767a7f5e3fc7a765e37cbf469fc6010047c79f09dc9fa2adfe92cdf2fa62e16a63080b45c11744e1e208b3e0331184080c3e1222867773f9d99ca50ac4f4800560c5c577b04f9082de64b25aa261faf0f81f85398f4a119d21a1cec8ea3d014a1a9e3e310e7cd0d4e76ca70a74d0d8390d31f75f582444878551394fdf1aa51412a3f8a17a9bd1e5ce738d7f36c34e5d2f05b671a647aede85ce19cbdb8a0173a76019af97470f0c7f77f31e3f338c647c7e780093cfcc7bcfc1c8ff9ff8847e01d0ea644283088ce88227feede6e1f864c1832eb533000109fa9b9fa99977f5f040b508b166479062119c1004ffd9f383f0c583063c93c60001134f39a78c7ba7e153a0094252842520c303361f89d01361600703a93a5d))))) h (by decide +kernel)
private theorem uCqb {c:Context} (h:known c (follow (follow (follow u75.get 56 true) 22 false) 74 false)) : False :=
 Gap74.udq wyC h (by decide +kernel)
private theorem uCqc {c:Context} (h:known c (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 false)) : False :=
 Gap74.udq zuA h (by decide +kernel)
private def woV:=tree85 d (rL8 [zbr,ztb,zpI,zit,zwv,zqs,zdO,zx3,zkE,zpt,zjp,zk3,wxL,zk1,ztW,wz5,zmm,zmE,zaC,zz1,zxW,ztf,zcz] zbr).get (rL8 [(uEz),(uFV),(uAa),(uJc),(uBJ),(uA3),(uAe),(uAc),(uS),(uBi),(uDN),(uKp),(uFc),((fun t=>jU (t%268435456) (t >>> 28))),(uNE),(uAv),(uHw),(uAX),(uWE),(uEb),(uFb),(uCV),(uAP),(uF),(uH0),(uCY),(uDA),(uLJ),(uMl),(uCm),(uAL),(uAD),(uD0),(uG0),(uJ),(uIo),(uGJ),(uBX),(uT3),(uYd),(uUn),(uK3),(uOK),(uAU),(uCH),(uEO),(uHT),(uDT),(uAS),(uGG),(uCD),(uBA),(uSh),(uKq),(uKD),(uUs),(uCW),(uVM),(uA8),(uA4),(uSO),(uBo),(uar),(uCR),(uLR),(uQF),(uCz),(uBL),(uJi),(uDR),(uAJ),(uH4),(uFa),(uKE),(uCF)] (uEz)).get (uEz) 7 5 7
private theorem uCqd {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 false)) : False :=
 Gap74.udq (d 73 (d 57 (woV 0x1715a21898a6a41e41326140f92853a401fc7e7361bd588562d08c272210f87c63f2d0200091c511346110695e162108bff87e31f8f48a08647554cf11b96d5e90d2110ae0479937ea07c9429d200fe3f3938286f562158b42409cc9bf503e4a14e9007f1f9169bf437ab1b8b42405e683a98787ef1f1ee2fccb0c346c800b4d71fd274cfbebee7c203d389d7643413ff78f67b87f9961868d900169ae3fa374cb5f3fb9f06cdc377c3211c088341cb922402381c1fd20f7e66f03e4a14e9007f1f95beac42b1683e039130a67e3f4f369423268f49eb28c873a07a8d03cd3804e2d0ac3702366290786218934e529429d200fe43910ec5b6215c4210bc4a08930e529429d200fe43990ec5b637884013d3043f1e970a7294232345d13c8729401e158f8eac84c0f85023c303f5394a14e9007f1f949c14579b10af21002efdce52853a401fc7e6dfe79b10af20e81ffa9ca50a74803f8fce4dfa2bcd8df20f00e33) (d 77 (d 12 (woV 0x280aa9079fd69ae2a65869c14117078fefd0f6017492b174272fffdff0e0cb970e9c4a852e27c91f3289598ff025d51024fe4302de98212cfc3ff1d2c70c0278e1a209a8d103c82293d8303c42aa082c09a0648488d0c87c3781a41e3fbad0782f671a7146d04e787fe167e209394ac5d0a4af1fdfe05e65869c246c82749e5a281fa3f8409348829f90b447a62e2a3c107f1fdd683c0fb38c07c62164c5d4879f855e3c5c0b8a09bd0ba1994fbf9bfa67437827db3b1b037c6646271727453ad237a6d5734f037862ea23180d377447a2393e103fc7fa5141f38e79e380fc6515c98bd843e7f115b1e3b0972a086fa11a1d12e3f8fefd1d32c31d18413262e93cd447836c7f00b844136d09a1911e04c0b8ad34e0f155552217f97f5d39b3260c793d1e03c07af360ca9726a3cd1e81f9e04813028153b90f4873b483fc0f41e32c70d3c29902761ffd48148a2cf31720e23428178de3f8fef2ec7b2c31c9b1e103d72c0bb4f274d251b03e0f80b8415b21b0fe551fdc5d5fe0ff971e592c162327074f089c6a3305c5cd17571ef9ca2f9c1d0479d1c08baff90b885d7cf3e75e6782d8eeffa634ff05bbc7b970e3c9abe78a13ebcabe05eb72f8f53c6e7357c0fca0c12e81c5c85caa7ca7aec58124243c2d0df2c54fe9dc70a4c5834f0281281e7d9a3a3e019e5847e2148cefe9dc70174c5834f0498813becd1e9f04055e5847e2158ce64097151a35) (woV 0x41553520f7f8d5193069c09022e05cc971fe2497a66c87a7805c969a2fe7d068978fefd1532c34e0a08b83c89bc78f82691a0da1e9e02e973cb8fa3f06c47a7e3fef90532c3013c6079209c87c3c154430a360784e224b94609dc848c90d07e37811e98a8a64f0a7fcafe87bd7b1f61ec053e39e23c54d0b9c95f91ef690e0afdd36f675fe0f29e22bf2503521c9efa1513702ff3f3fa3dcb8f5263d0f722a019fd663d780f40f60f51f48fea810235281d8deff5a3260d382236209d92e3fc49af4cda8f4f0809325a68bf9f41a25eb6807a62a25a9a7290a8e64cf27aa9961a704005c1e51e4d2b43f805f1632be42c11ce64cf27ae9961a7081f1751e4d2b63f805f1632be42a45caafe3c378ac9c5c1c05f1c56c847c4c7d0cdd94fc05686828fec85643649cfe1ced260c58b061d1c102682e40f406d89f00b05843f642643247ca85cf261c218836a65869c23078fe9c9743e806dfc60ab1342f3dce3d18910821de9961a7081f173fbf63e006dfc61ab1542d45c09984e7cffa6964042033a3a0fbcec80c7fd1fa5dd190a2128d0c06f2a1fda2a65869c141170792792898941b43f805d24af90ac471fda05e65869c246c82749e4a262506e8fe1024d24af90b44798a82aa417307495262c193c11c0f123c79142a8f804ff109d0fa6bf1f7495262c180ba385a407891e22a89b647c021e90a90b9070349cc0ae130cb2c34e103e2e83cf41591fc02e1bf21397f4cfe3dae491d32c31d18413262e93c89c47a36c7f00b856d09a189fe054953fb454cb0d382822e0f24f3d130683687f00ba6fc8527bbfb40bccb0d3848d904e93cf44c1a0dd1fc2049a6fc8567b984c150f52694b989488c4958d85a790c042908bcc88bd984993218fc12c141191a08c87867d34fc7dc83deb8e1809e461a213d883c84567a3c20f10aa9e7804d0448408d0d07c3781a8a45cc59e7558b06a0c2bf1a3c48b0a84fc08f80bec9a110b0efa627e3f641ed5c70c04f230d109ec41e432b3d1e1078854491cf009a0890811a1b1006f02a69a907b4a5cc4a44606eac6c2d3c8a1940ee6445ecc24c9b4c7e201520a08c8d04643d33f567e75189ac560b4f108410c30339a8dcde15312b9bc1806885793d83839c7afe29a47ec6254ec6c2c05f0cc888accc08e45645efc056e11cc4de094888bcbc6c9444537cbf8a5927bc894d62b0585d0e622112cce047391b9cc326847389fc0944b3298ad04235c08f1539dfd91cd8d85ae190c043480bc808bd9800e4cda3e08fc12c141191a08c87867b9dfd91cd8d85a999143481dc808bd9800e4cda3988fc402a4141191a08c87867957cefec8e562b05ae0c428043542e2c1b9bc183992b47c09bc0950af27b07463be77f6472b1582d6a6212821aa0472c1b9bc183992b47a89bc0950af27b0766397151a5d)) (woV 0x1e0e82183de1b9c3c8147e9bc1070d900411a8d07c6f82822e2b4d48543fbf171498b0624fc0a04a07891e850aa3e0151257e2161de3fbe2e74cb0c93e0908f8ba4f264992ec7f00ba495f21622e54bf1fe995e2783b1c993062d1813b5600b8f74376fcbf2178e0198dc1bbe1db0efe1fe17a2f1e0e2626060e8e0402e4e566e5eceae5e0e00a0407e1ea621d2fe0583c3be598ca1088046c063180195ddcb12e2a11050505639d1b53172561e6d949459c081151a0f8df4d314848308f83e3913862c5831aac98204fc60f486d84d97b64891f0ee0e303321c0de879c190fa62c18f564c1027e2c7a336dcc7db2448d835620e303321b0de4984c4236889022d1ca242660b3410cb62609dd068f0212300192de54bf1d709c4919a313030b073f055201719173509336c34f00cf2124a6201d2ce307f0d709c491ba3130307077020234b18173308336d34700a0407212466200e40338218dffc37c1f1c8bd3160c38770409a0b9e3cd8736c2ecfc05040f872680e303361e8de3107384c429087124242808c800c2be5470ff0dccb0cf7c1412e0f2cf4d9875b78f1f02e923d86bb2182ae78ff13d9c643fe29b413b90f9e61ddb1378f9053947e35f21829e04c1a8d6366e141f6476a829411400a28e1c3e6fc3fc98fd4000603c1ccc00a34616100de5b38b7eb095e73d0948a122a700d27e37))) (d 25 (d 75 zdO (d 71 wz5 (d 76 (woV 0x530f0c123fd81707cce3578847c3e007a8f041b9c7a4c3cfd4a561e85ee3ffd80bb9c6af108f85e003d478206e3f293079fa94ac1e840890b86a37b9041259325a5b10282df5d41622020009e27ced16311c878846dfe0c7a120a02522b1c1c010d3302120142840848dbc15fe1f86f0be59b16aec4081ee3c5f5817ceac59db363fc9b8fb50a158dd0ed9ffcb6586393b0888cbccf0d71cb175d666d23227d7b90adaf1fd02d98ab80213170070481eb2e271f443e41d09da72a5fe2586f6cd8b4e460417222fac0be7562ced9712a6e08bc283ee1c8dd0e99fbfc3f0ded9b169c8a883e47ac0be7562ced97f26e08bc283ee1c8dd0dd877f0f0ba9429d200fe919743b52f93cd885790902f247f193c3f1961869d8411f63f9e6d1e8f8fe584df90a5977fcc05d6586ad8411f0bc073c780fd58f6493e3da4df90b58f021b) (d 57 (woV 0x207a72683860b6287c1a2f02689e07c2410a01044c34201bec29a904892f8bf11506064a14082a3a5494e99572867ba28242085af7818b614c30471f8788c1ecb210028e511a60683ccc07b2bd78f47c8d0cd00a134341c8df482451f0fc9c0b210028e524e64290bef21042179c0c5b4a6a41857d31f9ead499129e4a043e276889cf1b943e4ba932bb68917af366c0ad0ed9f29e991c3a7a49484a7492021f993998fb838f497393f9b22228a892928c90f1df6be2dd23068a1408291d2a4a2869c04773f1f048410a9d703057d3e3b4e629e405e439301cf2ed55b77ee9e8572e97602d73f0dbe2e013d47e412005c71401046a381f1be90786082b85394a14e9007f1f94d8af36215e42005c4bf743850a05284007c78730acc370830810804837d305022b) (woV 0x3c54314845da34d8b069e0602564008f42615f82126c40357e2159df4c113f3f6ba5f38c09e307a4276819079004b8c7eac3e4526a4d84e07a10224341e8de2fcfb2e45d9618174605ea678409e45621ecaf808750aa174ae069a909192daf023f5df2fc65d7e671abc405a4b8f3f279d0f05ae946841fd0f43185febf9fbe2fe3be5e6f17abbc74232efa210bf9f3f9a6cdac561990c46a33ef87c8df44493ead13fbe1f0f99c6af1087a721e683c0e7f67a94ac450a247089b3fbf701027b333134e00f0a0a47402379e27c672e02627804f4a4a3e742ba1ec7e10949fc7fefa932e5c3809f188f3209e51e47c990f457e1498f4301c11b04f03342884864451bc08c5210ebb24f2cb0d382423e2e7f4695f00bb20357c84f1bd3045fc5cea909c15cd8d8580be391115a11c908bdf811daca1bc129111ff8980ac87e67ff1ed747e738c07c6216922e2021e87c0fd587817107f4268611781a8a4397f9f965869c207c5cfe7c2fe0172402af909227a6087f1ed74e43dce301f18859317521e7e11eab1f02e20fe83d0c1c73fc7fbea7cb970e3d18a14e4c5e7fa3457e04ba12087dd09d0c61f0348c8496d71741c11794dfaef97e316bf338d5e458f0173c79f93ce87917007420fe87a1942e05cc26338eee2e2508a69d3227334f8e6d473e93c22a94271e272b43583cd3c7ef88f15e79f1eafc60c2fe4373d07f79f09f309d318b099ab1644f43b81e9820fcf7cbf1f2fc6586ad800264f8fe8baecb5c346d04099f9ae43213d739329c726c98ab802130e78784af341c23a2131a090741824868351bc08bf1837c3bba2f94eaf0478cba9761ea5ede29ade8388d4806037af0fd3e38657c208d72b93c2e8f79ceb33e514af83e856ffd1089b3fbf7227b333134e00f090a47263b9e27c675627804f4a4a3e742ba125242a1f0de5fcf8bd7366c593915101ee5c91c742f9d0dc10bc282b1ba10425281b8de114c3c2fe4ff79930602f8c102b466c1a70e4cbdaf02e080fda7218bee064d4515352151cc0ae07b2cb0d382002e4f0003cf41df00b86fc8508bf302b81ecb2c34e102e48b8403cf41df00b86fc84e5f921c3f8fab81ec2f8cb0c74ec000b94403cf40b8bc7c78bbc06fc86647843f8fe08c642b2c31d3b27498ba4f1e3211ed5989ed10513632e02286c7f8fe3dae4bb2c31d3b275322e304f22b11ed5f1edbd42a85a8b815cf9c7ee1a26992b9b21409960508a8c0806f525b))))) zcz)) h (by decide +kernel)
private def wkD:=tree85 d (rL8 [zdR,wz5,zbr,zjp,zCu,zmE,zmm,zit,wxL,zk1,zv7,zpO,zk3,zk5,zaC,zBd,zdO,zkE,zqO,zsB,zmQ,zut,zm1,zEY,zcz] zdR).get (rL8 [(uKw),(uSR),(uEz),(uFV),(uAd),(uQP),(uAJ),(uZQ),(uFi),(uGH),(uS),(uAP),(uVR),(uAS),(uKv),(uCW),(uUZ),((fun t=>jU (t%268435456) (t >>> 28))),(uRK),(s 6 7 4),(uMq),(uDq),(uH2),(uJv),(s 4 8 23),(uL),(uOD),(uDQ),(s 3 12 29),(uTV),(s 4 13 24),(s 3 9 32),(uAD),(uC5),(uau),(uMl),(uTy),(uVv),(s 4 12 20),(s 3 13 29),(uIq),(uH1),(uCC),(uT3),(uSM),(uDt),(uWJ),(uR),(uBq),(uC9),(uBr),(uAB),(uAt),(uES),(uHg),(uCX),(uC8),(uN6),(uZx),(uBA),(uGp),(uBQ),(uOX),(uIC),(uDr),(uEx),(uCy),(uBp),(uBj),(uIv),(uE),(uAv),(uJc),(uE5),(uLR),(uBL),(uCd),(uA9),(uHU),(uMa),(uJ),(uF7),(uHw),(uH6),(uCk),(uEY),(uHu),(uLP),(uJn),(uZw),(uU5),(uBo),(s 5 6 8),(uAC),(uFZ),(uCm),(uID),(uZz),(uD0),(uAL),(uG0),(uCz),(uS1),(uN0),(uFI)] (uKw)).get (uKw) 7 5 7
private theorem uCqe {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 true)) : False :=
 Gap74.udq (d 25 (wkD 0x5d1d4ce43c31685548cfbfce2e1f99c683e878611b5043d503d21efc42f29587a178fe1071b5fc7fd3d81fc72e1c05ef8d88bda10f73e083150e1e67c8ec0a1daf212425322111f8dafc7fab1f8cb0c05de3605ea6906790acc3c9e4e10ea0aa103252c1c11f3010c5fed7e7abfcbff97f37f17f18b25ffa7e797c9702f1314f9f8bf90112ffbe8a0047dfc97fff3f05170bebaf12f1fa293f82bfa189233c3711f0bfb71f8ff0c3e7e3e65f30f9885cfce6c7c23983c12168112f980440107e726040f7ccfce9c7c2f1b151446c7d0b446da3110eb77f3c5c3f338d07c8f0a2368c787a9381621efa42f29587a188fe64aac020903a4dfc62d1e3f338c647c13c21280a4263e0b847be13d2926a1114341dc49bf8d23c7e6718c8f827842501484c7810bc47be13d2926a10f4350fc8bfe311a3f1fe79f1e3c8fe31e65c3a7463f8d88fdf3265e08083ee88e872379508240e3f8c5a3c7e6718c8f7f29405201e087c1708f9d09d291e04804450d4673f8d23c7e6718c8f7f004a029063c7810bc47ce00e948f00843d0d06723ff188d1f8ff3cf8f1e47ed9930e9c9f8f1fc6c47f399782020fba23a1c0bf50554872ff3b07e32c35cd82002e5000f22702fd382e40413f2168ae105f8ffac7e32c301779b05ea690278402311ecf4e0b9051375721989e2fc7fd63f196180bbcd82f534813c87623d9e9c1720a26ea0aa1988e103fadf8fcce3191f173c20523cb9988f3d190fc8f7cb91c0b8f05d08ba34fc1e87f4832ff3f07e32c35cd82013ec7f3cd93d382e5bf21386efe3fcf83f338c07a1ed885a4e1010f45e07e43e70ba041bd09a1985e369078607f38f0f8942b48f480368f0651e24e7d3e215e42709dfbf9c1f128566d2017eaf7e215e41c07ff7d383e250acda402fce6c3bf1be41d05c23e1f4f1c1e0200464328c9109031f828f1442303cfc7e9f07c4a119c6d1748f224da76b50942201c485023d) (d 24 (d 23 zit zdR) (d 23 (d 73 (d 90 zmm (d 80 (d 84 (d 94 (wkD 0x3d05044831741d3cf70ef99bc3fa64f67ecccc4c1fd27a7457a61c1c5ce3cbe93e5bcf26f2e73734e4f201b3f2fb22697e3ca53b15b17c29f0e6d018341a5b25cc8b69a04f827f2e73647153cf524222b5ceb489f49f927c5c8ec125033c2d11f03adf8e0393f3c3c5edff46994c263f33973d5a4c1c0e2ee73dc6ce3d7e6251ea64f2ee7a7e7a68e4a9187de4cf22716e3bbdc7e668a0964d92d20884737347ca88a6dd4914f9363e21895f042ff3d2f6dfdf9dd31a614c14f0c9853cc3265d530c8191619b2654f7bc1939641781748659fba6590b216f2dec127343c3091f4d741c5fc7e8e870ff8f677b8ee1b83fc2dc37cbbd43d6e1d074aef6d8b7d3fcb62d9beaefdb9745d27eb1f22914f03adf8e0393f087677f99b4d86c7e2a1baee871b0a0517767ac5b9eec58ac4da3d7777b3cdc5228b9d4d420e0243a2891e2615815d33b8812956080ce03c41925d2a11a1b) (d 15 zjp (d 95 (wkD 0x4831fd6be7b6af6cd8b0e57a79eb18311a35ede142fb3b58b13b719a1a1befc7f4eba9db362c395e087d7ac306464c6d7a353e67699313b719a1a1ae68ac0219ec093868a9892c681622a402222e242204680e9616e444c1718e07) (d 87 (wkD 0x3160101dbedb8c5fcdfef7559320ba01028830a2485793e0de65b1de480b77d04cd5575ad438f93cc02529ee45531fe7e7fa71e81ea5854033fac7fb0f51f48fea8102351e1691ffee64c1a7249c81204b99f25cff126bd37c91f80b92d34bf9f419a8ea49e36a7e29fc3838138838838f1941f60ebce60e4140149e2a0e1ec72a0f8fa086395c3d6f8dd3c41d5239b0523512fa53fa8292e42d24a7c7023dca61957ed9aaf3d2152a4152a99248451abe811644a3952951253de04c24668583d23caab962757582060cb892820502546c7a31b92180122015127a5441c606703a23d4883b419a0a4532a80200aa05504c0aa88262a212a881200944c30993ea5548fa981c8ab8d02131683012812204d2e20bc9f95b0080e728282827064006022ce3822c063d1666353606321b1225302380ccd1005028634000f1372afcdbf8ff0fc78f1e13c490fdb5e4c88144f787aaa7f19aaaaaa33f2d583171422736e8678b512d2f4bf6e7dc8ff93ede2625e226226163c5bf113d6a932222213d89293d86a9899593513e4fb564d5934666d1fc6a8f22172222213c0760e1c2edc90b492221ec8f4a84be6d9f8cff3c3331d9105e24448847ea47a7cf9991200001478f9f51e523d5e63cc7a3cf33e4fcd8020026cfeef5e645f49e09ca0a08df8be0beaabf12d95412ed09ea34125eac425e416e280d870fb97d2c4d44fa03f47caa7262907c3e9e3f7bd78cc6230b89c11eb488f482a05116a33ef247bcb179f1b678696e085d44a26fa2d6e424c467c5723e99387fc6d7654c4c0c03f0e0e244e20be46722e7e127a3f220fc021fc9c43a45c4e30f58b063c38a2e20502566c7a31872cfd185c595f8858878f8fc6fbfcf1c2ebed4fa4a0955c7aabe7d0ab7bcdf156e136cc8273f55c828c90f88647ce4c521b87d3c7ef7af198c46170d823d8d2e484a15d2e17253b7923e779f1b6788d6e1405a6a2513dd7dc84988cf8ae47d30cff0bf937ddd73260c05e2872298202624981265cb9f21cfb7c505e02e08133529c84908d00964789661d7658678e6ae4245d91759e4d98759fa3d024f2caf90b90780408cb0740a0100c180aaa022225189032158c0cc0b1d8ad900aae01205abb5d408c481120ff4a5c6ef590fe1f200b1c83903235c9af2844f210d01a7542e9d50f21f3d57263dd44f567abb03687c795f0cd86a0d13bd73aaad214825403691e860a0a0a28ef82c21be291447507c19f148a04521c19f09f0cf831c18148f827c04503e188a4457a61b7004e3ddca90aacf99395d34fe1478f21081fb28334cd8b2fa3e887f09a3464d8891e65ed59fd02439424848784c23d67c64e57469de0a1e1e603e6ab246965da45f547e825454526c22a3d60e4d6967da02784483bf20f9eb966f4849fcc93662c790659122d1fd02066a442c23c41f41b41d985540201541542600482a8918688554412012930d18b846a93847845359a0518741812813d7105739d2a12a4b) (wkD 0x4c41534152410c44a414901a189116020cfb9150e6fefcbfc7acac2cd45d18dc88a828d8d54dc7bc5515398fc08ba9293d3cd87ccb8e6fefcbfc7acac2cd45d0cdc889c28d8c2cd4dc7bc551538cfc08ba9293d3cd880c79337f7e5cae7acac2cd45d0cdcaca828d8d54dc7bc551538cfcda9293d3cd87ac38c40a2aa101a28912095024bfb91564cb9cad8d85888c0bca10bc90c042b9c88bd9849dba13812c141191a08c84100cd88647e4d73e57b362c88c17ae85e91510bb9b3245ef3127dbee9c12f0a11a34c4687abb914e72a28230698a2009f0e6846abec104928084cb7d0ac9286c371391d4cdc4701c2d830494784447a512860861c8a85ff67db0bfbef7f1f5cc2f1cc7341cfbc1117a70d6159bb6ac90e7bf78b272def34c2feff08e2f597d2986f5bd3be430e467c6523d491f7d9910289c880be370a47215c838b3c1412fb0f283777cd27cc1b81e65cd23de712e641a08376721eadc07a3df3ce8e41a88f41716e4dd61809eafb9152f3c5be0edaf3f73e0ead8162d8b67e816f4821874b188222e9cf12345bde6c091bb07b5e881e59788a22368da6256859c8cf8ca478baecfbfaecb0cf1ce5c84cbb23ef3c9f2ef3e1ec226d357c86283fee72942b13ca4017e36fe7882bc838aba54229))))) (wkD 0xa6a42411b7efa752a155a12472a31546c7b8a3488f89f1ea8dd39b0c1bf97d167102a130f210198f09ab114f2321b089b72411e5fb49c8902105531321f0a0b262a3c0316248d840a1e48c101b0d9af17cbe959d1410a6ac4d0f231170471a3c0c7148f02e153d23081b0d5a71209)) (d 57 (wkD 0x3d514d3148b6b2ba8151b21e7cc2a52a1459b421ea272a4889d9109b32310eae214338bc214193f10c9365c90a04146a514a198d1c2019a6caf05c42d89dc194712ed2e4c5830e3d38b52d4789154db757922242b87c382055656fe4b52846741ca5e1e20e3c011584bdd0a9442a85c55967e6440262721791cc5ee2aa40c24a502323c21adcddf23d1410a69b44e82693a68f229a4a7a23df0c8a242f83ceb8ebd1410a69b44e86693c693c7149e8af7545664c2b81d0fdf710805488778d1f87c41426c341e23c48c074d31a04cb430c06a8841a25123240945008620048ffce0c9d5f82fed4c20c26951645f844be582592aab00bbf90a90b2054886efbb57b390505054997f7c5cfce3280f741ee6117c7a43d3528f4f29587a15bde10617f75035305400c167d1f480e245180f91ee69086d3cd14114314b144015347457d4f8a57c42479c39397fdf9b3ba8000f978b9fbab97ab807efc080dc1d4c4248684c3423e767efa7122051932624811b560cb9a3b564cc89cb364887e8d2f643677d2a16a10c6a2916d3565733af14e7f8658e180790fda608ec1e4572e74854850eb8e1a8e575ecb0c73cb5cb172987d3c91a9a58db0d4ca2285ce7870faf4d4d2524244d4c9a6925d9469a80f93173be3f3320830094986a478beb9d3b8b83874f4c974b8ba6d21e8af47a822a8ab8fc975eece3e8a29a987ae3891a3d) (d 12 (d 75 zdO (d 77 (d 81 (wkD 0x55520f453a7f19becc97209b2390796833259b28009e909437a672fe3f963dd19f727a8dd39d0e48b9321e28f478b4e4093a90c5bf121c110505054c483df439eadb988826078aa2e8020f2b13439ed4267d195639f444562a9f4ec0c1243c2111f84cb1a096002ea3080462580c00820ecee39f4a95db52a14082b2d6194a4d07e22b4c7be85678a3c3467b813e4b12aaea6c20cde260239aa35010905081099d2a12aa8a4bd7f828e4b970ebc9f914623c4f9a424cd3881462053f10ba5fa65fc7fc937e44b970e02f7c9f912f6847a9f2895dc8146a14dda0850da57123d49fce3aeb87b2c35d03c82822fe8e101749158ba1349ee468f53520bcfc3e1f8fd878f4783e3e88faa8bf4303e009ca2b2e85b238cbf1f8852b29ce3191ea87a21291e1c98bd1e1712036a168603b89a42f9fdfe49d1f47c1f8fde8fd6a97a3d1e4a4bf8fa093a9049f90cd07a6397f1fdfe59e78e391f6a1f4a29aa3d1e5a4be8f25ca411b684d0d23f1301731a808e0546e2f) (wkD 0xf55605304717e57b6aecfb0002c9871e7ccbc67fc79f8207e5c9707c85f6fd24595417c0fbe7048720e04052d71344aafaba0a0a0b02905bdfe641ef1c31403c841e418254d10f682be18b1449281e431b3e6d1a8a4bd7fcf65cb87223c9f914623c0f930266ac4b99308013f90be5f9a11487f1c397662c18b0e38b8814097af3e8df185449f8f01f20e303321a91e97e52c5642709944ca6420c125180e11f498036eff7b2c334729720a08bb1e4f26492cfa1e0ba495d2168af25ca5434c1c11e7cfd77f27e376dc3870e09df2ff39120014a835fc79ddfe1fcf12e0807a98a747ab64ba2458f0505046fbfbf9d8edee371b8dc45cbc37e1cee4d2301922e147c5d6fde98bd6df474697193145bde8f55ae73a29d7f503fa47cff0e3b1d86c17cb7a70b7932dcce4ae5be2b948a5be2e2323a1843d728722156f383f8dfbf66c585e2b17b097a44812b563e5abef32d5366fc40f22f168a7f8f5695a0c4243c2491f693f46537b5706ce0a0e0e5e265222259059aabece8e20662cfd460f5b65e21f55e950df9bff2c7c57a7c98c98498678a4f29361209d01d0e796782976fa293e3e9c9b2f824d2ee248a745700fa48fc23faf3c8520d0f0ce47893f4e33eb2a4974b85ce57a6bd470c7ae10fe57a7ca1e7e745f2c9df8dd0eaa79ca482828270ec61f21bdec761b1580de7243793151562539788dede0f5fc9d01a982c13c9e83f91169f10ed9fb160c7871a5c4125622e58f466cfe9a0298b2bf10b90f4a8699cbfc7fa7e9c7d9b163c8be31e488faf260ca9f26a3cd1987245c94054e2f43da5c48be7e97867c78723e48a3e4925eadba7916802b9711d885b47d45315522ebfcecb2c35c85c8464783cd40993607846004fc85343840bf1fe737c7b2c301779cb905eae3d1e3e84bf26023411ba82e86627afc7fbec7b2c3017794b905ea63c9e7223c9f43c23209ba82a86423d20f2ff9ecb970ebc8af2284b897207cea05e23c4b8a0009fc8602f84336fe3f89ed91ecb0c73c97dc841345eb2cf1e4e31e0f979e0b8564e8f84e87b3f9fc7ffd3d9618e796b9082699649e6a2787d9e170882db426838c8cd87047891a53)) (wkD 0x1d05050555583d491699830e70ce83cb3e3db871e711a4080158418408442823c4d5802bc48ae5314b49a0212994ae8a810ebae17709b071e2aa41fdff362c1890e28b8814095991e848a3a30a892bf10aeffa6bf1fe995e72e4c983165cf130276ac79774374fd1f1f20cc6e0ddf0d85f134974fdfe63c8f03ce07c9147ca528f78e9968e45c02452be217adf4cc5f87f32c479c70c311f82072db2d1e2841e1ae2145ee26ac59126a422142820231002977a54315d6ed15b04e065ce1f))) (wkD 0xa8a696982a0ea4ba2fcfb5c4b993062cba21e04ed591425cd05223cd190f20cd4297a21b35f6149742252fe3de44dcd45c5c1c05e7d851c1c5c04dc7c605c1cdd5c5e05be49c84243dabefc7dd2ac5830173c51710b49991e22a89b1fa3087a42a42ec5cacd074124a4e984860e134098802ba3c575bb456c13819738f520e31361b162c197125c410522c40f40be4c2b140d5f885887840fe3fa5715ef38c07a1ee83d10b59c843de4e053bfa2305c43e4e8f85683888cf08247d559cbf1ffd3f38c647ba1e884acf4e64988fe78b887d4250b33fa4e605703d96586b92b90817259079e82f23c170df90a71f087f1fd2b8aee3d9618e796b9082699661e3cdc8bda43017a2286cdd2f08d0ef37aab265f8ed74a3f38c647ba1e884ac7a72264787f1e1715a84a17e5e542e7eff58b065c517104766478f223068b2309fe21464e3c73efe7b2cb0d72572102e4b20f350307391e0b8415f2160afcfbf9ecb2c35c95c840b92c83cf40c0ce4782e1bf21563f0448f60074c5f06f9ff62e3e0fb523e2e834b803be3f1fa3e80f838490986047951f9f7fac5832e28b8814095991e8463cb1fa30a8a8a2b85b8b8fcfbfdc70c83ce41e41425c71443e231e71fe62c41662b85f87bd8b895220322131222a41052ef1a35))))) zcz) zdR))) h (by decide +kernel)
private def wfI:=tree85 d (rL8 [zmE,znt,wyC,zjp,zmm,zqO,zp4,zqs,zbr,zkE,zxW,zdR,wz5,ztf,zit,zx3,zdP,zum,zps,zdO,zm1,zud,znp,zKU,zAG,zE0,zyT,zL3,ziR,wxL,ztW,zmQ,zvY,zcz,zs2] zmE).get (rL8 [(uVL),(uZF),(uGr),(uM),(uIm),(uTC),(uJn),((fun t=>jU (t%268435456) (t >>> 28))),(uBr),(uBQ),(uKg),(uBw),(uCn),(uBh),(uK4),(uEW),(uFX),(uHW),(uYs),(uZV),(uBb),(uLg),(uDt),(uAw),(uBx),(uCx),(uL7),(uAG),(uYa),(uKv),(uEh),(uGj),(uY7),(uEJ),(uP5),(uBc),(uJo),(uFv),(uDC),(uEb),(uSj),(uDs),(uFw),(uMQ),(uGu),(uD3),(uRo),(uPo),(uN5),(uRO),(uPj),(s 4 7 21),(uLP),(uQy),(uIt),(uDg),(uA4),(uFe),(uB4),(uCq),(uH4),(uTf),(uMF),(uPV),(uDd),(uPt),(uXe),(uJw),(uBW),(uHg),(uTQ),(uMH),(uC5),(uS),(uEX),(uFb),(uE1),(uJG),(uE9),(uOC),(uFl),(uAD),(uAL),(uDz),(uCI),(uIe),(uSl)] (uVL)).get (uVL) 7 6 7
private theorem uCqf {c:Context} (h:known c (follow (follow u75.get 56 true) 22 true)) : False :=
 Gap74.udq (d 88 zmE (d 68 (d 72 znt (d 74 wyC (d 84 (d 15 zjp (d 90 zmm (d 12 (d 96 zqO (d 91 (wfI 0x1048531c5d55484b4c29fb7be1dd890701f730a060c115180f07e435d483cafeafde674ce19e3f9338404534674ee19e38b9d97193583a333c444471e7134f22208f4d41991b9e9df9c60437f393096c82e680f01342e10ae23d183c012c08a12224302007e43301c34befe3fd7f2ce7e4e4642faff1f9000049364cd994ce30b9bf57f1ff1f9404027129024db20e5243c2907f2549e3c9dfafebd59b162cbf93f6c1025689d4709e2f1c99f1f6afc7da2444fd5af22006f4c261be2fb429120403740b129c88d024c1983cae0cb7f2621785e423a543f7bfb0f38e1b278209282ec3c438a2e79d3c924fd20d21804e9391cae0383e341f3efc61861b627ce0005a1f63c278e67cc78c4207f90b21882f48483e4fa9b2c32b61043fc3fae3eccda490ff1cb21301e6eefdf8f98ab8022916507a5cee887c29321180e3223) (wfI 0x645c5b354c1c493c2902242e27030e2421103b02411a202e1017e60c93f7bf84f731984d76f2610080fc661f1db827adf827a23c1a9cf6e0af2650281bc1ea5f210503382787e6cefdbf83de386adce58411e4dc0f4fc0f5bbb7b9452b8f21816e7299135448932fc8814204e0a95ec94910eafa4e31308101028e08be3b000a104201187f14703e0fe056c57d22fce0a104180e07e42a1c8b20a18428d48c18c00b94e42615548abe4fe6fea803219e6a28ea384124a621013e108a82e4547a7bbdb0e0d2083ec785040b1e3c20d92f150f0c828092de868a0911e725d1d64c978494d4811faf7c5faefc6386ba600059e03d8f7a6390f9a64107f90f21810e3f5f7fef88fc5be4b32c4b572c360d92f0acab225e2b425f2b2e0ccb4dd3cb4d9363ebd0afa16724322907e42683dca3bf51a465860333b3ed35c12cf85f30bbddf2168fe4349c966f7bd8bc6018d5698c9fb6233807f860e314201487e114ca121bc5fdf0400036828899030048261cae18df922150ee42326b4c48d9bf8c7cfcce31a7c421f9ce343ecf8fcc7b894ac7a158df48ddb737bf7fd38b362d5d82043ecd9239685f5ab34f68912bf2190ce11787cfdf9d04272120c115120b87e2f0f9fbf3a4672120c115100b87e42102062c8a3018984422190888d13119d88100be484d397a64e1e20079c0e1e5d31546b4cc8f1df5a6140af484f46fef85c1e250ab40042c859ad18ed420f8b21389e32625a49))) zps))) (wfI 0x15548b3694c10aaa24222e455e66f9c63697811ea1f4a92740ae0d9fe303c1cc660582c06420064376110d044e1a8c8821240a0c82159ee113569312d4d3a769f5f07c2364fa7c3e25cdb2cd6847d461f91e037d9b32fa329e8261d1de429afb0fc3e1fd8f9c70d912f010b88b8c83e230f9d01424421f7e1904e223df9f1c9c1f04e04589c4fc367014429ce2119ce2fcf2bab8bb717c945d357135f312f3845e51fc652151bff99d3a70ed8bc2179393e26602e7e0e9ae3c118148baf0f5fd7e71938817c8b9a0f13a382e20ad20e225241607f4df9bf8ff7e7180f8c42d645cd0799cbebc2e20feb21489e4242a190140a0111001109d3025110a902100be2f67caeae2e8f8490bf2b9c5fa3a17490ff1cb21381f7e6fabab8bb69bc945f2b99f5da22f80815e1219f190282809100f20718e2b)))) (d 74 wyC (d 72 znt (d 89 (d 84 (wfI 0x1683c3093801c104843e6deb739c60f4f3d1f84445c26e6cf9297d1a3f48c8a6ba789cda1ba2e736ff77bcb2c31cf3ec6193e9f1fd5b67c339626faf8fcba1821e48bd05e1bc2002ccc60585a7a10a836929b0c4b4b7ef808134341907e2740f86f0800733180e0e96820150693130c47477eb808134361987e481187cd1f38c1e9e3f0fc2222e1370a51e16a70f4dc8f0fd23224f49c7a1c20e9cbe1f347ce307a78fc3f0888b84dc2947814e1e9b91e1fa46449e93a20a2253e2087e118bf0fcb658639e1fcf2c6193f33c35c54c70fe591f0fe19cb0fbf520a3253c1f07e3e80f0de100233182123a0c05419491c700ca7e7808134361807e2a1a2217) (wfI 0x17d686554ca5c5ae41d6d30108309a28654c44f425862c2c10240420f37e54c23c31f171f7f1fcbb3ace338b39ebeaa661ac57514ceb9cc129a11e52efb29970a277573f15022436fbaf99b7f1f6efebfe3fe1fe0d62ffca5f2fe0d349f93795797fa9fa3fa902a5f4fe0de05e93e25e13efce52e2148033a3007f5c9d43104c7c3ff19ff2e943a943894387ccca1eaccaf431156a94143f4c0d250eb9872b31dd0cb8d82eb32dd0c43f07b89c3f56d6d30921ab24383b07e54ba303c4e1f1effed0ea1c4387987be1d44e504f9ad562d2e39482a75368f1c863fc5a87c1c4df4f8f542a5d2229b5e9c3e3dffda1d438870f30f7c3a89ca09f35aac5a5c72a5153a93478e431fe2d43e0e26f9b542a5d2228b4e641779f95ef972c0042d4560d60e245161087e488db50a0450c8425b06821224982826a90a3a212b3e5545bcc539e1f1f5372a48900f807d5cbaa11b2e54108f9354edeb358ac08f457b012966623f850b8dfab1715e3d1f852d2976a230389c08a58521a3f4afc28b1f30c2ba3c30102c38751fb4ea7138667a9d4a2b2c2282e04b8f2e63c4257c78974f25201938504dd0a320c424422707eb83cd47ed3a9c4e667aad423b302622e33846be7485367a5d5c842264c8c453d685a0c224422587eb93d195eedad8d85bba4abb3834433d383ae9a6ba39e281a64ae8b8400a644c079f3ae9a0c024402787e10b83cd47ed3a9c4e667aad423b302622e33846be108e42893d2eae421132645fd6b20c224422507e2e70d47ed3a9c4e333d56a11d8c4445619611aecab90b0792eae421119322fb4d5221b0e103937b7100991381b02e582f22d0e9e00b91e3b53c14aff3149ea3e9a6341f49d53c53c13c02c67c53c49c23c53d45493d67c7a889d04593c89d1e4a554224aef4c381ad7c77d7dc5c1c05e7c5c5c385d749d7c47a9cd4415c9d1fa42d21c2de423a15cff7f7c7c3c0c47e7c5c0767d54bd47e4ca9c79e84057c9d1ea44521dade5d1d4ce45411c3f565c7e32c30cf48125c02e43c89f0fa0921fc7d02021d2c521a2ce3c7ebdf99c6323c7a81756a43d23250f1e8d021a88a15abe3c103027e9a870faf2fe2b2ac2b14cd71e55594e0a429794acab0ad571e94c2aa96b928ae8caa828b8a428fa534afc2c2ae7d37f99f338c0f479e7dde0845ece343cf6e1f4fd81f19f02e20fb74fc1d29e30cbe1fd787e6718c8f3e421293850f46d171f1c02e20fa88a1828ff0f264793fd7714f82ba2b82b82fa579ff4a4a5f5f22b9f457a5bdf2e57c7f0a2ea4a3ff467a2627e10250393e453f590655e566b158b495e7ca7505229348a3582915e932b4252e57c72828b94ada457a27a6e960793e629fd65c55f2b9ae2b8b64af9f2d154553552cd712d15f4ead2cb95f8e582a5caab6a8caa2825e10e0c4c8c9f565653946850b2563dcf8a177232b4ad70e2e568dd1dd15a1ca4ee0c4c8c9f56a29ca3428592b1eea85dd3a7456a1ce2e568dd1dd19a1ba4e42625a2305424450c672549882a14d300420da3e51)) (d 85 (d 75 zdO (d 25 (wfI 0x1691d4c48303c50f2ebfc712278ff9333130f2279e21f302025e27a1422e3bc621f342425627a203ce20f2ebfc742218ff9333130f2279e21f302022e242427a7422e3bc621f3426e27a213be3c1c387acff1c5f23789fc08e44702380fc91edcc4714143e5ec47a717525e3b988ea8a8dc1d497212434382987ef1e3c9cff189e89e4fe08e88e08e07e91e7f8f11ca147d7874e88f0cb9f2e4bc7e3c47a9513f2e47a124243e2c07ef2ebfbe2172218ff9333130f2279e21f302022e242427a4422e3bc621f342425627a223ae110047f15fac8cc330e0c084ccf832709c2346a80a4105cbe381fc059c2a21db9f1031fd2bfade30e64e4642499cf88fc938a8a8aa9b28972fc711fd036715e21f38e42622213) (d 91 (wfI 0x15c30483ce2d30eebdcb1fb34fdaebabae2ebd75e924799caeb9f075070492f0306e1120dd3685e77d2d398f2493734e79cfc2c7c2c7a93a31c2e483cc8601c7ad1f8e193d209e10438a18a8f4b28a196c8a794526b32173eeda5c5a72fa79c69e3d0fb1083d1f781ca50ac8d0fd4a2b8a1441f1f08828085070101028060770904a49106846515021540ecbb6f6523eba4e71b13475a8eb11d7475d3a1d2965da8eb3f46b460e85f423eea34a6dc8c6e167e429848f4e8b4a3dd26169d31b2baaba9332ea3a3fe483c30e21c3f5f8fd9ee473d9ec762f2ef3fb19aec402037abcdbbe57bd9ec469f26f8fec7f6a0500f5c2bd783a28b4ec860da5cf5a3f1c327a413c2087143151e1159453c7e82794526af217bee7221f5bc1fb3b710e2a3951c28e178d1ef7840e9471b8370af1660bda8f11457f3bc779a1f0f9ef351d6e2dc9bd68322ebded2f70f5bb5ab175d4c232cfa2eb1398ca1252a0f5c35a08225301907e23) (wfI 0x1250b68483d5d0504605c5b3031514d482cc5b2a28258a200b49faba083241a48a0abe21355e2ab1f4f2ef1da3260c5974e4cc7dab2e3c03970408dc59334c5832bd21cd4e4303814905fdf0f3f38ca03dca05ec422f970f4d4a3d23f529587a1653e6df0755c70c42c079c501758412ea1f13cff24f28a570b21784f4cd631538386d9fb8292800282848da3129a92b5afd50ee210435281a87e42fa315bbfa4f2cb0d71e80bcc2097f2522ff9a1ed2495f21552f04fe3d9cf2cb0ca09c79e82f30825fc99ec7b79e9ed25035f21852fdbbf8c9b2c33c72cf02f30822ecbf27cbbced71ed2595f217d1e5c5a72f2ea1c10b0a643fcd59ee143870bdf38568ce71e22888c2fea8ad50c7e312d3dd3d85752a20c4243e2487e313508ff3e7d882ebdb7676360be9bd6253db0808574c2e6fa1e9d0ffc30ded21687c3c87d72624d0e3c397f3f9bb022c584eaf4cbb25d64d51975eb072edd47e0d3b3ed3b874a96a1fcfff4ff7bc5cb7bb3b1b0beb79ede53db08085746df7cb7a747f1ede7ed21607fc7d5d33a2336f48d091d074af8f6420c02020a267200426a4ac69266d27262afa7e1a4ef4c9605c2f8113c8e345c72a4c402831062194719df1be2c4e694d6c62a8af893472677cd8abdf5b4227cde43315148b3068a8a09628802d23f571c841920d43e211ccf4c1046d7c7f7c1e94202dca6016252724be00904bd50f5bcb2174becdafc7fdecb0c05de59602f327532fc85663c9f698f6dea0aa194ae421b6efed1ecb0d72ca02f30822ecbf3d23033b487b49bf21649f78114839b4651f7d81060cb9b0c4d1a2366c1a3e5678133b26216c8f4d272f8fdf31123b303d2752f0055f51f6f5211c7e433148e3ef5e35d1278f8c022311a47b19447aa3268a8cbae5048a30d46911f782d9a2a0221c6f4d272f8fdf31123b303d2752f22d5f51f6f42a1245e42c9978dfafcf1d1f79a0bdc9d5cbb39530e7ea8f2e36756217c4e23f2bd187dcad7e3d61016161eedcbfd28a258fbfcdb4146c9495146dff143ee168e2243e224f)))) (wfI 0x3d68312d514d48b210aa698bf0fffeaa3a99e212eeb22827e909210d6e43029b2d484b4c1022f87f027f50d893980ee4f1f8a20a134221187f12429a236950ca1a221d))))))) h (by decide +kernel)
theorem uClw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x31 x19)
 (r4:wqZ x20 x8 x31 x19)
 (r5:0<=x21)
 (r6:wiO x21 x31 x8 x6)
 (r7:bZx x21 x31 x8 x6)
 (r8:weu x21 x14)
 (r9:wdV x21 x14)
 (r10:zfW x22 x19)
 (r11:wvy x22 x19 x6 x17)
 (r12:zbD x22 x19 x6 x17)
 (r13:wdH x23 x6)
 (r14:wdH x23 x22)
 (r15:wqK x23 x6 x22)
 (r16:0<=x24+x34+x4)
 (r17:0<=x24+x16+x5)
 (r18:woR x24 x34 x4 x16 x5)
 (r19:zsu x25 x29 x34)
 (r20:0<=x25+x0+4*x5)
 (r21:zbz x25 x29 x34 x0 x5)
 (r22:wqA x15 x26)
 (r23:wpJ x16 x27)
 (r24:xJ0 x16 x27)
 (r25:wqA x16 x27)
 (r26:we7 x28 x9)
 (r27:web x28 x9)
 (r28:woy x4 x5 x10)
 (r29:zGy x4 x5 x11)
 (r30:zQR x4 x5 x11)
 (r31:wjT x16 x12)
 (r32:we7 x6 x13)
 (r33:web x6 x13)
 (r34:0<=x6)
 (r35:0<=x17)
 (r36:wnY x6 x17 x28 x32)
 (r37:wik x6 x17 x28 x32)
 (r38:weQ x31 x28 x15)
 (r39:wed x31 x28 x15)
 (r40:0<=x19)
 (r41:wdV x19 x31)
 (r42:wgw x8 x18)
 (r43:0<=x32)
 (r44:wgY x32)
 (r45:0<=1+(-1)*x0)
 (r46:0<=x34)
 (r47:who x28 x7 x0)
 (r48:wiS x28 x7 x0)
 (r49:wed x3 x7 x16)
 (r50:ww0 x31 x19 x8 x6 x4)
 (r51:wed x20 x6 x4)
 (r52:whN x28 x15 x6 x4 x14 x3)
 (r53:wdH x29 x23)
 (r54:wdf x29 x23)
 (r55:wiF x29 x5)
 (r56:wkO x30 x24)
 (r57:zf2 x30 x25)
 (r58:0<=x15)
 (r59:0<=x16)
 (r60:wdf x32 x26)
 (r61:wdH x0 x27)
 (r62:wdf x0 x27)
 (r63:zHm x15 x19 x6 x3)
 (r64:0<=x33)
 (r65:xNu x28 x9 x19 x6 x17)
 (r66:wsp x4 x5 x10)
 (r67:wsF x11 x2)
 (r68:znE x1 x7 x15 x34 x16 x33)
 (r69:woF x16 x12)
 (r70:xJE x18 x30 x7 x13 x1 x5 x2)
 (r71:bZa x12)
 (r72:bZV x7)
 (r73:xqQ x28 x9 x7)
 (r74:bZV x13)
 (r75:(0<=-1+(-1)*x22+3*x19+(-1)*x17+x28\/0<=x22+(-3)*x19+x17+(-1)*x28))
 (r76:zeo x17 x11)
 (r77:bZN1 x8 x14 x15 x7)
 (r78:(0<=3*x19+(-1)*x23+(-1)*x17+x28+x11\/0<=-1+(-3)*x19+x23+x17+(-1)*x28+(-1)*x11))
 (r79:(0<=-1+x10+(-1)*x28+(-1)*x32+2*x7\/0<=(-1)*x10+x28+x32+(-2)*x7))
 (r80:FCl x8 x14 x28 x7)
 (r81:(0<=1+(-1)*x28+x7+x8+(-1)*x15\/0<=-2+x28+(-1)*x7+(-1)*x8+x15))
 (r82:bZV x11)
 (r83:zsL x10 x11)
 (r84:wyk x13 x5)
 (r85:(0<=8*x11+x18+x13+x5+x34\/0<=-1+(-8)*x11+(-1)*x18+(-1)*x13+(-1)*x5+(-1)*x34))
 (r86:(0<=-1+2*x8+2*x14+(-1)*x28+(-2)*x15+(-1)*x4+(-5)*x10+5*x11\/0<=(-2)*x8+(-2)*x14+x28+2*x15+x4+5*x10+(-5)*x11))
 (r87:(0<=x8+(-2)*x28+x9+x6+(-6)*x10+7*x11+x14+(-1)*x15\/0<=-1+(-1)*x8+2*x28+(-1)*x9+(-1)*x6+6*x10+(-7)*x11+(-1)*x14+x15))
 (r88:woo x21 x14)
 (r89:(0<=-1+(-2)*x19+x12+(-1)*x13+(-1)*x4+(-2)*x5+(-4)*x10+4*x11\/0<=2*x19+(-1)*x12+x13+x4+2*x5+4*x10+(-4)*x11))
 (r90:qjE x13 x17 x28)
 (r91:(0<=(-1)*x28+2*x12+x13+(-1)*x15+8*x11+x7\/0<=-1+x28+(-2)*x12+(-1)*x13+x15+(-8)*x11+(-1)*x7))
 (r92:(0<=(-1)*x21+(-1)*x6+2*x12+8*x11+x13+x4\/0<=-1+x21+x6+(-2)*x12+(-8)*x11+(-1)*x13+(-1)*x4))
 (r93:(0<=(-1)*x21+(-1)*x31+x28+x15+(-1)*x7+(-1)*x5+x4+(-7)*x10+x12+5*x11\/0<=-1+x21+x31+(-1)*x28+(-1)*x15+x7+x5+(-1)*x4+7*x10+(-1)*x12+(-5)*x11))
 (r94:(0<=(-1)*x5+x12+(-1)*x15+(-1)*x7+x4+(-7)*x10+5*x11\/0<=-1+x5+(-1)*x12+x15+x7+(-1)*x4+7*x10+(-5)*x11))
 (r95:(0<=x20+(-1)*x8+(-1)*x16+2*x12+(-1)*x13+(-2)*x10+6*x11\/0<=-1+(-1)*x20+x8+x16+(-2)*x12+x13+2*x10+(-6)*x11))
 (r96:bZa x8)
 : False := by
 have r:present (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34) u75:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨r30,⟨r31,r32⟩⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩,⟨⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩,⟨⟨r42,⟨r43,r44⟩⟩,⟨r45,⟨r46,r47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩,⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩,⟨⟨r66,⟨r67,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩,⟨⟨⟨⟨r72,⟨r73,r74⟩⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩⟩,⟨⟨⟨r84,⟨r85,r86⟩⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,⟨r91,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,r96⟩⟩⟩⟩⟩⟩⟩
 exact (zwW 56 uCqa (zwW 22 (zwW 74 uCqb (zwW 72 uCqc (zwW 68 uCqd uCqe))) uCqf)) (load r)
private def wnX:=tree85 d (rL8 [zmF,zxa,zqi,zqq,wyM,zxK,wo5,wp7,zCE,zFt] zmF).get (rL8 [(uBJ),(uSi),(uHg),((fun t=>jU (t%268435456) (t >>> 28))),(uAj),(uMG),(uFV),(uCU),(uAa),(uEM),(uDN),(uA3),(uJc),(uMQ),(uGG),(uS),(uK5),(uJt),(s 3 8 12),(uB6),(uK6),(uIn),(uSz),(uO),(uWD),(uJ),(uas),(uOY),(uWC),(uMe),(uHG),(uAL),(uCV),(uDR),(uEX),(uFi),(uN0),(uJZ),(uAD),(uAv),(uQE),(uKu),(uJi),(uCn),(uK7),(uAP),(uAJ)] (uBJ)).get (uBJ) 6 4 6
theorem uClx {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:weu x18 x8)
 (r1:wdV x18 x8)
 (r2:wdf x19 x8)
 (r3:wuj x19 x29 x18)
 (r4:wqZ x19 x8 x29 x18)
 (r5:bZx x20 x29 x8 x6)
 (r6:weu x20 x13)
 (r7:wzr x21 x18)
 (r8:ze5 x21 x18 x6 x16)
 (r9:wyq x21 x18 x6 x16)
 (r10:zkP x22 x6)
 (r11:wdH x22 x21)
 (r12:wye x22 x6 x21)
 (r13:0<=x23+x32+x4)
 (r14:woR x23 x32 x4 x15 x5)
 (r15:wqA x14 x24)
 (r16:wqA x15 x25)
 (r17:woy x4 x5 x9)
 (r18:zGy x4 x5 x10)
 (r19:zQR x4 x5 x10)
 (r20:wjT x15 x11)
 (r21:web x6 x12)
 (r22:0<=x6)
 (r23:0<=1+x16)
 (r24:wik x6 x16 x26 x30)
 (r25:weQ x29 x26 x14)
 (r26:wed x29 x26 x14)
 (r27:0<=x18)
 (r28:wdV x18 x29)
 (r29:wwq x8 x17)
 (r30:wgY x30)
 (r31:0<=1+(-1)*x0)
 (r32:0<=x32)
 (r33:wiS x26 x7 x0)
 (r34:wed x3 x7 x15)
 (r35:zkw x29 x18 x8 x6 x4)
 (r36:whw x19 x6 x4)
 (r37:whN x26 x14 x6 x4 x13 x3)
 (r38:wdf x27 x22)
 (r39:wiF x27 x5)
 (r40:wkO x28 x23)
 (r41:0<=x14)
 (r42:0<=x15)
 (r43:wdf x30 x24)
 (r44:wdf x0 x25)
 (r45:zeS x14 x18 x6 x3)
 (r46:0<=x31)
 (r47:wsp x4 x5 x9)
 (r48:wsF x10 x2)
 (r49:znE x1 x7 x14 x32 x15 x31)
 (r50:woF x15 x11)
 (r51:0<=-10+(-2)*x17+x28+(-1)*x7+(-2)*x12+(-1)*x1+(-2)*x5+(-1)*x2)
 (r52:bZV x7)
 (r53:bZa x11)
 (r54:bZV x12)
 (r55:zga x10)
 (r56:zsL x9 x10)
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (b 28 (b 14 (b 7 (b 3 jVw1 (b 5 (b 4 VqL (l jVll)) (b 6 (l jVlm) jY6))) (b 10 (b 8 (l jVln) (b 9 VGk (l Xlk))) (b 12 (b 11 VNF xLu) (b 13 (l VLW) (l jVw3))))) (b 21 (b 17 (b 15 (l jVlo) (b 16 (l (o xvW zgh)) (l FBj))) (b 19 (b 18 (l jVlK) (l jVlL)) (b 20 (l (q jVlM)) (l jVlN)))) (b 24 (b 22 VFu (b 23 zMS XjZ)) (b 26 (b 25 (l (q jVlp)) Fat) (b 27 jR4 wtP))))) (b 42 (b 35 (b 31 (b 29 VeR (b 30 Xjm xpy)) (b 33 (b 32 ws5 zrI) (b 34 jZn jOT))) (b 38 (b 36 (l (o (q (jVd~jVn~jVA)) (q (xO8~jVn~jVQ~wi6)))) (b 37 VJB (l jVlq))) (b 40 (b 39 jPk FLh) (b 41 (l jP4) zdm)))) (b 49 (b 45 (b 43 zgf (b 44 (l (q VNE)) xGf)) (b 47 (b 46 (l jRk) zjZ) (b 48 (l jVlS) (l jVlT)))) (b 53 (b 51 (b 50 (l jVlr) (l jVlV)) (b 52 (l (q (zr0~wjq~jVu~jVF~wgT~jVe~wkw~jVH))) qTZ)) (b 55 (b 54 zHD zre) (b 56 (l Xct) (l jVwv)))))))
  (d 40 (wnX 0x18b66ee023f1f8a4a118c3f287a92806012004435642137bf1f8a4a118c3f287a9280644c00886a128446714c127e69284e3f28004d280654055883f9078befcd2509c7e50009a500c980027107f20f97cfcd2509c7e50009a500ce802b15e41d0383a366ee020fc3f5822821ae09a796004aa1d2c41d2bfe1fac11410d704d3cb113543a42483a4f14c121f89c2509bc20017d651e111883f90748e7e67094237840017d686207f20c8fdf89c2509bc20017d672e2315e41a1b8278931b377010f8f94201361e4100122003e3d6520e0bff1f99c2508cda3d58c611913213fab509422138a49f9a4a17d001346100ca80bfa10fe41844650240f8fd951a2f40129881a4006e50a3f183084ca0481f0766ee021f1f284026c3c8200245408c78083ca41f0b9f8fc52508db4f523080646c217d0041ea128480f14fcd2509f400268c2019d003fa15e41d038233) (d 54 zmF (d 49 (d 12 (wnX 0x1a0e6ee0fe7f10f8c3633922ee31091e1f2d1a2ee25786132dc57f09e19619763861045fae79746d94af90855fbb8083f8ff70cb0c75c7c67d3c5d23803160a6db24144fab90b14ffc7f7b2c31d7e19f5302e304723b14db648289f50aa15a1c51fe13c32c337c30822e17b9e5d263d94af908192120a83e8047548892222551902460144f9e27570dc209100847a08a0a88029050480184b9c5f8ff43eb2c3017db3ea638608e43b14c34f8648289f50550c11ffc7f7b2c31db67d4c0b8c11c8ec535f8648289f50aa15a1ce0fe503eb2c33ec2089b1c30473d10480c9f0ca57c8527f1fe54cb0cfb08226c05c608e7a20909ae194af909cee29a1f) (d 15 (wnX 0xe16906825b8e3f8fe13c32c31c98bac2091f247a28bf02e70923fc854ff10fe3f84f0cb0c736c7d1e2ea1c934208a2e4e34f572153fdfc7f3d9618e98f63ea605d2391588259363869ea1542b7f9c3f84f0cb0d7658412fd724f452fc32927f907191940a83e3fc2786586fb0825c2f724f4526b86524ff21239f56e10723f5fe482fae2c358b0476ac788f70d45c7a8a1419859243969d431950c24a2860410fdfcbf89370b2b0b1736b1f11e47542e3ea14144c5d0e2d3d48c5486af73827f9ffc505fdf1e378f027f5e7bb7ef600bf3f017df14350a4dca0ae6165132c2007e13821fc7f3c2fb66c587567d860c4d582f8bc736998b3ecd964c99a2f43577ff2fe7c27d9998983a99f30c0c235304f89e24cd31899f3332c4c4c68a684148cd0841f107e4c4c4f1f002402e0e0932611244c83a0c123301407cff913f0f2f0f7de0e0e4e78bf7df32ff0f2820084ce847424a4650360f9cdc3f9fcc7cd8c6338da58847e9ef6be0bb88a9fc60e3132a1707ffabeb02e30d34d8411fcf5df6bf0ca49fe41c6464c2a0fee103f9fcc7c63633b59e9c5cd1cf441195939a400f4bc60e3132e1907e17fa7f580f8c34d361047f217bbed35c32927f9099ceeea25b841c17e3fdf264c18b6ccf5461c18c0e78acc02f4c1a6670d3a34856fa0d9be7f3fb98cc31da675299619839cad81799ad9c69a1d14acfca0e4132e1c07ce4fc7fd17d3260c04ed98f5464c0873484093164dc58746aa8862d71fc7f3d9618e6d8fa98171823915882597e1a7a8550a99e71fd41f363637b1092ce309c64a483034f18d153f8c1c62660300fff9532c37d84126c05c608e4a22109ae19493fc84ec7dc20e09f9ff705f36363027d67a5636439e906505e42702ee7003d2f1848c4cc8761f7f3fb958d8ced67a560b990e7a41bc9cd2007a5e307189970c03e709fe7ff7417f378de3c09fd79ee578de1cfa4e5000bf3f017df0c330e0e7b9415cc2ca2668490f9ff3fee95e378f3ed79ee5782f9e1cfa4e502fe3c661987073dca2b984944cc07e1f3821955137dbc035f8a45) (wnX 0x6ed1c041c5f8ff09e196180b9e8302718fa3fae49a10451741a7ab90ba3e3f8fe13c32c31c7a24e31f478bdc934208a2e834f572161fce17e3fcf658602e790c70c7d4c70cf21588259721a7a82a85d177f1fcf658638f27863ea605c6791588259721a7a8550adfe293a0e123f84f0cb0d76386104bf5c93d14db2927f907191940a83fa84706455630a7f03c1f718c67f1086518407890f02177e652423c450ae1e3fb07cf3337e44634c40f230f230b95b8e2c544e1e60e213341907ff81f67197ce2124e03cc8781d7e651f114228392ff09e1961b7c30825c2f724f45267b2927f9091ce8921f))) (wnX 0x71068ddc040bf1fe7b2c301739642eb1f534470844412c9b2d3d5c8591717e3fcf658602e72c85d63ea688e42b104b26cb4f50550b4ee298243f84f0cb0cf1e2eb08247c91e8a36ca48ff2125df846d42057f44c7f05ce78e381fbf0c30c12cf007c049001407efcb4d1041442838c8cf07c1ffed0fe0b9cf1c703f7e18618259e00f849200300fdf969a208287d071919e0f43e7f8feb9df13d31cc98f09f73142867693fce1dee6351549394ae6105132c1e07c55a1fc8f960c1831e0d182047d3bb662893f107181920a43e2fe0bd7166c59179e8cd88103cb8f262fbd7d98509c38f1ba18dbdfc607d618619ebb0821cb1cf23a64824b6ca4930cfe42cb3da103e3fe28d24c73260c13ce4cc68d18409d489ff06cc6d2b52128a26125132e1e87df0ff8529133313030278e4e61a1a427a989ff83732d4d4c2851424a46583b0f97f05eb8b362c8bcf0e48ed88109cb8f17ce9dcd98507c6e8615f147f09e19619e3c5d61048f9e5d1b652be421abbbab8083049fb8bee718c0fbe109567081e0248ca0bdf2a5350f42a938a1fd1f1fde78e381fbf0c30c12c534303e024b0d0fdf969a2082885071919e0f43ffa2c7ee718c0fbe108405118207810a1201f7ca9400087a0c2233e1b07cfdc5f738c607df084ab3840f003642505ef95f50f42aa798247ee2fb9c6303ef842559c207a2646505ef9529a88a1553c7e8f2fb9c6303ef842559c207a2428bdf2a53511429a38fdc5f738c607df084ab3840f48c84a0bdf2bea228534714d308341eddc040fe3f9532c31c72c41c0b8c7d4c35c934410826c40d3d5c85f3f7f1fcf658638e5823963ea61ae45620964d821a7a8550b26e2929455fe7cdc4ccc4c89f0c1ccc28283d3ccd09f1c8c0c8d0d0c4ca9291c1d8ae849408e0861fbfc79b899989913e18399850507a799a13c193918195a1a18995252383b13d092811d1143fc37087f1fc278658638e3f963e8f650e49a104517171a7ab90b26e3f8fe7b2c31c72cf2c7d4c324722b104b26cb4f50aa159fc94a2aff3e6e26662644fce6614141e9e664604f8e46064686e654948e0ec57424a046c410fbf2626243de002a6403cc04bc49100f0e83048cc8501f15dd5c0908fd43f738c607df000eb18c20788d22301f7c884f43d0ae5efd43f738c607df000eb18c207a3e44603ef9109e89a15c9c43f458fdce3181f7c003ac63081e27a0201f7c8901fa1e85b2f3f478fdce3181f7c003ac63081f34087df290403f44d0b24e29bbb8081fc7f3d9618e38fe58fa9861823842220966da7ab90a8fefe3f9ecb0c71c7f2c7d4c30c11c8ac412cdb4f50aa153fc53fca99619e3f961044d8618239e8824263d94af90a22e5f))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def zct:=tree85 d (rL8 [zqU,zlk,zxq,zsP,zpz,zgK,zRE,zN1,zLS,zBR,zLC,zRR,zFg,zLz,zXG,zIv] zqU).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uVP),(uBJ),(uCn),(uK3),(uWD),(uWe),(uE4),(uBL),(uHv),(uCV),(uAP),(uZ0),(uZs),(uAL),(uJ),(uBQ),(uZ7),(uas),(uCW),(uA),(uIq),(uTQ),(uCJ),(uN1),(uVS),(uAA),(uS),(uK7),(uaz),(uWg),(uEX),(uAj),(uAD),(uWf),(uWJ),(uSu),(uQs),(uK6),(uHG),(uQu),(uDW),(uKE),(uUx)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem uCly {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:wdV x18 x8)
 (r1:wdf x19 x8)
 (r2:wuj x19 x29 x18)
 (r3:wqZ x19 x8 x29 x18)
 (r4:0<=x20)
 (r5:bZx x20 x29 x8 x6)
 (r6:weu x20 x13)
 (r7:ze5 x21 x18 x6 x16)
 (r8:wyq x21 x18 x6 x16)
 (r9:zkP x22 x6)
 (r10:wdH x22 x21)
 (r11:wye x22 x6 x21)
 (r12:0<=x23+x32+x4)
 (r13:0<=x23+x15+x5)
 (r14:woR x23 x32 x4 x15 x5)
 (r15:zsu x24 x27 x32)
 (r16:0<=x24+x0+4*x5)
 (r17:zbz x24 x27 x32 x0 x5)
 (r18:wqA x15 x25)
 (r19:woy x4 x5 x9)
 (r20:zGy x4 x5 x10)
 (r21:zQR x4 x5 x10)
 (r22:wjT x15 x11)
 (r23:web x6 x12)
 (r24:0<=x6)
 (r25:0<=1+x16)
 (r26:wik x6 x16 x26 x30)
 (r27:weQ x29 x26 x14)
 (r28:wed x29 x26 x14)
 (r29:0<=x18)
 (r30:wdV x18 x29)
 (r31:wwq x8 x17)
 (r32:wgY x30)
 (r33:0<=1+(-1)*x0)
 (r34:0<=x32)
 (r35:wiS x26 x7 x0)
 (r36:wed x3 x7 x15)
 (r37:whw x19 x6 x4)
 (r38:whN x26 x14 x6 x4 x13 x3)
 (r39:wdH x27 x22)
 (r40:wdf x27 x22)
 (r41:wiF x27 x5)
 (r42:wkO x28 x23)
 (r43:zf2 x28 x24)
 (r44:0<=x14)
 (r45:0<=x15)
 (r46:wdf x0 x25)
 (r47:xek x18 x17)
 (r48:zeS x14 x18 x6 x3)
 (r49:0<=x31)
 (r50:wsp x4 x5 x9)
 (r51:wsF x10 x2)
 (r52:znE x1 x7 x14 x32 x15 x31)
 (r53:woF x15 x11)
 (r54:FOK x17 x28 x7 x12 x1 x5 x2)
 (r55:bZV x12)
 (r56:Fb2 x8 x19 x14 x7)
 (r57:(0<=-1+x4+(-1)*x5+(-1)*x10+(-8)*x9\/0<=(-1)*x4+x5+x10+8*x9))
 (r58:wmN x13)
 (r59:(0<=-2+x4+(-1)*x5+(-2)*x10+(-7)*x9\/0<=1+(-1)*x4+x5+2*x10+7*x9))
 (r60:bZa x11)
 (r61:(0<=1+(-1)*x4+(-1)*x5+x9+(-1)*x12+(-1)*x29+x26+x14+(-2)*x18+x32+(-1)*x7+(-2)*x15+11*x10+x17\/0<=-2+x4+x5+(-1)*x9+x12+x29+(-1)*x26+(-1)*x14+2*x18+(-1)*x32+x7+2*x15+(-11)*x10+(-1)*x17))
 (r62:bZa x9)
 (r63:(0<=-2+x6+(-1)*x12+(-1)*x26+(-1)*x7\/0<=1+(-1)*x6+x12+x26+x7))
 (r64:(0<=-1+4*x9+(-1)*x29\/0<=(-4)*x9+x29))
 (r65:(0<=2+(-1)*x18+(-1)*x29+x15+7*x10+x17+x7+x12+x31\/0<=-3+x18+x29+(-1)*x15+(-7)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x31))
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAE FuC Xd8 VqL (l jVll) ww3 (l jVlm) jY6 VGk (l Xlk) VNF xLu (l VLW) (l jVw3) Vw1 (l jVlo) (l jVw4) (l jVlJ) (l jVw5) (l FBj) (l jVlK) (l jVlL) (l (q jVlM)) (l jVlN) VFu zMS XjZ (l (q jVlp)) Fat jR4 wtP VeR Xjm xpy ws5 zrI jZn jOT VJB (l jVlq) (l jVls) jPk FLh (l jP4) (l VFg) zdm zgf xGf (l (o ziC (q (zXQ~jVT)))) (l jRk) zjZ (l jVlS) (l jVlT) (l jVlr) (l jVlV) (l (q (jVw6~jVH))) zre (l (o (q (zj1~jVh~jVq~jVF)) (q (a (a (a (v 8) jVi) jVK) (v 7))))) (l (o (q (xsJ~jVD~xTI)) (q (zq2~jVB~qyE)))) xiV (l (o (q (a (FdC~wfP) (m (-7) (v 9)))) (q (a (jTC~wgg) (m 7 (v 9)))))) zHD (l (o (q (a (a (a (a (a (a (a (a (a (a (a (qUL~jVE) (v 9)) jVN) jVw) jVV) jVK) wjS) jV3) jVF) wiq) zNB) jVT)) (q (a (a (a (a (a (a (a (a (a (a (a (a VWK (v 5)) jVC) jVI) jVd) jVs) jVq) wkZ) jV5) (v 7)) whX) (m (-11) jVB)) jVg)))) qlC (l (o (q (Fcv~jVN~jVs~jVF)) (q (a (qd9~jVI~jVV) (v 7))))) (l (o (q (jV2~wwG~jVw)) (q (wzs~jVd)))) (l (o (q (a (a (a (a (a (FkL~jVw~jVM) (m 7 jVB)) jVT) (v 7)) jVI) jVt)) (q (wh7~jVZ~jVd~jVo~xCd~jVg~jVF~jVN~jV1)))))
  (d 52 (d 42 (zct 0x37380b03390813f2c48932251c84084cc09c32271c9a4283e7efa24276b40601f9f8c13a439251910425c139c3139437467ef41509314460820a140d40e6b9081f984250a34002faca3c20f7ef8827ac040177ecc43451400bc5d77ef0509c5c06c1e483393f6221a28a005e2e2683bf787e2a03085088460735c9fb110d145002f170f2c1dfbc3f170184284424039228217) (d 55 zqU (d 56 zlk (d 11 (zct 0xe4ac48443f8d30f326140e22703ca1e41364c3bfa02e543c0e2142a1781c7f1a61e64e281a44e0b943c826c9877f605ca8781c428542f038e0fe34c3cd1c889c0f6187904d930efec7c5950f038850a85c07064fc11b2644a39081121003b0089cb204e47cfd39487c5b500c08e3f81ee71a3c214a1783d115f1efe9e93e27088130fcfc721c9f0c0981d0c3809490efde5438182284c2703bb032b1113fd7ff0e5e5e1e0e7ee0fe0cf3904f569e3e1aa61e185ebac9d3102111e0bf6c05948cd090079fd9fc11d99989813ef30444532103b8104027974704535c8ba41110f1bea80f86ecab110bf5ff32c3057bf017a58e102390ec535c2e4144fa82a05a2ffebf99ce301f7c085940b88007a2f0b5c5d020f0f84c0b04eaa219) (zct 0x1c2472107f34c79a732e449c0f50f2665871dfd9f2c59e1e07109980bc0ebc14ecf4c9ddb3a373cf8f1e472c7f88104c98b0473d489e3e7963fd428220c08f101e2fff2f2f2b358ac7ae2f1daac64323b9dc5e171eb99d18e2f1f5ac9645b1b86c7b60415ba2e8f00cec2f8febfbe2cd8b3cbcb3ec306466c17bdcda662d77967da64c999e1b2bd1fabf987b1e670f67c89381ee0f5e57f67cb164a23007109980c40ef4ec39e1bc74f1f9619658e3f38f62084b83f3987e8ebce3d8a82a22104142e1d81d17f37938ad562b3cb8bc772b190c96eb71785cf66a74db9e1c5e7ab994ca3070121810c0f66808a0329dfd0f338c7a31ac422780f83c4e8dfcc7ea51f0f02843bb0309faffccb0c1ce7b00b9cb274b4470844412c9b1e0bbd1d5c048c90c070074fd7fe3260c1ce798b0e4c9a93421cd21024c998fb2e8d5500c52e8883c393f3fa8ce3478844f01e643c46351869fd3d4a3e1e0529f06be7f894a10ff5f29388400c28000a01604db05ba304d008112190d00e5f9ff8c9830ffaee4c9a93260439a420498b013b765d1aaa018a5dd5e720678765f1fd7f7c59b16797cec306466c17969cda662d77ced3264ccf0cd1e8ba7f43cce31e1e9e2113c079a0e8dfcc7ea51342401421dd8297fbbfbf13331306fc27ce618184e4e1e5e926e98d315de3ba278c4c23034c203f1baff77f6e2666260df84f9cc30309c9c3cbd2cdd33a62bbc7744f18984606b84948cc8880745c87f7865863c9361044d8e19e0968dfc63da491fe0283fbb3fafef0cb0c7449b08226cb3c12d38b9e2ef0923fc054774419c8417bfd9c6787cf0852702e6a0126939eff3d294d3c2637bf9cb2c33e26c105142f7113259eff368a2989cc0506713f0448932251c840890c01d9044e3982683e7e9ca4484d90940ccbeecac44c7ecff8194ca613090f709f043c93894484131383d2a130994d73892b92beaa5016623322401c40febf99ce301f7c085940b8800799e04eb8b884c3e0b02c13a7f67f1e66662604fd91114cac0ee2c89e5cad39ae45c888988f7c04948cb07a0765172107f03dce347842942f07a127a71efe9e9493138440a0ae7f03cc671a3c214a1783d0ba3dfd3d2926270881395dd95888bf5ff32c30575f805e9638408e42b104b2e1bd41502a27887f5fcce7180fbe042ca05c4003d0f809d71710987c2605827febf9cb2c31db082685ee6aed70b84131784c07191930b00eaa257))))) (d 42 (zct 0x1b9d1c89058435b691610c6585d818fc43f9284631b43d0040400c03010054f16024678fe61fece301e079bc3f08c25080f00262509d3d422038894c064074429d9c84058935c492984905ada45a58419f887ee1284631b43d0040400ce02012d09109026638fd7ec4c407039b87c04080074482024301212030494c85a0746cd01140653822b) (d 55 zqU (d 56 (uAA 0x94414220205a81) (zct 0x7224061c7e7c1610f579d981e04afcfdf31e631e01e4f88951148d01eadc9f2a5529c18426683203bf19f3f4e66618f60f4e4438fce3bf4e2c2c8830850985807800a996fd3f7dc4ccc4c93c2784f1636a614145e5e16ded339f1f167cd29289c1d318082919c1200eaaf3f39891c1c1c0a80198362ce7b60fa2102e0a123341681e0a01a8ba3c5c90498688e8940c22a381d03fdac9e7197d62127d5e4f52918335f4475dfcfcb1d963179d8e11d6c8212e717eba6fe73d960b0f17820826583903baefe7a58ecb18bd5c23ad90425ce2f5b40f7f39ecb0f1798bd604104cb87607b8bfd37fd38797879fa1817c13d793b918ff83299f67c18f7ab10d48d00ea9fc8ff32c33d31ec9d2c0ba470844412c7bf8c78b9d3d5c058df161c7e10f58179e04eacfc5fd13e767b1d91de8ef271fd880409733ab3c9672f25fc9c7f6a050135d16044ab8fcff6318c87980f4f108787e78f7f4f52918483f3979fdf899989913c385838da987070f7838f13ef9fc38f9a7271f13c0e69efe8799c643c0f702f62113c78781d1bf98fd4a268488816a7f97f99619e98f64e9605d2391588258f7f18f173a7a8540b0eeacfc443adfcb4162b058dc8817110a010873b8dd4077f04012a15ee01951dcbdfd68595859ba68b9124133823d7372e01f7f1a100a4d0aee0349ff3fb84a13a4652009a819d002efc4d8af01041de05870417e7f6865867b6c2093658239288840179fe6d249fe02b9baf3b056f8ff4fe93c99989927a4f9cc2828bcbc2cac24f39484809daafce694944e0e98c0852f37c7fa7f7626662649e93e730a0a2f2f0b2b0923272909251b55f9cd29289c1d71065e897e7f43cce321ee9e21279c203e684245e7f9ea53e1e0592710fe7fb432c33db61049b0c30472511081cb0ff9b4927f8081919a0d00e0c9fafe89cb362c8bf7610227363c58502f0cf50a4409ebfcfc194489ba1781e47d3faff44f26662644fdcc28291ccc4c4c2409f348480913d18bfe734a4a4ce8570418bab117f3fb432c33cb828226ca0473d10481d3fa0ba57c052df3f9fda19619e5c12113618608e7a20903a7f4174af80ae1efcfdc2509cba40134a019d005a7ef8af010c1dd7606562217ebfc6596182b9c7f20bd2480470d10412cb86e13a80b1fe482c2027f67f1e1226662604f04f9604f4888a656265204f1a8e121c5c9ac1172222623df0223dc4fecfe1c4c4ccc4c09e09f3c09e91114cbc4ca409e2d0c2424a537822e4444f68470447b89fd9fcb84899989813c13e3813d22229938994813c7a5848497267045c8f8af6c084ef16104fe73f9e2498e64c13c27d90a42cc6b262c48279a53891c37244f1164291223afc092899c1240e9fce7f1c9931cc982784fb2148598de4c78904f2ca3122469489e22c852276511c12513382481dfd7f38219618e3ae104d32470d30524f80ba0513c5e602d73cfd9f96244991204e09c789d9179264c20138e94204289e2bb4041094b874071c5faff996182b9c785e64e96582390ac412d1b5750540ac9e483faff32c31c74c74c9d2c324722b104b26c7b5750a815b7dfd7f99618e39b64e9618608e45620964f8f6aea1502a3ba25f)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r33,r34⟩,⟨r35,r36⟩⟩,⟨⟨r37,r38⟩,⟨r39,r40⟩⟩⟩,⟨⟨⟨r41,r42⟩,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩⟩,⟨⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩,⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcY {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (r62:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))<=zPay))
 (r83:qen zP zd zg zzd zg1 zyy)
 (r85:((zg1%4)=0))
 :0<=((((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(9*zi))+((-2)*zb))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClu (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zo) (x26:=zpi) (x27:=zs) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   zbl
   woX
   wug
   wuf
   zdj
   wpE
   zdC
   zho
   wn4
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (zsV r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r83)
   (wpc r85)
   (by clear*-no;omega)
   zg4
   (by clear * -;omega)
   om6
   zRj
   qv0
   zRn
   (by clear * -;omega)
   om8
   wy4
   qsk
   jsS
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wui
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zg4
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClv (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zmx9) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wuf
   zdj
   wrx
   qhw
   wqM
   om2
   om0
   wpE
   zdC
   zho
   wn4
   om2
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (zdl r30)
   (wrj r30)
   r42
   (qqZ r51)
   (wsy r62)
   (zgT r63)
   (wrO r83)
   (zkJ r83)
   (wpc r85)
   (by clear*-no;omega)
   om6
   wsk
   jBj
   om8
   qv0
   (by clear * -;omega)
   zRn
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClw (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zmx8) (x27:=zmx9) (x28:=zo) (x29:=zpi) (x30:=zs) (x31:=zth) (x32:=zy) (x33:=zyy) (x34:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wug
   wuf
   zdj
   wqM
   wrx
   qhw
   wqM
   om2
   om0
   wpE
   zdC
   zho
   wn4
   om2
   om0
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   r13
   (om3 r14)
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (zbB r41)
   r42
   (qqZ r51)
   (wsy r62)
   (zgT r63)
   (wrO r83)
   (wpc r85)
   (by clear*-no;omega)
   wsk
   om8
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zKN
   zRn
   qsk
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wy4
   (by clear * -;omega)
   jfU
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wui
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClx (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx8) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   woX
   wqM
   wqM
   wpE
   zdC
   zho
   wn4
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   (wjE r16)
   r17
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   (wrj r30)
   (wws r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r83)
   (wpc r85)
   (by clear*-no;omega)
   om8
   wsk
   om6
   qv0
   zRn
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uCly (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   om5
   wvW
   wuv
   wrq
   wog
   wjO
   wjP
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   wug
   wuf
   zdj
   wqM
   wpE
   zdC
   zho
   wn4
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   (wjE r16)
   r17
   (wku r18)
   (om1 r19)
   (wum r21)
   (wjR r22)
   (qqs r23)
   (wzG r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (wrj r30)
   (zOA r33)
   (wws r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r83)
   (wpc r85)
   (by clear*-no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   wsk
   (by clear * -;omega)
   wsv
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev zte:=(uAU 0x8746492b475324234f562241)
private abbrev zVm:=(uB 0x56d0298)
private abbrev zTv:=(uW 0x8d50674244224d4a4e5f41)
private abbrev qeZ:=(jU 4268687 0x1fb8472c0362c8a436ac23348afe1)
private abbrev zWo:=(uYt 0x7be6d293361c09338013fcffd0086e1)
private abbrev qqI:=(uAz 0x951c1085e)
private abbrev qlw:=(uFr 0xe008ae102143a688c1a1404c2245b0b5c73b)
private abbrev qpz:=(uMm 0xff0479f6dae91cfe026a029d4e10cd4d314c05a8f29a84a85f4de7f727cf509)
private abbrev qpB:=(uU 0x92315308443a1cb484)
private abbrev qxa:=(uB 0x5f1008a)
private abbrev qBY:=(jU 6427285 0x13f7c87a71f2a4887f0533928648f49d44cc1872a54cdd89eb6f)
private abbrev qec:=(uET 0x3bce33b7c5c0760110f88e76390ed4a84112b911d05004bfc7e62bf)
private abbrev qhq:=(uAc 0x2009641940e45f)
private abbrev zZi:=(jU 9671321 0x1bc4ff8129e1d0911993ee0d8da63736600528b97c91f429207891370cfd354c3f0453e4a42921)
private abbrev zTI:=(uUs 0x1ee5238a2e353de6413aa7e475f7d9d3ef5239)
private abbrev qto:=(uFs 0x16754e)
private abbrev qq3:=(uAz 0x8a98d065a)
private abbrev zYL:=(uB 0x5110093)
private abbrev qe7:=(uW 0x9b43294742646c454c6240)
private abbrev qfA:=(uAA 0x802b2c85303130)
private abbrev qsl:=(uHS 0x10d1474912023856a1b7)
private abbrev qtc:=(uPj 0x1da78c6acfb551b44e86a96374ea7e085e3dc)
private abbrev qdT:=(s 3 10 23 0x28150a8604d75210e32523a25171500b532a84509578e0923243c508b0)
private abbrev qeJ:=(uAB 0x8f32674821202e70)
private abbrev qmT:=(d 65 (uU4 0x17920466538986524c82130e71567d3296f5f10153aa8) (uMD 0x1ec179db64710df0f03dccf999c016278))
private abbrev qoR:=(uR 0xc05e2125c0d5622170)
private abbrev qCI:=(uW 0x9f212580884c422122412b)
private abbrev qql:=(uAB 0x916f294761606d73)
private abbrev qyb:=(uR 0xc5516eaa48606c6173)
private abbrev qe9:=(uWt 0x2df5af9d997e5cfad64ca425c79d69af461d6999be6153399664f89d4fdeadaf4db3acc9925538fa54c)
private abbrev qyG:=(uL6 0x7a793d64c538fe569d2349deb0)
private abbrev qtl:=(uBj 0x4aa3cd9a6bf409b22647f088a046f9c3a6089b89ca27d2848968)
private abbrev qL2:=(uOg 0x294fb943d4c6750161f090f99954386584393c490d5bac292f4e724c1f77875ede596892798)
private abbrev qLD:=(uI 0xbc555043)
private abbrev qtr:=(uIG 0xaa484148415142414f40)
private abbrev qdN:=(jU 4201109 0xc1d7a8b2b800c54444ab1577326509157161d3c8)
private abbrev qAZ:=(uBc 0xada8c42a750295406a3512c4273)
private abbrev qjf:=(uB 0x5350088)
private abbrev qx4:=(uU 0x8d209de8041a050041)
private abbrev qsY:=(uG 0x11b64100c8cd)
private abbrev qAC:=(uG 0x11d20321c4cf)
private abbrev qIV:=(uG 0x4294904804c)
private abbrev qEw:=(uM5 0x1414a55148c0317a78462e4f0158a7465128bc4324014dca71)
private abbrev qcW:=(uL8 0x70ebe781f9327a4f220f1da31137c73ce83eab3)
private abbrev qSJ:=(uAB 0x9d2061c67071626c)
private abbrev qFp:=(uUl 0x45e5c800bc89a24111d4e52107e4)
private abbrev qk1:=(s 4 11 22 0x3c1300207e04c13c6181e0cc39b1f0230bc011059e30182788181e09e13cc)
private abbrev qiE:=(jU 4235917 0x7386b20489e76fe18658ac)
private abbrev qDT:=(uAZ 0x83414b2827835347414145424c)
private abbrev qoX:=(d 7 (uNz 0x26679789410cf13285a266241fce9369a4d2248ca111) (uEt 0x166f2f2200de2c83a2cc2943fba5b5a5a084ca4))
private abbrev qu3:=(uAk 0x8784478b104581194b8982121a41)
private abbrev qU9:=(uYz 0xdac5ebca8c1063165196567e837cb4b4b48483f5c)
private abbrev qMC:=(uIC 0x9020c626e1a9888e38188f0c430490c87a34)
private abbrev qXW:=(uSR 0x7e4479708e890495e449d1208983a81ea5225127e4)
private abbrev qSW:=(uVJ 0x1387e0e7789c0d6f4323b38dec71b8202f0ebcdd0e0f43add2e9767)
private abbrev qsS:=(uAk 0x83306f9562473831396632323d34)
private abbrev qUN:=(d 18 qsS (uVI 0xa5b48c448eb46d5d578e744d40406f204578db4646d6bd74445b21))
private abbrev qTb:=(uYa 0x227eef613a4849bc8a744824c3a9ca49497e4)
private abbrev qBs:=(uBc 0x82a2c904433204403840a050a2f)
private abbrev qSl:=(uA8 0x1b83f08bf7c0dcc55c97900a3b8cc574fad46a3f44c95797)
private abbrev qx3:=(jU 3185174 0x20e67f02c8800bc726b0608ddce4e8467)
private abbrev xlf:=(uMY 0x707e8cdd0c7ee3f722081671c610f88e7eae585867)
private abbrev zvt:=(uSY 0x171f38e7f8aafbaa4d806f3d8bca31be3d9e7df3a5cf5ebecb33)
private abbrev zB7:=(jU 4268687 0x7aeb5092123c20043c3e1c39410c)
private abbrev zCr:=(uAF 0x44d184e413188261)
private abbrev qc0:=(uBx 0xc0944b4f484161)
private abbrev qdb:=(uK 0x80664a426444)
private abbrev zXP:=(uUm 0x2d1e2e23f9c5c4c149a8b165337bb9ca97)
private abbrev zWr:=(uCi 0xf19c7d7574b24e5ecd4bd31b7b678f3e9f971)
private abbrev zRi:=(uDd 0x4840814745204221127024214124218d834342422f)
private abbrev zZq:=(uAZ 0x9768622063246548212844236f)
private abbrev zFi:=(jU 5317264 0x8c6308c9f3805a171f5d533910649730a6c4)
private abbrev zFp:=(uF7 0x17cd917d5b740b9a4be56a48a3d56ea397297cbba74ab7a4)
private abbrev qmc:=(uJA 0x202e02a2a184403418586a850c2110623230980c3)
private abbrev zZR:=(uA 0xa96255)
private abbrev qKk:=(uA6 0x9686625288502340a8a178499694)
private abbrev qqw:=(jU 6298261 0xbd1d33384e80c27884d9c1829e5c627ea32a844273b4da90e54)
private abbrev qhz:=(uAF 0x41e5389682370ac1)
private abbrev zsd:=(uAG 0x3f59ebf3a975d46fc78b9091eb2f83e7ec79f2f4a3f93)
private abbrev qLm:=(d 15 (uEB 0x10a40c2444c51440900c0180e085050820a0443413087444) (d 12 zsd (jU 5280281 0x7eb3d7ef83d7a37ca3c8a32d064aa3e7e1cf3d83ea9f2d3)))
private abbrev qQ1:=(uCs 0x976863622024654522212844236f)
private abbrev quc:=(uIE 0x879406045118953424)
private abbrev xiP:=(d 103 (uBv 0x894526274147151035201121371333483b17) (jU 6394524 0x39ff07d7f2f9036f468f8c31c13cb5ca4c7dbc7c28fac1f9a6265713))
private theorem xt7 {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wd2:=tree85 d (rL8 [zte,zVm,zTv,qeZ,zWo,qqI,qlw,qpz,qpB,qxa,qBY,qec,qhq,zZi,zTI] zte).get (rL8 [(uG),(s 4 14 25),(uQ0),(s 4 13 26),(s 4 10 22),(s 5 13 20),(uV1),(uA4),(uZ1),((fun t=>jU (t%268435456) (t >>> 28))),(uQy),(uOU),(s 4 10 24),(uIF),(uBR),(uV5),(uMp),(uAF),(uHu),(uYt),(s 4 9 26),(uEU),(uAn),(uCR),(uEj),(s 5 13 16),(uUP),(uF8),(uFQ),(uXI),(uOc),(uM7),(uKd),(uV7),(uQj),(uV6),(ubC),(uZo),(uPT),(uPG),(uAh),(uDg),(uB5),(uYA),(uGb),(uWG),(s 4 12 27),(uC3),(uLx),(uQZ),(uRp),(uKl),(uSW),(s 4 8 26),(uYu),(uHA),(uD2),(s 4 16 28),(uKP),(uD7),(uCl),(uF9),(uAb),(uHK),(uKb),(s 4 10 28),(uUM),(uAY),(uR2),(uG5),(uQi),(uFU),(uDH),(uG6),(s 4 12 30),(uUA),(uFf),(uB2),(uGF),(uBG),(uOt),(uGh),(uT9),(s 4 15 25),(uFG),(s 4 11 22),(uD9),(uNC),(uHD),(uXE),(uGo),(uKA),(uBC),(s 4 14 31),(uGL),(uBE),(uOv),(s 4 12 29),(uPt),(uKD),(uH3),(uDU),(uLJ),(s 4 11 24),(uNB),(uTL),(uIt),(uFp),(uSg),(uK1),(uTg),(uA1),(uYo),(uQM),(uEV),(uFD),(uDu),(uCj),(ua7),(s 4 9 28),(uIK),(uGS),(uIM),(uBs),(uPP),(uLb),(uBB),(uBZ),(uLw),(uB9),(uA5),(uBY),(uBj),(uD8),(uGz),(uMs),(uHl),(uLE),(uC2),(s 5 10 17),(uFP),(uRw),(uDZ),(uCL),(uQ2),(uUS),(uGE),(uSS),(uB1),(uKN),(uAg),(uBF),(uFO),(uFu),(s 5 15 22),(uOz),(uI2),(uFY),(uVV),(uJY),(uKj),(uET),(uEk),(uU),(uAH),(uAi),(uEe),(uFT),(uKX),(uR3),(uIu),(uRY),(uJO),(uRa),(uDP),(uGg),(uJN),(uLD),(uGl),(ua9),(uCO),(uHo),(uJQ),(uEN),(uHO),(uLn),(uV2),(uRT),(uC1),(uV9),(uB3),(uHB),(uED),(uA9),(uGq),(uD0),(uJH),(uTl),(uC7),(uIl),(uH7),(uFC)] (uG)).get (uG) 8 4 8
theorem uCnh {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46:ℤ}
 (r0:weu x31 x10)
 (r1:wdV x31 x10)
 (r2:0<=x32)
 (r3:wpb x32 x31 x42)
 (r4:wk6 x32 x31 x42)
 (r5:wdf x34 x10)
 (r6:wuj x34 x42 x31)
 (r7:wqZ x34 x10 x42 x31)
 (r8:0<=x35)
 (r9:wiO x35 x42 x10 x8)
 (r10:bZx x35 x42 x10 x8)
 (r11:weu x35 x25)
 (r12:wdV x35 x25)
 (r13:wjT x36 x31)
 (r14:wvy x36 x31 x8 x28)
 (r15:zFz x36 x31 x8 x28)
 (r16:wdH x37 x8)
 (r17:wdH x37 x36)
 (r18:wqK x37 x8 x36)
 (r19:zsu x38 x40 x46)
 (r20:0<=x38+x0+4*x3)
 (r21:zbz x38 x40 x46 x0 x3)
 (r22:we7 x30 x11)
 (r23:web x30 x11)
 (r24:0<=x33)
 (r25:bZx x33 x42 x10 x8)
 (r26:weu x33 x12)
 (r27:we7 x8 x13)
 (r28:weQ x26 x45 x14)
 (r29:weQ x2 x3 x15)
 (r30:we7 x5 x16)
 (r31:we7 x6 x17)
 (r32:we7 x4 x18)
 (r33:we7 x7 x19)
 (r34:we7 x16 x20)
 (r35:web x16 x20)
 (r36:we7 x14 x21)
 (r37:web x14 x21)
 (r38:we7 x17 x22)
 (r39:web x17 x22)
 (r40:xBa x16 x18 x15 x23)
 (r41:we7 x15 x24)
 (r42:web x15 x24)
 (r43:0<=x8)
 (r44:0<=x28)
 (r45:wnY x8 x28 x39 x44)
 (r46:wik x8 x28 x39 x44)
 (r47:weQ x42 x39 x26)
 (r48:wed x42 x39 x26)
 (r49:0<=x31)
 (r50:wdV x31 x42)
 (r51:wgw x10 x29)
 (r52:wdf x30 x32)
 (r53:0<=x44)
 (r54:0<=x46)
 (r55:who x39 x9 x0)
 (r56:wiS x39 x9 x0)
 (r57:weQ x1 x9 x27)
 (r58:wed x1 x9 x27)
 (r59:ww0 x42 x31 x10 x8 x2)
 (r60:wed x34 x8 x2)
 (r61:whN x39 x26 x8 x2 x25 x1)
 (r62:wdH x40 x37)
 (r63:wdf x40 x37)
 (r64:wiF x40 x3)
 (r65:0<=x26)
 (r66:who x30 x11 x0)
 (r67:wiS x30 x11 x0)
 (r68:0<=x41)
 (r69:0<=x3+x29)
 (r70:wiF x40 x2)
 (r71:whN x39 x26 x8 x2 x12 x1)
 (r72:0<=x45)
 (r73:wh8 x26 x45)
 (r74:wnn x5 x29 x8 x2)
 (r75:wqo x5 x29 x8 x2)
 (r76:wlJ x6 x39 x26 x30 x8 x2)
 (r77:wmP x6 x39 x26 x30 x8 x2)
 (r78:wki x4 x39 x26 x3 x8 x2)
 (r79:wk9 x4 x39 x26 x3 x8 x2)
 (r80:wj1 x7 x39 x26 x45 x8 x2)
 (r81:zbh x7 x39 x26 x45 x8 x2)
 (r82:wjW x5 x6)
 (r83:wjW x6 x5)
 (r84:wh8 x5 x6)
 (r85:wfS x4 x7 x6)
 (r86:wfS x7 x4 x6)
 (r87:wfS x6 x4 x7)
 (r88:wdH x26 x27)
 (r89:wdf x26 x27)
 (r90:wdH x44 x0)
 (r91:wdf x44 x0)
 (r92:zjT x30 x41 x39)
 (r93:zRG x41 x30 x39)
 (r94:wdH x45 x46)
 (r95:wdf x45 x46)
 (r96:zN2 x29 x41 x8 x9 x39 x13)
 (r97:wed x26 x45 x14)
 (r98:wed x2 x3 x15)
 (r99:wdV x5 x16)
 (r100:wdV x6 x17)
 (r101:wdV x4 x18)
 (r102:wdV x7 x19)
 (r103:qoJ x16 x20 x17 x43 x19 x14 x21)
 (r104:xqJ x17 x22 x16 x43 x19 x14 x21)
 (r105:Fff x16 x18 x15 x23 x43 x17 x24)
 (r106:xPe x8 x28 x39 x45 x26)
 (r107:(0<=x8+x28+(-2)*x39+(-4)*x45\/0<=x8+x28+(-2)*x39+(-4)*x26))
 (r108:(0<=x26+(-1)*x45\/0<=4*x26+(-1)*x8+(-1)*x28+2*x39))
 (r109:0<=-1+(-2)*x29+x30+x41+(-1)*x8+2*x13+x2+(-2)*x43)
 (r110:(0<=-1+(-1)*x40+(-3)*x2\/0<=x40+3*x2))
 (r111:(0<=x31+(-2)*x10+(-1)*x8+(-1)*x25+x26+2*x9+(-1)*x1+x27+(-1)*x2+x43\/0<=-1+(-1)*x31+2*x10+x8+x25+(-1)*x26+(-2)*x9+x1+(-1)*x27+x2+(-1)*x43))
 (r112:(0<=x31+(-2)*x42+x26+(-1)*x27+(-1)*x45+(-1)*x14\/0<=-1+(-1)*x31+2*x42+(-1)*x26+x27+x45+x14))
 (r113:(0<=x34+(-1)*x8+(-1)*x26+x45+x14+x21+(-1)*x39+(-1)*x30+(-2)*x2+2*x41\/0<=-1+(-1)*x34+x8+x26+(-1)*x45+(-1)*x14+(-1)*x21+x39+x30+2*x2+(-2)*x41))
 (r114:(0<=(-1)*x14+(-1)*x15+x24+x26+(-1)*x29+(-1)*x3+(-1)*x45\/0<=-1+x14+x15+(-1)*x24+(-1)*x26+x29+x3+x45))
 (r115:(0<=1+(-1)*x10+(-1)*x25+(-1)*x30+(-1)*x15+(-2)*x39+2*x26+x9+x41+(-2)*x45+x29+x43\/0<=-2+x10+x25+x30+x15+2*x39+(-2)*x26+(-1)*x9+(-1)*x41+2*x45+(-1)*x29+(-1)*x43))
 (r116:(0<=(-1)*x10+x14+(-1)*x21+x26+(-1)*x45\/0<=-1+x10+(-1)*x14+x21+(-1)*x26+x45))
 (r117:(0<=(-1)*x10+(-1)*x8+x39+x26+(-1)*x2+(-1)*x41+(-1)*x19+x29+x43\/0<=-1+x10+x8+(-1)*x39+(-1)*x26+x2+x41+x19+(-1)*x29+(-1)*x43))
 (r118:woo x33 x12)
 (r119:(0<=(-1)*x31+(-1)*x35+x42+x8+(-1)*x39+(-1)*x26+(-1)*x29+(-1)*x9+(-1)*x27+x2+2*x6+3*x41+(-2)*x13+(-1)*x17+x43\/0<=-1+x31+x35+(-1)*x42+(-1)*x8+x39+x26+x29+x9+x27+(-1)*x2+(-2)*x6+(-3)*x41+2*x13+x17+(-1)*x43))
 (r120:(0<=-1+x17+(-1)*x22+x30+x8+2*x2+(-1)*x31\/0<=(-1)*x17+x22+(-1)*x30+(-1)*x8+(-2)*x2+x31))
 (r121:(0<=4+(-1)*x35+(-1)*x30+(-2)*x2+x15+x17+x19+2*x8+(-1)*x39+3*x26+(-1)*x0+(-2)*x27+(-2)*x45+x46+3*x29+(-4)*x13+4*x43+(-3)*x31+(-1)*x25\/0<=-5+x35+x30+2*x2+(-1)*x15+(-1)*x17+(-1)*x19+(-2)*x8+x39+(-3)*x26+x0+2*x27+2*x45+(-1)*x46+(-3)*x29+4*x13+(-4)*x43+3*x31+x25))
 (r122:zeo x20 x14)
 (r123:(0<=x31+(-1)*x10+x19+(-1)*x26+x8+(-2)*x41+x29+(-1)*x13+x43\/0<=-1+(-1)*x31+x10+(-1)*x19+x26+(-1)*x8+2*x41+(-1)*x29+x13+(-1)*x43))
 (r124:(0<=-1+x5+2*x16+(-1)*x20+x44+(-1)*x42+(-1)*x29+x9+x2+(-1)*x45\/0<=(-1)*x5+(-2)*x16+x20+(-1)*x44+x42+x29+(-1)*x9+(-1)*x2+x45))
 (r125:(0<=(-1)*x8+x17+(-1)*x16+(-2)*x2\/0<=-1+x8+(-1)*x17+x16+2*x2))
 (r126:zga x43)
 (r127:zhZ x16 x20)
 (r128:(0<=x10+(-1)*x8+(-1)*x25+(-1)*x37+2*x13+x2+(-1)*x28+2*x39+x26+(-1)*x29\/0<=-1+(-1)*x10+x8+x25+x37+(-2)*x13+(-1)*x2+x28+(-2)*x39+(-1)*x26+x29))
 (r129:(0<=3*x8+(-2)*x39+(-1)*x44+(-1)*x41+x29+2*x2+x6+(-1)*x26+(-2)*x13+x43\/0<=-1+(-3)*x8+2*x39+x44+x41+(-1)*x29+(-2)*x2+(-1)*x6+x26+2*x13+(-1)*x43))
 (r130:(0<=1+x8+x17+(-1)*x41+x29+2*x2+(-1)*x14+2*x43\/0<=-2+(-1)*x8+(-1)*x17+x41+(-1)*x29+(-2)*x2+x14+(-2)*x43))
 (r131:qfJ x8 x23)
 (r132:(0<=(-1)*x21+(-1)*x45+(-1)*x41\/0<=-1+x21+x45+x41))
 (r133:bZa x22)
 (r134:(0<=-1+2*x31+x8+(-1)*x28+(-1)*x37+x45+x14+(-1)*x23+x39+(-1)*x44+(-2)*x9+2*x5+(-2)*x29+2*x2+2*x41\/0<=(-2)*x31+(-1)*x8+x28+x37+(-1)*x45+(-1)*x14+x23+(-1)*x39+x44+2*x9+(-2)*x5+2*x29+(-2)*x2+(-2)*x41))
 (r135:(0<=-1+(-1)*x5+x16+x17+(-1)*x18+(-1)*x15+(-1)*x23+(-1)*x39+(-1)*x26+(-1)*x3+(-1)*x29+x2+x4+2*x41\/0<=x5+(-1)*x16+(-1)*x17+x18+x15+x23+x39+x26+x3+x29+(-1)*x2+(-1)*x4+(-2)*x41))
 (r136:wmN x25)
 (r137:(0<=(-1)*x6+x17+(-1)*x15+x24+(-1)*x8+(-2)*x2+(-1)*x5+x16\/0<=-1+x6+(-1)*x17+x15+(-1)*x24+x8+2*x2+x5+(-1)*x16))
 (r138:bZV x21)
 : False := by
 exact Gap74.uci (jYX x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46)
  (efBP (l (q (qu9~wfP))) (l (q (jV1~wgg))) zrI (l jV4o) (l (o zGM jV4p)) (l (q (whp~jVB))) (l (q (Xl3~jV1))) (l jV4q) zBo (l (q (a (wgN~wjH~jVB) (v 8)))) (l (o zNv (q jV4r))) (l (q (qTB~wzA))) (l (q (whJ~zco))) (l (q (wgG~qSZ))) (l (q jV4s)) (l (o (q (whF~qUZ)) (q jV4t))) (l (q (wfR~jVA))) (l jVix) (l jV4u) (l (q jVtK)) (l (q (a (a wgH (v 0)) wmg))) (l (o jVtL (q (wip~jVj~wmY)))) (l (q (jVa~wf1))) (l (q (juY~wgh))) zgQ (l (o zuZ (q (jV4~whZ~jVD~jVA)))) (l (q (zTL~wgT))) jm1 (l (q (VJU~wiI))) (l (q (zG0~wiq))) VNU (l jVje) (l (q (a (v 4) wjS))) (l (q (a (v 7) wj6))) (l (q (jVc~wlS))) (l (q VEQ)) (l (q (jVK~wlH))) (l (q (zBf~wrk))) (l (q (jVT~wlj))) (l (q (qca~woi))) (l (q (qvb~jVn~jVo~wmX))) (l (q Xlg)) (l (q (zDE~wpd))) woe zoO (l (q (VJD~wpz))) (l jV4w) (l (q (XnQ~wuu))) (l (q (VHz~wtZ))) zjZ (l (q (jV1~zuL))) (l (q (wfP~jVd))) (l (q XcS)) qo9 jpd (l jV4x) (l (q (a (wjc~jV6) (v 0)))) (l (q (qvP~wxt))) (l jVpA) (l jV4y) (l jV4z) (l (q (a (a (a jVpM (v 2)) jVv) (v 1)))) (l (q (wh6~whr))) (l (q VqT)) (l (q (xJg~wmg))) zfM (l (q (jVa~wf1~jVj))) (l (q (a (jVy~wgh) (v 0)))) xti (l (q (a (v 3) jVd))) (l (q (xJg~wmr))) (l (q (a (a (a jVpM (v 2)) jVI) (v 1)))) xrM (l (o zl9 jvh)) (l (q jVpB)) (l (q jVpC)) (l jV40) (l jV41) (l jV42) (l jV43) (l jV44) (l (q (jVF~wgW~jVV~wlk~jVA~jVH))) zMC zq7 zxJ zu9 (l jOG) zlT xvx (l (q (jVs~jVX))) (l (q (woz~jVj))) (l (q (a wpz (v 0)))) (l jV45) (l (o xBn jV46)) (l (q (wlk~wtB))) (l (q (wok~wps))) (l (q (a (a (a (a (a (m 15 jVd) (m (-20) wia)) wf8) zy3) zPE) whA))) (l (q (jVs~wlk~wiA))) (l (q (zQs~whX))) (l jVpl) (l (q (jVQ~wkN))) (l (q (jVY~wkZ))) (l (q (jVF~wj7))) (l (o (q (jVc~wlS~jVT~wlm)) (q jV5h))) (l (o (q (jVT~wlj~jVc~wlm)) (q jV5h))) (l (o (q (jVc~jVZ~jVM~wk7~wlm)) (q (jRA~jVM~woK~wlm)))) (l (o (q (a (jVA~jVz~zPE) (m 4 wlk))) (q (jVs~wlk)))) (l (o (q (VJD~VPb)) (q (VJD~qeO)))) (l (o (q VJU) (q (qpt~jVA~jVz~zPE)))) (l (q (a (a (jV47~jVA~whA) (v 2)) xWO))) (l (o (q (jV2~wkY~zxP)) (q (wh6~zpa)))) (l (o (q (jVt~wfP~jVA~jV9~jVV~jV6~jVe~jVX~jVH~wlm)) (q (a (a (a (a (a (a (a (a (qOA~wgg) (v 8)) jVv) jVs) wgb) (v 1)) jVm) (v 2)) wpe)))) (l (o (q (jVt~qWA~jVV~jVm~wok~jVq)) (q (qOA~zuL~jVs~jVX~wlk~jVK)))) (l (o (q (wf0~jVA~jVs~wlk~jVK~jVW~wjc~jVy~jV8~zrw)) (q (a (a (a (a (a (a (a (a (a xVX (v 8)) jVV) wok) jVq) jVx) wgW) jVa) jV7) qmx)))) (l (o (q (XcW~jVf~jVV~jVw~jVP~wok)) (q (a (a (VND~jVp~jVs~jVd) (v 3)) wlk)))) (l (o (q (a (a (a (a (a (qkR~jV9~jVy~jVo~zYA~wtZ) (v 9)) wia) qDY) jVd) wlm)) (q (xjB~jVv~jVa~jVM~zPE~wuu~jVC~wnS~qeF~jVw~wpe)))) (l (o (q (jVD~jVK~jVx~jVV~wok)) (q (zss~jVq~jVW~jVs~wlk)))) (l (o (q (jVD~jVA~wgW~jVV~jVH~wnS~jVi~jVd~wlm)) (q (a (a (a (a (a (a (a (a zss (v 8)) wjc) jVs) (v 2)) wia) jVh) jVw) wpe)))) (l (o (q (qin~jVI)) (q Xg6))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (jV1~whJ~whZ) (v 8)) wjc) jVs) jVw) jVC) jVm) (v 2)) wkI) VBE) wir) jVg) wlm)) (q (a (a (a (a (a (a (a (a (xbF~wgN~wjH~jVA~wgW~jVV~jVd) (v 9)) jVX) jVH) wkC) XgW) whA) jVT) wpe)))) (l (o (q (a (a (a (qqc~jVb~jVa) (v 8)) jV7) jV1)) (q (jVg~jVO~jVy~jVA~jV8~jVt)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 4) whJ) jVy) jV8) jVM) jVT) jVh) wf8) wjc) xth) jVj) wxt) qDY) wps) xzJ) zky) FVP) VhU) jV9)) (q (a (a (a (a (a (a (a (a (a (wpB~wgN~jVa~jV7~jVo~jVg~jVi~wgA~wgW~qKo) (v 0)) wvm) qeF) wtB) xrb) zuz) (m (-4) wlm)) (m 3 jVt)) jVv)))) (l (o (q (jVl~jVK)) (q (qFj~jVq)))) (l (o (q (a (a (a (a (a (jVt~jVD~jVh~jVs) (v 8)) qmx) jVd) jVk) wlm)) (q (qOA~jVB~jVi~jVV~jVA~zrw~jVw~jVL~wpe)))) (l (o (q (a (a (a (zEw~wiR~jVl~woz~wjH~jVw) (v 9)) (v 2)) wok)) (q (jVE~wjk~jVS~wpz~whZ~jVd~jVC~jVH~wlk)))) (l (o (q (jVA~jVT~jVr~jV8)) (q (zms~jVg~jVc~jV7)))) (l (o (q wlm) (q (jV2~wpe)))) (l (o (q (qkQ~jVl)) (q (jVr~jVS)))) (l (o (q (a (a (a (a (a (jVB~jVA~jV9~whr~whA) (v 2)) jVz) zPE) jVV) jVw)) (q (a (a (a (a (a (a (a (a (a zHs (v 8)) jVv) wfR) wir) jVH) jVu) zYA) jVs) jVd)))) (l (o (q (a (a (a (a (jMY~zYA~wpz~wnS~jVd~jV7) (v 6)) jVs) wir) wlm)) (q (jV2~qoz~zPE~woz~wia~jVw~jV8~jVQ~jVV~whA~wpe)))) (l (o (q (qT4~jVT~wnS~jVd~jV7~jVq~qpv)) (q (Fl0~jVg~wia~jVw~jV8~jVK~xWO)))) (l (o (q (jVA~jVR)) (q (zms~jVU)))) (l (o (q (jVx~wok~wnS)) (q (qfI~wlk~wia)))) xGA (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (jV2~zd3) (v 8)) jVz) whr) wlk) jVK) jVR) wgW) wpz) wgb) wlU) zdo) jV7) zrw)) (q (zib~jVA~jVu~wfR~wok~jVq~jVU~wjc~woz~jV6~wkw~wuL~jV8~qmx)))) (l (o (q (a (a (a (zTT~jVc~jVT~jVn~jVo~jVR~wjc~jVs~jVP~jVw) (v 2)) (v 4)) zrw)) (q (a (a (a (a (a (a (a (a (a (a (a (a (v 5) jVr) jVg) jVZ) jVM) jVU) wgW) jVV) (v 3)) jVd) jVH) jVY) qmx)))) (l (o qyO zf5)) (l (o (q (jVQ~jVT~jVo~jVf~jVA~jV8~jVE~jVc)) (q (a (a (a (a (zPA~jVg~jVM~jVp) (v 8)) jV7) (v 5)) jVr)))) xr4)
  (d 103 (d 104 (d 105 (d 110 (uG 0x12763948b450) (d 111 (wd2 0x120215c3f94f6f470a41a5f1f6f93d3eaedece3065945c18dec1c2e0613d9d4fb8c86972df222097701d974d6135291580790b53d73483ecc420426482fd56c96105012920c027b881cd441890c4904553b07040478785f97867b9afbc9a2cecae7f47f87cffe7cf29b55ef653a5a272e91fbd3e6bd2290ad3e0b0bfad4ff45110ee4733a1d4ec540c9ecf87d0cbcbbd7e6e9eea9e3d1bc5a07e5e9f1a4a16355e2771f85610a9ac9820894e07e13c921e3aa14e5de2271f20f52627a2071d5aa351f5b7a40c24a643309f3cba709ab201346009bea783a1d09875160227472376a79f13624c82ce264d3a26770053c7765c4a0e0253c2b84f3454f87b0f0b79309afe793823a5a4c32e27b19a3d694c662642139899045e1962cdedb3e38cd6ccc8c0412090c88f9690c8394d120c413cd1df5b57ce93c05898b45b6db4fcd868a030daaf0c5b55a2223990e89d1fbbcb34025b63e191140801a9915027a49dc147b3e385b84c13dfbc235572c4e1b232c0fac24c137e0c0134018708a36b677f3b6ed6926c0010415e2a6a4186688c5809f3f321107abc414f3f81ed3dbb11d3c116e2ae96624f71d64453d29c4f271603bac8c5df24974822707f25e0f67c5c1fe9d6266f6c92683fa8ab0d04663f3fb98d049ebf9309545a2fecd92755a1fa9e1fa091ca91c89e1dc77d6d5f3b4f016262d16db6d3f361a2db55e18b6ab4200088e643b2747eef2cd0096d8f8644502006a645409e4c5428b0ce208e83934e20281bf20aa2c59886318a5488da6896a33a2a238af0c0c5b9a6a23b080a8ef2b043c0ce5888f857001e2ebec64f7445a3d829c1366aef8ef164ad29baba297e62e364afbd74a5c20c4343e2784f1e0728f3f13afb7c77673691d8cd9598d7958e4a609ad29ff33a9d329e5228c7a993791182f8a0f5c9c2fc93abf5b59230c9ccdc82fdcd1e6194e9d7e1eafd6d464d2ee4771793bfbf596c9a7676d3664f46ace8b215c8f1e1fd795792dff84f4ca285e57e35f2e9ec7ded79578a4d9ca175380e4fe9d5d3b275795d7f8aba41ca48805909ffc3f79684cf8f8de4ceee9ebeb1f2b79650a0bc793a86009f8f1f4ec4d93b4c9fd51da23047a8204fa4fbda4c210f127f12b37bd3728750e1dc4f9ff1f32ea4e4fed6966a8ef5251101f89f66524856052ad94dae62549d8c410104c882369e7ddc5299091608700dfc02f0c0e12801e00337c52bc0de03bc31e19e006423202b7c3131527823c3f8044105f40a9811948541402b94322a8250a83210a82989eb249251148295021b8272800a014629e154001215009b899161e9662a30c282cc050102827641430839e0c7869e4664828814ea511540f9df2ef6734d3e045fec6bbdbbceed4e0e9f6020880b1fe173629fd97693977c87e05ca0005007815406100d902282c5099e0c5013c0d9019e1cc830fdd403280e2049e0c690064c1903208c8787045801e41) (d 117 (wd2 0x2016a2b89e7f15270ed27a0dac02d9dd150e8761c591604a4f4da76cf26dc4a4e41c06a544109e240f0fbf171f4b23370b015b0000480115180d7f401051170828c10b06813cf7c58f4a4cd8702bc0004ff3ff4021b841048a442809e7be2c7a5266c3815e000372c7fe810fc208245221404f572a21d088d2492090f0891591080bd65041e29ee207359b642da1468fb91c7612e44d084a29ed3e7588200d4a05c13d48f01f9ed6d616c697130f8e8244974f42ca14b0327c54b9f7de10501a970e027bc924147f2b049028207a186b34ef3ed9277c276c213dedb3ba1ed9344a2c1814677d1b61ffa1020a2f6d49067e684d01a0ce0113d194546ccb623a8b8319474ff89ec74f29f17709f1435ac693c9dfb4f19f254e7bd7f4aed9d5e0472093f84f2ba7f1269fa91f4200bfb0806f1709fc0081f2168f63581fb207b3340b30b258db0b3fd1be1213c8f3631fcd97e80db502885b40fd1d03e481e09d23cdbc9bcc140157f486fe46b26f0c79bf33edf38b3f23f9fb781a50cf87f15e729725395f2b8b6319030709e8ea2ec292749cfd491309798f8f4ecf3d6304c3b18ca91788e26a7f1e4ce34d1a9fc388e554fac1248f63c9e56db8a49dcd1515e8545b8ae49dd9f9f974608f4719d536971d93595b278597d63267930ee3e3d6b70d48fbf204ba82400b830347e33e0dd29b9734a1ccb852e3b445702264deea6b620285c41468a603e09f0c4cd6cabc7dd32106ecc25e3700822200bdc99dc7f3118b2973351ba3c20f1052c10180af264fa9547f111508bafc1974b85d1317a0cbea61ebd2e17548db72f832a1f18140f5e5ebc124f3820bd081b838098c89a13d98240281031e0cc6c2cf532674f0488ea640219abe49e580024b241006a603709f0c1735f2ef1e145853bbb3b8e85d11e2392974ce11fdc51cbb97d3d147353a7c515f050583baba1be9747ee115887f7f0677a77877a2dc27d558bcae2e77d0daefa1d573023e36ac74ef97bbe0b64fc401b3a881b1b850098b0aa13d99e9f96e391c4e814f52c749a952d34e6751b68661b8f470621b120d427f7e1bbd99a1e9f2923ec6dd4fa4c82744a112c7f0b462011084f389841894907c13d15fd68c0aefc439a1e4d1922be0d1222bc1a20328b468d18e8e0c8383bdd946e4bb3277b8459c8c231b99aa73f0504ea4d18a9675d8886a4e3b22bdfcd109d488755f848720eabfb79fc907f45a7d3ecfe9e9f5bf862480329c9ff43c4222f5f08394d4a87613d02a1d46524a461ac238d80b4cc29148321c43558c25042d1fe1e7e3f9ad271665d693e7fe660292613e249bb939093e9a79fadabd3947c9e3fe5f1312f27a210f7562ea0024cd0cde07d3355c3025999f366ef3483c73423064859bab9ad178d373600915985a8c30fcbcaf1ab31cd092676614d25999a8f68b697352f1c1c47795c2bf01d2babb2e20748095f75c818d70b22d855f35d1af2acb68bf5562b0d977e2c92f5079ae0d99d58a0e55b2c391e3d744be049cd110de13ccf93f20e9cebf52e9f3e7273868ce53eaa4fb20aa092a93e20113d95b9aef68ec5444d699eca66d75e54f7bd479c5c0ae4ffc28be13fd7d3ce44c69ff64ff40b127f87078c08151ca7fd76d0c6ede253f49f91cae8231600ecc5dfe4efe3c43bb2bcfc4efe67e879f91dfc95c7e3d0e7f8e0f1d12fbf31ff5f1b3e26f4f42e11bb3020f246e10ba6d11bff7ccabb7c473945f542ec7fdf7c5f5fd5f10a31a1c17c27aafe1cfa24f265c53e8c793129fa3180a007f47be138df7e091793abc1aded901f1c20a8f8aad8f0500b9abcca62f7255fb301c3f8f8d4e581e0fc9aae5ce13e239ad4781a480f04137ad980c7aae7052abab38519ea1662aae880f480f7c35448909109fc9e7c207db26fdc306778ddb1f4c00ce7cbe46ac99fdc6fa717373f9c86a2cbb3cbf0cf82ce807fac937c051b207b371ecf3d32cf57c347030e06b3d137d26fbe408d7f083c30386a000541e1878e4ab2a114141420a0177c3109625040d067c3a111a4924120a0e1122b221017aca084031d74f6fbc83c8eddc933d241bdfc0824b0563cfd71b3c92158bf780be8ddb9b1a205f05e746d92d1cede9a8c1bdd88684aeb213f4becd6c5418f3ef48842dd253d09abb82251e4047bd670243ab67923f8a7c2505ebc09d15c924110af43a1e8afbeadb8ed6a0cd6a3e1675a85b674ee569818346bd2385d350b6be38728490701a9610c27878e3d8d0081748d1cce1701c444e277881852310b890088215ac4228613843b14e2445ef9b4a4cd87024ce006e58ffd021f841f13e5f) (d 120 (wd2 0xfe6b2b8afce575b2a4be15f29a48539692212052965f2360304acce7e5e0499e5a9c043f38f0e2f9fc3c7ad910dc120e6ee40345023811f80a15ac0de223889a693b923820a395ddf110df8f7d1fc8b042b25888900312483054cec0b748624a4b785a6de04ae52091741e04471af7d2f25c8fdbaaaf6ebc4174239a012802232789038446ce92791ca3616438d8fd2ea5c1d51cf56f1b28388b461c87190a2449018c556a410c4510d8ea01949595050ca0c8ea08843435e2f9ebbfcf0c177a9e538f2e9748ae634a5fae2b86a592de6a444859df21d1a723bc93d3c281ad5b80223a198578ef32f436b8e69caf590b8cf925f3d25f78c246200248f092ec0242b4419c85122c00ce463215ff19fa0c4bc2dd4123247d928c94e9e8e81e0464236f2380c865d8bfc7ea9fbf213a053d4273a44225ac64f52388899fcc9f7c3131e3c603d3e8e3fa788a0b0609cec7e4214329dd55465750a7907d2ea6df279944582a3414360ccde2a319c9e05be2d1873f37d3d79fd7245bc2fc66ac593ecd5974fd8e0da3d2de6fb6361e5edf0e8bf87811c0c614506a1004843a0c23903613120c4a402c6a40422a06a00306e0618070454636e5e25f0a442c2289776b11f61fd0bc484bf047c15ac2239fd0e015c8966085f00f9a3cf808e433b41482ba0845bca3f86fadc7e41c8c29fd1cd3b42927b66688a39fa46702de1b11e68154fe37351e5b16c0a3a246be2088472df05a2cf06120214d097c79396cc7a43f9ad80acfa0204d8583e13cdbe1e4817b3bde12197a1c1ffb2c93f01e005e84e7d057ba36e86d934304889517a538424c8a584e09eaee7386be79cedb4832e6417c707d0983cbdabb00e459718dcabb50e0b693f17d1c981260fa34435c8e601c891be03916dcc384e1801c30719c7301d0af9c99c24787cdc0eacdcf8bb7605c8230ebd91e4b03ab192c4f3aa05783e68fc46088c339d54512687201db024b60720bda23fcd4b872cd4c8e013c77dcff1f3513c8ee8772134814ce3b848a49f727952412012c944a0dba3be31ee6132ab7c492ae27) (d 18 (d 135 (d 87 (s 4 16 28 0xe70e13c916e060c4c182ad42ad411bf453d32b770e514d0226442b73306116e753d153d1004a7380b7a76e909a827cb81bc004e304eb0041) (uKP 0x45777672396830437255a6829a09474d734f63208a1a523a1326361831feb8eb8c215d1588874707ec1b5a5568f0687671)) (jU 9675415 0x41fca7cc502fe72b8531ab605cdb9b043581dcdc44a43153f6e253dd8b262c57f8de052352d)) (d 118 zVm (d 129 (jU 11772568 0x107707ff4ffe6b8603fe7fc6746c1c73a2fcc84e16576424e6277e07c2fc2b8e2b8e1ac4b873fcf654f3bf1) (d 127 (d 131 (jU 14981786 0x18ffb8abfa7e578b9e3c13e431fc13c463f906a0a4ce31fc89c2ba4f9993c528173469805cd91488a4166ba383f1157c0aeea4adf) (wd2 0xf09bfc4ff5c8bd98f89f34f30d42977270c34f544f1f53f2913819950e045f663f137e187a24b8fea48fa4a46fcc88b8a5c1cba6a3a15cf6def50bee76579bf085e5bdcc2c89c0272acf27736f7dbdea6e2852ad9dda485f87738331672af81dc4ee737ed3ab0b27479f85f3f1a547941e1b41c18e0086c49822c080421d0d81624088221c08a0b0451206279cb9887ea1dac3214f3717fb8f10dd1e131223a65f071cce36424488ea913f1c5321c40427b489ec84641c5227a244f88279223b5b7438be8531213e053184c08f7824be8847741d449790e51a2123427bdb9faaf53f4cf8c266475571cf4c33017aaf426a7f7dcf7ccb13f3cc06d2753f8e73e370378b70265e475574671577de753f8c0ed277c28048807209ee07a24a3f1f9feab933e4a17c4bfa9a2de0a24bf23ed711c5773f9a847fc9f33bd5e252be9f8a3e6f03cbf1fc9453c1e45a4feaa543b8283ee7191f47302120a7ff109163a253fce150472625d1ca7fab04f1c3e91550a626a7feb85b158268a7fe29364a7fda3288c8d07d1298e03e8c27153ffbc42017672512405b599e21cb34444b04f881d9b1127d1d5c49bc8fcad182955e4f5f056f250f03db085e4aa4d73e1c8d2820494e07813d4e1055e9e11881fb0949d173b4f8834a1d283bc527f0fcccc020ad3239a6a65ccc11ca49dc3c11e84514efbf9dccfadb4eeadd1b85f0e0d41c600c02f8db137c8f13636783eede835c02106452a2284f3ccf1e3c9ea0e2ce1757897d445b67791da888b1afb97b1dab1ffa78a39b032f67b9911537af9c21f0adebcf9c88569ab327880b4020b935809fe380853a15fc15ff380ab0a210d0b893fc0b8cf9809f80800b15fe8afc8620d0e8d613e5ae18c39c7572e5e0568c5a9249728360c924cdcdeb31973456d5e39fa915c74735adec618eab913533aa6f979fec94dec5bea9ba0b4b611662e45a5d2d476845ca38f16f20d169ec4ed70d929b6bfd1d8b22787f2eee3e26efeab2679e0bc4beaeb71c24be47b588cfe8c1ffc9e677571e2bd36e51e6e071538f8fc58af839158fbb9c79d63a66d897a8e2d0c539fa36841f527b93162744d347ed0f9466812e3d7f048867bc6466fe8f1370a73f1b13a91bfe25c11cc8d9844ea576fe534110df376f60cc2e2ede8edf1df93a9b2e8cde54c8dfd0d81bf83ef40cee2eb4e23825f7b761530a65b403281a02983b28395324c3bb20690702619db2f8a611d9bb00c916b3288f929a0d13e8a611df2fb8b495cf38f9e4767381e0e25eaeb6308ff23b5113f441ff9399d851b1c5743f28e6c0cbc7c515f0644b49e32fe9e4dc1dbe3650d44704e64d9497cda090de46cbe7fd3fe90368e476cb2f26c8df9ec06d3e7fe9a322a247570fc7b241cbe441af9754491c074e47a04980167d3a32660ffd688688fdc4760a4b49ee7ccc5670264aef1ac04a6d3775b43898a51fe04427026409e6433559ad7d20b1084fde889a8deb4e6fe7c6c88124d2afc6b005ec6ef0ce63c5d0fda80099a49a03f3426b670bee0e4ff6c44945ec39f75f88cfcb27ba4480d0bbc233346490bb89deb38c2446011e2a9133a7b67e551a724069c5645939775d0c228f181846914fac9f4b432382276b0c8bce0ef07191d1c25c938994380e13e5127154bf1cb312f6a5ed26d454bd14be23324e34d448f45892f82c425c147829f493beaa29e42cc68807209ef675d4aa5ab19064640cc521d4b8354a9d52e7dd498641a25ab5e52e3a4e9750622c36c88f4a44c667c52e3af1f080129f18027b81e8927fc5e77a260892be461fc5f2ba4e17238f1fec711454b3799ef25c5012cd6e232fe6480e27f93c0b2bc6f4ba68d991750f9d9b0a87e0523cf16785565def92c78c4e5e6f42a82a93dc44e5ebd0f1c8cc71eddef5e845f1e8e5f8d364e5f5d51b5e88c4e3e08c78c5defbc940fbe4f2628546ae47942efa205c59c8f8848453d109ece9e611f24d701f851996390a7590411a990e027bba1d10890bc13abd53a12c70beb7be29c112aa80b73dcf24cb1a3418d717e009627c3d5028914e08c13d71d08270f44b32427ae1c383669c38d12e2046ff9c1048a543109f299fb62143ebd7d7af92ccfaea6d6a6d65324df347644c347a6e89eff7345be69fcd37d7e259b36d1d22214f69329cd53bebc8624d4c8d613d81b17609a2c11862414102288311896325af220a6341b6198968196243266243760d9c4641fdcc82f113bd8cc55f23a2eec3b4230d163343dd7e04611c6e224449d32af89183fa0fe33057cbf468cc9e8c941640e8a4600e8a74a55f2fd16e39a07549f178be37aa24af0910b9afe9c9182e4e3d39a6228923795e31bc97359c5c7e7923cce33816578de8f8d6064583fe2667bb3eddd3c060814e4f06eccdd6409bc4c21b808179f02880c49ca8474ef9c0cdaa376684c140bc098302a380c4031fa72b48e921aa34363904f1ef77f1af7f4b82c9fe48a4fececf045497cbfa33fa487ff2799dd17c9169fdac39e57e8e3071f1f8c90f749b9168fbb9df9d28654fd9f3f531986314fd7d07d52ee4c589d1ac973f3ed0315e8971e97a93488a7bc284d3f1ae47d9d38f206885235d89e2035986ad52d4d76458cf0fa80d029ede2c2c53d722c9d576d678d76a789a9c70269c8fa54f8beab014bfd921798852011a9da21ca34444504f190cdfc8f11dbc29cf7ff61b1ea0a5c08e6236e30cf6c8edfc53408837cc76fafc1791dbd76c40c9df1ea2a5cdbff033792996fc69ff01b11dbfbefc37e217553886a4d1190e13dec339e52fb0989dafcfa83c5ace7254b0f0c17f4d671213cfe721e5281690c22132bd52b09a670b3873905722506d41ea5656be5cb5310f36a309a3be43e18a25404084f1cefce8fdbf3c4fb7f23f97d07d1ab33c999d084b9ea7d9f0c57a22bc71e2d0f5269110f3fe787c7ee66fafa9e3706cbe79f0476d4bb47d82623c1b16cc9f8c3a3c4e3078ee6d9fcbbbb089877ca63f0bdf3c1203b5b2f7c5ecd7a64b38e038ddcbc02f7cf5e88248c7f8e3171a7c148bdf8a63c2f7d10071c124093f31fe8c7e435268686e09e5f)) (d 15 (d 87 (s 4 15 25 0x4b060a147810b4025830f040610241a088410064081e220831e12120424088c716e6501c8c19f8801e203c007e88c1) (uFG 0x5478a347fe5c12f6ad82c42a2e723529325f16445a4c4b475cfe91a45e3aead8bd7f1fcd4b8eb92edeb19)) (s 4 14 25 0x10019a1988922010836200c40310c38206904ee20041ca221c4e113c5a6540518851c1a22822090111e6da61)))))))))) (d 111 (wd2 0x575ccdbd9e05a4111c2f2c9c262d1cd2bd9ce5858c1090083eb9dd65278d0dfdc8280d0f08c13d7512043a8ecd64e5330ae0e0429e9e3b39876a8112113fab238f85890ad6bbb1c40e193e1ecfacbcbbd7e6ea3f754f168de2d03f2f4f8d250b1a8f1bb8f58ac2153593041129d100278ee271fbf02ab4987c2ad92efe2723367d723fa013728df8f270f4f0f2a0340aad5db1e7d020186fcf838094f0b213d3905bf599beb9c48f9eeb4286437a0d5de5e4ec313f96a4102686c3609eaf4fc4fb7cfe0344e55d3fe4f64e5310383f577527e95db703643ec5cff2ca794f08280c9fc7bad3e210035382c84f7b3e0716c9c892fce984633545f2934e7d1accd4c64496680fb525017124723c44f3ab6e3d6b2811e4c041884a845709f0f3a89d11d4ddd7362156287ca3ab747b243ca256bbb4521f1b1d47d58cbe5f1fd46550cd1475de362629927dc84fe666faef123e7bad0a190de021abbcbc9d94c4fe5d90409a1c0dc27acf3dfcbbf4ec92275f1ea2491678c32f66b0c309fc32bb5755ed99872cdeab08dd324467e3eccb9d935db3a1a070761fd55aa0e8d0b3dce7e49e7c68ae252f3444fc66f22d2789f8932da709211a27a7d1a3bc08e1163dc8b644658e2cfcf81e503a3cc264c6997d229548b4f24ad9f32574a1b2d3d1f309859a362fc4cce914431a7a790d44361f35a648b8afc113ecfa9e553a3a78279083278fc91fe429049d52198727e4d2bb5ee61caae05e3bd38a04f33938ac990e53ef4af52b8aa7918cebbdfcfde2cfb7bcb71f65ec519bfe1993727fb15e3ed933b4ccd8b3720040040cb3166476e78f87bd3cf1334f1a635b788c0adcf02f30212803c198de43c03cef1de1bc1cc3848798510a05fe071e23cfa443d55e21) (d 119 (wd2 0x1108939010ba6f13387759f94cb6db2c94c9940740dd03d4be49d3cca2284375027edf533af6115632903c53a1b9f13861b7b25690901a9d19027c3c46872c9f89b61d91a1d84aaab210965734311c16f2209e2a1c6b804210280bf5d93e1194c82ba24ea0a2290b27fd74fe57378b46bf9a7a6867fc2c5cbca1af02eb6dadaf0caa964d9dbc0b4949cfcb4f713087d9514fb4898d5c7c1ad1a7dcda593a2c7069e6c44b466bc8d874a3480bb9082710fb5fb1a809b0b520f12c772d621c2d2d3da5a8a8a428e08746509e3400a84790e204a507081a10e7a22d12840238270aae022529a846a1094480007e220087c97033c860c004403409d0825487c43f2200836aef1ef14f0ee4ebb1e6f1af6c35c4597a5a5372bd85dab12eb3a24eb1320b72530a4a3a2cf35d39ed458f89594e41a7171a797abdff879b5cc3e0c8972bf03fc18644884ce5c8d04723fd472442fcc659ae108c23c93e6c99a60f2436084f5c97278be9fe96b0397408530f13e5b58fa51d5098b48832a9d4313ea0f2c7ba14d302823c348e9363dfa51d2a7a29060129d13c279de1dda7b38ad9d61d236ed7d61148e145b8dd856a8206799f6ad1cae0abeedf9304490798380d4d0a013e77c3a774f41f0cb839133619d1bb1824eebe7748654708133890d85183f216ccbb3a0cbc12fa7769dce545568ee4570f9e1cf9c5ff275b8fe16b811651fc1138f998c7a31947e275916a971c146445c603051d6e80f9dbfe96bb116cc582d605f82fe1c0c146ae7cdb01a6008580d5110213d74fef0e52542bc33c4088f1941a11402310f4a04101e40440a23d4259432c6134a40501099f8903d5e3e5efea9f55ab00843470a890f1c870379196152e100b11becedf0a91c1c8ee1c32d011ec563a99bf46f2125343e2f04fd17efa72e90f4c03f03e02e22f383061c0663a00644ece85f78b1e3335191071021b11027fa3dfdfba7b9b999ff9b88fe391c0bc8be01980bc404918d9b1043abb2fe17f1a4b3998e8c4896cdc7f0e9e9e8ecbc395839994bb4f57b04722b64ea66dd12cce8f4102f4e473672ff897933a9a44b65e9d0e9a3fe76250b1de24f87e039a6068a657c4274fca468e2a1a210822c026251c6579cef3fa662a88229b270f3a97414574945c1a3a2a42023a8a09022c420a9a02410848c7c7cb7a70e728fe2f8be9663eb8e9462f8de739f8438cac2d62f289f869ea79f7761ef1eee4fa77594f3e4f3b8ee7ddc78fa761e4e00aa29ad0d9de8c9d4f1e6ebc1053d78a811c1009e0f83f81da13c02d20719900609e43c0ad02d23c12d68609283216418c89d05a51e1e158c88c99e23212d08aec3c10fe5236071f253440f01b032e882261f2cc92175828136242821ac14332e5c3c7268cda40a280a11c90c3116010a11698383975f60dde55cdc60cdac4f44d50449b91964d42684194d5d840cc66555c14a1ad964c240365f162122664ae42a2100453a2f84f9fd1fef3f57d3d2f64f8bca70bcd7263d9beaf3825e495b38fdf074cbec206837a12e09f579bef12b9757dba74411717f8c7c7cd49f809748e07e214a1de08928e330fe2ee606354411dcee9c240e887abddf8e45d093b4f25dbde4d2fa7bca5353c26953be6fd4acd5387ed088e085de1b06cb74dc9b1f441a4e4a550c67f899f46e0912c12f4e093368d8f725a93a24c28e48987c09fb9eefba17ce2861da1bf1f285aba182daf40fc3062488a305c38a2a13f5cecd017951b76080e334422884f1f492d192c46e118610dc694352901c2b68437119294a061a847419086410410dc182012c10dc90a0dc28b411b80dc01d8c47b4b24dc11b577b0f1d207850b7dd9f6881081830a06a0272b9f60893fa0408acf0040cac0627280c04f3573cd93f1e745a0aab9c5c621331161883146988858c116e584449623401c47cac82c5190b6104346040405be41) (wd2 0x1120a2b9fcf0b9b392758f590b4ac7ca237252868adc45e94b945ab58f7c391c5040929c0f027bf3463477a5727b7784086893b999050a736989dc22d24664776f2894faa3077a4f9fbbd94f7c4a7be2fe93d7b9926540d506f9b90198dd0de359d26d0d234caf36f0f239f20c135322004f3fa74fefc34e65cf75e83275e744a1833ed99f4eb865d8e8cfc85e00ad0934261944510a4217b651cf33e0f07ca1f3c033868d091a1ebb91fc4e4ff9e3e078a98aedf64624c744a3d1220744a53ad034f98662797e13254d98ed35248c43be263cf0f090fa5fee74bc64f39a060188e998161b90a53018718468d84dec7f3381e0386e860b61708e818420a08745309e6fce7ee7a6f19be7ba4711e01d1f82f093e8c15605e71c259c30ce053d99f31c1781b0fe8bc4184311e81c2126043c2f04f5d2a048ea6b08fefae7cf37922ece45fa9a32c117a4793a3ec46447d67038a1f91fc45db23e917a3139b5fe789f08fc23e3391c3c8f853e310e8d0f1df4767b020826162b148ae1709de48c00c200c225439050085603a1cd0358108de4022b103f77e29e95de5c5eff2487c606ef3e2f4ae6fae883387c20969a287e076248f0fcc7b7de90705e3288f20971fa6103244a2e84f36fefdc45efcc4849ec4efc4489c08e87eac8de1445efc0b434cbecd8be48c9f97e6c45e0bead00f4b51d1fc420868885e09e35f5f3277cafd58f907b5e7b5eda22445f883d9ddda41d449aefc07eb41931caaec892f0af6daf7b35db582bccc7c0bd50cfa85c634bb744fa7bf8fcc7bc36572d4781647a7e1049f00fe3f71c8f25c2f75eafe9f7e3d3b8e7146755e100ce8c2326eb3427c100e8cf9bbc4794ec5f872e9ed722b8dbc7f68bbc59daae2f063c9564ab3f74bb04cf2664ab0b392157687745d1b00e274e10bbd5e6c7b34c9960bb0efc3f647b04644feba553f99e9f4f8f6dddbb5da04a2114dfe8eff121222ccdacd3c51145e3f533687be45916fc3fa1e93c4c73ea604441c0f074248aefe3358a79285450dd9b593f8247a70a8ce822b4b5fa92bd586c8fb6c2254572909821dbad04c72efa1caebc5d5f9ae19504cd1f54513f63d5af2e4cd7475d91ff2e8d4eb90e11f8bc4a398a3aa9f26cde0a7c66cd61fa888ab6a2eb2524e6a6a92f09e0a8fa3afaa3a888ae3fb3fc61e97b37b0c1d29d8f63c1e103718fce134ec42d1ba622283373a9d93af17b1c7a112ca063d170389a1c713b875c571f02424e4a806e09f0f8d7ef08aab40639869a21a30a595d2d905ad365d456f85ae1e567d3e279fb727ef345ec8ba39b0364dc8abd3e4143c293379b1361640d1d145ff913b7e08419894f87da0d53a81b3175bfafa71f7569ae36dcf6a0a80a8958a687a90f82084715bb4a84a85e0e69217663ce981980b850787cd0213ab08b0ddefb7b493f0327030954591e4e120e16286037818a43464f805094388093c3b6dedf7d56382c2e4305856aaee1854a1518f21a32345b5e9a558744229e1c3671ca4ff11369f89c10b24fa27c27e08335c705ca793e1d12493f53fa015f7324595e381e127342dabe13266580ce57874ff91191afd241)))) (d 114 (wd2 0x349a87f09ae08c9122b81f00e01339111394120be8d8b22244b1326cac0a7621d4a7573f1d5bba384103b9f44e074002099d0389514a81182408240041d5746f6fc1ca8a584109ff874dc624192267e3c80987a08be2b1c8ea31b4e6ac29c721849f3bce2103b7c5c0760108f88e76390ad4a8433911c85004bfc7edf0d64bb71c4f607021a7479bc7736eb438d27341eb02d1195f4950491d3a6de8caf0376dc508c5182914ddbb1a1da86d5b9f41c8b0bc5b445e8fe3c8d1ebde3d33481674e3c83af4216a0754584afe414e89473507304d19d6129fc169ede461611584115157bb7a4674ed3a6d57f3ef233de84fe83ac8f893f9f8a483350dfb7b5dc7d2947e0df0df1b96e2a1079e1c5e47979dcb71bd3f78d67a906219fe54badf73f9f6bdd445290e08466cfbf24f81f0002239c1e12a16162269f149780204c8f42f29fbe010f0900640e080662205e27e0758440849116e3fc0a090e3f87e233f4e0e20e1f837c3ade1e48456f684d8ea792f45e07c56f40709a960f8278903cba11be3d023b529a922496f574e54618c46d8e9d01f9d15a1c0143ab4111a368e8d88c4250e9d02a057e04a1915e3bf3fcc1c21b4baae6300415dab7d2b7c98e480723111d67273d20367d0d571fcae757ab7097974786c1cf160c2e347d0d57255cdf5788d71bee8b1f3f24ec058fb22055e488a543852157221b89c921e39c46c00ab815db612cdd3c2896384a9c4e49491f8f1a157449e4638ceaf11f3e497011f6411a2412e6f18aa2613617b249f8bcc0334252d3e848e1d05ec92dec8242c71c3c4124704e43b901388e1218af12025715c34d8440ae2f89f3f2db8373aa2744fb1d26a54b4d3852fa8ab4330db937ba4755b86f15e1ddf843674f6655f30151100e9245153e25c0162d611bd29357d486a6b73327d3ecc44589f8ab9488f0d1b324da5461e6c9926ec40f92fa0dd0c4cb434e4ca9c218c473aa3df2238606160215625428d1a70a32c1a5eda056f4350f4fbf061a2960f027ce5763afbbe27ef6698261d8063d9086db476d84f925746462f961d8fc41101619d7b324d4f065b89f0fefc7a36e0dcea89d0295f49854b4bf28a226846266e4dcaf7a1649e7e55043c6def05f6ff931d78279fe8480f37825c317de70158a1b0a1ddcad9ffc343809890da1727a7d3ebf912dcb82316de158f32f4f829a78544287a1431c0584c865685420431337cca3721a41838105d5e021921a8551e50a58547c1a18b26f3c5397847182804a847509f04522fb7707eccdd9c1bc76048eeea8415a89bec1856a1112f072f5b0b23313fbf564b48870dfa1ebcbeb09d2bab05163067010f5d0be6d7f5cb8b841468a4c3209e3a7d9db791d3798d7383734dc206052202bb73803d068b2f27a025244ee6e74805014df739d461d34a6dba92a0722e42f3ba3f7965bbc743b00ec884f76bf644125746ee418045d8779dd3ecabfb90f213c12041e122e9d0efe841d0fcfa813d922bf92a189268a13ec23820121733d9338823a1211c12044283e6c30e0aff27c951a48f6127892714726314bc88afa5724e727cdb0a8a82546527d1289a2f0092224ca05248f77f6c87cb31508a8ca0509665f45e21ab343c3e84f41a187fb48e99a5834c2c1a090ad24615f43b4d598f99d2a74e0c257d2d14a56652c568f99d39c551420bc3848ba6bd32c2efe8fc5830678d7147a51ed50e9daabab28eea0c228615196a8fa6b8f1850451a62ab286624a18f8c3871968b6e31191e393c3d343d11b8fdfffc0fe149f9f54c4fff2ffe77884f0974aaac6e2b7ff33c26d7c769221e2f1b881fd3fff9c7fc9ff93afb4b6a5f76973b4b1a1e8ebe4f8dc260fe81fdf873091012213c9bf935fc38e7797865fc798ddc3e21e65e597280f26f1f71cad973379b9c74ea571771c93018c4cbf867d165c74e3ee9f9a0e7de14fe3dc7136312c3144a7c7e09e245d1bf93d0f2fdc744be497829e8a7932543c922b92f0dc7795314e2649d092f264a5fc9a646e125de4737e1b8bdf1851d199258048ce46c8db03f97c58b0d0979f4be96ac6958caf92de9682ff2a15892c596c73e3f23f69fe7f565f028ed01ca258a3212d8e7ca7cde9fe46280e9f907c3b646fce3c11e630ec371ec5743caf18264d8ba2a0cdc46137cfc8f66a1ebefae59314c42e9b99de0711c0f23b6a313ff1fc295fcaed2aeb22a2a1a19d2e5751793e6f25215e5c7e2a151254a55d657d03aea1115fbaea7efe9f8c7dc0f18f38cd3895272cc12be32b23fee64d2079044f0c54442880e0cf27ace917119d7a2f4537ded6117bfcfe1df7539305dc5d9cf0ee05c9d8c72bbb2c684c9df6f8e2187ba4014e10c53f4f63ddaf5eefd14df7967eff670a4f7dfe50c4a4e25614932c89e4953cdb4af4924af3f869beda20a152796216d825b959acace57d1643fcebe93e8c8f9c49d8e522d1400c00e51) (wd2 0x43f95c9f8f9aa7b990104736994c92336093c468a582a01088cf33a2dd42a04521dd5774087e54e54e5539081e64a8bcaea9a2a57d934fbc89031d9e178ded0fd54dae76e788a0f8890f3dec4ebda43d1ea744c3cb8c2cae3b529d48b023bfadda8bfa090549d0cc290917e122100243390cd0c054d2e3163fb70792a415307b8c8491f218c0443b54735bd90df293cd63e38dee0dd8d6d1211e0574436a0561c46b599b84e369edc41298467e10ac78527317f221b2c1b25630d5b0c658dc8fc21b803a191dc9baa15ce81bf27c9f29f1a014b9a3a89cbae215621b69e525031b505c6eccf53da9b8a5d455110e27a89f5728ff40e840f981d4194d9ccc67482db41dd00c34493a8f7192b89a5000ae22710ece3b3b1a7e544f7038144e5470884f194bc0054788e353cfdf6750fc4d7c9af94d7d0f50b93f2c95934d79f2c3a413f4a4f61ec9e5c89420990cca3cc082e20b8d0e935f3fb9a6bc3f60a1850e0a2bb74c9075a8eab895c0e7d3d9b62bfe9f87371acc78bfa49406089234c7cf8e91648d8a22e1d2443e0d88c4c7d6092149330c663dfd40da4a533feb13180f906651e719ebd574900d32511a100fa9404858a44088a657e62081452c1984f62f1ac1924b8c46131b08da60113258ad7c120102610ae6fbf1a4baff066cd73c69beb51a1d11b287f2cfc23cd3240034fb52218d3f7b3fa14ac8235bff3e79a3e5018fcfcb03cccf081ded796e99a3c5fbcef1dc9058fc9fe075fcd3f8f1dcf5dc44ba6edc877d15d8d4ef0972968ec855b87238d8164d308fea3f6928bf2f2e570aa9ea4d2508826fc481ebf46af9f6b20d182f0a5e4a5c4794789e93d97e1e392f232f28ed726d63fb916a032f17aad491de94bf1789ab83d4b936b27810c23997abd11c697ae963e7e4a5bf157caaf044888a527aafc148ab9102b1e71392478e7122ae0aeabdd7557f05158e12a713925247e78d157493c8cd49cf49dcfd495b11b28d05916259b0abf8c0865788a3aa46750fe3258bf6b51bc18a7416919d46f5904f90f2743a05146044214820951f523875095ba5c901713850caf240adc7362204545ffa753b97cd44ed3c6c9c5c9d4574aec4222a7f89db989ff558433a1e2fa7b91fc2cdcd7a34027b716a9cd8279cc06f71479c5795e156c4c6d3f6b221fb6f56291a878f5231f59369344dea83a53d591eb2753df2b213d078335be3d9000e3eb936c9b137d689e9a7b5c8fae4ed3df9ae42d9ff028243b73bd3718e76fdb036138660994a13e3f48d04693e35be49eadcab8a52905469fcb244459ee7379fbb0b1b2809288c741ce91809015a4cfa52d1ce165782833f7494b20a035362104f1bc655e1dfa88ede873e2f33d3f25f27229e37b771d8bf0ba778ff3f8a1e7d0e66143c7cdf376ef13727976087af401ff7212ce30fd8f13c0f63bfe08939d0eefc21b3a7b32af980a8880751153e25c0162d249892f357d486a6b73327d3ecc44337f89f67e0cfabed97df155334174473037a657cd08f3e240074fb55c86a8fd8fc7ce64fa382474d932247124d0562ce0a4e958a1913f18f863aa5053b9669d2b044479ea4a0e4b05324910a23440c202ab20c05428349a17c215cdf524fc3a7b3a99a3c451d119091e25f0b456184b0ac743a9c51e569848388d4a87a13c4bc3a7dd94cd1e228e88c848f12f85a2b0c25856391f34d4e28f2b4c241c46a604109f127f292c93e576754e27f1530958a85dc83a173e49146a0f204fc9351273c9e5c4b93d68207153bc860054053f7c558efe09642282160819b82034813a1fe28820424a1e0c82484e109c0a2a07900f06500646043c0a2365148294d71f3a7b1f674af17bcbde57ba256924e0c63e5ee46385b24aea3970fc0dc07292248680c7e5ef263d903263c12b0c76dce418a678c76f8e3b9dcbba0a0878f3b38c3646089cdd3c42085184623910446ef768625887d6e120380d4d89e13e04fe563587fede57da3f25093f83fe09fafe47d2fa3f5be5bc9f8b32fcf4be32849f9de4508e73ea3f441c27fafbe7bc45898f042b29cdf39c691709822d1243a2e8a385a16221be545c5701c0037bbef259856af04074119cfa5cf82e38a98fb7a98fb897f217625dbf14c70bb79298c8bfa873e2bddbcaef24531655d17e3f243b50a63a05d894eaba17569774c430a10b8aba43a98f81daa07b4d4e10e13c9f67b02769f13c2782744e8c9f0b43004ea5ad8d2cc8cca982a1dd4f2405215e5a1fce444865e0e31f1f342799a8104579924705360a18e08922f2000844c4f2c773031aa27cc6b4103111ef878498fc7ce84f99d41410af39263894e201006011870524cae21045627cb1ee7031d5280180400fcc34996022a4bf31f8f9d09f33a828215e724c7129c40200c0230e0a4996042088c4f963dce063aa500300ae61a4cb011497fb1f8f9d09f33a828215e724c7129d00631e0a4995e42086c4f963dce063aa50060000631d2658889d2deffbfd79dbf933c2b8267a3e8be574cea2fc41ed3f9f82a2f8ea8ef8c51513344f41f2ae6afd41adea4e2845695e5d))) (d 113 (wd2 0x1026939174273bae18fb36dc62df837c2286953a692b9be510b0be81cc6e52208b22c35e8baa064509bc28f5e09b022a4b7825540be775b70833c11c499e3838c112607cb8025f2bb8c51243f8bf57441a17d12c096096a2a82dbe61552ecad813dc202ef8c961e2025d509c45cfe97ed94eb438d0a90cb3a3172978ff424c93fa5c08a29728b9d6c49cac35427aaae97a12175e866c9c22f1870a096a84c5f3fa5f6d56b4306869f23826f95cd0af4877a97cccb9ca095092d427555abc1155fd282543c6f288ae91e59f3bbc3820766deda0ce683301a0af0023d06e93e57661341166881ea39c83b69a5398b8fc9c0afe25aa07b51f80e872f518abfbd9c0baded1be2dc1ba4ac965736b13c89b9ae53a3098b3e4736a984f0a1c9c10e6bbc115052ac7247f36bc3b6d4d29dac1b51dd0ce724bc4f244ed99a9edb5336bd90f34da531ae56e6280bb61db8fe9a55f59d411eacda47942a1aa35363984f44e0ecaad35cf31c558158798c988c78bb31133563ae188127f75c8ec64a44aac4c7b32e1959ffc1142b7a6dd8d975ab327a37780c72641dabab60e586a14921d89d9720c71f9cb0ae962b88c95f1f4cb8acdbd80c7a1122d39e3aab169e382495588ca3d1bbe87b0d4d0fe13e1c9faf8113ca2da79c70c689d01c0b33c8ec649c0493b524bf0302e5d01b06e42c85e868ee04cbb81111fbe100353a2e04f36fd931fda213a2b61ab69a48290149d293946a6a46744752036c534549186b419a7ea45042683d19938a37538152e436c990e9da286811bab38d6ad0d3da3b82af58ce71a151a6b2be82cc47a8482e3479accc38182647fac9a1d4e693a87279eca48a557ebdfcadd7daf0af41e0bababa83898d1d05278b92b26e4854d99bd3355d10007af2b64242006a604e09e1b) (d 7 (d 114 (wd2 0x1a4fc1d5bba386ee7d1381d000846740e27452a0408542410240041d5746f1857f0f6f7ab88f0eadf3684c88a6af2b2c0cc5699b27d32649aa34795d9afcf26436bcf6bd9a90e39fbe3a3cfe331e5be74236f91939e732e35357e33568cf33cc15b5e6fccdd8931d332cd33f0cfc649ab788ba6dcf66fd99f192efc1974ae840209f7c8de8614f0f1d5d138f2e91bc84992711b7b3692347a29b991ec249c1d3e2225a68f448baea4e46f25df1dfa7bf35aa4dc6d0a654d14297e64de4d7284c1b229210bc77e0eef3cab4fc9f8bf36e8e42c1b15a134dfbfbf2957065b9e57a8bcf94906a0c1100348242d95e2b05650520a3dba785bb536a82c85b5748b55c15a03cfb5210035342a04f7ec7d2867f9ffc4d679a73f00279d5c3ed1471e8f3c5993e465054e9c2235caebf069a33f424e003d45f152e39f1fd5ea619e182713272d656c53541f677058332c3fae2e5caa87b57828776ff1f62af878b78c6c7918303475f094d0752c97c68e320c090aba689b7d918e257925dd44448922dc0b9d3150c781a4753f8d4bba468b6ea404591fc1fe20713073307f13a7bf2e403e565687a4a2202170724f44d53efd51488816be0492832ba090ed4481e5d15f87c1d41c924974907e97558d64d9b4581b41fba4f86aa900e6af23abc5644a606d1342bbe5a88418d8d8ac13ee7e9dd3f3735cf716ea2dca64a8e21023a23ab98cdca366662de19987fcd366a9992e7d1d73c5cc924e6f0ccc46637b344627ce4f463f8f8fdbb027e5d89b439329e2744c794854cd21734a653c2c95f47a793131e0da533484907fcca7912722cda71be873e3dcf329c01094e2835d1362002d0790c82c8721f2100b8fe5b0f2040990e46804122cfbae7d8a76e3c58f36ad1793529d51376af540813d3d95434534465e924c08580201524f6f228120e025382984f1bfa7e7edfe3f251fa3a73a43796f0de14fc9afaa782f7a4b7854274f64a7fca37f1e7e4dbedf4e4e5fa43c84e7b7fdf28dfd0b4129d1b027bdab828b8d4f79481c50d3e965f7d4d4fbd25884d65d3f3f2e8c0f16f1b519d49f71d93595b278597d63267930ede4df76475adc3cb1e08ac8f7f85ecc89582b3be0e3c064f9e2acce02725651fc3c80c67209900215fdc352a6553ebca416511463b9c8f7f817f0cab8732fc38f04f4f67cf332c19eb947f0e6da0de0ca10afec3facda7c5f46da09c848cd4d0aa13c838efe335163f87c22c591a7a0df5f0227773f216391f81f49a0d0f7bfeb0a41c468644609e31) (wd2 0xfa57290112fbe3f67faff07f21742fb983e59ca3da0ff49fbb7b0c84490ce3b47f25d1fdeff230e32c3491210234382a84f12fbff33fd7f83f9595d46674b3947b083fd27e8dbd86600410432311b47f25d1fd8dffe4c34f113b27c4ac3be7ab9d603367ee7e19f4a8a253134ee1ba6db4d3949d4cf535775412c471175e6875613ac6e0d9b4dfc350445bc8ed2a6285f6733fa3762bc5a89d049ea48b34c2a52e995d48f23276479011b04ecd7e1ee3fcf6733f91b478246604e824cce4899a615239825a7a91e464d1d33e122766bf0ff1ba9849f5efc0ccd07d83e107d07478f35ce90798f04ee524ad105c4093c5ce3469d97d229d7309302f038043f05ddccd69c429068746709ea4243d72fe33341f60f841e5931d1c8fb80628f941e48f84ee4d7a2d3171093d756585fc8a79218bc38043f1777cd59117b17baa284ffa7863ffaa9fc7d516658229d544e3f46a86612648ed552425746685228c53393f44fc1136857e2862747f391d4704708c1315148ec48d6124f2b4fa6c5951ad1f48d93e7b10e30fb0f4580524494341506812220d0aa6c562c1507596085737e1c08fd7dfb153012f15f18af894138c9d919becf49e9ea3629f7eb4741b90e0bfa91a9cb4bc27df4ee28e220b3679029f5e622b070abaea7fa49f4e1f497bd118f53f3eba49e44389f028341356b1f8f3e2f867c7d7515e9f3a65793962238ef2c12fd1a374f7488d7936e32ddae3d1f9f93dc830c94f8a213c7f97f4fce684fcb81978afc6b1447bf263e1231e8f46f67b44bf5d17c1395f3cee92ecf0484de6ff4fe7edff1f934e4474f3a61be5be1be14fe4d7d69e0bef4cb7c2a49d3eb9907cd1bfc7b909b7edfa72797e987909e7b7fef9a37fa189253a3984f6fdafcfd7d1c1b8bbc764db2ad3eb1ec5b0599fdb33bb8d253430eabbe29c062a7ef11273febefdab8247caf8d53d794e0c89b1efe4d1f5f4f51b53efd1347c86d85d480817e735f1f7a3c8e35823d5e793ace12388d35329d57253c6cbe475ccc9424d5dc7dc91d11f07ab1adfd5f1fecc6cc7363706362f95f06bf05ce144474de731e48ec1f115d28ce91ee1e39135a47f51d5f955bd39b07c8d2e7e3fd135a47f2366076e091741e77e3d48cb66acc949df6cdec6c7a2f26b44ea3f88b815c2bd723ba3bb8e91522752a95d5d2b9132ff8efe31b8b12f6316259eb3a2f8b0ad1eac43bad08d6ac49a3c78dcfa3e1c8df56efac65f421de7093478f1bc3756399be848094f0d013d5f9f1109a388841a8327243214c9dc0e3518951aa5fb9e0704155748f5ec54b29553e044772f0f8f20baaf8b832a652727acd54ac2036218ad2e721fdc805f434bf5cc40be97391bc0823df73bc6809979c4cb2b1193923d4490e538b4950945ea0f19191bb4e5f10e9a26a5319060129b1282793f4ed845df6aef1d8765a02d40e6dbaa1d1ccc20062399768b97d729c9178d19caf758e13243c5cef1753922c8b47fc7c9eb3afabeeeaaee2e8171a205c107034dd90a48e859ba01c50089244e1d48833ae4945298f289eb1ef5a7d5fb5c45e8fe39)) (d 138 (uIu 0x27f9e6a9e2693009a40a579924bf72794d226108144ad3f66754f8442681) (uBB 0x4ff9cef5de0ef4a7d0c15ceeba8c7a62bc4fa730c0e00ca4fa7744f083663fcc66731)))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r69,r70⟩,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r104,r105⟩,⟨r106,r107⟩⟩,⟨⟨r108,r109⟩,⟨r110,r111⟩⟩⟩,⟨⟨⟨r112,r113⟩,⟨r114,r115⟩⟩,⟨⟨r116,r117⟩,⟨r118,⟨r119,r120⟩⟩⟩⟩⟩,⟨⟨⟨⟨r121,r122⟩,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩,⟨⟨⟨r130,r131⟩,⟨r132,r133⟩⟩,⟨⟨r134,r135⟩,⟨r136,⟨r137,r138⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def whd:=tree85 d (rL8 [qto,qq3,zYL,qe7,qfA,qsl,qtc,qdT,qeJ,qmT] qto).get (rL8 [(uAw),(uKz),(uU8),(uMB),(uER),(uKC),(uEy),(uDF),(uVG),((fun t=>jU (t%268435456) (t >>> 28))),(uPv),(uDG),(ubE),(s 4 12 25),(uVA),(uMq),(uEx),(uIb),(uJ9),(s 3 10 26),(uH2),(s 3 10 22),(uOX),(uB),(uWF),(uIo),(uJ3),(uC3),(uIa),(uJ5),(uDo),(uN5),(uMp),(uDO),(uD1),(uAt),(uBi),(uBI),(uVI),(uG),(uEh),(uDN),(uQh),(uGc),(uSt),(uD7),(s 5 7 13),(uOr),(uC7),(uQZ),(uM5),(uJv),(uJz),(uLB),(uAe),(uEB),(uOT),(uEi),(uHM),(uG8),(uWt),(uRJ),(uLg),(uC9),(s 4 10 22),(uMy),(uID),(uKr),(uBv),(uAV),(uIy),(uCr),(uCY),(uS9),(uMX),(uGL),(uGN),(uRS),(uYb),(uH1),(uDv),(uR),(uHA),(uIj),(uHn),(uE3),(uOg),(uI2),(uCS),(uGy),(uOb),(uAS),(uD6),(uJk),(uDT),(uA9)] (uAw)).get (uAw) 7 4 7
theorem uCni {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43:ℤ}
 (r0:wdV x28 x10)
 (r1:0<=x29)
 (r2:wpb x29 x28 x39)
 (r3:wk6 x29 x28 x39)
 (r4:wqZ x31 x10 x39 x28)
 (r5:0<=x32)
 (r6:bZx x32 x39 x10 x8)
 (r7:weu x32 x22)
 (r8:zfW x33 x28)
 (r9:wvy x33 x28 x8 x25)
 (r10:zbD x33 x28 x8 x25)
 (r11:wdH x34 x8)
 (r12:wdH x34 x33)
 (r13:wqK x34 x8 x33)
 (r14:wpJ x23 x35)
 (r15:we7 x27 x11)
 (r16:web x27 x11)
 (r17:0<=x30)
 (r18:zJ3 x30 x39 x10 x8)
 (r19:zuX x30 x39 x10 x8)
 (r20:weu x30 x12)
 (r21:wdV x30 x12)
 (r22:we7 x8 x13)
 (r23:weQ x23 x42 x14)
 (r24:weQ x2 x3 x15)
 (r25:we7 x5 x16)
 (r26:we7 x6 x17)
 (r27:web x16 x19)
 (r28:web x14 x20)
 (r29:we7 x17 x21)
 (r30:web x17 x21)
 (r31:0<=x8)
 (r32:0<=x25)
 (r33:wnY x8 x25 x36 x41)
 (r34:wik x8 x25 x36 x41)
 (r35:weQ x39 x36 x23)
 (r36:wed x39 x36 x23)
 (r37:0<=x28)
 (r38:wdV x28 x39)
 (r39:wgw x10 x26)
 (r40:wdf x27 x29)
 (r41:0<=x43)
 (r42:who x36 x9 x0)
 (r43:wiS x36 x9 x0)
 (r44:wed x1 x9 x24)
 (r45:wed x31 x8 x2)
 (r46:whN x36 x23 x8 x2 x22 x1)
 (r47:wdf x37 x34)
 (r48:wiF x37 x3)
 (r49:0<=x23)
 (r50:wdH x41 x35)
 (r51:who x27 x11 x0)
 (r52:wiS x27 x11 x0)
 (r53:0<=x38)
 (r54:0<=x3+x26)
 (r55:0<=x37+4*x2)
 (r56:whN x36 x23 x8 x2 x12 x1)
 (r57:0<=x42)
 (r58:wnn x5 x26 x8 x2)
 (r59:wqo x5 x26 x8 x2)
 (r60:wlJ x6 x36 x23 x27 x8 x2)
 (r61:wmP x6 x36 x23 x27 x8 x2)
 (r62:wki x4 x36 x23 x3 x8 x2)
 (r63:wj1 x7 x36 x23 x42 x8 x2)
 (r64:wjW x5 x6)
 (r65:wjW x6 x5)
 (r66:wh8 x5 x6)
 (r67:wfS x6 x4 x7)
 (r68:wdH x23 x24)
 (r69:wdH x41 x0)
 (r70:wdf x41 x0)
 (r71:zjT x27 x38 x36)
 (r72:zRG x38 x27 x36)
 (r73:wdH x42 x43)
 (r74:zN2 x26 x38 x8 x9 x36 x13)
 (r75:wed x23 x42 x14)
 (r76:wed x2 x3 x15)
 (r77:wdV x5 x16)
 (r78:wdV x6 x17)
 (r79:wdV x7 x18)
 (r80:qoJ x16 x19 x17 x40 x18 x14 x20)
 (r81:xqJ x17 x21 x16 x40 x18 x14 x20)
 (r82:jTX x8 x25 x36 x42 x23)
 (r83:(0<=-1+x23+(-1)*x42\/0<=4*x23+(-1)*x8+(-1)*x25+2*x36))
 (r84:0<=-1+(-2)*x26+x27+x38+(-1)*x8+2*x13+x2+(-2)*x40)
 (r85:wn7 x16 x19)
 (r86:zga x9)
 (r87:(0<=x17+(-1)*x38+(-1)*x14+x26+x40\/0<=-1+(-1)*x17+x38+x14+(-1)*x26+(-1)*x40))
 (r88:zhZ x17 x21)
 (r89:wmN x12)
 (r90:(0<=x10+(-2)*x26+(-2)*x36+x9+x6+(-1)*x23+2*x2+3*x38\/0<=-1+(-1)*x10+2*x26+2*x36+(-1)*x9+(-1)*x6+x23+(-2)*x2+(-3)*x38))
 (r91:bZa x13)
 (r92:woo x32 x22)
 (r93:(0<=-1+(-1)*x28+(-1)*x10+x27+x13+x36+x23+(-1)*x9+x2\/0<=x28+x10+(-1)*x27+(-1)*x13+(-1)*x36+(-1)*x23+x9+(-1)*x2))
 (r94:bZa x15)
 (r95:zeo x26 x19)
 (r96:bZN8 x8 x13 x25 x9)
 (r97:bZV x14)
 (r98:bZV x20)
 : False := by
 exact Gap74.uci (jYW x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43)
  (efAl FfR znY (l (q (VYg~wgW))) (l (o zsT (q (VXR~wjc)))) (l (o (q (jVt~jVD)) (q (jVt~wjc~jVu)))) zrI (l (o zGM (q (XnX~jVD~jVA)))) (l (q (xuj~wlj))) (l (q (zTL~qdW))) (l (q (jV0~wt1~jVA~jVv))) (l (o (q (qin~qz8)) (q (a (a (jV4~wsb) (v 8)) jV9)))) (l (q (wf0~jVA))) XcO (l (o (q (a whp (v 8))) jVja)) (l (o ziO (q qMI))) (l (q VZS)) (l (q (qRB~wgh))) zpo (l (q (a (qon~wjc~jVB) (v 8)))) (l (o zNd (q (qUR~wgW~jVD~jVA)))) (l (q (qon~wgT))) (l (q (jVy~wgF))) jm1 (l (q (jVU~wjH~wiI))) (l (q (zG0~wiq))) VNU (l jVje) (l (q (qvb~wj7))) VM2 (l (q (jVT~wlH))) (l jVo4) woe wvA (l (q (Xj8~qeE~wnS))) (l (q (XcG~zy6~wia))) (l (q (wgW~whF~wk7))) (l (q (FM6~wmX))) zoO (l (q (jVz~zPE))) (l jVpT) VQn xr2 (l (q jVo9)) (l (q (a (whF~jV6) (v 0)))) xWk (l (q (a (a jV1 (v 8)) jV7))) (l (q (a (a (a (a VZB (v 8)) (v 2)) jVO) (v 1)))) (l (q jRB)) (l (q (qVM~wmg))) wv8 (l (q (wia~whJ))) (l jVpm) (l jVpn) qg9 Vl2 (l (q (wfR~wmr))) (l (q (a (a (a (a VZB (v 8)) (v 2)) jVI) (v 1)))) qCw jvu jaK (l (q (wkI~whF~wk7~jVX~wf8~wmr))) (l (q (wkC~wgG~wmX~jVm~wgA~wtK))) (l (q (a (a (a (a (a (v 4) whF) wk7) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a (v 7) whF) jVR) wjH) (v 8)) (v 2)))) zMC zq7 zxJ zlT xBN (l (q (wia~jVj))) (l (q (a wnS (v 0)))) (l (q (jVm~qfz~whF))) (l (o xpK (q (jVX~qdR~wgG)))) (l (q (whZ~wpe))) (l (q (a (a (a (a (a jg1 (m (-20) wgH)) wf8) zy3) zy6) whA))) (l (q (jVR~whZ~wiA))) (l (q (zQs~whX))) (l jVpl) (l (q (jVQ~wkN))) (l jVpo) (l (o (q (jVc~wj6~jVT~wh6)) (q jV5i))) (l (o (q (jVT~wlH~jVc~wh6)) (q jV5i))) (l (o (q (zms~jVv~qeE~VbY)) (q (Xj8~qeE~zEm)))) (l (o (q (qeG~wjH)) (q (qfs~jVA~jV9~zy6)))) (l (q (a (a (jV2~wuu~jVX~wgH~jVA~whA) (v 2)) qQx))) (l (o (q (jVr~wj7)) (q (qkQ~wj6)))) (l XcA) (l (o (q (jVT~wip~jVq~jVV~wh6)) (q (zXv~wgH~jVK~jVs~wkY)))) (l (o (q (qqc~jVx)) (q (jVg~jVW)))) qwm (l (o (q (a (a (a (a (a (jVB~wuu~qeE) (v 9)) (v 6)) jVR) jV7) jLU)) (q (a (zHs~wtZ~zy6~jVC~jVQ~jVU~jV8) (m (-3) wgH))))) zjV (l (o (q (xcx~jVO)) (q (jV3~jVb)))) (l (o (q (a (quV~jVD~jVX~jVL~wgG~jVU~jVC) (v 2))) (q (a (a (jVu~jVB~jVm~jVk~whF~jVR) (v 9)) jVH)))) zKs (l (o (q (jVs~jVh)) (q (qpD~jVi)))) (l (o (q (a (jVA~jVL~jV9) (v 9))) (q (zms~jVk~jVv~jVC)))) zl5 qBM)
  (d 80 (d 81 (d 83 (whd 0x395908a4003044faee43a1e6fae0a7b0c66e81b0edbb267730a7e489ef68a41f6f8de03cfafbb1e288a1e761fd22040090e0ac27cfaee43b0e33ae0a7b0c63290b0edbb267730aba399eba8a50f3386621cfafbb1e288a1e762ed22040090e0ac278d3b60a8543026cabc8c9a8935288c8a84d99b542284abcd0a11b26e2861b95e340c27ebbc3c9e37eb8a3d871ee43279749ca6749b0dfc48cffce48f5bf1be0e9f6fca475645427fa9182814f98a80d8d0c09b9af19e0c8b622a4a42a3931983445508a12af280a444879240342093e0ce197612b9eec08fcad93581286572393710e4f23a13400a3ee8ec9f3ee0900e48502e4d0612703342809e2c2a078d1816cd799e192f1163e858c98d18c6544512bdf02a188d2361c92f5d64350d20105b85dc63e99263d34b435af3691a3cd231d610ad1cd1e681791ec9d3eb1cf46b8c7564f209f409f547b27c9b4c34c7f0104ec06043c82bcc713d2b31d23b1ca748e23444cf48da77e9d11748f119466534e230a78f00c134362209f0c21d32cf60872efc11f64ef6ef3d8ba3773625a56276561c2069bbe765f042509da1611a06a3b60270fe5b5692b31c3367c086cf5679670b32593c322c06f6cf23d06a8cf41662d9678b34bc02d42d6cf06ade12034362c89f0c344d2011e4f07c3d6b8e4bb5ce28be44c81cb22e39f31cb0d30085ccf0190eecec06226c1361810d80b41361b619b0ec08da3410da3414246c2360b60013b4010883010cc20096379221f0879ae5bfa43d913f2537b9bcd71de3bf9c6960b1a79282880f7f8df943c693fb018c9002047820290cf20a88f86fa4798fa47b22cf27b48f88f44731f48f6757e7b5511c7e23ca3c13f3ab4091e8040cd0c89a27d22234100d09604d65749167d4712b3767a086cf2cb26f821865acfa652cf4e060b7f670b367300b40b6cfde910120342e2709f046b00c020b0142c5320914652101184e213838ce6653131c5472700682fdd480b6a66f7e8e38e9eaea8e4f4a46f1982829b7ac04e2b8cdab2bd37242fe5918f8d8af828ab8aa3e4fd6891316fc377c3a1a98decc0310d0d88827c11ae6c5f5c4b7360509c20d4fd9600700954e6b9204ab3e2a01788f216569057506c4c2c78e6343828828cb4ac3459780c64f5b001407e6917c7023c18f5669699208f410d19565d2e8a804c1bd788a8c42d43c12bbc0bc702c1792f0fc6ea73cb97f5e3468f5264451e9fd2414790f92760d277f5592501c04e2ae22b1032d940e854338843008b16d71e300460f9f619ec0d3cf8a3aa138a9a80b9279cf789e22284e0bcf49cc64ec9888e4e838607abc22f13b4f61020bcd805607c1208b21900c1289898e091a21a2890e840038255) (whd 0x56435d71610c33d918412f1624ec410cd04121b432c2a3f223a821e81d237363644f490e1e30f79200d0418810a40c2488086844a1c2a4242208080f66ec2228e2e202485001a2fe3168ba26fea18f9132c44ab162428606de3f7c112140b1476589b00a334381e89fd7b4a3859f931d910586251d226d2cad6020602532e95300a0352c1b09eba7694f033f244c48211c7c4a3a51ce16864e0a532e960a035281a09e928e3a4488135647010a16c0baee54f757079561f099e8e52a9908072209958ca8ac59481396200762048f46dbcc470b96e23ade104f12526ee833c9a21121f11171f188274ec274814c4afc7c018acf0c0c7ef1ccbd92d7c2d999b31f636876a232126aad232b8641e6cf661c16b2e4087e46aeaac107241c20f0292bf74551bc27a994fa298982612084c6a93239a3a99391f5e279982da6ae8eea01e2af0828d400e0a3a6da9fa7ed81cf42d2b10f4ad4aa0b6568b9342c2e4d0a8245dc73f4d3f29df4282e85cd8265d812024322a09e2868fe5e1feb1091a4f88fb1ed600b88a27a011a9e424109a4161b0506c11b8cc92424190c8fc0190e48015a8e22a4130a0cb40627e3878eaaddc39e1450bce9eea52732a626bc626bdfda6ea38c3eb866e1b26e93c34e8d942e8f98b6ae75c4d8c2160cc124690511914128d9fc42ce904ec8c248416728012734322809f2034285e1eb9f1e825a65994e405a130ebc539e8ce7c220be3d01725e7e1f3c93f1f449f4cf9cb3d1748f001ebca7e9f3cf92102fc7b01a24ff87cf24fc7d127d33e72cf201748f009a7d0f29fa7cf3e494747a01b23fdc13a924fc0329c9c1232325c24c4e89254422da013990a6257277201c22eaa2050a0397f610d7c2f0c4ba39774091765cd4b93408289120457e2f6e15a1f700d790575484ce5e7e7ce6a09fa71e08fa8dfe459e714d2fd0c947d7eea580ca58d48f2f380cd26f178f297b0b1027a0f2018e58f3e7b3874cb938bf8b9ec945d641764fbc9051391b0cb3451e11b45301e1fe3d3dfcc4f7d317ec7e6f2173d3dca31e88d9e6739b119f2b0189ee356be71f28cf0cc612e04a233cd4f7e1f288c4a9ba88a3ea9b68fcf3784160646a330d415078a7e279df204d64df1f9c9e7d39cadf12f4e8f93a89e9e4c20488658159cfd3c5454646c7e43236c073c297d464ad251c6c04c448092ee0191bf4fdbfc29e0c72bf95017f0ba14ea870958c50a7748de8a7afe23fc45c0685ae25f853caff6e259ae6bac7b4f4ae11e9473b63a99b1a44fa898863662c7c724725618a9eabe6298c07c67897dc7b1781f92fa3194b925cd2f12e03242fa936a2829a21fa33b17a19eabe8a808463de20b83a17018a1652280a274908c94c317c2c204c170206ac3b798682f89ecf720829d48c88121ca492312790a1fa00ac95312fa18310d0a86c27aa8814280e5fc20b0c72a2782286212d04a8eaf80061451c0f09eef64f49fc58c60c6cc609ea198cd213ea506286c45d8ec13d14f577801c96e51)) (d 86 (d 90 (whd 0x52590e28d42a2a0a90470650a8d4d0781284aa42a0a8d8f0d2805ae7d75b6427535394e06c4c994da7109eaa4c92842239ca6e4c877240300d0a87027df435f6aedcd5493c3d898ac86d53533522846c5a7adbd3c558a97006cb0f3b876e3de410f328945e17a06142f151d09e2391d08bc2a1781416c3057060dfaba9b69e462b08a61b3ee4887c4f208cd5906e56e6462b13a5639f86cdb8be2bcae7b9d549e3d932b15233751f31515450c29ad3adba795655700cdac21d882d79479f8c250c9b5d25318a8eb8b1f90e4eda52a0ab0c99ed8fb26a6f56ad1f64274ba5144ab3ed9dd1e0a477d55f4e5f1317a2f45d45a4945832458e963a68b51708711e79fc4da7dd2e84945c4c45cf92b678c5d89ad39fe9cc24d993f9353291e9021f43274d2665e9267915f49a6f9faba6a1a0f9998fab1b22893ddd209ecf8a051d014251a288ca3465228d6ea181284a4522228d8cbe28064cb9343447726aa9f956aa93062663f61c431f32aa93435e869f932b33182ea7f0b556aa8f5c5745d9718040094e0aa27bb4d3a109ea74c089e09273d389c4eda7404e144e894c0750917a7a9cf529d0e9e03b30038090e09c2792939191f02732827ed232726efe52285e4644e64ed5e8016b1e1b) (whd 0x294d74355d7d21496d80413050cc018e058c6113304c6c11b8d0458412e058668190e6401a0bf08aa60d29040d2ccde0951f1fa3edc263438b788dd70ea8c4e257189a23d74d29976268218238f2d93f23cd3993c4e3771c3c2de79529c918144243a3089e75e1c58002a38706d47b31279c93f29c8fcebc383269e48a79701a50fbed2915ba41ccf14e665b26874a37995d1a13e9809cb5a9328943d9e45c41cd8b0d80ee9024cffe65599eb93c713824fda4602c2460ca9ed011cee5d31af70a67dd7b97b6f6e5401e7b293491f9240345e01485903256fdcfbbeb8e4889c813f55010034362a09f5d016f8fbd3fcfe7985875f81c35f8ce97b7e35fa185beddf54ebea7533a7ce97d7e071cd27f0ba36664a5291a102c4df1cbd3c885b58f8abe302af58acc0ab4a3ae7a3a62c2a62af58f88c9cec88c8ce0c024382389fce9bf5df827cf7e383df977dbbedd72d577c9ff4b12c7d2c5b4fead4efcf7ef4b8e67871391cab027cce0c5da9997caec2caef48441311f9263e24eb0916eb315bb85db91af944a8eb5030204bf0148342f467e36302bebaa3f463e787f86a4fd39aaaf166be3f088733f5a01bcaf205fdf1c8ac19ce598474cf19160b39c8a7bf4f672935bece8ce726c71d3d4c66926ae022c9e7fcb7323e02732d270891aa4f122822732267e69a8c75aa27326538e642227e3f02148e342ecf624783bcf6811eeb88762e8b035b960fd84dc5d0c537120cef3d9fc8ec130ce962023c7e3599894413ccd007d531898a47036f383fc27452552ea93ccce88f8250a91261fc6e8f68f3354c93623c54f64f7c54a637aaded77d027d93b11e299eef789127df18820c5e0cb5a24b14464e2cb160098db31492df7ddc6c4f2204d1806c46cf1658ad912e8c2121190120352e2709f20396d00350264c26c328a806232426248c44882608a48c2666ec0444c64801a2ff0c44824c2f00422282428e8c568246d092461244f024102824c228b004460834c8e82d682464e94c61407e59342a2a0a90245083284a6a6a3c08a2d32250557432091ca01932e08e400d3734973597081bbc28a16345a469a36bab45cd3a7f1864d3f806423972962b6002ebc220e28e8f5a2e66a629a7ef1922a38208d0c86427a8220409044cc0282950022181054ca756904462757056a3835d01216c0d4d2b4634172b9ac84b51471bb91a0bba0449ae69f4bd25c0590f8d08328a82a62ba01425120a848e465042a82a3941088ca280060dfd1a15024623c008681409dcec4b42100b0792184d0ba065a93f273ba87d43d32164172f3843d10a65afed74c135cbc3eee89fcd70ba3bc08707c5401c940a8d2002032940a102028d1c313e2a10cb42298300d10006d038348535b4b5cfabfd5142572fe54d9d679318aa300975eef4af2a67abd7932b97f2a97f99010babeb9824bff0d1475d410434f0d9a2800abee413c082bcf101c022a86701427b8ac21088233c67e08024100193df4c434838b4c70b0a3e20e474e289c5e4748988ba89ee293467904289a3e20e47504475e84212ee2840a1029bceb4d1d350f2ab8d154682f0e557021b67da0b2ae8251eae3455185578808bb2c5020bbe34df4e7833cd6eb9f2e7b39c2c9cb1f673c9d6ce73c3fe27c8779f1f9f3e6b7767c7e1713ce7025bae75d27873b27d27a939e938933a73693a58ae24be24a7d03a8e772f27b279f2ac624dc74649812324322909e51)) qeJ)) (whd 0x1590d752536062400d0a27f72750a784e98a9125c413b240a7a03cc7813550594952e4f13856b9a0409e00837fa7fb93d494f84f4c6a6265c209ecc80a7d00f38f0135a91729949727c4f0aeb9d01013c8090ffa7f7939414f04f04a4254409cc880a7903330452818291452744e0ae99033c007f7bc7f723ac51e11d3342b04abb823ba4ca3d764769cba12b65c8f11c27aecfdc07d6fc00a0d13fbc9c424f04ec9c1213c409c899060aa04a42272539f24ecaf510413c4407b77a7f7938424f04ec9c094b081399103025404528184439f24ecaf28833c00768be7e4347bcb705093f04fb27c0e4db1604f96c4565493654a157b7cee7eb2a880208f0808d73c7f7239491e11cf238685601770477499ba4f69cba0363e3e91cf27b74edc07b6fe21df5a4e12775c5de1dc99574646ceef43ddeef2ba7ab2702e778ee246bf40796b93c8afc9a71272004802d2288e252c64828422673cc9db0bba006767a20d4d207300149c583688f6ef181dc2a733a5e4701103e59400c705919910e377840cd09714d4ba206012d8e5a338620b0a7c4e809b8d38a676b7770530c4d80704534f99ce94bb02206201f57f0034282ecf624793bc76811eeb88762e8b035b960fd84dc5d0c537120cef3d9fc8ec130ce962023c7f384e338be2ef1da066fabe1d8a6278e7c947e523e298568fabbcce498568e5114c9956023d6e3e09963c5782f01f5460b92244e738ff2712bd57965c223e4f261a55e5f331b8a789a00f4ac6264e0c0f39fb1ed0a2dd088d3ccce8974560e5352a1e89f0c10d60c60bb0536ad40494b6a5a9fc0fd7a12b0b3111042b182e0c7af7601cd4fca89e38679e72a3a3f180061451a0e09f84104e9fb82718f9e271e9c14c461b4eb17fc994844818b0f53dc63f3c7e0f901e53ebe9f1e0e2beee0b359ac06573585c11f5c8f121a2086230a95c57dafc7c4d001fd2e576756eb856d5812805233560c318d19e5291925153ae55b5f5f201b1be2f))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨r30,⟨r31,r32⟩⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩,⟨⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩,⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,⟨r56,r57⟩⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,⟨r62,r63⟩⟩,⟨r64,⟨r65,r66⟩⟩⟩,⟨⟨r67,⟨r68,r69⟩⟩,⟨⟨r70,r71⟩,⟨r72,r73⟩⟩⟩⟩⟩,⟨⟨⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,r79⟩⟩⟩,⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩,⟨⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩,⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnj {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:wdV x25 x8)
 (r1:wk6 x26 x25 x29)
 (r2:we7 x24 x9)
 (r3:we7 x6 x10)
 (r4:we7 x4 x14)
 (r5:web x13 x17)
 (r6:web x11 x18)
 (r7:xBa x13 x15 x12 x19)
 (r8:web x12 x20)
 (r9:0<=x6)
 (r10:0<=x22)
 (r11:wik x6 x22 x27 x31)
 (r12:weQ x29 x27 x21)
 (r13:0<=x25)
 (r14:wgw x8 x23)
 (r15:wdf x24 x26)
 (r16:who x27 x7 x0)
 (r17:0<=x21)
 (r18:wiS x24 x9 x0)
 (r19:0<=x2+x23)
 (r20:0<=x32)
 (r21:wmP x4 x27 x21 x24 x6 x1)
 (r22:wki x3 x27 x21 x2 x6 x1)
 (r23:wj1 x5 x27 x21 x32 x6 x1)
 (r24:wfS x4 x3 x5)
 (r25:wdf x31 x0)
 (r26:zjT x24 x28 x27)
 (r27:zRG x28 x24 x27)
 (r28:zN2 x23 x28 x6 x7 x27 x10)
 (r29:wdV x3 x15)
 (r30:wdV x5 x16)
 (r31:qoJ x13 x17 x14 x30 x16 x11 x18)
 (r32:Fff x13 x15 x12 x19 x30 x14 x20)
 (r33:0<=-3+(-2)*x23+x24+x28+(-1)*x6+2*x10+x1+(-2)*x30)
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efi (l (q (jV9~wf8))) (l (o zl9 (q (jVs~zco~jVw)))) (l (q (jVf~wgb))) (l (q (a (v 6) wfP))) Vxf (l (q (zxo~wkN))) (l (q (qBx~wkZ))) (l (q (XcB~jVN~wj7))) (l (q (qpU~woT))) zMS zcZ (l (q (jVQ~jVb~wvm~jVt))) (l (q (VxO~wlH))) wvA (l (q (wgA~jVU))) (l (q (jVp~jVV))) (l (q jVld)) zfR jBG (l (q (a (v 2) jVU))) zrI (l (q (wi6~jVX~wrk~jVp~wkC~zef))) (l (q (a (a (a (a (a (v 3) jVm) wlH) jVH) (v 6)) wph))) (l (q (a (a (a (a (a (v 5) jVm) jVx) jV5) (v 6)) (v 1)))) (l (o (q (a (v 4) jVP)) (q zrb))) VMZ (l (q (jVp~wsb~jVm))) (l (o zpl (q (jVf~wt1~jVX)))) (l (q (a (a (a (a (a (m 15 jVU) XdQ) wkI) (m 6 (v 7))) wvm) wgg))) (l (q (jVP~whX))) (l jVpl) (l (o (q (jVL~wjq~jVK~jVa)) (q (jM3~jVG~wjS~jVa)))) (l (o (q (VZl~jVI~wj6~jVa)) (q (VOs~jVI~wlS~jVa)))) (l (q (a (a (wh7~wk7~jVf~jVu~jVQ~wgg) (v 1)) zay))))
  (d 31 (d 32 (d 24 (s 3 7 17 0x50a1484a952a14a832788d1a0a2c1a) (d 1 (d 27 (s 2 8 19 0x58b304090c58592c5b0c2c74750c0eb35d2c74) (s 3 6 14 0x4242904485108258d1420)) (jU 6359321 0x13a3b54c9b0f8fb223ed3160261e0cd63bc4564026))) (s 3 7 17 0x50a14540956a14a83278852a142c1a)) (d 1 (d 27 (s 2 8 20 0x59b05904090d592c5b0c2c74750c0fb1585d2c74) (s 3 6 15 0x118122d12144209a1411420)) (s 2 8 22 0x59b059092419592c5a101808382808181bb158610838)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wna:=tree85 d (rL8 [qoR,qCI,qql,qyb,qe9,qyG,qtl,qL2,qLD,qtr,qdN,qAZ] qoR).get (rL8 [(uEA),(uUm),(uDF),(s 4 12 20),(uN8),(uAQ),(uOT),(uOy),((fun t=>jU (t%268435456) (t >>> 28))),(uGj),(uIX),(uUq),(uEy),(uS8),(uDX),(uJ9),(uMX),(uOO),(uB),(uMY),(uH0),(uR),(uIy),(uJ5),(uNZ),(s 3 13 33),(ubE),(uQf),(uT7),(uOg),(uFG),(uan),(uOF),(uJo),(uHy),(uHn),(uHA),(uKl),(uJU),(uRJ),(uM4),(uOL),(uM5),(uNj),(uRc),(uNx),(uEw),(uFB),(uNP)] (uEA)).get (uEA) 7 4 6
theorem uCnk {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42:ℤ}
 (r0:wdV x28 x10)
 (r1:0<=x29)
 (r2:wpb x29 x28 x38)
 (r3:wk6 x29 x28 x38)
 (r4:wdf x30 x10)
 (r5:wuj x30 x38 x28)
 (r6:wqZ x30 x10 x38 x28)
 (r7:0<=x31)
 (r8:wiO x31 x38 x10 x8)
 (r9:bZx x31 x38 x10 x8)
 (r10:weu x31 x22)
 (r11:wzr x32 x28)
 (r12:ze5 x32 x28 x8 x25)
 (r13:wyq x32 x28 x8 x25)
 (r14:zkP x33 x8)
 (r15:wdH x33 x32)
 (r16:wye x33 x8 x32)
 (r17:zsu x34 x36 x42)
 (r18:zbz x34 x36 x42 x0 x3)
 (r19:we7 x27 x11)
 (r20:web x27 x11)
 (r21:we7 x8 x12)
 (r22:web x8 x12)
 (r23:weQ x23 x41 x13)
 (r24:weQ x2 x3 x14)
 (r25:we7 x5 x15)
 (r26:we7 x6 x16)
 (r27:we7 x4 x17)
 (r28:we7 x7 x18)
 (r29:web x15 x19)
 (r30:we7 x13 x20)
 (r31:web x13 x20)
 (r32:web x16 x21)
 (r33:0<=x8)
 (r34:0<=1+x25)
 (r35:wnY x8 x25 x35 x40)
 (r36:wik x8 x25 x35 x40)
 (r37:weQ x38 x35 x23)
 (r38:wed x38 x35 x23)
 (r39:0<=x28)
 (r40:wdV x28 x38)
 (r41:wwq x10 x26)
 (r42:wyB x27 x29)
 (r43:0<=x42)
 (r44:who x35 x9 x0)
 (r45:wiS x35 x9 x0)
 (r46:wed x1 x9 x24)
 (r47:whw x30 x8 x2)
 (r48:whN x35 x23 x8 x2 x22 x1)
 (r49:wdH x36 x33)
 (r50:wdf x36 x33)
 (r51:wiF x36 x3)
 (r52:zf2 x37 x34)
 (r53:0<=x23)
 (r54:who x27 x11 x0)
 (r55:wiS x27 x11 x0)
 (r56:0<=3+x3+x26)
 (r57:0<=x36+4*x2)
 (r58:0<=x41)
 (r59:wh8 x23 x41)
 (r60:wnn x5 x26 x8 x2)
 (r61:wqo x5 x26 x8 x2)
 (r62:wmP x6 x35 x23 x27 x8 x2)
 (r63:wki x4 x35 x23 x3 x8 x2)
 (r64:wk9 x4 x35 x23 x3 x8 x2)
 (r65:wj1 x7 x35 x23 x41 x8 x2)
 (r66:zbh x7 x35 x23 x41 x8 x2)
 (r67:wdH x23 x24)
 (r68:wdf x23 x24)
 (r69:wdH x40 x0)
 (r70:wdf x40 x0)
 (r71:zjT x27 x37 x35)
 (r72:wdH x41 x42)
 (r73:jox x26 x37 x8 x9 x35 x12)
 (r74:wed x23 x41 x13)
 (r75:wed x2 x3 x14)
 (r76:wdV x5 x15)
 (r77:wdV x4 x17)
 (r78:wdV x7 x18)
 (r79:qoJ x15 x19 x16 x39 x18 x13 x20)
 (r80:xqJ x16 x21 x15 x39 x18 x13 x20)
 (r81:0<=-8+(-2)*x26+x27+x37+(-1)*x8+2*x12+x2+(-2)*x39)
 (r82:bZV x21)
 (r83:Vyg x33 x37 x42)
 (r84:(0<=x8+x35+(-2)*x9+(-1)*x0+(-1)*x37+(-1)*x12\/0<=-1+(-1)*x8+(-1)*x35+2*x9+x0+x37+x12))
 (r85:(0<=2+(-1)*x10+(-1)*x33+2*x37+2*x42\/0<=-3+x10+x33+(-2)*x37+(-2)*x42))
 (r86:bZa x14)
 (r87:woo x31 x22)
 (r88:(0<=-1+(-1)*x27+2*x11+(-2)*x35+x9\/0<=x27+(-2)*x11+2*x35+(-1)*x9))
 (r89:(0<=-2+(-1)*x31+x38+(-1)*x8+(-1)*x27+2*x11+x15+(-1)*x26\/0<=1+x31+(-1)*x38+x8+x27+(-2)*x11+(-1)*x15+x26))
 (r90:(0<=-1+x28+x30+(-1)*x38+(-2)*x8+(-2)*x5+x17+(-3)*x2+(-1)*x3+(-1)*x14+x21\/0<=(-1)*x28+(-1)*x30+x38+2*x8+2*x5+(-1)*x17+3*x2+x3+x14+(-1)*x21))
 (r91:(0<=(-1)*x28+(-1)*x23+x13+x20+x38+(-1)*x30+x21\/0<=-1+x28+x23+(-1)*x13+(-1)*x20+(-1)*x38+x30+(-1)*x21))
 (r92:(0<=-2+(-1)*x28+x27+x2+x6+x16+(-1)*x15+(-1)*x26+x8+x37+(-2)*x12+x39+x21\/0<=1+x28+(-1)*x27+(-1)*x2+(-1)*x6+(-1)*x16+x15+x26+(-1)*x8+(-1)*x37+2*x12+(-1)*x39+(-1)*x21))
 (r93:(0<=(-3)*x8+(-1)*x23+x13+(-2)*x15+x20+x26+(-4)*x2+(-1)*x5\/0<=-1+3*x8+x23+(-1)*x13+2*x15+(-1)*x20+(-1)*x26+4*x2+x5))
 (r94:(0<=-1+(-1)*x8+x12+(-1)*x25+x40+x9+(-1)*x0\/0<=x8+(-1)*x12+x25+(-1)*x40+(-1)*x9+x0))
 (r95:(0<=1+x13+x15+x16+x20+(-1)*x38+(-1)*x24+x39\/0<=-2+(-1)*x13+(-1)*x15+(-1)*x16+(-1)*x20+x38+x24+(-1)*x39))
 (r96:(0<=1+(-1)*x28+(-1)*x27+2*x11+(-1)*x12+x16+(-1)*x15+x38+x5+x39\/0<=-2+x28+x27+(-2)*x11+x12+(-1)*x16+x15+(-1)*x38+(-1)*x5+(-1)*x39))
 (r97:(0<=3+(-2)*x28+x8+(-2)*x12+x6+3*x16+(-2)*x35+(-1)*x40+(-1)*x23+x27+x2+x37+(-1)*x14+(-1)*x17+3*x39+x13+x20\/0<=-4+2*x28+(-1)*x8+2*x12+(-1)*x6+(-3)*x16+2*x35+x40+x23+(-1)*x27+(-1)*x2+(-1)*x37+x14+x17+(-3)*x39+(-1)*x13+(-1)*x20))
 (r98:(0<=-4+(-1)*x28+2*x27+(-2)*x11+x12+(-1)*x20+(-1)*x35+x38+(-1)*x23+(-1)*x26+(-1)*x9+(-1)*x0+2*x2+x6+(-1)*x3+(-1)*x24+x37+(-2)*x14+x16+x39\/0<=3+x28+(-2)*x27+2*x11+(-1)*x12+x20+x35+(-1)*x38+x23+x26+x9+x0+(-2)*x2+(-1)*x6+x3+x24+(-1)*x37+2*x14+(-1)*x16+(-1)*x39))
 (r99:(0<=-6+(-2)*x28+x10+(-1)*x31+x38+x27+(-2)*x12+x6+2*x16+(-2)*x26+(-1)*x9+(-1)*x24+x2+3*x37+(-1)*x18+2*x39\/0<=5+2*x28+(-1)*x10+x31+(-1)*x38+(-1)*x27+2*x12+(-1)*x6+(-2)*x16+2*x26+x9+x24+(-1)*x2+(-3)*x37+x18+(-2)*x39))
 (r100:(0<=3+(-1)*x28+x38+(-1)*x8+(-1)*x20+(-1)*x35+(-1)*x23+x26+2*x9+x0+x24+(-1)*x2+(-1)*x41+(-1)*x37+x39\/0<=-4+x28+(-1)*x38+x8+x20+x35+x23+(-1)*x26+(-2)*x9+(-1)*x0+(-1)*x24+x2+x41+x37+(-1)*x39))
 (r101:(0<=-3+x28+(-1)*x8+2*x12+(-1)*x26+(-1)*x39\/0<=2+(-1)*x28+x8+(-2)*x12+x26+x39))
 (r102:(0<=3+(-1)*x10+x16+x18+x9+x27+(-1)*x11+(-2)*x37+x26+x39\/0<=-4+x10+(-1)*x16+(-1)*x18+(-1)*x9+(-1)*x27+x11+2*x37+(-1)*x26+(-1)*x39))
 (r103:VA9 x27 x11)
 (r104:(0<=-3+x12+(-1)*x26+x5+2*x2+2*x37+2*x42\/0<=2+(-1)*x12+x26+(-1)*x5+(-2)*x2+(-2)*x37+(-2)*x42))
 (r105:(0<=-7+(-2)*x26+x6+x27+x2+x37+(-1)*x17\/0<=6+2*x26+(-1)*x6+(-1)*x27+(-1)*x2+(-1)*x37+x17))
 : False := by
 exact Gap74.uci (jYu x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42)
  (b 53 (b 26 (b 13 (efN FfR znY (l jVoz) jVo0 VVa (l (q jVo1)) (l (o (q FKj) (q jVo2))) zjZ (l (q (a (jVt~wip~jVB) (v 8)))) (l (o zpw (q jV5j))) (l jVo3) (l (q (Vvg~qdW))) (l (q (jV5k~jVv)))) (b 19 (b 16 (b 14 (l jV5l) (b 15 (l (q (FBW~jVA))) (l jgI))) (b 17 (l jV5m) (b 18 (l jV4I) (l (o jV4J jV4K))))) (b 22 jV5n (b 24 (b 23 xrT (l (q (Ffi~wir)))) (b 25 VH3 (l (q (a (v 5) wiq)))))))) (b 39 (b 32 (b 29 (b 27 VvZ (b 28 (l (q (a (v 4) wjq))) (l (q VeA)))) (b 30 Vay (b 31 (l (q (jVL~wlS))) (l (q (zxo~woT)))))) (b 35 (b 33 (l jVpk) (b 34 woe (l (q qoh)))) (b 37 (b 36 Xbg VSZ) (b 38 VSS VZR)))) (b 46 (b 42 (b 40 zoO (b 41 VVX (l jVpg))) (b 44 (b 43 (l jVph) qCw) (b 45 FjX VXw))) (b 49 (b 47 xWk (b 48 (l (q jVpi)) (l (q jVo5)))) (b 51 (b 50 (l (q Xf5)) VLn) (b 52 VQu (l jV4N))))))) (b 79 (b 66 (b 59 (b 56 (b 54 wv8 (b 55 (l jVpm) (l jVpn))) (b 57 (l jVpj) (b 58 (l jVo8) xti))) (b 62 (b 60 (l (o ziO xBn)) (b 61 jvu jaK)) (b 64 (b 63 VUn VGh) (b 65 VXF XiL)))) (b 72 (b 69 (b 67 (l (q jVo7)) (b 68 xBN jae)) (b 70 VOW (b 71 FNx VIt))) (b 75 (b 73 Vj8 (b 74 (l (q (a (a (a (a (a (a (k 50) jg1) FEO) wf8) zy3) zxy) wgF))) (l (q (FM1~whA))))) (b 77 (b 76 VAF (l (q (jVE~whX)))) (b 78 (l (q (jVY~wkN))) (l jVpo)))))) (b 92 (b 85 (b 82 (b 80 (l (o jV5o (q VQq))) (b 81 (l (o jV5p (q VQq))) (l (q (a (a (wrF~wuu~jVX~wfR~jVA~wgF) (v 2)) zYA))))) (b 83 xr4 (b 84 (l (o (q (a (a (a (k 2) jV4) wfR) whZ)) (q (FBW~whr~wjH)))) (l (o (q (a (a (a (a (a (v 8) wgN) wgb) jVj) whr) jVN)) (q (a (a (a (zj1~whJ~jV6) (v 0)) wfR) jVI))))))) (b 88 (b 86 (l (o (q (jB6~jV4~zhT~zuL)) (q (xUQ~jV0~zQu~qWA)))) (b 87 zIH (l (o (q (qOA~jVO)) (q (jVt~jVb)))))) (b 90 (b 89 (l (o (q (a (qfH~wgh~zHS) (v 9))) (q (VZS~zxy~jVC)))) (l (o (q (wh9~jV1~wgH~jVA~jVm~wgh~jVM~jVs)) (q (a (a (a (a (a (qu9~wip) (v 8)) jVX) wf1) jVo) jVV))))) (b 91 (l (o (q (qf9~jVa~wip~wgA~wkw~jVT~zxP~jVP~jVq~jVW)) (q (a (a (a (jVz~jVy~wgH~wf8~wlU~jVg~zpa) (v 3)) jVK) jVx)))) (l (o (q (jVz~jVR~jVL~jVS~wgH~jVy~jVW)) (q (qf9~jVU~jVk~jVl~wip~jVa~jVx)))))))) (b 99 (b 95 (b 93 (l (o (q (a (a (a (a (a (a (a (a (a (a (wh9~jVz~jVX) (v 2)) (v 6)) jVc) jVo) jVs) (v 8)) wfR) wgT) wgW) jVW)) (q (qsa~jVm~jVH~jVQ~jVr~jVM~jVV~jVA~whr~wgF~wjc~jVx)))) (b 94 (l (o (q (qoz~jVR~jVL~wiq~jVS~jVV~wtK~jVE)) (q (a (jV2~jMY~jVU~jVk~whX~jVl~jVs~wmr) (v 5))))) (l (o (q (a (a (zj1~jVI~jV9~wh6) (v 9)) jVj)) (q (a (a (a (a (a (v 8) jVN) jVv) wkY) jVC) (v 0))))))) (b 97 (b 96 (l (o (q (qTH~jVM~jVc~jVS~wip~jVp~wgW)) (q (xZt~jVo~jVr~jVl~wgH~jVf~wjc)))) (l (o (q (a (a (zUP~jVm~wgh~jVN~jVc~jVo~wgH) (v 5)) wgW)) (q (xPK~jVX~wf1~jVI~jVr~jVM~wip~jVE~wjc))))) (b 98 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) wt1) (v 8)) wgT) (v 6)) zPt) zHS) wkY) jVR) jVX) (v 2)) wfR) jVq) jVg) (m 3 wgW)) jVL) jVS)) (q (a (a (a (wmT~wsb~jVA~wgF~jVQ~qrj~zxy~wh6~jVU~jVm~jVH~whr~jVK~jVT) (m (-3) wgW)) jVk) jVl)))) (l (o (q (a (a (a (a (a (a (a (wmT~jVz~wvm~wf1~jVI~jVl~whJ~wgH~jVR~jVs~jVC~jVj~jV7) (v 6)) jVP) jVp) wfR) wiI) jVc) wgW)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVu) wxt) wgh) jVN) jVS) wgN) wip) jVU) jVV) (v 9)) (v 0)) jV8) jVQ) (v 3)) jVf) whr) wiA) jVr) wjc))))))) (b 102 (b 100 (l (o (q (a (a (a (a (a (a (a (a (a (wtS~wt1~jVB~jV1~wgH~jVX~wgT) (v 6)) wiR) wuu) jVC) jVp) (v 2)) jp9) jVn) zPE)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 5) wsb) jVD) jVt) wip) jVm) wgF) jVQ) wjk) wtZ) (v 9)) jVf) jVH) (m (-3) wfR)) jVZ) zYA)))) (b 101 (l (o (q (a (a (a (a (a (a (FeF~wgH~jVA~jVl~whJ~jVR~jVV~jV6) (v 0)) jVf) jVH) wnS) whr) wgW)) (q (a (a (a (a (a (a (a (a (a (a (a (a (wmT~jVu~wip) (v 8)) jVS) wgN) jVU) jVs) wgb) jVj) jVp) (v 2)) wia) wfR) wjc)))) (l (o (q (xW9~jVA~wgF~jVs~wjc)) (q (a (a (a (a jUU (v 8)) wgT) jVV) wgW)))))) (b 104 (b 103 (l (o (q (a (a (a (a (a (a (Vss~jVc~jVZ) (v 9)) jVX) jVJ) zQu) jVV) wgW)) (q (XcD~jVr~jVn~jVC~jVm~jVG~zhT~jVs~wjc)))) (l (o (q (jsc~jVJ)) (q (qRB~jVG))))) (b 105 (l (o (q (a (a (a (a (wh7~jVI~jVs) (v 5)) jV7) zhT) zuL)) (q (FeW~jVV~jVE~jV8~zQu~qWA)))) (l (o (q (a (a (a (a (a (zeH~wuu) (v 6)) jVX) (v 2)) wfR) jVg)) (q (a (a (a (a (a (a (k 6) wtZ) jVQ) jVm) jVH) whr) jVT)))))))))))
  (d 79 (d 52 (d 6 (d 80 (uEA 0x408840282621c42561722120408643402d2570) (uUm 0x20e6c0248730babb9741005e5204fb8)) (uDF 0x41872017271184258161201110338244401d2580)) (d 80 (d 82 (d 3 (s 4 12 20 0xf007807807850e15000581e525a2a1285051050170f027833c386125f283) (uN8 0x4f09ccfa449c78d55e8c026e1b04ea7a27159aff0898)) (d 6 (wna 0x189f1304fc057482544295e908520e37199a6133a0899fa4e120740353792545674e0fcbb45c122853905a0fee0cb89025f25c8004e67f27473cf88923c23e2017ea0060be3d60f8f828ea620888bda31228bf6808beac01295e986aa080505ac3e5a6e9d616b4dbcde1e9dab4d01d2790554d2272e447010223484871f904f25a5008d0f11253c0280d4a06447c069e384ff384621b1800507f5008d70716719f822ce288f96736472c9c57cc8a879f99e38ce540a2e55e4074379e21306e236e0305e17) (d 86 (wna 0xec0d5d6025658d98cab8036d3bc795b3e9b61454f2daaf48e96d4afa54ca95737a2b9b1b56d3e0ed9401fbe120eddea3b010034362a11f28c4f1fd1c2d71f9aae8fc8cc5dcd17cca01f5e168b18b1e11773110b4e6eaba657961c73f04b5772894029068645a23a2b8182cfae968314201481458988fd768af128a800a035241791ecaf303190e41630ac40f4fdcd13d04551f086772204086616c40e14c081cc88dc829fb34310ad44e10c4fdc029a4bdf3174a65724b8e02d068786c238dbcef8e56bcfe6da6515d3eb6ebda3b5b72bdb95b2b55edecae85698f5cfc3b9e5107f58d460a77b840048090d8b64739d2926ce5557a06a7130252b121804928a6066c3f554f0c2f4fbd30934300601a1a1108e6a3870b4fafb0a2d61616224d5a97d1d769ea0ecdad80569f254c4121c074b9de0ec3be21e47e0e583f5950685c6ac760eda098675944e09d0668f129e2413e01439f101067bc64e10139c544169093a1c47909245400d10e34380a07019422501b9407ec5610c8300a580c50862501cd6e512a314301c9fc93f3af70b98e7cec67b11fc64a35994178c364b17947e2b5d1acc818628643b23900f0f30bbf8f7d3c06f3f59c9e20f70fae91d1af1e23cf719d6b1a4bba02889100804711784588bb611891c422338f212653468c4027dec588e1e29b22c22cf2452026534e68afd8128ee25) (wna 0x3479ef0ec370fe90f23f0323841fb150685c528fd3b1a0e504c2c8ca31c1cc1c82f01abb1049dacb33199ca22fbd359f9b3d2c6739d2c6b59314c6d14acd8f53b3a59c7c6d4f4d52a8900f5fe8aaeca4fc4e09fc0ad9e26098cfde4cb30702cce42983a47224d384e748e48f3862471265b008eefb4bab876c65693b12f52f387d015870a9ea4a984c4b868097350ea0c8b3e44ed8785452f8b09093cef4d16a4de8145ef653f3a5aeebcfc9e92c3eba7a9f4fa24a7c96dbb82a3ba96cf8cc0acc6780b73e98fdea216a2b4f9e10024382b11ca51fe50f5319d40587c241f66550e2704393c49078bac2969c930fd5973fd07999c892ec04977fd3b86733e0ab9bbe8b1626efc8a01c5b777cc600c1ee3dc6f8930f664deef4ab81e0cc9af37c8610c3eea4cbd8049c0d00c447113c16e1ab937e8f1d83e0658c8646f811a825909eef7b1be15383a9460e3c64f195d252b87bce9ee16e321a83e583c5d33d50817a4dfa4ae9bf80b01a211f08f5df45ab327163e49f3a8a2bbe172e43cb3cf450f8675d833a84dd99b33424248991d274bf2bb87cf7c9451066911b429ecd45a091e3539dcd4d3ab46e1c17c13f7ea4f444d96c282c5895b62154ca41c2c4440413d1852844a0188687c4b23d961635d643b090ae3c2bcbf87aba14331e9c3f099c7fc7e259e10ca3119189fc1cd44d3c595abbb11424de092df20a05200aa066ff25cf26cc3cf13007005202a4cf8822023734911e2937f90b91f93093730a193cc2640c985ccc3c4100103c9a68e7bcbff2e55cd2c7c0c492232048e249b4fe27827f81ad9f1382219fde5659c13059ce514e0b08ea1b69e114e98d147b21b4899272c602735fb199e7c8a0f3dae15307f74d100ddb1917b6ed76af4484cf12ffba281c334b57ceed7131301c0487451238fce9bb95c7b07d63c25781c998f8fcf1b15d237cac8e08c26b885be7df315aafa275c3e2987321e7ab17430b9ee36135ee7df2bec9d6059c90f8e8471a40141f318c88964e605784602d70140e90c283091e60b48a7460c80653e848443211e0bc132ca1404b134878006a30650339f443231b19f2e29cb3e651ebb1e25a21360ec13d67d12c52f740ba57b68f11623df2f721252f1e534be7a863a6c3ed173de5e810424463111eeafad9d8d19598468161a9ac7535086e7b440b03443b0c178f221598f688efa761df1c4483df1941e4913d86bc097ea75d321ba6607f2fb7beb2806e63a07281e3d4f68bc29311650207645a348281ca0770209348e871b6c6daa02a2c48c08a78a43882f2933a24e62c6d2a12a27c098520d0f8da4737e3e1952b4bbe1065590b9d4f732127c26d091fe3f57944b4f7c213ff396a1be8df9fc08467a4ffc45e4f7da37992267d4f731411be4d3bb94564ffe45e40d592202108ecbd03a7cdc726e7aea7a84f95cfaed99817728c32efd269df0e0412a73e2c7b9e286f736ff749d7d38029afdb72f78c70db2f61524324bc9b75486f65ca462176fd1643e88a4765032fa89ecda9ca5ea03fbd1688ac240686c5a23baa62090e03a5e7bef83b877e28f51fa1d589900849f516e9d58ee0ee26483312211193e8c60c68415bcbb73524103015a0b9824af9fb9f82784fe18cd1e613559cc265325b4cecc4f04f09f4572b2c010c89360f54e3d)))) (wna 0x1756179940d3df25857afdff083c4f71067060763aeb065c015ea823b68f1a2a348892450968afccf74e0c579cc8a0bfa8d62cd9c933b4889d1e6758b95b3ac066b253130d252a97605c4a23d202cafdb0e7100d68522c0d7987267e10d08546c0b16c6006c02e9e1c94c5932782d008035341c91c67119818166308c6c3108c4682160e058f846230862321e60032abe8532c21950cf9a7a1a3319e59e2248ce8cdb3c2a329453a8a4030a2cf8cf2ffb8cd7501e53d409406814104a0031ca20214a0510d9006c8b00304312809410b39884e8d1c03fa3d420c14984404028202e8110685084712221904902208f708a980653faa066b2f869da7487a951f7d89a76a5440766e419da148d1221a3d3c1e71f8992016398574c0627cd12500524cf80572f2c1d7987267e10d08546c0b16c6760174f0e4900c59333e80401a990dc8f70da3d60ceb60de76b71326c9a0b219988ecee1e191be6d1a26259480c5f7b01fc9e1ce24d1ebdbb1dcbbd81a8ed71bb37c88894ab8da68e9778ee3b56121a870de3fa14cb0a3ff91c21d11c47ca3e0823ce223d11e4131c21edb8c9dd60e147e23e25c328d77c1c08b173494faf2713d2767e1322e4f499f67e52b552107091393364f3ba56aa5c80e61e35))) (wna 0x68bad2a824753b2e2f8e3f29c1af30207ec7e4493ed8744c010970acce0c7746967395bcae3959f644b4b89b95c72a774cef0b4d6cf69ca8ade0ddc382e2b9767a6e56771f43a8b4fe72b2b782ee1c80685d74af35f0af8325a2bd15dabef078aef0e70570e78b1581acd7e2be48d70785c4f2ba738122ff3e424b011256844260092bc905d1e5f07d3c61a1eb55c82126bbc72c727e1f10060496fc030bbe86760ebd4d85c0062a222558abb9932848ab8b0e9e40200d4a85e473c2f5e8e0b1a34481c53caefec72d13453a7092de3440edc960d20010a00e0515a9b0169c3180514933d006035321791e575171601243991ddb9911e54c02fb80309a140948f6a7d793a9e13b3f0991727a4cfb3f295aa90838489c99b279dd2b552e40730f22e2c0248730babb9741005e5204fb807c1e1b))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r53,⟨r54,r55⟩⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨⟨r62,r63⟩,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,⟨r67,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩,⟨⟨r72,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩⟩⟩,⟨⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨⟨r88,r89⟩,⟨r90,r91⟩⟩⟩⟩,⟨⟨⟨r92,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,r98⟩⟩⟩,⟨⟨r99,⟨r100,r101⟩⟩,⟨⟨r102,r103⟩,⟨r104,r105⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def VEC : RArray Formula := (b 52 (b 26 (b 13 (b 6 (b 3 jV5B (b 4 (l jVoz) (b 5 jVo0 VVa))) (b 9 (b 7 (l (q jVo1)) (b 8 (l (o (q FKj) (q jVo2))) (l (o zpw (q jV5j))))) (b 11 (b 10 (l jVo3) (l (q (Vvg~qdW)))) (b 12 (l (q (jV5k~jVv))) (l jV5l))))) (b 19 (b 16 (b 14 (l (q (FBW~jVA))) (b 15 (l jgI) (l jV5m))) (b 17 (l (q (a (wf0~whZ) (v 2)))) (b 18 (l jV4W) (l (o jV4X jV4Y))))) (b 22 jV5n (b 24 (b 23 (l (q (Ffi~wir))) VH3) (b 25 (l (q (a (v 5) wiq))) VvZ))))) (b 39 (b 32 (b 29 (b 27 (l (q (a (v 4) wjq))) (b 28 (l (q FHc)) Vay)) (b 30 (l (q (zxo~woT))) (b 31 (l (q (jVc~wlH))) (l jVpk)))) (b 35 (b 33 woe (b 34 (l (q qoh)) Xbg)) (b 37 (b 36 VSZ VSS) (b 38 VZR zoO)))) (b 45 (b 42 (b 40 VVX (b 41 (l jVpg) (l jVph))) (b 43 (l (q (a (k 1) wkY))) (b 44 qCw FjX))) (b 48 (b 46 VXw (b 47 xWk (l (o (q (FWE~jVD)) (q (jV2~wgH~jVz~jVA~jV8)))))) (b 50 (b 49 (l (q jVpi)) (l (q jVo5))) (b 51 VLn VQu)))))) (b 78 (b 65 (b 58 (b 55 (b 53 (l (o zTF (q jRB))) (b 54 wv8 (l jVpm))) (b 56 (l jVpn) (b 57 (l (o (q zj1) (o (q zms) (q (zUP~jVV))))) (l (o zpl (q (zUP~jVV))))))) (b 61 (b 59 (l jVpj) (b 60 (l jVo8) (l (o (q jVA) (o (q qJj) (o (q (wh7~jVs)) (o (q qa0) jzP))))))) (b 63 (b 62 xti jvu) (b 64 jaK (l (q jVo6)))))) (b 71 (b 68 (b 66 VUn (b 67 VGh VXF)) (b 69 XiL (b 70 zMC xBN))) (b 74 (b 72 jae (b 73 VOW FNx)) (b 76 (b 75 VIt Vj8) (b 77 VGs (l (q (a (a (a (a (a (a (k 48) jg1) FEO) wf8) zy3) zxy) wgF)))))))) (b 91 (b 84 (b 81 (b 79 (l (q (FM1~whA))) (b 80 VAF (l (q (jVE~whX))))) (b 82 (l (q (jVQ~wiR))) (b 83 (l (q (jVY~wkN))) (l jVpo)))) (b 87 (b 85 (l (o jV5o (q VQq))) (b 86 (l (o jV5p (q VQq))) (l (q (a (a (wtS~wuu~jVX~wfR~jVA~wgF) (v 2)) zYA))))) (b 89 (b 88 (l (o xsg zrf)) (l (o (q (a (a (k 3) jV4) jVP)) (q (a (wmT~jV0) (v 3)))))) (b 90 (l (o (q (a (a (a (a (a (k 1) (v 4)) jVR) jVP) jVA) jVg)) (q (a (a (a (wh9~jVY~jVU) (v 3)) (v 8)) jVT)))) (l (o (q (wh9~zxP~jVA)) (q (a (a (k 1) zpa) (v 8))))))))) (b 97 (b 94 (b 92 zHa (b 93 (l (o (q (a (a (a (a (a (a (k 3) jVK) jVc) jVR) whr) jVV) wgW)) (q (wmT~jVq~jVr~jVU~wfR~jVs~wjc)))) (l (o (q (FgW~jVC~jVj)) (q (a (a wkY (v 9)) (v 0))))))) (b 95 (l (o zNv (q qMI))) (b 96 (l (o (q (a (a (xtW~whJ) (v 9)) jVJ)) (q (jVm~wgN~jVC~jVG)))) (l (o (q (a (a (a (a (a (a (VZo~jVM) (v 8)) whJ) wkY) (v 9)) (v 0)) jVs)) (q (FcI~jVo~jVA~wgN~wh6~jVC~jVj~jVV))))))) (b 100 (b 98 xr4 (b 99 (l (o (q (jVA~jVI)) (q (zms~jVN)))) zIH)) (b 102 (b 101 qBM (l (o jzP (q zPx)))) (b 103 (l (o (q (xPK~jVD~jVO~jVM~jVs)) (q (zUP~jVB~jVb~jVo~jVV)))) (l (o (q (qdS~jVA~jVH)) (q (a (a jVh (v 8)) (v 2))))))))))))
private theorem uCrH {c:Context} (h:known c (follow VEC.get 56 false)) : False :=
 Gap74.udq (uL 0x2be0) h (by decide +kernel)
private def wlb:=tree85 d (rL8 [qjf,qx4,qsY,qAC,qIV,qEw,qcW,qSJ,qFp,qk1,qiE,qDT,qoX,qu3,qU9,qMC,qXW,qSW,qUN,qsS,qTb,qBs,qSl,qx3,xlf,zvt,zB7,zCr,qc0,qdb,zXP,zWr,zRi,zZq,zFi,zFp,qmc,zZR,qKk,qqw] qjf).get (rL8 [(uL),(uSb),(uJ9),(uSd),(uIt),(s 3 11 28),(uR9),(uVE),(uYm),(uDL),(uEP),(uAC),(uC2),((fun t=>jU (t%268435456) (t >>> 28))),(uMX),(uCA),(uBw),(uER),(uDo),(uZd),(uUy),(uP8),(uU2),(uIw),(uUk),(uGx),(uAV),(uBp),(uVG),(uan),(uHU),(uBc),(uM4),(uAx),(uDF),(uDp),(uSZ),(uEK),(uFg),(uAw),(uJU),(uS8),(uIV),(uEA),(uDG),(uHl),(uS),(uIX),(uDe),(uEv),(uLm),(uLX),(uDA),(uEt),(uLf),(s 4 8 24),(uU4),(uEi),(uYs),(s 3 8 27),(uBz),(uAu),(uEf),(uEl),(uSg),(uDd),(uGN),(uLe),(s 3 9 33),(s 3 10 32),(uW),(s 3 11 32),(s 3 9 32),(uH1),(uC0),(uOB),(uIc),(uCH),(uF6),(s 4 10 26),(uCu),(s 3 11 25),(s 3 7 26),(s 3 10 31),(uK),(uIu),(uC3),(uIU),(s 3 9 27),(uIB),(s 3 8 28),(s 3 8 29),(s 6 7 4),(uAF),(uOT),(uNj),(uN8),(uYT),(uGn),(uA8),(uCM),(uSt),(uG),(uE3),(uBV),(uAZ),(uFJ),(uNz),(uDq),(s 4 8 23),(uEr),(uBv),(s 4 7 22),(uYt),(uOC),(uEh),(uFl),(s 4 9 27),(uMD),(uDm),(uDn),(uNn),(uP6),(uOg),(uMp),(uWt),(s 3 10 26),(uEB),(uC6),(uYc),(uY5),(uHu),(uMJ),(uEO),(uGL),(uZc),(uae),(uE9),(uLD),(uFr),(uAk),(s 4 6 16),(uQz),(uai),(uQ1),(uSP),(s 3 7 28),(uME),(uOt),(uMm),(uVJ),(uKr),(uKq),(uV6),(uaH),(uDc),(uPv),(uCB),(uAU),(uJr),(s 4 12 20),(uOL),(uI2)] (uL)).get (uL) 7 6 8
private theorem uCrI {c:Context} (h:known c (follow (follow VEC.get 56 true) 56 false)) : False :=
 Gap74.udq (d 60 (uL 0x21f8) (d 60 (d 84 (d 85 (d 69 (d 52 (d 7 (uSb 0x30eae9c5e50e49e5c5ecaf305c78f664dbca81) (uSb 0xc3aba717943923b85ecae222470e1ecc9b793f)) (d 87 (wlb 0x2010e41c48465f2d138e322d202912260fbec3f20c8d08128214047b1179722a793a4481fba9ca4750a1480410881b920c72ff647a2153c62574c12c950983efdc7f24746c3054488600fc711797249e4e91207eea7291e109298442106e0a3c30f0140507048149e21e0644ba0518b414a18a319e20a01e6832825422cc510c9050780f1c621e22682f24672e17ff8f4d1c5f95c10f2ab828405a592a773d4d75f6eeae4a2e9090be3e3e2c4979118139c282ffe38885d2613514d45d68d5f52a54912260ce7104886007e81414707bd0f0ca580ac32521686a34282ad1944a90d8b4a0538d0a43802e0213) (d 15 (wlb 0x2c092e2db83f4cfa31ff1ff2404771235fccfde465fc1866a3c2a0de371e821e1e4a3a8c55c9a200a3b8cc574f565151f2f612af2e1906783414b282b5b4141454f0502fda5b2384ee8974fa08ea975950a347467e852175411aa0851cb85e15e788e69d4c22e3878cc4443e2b2356fd128cc9341135a1fc2f09e1a120d) (wlb 0x595c125b390c22883c110f0b10c1200202ac2604422603c3dc60dc37e6f4dd1b3fdd172dcf2167cdc000ccfcb62c7f4dc5716fddcb32cd9c3c1de386e579d1a024c92a2039c19db04cc3f6cc5a71a2dd4d428ce190e7dc1f841837740dcc55c93900a3b8cc574fad468b26f8957970c46fdb0c043910a0da1eb91c8eb90418883ffa02500d2268ab2be94a421fb8183e31c473102306809a04d308049e9103f10801e31318a7a5425c1406a50340df3934d99b0493e4124c29212b13f9a426a5a229e0a025241706fb05eb824187225746620ceb019326e8bdb389c38f834279985ec224e43d4d73665cbe5394f30f46b9adb0c3904108e9d587f183269cc9a312b051569a768da77cfd17edfab49ea547fc987033ce3cf834e9c1932664ccba30eb861869f9c37e9d0ae6ecbfa4321cc3611ee410628bf77809403489a2ac8eea729087ee06100c711c29e4670c7054e0508b1167088a58e9527082d262cc820826c6d0c9e93970f05fb90c040faf2fbeb69002f2980a3e2a2023d3ce2f29a508ba0542dc5f5f27cfc563e26013ca2798347d9050f4f95cbe53cb3fd03015e10483197d62c9a4c4f45800359524d0109bec7e41a107d26160a70e3935c6d9eb6af4f136a74aa00017095da29c4d11964e79b596d22a08132b13051922011437de9af21b5ebaafa68532f576a262082f195e9709a853425349d7a1a5d86d04e4913690c489027cbd33c9d7e747be1e796e9797739840f8f74be6fd3abb3b8f947d74c3712e305a523170e4484a1043d3ab2fd3469d3a68c4ac1455a69da369df3f44dfd63ed27a951ff261b88fb41018062b24c8c651604e8603698d84cc080438e8bd75ef2d4d9699a9a730969f480faeaeaea3e52b48541fdc89064384e67cf94794b0519f27951461ce784590469e93b4ea7a52a043474c4380ee2a221257)))) (wlb 0xb0ae1e681872b2248260e24c58141100c24328d0d81802829c4c216260480c36160944ac0e0c38410da269c841262fcfaa8802f7860028ea24a3d67964927ea0485fc86e2d04feddf1dfbf5a74acfb2ba6361075c474efee977f9df4fb920db85c1d172bbf024a6854470de4877c3e9f7bd3bb6c77a7ef1e3e7a2b9eb5de108cffb0be9f7c6c77ccf33e61e1773960d0381c5999886018e04c61024318c064c1605838131b098ec40d0b3921cb3c9cae4f8f27a408b0c7b1c9186849f4c3dae90c85985c5bc2146d13475c8906438c1c49a0c84010e130221726006442300db04c361608445019b9c342ce2a223081149444a02d822e42c28442630c848a2434c21315fe3eb3d74b06ee8fcada997b678eb915ad084abb45a044fb4f33f827f8ee62c693614668e529a74fe7d27b532537038dcbd14907253c905b94e4e2cbc7872746bfa43d5acfc1d28e9a1a8114898b0560ed82ee4c42430c848afe1013f1072681e2418188f2e17ebb9288f7d6b40a51d2a8f202ccd1e28a15f6eeae4a23ed2d24711db891089b871075f3d1d7932cf49e4440c8d91be39e741f55440b8820490e0641bdc7870be7949d7522ad3b4d4720407065c99b72ee97d60d79311e8509c3832ea41884880470de1df0c7a7947298ba73a9c0290021393365d1f8704cb3221612f083e50bd74ba449d0fa274d275cdd55523e38ab92310a4938c5a269ccc9eb931e65d269b944d3534f39b4e4e4ed626a4e085447ed021f6bc59d02341c39f1e0c41466c281c0de921a1c8081149444c4c9864a46a442430c849640404a2214117408a4a224264c3252372212186424d25110888784028f0c5a501bc07838320795a2cb13590f090d0913c30797833c13f090987887807bbc207e41c7446d1a125c66067c9584a7351a58c62381901b1fe1a02125d)) (d 15 (wlb 0x5a45040e56771d059872885cb2b0e2e8a551be205c8e8070f53add059a3bb3e941b81c6e5ea08a69cc7bee0ef9eea147b88e395c77276295ac08095c8877176a38471bbefb9fd104eeed024e685c4b0ded1716c112b83958ee3a059872885cce2e892a86f881723a01c3d4eb740b343b84ad0fa506e071b97a82519f257831efb81df3dd428f711c9dc9d892b581012b910ee2ed4708e33befb82575f4413bbb4124cb922c93c4734ea723878cc57c5646ac239128cc934ab43f85463d559ac6e4fea2fc885cac3f8f4f71201011170b92e4b35abc1ca6a48350de1a11) (wlb 0x1a22862e1c8927a39de27035b93d8647671bd8e370405e1d79ba1d8eb74ba5d9c3440e10437569148cc0c13504b006218b04c07733840c2350884d8663311b4681996752b51656b83544d40053714ad00a4a81676d5aa54a95f940401a1a0d837b692083c110f0182a08c0a04051202b05242604a25604e7fc2146d17781e76f7c6489e7025fe8f800a8219ef3cb6f502831e3ae41022c0829d322486a1a110390a12a2e1c1431450f48149f71fa98c5742548985accf282c8ae9e6993ca7525d405101970c037b4b91232ae88d812075c5b396f48bf86e027f432305db30fdf5a24cb8a351fa2649fd72e5a8647bc6184456461c8bebe38b3f61cb932e98b9ae38408ccc8b387cdf2b97d728519c14668683a0de5ae4ca53716c30e48ac26ab2317d5ef96562e1b11c6099f2403f5cae5729c5261a22151e772c5a08147405282425462836080383e454783a161a2823a3c4044210d8effaeb5093163c20063f0e1ca08603475ed861c82086d0f486c1c7314c47048c91829660b1d298261b0984924bb102d39e1083687a3ae4ba22cc418b620268139420127a440fc420078c4d2290d2a12e171c7098a1860c1676034806231427046c1466031843173c36365424a810c0dfa8282a75015080a228889c026a089940519215686a352888e0599086c6dd0c51fa098f09c1943fba3a11208630c79a6abc2635e55))) (d 93 zCr (d 92 (wlb 0x303ce4110b03009c8486806506822030824a270702830a242e881621f7ea67051e54896816b33ca0a3a7e9e6993ca7524fd40acf3b4aab90f040c7d8bcd9e167a34759d22ed67057a95cac477380c2ac91724f999fd9ee2f26398dcacf0583f45e09e85e16060139090d014a0d0440612e0e05061484409d102a41eaa3c22aa11) (d 88 qsY (d 52 (jU 4201108 0x3ca6c2a39116a89a813fb3f1766d09176d5acfd9) (d 69 (wlb 0x1641178e57c33474e6784f40c8d413a61214ed5ac06e7f247a021239ed3b530f43441cab75e2415945c53c328807202b714104140466e813806df40309a1d0c037870867f8bc67f889927ef7319a603c01224229bde7803aba520208d0d86e1bcf835fc4713f89243f1c9aa633c0e51a118ee700d5d308945124142686c3a0de27c269fcc53c4d40331124c923fc0a79fb1a5513163a2111a7b99d10ec6b021f2af6483905f414203153b8da5b12bc18f7dc4ef8eea147b88e4ee4ec495ac08095c8877176a384719df7dc12bafa209ddda09265c92f2f9e5d5c7f08b025d08647c13c0d3df0fc78c702bc79b32649fde502e25ee43c304904b0084a0d00a3a8420284a0840529f341a80a0090a2880a094a20b0741040a1a84a1284a394826a9f9336381bb216c8e0863918b51184e89778d9b264c9b9c0b54b8a1bc1f00f141987c78478de01a01e32c40e0f51247943ef83786fc40d8f22d01f8f208aa3c347860744750030706388c23301250e1b68483c30e50482503c069c80901e493021212407aa4721a41200a02a83008a6725484912582027f524c763b1f420764275234b881da8a502bb8f6a2396ec7d2b473b9db30e53b978b32a0460cecc2c88259d616696442aca638b22cdfd9a7cb5b3af668cbc2d3d3c8869bcaa4e9d1e5043a1132d156087450a8809bd11b65571bafc1404a58350df14c25e4e8417909d20a22e20bd4528427e33e06a7c101f4af5118e1b2670872241e18344fbc9cf138e93b6c27c9c72e9d333cf964f1851763f018a33e7d73ea547e0c21052f8f99e2e9e71995336f8cf3329766a39cf8667382abf3ec73c7e7af3c562afb2d08095d985bcd935b968355a6d90b7ad0697b48c56e7c4c5b87054bb27ed0c9647adeb5bcaabb4da84a49e3c305091488c3e0782492c2b7824466f0502a7c981568a30234240a5a7e33198b04aa57924342424728030861361f00f0031066146f00309b37805809cf848424f450421362308180a1147e0db1b628444e89f9b41611fc55650824b0682a8308d6852a817200876bd4aba290180d0d8621bd50ac8b0f209d8084f185881646e303ce44861fc9c51efcf12bcd887f7892fe50bf3fc3f104971462519efeb7f7af661d8cf2024290861c018048926109206012218091601484e674a853d102a1314415ef0318c62a893a4fcc4141178e869220efdc4ec072e2708ca8e1df8a612bd77a032818184d0c85c1bc7881048210b00c0422304b0060212c1826050139424d08285a6a10ab0c462251128b016b828c4a44e1a4b) (wlb 0x2f079c89060215d87019d8d848188c44c46cf018060b98020d0c024cf0d8d8988a8bcd03a5be524a6300862686a28084324642c680a0206c823e67066664a4646e381c2d78780434343824a83408010164026258a8212302b0a08b8c33fa2b8a7f41230a4849c14e2e63460301a6bba749750a3386007e743013a02a88a918904b6d868d14224702159e10c90720be8284062a71863d43405282544b2c8288a2cb64e4598cd0c284acb00dd0d46a965b299e540f5638892198e030fe2e0910d411a9e5792bf838afc9c8500a0520088450480c1590559350c8c89097c2822ee215))))))) (d 60 (s 6 7 4 0xa707241) (d 93 (uAF 0x44d204a413188261) (d 52 (wlb 0x229e2a9b502e68fe82124bc52425d5f6cd973f2147e4499774eabc2f63f680b578424696a96cb44fc2382097a295e11317aa7945953f50445aa296c5d9f8853f122edab5af09987870ed60bebd89a3a971c9c76a66640466262bf595b7aa908310d0a0681bfb170beb972d1e92364dc774daa262c57e2e8befaa842b60f50fa2711fc1264f13283e9dcfe13840e6333b9d5e13aff1e184d96374fe8a497e442e62291c7912a51002088a45897259ad4442670dd7b9ed62be7af2e51e58236449df724ae6a0a362e2e8bd59da9112ba886c1dcfb2c6e9fd1792fc885cc45824711e44af4778bd2e4b35a89fc1ca6850390de11) (d 84 (d 60 (d 4 (d 18 (wlb 0xc5e455f390f55309fc3dcfe858d251f15c1cc4d2f8c08f79f8fc83529985a29cc05d86c44551a184458a462e116664c503244b02770f55029081145444c0642243026843170c8485047e1237faa1e633f87b9fd29669324997a79c9a5f1a11ef3f1f946b5b30b853c08f3c70f9919283432273464edd48511983cdde2183288460ca4110c6851106908c4b19898442890844682e6deeb7c3df1e27be27c283b2141c448731188a753882421fc0608134341886f671cb2bcf442be22177a2e23099d1929c4c55d16cb2026b204570d1b3bada5550e4ce82e68fe821674922e7eb9fb08cfd8b35dd3a4bcb85cd7f171d02f54250848bc6e411b9090aed45451cbc1468a442d0de3d81551b121d230340a8d0c440504306d0c3109044490a8211357aac08d8155486220622565484148486f069a7e044c2b9076f1f2fe7f1cdcfdf8a4cc3f6bde07f948ccfd1f67d3fb831af481186ccfea87898c184dcc0644cc870c024d184248c425c558cccc98828604c9444363be4c60c26e6032266438902238c22226212e2ac66664c42420262a121b1dfbe1ed1e1f5aad580a92f43a4bef7b7ad3e104f2e9095a3be95ca3e484d5fe314722b806152936a6d3c49bf89cd9249293b1089a9da0876bdef228384a0b31e9e44313f5ee78e74c072e6ac06e4cd975000d593f43167f7c3c20068209009806337aa817d751e8390512a4821810671e010981813b639044321608e47c0b4e78cdfb8fa7a78fe5879e8a9af17ceb5f04c4de4e6e57d691012f866cbd82a2e812d43640ac1064e47) (wlb 0x600f0c5a39086c1c58c18a64911804032600c070661ae0986c11830864373206859c4360e2c60c532608c020193006038330d704c3608c184321b990342cf811c5718c261b0c888ca1948a098c00c0388986c8a984318c431112382224686820bf772beae1e179fde13f67f3c3976e0795e5e7a164e771902ea1f2188637ade4bbf9fe4fcf4fd5e21fa71142733149f7d51a3c3dcfe3f5a4fbc0a318004d3b779f8fd692059852f1c40b47985394fadf059ccfc05dea27c4549c90482f57945663f12f4f6d3729d4449e9148b1188fcd304507ce027827c9ed78afd8ebf957eae45a2dc6413957c5615acedfa3afd5e77957d6c2506c7ff87e624bdf10034104804c0319bdb5a0f858f4e4e2c5c38dc91800afa41f2b41f844f5eb98beb1978f45d18faa2d3ef108d68efb0fd3e4fc2779f546b58fc3dd24f0a7da545adbc7884dedde7e3f4f97e153c710f30faf577d4b05ac5c86bd1977b7ad5ecbe336909ddf809a62f6aa4fa9031d83c20abdeb3c9e93f842edc78603af1c8e760e2c60c533d0463c0600c062663010dc235c130d8230610c868e1401903d75e5230e209c40a1080082ef91b0bc723d25f4d9ef544d7252cf41ad364c105571e25b143d39e4c1e4d344e5655f253060121b118379c93ecf5fc32e4d4998beb4c01cbb44ff27d30d32c35d73e498640fcaec9c4fa772b374e527b2e5ca483115fb8f479e7b6ca4f6aad3ba58aa5ababab9347c50524744c74ea3a3df0f22824ca62058b0d505144290a6321a314c215b9f720e5e75dbef5c5d72d44f31d4342e5c144954f2e2f3be5c2e5d2c5e4a493568454f060121c11c37ef3d95f7af2cba9527b17acab0424c33f5297336beb1aacc8b52b418f872a4287ee5daff2210083b0c0122a814901c2c02c1e71f0a33)) (wlb 0x18188e449703c8c21ee8dfb704322762a758acdc1ade829d764357f7eb4fc94f79a92741e44f1e18b1236591c31611354a1cbb7030181c13490a39100cc291313a321a1f4c0e96f88070e7569d6edbcf29b5a5932dc827696696e585819c0933b345b4f27edf2dcf21b30b7acacb232028c68c308ab11d3d34e7ebf9e26cd193f444df5647e38704601235979383eff1f9f6581fce9d4080088d10841c84884510de275a74ecf3c9b659727227352784e41075c944d0b9f9f273c9a427a289863c9a620c3fbd7d797cbea0bdbc8091f4c7ef4f38aa95f4091dba02821330706461b988c9635031862c0181916f82619099ab12906859df66645bc772ef692120dba4e145af3bb7a3d4ba8f3151aa3bd1de9de656e83d86f2b603d71881ce448706f68cf86f3087532709dbb10d936c921d0c5a4f54e943ae4d41241bc2f444661cb2637c3c06363206134902124c263426a62340b10fb5a9e4721263df2658fc7cf3391a865c9504509dc89160cf5a33f32c5083a664f09ed8c41b99948c980289527d34da5075e6581882444083ea2d8bef8c9fbdac679818a890088f59c5abe493022150b735a9e4721323df2658fc7cf3391a865c7a7910960bcab90c62175f5e5f7ec7a1799828e734811e9e4e526722929e05503e543af092b84de32fdf269f7aac001aca9269f7d8fca3420fa4c2978e21075f2e3ef0a11c0081928987df1c79d03c451054208125381806f0147419227838043444124678243424a4224089ab92620f6f07c72fbf03d9fbe1c003394671a3d1f1d0892a0204d0c8621be5504a06660e24c256308d72983c194306923015b04c01130b0a5029e1c3830e7e7af9f653d3f9cc9fb64e97ae9ef972408b79febd99fc9e782f53df1fcb89c79e7d23a23c07182d7386b20778456fe18658ac040a28d07437c28763c7cc491819999028e1b2319d321a1919e3848dfc71d9f28a91c12641608c183837398142a87212f046130304307fe3d)) (wlb 0x312282091ca67df27ce4e78d4d883d156263e7a6edc4c202afee13f1cc18ae673a210231ce535a14208104241306faa53df9c13e6750467110d8e2724c712c7be00057142714d44110d3ee7501dd340fe3b925685a8aa9628a4834cccabaa0311bcac40bcd48a0ccc604464985474501c8ce4971420fcfdfc3e416022cc9b98311f24e70667ec8ec5a3f4f672e1931f087299c2c15828914190828041b2c88474130524440922f9d6586e942044aec8a125f2018514703c1bd749b2c6e4fe8a497e442e54ed271e7e908f680404452294b92da3e5c388af2a17)) (wlb 0x31229e096be9ccf09e922621a709d1324ca713e02bd23c1873da768427c3463e11913e4a85698a789a808f3249a7821fca49099a40a251fcca61143a4a621c4574fdbe714f89d27004c549c93449ab238a4983c041020288a73f739d2874c9e10fe8be34f84bbe9e67c27d270c9c27a2722653d27a0af489ec1873ed3ca792d21dc9e07d43ef2d148c3cd90cf05e00f140de580f087852c4f142682487ade0cf0c5842787903ca0e3d7c1d909f934798a789a80c493249a786aa4027e6451a804223f994c28df51a8281461f4ff13f268f314f1349800c49324a35520a6fcc8a350084473ee6746fa8d4140a30fa7fdc0c391dc40fddcf7877a2479318775d1c0bb9c0b1a21e128aef041f7b776fa70782c338833fd0e44b1870491bc81348d89b0189ee48fb67be798f5cfc7aee326a446cf64facf9f5aee251fc67217cef347c5e36cff24de30111c4453577bcf2c8215f109e73c022c2a59415a2148e2196928883537dd4a6c877ee629e26a0479924e61808f6248fa224afa7b9a88e3eba50369ae536fe14f4c53c4d409139924e6183fdc92b71b9a7b9a9d28184cf7824c85eb136374ae5234485ea907af2e4e85cf923248fd5434bcb0c2638bcb46d4571529a120baa49979185cfc91c893bdd364bcb85f2fcb44f946c147ea1c324bc29c05947664bc473f90a67f232766ad1e5c3756ee449617cf2103d783021be2f1be7964bbc83318002818012400a6f79e59043c8082033a1a86f9d0c04e8d1222f0e02010390942d0d1a244287940a0fb94bd453933384e805348b4d127ec34d1d70992508490b95dced3a7260712dd15188448a02e49012243d0a9e05e41168c12a32c498224cd03192f4d3fc94f4c49e26a019944e6494c21fd5d5e26293b71b993dcd4e9381c4af244311c14864049d202446090922252469024040105181271846390d26910cd0fe538f5a5b2f18df09dd12e28fe8212749097572e7e4119f91265dd05f4bcb86837cb0182805201a3407024f688a3cc6d8e69861465c2893e3010511136381bb226c8e99c6c189d2184e1822af1b354c8d1f3818c97a1266c7037642d91d63918b51184e89778d9aa64c9b9c0b54b8d362cae0b7e588532d4b0af1732a11bf4535d96f25d45338602bed2d968637c276a360a4721135221b1523d8fc42c7e222766a0beda5c340cefc88e247d463e26681cc4af89c9a708e44a2c77394e8fe1748f31085c330b00d0311198866606061983851031c422361999858f0d0b38414a52c98ce09a80889a6449a60c13fdbfd1d72253f05c5739cd353fe3a907721efa754d3fc94f4c49e26a0489cc92730c21fd5d5e9276e37327b9a9d270368ff2a49))))))) h (by decide +kernel)
private def ziY:=tree85 d (rL8 [qhz,qjf,zsd,qLm,qQ1,qqw,quc,xiP] qhz).get (rL8 [(uAx),(uBv),((fun t=>jU (t%268435456) (t >>> 28))),(uDM),(uYz),(uLf),(uDQ),(uGA),(uEK),(uSO),(uAt),(uBW),(uHt),(uIU),(uAU),(uDd),(uHu),(uSG),(uHf),(uEt),(uIm),(uG8),(uDm),(uAG),(uKf),(uLD),(uCQ),(uPv),(uDn),(uDv),(uSP),(uDq),(uOF),(uR9),(uNz),(uUy),(uOB),(uSa),(uCN),(uW),(uaF),(uAP),(uUs),(uEA),(uMT),(uJk),(uOr),(s 3 9 29),(uFC),(uFf),(uCt),(uHi),(s 4 9 27),(s 3 9 30),(uEr),(uIc),(uY4),(s 4 10 21),(uE2),(uBz),(uYc),(uSb),(uNt),(uXw),(uIu),(uEd),(uQ1)] (uAx)).get (uAx) 7 3 7
private theorem uCrJ {c:Context} (h:known c (follow (follow VEC.get 56 true) 56 true)) : False :=
 Gap74.udq (d 4 (d 84 (ziY 0x154d18d90487f7c1eebf5a479f671fa702b41006f58d6dd261317e7e787b9bcfe91efb38fd3815a0804f3f39d6dd261416f2e5993896412a64a07c992c26d8978247182c2717d31f2e513a2529d89a60e124362182e49915e27e750aed47cc80aba235554a3613a1e13e2172a5a42223f5551655335ea262015eafde5615c95c2b01c2915a15c89aa2f09fc42a8d5431d7b2b65a96f1581d14e316914cf079c8ea219220e8d6f47784da914def3c9f2e1393ecf0c3048f2209020a8d7347984da914f0cb3ca72e1492e3d901c3f7c0e6ef219e1dcc90008a4011fca12ab8881291f812f75dd8179b24bc972c949c45a21d9b5a4b3605615bd0bdd9d95978f87a35a523520e4033a2502e3a7f07cf5767c98d1e3ca37c7ab0e2d58b2df7c1972e489008bf680a334361e82e37ef431c1266d2ea2e522ed17a82eb5604047b1efcea8fa8bcd3661b0af817f6ddac2e2b25f6b25f8b229478ba3ad97d680a4a6e8212b9acd64b5a0d14a81f90f1c80efdf039bbc867877324002080469425500c440409a190ac17b44360c16835623364c3c8c033623222c36362c5303b0a87fba1ed962e571e14d6a3590aeee41cd0bc5a56ed6d6ae82813d510411a1b0dc171f2c5cae394cd68ad665777319c2f22ab76b6b575284ea10409a1b0d817829058c2426322362023c5610607727fbc9e13e49f09e13909e84f1cc6211fc705a13940b631967ec9eca66682613c0811a19120178398fe05908eedd1e03741009dceaf0786f680ec29fae4e13df82fc8cb7010ca1db229142e3662704e8a492f9dae0430d867246fa06dfc640214d14c11a201851468380b92575a615f6c9d41717d6952f4d268e491d5529247cd970bc5d411ee898642fb7130b0fe76383f594cbb2c9978a2f304d64a2a33e3aa482f5938a843215c4f856190f3cd5088904f00a8410a6ac2378b02513c23c30202e61f5e4177d36b05721153e1701187b7ac82f4a4b1625f2082243a1b82e5b4c217e27417ae897a85322a82e1021afeda852a4ba4492aa10b8474c6e453a7a127a8474ea413840417f3e9d49c9275026108fef88641f885a34bcb0bebb51df5368eb11c810bd7964e82f6ed5a8f417b166d48681bb0a00808520b0e4661203006030da7608583209058232a0101657886c1796d073a0babd2ba645c68f18468a428002fa9528e5c1466a442e05f107861a7e36b17af2b428b59465959fa0df2d112d2120fd702b09cfafa627af25e4eb4ce2a26534f9f26924d65a249a042b07f3f6c875e1b4992f1252cf1a5357300c06a442405c23c308114944624c7822e46844260a10c848a24381201e8114944624c7822e46444240c10c848a24381201e8114944624c7822e46c44240a10c848a3e1100e57) (ziY 0x340f12641fdf279afd691e7d9c7e9c0ad0401bd635b74984c5fabf7959570570ac070a456857226a8bc27f10aa3550c75ecad96a5bc56074538c645a4539f17c74768c393123d1b6fc77c3662ab7df3e4fac3833385e23df9e6762bc5b7d85a28af88dda3d8285aa8f00b5958595940c041fda07083877f7e278ddf24cf87bcd4c105104497f9619650c1224a0587fe04bdd77625e2c92f25cb252711688766d692cd815856f42f7676565e3e1e8d6948d483900ce8940b8e9fc5f1d5d9f263478f28df1eac38b562cb7df065cb9224022fda028cd0d87a0bdfbe238a16472591443a2c0e47e39066fb9c8742338547be4070ff7f13e3bbf2667e1f7cda7060d18328dcb872e40404066c9a06677da76b9bc2fdd745b5e5ed78eb8141745462bdaed74ba20900e02e2e0300d0b8780beda66709f74d12d393b4de71302026896769b4d268d2684808f344a648300d0c8800b8bf7c47142c8e4b22887501c99e827dce43a8827f098284d0c8640bdf451268f2f35f946921c89aa318024d36d8de7e3f5a5f850739a3e2f1b6c864882f2934a38a8b363bde7964bf84e6fd720907f7c9e6bf5a479e99e7e001f028f821fd635a15a4c2a35c387ef89c5a7f21ae1dcca01148023f9425571102523ed22b3c5e3679510c9106f1ade9e9b5229bde793e5c2627d7cf2745715ab50a886388ba9e8292290a00d4a852adf502e11f01f152b645812e69961d09025c2f5126db50b9e47664c9275dbb8414668683b05e33f024798a789a4c0062499248f8000cc8e325160842239f733a21d481c19e45c48e590e8edd3c6e82013b9d5e0e18e2d)) (d 85 (d 52 (d 7 (uAx 0x408a4a2663c325237221204086424d2511) (uAx 0x408a4a2663c32522105221204086424d27)) (d 87 (ziY 0x42a18e1dcf7877a0ac3a3ba3b6ef254015711477438870605dedddbe9029ec618db1927062420068644e05c90387861f5c04f1088985c0c24c241505f0b105ab83af97237847002064a261f7c71e20788a20a841024a703105f33385f0e3ce1ead7dbf9dab65f2466e9c5a9724242eae568eace63e670e99d5897a4a48e0e3ce4c4b51f00b99944b4be0dc880809c164fc931198e8f43a39008042b04174dc7276397e5a237c2b82086992a0980fa1a7ea1fc91d14530c3e224354bdfb621001c33303c2c1042c241805c607ebc027c618c1f9c241044c281905c7b08bf398b0bf7b2ea54da3ac5820451b6a4d47b9bb16ad5a2448408473911243c49cf9d197e79711bec600238983e1a7c8fd6842000019042c47dfdbc21d02341c39f1e0c41466c281c05c387c515e5d11d774ea51488f9aea9d2a47e1c294120c42b45c71179711ddce9120e6ea7291e109298442143ca1d) (ziY 0x319d843c48e2f1fa78c11e23f3e33207d68d511447888f446a328a8c9091465970c91e12711ea208fbd465b38bc6262a41eeb1eaf10479f40a4e059388c1a22844175463109944a2502e8b15081bc0e87fba3fae68f0d1f7e29434368c48aefda5ed07327b54fa5a34d189a1887e4d1e115e8dc65cc641f0211340a2974682f3fe483cbd93ebc3cf51833604dac160024ba58c8576f5906841f4c10b51f3f59e3e7e8c07b68cdae07078851a69a0342bdb3e3d01f282174d30d9f7fd780ec7d4f81854382e3962111c62be948bdf409c4ffffecd993efca96e5c59fb063821f7f42958b2099ef24bac81ea85fdbf365f57e17df5fce0bf17e17c6bf3cbe58b2ee17e8bdb1ee5c51b2fc5f0bf17ee2438f8bd3082121d15417c60ee9e5f213b3e5c91cf1127183090064a291340f80f9f275ca7502799309a843288831094e88e0bfdac2278781b1447123904a37f3a9c607423384af3e75e35fe07efcfd308b518c0051f4361fb2cb2c1354d31054efd40fdb66f93e756875d31e7d33e05c104b94c91d04fd71c81d140036c9870ebfe3b22b717efa0eac4b36f8102a89890249b97065cb9124099a028cd0d8740b904c0a8310f00c0e22880c2a0480b0e418a684306180661a9024106ae7d44ff793ca7c13e13c27213d09e398c423f8e0b42721701f18cb3f64f6533341309e0408d0c8920b8f610774f9f97c60fcf3934a6cb35800319ce926abc6b38d0827a5243071c7276397e5a237c2b82086992a1280790d3f50fe48e8a23f04c326ff19f397ce5c8de88023290f0f7a66a8ac4c206dce28d5a071723907012620f444e02138440d268a1c6046711cce240710888046188c8446bf1b087aa1018530700c761b098488c1b00a05660904824420a03070140b0984522b9103d69f007c647ec30d5cb3ac4a96f00042d16040cb38e45bcb2083f103167c3b387cfbec5f5d6754466bc001169e110d1532c12cb2083f5010468683505c458a225139204c834a11c1565efd2ba27de27f7ec3d5c5072abf0f0f163764eb63687ebc0ac2f9f2f2f2f4730e2e47244663e9e5ded2a30d81bdf80d27ee16b68ce160b00c868c200b0f6234e86c14e78472b2bb104561c797b22024353282861728a98105679a80904a80948a0ab2e242cca040a89444a27aa902212fe3eed83efa39facb7820a24863000a20fd863964abe808234321902f8b0b00408ac841054c2c66c50506ba20b2a28c4444ca101c22241a2ee3d95804dc7b8ec0e439c2a6a10573f3fa6ee953260726941c82851ce79caa5546853f2820adf50fc6b62bb5e2bce3b5baaf15a2eaba2d5b9eae8b0b72da7a2b81a15a65a25a967d79eae07caf2bc2d0b3e5a80c10024423002e1c68ec0f97f3c9f4e29a0b4e982b2c58273448a261b3f47c123e93d60cd5aa81eace3cf2f7ab62a794852367c48980dbd15214501f712a061243a1882f1c4094542c66d0c024262220608c4444da4244132bf84f5781e7c23915c6d11047684a5295c80faae27f5c8139e4f6c77389c437c8c22e3459ea088df1ec76e54a45c204e8f5e1e29e4d))) (d 100 (uQ1 0x27edf3827cce9380262a4e4991f12ac8e2926240242080a229cfdce74a1d34) (uQ1 0x13f6f9c13e67504c549c9334fcc4be2890099122981c27010d394e14a1d34)))) h (by decide +kernel)
theorem uCnl {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42:ℤ}
 (r0:weu x28 x10)
 (r1:wdV x28 x10)
 (r2:0<=x29)
 (r3:wpb x29 x28 x38)
 (r4:wk6 x29 x28 x38)
 (r5:wdf x30 x10)
 (r6:wuj x30 x38 x28)
 (r7:wqZ x30 x10 x38 x28)
 (r8:bZx x31 x38 x10 x8)
 (r9:weu x31 x22)
 (r10:wzr x32 x28)
 (r11:ze5 x32 x28 x8 x25)
 (r12:wyq x32 x28 x8 x25)
 (r13:zkP x33 x8)
 (r14:wdH x33 x32)
 (r15:wye x33 x8 x32)
 (r16:0<=x34+x42+x2)
 (r17:0<=x34+x24+x3)
 (r18:woR x34 x42 x2 x24 x3)
 (r19:we7 x27 x11)
 (r20:web x27 x11)
 (r21:we7 x8 x12)
 (r22:weQ x23 x41 x13)
 (r23:weQ x2 x3 x14)
 (r24:we7 x5 x15)
 (r25:we7 x6 x16)
 (r26:we7 x4 x17)
 (r27:we7 x15 x19)
 (r28:web x15 x19)
 (r29:web x13 x20)
 (r30:we7 x16 x21)
 (r31:web x16 x21)
 (r32:0<=x8)
 (r33:0<=1+x25)
 (r34:wnY x8 x25 x35 x40)
 (r35:wik x8 x25 x35 x40)
 (r36:weQ x38 x35 x23)
 (r37:wed x38 x35 x23)
 (r38:0<=x28)
 (r39:wdV x28 x38)
 (r40:wwq x10 x26)
 (r41:wyB x27 x29)
 (r42:wgY x40)
 (r43:0<=x42)
 (r44:who x35 x9 x0)
 (r45:wiS x35 x9 x0)
 (r46:wed x1 x9 x24)
 (r47:zkw x38 x28 x10 x8 x2)
 (r48:whw x30 x8 x2)
 (r49:whN x35 x23 x8 x2 x22 x1)
 (r50:wdf x36 x33)
 (r51:wiF x36 x3)
 (r52:wkO x37 x34)
 (r53:0<=x23)
 (r54:who x27 x11 x0)
 (r55:wiS x27 x11 x0)
 (r56:jOk x8 x28 x26)
 (r57:xek x28 x26)
 (r58:0<=3+x3+x26)
 (r59:0<=x36+4*x2)
 (r60:FCt x8 x26 x2)
 (r61:0<=x41)
 (r62:wnn x5 x26 x8 x2)
 (r63:wqo x5 x26 x8 x2)
 (r64:wlJ x6 x35 x23 x27 x8 x2)
 (r65:wmP x6 x35 x23 x27 x8 x2)
 (r66:wki x4 x35 x23 x3 x8 x2)
 (r67:wk9 x4 x35 x23 x3 x8 x2)
 (r68:wj1 x7 x35 x23 x41 x8 x2)
 (r69:wjW x5 x6)
 (r70:wdH x23 x24)
 (r71:wdf x23 x24)
 (r72:wdH x40 x0)
 (r73:wdf x40 x0)
 (r74:zjT x27 x37 x35)
 (r75:wdH x41 x42)
 (r76:wdf x41 x42)
 (r77:jay x26 x37 x8 x9 x35 x12)
 (r78:wed x23 x41 x13)
 (r79:wed x2 x3 x14)
 (r80:wdV x5 x15)
 (r81:wdV x6 x16)
 (r82:wdV x4 x17)
 (r83:wdV x7 x18)
 (r84:qoJ x15 x19 x16 x39 x18 x13 x20)
 (r85:xqJ x16 x21 x15 x39 x18 x13 x20)
 (r86:0<=-6+(-2)*x26+x27+x37+(-1)*x8+2*x12+x2+(-2)*x39)
 (r87:wmN x22)
 (r88:(0<=3+(-1)*x33+(-1)*x3\/0<=-4+x33+x3))
 (r89:(0<=1+x4+(-1)*x23+(-1)*x3+(-1)*x8+(-1)*x17\/0<=-2+(-1)*x4+x23+x3+x8+x17))
 (r90:(0<=-2+(-3)*x2+(-1)*x8\/0<=1+3*x2+x8))
 (r91:bZV x15)
 (r92:(0<=3+x14+x16+(-1)*x23+(-1)*x37+x26+x39\/0<=-4+(-1)*x14+(-1)*x16+x23+x37+(-1)*x26+(-1)*x39))
 (r93:zvb x40 x9 x0)
 (r94:bZa x35)
 (r95:FZ0 x27 x35 x9 x11)
 (r96:(0<=-3+x5+x15+x8+(-1)*x35+(-1)*x40+x9+x0+(-1)*x26\/0<=2+(-1)*x5+(-1)*x15+(-1)*x8+x35+x40+(-1)*x9+(-1)*x0+x26))
 (r97:bZV x21)
 (r98:zeo x8 x12)
 (r99:bZa x14)
 (r100:bZV x20)
 (r101:zga x2)
 (r102:(0<=-2+x28+(-1)*x10+x22+x15+(-1)*x26\/0<=1+(-1)*x28+x10+(-1)*x22+(-1)*x15+x26))
 (r103:xiN x19 x8 x2)
 : False := by
 have r:present (jYu x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42) VEC:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r52,⟨r53,r54⟩⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,⟨r66,r67⟩⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩⟩,⟨⟨⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩,⟨⟨r84,⟨r85,r86⟩⟩,⟨⟨r87,r88⟩,⟨r89,r90⟩⟩⟩⟩,⟨⟨⟨r91,⟨r92,r93⟩⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩⟩⟩⟩⟩
 exact (xt7 56 uCrH (xt7 56 uCrI uCrJ)) (load r)
theorem uBck {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r31:((zl%2)=zF))
 (r32:(zs>=0))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r37:zHk zT zk zi)
 (r38:qbi zpi ze zR)
 (r39:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0)))
 (r40:zTW zo zg za zR zth zm ze zi zQ)
 (r42:(zyy>=0))
 (r43:wkM zg zyy)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r62:(((zg-zyy)%2)=0))
 (r63:(((zR-zT)%2)=0))
 (r64:((zX%2)=0))
 (r65:((zY%2)=0))
 (r66:((zU%2)=0))
 (r67:((zZz%2)=0))
 (r72:((((-((zX/2)%2))-(zY/2))<=zw)\/((((zZz/2)-(zY/2))-(((zg-zyy)/2)%2))<=zw)))
 (r73:((((-((zY/2)%2))-(zX/2))<=zw)\/((((zZz/2)-(zY/2))-(((zg-zyy)/2)%2))<=zw)))
 (r74:(((-((((zX/2)+(zU/2))+((zR-zT)/2))%2))<=zw)\/((((zU/2)-(zY/2))-(((zR-zT)/2)%2))<=zw)))
 (r101:zEH ze za zh zo zyy zg)
 :0<=(((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(1*(za%2)))+(7*zi))+((-2)*zb))+((-1)*zR))+(2*zH))+(2*zw)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq11:ℤ:=((zl)/2)
  let zmx12:ℤ:=(max (0) (zth-zdq0-za-0+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zdq14:ℤ:=((za)/2)
  let zdq15:ℤ:=((zg-zyy)/2)
  let zdq16:ℤ:=((zR-zT)/2)
  let zdq17:ℤ:=((zX)/2)
  let zdq18:ℤ:=((zY)/2)
  let zdq19:ℤ:=((zU)/2)
  let zdq20:ℤ:=((zZz)/2)
  let zdq21:ℤ:=((zdq17)/2)
  let zdq22:ℤ:=((zdq15)/2)
  let zdq23:ℤ:=((zdq18)/2)
  let zdq24:ℤ:=((zdq17+zdq19+zdq16)/2)
  let zdq25:ℤ:=((zdq16)/2)
  exact uCnh (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq11) (x12:=zdq13) (x13:=zdq14) (x14:=zdq15) (x15:=zdq16) (x16:=zdq17) (x17:=zdq18) (x18:=zdq19) (x19:=zdq20) (x20:=zdq21) (x21:=zdq22) (x22:=zdq23) (x23:=zdq24) (x24:=zdq25) (x25:=zdq4) (x26:=zg) (x27:=zg1) (x28:=zh) (x29:=zk) (x30:=zl) (x31:=zm) (x32:=zmx1) (x33:=zmx12) (x34:=zmx2) (x35:=zmx3) (x36:=zmx5) (x37:=zmx6) (x38:=zmx8) (x39:=zo) (x40:=zpi) (x41:=zs) (x42:=zth) (x43:=zw) (x44:=zy) (x45:=zyy) (x46:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   wug
   wuf
   zdj
   om2
   om0
   xHa
   qxH
   qt8
   om2
   wyp
   wyp
   om2
   om2
   om2
   om2
   zsg
   zaJ
   jBt
   zE7
   zsg
   zaJ
   (by clear * -;omega)
   jBt
   zE7
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   r28
   (zlN r31)
   (zgp r31)
   r32
   (wyN r37)
   (zEO r38)
   (qHX r40)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (wjI r60)
   (zht r61)
   (zfZ r62)
   (zfZ r63)
   (ww9 r64)
   (ww9 r65)
   (ww9 r66)
   (ww9 r67)
   (xnk r72)
   (xFM r73)
   (by clear*-r74;omega)
   (qxn r101)
   (by clear*-r101;omega)
   (jgU r101)
   (by clear*-no;omega)
   jrn
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zRj
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   qFT
   (by clear * -;omega)
   (by clear * -;omega)
   zlm
   (by clear * -;omega)
   xLb
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx9:ℤ:=(if 0<zg then 1 else 0)
  let zdq11:ℤ:=((zl)/2)
  let zmx12:ℤ:=(max (0) (zth-zdq0-za-1+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zdq14:ℤ:=((za)/2)
  let zdq15:ℤ:=((zg-zyy)/2)
  let zdq16:ℤ:=((zR-zT)/2)
  let zdq17:ℤ:=((zX)/2)
  let zdq18:ℤ:=((zY)/2)
  let zdq20:ℤ:=((zZz)/2)
  let zdq21:ℤ:=((zdq17)/2)
  let zdq22:ℤ:=((zdq15)/2)
  let zdq23:ℤ:=((zdq18)/2)
  exact uCni (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq11) (x12:=zdq13) (x13:=zdq14) (x14:=zdq15) (x15:=zdq16) (x16:=zdq17) (x17:=zdq18) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq23) (x22:=zdq4) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx1) (x30:=zmx12) (x31:=zmx2) (x32:=zmx3) (x33:=zmx5) (x34:=zmx6) (x35:=zmx9) (x36:=zo) (x37:=zpi) (x38:=zs) (x39:=zth) (x40:=zw) (x41:=zy) (x42:=zyy) (x43:=zzd)
   om5
   wqp
   wri
   wlh
   wrq
   wog
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wrx
   om2
   om0
   zkA
   zzX
   zjD
   ziP
   qqt
   om2
   wyp
   wyp
   om2
   om2
   zaJ
   zE7
   zsg
   zaJ
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (zkD r21)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r28
   (wuc r30)
   (zlN r31)
   (zgp r31)
   r32
   (wyN r37)
   (wzt r38)
   (zjg r40)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wnT r49)
   (wjl r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (wjl r60)
   (zht r61)
   (zfZ r62)
   (zfZ r63)
   (ww9 r64)
   (ww9 r65)
   (ww9 r67)
   (xnk r72)
   (xFM r73)
   (xgM r101)
   (juG r101)
   (by clear*-no;omega)
   zJz
   zRj
   (by clear * -;omega)
   (by clear * -;omega)
   zQ2
   (by clear * -;omega)
   zdw
   wy4
   (by clear * -;omega)
   zof
   (by clear * -;omega)
   (by clear * -;omega)
   zta
   xLb
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zdq11:ℤ:=((zl)/2)
  let zdq14:ℤ:=((za)/2)
  let zdq15:ℤ:=((zg-zyy)/2)
  let zdq16:ℤ:=((zR-zT)/2)
  let zdq17:ℤ:=((zX)/2)
  let zdq18:ℤ:=((zY)/2)
  let zdq19:ℤ:=((zU)/2)
  let zdq20:ℤ:=((zZz)/2)
  let zdq21:ℤ:=((zdq17)/2)
  let zdq22:ℤ:=((zdq15)/2)
  let zdq24:ℤ:=((zdq17+zdq19+zdq16)/2)
  let zdq25:ℤ:=((zdq16)/2)
  exact uCnj (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zY) (x5:=zZz) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq14) (x11:=zdq15) (x12:=zdq16) (x13:=zdq17) (x14:=zdq18) (x15:=zdq19) (x16:=zdq20) (x17:=zdq21) (x18:=zdq22) (x19:=zdq24) (x20:=zdq25) (x21:=zg) (x22:=zh) (x23:=zk) (x24:=zl) (x25:=zm) (x26:=zmx1) (x27:=zo) (x28:=zs) (x29:=zth) (x30:=zw) (x31:=zy) (x32:=zyy)
   om5
   wlh
   om2
   om2
   om2
   zaJ
   zE7
   (by clear * -;omega)
   zE7
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   r9
   (woA r11)
   (ws1 r12)
   (om9 r18)
   r28
   (zgp r31)
   (wyN r37)
   r42
   (wmV r45)
   (wkB r46)
   (wj8 r47)
   (wnT r49)
   (wjI r56)
   (zk6 r57)
   (zgB r59)
   (zht r61)
   (ww9 r66)
   (ww9 r67)
   (xnk r72)
   (by clear*-r74;omega)
   (by clear*-no;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq11:ℤ:=((zl)/2)
  let zdq14:ℤ:=((za)/2)
  let zdq15:ℤ:=((zg-zyy)/2)
  let zdq16:ℤ:=((zR-zT)/2)
  let zdq17:ℤ:=((zX)/2)
  let zdq18:ℤ:=((zY)/2)
  let zdq19:ℤ:=((zU)/2)
  let zdq20:ℤ:=((zZz)/2)
  let zdq21:ℤ:=((zdq17)/2)
  let zdq22:ℤ:=((zdq15)/2)
  let zdq23:ℤ:=((zdq18)/2)
  exact uCnk (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq11) (x12:=zdq14) (x13:=zdq15) (x14:=zdq16) (x15:=zdq17) (x16:=zdq18) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq23) (x22:=zdq4) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx1) (x30:=zmx2) (x31:=zmx3) (x32:=zmx5) (x33:=zmx6) (x34:=zmx8) (x35:=zo) (x36:=zpi) (x37:=zs) (x38:=zth) (x39:=zw) (x40:=zy) (x41:=zyy) (x42:=zzd)
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wug
   zdj
   om2
   om0
   om2
   om0
   wyp
   wyp
   om2
   om2
   om2
   om2
   zaJ
   jBt
   zE7
   zaJ
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wum r21)
   (wjR r22)
   (qqs r23)
   (wzG r23)
   (wjo r24)
   (zgC r25)
   r28
   (zlN r31)
   (zgp r31)
   (wsT r37)
   (wzt r38)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (qOg r61)
   (zfZ r62)
   (zfZ r63)
   (ww9 r64)
   (ww9 r66)
   (ww9 r67)
   (xnk r72)
   (xFM r73)
   (by clear*-no;omega)
   zzT
   jy9
   (by clear * -;omega)
   (by clear * -;omega)
   zof
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq11:ℤ:=((zl)/2)
  let zdq14:ℤ:=((za)/2)
  let zdq15:ℤ:=((zg-zyy)/2)
  let zdq16:ℤ:=((zR-zT)/2)
  let zdq17:ℤ:=((zX)/2)
  let zdq18:ℤ:=((zY)/2)
  let zdq19:ℤ:=((zU)/2)
  let zdq20:ℤ:=((zZz)/2)
  let zdq21:ℤ:=((zdq17)/2)
  let zdq22:ℤ:=((zdq15)/2)
  let zdq23:ℤ:=((zdq18)/2)
  exact uCnl (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq11) (x12:=zdq14) (x13:=zdq15) (x14:=zdq16) (x15:=zdq17) (x16:=zdq18) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq23) (x22:=zdq4) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx1) (x30:=zmx2) (x31:=zmx3) (x32:=zmx5) (x33:=zmx6) (x34:=zmx7) (x35:=zo) (x36:=zpi) (x37:=zs) (x38:=zth) (x39:=zw) (x40:=zy) (x41:=zyy) (x42:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   om2
   om0
   om2
   wyp
   wyp
   om2
   om2
   om2
   zsg
   zaJ
   zE7
   zsg
   zaJ
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   (om3 r14)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   (zlN r31)
   (zgp r31)
   (xcc r33)
   (zOA r33)
   (wsT r37)
   (wzt r38)
   (xI4 r39)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wjl r55)
   (wjI r55)
   (wjl r56)
   (wjI r56)
   (zk6 r57)
   (wjl r60)
   (wjI r60)
   (qJ2 r61)
   (zfZ r62)
   (zfZ r63)
   (ww9 r64)
   (ww9 r65)
   (ww9 r66)
   (ww9 r67)
   (xnk r72)
   (xFM r73)
   (by clear*-no;omega)
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   wjV
   (by clear * -;omega)
   (by clear * -;omega)
   zzT
   (by clear * -;omega)
   zof
   xLb
   zRj
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev zTd:=(uD 0x17d03a)
private abbrev qVA:=(uR 0x809047422240574221)
private abbrev qNS:=(uAA 0x84904a25554221)
private abbrev xtC:=(uAy 0x4010a020854)
private abbrev xN7:=(uAa 0x79efd34a12784c2479067400abe679)
private abbrev qX0:=(d 65 qNS (d 66 (uQG 0x3f892282982aae5889a9e8f4849) (uEM 0xfcbf49228219e0aab96226aaf4849)))
private abbrev xR1:=(d 66 (uZT 0x3f2f8c2508ba5fac004891ea79) (uCU 0x3f5f8fc6128462697eb00122ef9))
private abbrev jIN:=(uSm 0xcdfbc114154bf9600090bbf1)
private abbrev qsE:=(uGX 0x3047909d0a14281ba4)
private abbrev qOW:=(d 66 (uIg 0x5f9c90a0487c254b4a9c34751f04841) (uF8 0x17cdf5c90a0414cf84a969538695f04841))
private abbrev qMe:=(jU 8524432 0xc3dfe3fc3970e2ee50211faf065d0d1213f9)
private abbrev xTu:=(uOx 0xc9e319ce8e03f20104700a3850240)
private abbrev xqX:=(jU 6396429 0x7ecfc4f9c002e3ddfab5041b931)
private abbrev xlQ:=(uAy 0x40b0a020854)
private abbrev xSm:=(jU 8520085 0x1fdbfbf0b1b0b6b060623523a17871b43532b2626632179)
private abbrev qVl:=(uE 0xa24540405b)
private abbrev xPu:=(jU 6365833 0x1e8fe360019fca084e1)
private abbrev xs6:=(uAy 0x8028d820854)
private abbrev jKz:=(uCm 0x7c8fc66ff5fd8f862c1b3081119f2e4cfd972650a278f9)
private abbrev xQ9:=(uF 0x687fb7f3f865866d8412658feba67d9769249f9)
private abbrev xMH:=(uFk 0x2f83fdff1bfcb1b0b075b060623517a17871b432b5b2626632179)
private abbrev xAK:=(uBb 0x2811043a8486a0680844884)
private abbrev xrD:=(uB6 0x18d0498cb10917c44a24)
private abbrev xqi:=(uF 0x7f5d9618e3f805e97e002391588258f683ba855)
private abbrev xOm:=(uBK 0xdf8dfd77f4d8371866d88211f85c1f78e39e85d365fa6a28b8e5f9)
private abbrev jeX:=(d 79 xs6 (uHt 0x3f85fcfed63616d60c0c46a5e8bc38da19583a59313319179))
private abbrev xvA:=(d 66 (uNp 0xf7d71481019a2b29a7933f9) (uKm 0xf7d7cf14810089a2b29bb3f9))
private abbrev jnx:=(uSK 0x1b7e148101932b169bb14bb9)
private abbrev xFZ:=(uCU 0x46df8fc2509ce5200bf4f104f9)
private abbrev xUR:=(uE5 0xf9364efe4d861867861ec2085f9659e86d2489f9)
private abbrev jbq:=(s 5 10 9 0x85422040802c205100882b)
private abbrev xBo:=(uDh 0x43d26201f8885281)
private abbrev xOj:=(jU 7410322 0x2e6a6feeb5ac0bd8843789879fc8f5289c3d)
private abbrev xDS:=(jU 6357640 0xc1d07f50019c5020b)
private abbrev xqg:=(uF 0xeec7fb7f4d861867863d84117e59679f68da492f)
private abbrev xW2:=(jU 4266762 0x78d6fcc00e7c8219eb1)
private abbrev jvF:=(d 4 xW2 (uHW 0xc180b582414559c241))
private abbrev jz2:=(uA7 0x8534e0481)
private abbrev jCN:=(jU 5284490 0x114473f938e85da5fe2)
private abbrev jeK:=(jU 5280527 0x1d14a0df0f810184c271191e371e)
private abbrev xCi:=(jU 5284490 0x10c873f938e85da5fe2)
private abbrev xRz:=(uF 0xebc7fb7f4d8618698f61045f9659e7da369249f9)
private abbrev xIM:=(uU5 0x23c18439fa0e41734bc2)
private abbrev jqo:=(uU5 0x22c2150dfa0e41734bc2)
private abbrev xMZ:=(jU 6359574 0x1673b15d1ebfb7e9444416c474985c34343cf1315d2e5)
private abbrev xrB:=(uMQ 0x3e3f978c6323cc3f1085c7b9c8f3f87e75a944e3d)
private abbrev jt8:=(uK8 0xe6fcf437f26cb0cf22f30821f659e86d2489c5d)
private abbrev xPC:=(uK8 0x1c9fabf2b7f26cb0cf22f30821f659e86d2489c5d)
private abbrev qpy:=(uA 0xa0405c)
private abbrev xFk:=(uAQ 0x81592520203d)
private abbrev xBJ:=(uR 0x819547422240594221)
private abbrev xS5:=(uAA 0x82954a25574221)
private abbrev xN4:=(uA 0x81457f)
private abbrev xPt:=(uW 0xa04e862724402039412041)
private abbrev qVy:=(uAy 0x40309820857)
private abbrev xGy:=(uAy 0x40012203079)
private abbrev jKu:=(uZS 0x197bf709423e95eb00122ff9)
private abbrev qZG:=(uAQ 0x9b2520202656)
private abbrev xKQ:=(uCc 0xc5055537685021)
private abbrev jp5:=(uEz 0x187e2109425f28008f59cb8dc679)
private abbrev FeY:=(uL 0x3155)
private abbrev jAn:=(uW 0xc0418e864c412170212444)
private abbrev xdJ:=(uF 0x7f4d9618e4f805e97e00239158825a64c3fa855)
private abbrev xeX:=(uZO 0x7e9169c4344f55165c0124fcf5fc3)
private abbrev qMY:=(uVP 0x7e9167e7c4344cd55165c0125f5fc3)
private abbrev qMB:=(uL 0x2378)
private abbrev qmr:=(uCu 0x107848401844212501)
private abbrev qsP:=(uAU 0xc281814a864c412170212444)
private abbrev xlU:=(jU 6357640 0x7e342d1001304c80e)
private abbrev qWD:=(jU 6396557 0x3f67d278f000b873ff4647041b931)
private abbrev qvM:=(uAy 0x8008d420857)
private abbrev qO6:=(uG0 0x327bfc62c1874e0d6af121c4551022c9a9e90a9)
private abbrev xks:=(uE5 0x393d793450405498f885f0bd2c50140c329253ca9)
private abbrev xoY:=(jU 8493709 0xe817cff9763f4a80a72a570015911)
private abbrev xcA:=(uAP 0x7f0beff97bfd66c587376183232e2f85e39b2666d1da64c6cd0bd)
private abbrev qZB:=(uBA 0x3fe7d4766c59fb0e1ca900a880bc222f18f134467ed3a74408b8bd)
private abbrev qQU:=(uCq 0x7fe717e3b9b8b9fb8787959085a2817c2917c41e9f39fba7a7a284918f1a5)
private abbrev xhQ:=(d 66 (d 72 (uNp 0x7d315908101792b169a39f3f9) (uY1 0xf93147c90810089c8ac5a6863f9)) qVy)
private abbrev zN6:=(d 66 (uAa 0x20fc481010031f048dd2a30fc56e9) qVy)
private abbrev xil:=(d 65 qZG (uA 0x438878))
private abbrev qLL:=(d 66 (d 72 (uEu 0xf939a81029a1bcc8e1e4f9) (uNr 0x7c9c3e540804cd0de6664f9)) qVy)
private abbrev qFP:=(uFV 0xc3f70942b3a4005fbb4d884f9)
private abbrev xgn:=(d 80 qvM (uE5 0x1fd1f86c30c35c30f610427d32cf1f656d2489f9))
private abbrev xbL:=(uF 0xe9fde1961ae381798410f67fa63daf69249f9)
private abbrev xiZ:=(uVo 0xbda1878ff6b39c0bd8842f8b879fcaf5289c3d)
private abbrev qJm:=(uOy 0x11a0612890108210bc36)
private abbrev zOI:=(uCC 0xc6dfb84a128ce5200bf57104f9)
private abbrev qMk:=(d 20 (uF 0xeff9b7f9961963863904848dae7d9f05d249f9) (uJ 0x4ff136dfe658660e18174141172013e7d9f05d249f9))
private abbrev qJ1:=(uOy 0x1004884490108210bc36)
private abbrev qrl:=(d 20 (uE5 0x38ebeff32c32c70c7209088dae3ec7c0ba489f9) (uCF 0x2609df7f99619838605d05042e4013e3ec7c0ba489f9))
private abbrev xaz:=(uCq 0x13e73fc27f79fdb8989898987913d39850523913e999913df3ab9a5251b3a15d)
private abbrev zOt:=(uA 0xa0405d)
private abbrev zRk:=(uAQ 0x9b2520202756)
private abbrev qnJ:=(uAA 0x89924a25584221)
private abbrev xjj:=(d 76 (uHh 0x3e282b2c48202960b594e72abe51) (uGm 0x7c5050fa2c4820050b05aca73b1e51))
private abbrev xjK:=(uFW 0x3f1334a117c22e8be419130022d5d425)
private abbrev xbM:=(uE0 0x3f0abfc8a086982aae2062250008c74849)
private abbrev xdP:=(uI 0x41a26282)
private abbrev qxl:=(uAy 0x4010a421057)
private abbrev qwN:=(uAy 0x41100c2287a)
private abbrev qV1:=(uAa 0x7cefd74a12f84c2479067400aee679)
private abbrev xem:=(uF 0x1f9efd7a68a5d8a70c8c5d005c259039aef2c9c5d)
private abbrev xna:=(jU 6361869 0x6277e2784a10da2fd600245079)
private abbrev xhW:=(uWB 0x13f81e03d4a12f84c2479067400aee679)
private abbrev qWM:=(uCV 0x9bbfb194a12f84a1479064c111da94f9)
private abbrev qj5:=(uL 0x31d5)
private abbrev qPZ:=(uL 0x2679)
private abbrev qKa:=(d 57 qj5 (d 57 qPZ (d 57 (uAA 0xc9872a49267844) (uAC 0x49872386472440223844))))
private abbrev xmm:=(uHh 0x7c4ce10147052c41108004abc51)
private abbrev xgE:=(uIE 0x731487e211009a0481)
private abbrev qKp:=(d 68 (d 69 (d 76 (uZT 0x3f579c2508da5fac00488fec79) (jU 6363919 0x1fe7ef1c11410d517f2c0012141f1)) qxl) qwN)
private abbrev qKd:=(uAy 0x4110a421057)
private abbrev qvS:=(uG0 0x323bfe62c1874e2d2af121c4551022c9abe90a9)
private abbrev xcp:=(uNr 0xf9b7e89810089c8aea66e4f9)
private abbrev xkR:=(uF 0x7f6d9618e4f805e97e00239158825a65c3fa855)
private abbrev qbW:=(uMj 0x7f8cfe3fd3607e30cd85087d0b81fb81b8cf4174d97ea064e28b8e5f9)
private abbrev qQ3:=(uCm 0x7cbfc77f03ef83160cfd84086d397266c99f5650a278f9)
private abbrev xeL:=(jU 5284493 0x73be318fb144088214f007)
private abbrev zX5:=(uAy 0x8008d421057)
private abbrev xfb:=(d 80 (uFk 0x3fcf6bf82fcb1b0b076b060623517a17871b431b4fb2626632179) (d 81 zX5 (uCX 0xfebf9f5f4ecd8b3f6183232e5f178e6c999b0e8ed3263668bd)))
private abbrev qtj:=(uF 0xe3dfee99619b0504997e01e99368c17491f679)
private abbrev qwC:=(jU 6396555 0x3f9d99dc003eaf647041b931)
private abbrev qGE:=(uDy 0x7e87befee3c7eb0043dc07d9c9e4f2fa310b19f)
private abbrev xju:=(d 7 qGE (uTB 0x1f90fbf7f913b1fd700043e83eb8f4e9d5a38205c3ab1))
private abbrev qMm:=(jU 9601433 0x13f817dbd97f02fc58ac16027e590066b3000dc1e2b498ad802005980c0934)
private abbrev qMZ:=(uPp 0x7e3af9f41f89029c059a39)
private abbrev xom:=(uAa 0x7cefd74a159d2212b067400aee679)
private abbrev xhD:=(d 11 (uFV 0x7eeb0942b3a4005fbf4d884f9) (uBJ 0x69dfa684a159d210ab064c111da94f9))
private abbrev xa6:=(uPy 0x93bed40814d0de66e4f9)
private abbrev qXC:=(d 52 (jU 10621463 0x6ff833c64c1a72e01f867872b90e3fc4a31e19eb05e410125fcfa) (d 20 (jU 10621465 0x19fe0bf193069cb807e01d1c8ccc871fe2518f0be981705e410125fcfa) (jU 10621465 0x19fe0bf193069cb807e01e1c9c04871fe2518f0be981705e410125fcfa)))
private abbrev qrW:=(uCC 0x3f7584a128ce5200bf5b104f9)
private abbrev jER:=(d 81 zX5 (uF 0x7fdc7d361861ae18f61044fa659e7daf69249f9))
private abbrev qL0:=(uNp 0x7d8158102932b169b70f14bb9)
private abbrev qZJ:=(uSK 0x1677da8102916379b70f3f9)
private abbrev xyL:=(uIF 0x41615100621084680901)
private abbrev xFe:=(d 81 zX5 (uAP 0x17fedc1971e7c79303f2c7f8a144c5f59b23f7ed1a3f54a938fd))
private abbrev qHa:=(uAJ 0x1fd3e196192391798412b239324b369249f9)
private abbrev jjF:=(uE5 0x7477f07c9b0c30d70c3d84109f4cb3c7d97b4922f)
private abbrev jzi:=(jU 5284492 0x10014cefa8ea544092316f)
private abbrev jDj:=(uOy 0x1005381490108210c036)
private abbrev xEs:=(d 20 (uE5 0x75d2dfcbb2c32c70c7209088dae3ec8c0ba489f9) (uCF 0x4e1396fe5d9619838605d05042e4013e3ec8c0ba489f9))
private abbrev jIp:=(d 52 (uCC 0x1a5bf2784a128ce5200bf5b104f9) xEs)
private abbrev jo3:=(uBh 0x1f7c1efc5e690942108c9a00211e7c22e75084f9)
private abbrev jaV:=(uJ 0x18f7f5d9619a391798412b23932096bda4923629)
private abbrev jiP:=(uD0 0xe9d5efe07df060c1832e8c1024e4c58f4fb2449b90b9)
private abbrev xxW:=(uOy 0x1145681490108210c036)
private abbrev jtu:=(uCC 0x1b7bf2784a128ce5200bf5b104f9)
private abbrev xJ7:=(d 20 (uCF 0x38edefe5d9171960bc639048427c3dae3ec8c0ba489f9) (uCF 0x4c13defe5d91b1980dc605d050427c813e3ec8c0ba489f9))
private abbrev jhX:=(uVo 0x1ee36f7f261e6b2ad6210fa521f3f5289c5d)
private abbrev jDZ:=(uAj 0x2d7c7bf5d285645c884ac1930655ea946f42d)
private abbrev qSv:=(uD 0x171037)
private abbrev jDd:=(jU 5280395 0x7d14d8e4c4702044067)
private abbrev jJm:=(uAI 0x835a20205c)
private abbrev xD2:=(uI 0x82554161)
private abbrev xCO:=(jU 6363663 0x1fdf4505534f2c0016144f774849)
private abbrev jCA:=(d 63 (uSN 0x3f7c2028c72802041ddc51) (uU7 0x1f477d0400a0c728020425c51))
private abbrev qHt:=(uAy 0x40308020052)
private abbrev xYP:=(uEz 0x187e2509ce5000f833a00ac679)
private abbrev xva:=(d 63 (uIn 0x7fbd96193e18fa3c5d2391588258fe5b3a855) (uAJ 0x1fe37f99618e3f863e8f1748e45620965db3a855))
private abbrev qYE:=(d 63 (uAJ 0x1fef65864f863e8f1748e10888258fe5b3ab9) (uF 0x7f8dfe658638fe18fa3c5d23842220965db3ab9))
private abbrev jg5:=(d 4 (d 52 (d 54 xva qHt) (uE4 0x3f99c65f084a3c5e0f102a64f2fa53a845)) (d 52 (d 54 qYE qHt) (uE4 0x3f99c65f084a3c5e0f202264f2fa53a83d)))
private abbrev xxU:=(jU 5282442 0x83e6c3c11e62100cf)
private abbrev xAg:=(d 63 (uF 0x7f7a765865d8fa3c5d2391d8a63f96882897a855) (uZ0 0x7f7b6ff32c31d367d3c5d2391d8a6bb441457a855))
private abbrev jfM:=(uE4 0x21fcce31f9c422e1f07881332717d4cc3d)
private abbrev jew:=(d 54 (d 4 (uGI 0x7fc64c18f561c18f52e21cd21024c799b2ead551) (uHv 0x1ff32c301f82e70c7d2e470844412c7b2177abab9)) qHt)
private abbrev jtD:=(uE4 0x78fe6718fce212507c1e0757a949c45)
private abbrev jEY:=(jU 7473689 0x6fafdec986e30cb31043c3b3c71c70dc5b24c732c3150544dc3)
private abbrev jia:=(uDQ 0x5f1fdfe6cd8b2f6183131ebe5e39b266ac583169931b34bd)
private abbrev JBs:=(uA 0xb74047)
private abbrev JBt:=(uVl 0xfdc3c7f338d7c4228507c1e077f5a94da845)
private abbrev JBu:=(uWH 0x1fee5fbf8bf966c5874ec3062678be178e6d3356ad3266cd0bd)
private abbrev JBv:=(uBr 0xaf9bfbc9ecc15c98997988080f998f878278f24f88e78c9cc6c4d41413c3cb97d)
private abbrev JBw:=(uER 0x17c7e3fad7b66c597b0c1898f5f2fac7d8fb160c5a64cbc7a34fd)
private abbrev JBx:=(uCV 0x43f99c63f38845c3e0f118d462fa949c3d)
private abbrev JBy:=(uFi 0x1d3bfc6596180fa6d508d08a3c864c4c8f642ef378649065)
private abbrev JBz:=(uFc 0xeafc1fc3160cd8b04097971130cc3324ac1a899)
private abbrev JB0:=(d 4 (uG7 0x27cbf13eb4f6666265e61818463d3e4fa63de3e62616269898a6268699d) JBw)
private abbrev JB1:=(uEX 0x179866c3e3fce78e3f9e28a4c80f8487d12955f54bd14b895)
private abbrev JB2:=(uF 0xeb87f19619e45d61047c8e4c8209b69249c5d)
private abbrev JB3:=(uF 0x1f6dfc618619e1a61043f8659e7d9769249f9)
private abbrev JB4:=(uAy 0x8068b420052)
private abbrev JB5:=(uAJ 0x287f19619e45d61047c8e7a20905da4cf9)
private abbrev JB6:=(uF 0xa1fc6586791758411f239288841769249f9)
private abbrev JB7:=(uD 0x171035)
private abbrev JB8:=(uAy 0x40108820052)
private abbrev JB9:=(uFV 0x7f61284ba0017d60005d84479)
private abbrev JCA:=(uA 0xad4046)
private abbrev JCB:=(d 55 (d 57 (uKm 0x7cf9810170f0fa9141faf01215) (uSM 0x7d7d981008983c1f52284f01215)) JB8)
private abbrev JCC:=(uZV 0x7e31c11415400172c448504f1105049)
private abbrev JCD:=(d 10 (uBJ 0x3f3384a12e8005f59024d4e11212625) (uA3 0x7e6709425d000beb3047804e11212625))
private abbrev JCE:=(jU 6363663 0x1fe4505534f2c00161547774849)
private abbrev JCF:=(d 57 JCE (uEM 0xfcbf88a08689a796000b0aa874849))
private abbrev JCG:=(uVP 0x7e544344b400bc5c0124b1115c3)
private abbrev JCH:=(uAa 0x1fc84a12e8005f580411e11184479)
private abbrev JCI:=(d 57 (uSN 0x3f82028c72802050ddc51) (uU7 0xf97e0400a0c728020521c51))
private abbrev JCJ:=(uIV 0xf5ec080098787d509962f3874ac15)
private abbrev JCK:=(d 10 (uA3 0x7e0b709425d000beb493938450884025) (uAj 0xfc26e1284ba0017d691e0d38442412c6025))
private abbrev JCL:=(uEz 0xfec2509ce5000f833a08ac579)
private abbrev JCM:=(uAa 0x1fd84a139ca001f065415584479)
private abbrev JCN:=(d 57 (uQU 0x1ff3160d3833a62e4871154448b1e6d5e90a9) (uDS 0xfe5fe3160c39f0674c5c90e22a88916ad5e90a9))
private abbrev JCO:=(uDS 0xff98b069c19d31724382084448b1e6d5e971)
private abbrev JCP:=(uF 0x7f5fd3658638fe18fa3c5d23842224965dabab9)
private abbrev JCQ:=(d 57 (jU 7438739 0xfef8b062c1ab3a62eb88c86a479b760c690c9) (jU 7442836 0x1fd7f79619618e9b3e9e2f723235caedf619a865))
private abbrev JCR:=(s 3 9 20 0x80c4480211008048231998884242d08c4e88449a47069)
private abbrev JCS:=(uAy 0x80089c20052)
private abbrev JCT:=(d 54 (d 55 (d 4 (d 57 (uZ0 0x7f7f3c32c35d9f4f17b981bfcf68820a619a865) (uAL 0x7f5fde78658639363e8f17b981af68820a619a865)) JCR) JB8) (d 4 (uZs 0x7f03d0f338d7c2129e2f07b0d35bd2558ca855) (uGC 0x7f05de1961aec10493c5ee4069b6da24aa292855)))
private abbrev JCU:=(d 55 (jU 10686874 0x27fbf9fc3e5f0f813f37c160b17abc2e573fadd3493e78bf7f0b0282cb71ba62dd) JB8)
private abbrev JCV:=(d 58 (jU 7408026 0x7ddfd8c3d999af2231a62079187a85cadcb0e2e69133) (d 59 (uWf 0xfe3cf9fc13d13c9998983a730c0c07470302783227d74de469cd30b15c5d319d) (d 60 JCS (jU 9605529 0x3ffb3917cb9b8baf70f0f0b210b0502f8522f883d7ce7dd3cbd242531a5))))
private abbrev JCW:=(uAJ 0x1fea19619e45d61047c8e7a24905da4af9)
private abbrev JCX:=(uF 0x1f3dfcf618619e1a61043f8659e8d9769148f9)
private abbrev JCY:=(uF 0x7fa86586791758411f239289841769148f9)
private theorem jLP {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def VNx : RArray Formula := (b 53 (b 26 (b 13 (b 6 (b 3 jVw1 (b 4 (l jVwe) (b 5 (l (o (q Xir) jVwf)) ww3))) (b 9 (b 7 (l (q jVwg)) (b 8 (l (o zs7 (q jVwh))) (l jVjy))) (b 11 (b 10 (l jVjz) (l jVwi)) (b 12 (l (o jVj0 jVwj)) (l (q (jVO~jVQ))))))) (b 19 (b 16 (b 14 xLu (b 15 (l jVwk) (l (q (a (jVU~jVt) (v 4)))))) (b 17 Vw1 (b 18 (l jVwl) (l jVwm)))) (b 22 (b 20 (l jVwo) (b 21 (l jVkZ) (l jVos))) (b 24 (b 23 FFq (l (q (jVM~zBi)))) (b 25 (l jV3x) jZ1))))) (b 39 (b 32 (b 29 (b 27 jPJ (b 28 zMS zec)) (b 30 (l jVwp) (b 31 (l jVwq) (l (q (VGA~wiA)))))) (b 35 (b 33 wtP (b 34 (l (q (jVn~wsb))) (l (q (wgA~jVT))))) (b 37 (b 36 xpJ wmc) (b 38 zjZ (l (q jVlO)))))) (b 46 (b 42 (b 40 (l jVlP) (b 41 jOT (l (o jVlQ jVwr)))) (b 44 (b 43 (l (o jVlQ (q (a (a (jVz~jVZ) (v 6)) wkl)))) (l (q (VRY~wkl)))) (b 45 (l (q (a (jVws~jVI) (v 3)))) (l (q (jVV~jVb)))))) (b 49 (b 47 (l (q (jVs~jVO))) (b 48 (l jVlR) (l (o zrk (q VJP))))) (b 51 (b 50 (l jVwt) zdm) (b 52 zgf (l jRk))))))) (b 80 (b 66 (b 59 (b 56 (b 54 zpo (b 55 (l jVkb) Vzp)) (b 57 (l jVwu) (b 58 (l (q (jVo~zye))) (l (q (a (a (a (a (a (a (XhY~jVX) (v 7)) jV9) wf1) jVe) wkw) jVH)))))) (b 62 (b 60 zh3 (b 61 xLO jmU)) (b 64 (b 63 (l (o (q (a jTC (m 16 (v 9)))) (q (FdC~VHo)))) zzr) (b 65 zh8 zHD)))) (b 73 (b 69 (b 67 (l jKP) (b 68 (l jVot) jVou)) (b 71 (b 70 zjV (l Xjg)) (b 72 xMs xQ8))) (b 76 (b 74 (l VO3) (b 75 (l Vlj) (l jVpt))) (b 78 (b 77 (l FfG) qqa) (b 79 zRY qlC))))) (b 93 (b 86 (b 83 (b 81 (l XbU) (b 82 (l jV3y) (l jVia))) (b 84 qtX (b 85 xvM qo0))) (b 89 (b 87 (l jV0m) (b 88 (l jZ4) (l jVlF))) (b 91 (b 90 (l (o (q (a (k 4) jVz)) (q (wpB~jVu)))) (l (o zNd jzl))) (b 92 qMF (l (o (q (jVl~wgF)) (q (qFj~wgT)))))))) (b 100 (b 96 (b 94 (l (o (q (qCJ~wf8)) (q (jVZ~wgA)))) (b 95 (l (o (q (wmT~jVE)) (q jl4))) qj8)) (b 98 (b 97 (l FCu) (l (o (q (a (k 4) jVR)) (q (wpB~jVU))))) (b 99 (l Fx2) (l jTa)))) (b 103 (b 101 (l (o (q (a (k 2) jVF)) (q (a wh7 (v 7))))) (b 102 (l Xku) (l VP8))) (b 105 (b 104 xYl (l Fe0)) (b 106 (l (o (q (a (k 4) jVQ)) (q (a wpB (v 6))))) xsr)))))))
private def wd6:=tree85 d (fun i=>[zTd,qVA,qNS,xtC].getD i zTd) (rL8 [(uQB),(uEs),(uCT),(uQG),(uEM),(uWB),((fun t=>jU (t%268435456) (t >>> 28))),(uBb),(uG0),(uDp),(uAj),(uAa),(uB0),(uKC),(uJV),(uHh),(uCU),(uDO),(uCn),(uJ),(uZT),(uBJ),(uF),(uSm),(uFW),(uJa),(uK8),(uHl),(uE5),(uAJ),(uCC)] (uQB)).get (uQB) 7 2 5
private theorem uCqv {c:Context} (h:known c (follow VNx.get 48 false)) : False :=
 Gap74.udq (d 59 zTd (d 56 (wd6 0xf0fd0d9bf782282c95f2c0012177e20c5f8b0e0f9f7e9d34526cd186462e802e12c81cd5f964e2e8536ef3dfa69424f28848f20ce80157ccf20f2f8e61eff1fe1cb871b708108fd7832e868909fc84109480566e2e7bf4d2849e518d1e4195095fa008f21057c06c21fafc7e309423174af58009177c8370e7e5f184a11b4af58009123d4f20d53843d413f0b0e2edfad5345264ed082462ea02e7b0856e9236cb0268553e32fdd250932ea0023c831f81da0417ce12112b8e32fd525089e50008f5a78827c8330e797fa62cb970e4c6eb830694bf941e3d423b34810baaf2174bc06c217ca2fc52282143cfa84d0bd2850f8104bf0910830c94a05c6f7c5324850243e5225a2829c04096a3e0908212478e3f0b4bf7194a1263d400497d63d21978836ac842ae7ea7094227940023d69e209f20cc3c06c21f107d0a221002659256539d5f28838fe3e2628884042c92b29ce747ca20d3bd1a044c32621ad88098a2202cdefc382dfa4c2e924136400152ecc0c324c1495e103753213b38feca509b400497d61293578836ac83abffa8c4ea509b40044d7c91302d49108aaf1393b213aba9406c27d7e242d080087a413c5d30421f088afa48449e3fd62c5834e2d2af121c104220459f47d2e21223900882048a8111a012e821082e7ef4f8fd04382c29f9f3f29290926b290c0c473221343220f295ec4c36303352145242c1c9bf99fcb365cb871b70c188fd7a74364c36e1c84e849094905c6e27e03d07a9424f28848f20ce80157ccf21097cc06c1427e5fa491410cf1515cb113557a42483a4e7f12450531515cb11353d1e90920d8fc8e0b1c70cf3c726fbc10552efcfae9e4f5e513754a84c2e318ce71937b800b2ef9ead7d78837a9a10079c70cf3c726fbc10552efcfb2afd794f54a8460ea4f) (wd6 0x3f4361efc7e1284e7499833a00067c835ee382cb9efe9b2c33cf4c411591c991cb5f1520ff21277b463efe78bcb362c8bc30eac3062ee4c98302f4cc1b764c9c5e8632e30f7f8ff0e5c39f1e3d384085fe0cba1a2427f21042524171bbcf7e9a509ce91095833a0055f33c83abf01b0810f0febf8f638658638e7a62647c8e00c882be57212f3afb7c7f28a08514d04d42787d8a02818652be5484fbef1fafc7e30942319d2660ce80019f20e638febf8f659618e39e989d1f239158825abd42a84dae10fcda1284e7489a3e0c0240081fa3ab20fe79f9b42509ce91347c191300207e8ea128418e17))) h (by decide +kernel)
private def wnZ:=tree85 d (rL8 [zTd,xtC,xN7,qVA,qX0,xR1,jIN,qsE,qOW,qMe,xTu,qNS,xqX,xlQ,xSm,qVl,xPu,xs6,jKz,xQ9,xMH,xAK,xrD,xqi,xOm,jeX] zTd).get (rL8 [(uG0),((fun t=>jU (t%268435456) (t >>> 28))),(uBL),(uHF),(uMf),(uBJ),(uDp),(uF),(uFI),(uZs),(uVm),(uJ8),(uGC),(uDy),(uWH),(uFh),(uAP),(uK5),(uAy),(uCM),(s 3 7 19),(s 3 9 21),(uHp),(uA0),(uM),(uGp),(uCW),(uAX),(uCm),(uBH),(uFc),(uCY),(uMj),(uFb),(uDR),(uDQ),(uGV),(uHv),(uK6),(uZM),(uBx),(uSy),(uFj),(uJh),(uAJ),(uY2),(uQU),(uHM),(uI5),(uEJ),(uJ),(uOJ),(uaV),(uCJ),(uCV),(uCn),(uBS),(uAj),(uA3),(uDS),(uIn),(uAL),(uJi)] (uG0)).get (uG0) 7 5 6
private theorem uCqw {c:Context} (h:known c (follow (follow VNx.get 48 true) 56 false)) : False :=
 Gap74.udq (d 59 zTd (d 49 (wnZ 0x1a1f87218c8b0f9f7e9d34526c5386462e802e12c81cd5f964e2e8523f4b0c644c005782af41084884427d7e242d080087a017c5d30421f088afa4844371feb162c1a706b57890e08211022cfa3e9710900e3421fa18c8b0e31efcf425093c250a3c8326088bd4a7c8402f9e7dfa6a542933714e0c4765858f70c18aafc4ee5c390b04e38944b9f3f4d252124f6126e2e8e64c263c60c92bee8c0c5c646224330fc005782af484ec33f19800af055e888d7e1c16fcf9fa7264493b127062313a404f1921e657e2c3660c8ad0bc2e59bfdf838b83ab8b0311fcbc9d0ec4cce0e227210435221703c4c005193fd62c1873e0d6af121c4551022cda3e90a90980e3d) (d 60 (d 19 (d 14 (wnZ 0x1f9ff817596193e0182a305d239e88259305d04eb3e424648503007bd40050853083faff2b38c07bc3c10b5c5d007a2f0b6c4d0217d09a1595cff35671a61e085ae2e803d17859e1f09a042fa1342927842093193a44080e902455202a471a0d) (d 4 (wnZ 0x3d413e433f438001043e01497800b082cfe10ff7658639fc04135c5d239e884536130836d09a15a3c5fc1797f8559b1605e78bc244acb91d402f4d1391342224217b43b437438b0fe16d961a7c04135c5d239e88451fd04c20db426852671fc6db2c34f80826b8ba473510493fa09841b684d0a4cefc2cffe566b2994c264d702150328fb2289d0e450f94cd884d94c9b1c0e6b2166242e2083df6fe32cf3c72e4c1918be0fdd79279637c72274273fc0058416187fb3fbb970e04eff02854ae2f4c7910c614bb6298a16e50a50ccee4786febffddb2d86c07fbf7032197eb853a68dd33536d8c99c470e0357fd057a166232e2383c58c5ffee5c3a7e050a95c5e98f2218c2973c4f0a6285b94294208465837078c3ffecb0d3e020aae1748e722096785e09841ba82a840c8cb0640f167e4bfbace3261e051231783d7cc6c279069c3d090de3f9c14cb0d3e0209ae2e81d30296d84e16236d09a1499d8900c9050112004440889704221028585088a0348a442c2fad1a23) (d 11 (wnZ 0xf4fd1528a445394145366a38fd7bf7f8b362cdd860c8cbaf978e6c99ab164d5a64c6cd2f4318fcf073fbe3f78798c6337884748ca03c487810bdf529212e2285b177f7c7efc6318cde211d23280f121e242d351ea52425c3d0ba1f160a88d91f17f7d8bfc62c180bd695797082d29356cf480854f792932d453501eaefebc049bec1e88d20e41826a301f07be87c0fc7fafef83160d984088cf97266cd972650a2f858e70e3fcfeacff72c0fc6197048443f301f780b9cf4174d9b04d24b8e5f90de0eff8e7fa7f8603f0606a026083e561e2e160e2e5686ae0088484e0eae21cbfdcf577f5c58b06a0482263cc5d7268d82224ccb884cf782ff5fcf262c18731f008135175cd9b60808332e20e303281703e002c23f97f5c98b061cc7c0204d45d7366d82020ccb8838c0ca05c0fff393160d07c0204d45d7366cf904041997107181930ac1f0443b2950227205bbda221f229488a31fa385ffbfbfc59b16dd860c8d72f8bc73699ab0e9da64cd9a2f41c846583707c8494e504d4f7f7c7e74e318c691f8845f280f121e2726a3d4a4e1e856d78a991f17f3a3bfc62c180bd6957890e08c81164d5b3d24216b9e49bf1bfaefef4c1b8c35c7b10426c0fbc71cf4c9b2fd35144fc864df9496989a9efeba47e74e318c691f8845f280f121e276fa949c3d0a9af1671e2f90602644c45fc450405d525cb399559e2c42667a02523c80ec71002091d064825a0482640557ea83e01ca1b7f1f432c3403d8410b920700f4369245e15ade0ae4fdc5e8024f08b3983a845830410603e0f6af5f9cb562fc816000470ec05a5e002c20fe3c1fdf89898183a01015ad938389a5b020103593883900ca8660f3f8f4f13130350202b5b2707134b372040206b27107201940c01f1420c6240184c0650c880742591300826412880383a1f08982182bc7ecfac4f9c70c340822f4ba1e079d0be10218ba1e418406543107ce850a04a244124b8a02148986122c8a0842a743411e4294291aa40413e5f) (wnZ 0x110f4f904fd7f39e596193e0162230ba4726472cd8271520ff2144be002c20bf856bfdd8ecb05ee6f1148b6b239e82f7f34109834924526f8cc15984104cc0800f2fe0af766c5a66f0912b5c8ee817bfc6810a078be24c9137e4c0ad0d8ef6581646130192c0190c0c86b226194462660e0c86c51102c42f57d519d42613019280190c0c90b2128300444028204cc1c190d904c10d24e0f)))) (d 70 qVl (d 14 (wnZ 0x852f4fc7fac32cb0c9f00b0d1f00f3cbb26c826d9f2121fe002dd1a09) (d 61 (wnZ 0x11382d55f9488a52428a6d04d344f7fc723a2cd8b441f61c3a14a480bc222f18d89a07989da74e36285e86f578bff8b82e80093c22ce60ea1160c104180f83fc8789f8271cfc848a0809d48109c0418050410a498002618813034a7a043c0b3aca12081d471f3c7d4f8dfd277865866d84123eb8174bdf65da492f0b07e7cfd5bf9e1e6719bc42461f0789cfe5f529389a139bdfd331370052e2e0e4c9d1d10dd0741d9f9fde0bd6586b828242e8fbf8018e9969b6134b06b8bc3e85d37800a3fe3f867738c07e61e923ee03f01e09dc8fc1fb9fa829a7a991e07a10223321f03da3f0e68cb408e92208108704bf501446a3821079d1a1f) (wnZ 0x413e3f0b7fe4cccacac2c99c08b4351dc08045c0c9c843cacd889b5353dc851490b8760f528a229098089c9acbf0ff07f717f8c5830eac00026bc587360c1a356408332e20e303321b03d01291e40763963fd1dfd702f6cd8b3762042b2e2f85f193b476a141bf0647e867bf9c404e85701d8e1dbc67aefc2a0680360023c03b11342a62e444512e2a0a124361883f0ce044d65a2fe61ebfa79c66f109187c1e073f97d4a368488a13edc3afe31f9fe5ff19702f1c39b70c18fa71e5c7873ebd59a74c993872e27439d7e1541fbf1bfcb1b0b6b060633423a17871b43532b26264f1790bb4e7ec3cbfcc70db0823505d0780757cb28a4f1121357d02c0008e1d80b4b8f2ff31c350609130f00878075f12293c448479f800a10ffbc7981f70f83a309ec603d00f331e7cb0ad784d41e610213301a03ee8b3f14bfa6cb0c9f00a091f0011c944420d826924fc84f97087fe09eee371d20fc2731827d51cf14ae390376a86701a00d04ebe30a209980f41eff82f771b8e9f0576bf0433d2670dda29a1d14db28566124132a1a03c22e3bce9c3cce0c5577800f26404d93ab74f410246602a07df2e34bab8ba7388d1552f788217c4a4e89d4888bf04ee85d8f0816b314a4fd4139353c441dff9e2f9737171bb878795a08592817c2917c41e919c4ee9e9e8a12461e34a1ee1ffe7e8b362c6ec3872a8029202f088bc63c2681e62769d3a2042e2f437abffe7fc2c6c2dac18188d447417871b43433b26266320bc8490d4a06a0f8a445f22f89fefbc57f8b1582c04fab200cd66001b83c569325980000b301812681f5fdb4ff7d8bfc62c187569545d7082d2a3b67a40426bb8717f24887c8e1044108f803828514683a0f10bf938f910108220847c0180066df45293844343fdbf9fc32c336c2091f5d33ecbb4923ecf21359c6bcfd77f3c3cce3378848c5e0fb57ad4a3f90f42737871f3224887c8e1044108f803828514683c0f7f8e7ec3e643f3c0043d601e71d34d75082c33f09ebf04807d3f9d60022f4994106458418408342007b562fd3f62f27f2271626260602764f00623ec42e7e7ec40282629e4e2104032e1d83e002ce3fe3164c9831e7b803c4fb645c3b7a79a202b8bfe9c84108cb0680f5a5b))))) (wnZ 0x46433f130b8efe3f18363160bf003e104ccb847c1838c5478500f1c161cdfdd062c1a8208e2eb810e0c8086080827f109bbe71efe7f0cb0cb84118bdc11435e098413f211fddcdfdd062c1a8208e2eb810130d03040cfc41c668442a07c00584263fb7e3c5ce1961817260bf8078204c65e11f907192910b01e382c3fafe7f1432c31c984118bdc11c340836098413f214e5c7f5fcfe386586393082317b82286bc130827e426b3ff2fef85062c18740411c5d7020261a060819f884fdf26ff2e173865862e0bf807820263230bc11f908192900a81e382cfebf1c32c326c04118ba0700604804bf4098413f214fbdfd7e3865865c208c5ee08a1a3e8130827e423f38febf1c32c326c04118ba07000884800bf409867c853978a1c167e264e7dfd3b362c9b823a3518bc20205e197223cd9b227ab538bd0cb7f39f7f4ecd8b26e08d0d4647440bc32e4479b3644f56a717a1805dabf29137f5c383160d40a048cf801e4cd9f844493f8849df1fd70e0c58350241233175c99b3f088927f1092ee4c66ff61f1c787523832730f8221f5d7ca62c9e27210334241783d9bfd87c71e1d48c0c9cc5e83ebaf94c593c4e420668442d07b5227e167bf4d2847a328848f20ce80151aa679087aed7f45c69424f28848c5a0ce80147a74a99e422e7c022308a3b015c77a33)))) h (by decide +kernel)
private def wiJ:=tree85 d (rL8 [zTd,qVl,qVA,qNS,xtC,xvA,jnx,xFZ,xUR,jbq,xs6,xBo,xOj,xDS,xqg,jvF,jz2,jCN,jeK,xCi,xRz,xIM,jqo,xW2,xMZ,xrB,jt8,xPC] zTd).get (rL8 [(uQG),(uCC),((fun t=>jU (t%268435456) (t >>> 28))),(uHl),(uPy),(uEu),(uAJ),(uCD),(uSK),(uS),(uK6),(uF),(uFh),(uHv),(uB0),(uBW),(uJ),(uBJ),(uTF),(uQu),(uQv),(uCI),(uG7),(uHX),(uQ9),(uFk),(uBr),(uD5),(uAS),(uDz),(uCW),(uK8),(uHp),(uI),(uAX),(uAD),(uEO),(uVB),(uB),(uZy),(uE),(uW),(uZu),(uCd),(uE1),(uBL),(uSM),(uYY),(uPm),(uC5),(uSw),(uVp),(uE5),(uCM),(uP),(uMK),(uHF),(uCn),(uCV),(uTk),(uCJ),(uLM),(uGD),(uMl),(uH0),(uGP),(uGQ),(uAa),(uWl),(uag),(uF3),(uLT),(uMk),(uIv),(uY5),(uDp),(uHC),(s 4 7 20),(uHq),(uNF),(uFm),(uHw),(uTK),(uMa),(uaU),(uBK),(uaT),(uQS),(uMu),(uG1),(uCF),(uZg),(uK9),(uIp),(uU5),(uZ2),(s 5 10 9),(uVM),(uJl),(uR),(uBH),(uOI),(uVo),(uHs),(uIw)] (uQG)).get (uQG) 7 5 7
private theorem uCqx {c:Context} (h:known c (follow (follow VNx.get 48 true) 56 true)) : False :=
 Gap74.udq (d 59 zTd (d 17 (wiJ 0x4631043f3c192fd0a2823513513c5c8ac50140c3291912afca909c3f80224c3faecb0c71cf20bd36011c211104b1ed0775721310ef056117dbe7c28a08514d04d44f17458a0281865234cf2a42a1fcbebc28a08d3413513c5d16280a061943e934cf2a4291dde1f8cc0112af504fc382c25feb4cb0cf3d308246d7247a289b1ed2493f2130deb9bfd9a99989913d13e9850523af3427fce98cf9a52536742ba125232a1d02e25feb4cb0cf3d308246d73cba26c7b499f2118ce4d0045fd7658638e7905e9b008e45620963da0eea1542617e008c20e0b1fc21feecb0c71cf2104d7648e7a2114d84c20db4268562b9fc61feecb0c71cf2104d7648e6a2092d84c20db4268562b8fe10febb2c31c73c84132ec91c89c4128d82613b426858278fefb2c33cf4c9d2ec91c8ac412c7f26d9d42a84c1b8d12fcf036fd102031e5f537717720a88e117ee51411a8988be2f4b1405030ca47455f9521287e3fccb2c33c7b2f4bf24722b104b47c75f50aa1286f0045e211efaf8f881008991dcdee4150bfdf2f10203323b993d4e41409c22117dbe3f9450428a6826217c3ec50140c3295f2a42707d7cbf28a08d341310be1f6280a061941f51f2a41864a502d05dea0a11fafe52508c6728ba479125d5750941d03dfc491411c715523e226a7a3d21241c01c6890a45) (d 63 (wiJ 0x8022f07e78b30942319172cc19d0001349aff21011e102f9f0a28214524426a278fb1405030ca1e89a67952150ee3faecb0c71c8bcc9d3e4722b104b1ec9b6750aa1386e07) (d 70 qVl (d 67 (d 14 (uBJ 0xb3dfa6942722e442560ce80151aa679) (d 11 (d 73 (wiJ 0x31294d4f34043fd7b44becd8b22f207d870e8508d83045e01702664ed3a736285e86c739ffb3222fcc6613113c38e60d06904ba2e17089f8483499349ac121448494d0b8800b8717fbf8f5ddae570b9bc5e3d70984cc69511944a26f001a47b66c74ba4d26910897e08886fafefc7addacac2cdc5c7ac2424c52844a0a0dc10d0790d8d2d25252020bdc87a6ba9689c088f87fbb2b6bfcb1b0b0f017cb04042747178353323db24246721790d8cf1df07fb994da7f931984c1e027c982814474713f2cc77b3251298e42b90e8c7421cf4f83ff075785cae17378bc7ae130998d2a2328944de00348f0d3ae9349a44225f822017e74efe3c4cdc4ccc4ca7bb530a0a2f1ef272729f1dbcd29291c1cbaba1c16e95e9e069dfde0bd658679173961044c5dbe3db369243c7c1f6c2d21cb4f7f9cd9b1645e0bc3562041f463cb9722f1c89f7b50a13872e2f4372bd2b44e0477e1ca6c7f77098cc2624f93050288e27627d73b87a4c944a63915c86e53bbf0e5363fbb84c6613127c982814474727d73b87a4c944a63915c86c4fa163dfe7f872e1cf8f02f9c30626e6fd3b774c99389d0a8973a25) (d 49 xFZ (d 41 (d 69 (d 4 (uDz 0xfe859e7e9a5080f32172002cf8326251a8480be82d) (uCW 0x1fd0b3cfd34a101e642e40059cb8326251a8480be82d)) (d 82 (d 83 xBo (d 52 (uK8 0x69efe3f8658678e05e610426c6fa66ed2489f9) (d 78 (d 77 (d 84 (d 61 (uHp 0xbc1f9efe8bcc9b8cb782e0bcc2085cbc9f1c4f8e591b4922f) (uK8 0xea6feb4c8b8c978c0bcc2085f8bf1f646d2489f9)) (d 61 (uF 0x65d7fb7f4a605d698f61045f9a69e7da369249f9) (d 72 (wiJ 0x155594001c98e5eddf1f00202970f888d0c8e102ef0475fe6c5edfd3b262cb913d6204137464c8be76f6a14271ba182df5d61656946d83afb1aeb030b13232b3190afefcc8efda08a080b188b4a447c9408e93d42682a59c22016d3645850a09041057d8dbf01e8dfc78f99c643d17b108bc3ecdf5283f5a1742c55d821204ef5c8905150dcd981653e6bd9315c8464b7d26120814a3c13de8f49efec5c638621e45d61048b07acdf945120a8990b53f549008701d37b80ebabcbec62682c08947f3f38208620e7861843b91713206082130ac17084693d67e9f3fa088228cf8810612f8240a4c6bef8f8101916218dc8e0c84f7d8185882d906b3af17e36e2fe10a040850684e9d14285944a8e5be023419a4ef51a0df87e1284e748001f4a7278813e41844c482605f85bdff39c7d1900017b5ac082c1c608302105de0dedfe3fc3970e7c8be70c184dc6fd39bba64c4e2742084a4c3305dc8fd63f9afafe9b0c30cf0c7b08227c72cb3cf9bc6d24879785ed8688fde2fa3f58fe6bebfa6c30c33c31ec2089f1cb2cf3e6f1b492265ed86c8bc07753a081087b5c0d07f5000bcdc50209c1061028a07017623f) (wiJ 0x2aab2923931cbdbbe3e0000052261f911a191c1424a4c2805ec31aeb0331e35087e2ea5deddfa2100209904e10a861de8216ff099d5a0c1d012db8432d7bd090a573890820d7e162641cf49bf87f0cb0cf22f30820fb2cf21b4920df42e838c98a0600bc11c5fbdf2fe4d9619e45e61043ecb3d0da490df42e852d3cdbb260b133b32c8444868dbf4f3f42420b8cf20828894603c0be8791fbafeabfddfe602e72cf08250f38e9fa3e514c3e83c85ccfe90934fd4dfc9eb0fd6210fa500172600e47a944e2e852cbea2009f6480e9bd51d05c8bdf6abfddfe30172c99b04097af268d1d92247ec38310c98fc208150ebe6763009cc910b8ccf106eb2507987f0e4574b802f2d9e206df1d05d7f1d157c6df672f9301c018987e4468f371e089778ae4211bd67ea77cfe82208a33e204184be0b56233)))) xrB) (d 4 (uHF 0x3befccd9fcfb899989927a730a0a47464f7ce8ee3c9cd2928d9d15d) (jU 8552854 0xeff9b1fddc263309893e4c140a2389d89fce4770f4992894c722b9))))) (wiJ 0xd1588f41e42810c1c48081a211081548889198211cdf2d6d80f1417568ea3f3f74bdfd18f8f87959f850528bcf8f88fcfeccd3ca8a89e3f21b4cf353866f87df1d29427134001f4a72b2c44d4209f212cbf95374eaf6efd1080104c8270854311c1d95c743f56e977f8cf9f1e47e587f8a142e2f7cf91f9fb0f313f54a8bc3693f4dd50044d647adefe1acfcfc7c9fcb87fc58591c9c17df9f93f9ff87fced7d59586ce90e87b23dfb71fc319df9f8f91fcb87fc60615cdc0be4de07f26f0f3f0ff911efac2c0ddd12e8891fd55fdefe228202c622d290ca068002a3acf20491bcd647adefe1acfcfc7c9fcb87fc58591d17df9f93f9ff87fced7d59586ce90e8771797adc7f0f32f97c3e7f0b87be180c25d5e2678fc4cf0797c3df31a7d30981b5d12e88713d6bfbbf4d2840b322e49c7c19300546b3898470fe90824851572a5dff931984c44f0e398341a41108746633113cfe063499349ac140fa1712428ab952effc98cc26227871cc1a0d209746633113cfe063499349ac140f20f9c08577df814f3fc98cc2624f93050288e2754813e24128770f4992894c722b90f2072bbefc0a79fe4c6613127c982814473f4813e24128770f4992894c722b90edff2f1ebe897dfe30170c18f0a6c102517843a1022c8ec91227f10c9f7bab47027cfb296ffc9ce6713a643e70d86c8e831d974ba06027e0c8c062d078e273a6d364e28d125df9a9c1e46671f9f17f2f676364de4f620205e8e1e4e4e1a0df1cb4348519cd95ada828139dd119efca2dbafdc5eff4dcb87163c9b82046d28b2a5418f4a4c19746e8912712a1cbcea34723652dff939cce27227c643e70d86c8e831d974ba06027e0c8c062d078e273a6d365e24bbebb7953bfa79c643d17b1095a03d342af529387a13baede314f7f4ecd8b22f3c11eb10209b97102f9c881576a14271ba19b9e33))) (d 83 xBo (d 93 (wiJ 0x344e4d4f040bedeffcfa42e370b88be22770783c86423988c40402f80988043233a5c9e4f61a085438a36f7ff3ea84e3384e227c3a738360d9065d8ba2e808027e08020b863a4e4d936c1a08b3fa9085fd8f9ffbbf9c4eb0ecb3c17a6c410573d4178c751431148ebb1505435c90820a1910c1715faef8ff38539fce2ba61cc98f04f4cc50a14e7a413d291248eeb98aa15469c90928a1812017721c8f77f1fc32c33c70d30822d10c924f00d3769248823e164ee3fbbf8fc67190f03cd6211d2329487890b2691ea52423e0e225341a82e0f) (d 7 (wiJ 0x9a9eff9fa2cd8b22f2761c3911cc046c180a05e0182a14a07989da74ea040b8bd0f6a75314d14138109abe5feefe9b2c302e726c9d3e47087904b42ebb675221690f52bc5fdefe228202c68a47e06800290bab3c812c6ecaff6fe9b02e30cf26c2088bd40bb4d04754904b46d249514bd21a53e5abbfaf012a70f44385220c135160e02e3ebdfde90b2b0b37173d6121262942250506e086899971a5a4a4a4042f721e52fadd7ebbfd372e1c58f26e0811b1f654a831e08a93065d1ba24494297821d51e0f) (d 52 (uBK 0x29c277f3c4c658678e3d8411a90a5147acdda49241903c45) (d 69 (uHw 0xd6ebf5dfe7d872e1c58f26e0811b1f654a831e94983228dd1224a14bd9) (d 101 (wiJ 0xcc9c44eb71eedfc9d34522e4e861a03e80b93411a88c227534c4fae790d677b4a349813596e1f7933fbbf4e62203a2e80213990ef91d11387428c3ddb638ff5fd2c63187c63b108be493924219458a8549f0c1c6285c3505f01e3525320e9c3a4efe87cb160c788ba608127262c790ec9124e8c41c66c583405d182a10e03140840ac4d0e816c1f6e41c1fc71d26fe26cb0cf22f30825cf4cb3c3fc46d24827c26c8637f90e0c61cfd0720b9a5e10297b99d5a0c1d012dbd9c49c1c8467e3dddfe51a1445e5060c844f5402f1021a4460a5264d3a710daef08c88273d5e7d9f2fe4d827186789b08223f703e8ba2ef5cdda492e3ae85d0dee772a8d7efd978f00109deab5041395307adf296af7e8cfd79793226003d502eb2c4d95b1708261aa890bad7b17fbfaf012a70f44488b510609a8c078179c783add7cfdb3fa1f1c18b063d182049db95c5eb24493a310b6cf089a9e1ff9f117371722f910fb8787a1a11d89881017c98808b83ce2774f4f0f19181a18d10ec7531f0ffd6d7f62f1636161e02f9608084e8e2fae47b648486e2e0e43721c19ea7afbb7f85d6586789b082547c8e26412d0b97692437d0ba1857e1094f7f9310f1fa7323f4e000fa91e5cb89b9598b8204e1d4a321956e90be77f5e0254e1e889116a20c135180f82e2f) (wiJ 0x22726a7b577fe7c45cdc5c8be443ee1e1e8684762620405f262022e0f389dd3d3c3c686863443b1d49d6f1f0ffd6d7f62f1636161e02f9608084e4717ab91ed92121b9390dc875a3da519aca396fc5f8f4277f1e46183060c587061e626a9c9932e8664fcb8c0a21be7f39dfe363fb27898cc2624f93050288ee7027c381d0ee1e93251298e4572105032e2002f35974243335250bf15adfa694205991724e3e0c9802a359c4c2487e92ef878a77f4f38c87a2f6212b407a6855ea5271742875f036d9c3c8fdf1f76fe4d861867861ec2085f96593b236924363f7217a0e3a6befe4f91bf8fe19618e39179800265ecdda0807b4d3217d7f219060f0f937f0f0f338c87a2f62107f391743d4a138ba0e226261882f9d05818f87fb0f5fc9e7190f45ec421fce45e1ea5138ba1466fa85dded277f279c643d17b108ad02e4d095ea5138ba14e5f8956a2a8e6760d47d9f8bfc60c5b3040958b163d0ec9126e42e42cb3cb9a5e5fc9eb5817b1086f0f4079342523d4a270f42965dd2d97f26c8b8c978c0bcc2085f8991c4c82491b49227e42e41f126d4555863601cf41bf87f0cb0cf22f30820fb2cf21b4920df42e838c98a0600bc5825ec607c98fbb7f1e1e6338de210be7390f87a945e14e5e2783466397405e4e5080a2908500569a740963ee43f5f3e8eff5fe30270c18f0e6c2044603f79346bc994284fe21a62eef6c74fe5dfc78f8cb0cf22f3104136363f32be9a8a138fa1820e3d)))))))))) (uF 0xe3dfd36586791798822b239323968da8a907f9))) (jU 5280270 0x214f7cf8101916379bb3f9)))))) h (by decide +kernel)
theorem uCm7 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:weu x18 x8)
 (r1:wdV x18 x8)
 (r2:wdf x19 x8)
 (r3:wuj x19 x28 x18)
 (r4:wqZ x19 x8 x28 x18)
 (r5:0<=x20)
 (r6:wiO x20 x28 x8 x6)
 (r7:bZx x20 x28 x8 x6)
 (r8:weu x20 x12)
 (r9:wjT x21 x18)
 (r10:wvy x21 x18 x6 x16)
 (r11:zFz x21 x18 x6 x16)
 (r12:wdH x22 x6)
 (r13:wdH x22 x21)
 (r14:wqK x22 x6 x21)
 (r15:0<=x23+x31+x4)
 (r16:0<=x23+x15+x5)
 (r17:woR x23 x31 x4 x15 x5)
 (r18:zsu x24 x26 x31)
 (r19:zbz x24 x26 x31 x0 x5)
 (r20:woy x4 x5 x13)
 (r21:zGy x4 x5 x9)
 (r22:zQR x4 x5 x9)
 (r23:wjT x15 x10)
 (r24:zqa x15 x10)
 (r25:we7 x6 x11)
 (r26:web x6 x11)
 (r27:0<=x6)
 (r28:0<=x16)
 (r29:wik x6 x16 x25 x29)
 (r30:weQ x28 x25 x14)
 (r31:wed x28 x25 x14)
 (r32:0<=x18)
 (r33:wdV x18 x28)
 (r34:wgw x8 x17)
 (r35:wgY x29)
 (r36:0<=x0)
 (r37:0<=x31)
 (r38:who x25 x7 x0)
 (r39:weQ x3 x7 x15)
 (r40:wed x3 x7 x15)
 (r41:ww0 x28 x18 x8 x6 x4)
 (r42:xsV x28 x18 x8 x6 x4)
 (r43:wed x19 x6 x4)
 (r44:whN x25 x14 x6 x4 x12 x3)
 (r45:wdH x26 x22)
 (r46:wdf x26 x22)
 (r47:wiF x26 x5)
 (r48:wkO x27 x23)
 (r49:zf2 x27 x24)
 (r50:0<=x14)
 (r51:0<=x15)
 (r52:zeS x14 x18 x6 x3)
 (r53:0<=x30)
 (r54:wsp x4 x5 x13)
 (r55:wsF x9 x2)
 (r56:znE x1 x7 x14 x31 x15 x30)
 (r57:woF x15 x10)
 (r58:0<=-1+(-2)*x17+x27+x7+(-1)*x25+(-2)*x11+(-1)*x1+(-2)*x5+(-1)*x2)
 (r59:bZV x11)
 (r60:bZV x4)
 (r61:bZa x25)
 (r62:(0<=1+(-1)*x4+x5+16*x9\/0<=-2+x4+(-1)*x5+(-16)*x9))
 (r63:bZV x9)
 (r64:bZV x13)
 (r65:bZa x11)
 (r66:wwj x9)
 (r67:bZV x5)
 (r68:FAX x4 x5 x9)
 (r69:bZa x13)
 (r70:bZV x25)
 (r71:wj2 x10)
 (r72:wj2 x14)
 (r73:wn7 x6 x11)
 (r74:wv9 x8)
 (r75:zuQ x18)
 (r76:wj2 x15)
 (r77:wgM x13)
 (r78:bZa x10)
 (r79:bZa x9)
 (r80:wsR x8)
 (r81:qwK x19)
 (r82:wj2 x11)
 (r83:bZa x8)
 (r84:bZa x1)
 (r85:bZa x3)
 (r86:wsR x4)
 (r87:wj2 x17)
 (r88:wj2 x18)
 (r89:wv9 x28)
 (r90:bZa x30)
 (r91:wgM x12)
 (r92:wn7 x20 x12)
 (r93:zdd x18 x8)
 (r94:zMg x5)
 (r95:wgM x14)
 (r96:wgM x7)
 (r97:wv9 x23)
 (r98:wj2 x19)
 (r99:wgM x19)
 (r100:wj2 x7)
 (r101:wsR x20)
 (r102:wqL x19)
 (r103:wqL x14)
 (r104:zvJ x17)
 (r105:wv9 x6)
 (r106:wgM x11)
 : False := by
 have r:present (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) VNx:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r53,⟨r54,r55⟩⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨⟨r62,r63⟩,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,⟨r67,r68⟩⟩,⟨⟨r69,r70⟩,⟨r71,r72⟩⟩⟩,⟨⟨r73,⟨r74,r75⟩⟩,⟨⟨r76,r77⟩,⟨r78,r79⟩⟩⟩⟩⟩,⟨⟨⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨⟨r89,r90⟩,⟨r91,r92⟩⟩⟩⟩,⟨⟨⟨r93,⟨r94,r95⟩⟩,⟨⟨r96,r97⟩,⟨r98,r99⟩⟩⟩,⟨⟨r100,⟨r101,r102⟩⟩,⟨⟨r103,r104⟩,⟨r105,r106⟩⟩⟩⟩⟩⟩⟩
 exact (jLP 48 uCqv (jLP 56 uCqw uCqx)) (load r)
private def uAjr : RArray Formula := (b 45 (b 22 (b 11 (b 5 (b 2 jVl8 (b 3 VdK (b 4 (l (q (VHA~jVi))) (l jV3z)))) (b 8 (b 6 zfR (b 7 (l (q jV30)) (l (o zpZ (q jV31))))) (b 9 VtE (b 10 VMN VRT)))) (b 16 (b 13 (b 12 (l XdC) jVlY) (b 14 xAm (b 15 (l jVlZ) (l jV32)))) (b 19 (b 17 FML (b 18 (l (o jV33 (q VnC))) (l jV34))) (b 20 XnY (b 21 (l (o jV35 (q XhP))) (l (q (jVV~wir)))))))) (b 33 (b 27 (b 24 (b 23 (l (q (qEl~whA))) XdF) (b 25 (l jVos) (b 26 FFq (l jVov)))) (b 30 (b 28 jZ1 (b 29 jPJ zMS)) (b 31 wwZ (b 32 (l jV36) (l jVmK))))) (b 39 (b 36 (b 34 (l (q (jUc~whX))) (b 35 wss (l jVow))) (b 37 jMM (b 38 xpy wmc))) (b 42 (b 40 zrI (b 41 (l (q jVox)) jZn)) (b 43 VYh (b 44 xTx (l jV37))))))) (b 68 (b 56 (b 50 (b 47 (b 46 Fna (l jV38)) (b 48 (l (q (jVX~jVR))) (b 49 (l (q VJP)) FLh))) (b 53 (b 51 (l (o zpl (q FTE))) (b 52 (l jV39) zgf)) (b 54 zec (b 55 jVlk zjZ)))) (b 62 (b 59 (b 57 (l jV4A) (b 58 VSj Vzp)) (b 60 (l jV4B) (b 61 (l jVoy) (l (q (jV4C~jVH)))))) (b 65 (b 63 zh3 (b 64 (l jV4D) zzr)) (b 66 zh8 (b 67 zl5 xLO))))) (b 79 (b 73 (b 70 (b 69 qtX (l Xav)) (b 71 zHD (b 72 zjV (l jKP)))) (b 76 (b 74 jVou (b 75 zIH (l (o (q (a (k 7) jVY)) (q (a wrF (v 4))))))) (b 77 (l jVot) (b 78 (l XbU) zRY)))) (b 85 (b 82 (b 80 qj8 (b 81 qlC (l Vlj))) (b 83 xvM (b 84 (l jV4E) (l VWl)))) (b 88 (b 86 qo0 (b 87 qhH (l jVkz))) (b 89 qqa (b 90 (l XlO) (l ViA))))))))
private def wo0:=tree85 d (rL8 [qpy,xFk,xBJ,xS5,xN4,xPt,qVy,xGy,jKu,qZG,xKQ,jp5,FeY,jAn,xdJ,xeX,qMY,qMB,qmr,qsP,xlU,qWD,qvM,qO6,xks,xoY,xcA,qZB,qQU,xhQ,zN6] qpy).get (rL8 [(uEM),(uDN),(uR),(uSQ),(uU7),(uCU),(uCC),(uP1),(uEu),(uNr),(uWB),((fun t=>jU (t%268435456) (t >>> 28))),(uTS),(uCV),(uAa),(uF),(uZ4),(uFY),(uBJ),(uBP),(uBo),(uK0),(uCT),(uQc),(uJg),(uAx),(uGk),(uEs),(uEA),(uCb),(uIX),(uAm),(uPv),(uML),(uIA),(uBb),(uEf),(uY3),(uJ7),(uBV),(uBv),(uDQ),(uJU),(uAL),(uC4),(uK5),(uCm),(uBQ),(uDz),(uK4),(uSu),(uN3),(uGp),(uK3),(uHx),(uQU),(uAP),(uAJ),(uZS),(uDS),(uFc),(uBL),(uCn),(uJi),(uHh),(uGm),(uOW),(uJ),(uK6),(uAy),(uCt),(uJh),(uTB),(uP0),(uFj),(uI5),(uEz),(uO5),(uGC),(uCu),(uOY),(uAv),(uCX),(uEW),(uAX),(uDW),(uAo),(uQ7),(uGI),(uVL),(uC5),(uBK),(uCI),(uOL),(uTC),(uDy),(uFW),(uE0),(uIn),(uOX),(uaM),(uS),(uBS),(uAA),(uIY)] (uEM)).get (uEM) 7 5 7
private theorem uCqy {c:Context} (h:known c (follow uAjr.get 59 false)) : False :=
 Gap74.udq (d 50 (wo0 0x1f1fa0a00587187e2109425f28008f5947846e213e41e25d68e61f88c2508be50008f5ab8827c8341bad84330d20f89c3e484080427215d4d0720a126200f8bff2732102017915d4c8ebf20b08e111121fb165f8c51450434c54572c0657e9020f91e7ec5ac51450571515cb0192d4e9020e81ea640febf18a28a08698a8ae5889aafd21241f03cff1ab160d78b4abc4871154408b2ea7a42a42421d2c0430e4c21161fbefea68a5d9a30c8c5d005c259039adf2c9c5d0a07f65eff7c3970e3ee10211faf065d2d1213f908212900a85f9294969842fbdfc9425f28848f20ce8015bccf20e8efe3fce7f25097ca2123c833a005261f1ccf2118de74cbc97b0f32f0f0045e3078224301f1978c10428502917c705bd57f2950a5cca860c8ec80b024c8072a3fd3b264f642b19c6afef872e1cfb84088fd7832e8cd3a244fe420848442b17fe9fc9425f28848f20ce8014783e799e42015e0a10c8443487c9c3e5408044e457533327c830278f939a8100bc8aea6470f27c83023c4483ec72fc0801621650090bf202e0fbec7c1007e42ca0120aa7202c1f958690fc9e1f8fc2508c6d2bd6468b9a122507837fc9e2784a11f4af591a23fa9a12250742f888e90fb3cbf0200588594885fc04006027fb3f0401f90b2910553c04005c1f822043512725203924048178a8c8e903f1a3f88a08698a8ae5889ab287484907c0f1f8c9e8a0ae2a2b96226a59a8748490780722344850253) (d 62 qpy (d 63 (d 73 (wo0 0xcd0d042c51303ec5f13799c63617bc0bc44cccc4b7a0faae39fd65ecbd9b165dc11d1a8d784042f0cb911e6cf917d5a9d7a18a9efccbb2ecb0cbf00d151f0011cf4412cf82f59f21393e3997c9e338cd840a3bcf10b3494f85d4a77a111fe8a888082808c22205185004140884e2a59021228e5038cbe4de6719b0a146f02f108d985d4a77a109bfd674bc719c759c0e5178078350ca8b8a08bc6081142e160be388a890082808c22205185004040982a4453021228f97c9bcce32f808147740f00d122b0ba80237a12a7e1422205a2a30a0711314c85025c0248122b004188640c291e3491624c42a4df2966fee3cd6b81a25567820f748463c5c0516a4274bc72262990a04b8048824570988640c291e3491624c42849c64597f6386ab80404955cc07b42044716008550144065c2e17da9418aa1d42435034842244202e8f940e254a8502612409258026021489c6922c8a08468b9e97f1afc7e7acc31b8e5959f8c00fd63d1817de6b72800b9483904cc0722f8e242a810a04c244122b8a019485c6922c49c8468b8d23d8e1b02024aae8f10e99f8aa7a6004087958a8e8c281c16c5f3f1c35780504957805e52d1db015259289095073178d1f1c35780504957805e455b01525928909507cbe7ce32ef028525de05ec57cde02ea754508cff1c16317cfc70d5e0101256e9e52d1db015259289090f72186950a04b0048824971412a9900d2459151094ef41894140458011102225c28195464015292291098e71a444c30e0b0cbe4d66719bc8046f9e21e68237109de8426f8c5f13799c63790046f9e216696209de8406ba2a23020a02320880c41401050220e8e4084467c10b040e5977ebd9b165f396481256baf702f0d68c1e6db92236ae5e86063acba7aeb2b0b2f0e2c880964bdcc05c05544040adb893e55c8625f8e1cbaebf3c72ef9c90526bbeb0fb0cc53db944da7528544ff2ebafcf1cbbe724149aefac3ed330cf6e53a7528505bb80e044eae789d4e272f613a81148bcf484f2ce92438262c10bca9e86257b95be73c71be48298bbf3e23d2e9628dd04ca828c9498582f840d5bd62c1acf0c40023f78931ccf8269b7f0c2809d3eb885c539cbcebf3c72ef9c90536bbeb0faecd76e530cbb75a8544fb10a55) (d 65 xFk (d 64 (wo0 0x843210cd0c2c4428fe7610c84e3d14b6c0409e4fa1b6d860e31422140bf2105e943e1fef83160c03f41912c878200886ed10952e4b8840c0ca8602fc80e0fe9f0fe7f0cb0c72e10462f70450d982e104fc84ee7ffa7e1fe7f872e1c7933028518bd01e08084520ac4b8a0008fc866e38e0ff3a7062c1b0208e2eb810a0cffa050413f884adfbfe7a7838b83a98090a38bc8078100842882fa0a8900023f8862dbc41412ff9e7180fcc3e07a427b8601e4b18ceb4e2aebe1381a84088cc06a2fc7480e0b1fc17b2ff3ce301f31f042d717401efc013b6160b886f416860d79fc0fc7f8c5830e83e01026a2eb9b36dc02820ccb8838c0ca8622f97f0fd4be77f9b1d960be4be22916d6473305ef6196dbe12dc429809b484104cc8822f913fc02d2c8a0a02c04ca91f819c0002904dc60b3abc508408d0b0662f8fc0b4b2282a4ca928b20670000a59c6b3c5084ad38b4ef9a71ec7f049c0a970211a028cd4583e2fb838383ecf67e0af8ff14f099fa0288d450382f98341b1854473088cc0792202e8fc562561a41f938fc7c41a262d2f85c0125fe0c1842a3c2317cfe6982282c97f2c001211febfc41b67e2241f6397e0400a94b280485f901707cfb1f04062965009055390150fcac348113f48b5f3e21a20b3a2aae2e0092fafe1830850884e2fc1221fe9a4b086424d14b6c0409e137d0db6c30818a100a45f7b151ccc50e6305a4073f9a6ff3ce301f30f042d717401e87c04eda05c437a1342d65c7f1a3fcc70c03e078082d45c801e44d000ec80a27e42642e63c707f34f9c65c3c10b2e2e803d0f809d079e80b8837a1342c61ff9a7ce32e1e0859717401e89c00e83cf405c4fa1342a5fe40707f3cdfe3160c3a700409a8b921c491570a09015642642c5dcfed3dfe6cb0c74f80826b8ba4735141f0b84415da1342c5bc70fe7a3b160d780204d45c90e248af40a09015642642959dfda8d96197e0209971748e6a282e4c1708825da1342a57c6c81f8d1fc450434c15572c44d5943a42483e078fc64f450570555cb11352cd43a42483c03911257) (wo0 0x4a334c145d7bfbc32c31b05fc03c1026333097c838c94784c2f8e0b1d7bfb432c33610462f70470d020f82e104fc84ae79d7bfbc32c33610462f70450d982e104fc844ff9d7bfb432c33610462f704098c983e0b867c848ff8e0b1427beff59b165dc11d1a8c5e10102f0cb911e6cf917d5a9c5e862fbcf7dfeb362cbb823435191d102f0cb911e6cf917d5a9c5e85ef7c4142c3838383fbc32c3247f00a091f0011c9925182e924fc84a3fbfcf7f4c5831e80604369c00f268d39058513f884ef3c562337f3c18b06c0502369c00f26ce15124fe211b7eb0e0e0e03fbc32c3247f0090918ba472649460ba493f212b9ffe7bfa62c18f402c21b4175c9a34e416144fe2133bf158b37f21e31c360508f41741eb6716293c3c8388d088522fc92817bdfe65865f8068a8f8008e7a20967c17acf90987f5ef7f996197e0182a31748e7a20967c17acf9095cf98197bf709423697eb00122ff9061d71c161fbefea68a5d8a70c8c5d005c259039adf2c9c5d0a07f65eff7c3970e36e50211faf065d2d1213f908212900a85f7defe4a12f84c2479067400ade679074773a2f)))) (d 65 qZG (d 67 (d 70 (wo0 0x44a110e0b7e3f5a380474a279189213830894583a2fac404d4e4f50077fe389e5cdc5c7ee1e1e5642168a05f0a45f147a263471fba7a7a2828b8ca87b2fbfe3e8b362c7ec3872a402a202f088bc63c2688c7ed3a744085c5e86d2bd9bf03e06f357f4c583017cd2af2e105a5168ed9e9010a9e70e7c1a561dbe5209084f803f05a4ff8b49e3b7c41209084f80c005c3f9c1f07e7f9dfde19619f62083d93eba63da6b976a289c7d0b55f0e7fb1fb0fa13e1fd700043e83eb8f4e9d1a38205c3ab10b2477f67ec3d6c3f5c0043ce01eb1d34d347082c33f09e3f4130982085702e2fab445850a2a8922085602112210158dc716203f9efef8b362cfd860c8cb91e178e6c999332f69931b342f4307bd04c2608215c0b8bead18066285fbe4c4bc3f8172c58301785e02f5e0079f3e7e1ff9710b5671c16fefa99271fc1359618e99381055717b9f4839f0b841bab90be273fc71f0fe38b160c3a0f80409a8bae6cd9f8504199710b1671fd89ae25e1fc0b962c18742f008175175cf988bf0a13f9710c5777dca2587c0a420050b05aca73afe5107a0f66843320503fbd317e17a2eb2c302e99780bf2fc03c7f1fcf87fd7216c3e2d3470ff5fc0f9e2c5830e83e01026a2eb9b36e1410665c41c606543117dfd13b87f0bd1759618e4cbc082e5c5ee3f8f117c1709fae43057ca3fcf2622f2172c58351780bd7801e7cf905e07fe5c42a85c5a68e3fe1f3c58b06a3e01026a2eb9b365d02820ccb8838c0ca05c2f9fc89ae25e45cb160d4bc0205d45d73e622ba0509fcb885ab3c219907cca0f82c8a420050b05aca73afe5107a0f3e6512c8a4202960b594e72a9e51072071a47) (d 76 (d 14 (wo0 0xcd005052eff32c32fc028247c004722f140f82f01451f21443f4bbfccb0cbf0090918ba4722f140f82f01451f2138fe51086420579fdfcc70c07786780d10ff4019803ce22f80cd65a42985e033419d17c83e824468644617ffcd9618e9f017abf0011c8ec534d30b90515ea154299de10c84769effe06218061fa0f70010050a962f00e7c83c41906802be0f13cbc8ae21807f37c40bb937e638602e0f01042697280f8965a0b024a897803080cb8642fc819bfecfe38b83809e7809094a8bc98788e5193b8aa8191ac90a484100cb8762f99dfebb8b83af809094a8bc98788e5193909e0aa8191ac90a4864dbc00cbbf9284be12011e419d007e33c83933c219083a7cfc2240809c1f056ab160ce8304248ab8004169310b177ba1b) (d 51 (wo0 0xb401977f25097c24023c832a02fc427c83a3bc21908c3762200650f7f2508da4011eb0152c413c41c0de10c84612bcfe7e68e8680e70371aa23d0dcb006f18b4b55dc5c381944742d90921a150f85f9211) (d 11 (d 68 (uCu 0x818a04c1044012501) (wo0 0x8e80082258949a0e9ea0e365fc6535eff59b160cdd870e548054405e1117dc5e13da74e8869a1e3d439b9e727a836d9d3be7bfceff306e30cfb10423e8b83f71c73d0ba6c9f2ed45171cbf21b5bff4fec7ebfa62c1a3261021b4e5c9ab3eaca144f1f2152cffd0fe7f1c58b061cd80f96000135e5cd9b576408332e216daee05ebdfc3366c593b0e6c4081ee4c5f0be77f6a14271ba1758f12efc198979802171707044cae886c83a10d9e50702f5efe19b362cbb82302118bc222f9d99178506dc391ba183dee05ebdfc3366c5977045442323c2f9d99178506dc391ba1758f086420a269ebf4d656160574c7f045f65ee041e2e06a61e1e56964c4ff6ae436afc7a7dfa6b2b0b1b27f0242532e474e2e0e860e0e56964c45c4846e6ae439adca11e7c9fcd8ec36024f01bc18da215fa80d006f8d2d96d282d388fc3e0d50af418e42ca68604917d1f3f1fc6c5b06c063cdc06218bf514e4d0dd0d26c9b4194e11c1c0357f215e428c685c4617ca2025162688a727a803b8edb211a47f09f7fe5e7fa666260e6e61818865c4f84f12664c6668e698986c685343babc385f19be5dfe605c619f61047963a63867aefda4926197e42ea9fbe7a3fc3fd9fe30770c1be610211fa2707f7871e1c3a13ae1c9a6e3d33489178f7c208467c4a17c207efd6feac6c2dec18188d48e85e1c6d0d0d6c98998c85e420806543617d7efeb3fa98cc26f30603086a3ba13c24668345acc984c6190a6424a06543b17fe9fd8fd7f4c583603021b4e00793567c82c289e3e42a59df9e1f9a7fdcf1cd93861fc987c243f74ed12f964e2742ca7c20fefd6feac6c2c1d4858188d45e0845e1c6d0dc958998c85e420806583817dfdfd67f531984c0ea41603086a2782089e123341b91584c6190a6424a06583d17c2210c9b41fe57f06230180af0e00308dd84110382ce20f1190cbe2210a0482b723884940cd08a2fe558800822949c9ea0feafbfe8ecd8b3f6183232e5f178e6c999b0e7ed3263668bd0c697b3a438dde7ec59f80d00f888e80f4160d0b32640244515c5414246703217cdf3dfe77f98371867d9847d1707ee0dc47a174d93ea085a8a2e397e438a3cfefd6feac6c2c1d484c188d48e85e1c6d0dc958998c85e420806543617c7af7facd8b6c03850c8d723c2f1cda66f8274c99b342f420846543517df5fd6386c0a1120a0ba0f00ece2c5324224238fc2210cfa63f9cfe664c1813dc102b5ecb870e4cb87268d7905c103769c86943e58079cdfd6386c0a11e82e83d6ce2c5278790711a110a05f083a05f3fe5d8364a80a72a5700159110819a8e0945fca5f)) (wo0 0x111005090f3dfece3361848c3c08789d463e17949f2120de4879eff6719b0a2462f0789d463e17949f211dff086420a1d3dff18b0601f837014277800c1cc26307164d0238108135c432bdfa7dfc62c180bc2f008175173439f0a1c59340a08884e5c42fbbca1597f8c5830e9c02d5e00087420459340ff502477c5d09bf31c3017078082134b9407c421cb4142184a44184065c3217ca200a5dfe65865f805048f8008e4a22107c174927e42787e10c845bb8efe1898180de13c0188fb104839f84838991a108a090af95884100cc8782fb980a5dfe65865f804848c5d239288841f05d249f90987f843320109c917e241d8712000cfc20420a1451a0f8be66ffb3f8e2e0e0279e024252a2f261e221460a2ee2a242d24292104032e1d8be109bf625fc3e0fc90012a788220c1351a0f8be677faee2e0ebe024252a2f261e221460a2e42782a242d242921936e21)))) (wo0 0x84120408a85702b37804030183005802e2f08886690287f6966fd3658605d327017a5f8020e3e882107c3faa90b15f1c16fed2cbfcd9618e98f8104d71758e7b0c421f0b841b6a90b6271fcf37f8c5830e83e01026a2e587360c1a78504199710b1771fda797f4d9618e4c7c08265c5d638f618641f05c276990bb2f281fe68b662c1a89c05abc0040e742041041781fe9510ab271c163fb4b6d961ae3e04135c5d639ec31085d30b841b6a90ad6f3f9e8ec58351f008135172c39b060d3a0504199710a5671fcd1ecc58351f008135172c39b060c41740a13d9310ad77907cc62fc080141c14b104c0033c410720f3e636080a382962098004a9c4106a0752cd2050febdfa6cb0c0ba7c02f4bf0011c8ac412cf87f50aa150fe382c7f49eff365863a7c04135c5d239e88453e170836d09a162de7f59eff365863a7c04135c5d239a8824be170836d09a162de3fa8f7f4f38c07a61e0859717501e89c84c7c2e27d09a16afe5033bfd762c1af00647b2021c42e8811641f884a93fe41721763e447feb3260c9d87264d4f8873484093413bf65d5aaa21242426188beff5b2c32fcb274b8ba4722b104b5cfb6750aa12e2f207e537f11410d30555c40c44a00117e90921161e7ea469422f845d17c832260045a9a84a1060e2b))) (wo0 0x3845002c70fe30432c326c72c2091f5c91e8a56d2493f21343eb074fef0cb0c9b4c2087b27d74c7b5ed2493f21239ee2fe1817966c593b0e6c4081ee4c5f0be77f6a14271ba16d8fe6620048c61f020402f22b169a18fe41913face400b518c3e0880bc80118b4b8959113c839a389c3f1184a117ca00118bb4b50827c83d83c80850982c81517c094131a1a901801d9f91401c3f8c10cb0c9b1cb08247d73cba56d267c846e7f980270fc421284be500118bb39715a867907c97ea1b)))))) h (by decide +kernel)
private def wqe:=tree85 d (rL8 [qpy,xBJ,FeY,xil,xS5,qVy,qZG,qLL,qFP,qvM,xgn,jAn,xGy,qmr,xbL,xiZ,qJm,zOI,qMk,qJ1,qrl,xaz] qpy).get (rL8 [(s 5 10 11),(uR),(uCt),(uFW),(uJa),(uFV),(uCU),(uAa),(uB7),(uCC),(uKw),(uDN),(uDy),(uJ),(uF),(uPy),(uEu),(uPw),(uBc),(uAA),(uBb),(uBH),(uAJ),(uIe),(uS),(uK6),(uIn),(uAP),(uDW),(uHg),(uKE),(uAd),(uBh),(uEW),(uTR),(uGC),(uK5),((fun t=>jU (t%268435456) (t >>> 28))),(uH4),(uBQ),(uOX),(uMa),(uAe),(uTG),(uC9),(uCn),(uAo),(uAS),(uE4),(uKm),(s 4 6 17),(uAm),(uPi),(uEr),(s 4 6 16),(uNp),(uBJ),(uCF),(uaT),(uC4),(uGI),(uB4),(uHG),(uFA),(uDY),(uI4),(uAj),(uA3),(uSK)] (s 5 10 11)).get (s 5 10 11) 7 5 7
private theorem uCqz {c:Context} (h:known c (follow uAjr.get 59 true)) : False :=
 Gap74.udq (d 50 (wqe 0x7c868216809895c3ec0814d0de6664f90507f1cab87e1029a002f9711b1b22790648f7defe4a159d2212b067400ade6790703f3b1100388479efdc250ace90015832601f8ec1b0be10ac83e3c721f2a04026686f3b2b82e43fc78e4d40814d0de570f2b82c3fc00e2161fde1961ae7a6082ac0e6a09c9b28008f908c773a6628222202507058bf6c5e7f9961ae7a6208ac8e4c8e593178e2a41fe42a1bc89bf70942b3a4002fd5c413e4190ddfd70f03e3f9285674884ac193005261f1cec2419dfc405b7e91410c71c9448f80cafd2041f17e10ac80fe40b5f934a119ce91348f00dabea083e2bff2059b4a159d22691e01b56a6a083827c1be9bb4281081823c6400e0b1977f250ace90015832a02fc427c8381fb089bf92856748005fab8827c8321ba126fe4a159d2002fce5c6e33c83417c215907ea1efc9a508ce7489a3e0c8980117d425088271fa91a50ace91347c19130022d4d42507c1f221038e0e0e02030a1521d0243401e5080a82f8314548ec246c0f2880901e344920c2a83a4241a4097840118488203803850245) (d 62 qpy (d 67 (d 69 (wqe 0x21c230817d2a044ec0b2bdc1c060106142a4388486223ba101729f0a28a92499dd100e27d606d0b1c86602184840100856ec2208364b890a0d) (d 4 (wqe 0x109190038cc2c5052eff32c35cf20a09380472511083e0ba493f2130de52eff32c35cf209091b2472511083e0ba493f2130de44e13cd9403bfe7597fcfe3f43fcbc7fe2e1725c8bfaf3781c0ff4c7039fd067ff572b8dae88ba221ee95fbc55c40a20580088e84c865c886e0454213bfebc579ff9e5e1e067e45f9e1414ae7ce3e4ce0e5eade94946ee85743739c497864eff59b1685e89eb0811397f2605e99b7f06514032ee86e8666f8b1977f250ace52015832a02fc427c8381fb089bf92856729005fab8827c8321bb31410c9bfccb0d73c82824e0f3cba3e0ba67c8446b90c9bfccb0d73c824246d73cba3e0ba67c8446ba126fe4a159ca402fce5c6e33c834179522443fa6cb0c73c8bcc9d3e4722b104b4cfb6750aa1316f20cc50febdfa6cb0c0bbcf20bd36011c8ac412cf87f50aa148ee2c387f8a7f9b2c31cf3c84135d9039e8025be170836d09a1599e3fc53fa6cb0c73cf2104cbb207227000b3e0b84ed09a1618efe20fe228218e3929aa2063904abaa00b90b21297ffca7e4d284673945d23c892eafa84a0f09e3fd6cb0d73d3274bb24722b104b5cfb6750aa1296e2b) (wqe 0x44400b46110e52c7bfccb0d722f308256472644215b4924f484a3bda3e7bfd9c683d17b1095a03d342457a9d844c394b1eff32c35d0bac9d2e2ec1c7d1042158b9d7d5485437ad1c6694229c9ea0586c7fd646c459b1685e40fb0e1d0911d0608bc03748cfda74e6c50bd0d57f7f63fff8b362d0bc179f618323462f1cd9332471cfda64c6cd0bd0d4df5fdbfd6575de5e1ebe4de1414ae2e6ce3e4ce0e5e4be0cfbd2928ddd15d0ed774bfe47e3b277f5c59b163c8bd3b08113a317866dc91e3b4890dba17a1b1beb11ce0e0e17cff32c33c722e17ac2090bbfc71e2e74d5b492362f721698efdb34ff9cb87363c8be70c19598f2660cb9332ee99327f217adf453d401c2fedfeb2baef05f1e1ebe4de14144bf17eb9b838fab938397a19f7a5252b8b972ba21ace3fc1f8bfaccbb8178e1d79370c188bdb02facd831eac9832e4ccbba64cac597f220abe9438ab7c5fbbf902c4205b93478b85d18035100556a3847c2c55da5fddfe605c61ae4d8411176817a9a08ea92096ada492a297a43353c799f9b440063200827041840a241b4bc4870ff63f43f627c3fae00087d07d71e1cf8f0ecc03efc102e1d58866a3ff3cfe1f3f363f58021ee03ece31f9c66f01ef8858cf8589fcf36297ef157102881600209fa132197221b215084effaf15e7fe79787819f917e785052b8b9b38f9338397ab7a5251bba15d0e5374fe2d2fe4e0b1582cae8b020108ea475701b1d26a4717121118e57108281970f92f283fcd867bfccb0c73cf2080136c1e0b6df0b841b6a90a927ff3619eff32c31cf3c84135dae0b6df0b841b6a90a11f226fdc250ace5200bf57104f90643766287c07e9fe6586b9e41c327008e4ca63c1f3c17e0100ab0b1177c07e9fe6586b9e41a323648e4ca63c1f3c17e0100ab0b1173e34ff786586b9e59412b239326da760100ab0950f842a44412fd34a119c8b05a938f831f000549f59ca2129ff207f412fd34a119ce05a938ba418f8002ab59ca21320e3fa09b4a159c0b527174831f000559f59ca2121ff06fa6ed0a0420608e45))) (d 65 qZG (d 64 (wqe 0x842b2044fa62979502002b22c6f3661e7f20db1efa628f9502013345653661e7f20d11e44fd30ad40814858de68c29e1e7f20c124201125efa62b50205345653471e1e7f20cb1e09) (d 73 (wqe 0x453112a8c50228250e4ec3626fc20c36e382cf4bc9c4c53b7445583a60a95d553ba0f35f2f2f39314edd005efdc7d113ba0d34ef92e974a1595c884ac19d002ab54cf20fb3e2b8c50228250a4d450d89c0f420d32e09) (d 17 (uNp 0x1587d8102932b169b30f14bb9) (d 74 xGy (d 76 (d 14 (uBJ 0xbbdfc942b22e442560ce80155aa679) (d 11 (d 68 qmr (wqe 0xe0e0e03fbc32c324722f3082564726495ed2493f21196ec7bfccb0cd1c8bcc209591c9904b56d2493d2128ef48b0d9393d402ff99974e3cf8f2607e58ff142898beb3647efda33fea95271fa1a1be95f17d69c3f70942108c9a002fd38b8d4213e42485eaa3abac2ca794d30756044609f39fe33efdcbcff4c0ce4c4c3c89e9cc2828bd0df6cec89f1c99d5cd29291c1cb8ae88d07da0a9a7be6f7d2efe41b10816e4d1e2e270944ba89cad4708f86083f1cac7dbbfbc30c30d713610427d32cf4b69244e2e854e7d54e7cf1ffa79fd9c26030984d4e4d308040be530fa3c9e67518f0cb8e5d3482411e0f2f7912207323bfc5e3c003ea7647040f8760619a8b0852f317c3cf83d5a9fb8421084e2680027a4a74b5082f06112970c12f66a3afbf70942519ca4017eae209f20d09f359a4c582f5cb64e040efe64f0fedc4ccc4ccc13d39850523839f27be72771e7e694946ce8ae874ff8efe64f0fedc4ccc4ccc13d39850523a327be72771e7e694946ce8ae870fbc75653543358594f290813e73fc27f79fdb8989898987913d3985052383813e999913df3ab9a5251b3a15d109efab4632ba6c911c023ef48ea544092296f050a28c0752fb39b7ec4c48070a404e8443be6e44e15060921509d2faeeb8b8fb77f7861861ae26c2084fa659e96d2489c5d0a9cf6628aecc4db7f78658660e45d05045c804fbf05d249c5d0a86f3b3e6dfde19619639e4121236bbf05d249c5d094b78bc98feeff30c30d70c7b08227d32cf3ed5b4925e138efeedcddfd17966c59302f48f588103dcf8be77f6a14271ba17bcf4d508047d8ba1d4a88100500716de0a1451a1025f5505eb8335fcd9fd30172cd9b04093951a3cfda9464892f854efba3dfd17964c5a71e04f588101ee1e64c8be73fb50a09c6e860ebb336141386263fcc8d8cc06e302e828213e409f1f63e05d244fc85ce7b4361fe6786481f1a0909f440bdc7d8fa044d244fc854e7ac3918f7f786586b8e05e61043d9fe9bf69249f9090b761fb84a128ce5200bf57104f90644f125f)) (d 68 (uA3 0x16fe3dfc942b22e442560c9832ab54a4e2d) (uAJ 0x7cf7f9961ae45e6104ac8e4c8e5ab692a527)))) (uSK 0x16b87d8102916379b30f3f9)))))))))) h (by decide +kernel)
theorem uCm8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x29 x19)
 (r4:wqZ x20 x8 x29 x19)
 (r5:0<=x21)
 (r6:wiO x21 x29 x8 x6)
 (r7:bZx x21 x29 x8 x6)
 (r8:weu x21 x12)
 (r9:zfW x22 x19)
 (r10:wvy x22 x19 x6 x17)
 (r11:zbD x22 x19 x6 x17)
 (r12:wdH x23 x6)
 (r13:wdH x23 x22)
 (r14:wqK x23 x6 x22)
 (r15:0<=x24+x32+x4)
 (r16:0<=x24+x16+x5)
 (r17:woR x24 x32 x4 x16 x5)
 (r18:zsu x25 x27 x32)
 (r19:0<=x25+x0+4*x5)
 (r20:zbz x25 x27 x32 x0 x5)
 (r21:we7 x26 x13)
 (r22:web x26 x13)
 (r23:woy x4 x5 x14)
 (r24:zGy x4 x5 x9)
 (r25:zQR x4 x5 x9)
 (r26:wjT x16 x10)
 (r27:we7 x6 x11)
 (r28:web x6 x11)
 (r29:0<=x6)
 (r30:0<=x17)
 (r31:wik x6 x17 x26 x30)
 (r32:weQ x29 x26 x15)
 (r33:wed x29 x26 x15)
 (r34:0<=x19)
 (r35:wdV x19 x29)
 (r36:wgw x8 x18)
 (r37:wgY x30)
 (r38:0<=x0)
 (r39:0<=x32)
 (r40:who x26 x7 x0)
 (r41:wiS x26 x7 x0)
 (r42:weQ x3 x7 x16)
 (r43:wed x3 x7 x16)
 (r44:ww0 x29 x19 x8 x6 x4)
 (r45:wed x20 x6 x4)
 (r46:whN x26 x15 x6 x4 x12 x3)
 (r47:wdH x27 x23)
 (r48:wdf x27 x23)
 (r49:wiF x27 x5)
 (r50:wkO x28 x24)
 (r51:zf2 x28 x25)
 (r52:0<=x15)
 (r53:0<=x16)
 (r54:zHm x15 x19 x6 x3)
 (r55:0<=x31)
 (r56:xNu x26 x13 x19 x6 x17)
 (r57:wsp x4 x5 x14)
 (r58:wsF x9 x2)
 (r59:znE x1 x7 x15 x32 x16 x31)
 (r60:woF x16 x10)
 (r61:0<=-1+(-2)*x18+x28+x7+(-1)*x26+(-2)*x11+(-1)*x1+(-2)*x5+(-1)*x2)
 (r62:bZV x11)
 (r63:wn7 x26 x13)
 (r64:bZV x9)
 (r65:bZV x13)
 (r66:bZV x14)
 (r67:bZV x4)
 (r68:bZa x8)
 (r69:bZa x26)
 (r70:bZa x11)
 (r71:bZa x13)
 (r72:wwj x9)
 (r73:FAX x4 x5 x9)
 (r74:bZa x14)
 (r75:zh1 x4)
 (r76:bZV x5)
 (r77:wsR x8)
 (r78:bZa x10)
 (r79:wgM x14)
 (r80:bZa x9)
 (r81:wv9 x8)
 (r82:bZa x1)
 (r83:zdd x19 x8)
 (r84:wj2 x8)
 (r85:bZa x3)
 (r86:wgM x15)
 (r87:wgM x3)
 (r88:wgM x13)
 (r89:wj2 x3)
 (r90:wqL x8)
 : False := by
 have r:present (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) uAjr:=⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩,⟨⟨r50,⟨r51,r52⟩⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩,⟨⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩,⟨⟨r62,⟨r63,r64⟩⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩,⟨⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩,⟨⟨r73,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩⟩,⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩⟩⟩
 exact (jLP 59 uCqy uCqz) (load r)
private def uAjs : RArray Formula := (b 50 (b 25 (b 12 (b 6 (b 3 jVlj (b 4 (l (q (VHA~jVi))) (b 5 (l jV3z) zfR))) (b 9 (b 7 (l (q jV30)) (b 8 (l (o zpZ (q jV31))) VtE)) (b 10 VMN (b 11 VRT (l XdC))))) (b 18 (b 15 jVww (b 16 (l jV32) (b 17 FML (l (o jV33 (q VnC)))))) (b 21 (b 19 (l jV34) (b 20 XnY (l (o jV35 (q XhP))))) (b 23 (b 22 (l (q (jVV~wir))) (l (q (qEl~whA)))) (b 24 XdF (l (q (FrL~qGQ)))))))) (b 37 (b 31 (b 28 (b 26 (l jVos) (b 27 FFq (l jVov))) (b 29 jZ1 (b 30 jPJ zMS))) (b 34 (b 32 wwZ (b 33 (l jV36) (l jVmK))) (b 35 (l (q (jUc~whX))) (b 36 wss (l jVow))))) (b 43 (b 40 (b 38 jMM (b 39 xpy wmc)) (b 41 zrI (b 42 (l (q jVox)) jZn))) (b 46 (b 44 VYh (b 45 xTx (l jV37))) (b 48 (b 47 Fna (l jV38)) (b 49 (l (q (jVX~jVR))) (l (q VJP)))))))) (b 75 (b 62 (b 56 (b 53 (b 51 FLh (b 52 (l (o zpl (q FTE))) (l jV39))) (b 54 zgf (b 55 zec jVlk))) (b 59 (b 57 zjZ (b 58 (l jV4A) VSj)) (b 60 Vzp (b 61 (l jV4B) (l jVoy))))) (b 68 (b 65 (b 63 (l (q (jV4C~jVH))) (b 64 zh3 jVou)) (b 66 xLO (b 67 zh8 zRY))) (b 71 (b 69 zzr (b 70 zl5 (l jV4D))) (b 73 (b 72 (l (o (q (wpB~jVy)) (q (a (k 4) jVa)))) qSO) (b 74 (l (o (q xII) (q Vdb))) xzV))))) (b 87 (b 81 (b 78 (b 76 zHD (b 77 (l jKP) zIH)) (b 79 (l jVot) (b 80 (l XbU) qj8))) (b 84 (b 82 qlC (b 83 (l Vlj) qMF)) (b 85 xvM (b 86 (l VPW) (l jV4E))))) (b 93 (b 90 (b 88 zjV (b 89 qo0 (l FqV))) (b 91 (l jVkz) (b 92 (l (o (q (a (k 7) jVw)) (q (wrF~jVd)))) (l (o (q (VSN~wgF)) (q (Xov~wgT))))))) (b 96 (b 94 (l VO3) (b 95 jVhM (l VTn))) (b 98 (b 97 qqa (l VNV)) (b 99 (l (o (q (jVx~wgF)) (q (qfI~wgT)))) (l ViA))))))))
private def wzV:=tree85 d (rL8 [zOt,zRk,qnJ,xjj,xjK,xbM,xdP,qxl,qwN,qV1,xem,xna,xhW,qWM,qKa,xmm,xgE,qKp,qKd,qj5,qvS,xcp,xkR,qPZ,qbW,qQ3,xeL,zX5,xfb,qtj,qwC,xju,qGE,qMm,qMZ] zOt).get (rL8 [(uBP),(uBm),(uQd),(uBV),(uCT),(uJg),(uKj),(uGk),(uNn),(uR),(uQG),(uEM),(uU7),(uDM),(uKp),(uSQ),(uG0),(uEP),(uNs),(uP2),(uFW),(uE0),(uE1),(uEu),(uNr),(uE5),(uCC),((fun t=>jU (t%268435456) (t >>> 28))),(uCA),(uBz),(uTR),(uDN),(uF8),(uJe),(uZM),(uN2),(uCj),(uGm),(uDS),(uCm),(uAa),(uF),(uJa),(uFI),(uFa),(uAL),(uBQ),(uMl),(uAJ),(uFc),(uJ),(uSv),(uIn),(uC5),(uKk),(uAm),(uDQ),(uDx),(uW),(uC4),(uK4),(uIm),(uJh),(uSx),(uVp),(uCV),(uWz),(uaM),(uDz),(uGC),(uS),(uTB),(uEW),(uFk),(uCJ),(uDy),(uLH),(uLT),(uAP),(uAS),(uTH),(uHw),(uAU),(uCW),(uDR),(uHM),(uFj),(uI5),(uHq),(uQ9),(uHx),(uBK),(uHv),(uBS),(uFh),(uGt),(uTC),(uCD),(uSz),(uBL),(uHl),(uMQ),(uAy),(uB0),(uCn),(uOW),(uA3)] (uBP)).get (uBP) 7 6 7
private theorem uCq0 {c:Context} (h:known c (follow uAjs.get 60 false)) : False :=
 Gap74.udq (d 63 zOt (d 52 (d 64 (wzV 0x104382cc61e6718be32008de81e01a240a188277a1108ec61e6718de4011be78859a788277a0e87e630f338c5f190046f40f01112010c337a1086e2c3810fcb366c597ce5920495aebdc0bc35a3079b76488dab97a1705e2e73cf1cbbe724149aefac3ec3314f7651369d4a1400e102e30432c32f78c80172fcd1c7f14529d84fd721300eb9cf3c72ef9c90526bbeb0fb4cc33dd94e9d4a1304e10383cce7197c64025aef40f32916ec480bae7a1183e539f3f3f1f2f0e7c9c1d39aefec03f9b41105f76750102ee73fa1a02e38b99ce32ef32013d77a87ba56ec504bbeba1101e4e73cf1cbbe72414daefac3ebb35dd94c32edd6a1400e15) (d 66 zRk (d 67 (wzV 0x111342d385a38524a39f93c2508da4011eb00029e209f20d9affc9f0cb0c5d8648247c81c0181211ca0011f21299e4305143b31f36fd13020113817d4cdc9f20c18e3e9e260402f02fa991c4c9f20c17f143b192d293011f84247f91410d30555c4000300118e9021096e7e10d1fe450434c1557108200118e9021015e10fc2117d1415c155710000c0042d5e9021015e7e232f4a117c22e8be4420045aba820f14e112033303e24103ea61002858296209c006bca20f93ff1208e61014b052c413800957ca20e12f302a22101a131d30105fd7df242810543e12e5a2c280280c18a63e2a21391e3fe7f6c98b061d3835abc4871154408b63d21521390e11f6f080c52ca008105578a20b0fefdbd1416555cb00058512d5e90920e0af202a017da48a082982b2e5a000a4afcf40f8ee1085f78a08a0828b8575cb3c2084255f962108df25287137f4610a0e2b51e16557c820c8cf2d31fa4dfe450434c15572c44d58e90920e8befd257450570555cb11352d5e90920e0ae13028b24944480b484420909e3f) (d 65 (wzV 0x118392c2d106b143b3010f8abf8200507052c41108006b8a20e25e2a107a23342fdf4e69cb8736e50223f5e0cb9f7568d1227f20e42424171bf1043143b2130fc642d3fc8a086982aae206829c007f8221115efd8a2e686897896978619217ba01f8860c21424139be11307e3441facd1410d078555c40cd014e00a9621224efc689e68a0a8f0aab8819a02eee00a96210a3e8211102c6fb112202f0204752e27644f20ca2ebfc60c7872e1c6dca0423f5e0cba7a2427f21042522159bf143a1a131063143a1130bf785f47da14082a1f0952d2a70d31e090821221e2fde67da14094f84a96953868aabe090821120f307f507eb3450434c15572c44d58e90920f9fffd4f3450570555cb11352d5e90920e0be10392d102c6be377f8c1972e1c6dca0423f5e0cba7a2427f21042522161bf143b305f1d6fe42810543e12a5a2c29c060c82fe090821391e7a731067f05e05e92412e1384e191b30324f111760b9142fcf4169ef143b31fcfbc8100050f02ca8a08c30243ba092b122121de7ebd040173c0bc5d284c60a12bd0a4bc92111cf2d10382c6a3c6e7fac5972e1c6dcb0623f5e9d3d930db87213a1242524181be63143b302a221253) (wzV 0x393539105a922d105292b5fefb1e0c583662811b4e5c99b365d1d124fe212a6ee510b27bfe7838b83b38b031ba79793a7d8989e2721043520169be929a8b3511385a4a928a19))))) (d 51 (wzV 0x1390910c4efc4f09421f457ac0048a0f20c2261a109bf143b301104aa5fd7df242810543e5265a2c280280c18a63e2a21391f04aa3fe7f6c98b061d38b4abc4871154408b63d21521390e10fd9a12845f289a2f9060120045abab20faae7ecd09422f944d17c832260045aba84a1014e0a39102c3f3dfaf4d14bb3461918ba00b84b20735de5938ba14a9f93bfc9f872e1c7dc20423f5e0cba7a2427f21042520159bf143a10723af368a080a931f509e17a58a028186524af9521499ea310f9dfae9425f28848f20ce8015dccf20f28f143a107479fc448101383e4a5562c19d06084915f00082d2621627ea223) (d 66 zRk (d 65 (d 70 (d 14 (wzV 0x12c51114dbfaecb0cbf00a091f0011cf44121182e99f21329f143a107fee3cc0fc87c1d184f6301e807998f2eb86ad784d41e610213301a9beb310536febb2c32fc0242462e91cf44121182e99f21330f143b3010bf8cadff2c560b0ba1fc08844b5239785ce60f07900fc4a24f989c2621cafe3f8977f6f38c07a61e0859717501e89c84c8c2e27d09a16aee10fe566cb0cb8f8104cb8bac72cb0c32172e0b84ed72152defe2cf38cb8782165c5d407a2721320f5c2e27d09a14ace10a65c64e510123c40915480aabe1217) (d 4 (wzV 0x12c2c5110536febb2c32fc028247c0047251108460ba493f21432f143ab3114dbfaecb0cbf0090918ba47251108460ba493f213a9f143b31fc157fcc5830e9c01026a2e4871e4410a470a0833213216b5efe166cb0cbf0104cb8ba473d108a5cb82e1036d09a152df211051d31efebb2c3360a091f00f4db82e923ecf211b4e7d8f7f5f38cd851231783edb85e51fc87a1133f143b30503f98a365bf6b0d8c174f0174be009c92294422427f1860e3142c1a1be3f9d34fedb2c31c9f0104cb8ba47265782e12051f21532e50ff31437361b197c05d2f8027248a450bac22427f186103142a191befe3934f62c1af00409a8b921d0af50a090147e213b1e82121f) (wzV 0x1012d2850b515102d40adfdf162c1b01810da70034994108e16144fa21443ee4e4e42f9feb160c49f0028123f00043a1327e15124fe21431e6cff71c3150182470f0087847451c58a4f0f212beeba9a3b337fef38c07e61f03d213dc31096309d6bc54d4ae13a210223321a1bf342cffefad265309975c08590c8f1c9ce040289d0e450f94d26bf421765329eb21ec2eff78bccb0cd82c34c727c03d326d35d02ed336d0ba152df211510423a3c82d3ff638601f81f01a213d0698608e5ac2a24ae8102032e191be85a50f0c488040446f84820b3ae2d2110405b8f7f5f38cd851231795a8c8c2f28fe521241f143b303f90f2169ff638601f30082d45c868808e8e2841fa615c0e7f21e42e7e386b80416a2e434404720fa2841fa6143ff11412efebb2c32fc0242462e91499108460ba493d21429f143b31fc21a3fec70c03e078082d45ca1826843238a10d96215bde3f8435fc70d43c0416a2e50c13421883e8a10d96214bcf34b4e4e4e5102f9fee3862987805091c5ca01f134fc58a4f0f213bee922ffbb160c7a01610da0bae4d193217416144fe213a6eba9aff78bd9c66c30d603d31783ec9eb41f05f59bd0ba14acf1043143b307f1828ffb1c300f81e020b517280584d045471421b20b2173defe3057f1c350f0105a8b9402c26822907d1421b20b215bceb5203315102c2237f50076f00c3fa90e230a20e1351c101bf8bbfd8cdc017eb6209f20e225140d9be3b30502fea971fb561ac5823a48708b89770440b8f52040302227ea18ca86125142c1f1be2dfc7224ff98b061d09c0204d45cc0e74205570a08352e216b5e3f80f0a3fec70c03e078082d45ca0261357c50a0572132173ce507fb8a5361b1962f02e97c0538fca5242eb0ff17861031428181be2c3f8e453d8b06a4e01026a2e6073a102a750a08352e215a7e7f1d9d8b06a3e01026a2e587360c1a750a08332e214bbf20334c970c410c4880407584820b3ae722c50272cd9b165e784542af2ebc21217869c48f368c8baa537e97a1939e4e59b362cbcf089055e5e3b217869c48f368c8baa537e97a1838e506339c66c28565de05e6727a30ba937a7a10b7f8638e1b02025add3c63a68e2a4b64f20fb6e5f))) (d 14 (wzV 0x511197fbc34cb0cbf00b0d1f00f3cbb1ec982ed9f21348f143a103ff79c603f30f81e909ee18079008b8d6b5e29e8d6b84e07a10223321c1bfff6cb0c74f80bd5f8008e47629a6b85c828af50aa14c5f1062ff3c193160d780140d1c2eb8f566d02b67e21347f143b21303f9e533f9e532c31c9f01050b8ba472d14d182e8144f8fc17c6ffde53b29961afc04145c5d23968a6bae1740a2f8fc1545e104c970c4e48806240444a880b3af2d307f5d0ff63f38c07a61e0859717401e89c00e8c2e27d09a1744e7fa9e78e1a878082d45c801e44d000e41f4513f213215c0e1217) (d 20 (wzV 0x2d1032ff786996197e0141a30bdcbb2c7b260bb4d3f21448f143b2d30103fae163fc2e7e7180f4c7c10b2e2e803d4e009d185c41bd07a1954efeba1fec7e7180f4c3c10b2e2e803d0f809d185c41bd09a17d3e10ff42d8bbc70d47c0416a2e400f28e0023907d1421b20f20e203301a9bffea79e386a1e020b517200790f4023907d1421b21320e2032e191be11888701170c988242e24248880c52e12112d1134450cb4e3f9fc0fcc70cff0823503d078076d3f28a4f112133eeb41c3f7cdbfc5fa69c0bc70e7dcb1f2e3d382b807d7ab34c18ba64c9c39713a1dd1ec3f90fe7fa65c787623031f417a0faeaec8ae2c9e2721547e3f3ed7fb63616f60c0c46a4742f0e3686a6b64c4cc642f2104032a1b1be7f3ed7fb636160ea4260c46a4742f0e36868e4ac4cc642f21850f143b317f3cbdfdbb362c0bd3f048959723a605e393268d191724c0cbda17a1bcfe2fe7b3b362cbf8244acb91d302f1c9934685eb91724c0cbda17a1a4ef34b5113c450d41441dff8e279737171fb8487959085a2823e17c51e898d1c5ca0a6e9e9e8a0a2e32a1fcde7fc7d166c58fd840e548054408f0bc63c2688c5c811b4e9d1021717a1c4cedb7e06db67f03f18b0602f9a55e5c20b4a2d3db3d2021531e1cd23f43df7f71e3f7843dc07d8c44f2797d002621633e152ceab7f4f19c67f08525c5e0f239357e949b506a12c1f0c44ca327f1bfa61e6719fc42462f0789d5e5f529389a13cbe1c7f1bfc7fa67c381f8e1cd8a63e5c7a705708faf5669821364c9c39713a1d4aec2927e9f9d3f6005c77fcbb461037d320c3241a119bf10bfce2ff3e064e2e0e169e0220044ea2f5e06ce8e2a444ce5e21949f143b307fbc1fd0fb62c18741f008135175cd9b470a08332e215bbeff798fb62c1a8f80409a8bae6cd9750a08332e20e30328171bf211039bfae4c58360241135175c9a3470a891fb1e21326f143b303fbe4fef93160c3a70040ba8b921d093470a090147e21627e7f7db93160d780205d45c90e8499750a090147e2143be824f) (wzV 0x2d1065fef0d32c32fc02c347c03cbb2c7b260bb4d3f2145cf143a103ff79c603f30f81e909ee18079004b8c275af15352b84e07a10223321c1beb2112110eb143b34ffd8e1807e03c06884f40803ce4965ac2aa0828e0f2102342e1a1bf2d10b445350ce21c7ef9b7f8bf4d38178e1cfb860c7cb8f4e3c39f5eaccbba64c9c39713a1ccaeff1bf9be9b06e30cfb10423e8b83f71c73d0ba6cbf2ed45171cbf21b5be7f3ed7fb636160ea42c0c46a2f0422f0e36868e4ac4cc642f2195afed7fb63616c00e0c0c46a3f0022f0e36868e04e4c4cc642f218daebfa7fb31984d4e0417038de8278200404f4f1098cfc8ae280051c5f21c59eb5143a7af7feecd8b02fcc6708f521dee0600bc75a311ab5e0aa6a5862e1dc17a1242332211bf133444b510dd447f8fc73c70f259e208896881f091f19a26d323ea283650fa1858f40db0d3d0acafb3d0d41441dff8e279737171fb8787959085a2817c2917c51e898d1c8ee9e9e8a0a2e32a1ed7eff8fa2cd8b1fb0e1ca900a880bc222f18f09a2323b4e9d1021717a1b56edb0a1cd3030ccafa92f2b5103f8f7f9e1636167f60c0c46a4742f0e3686a6b64c4cc642f218d0e92f310bf3d05cbf92f0c98b0602f0bc05ebc00f3e7d1c3ff2e216bbf143a27860ff4e164626061e8e00623ec42e0eda46a422a2fe4e2104032e1b9bf2110eb143a3a230bfd1cd62b0580bf2e02328f590030ba0c964b54094c6290380d1ee21e55e8251)))) (d 11 (wzV 0x1385140fd2fdf0cb0cbf017f0011cb44b1ed34119051f213e1f10bcefe9f0cb0cbf017f0011cb44b4e119051f212b0f143aff6273c18b0601f9c0194740438b2234daa12a408147e21760f1940383f79f63fae196197e0208cbdcb46d340b8413f213dfe3f79f63faa196197e0208cbdcf2e134d02e19f213dff1039cfb2fef5c32c32fc04118bdcb760b8413f211b4fcfb2fef5432c32fc04118bdcf2e1182e19f21234f143b3038febb0ff71cf0cb0c727c04118bdcb760b8413f213a9efebb0ff71cd0cb0c727c04118bdcf2e1182e19f21429e39feb3e1c783160d780208e2eb8b47ea14104fe21326ffeb3e1c683160d780208e2eb8f505d42867e212a6f103874efe9f0cb0cbf010462e91c992d382e12051f213b0fd3bfa7c32c32fc04118ba472d129382e11051f213a9f143b30383fb6fe7f3c32c31c9f010462e91c992d382e12051f215b2efedbf9fcf0cb0c727c04118ba472d129382e11051f215ade38ff5f3c32c32fc04118ba47264b1fcb82e12051f21429e3fd7cf0cb0cbf010462e91cb44a1fcb82e11051f214b2f35103844b43fdcf0cb0c9b4c2087b27d74c7b66d2493f21230e7f81e31c34cb0823503d0780743e5144f1120e23524159be3f8dff321f39e39fe2088c5f07c67ab65fa8a270fa155ee513cefebb2c32fc03c747c00472d14d182fd1051f21432e4f3bfaecb0cbf00e1d18ba472d14d182fd1051f21429e9220416230f4055de35) (wzV 0x513940fd4fd8f338cd83d4711e20998f47eb514baac7a13eaf113cdfd21ec3ccd0751830f209b1d4e0d2d543c60e21424169bf143aff6273c18b0601fa0ca3a1e0402619936a84a957e21569e39109e7bfaf66c597704746a31784040bc32e4479b4645f56a717a1968f26010660b40566f403f4bfecb0cbf00d151f0011cf4412d34d02f59f21467f102f3bfaecb0cbf00d151f0011cf4412d182f59f213a9f26010660b40566f40387f0c599c62e3c0a2232ea07aa40945ad02f289c7a14e5ffc3a19618bf009088cba473d10484d3405d19f213e4f1039013874efe9f0cb0cbb010462e81c0181201560b8413f214b2f3cf7f5ecd8b2ee08d0d4647440bc32e4479b4645f56a717a1863f8c6338cd840a3bcf10b3495185d4a77a1037f0139d37f4f186c65b00a1117183801110c01505867861462ebcefebb2c32fc0305462e91cf4412d182f59f21330f9998799a060a372bc9364a885acbc60821424129bf143b30383fb6fe7f3c32c31c9b010462e81c0181201560b8413f216c6efedbf9fcf0cb0c726c04118ba07000884801582e19f2162de38ff5f3c32c32ec04118ba07006048049f2e0b8413f2152de3fd7cf0cb0cbb010462e81c0022120027cb82e19f21532e2b))))))) h (by decide +kernel)
private def zk2:=tree85 d (rL8 [zRk,zOt,qnJ,qxl,xom,xhD,xa6,qwN,zX5,qj5,qMZ,qXC,qrW,jER,qL0,qZJ,xyL,xFe,qHa,jjF,jzi,jDj,jIp,jo3,jaV,jiP,xxW,jtu,xEs,xJ7,jhX,jDZ] zRk).get (rL8 [(uEM),(uDN),(uFW),(uAL),(uS),(uFh),((fun t=>jU (t%268435456) (t >>> 28))),(uAD),(uC5),(uAX),(uGG),(uK8),(uNr),(uF),(uPw),(uKm),(uHl),(uA4),(uBq),(uDW),(uJ),(uQR),(uFc),(uCV),(uHg),(uKE),(uN2),(uBQ),(uH4),(uHX),(uAo),(uAv),(uMa),(uAe),(uAS),(uCJ),(uCI),(uFV),(uEr),(uF2),(uGJ),(uWB),(uBJ),(uBS),(uCt),(uaV),(uZW),(uVo),(uDy),(s 6 11 7),(uAB),(uB4),(uBj),(uEC),(uMu),(uLT),(uJh),(uE),(uF4),(uSh),(uB),(uCF),(uZu),(uCj),(uIm),(uFk),(uY2),(uOc),(uHp),(uGD),(uD0),(uEY),(uAP),(uFa),(uCC),(uDz),(uI4),(uOI),(uMG),(uP0),(uK),(uIe),(uNq)] (uEM)).get (uEM) 7 5 7
private theorem uCq1 {c:Context} (h:known c (follow uAjs.get 60 true)) : False :=
 Gap74.udq (d 66 zRk (d 68 (zk2 0x2286cc04343f41143f9bbfb81778658605de790660f3cdd8097c848578e0b3fb6ff31cf0cb0c73cf21046c81cd4014e402e104fc8561f8fedbfdc73c32c31cf3c8411b5cb6ec02e104fc84e538fedbfcc73c32c31cf3c8411b2073d0013900b867c85413942fedc7e7cd2cac2c08edcdc09e08becd883c5c0d4c3c3cad189fed5c8704f8e0b17f6efe7cd2cac2c5cdcdc6c090954bacb05c0d34303cad188b8908dd55c8784b97f6efe7bd2cac2c5cdcdc1c09094cbac9c5c1d0c1c1cad188b8908dcd5c8784b8bfb77f3f69656162e6e6e0ae090964bacc05c05544040ad188b893e55c8764785827e7cdbf44c0804cc8ee66e4f905c670b7cddf1fd228214d341310be1f6280a06194c79521410eccfd0444fb77d02b02002b22c6f36e1e7f20d8fefb6fd02b020133456536e1e7f20d0eed12c50feddfb6cb0c0bbcf20bd36011c8ac412d187f50aa148de382cfe12efedb2c31cf3c84132ec91cf44229182e1036d09a1687efe32efedb2c31cf3c84132ec91cd44125182e1036d09a1687e3f84bbfb6cb0c73cf2104cbb247227104a460b84ed09a1684e24fe6dfc7b4cb0c73cf2c5e8f91c8ac412d8ea1542717c2bf413e6dfa2604026686f33727c82e339fcdbf8f699618e79e989d1f239158825b1d42a84e2f85667e0868283ff3a1961ae780b80bd36041c93441084175c3fab90a8571c161ff3a1961ae78e020997658e49618842e5c17081b6b90b04fff9f83160cb8f0e00813562c39b060d3a8504199710a8477fce86586b9e3808265d96396586190b9705c276b90a83ffb381029880b87c2440027572905092930843768281ffbb2c35cf20bd36011c856209682eb87f505509c2f1c161ff321961ae7908265d9239e88452e5c17081b684d0a8271ff361961ae7908265d9239a8824ae5c17081b684d0a8277fcc86586b9e420997648e44e2094b9705c27684d0a41f1fb34250ace51747c19130022d5d42507c170a11fa7e68a096392891f00254b450e9620f01e7e9f9a28258e4a247c44d4b450e90920f80e4b) (d 51 (zk2 0x2026871fa70c950afd38648853afd386470a910a15) (d 65 (d 11 (zk2 0x10e4fcb4e438d1013444e43fc5f32c33c722e17ac2090bbfc71e2e74d7b492362f721704e7f8f7fb6361622b02f24756141466ca02f8a0a36aeb65454c62602b21c28f3f8efedd1c2cac2d5c9ac10111cb91eb819b3979958f239724443675721d1ee7489c9f39e78e507dbee186977d87ca3d807afe9a66d79f42a4fe266241dba00a7c1c0f01afa21ba740c2485c240dc8998a76a4dd7741c8f2af724c05de741f4ddfbac250ace52017efd36213e4194bd68e344d1143505107370ffee528b362ca0178c3ec3872684741822f849c234769d3a1025c62870938bfefe1d0bcb362c98179e3ec4083e5c7a72e45f79b34f6a14270e5c6e8748ffff62f8459b166c0bd3b0e1c88d6023a0c11780609d234769d3a8105c5e8768fa17fdf7f23e0be7166c58f1605e9d84089d18bc336e48f3da4486dd0bd0e1176ea4a06a1c55bf7bf17a68162102dc9a3c5c2e8c01a8802af51c23e16a1edbbf8be9b02e30d726c2088bb40bd4d04754904b5ed249514bd21a20e3d1fdee0033fa0109c20c245120d06e1c7c6f93a2c0480511e0023a03d3342a62e2e44512e2a0a124381906e3fc6fe4fa6c138c35c71ec4108fa2e0fdcf3d0ba6cbf2ed45171cbf21c1ff3f8efedd1c2cac2cac5c9ac10111cb91eb819b397997239724443675721d1ee50ff1bfa3e7b2c31c71cf1c02004cd83c7b1ed182e1036d721787ffe3bf91f6c5830e1c38f0e00813565cd9b470a08332e21688ec56c8110e5037511dfffad7e7f1fa1fe5e3ff170b92e1702febcde0703fd31c0e7f41a3fd5cae36ba22e88a77a17fb16102881600209fa132297221b215080c7faf7fe15e79787819f917e785052b8b9b38f9338397af7a5251bba15d0e4e74e7bfc1f671a0f45ec4259f407a6ad7eb01027c7e0a4df1edfa491412d14d459034095f1634003fc11090d752152cb110e5037510efffd6bf3f8fd0ff2f1ff8b85c9722febcde0703fd31c0e7f41a3fd5cae36ba22e88667a17fb16102881600223a132297221b8115080c7faf7fe15e79787819f917e785052b9f38f9338397af7a5251bba15d0dc9f4db7f5f38d07a2f6212b407ba478af52428c3d098bf6cff58b065d1a55172438e22457c5c74205690a90a0b71251) (zk2 0x7e1c6808281ffa6965616ae6e4452128ed88145c0cf287959e34c4ba525b3ab909291980f4371ffa6965616ae6e444c128ebac945c0cf287959e34c4ba525b3ab909291980f4372817fead265309a9cce442a8550ed880913a6487ca67b6988baa956c75590a311971043717fead265309a9cce44280550eba64913a6487ca67b6988baa956c75590a311971043717f650942b394a1560c98220fd5a94f9080bf68287fe05e6586b9e41a2a7008e7a20963c174c17acf909192150c0377fe05e6586b9e4182a3648e7a20963c174c17acf909192150c03713f81f250ace53095833a0051e0fae6790854f0a11)) (d 63 zOt (d 14 (d 17 qL0 (d 78 (uBJ 0xb9dfae942b22e442560ce80157aa679) qZJ)) (d 17 qL0 (d 78 (d 77 (uBS 0x1020b1187a) (d 11 (d 72 (zk2 0x2d3939394908fe6d8ff6003d5f91c21b40557782dc1d24110d2f7b2393143a7005e3ce5947444e3a0f0ee3f928ffa3fae0003e321e4e2e8e62c68e0404e0e5246216adf8e1efe4f86586b917984117f4f692437d0ba1215f0d4114fddf97b10f10d111325005f4c5cd14144f0c18428542b0dc23f7868fe731fba001e01eb1dff47086d01c46844270de09fd97e0003eafb40101f072b0030d1458401bbfdcf0cb0d71c0bcc2087b3fd31ed9b4924fc84a37a508858a880471e1109a048105167821d) (d 57 qj5 (d 55 (uK8 0x30f7f27c32c35c702f30822fe9a1b4921f679) (d 83 (zk2 0x393949c351550d4116ed035acae5a38feedfc1f4d8618658e4d8411e58e9967a64daf69249f90bc4fb248b3e8fdefd798880a076a006a8443bf5f444e1d0a1df92b6b8ba0e963af3fd3b99939fd79998987913dda9850517a7a393913e3933af9a5250f39715d1059fbe2aa5fbf1151f85f1016104059d131685a861ca497d4f90aa0c1d708c36da8c241029cf3abb137f27c32c35c8bcc208bfa7b4921be85d098af68ff71c320f22eb0823cfc3dfebf9451e1a079099c7961e4ef47f93b9d89efe5f676361e46f467b620205e4e1e8e4e46f8e87b5050271dd109bfbc0e1c1c9de8ff373139fc9dc4ccc4c3c89eed4c2828bd3d1c9c89f1d0e694941e71715d111b7d687011af1c0d92a7f4afc5e4a3f0be10a040851684e9524285924392bf60cda7967a3fd3b9d93dfd7d9d8d8791bd19ed8808179387a39391be3937afda828271dd1019f604422c7dd2f766604197e8f6277f262f2cd8b42f48f588101ee3e2f9f6a14138dd08212920d437b424022c052202082086704d8fb32d6154b9fbf7f43cfd673817b108be5c3dfd7ea5270f42761e8cdf33f7f741e6b2ad6210fa521f3f5289c5d0897f68284ff7f44cf646c660371817414113e413e7da305d249f90b4a73bf7f78f645c6582f18e412113e3dae7da305d249f90aca76239) (d 85 (zk2 0x75855d0dfd2b86586b89b08213a91479f80f69244e2e852f7d6430d686fe2f8f0f338d07887e2115a03c9a10f174fa944e2685efbb9396ff1efe98799c6501e205ec425680f4d77a948f0168546fe168282ba1bfa2770cb0cc1c8ba0a085c8027d0c0ba489c5d0adef7437f7ae19619639e412111b5d0c0ba489c5d0945f625ce86fef5c32c35c8bcc208bf9fb0f69245e1215ea52010e03bce11) (d 7 (uB 0x5290087) (d 4 (zk2 0x437f77c7293d31cc9949f331428a779c27c9c39cee7a46799545534e52b984144cc0821bd65e5458575a5f61393949c6f577f07c9e339c5f1084f59c879fcbf5289c3d0a26fc0a06b88713137e7fdf3f82f9f7130b330f092f30a0a2f4f5131227c72675f34a4a1e72e2ba21ccf8c2ee37eff7bfafac078ad6002c9a521efebf420deb2154bfe74e03439390ced6fe4c3cc879940f8817b1084f17407934ef5288f016838894b86c1bbb7bf97658658e45e61045fc7d8fb0f69244fc84c57f536f7e4f0942b394802fcfd1b104f907657d395a1c9c8e4d86fdfd3e1a649205e61045d9323932eda4927a42a29cd6fdfd7d675ac423e9487bf9f47ea5270f42361f89a5bf2784a159ca4017e7e8d8827c83b2bd5fd8dfbfafac78582f62117c9a03d34275fa949c2d0a64f682812077fbfd7724b1d25cc02f44a852633447a0f26810ba312ea953d10de471817fdfd7647c68fca3904844c5cf648e4c825a305d249e90c0272c17fbf5e47947c0a076404c5ae01d301bb227106092150b837a06b5ce4e525d2dfcbb2c32c722f30822fe3ec7d87b49227e4262becad1cc7e3d1d7f7dfe27e6c9c09e1c1c2c7d1c080907ebc7c7cdcdd7dc88891d2c43f8fda38e6c3893cbdfda3428898170405cd1408be2ed9d3ba248d04c8631bda5b5f6061319d9dfcbeb2ad6210fa521e7f2fd4a13ce321e84efbb41410132d9eff58d063005c8b90281304e3f6470a8923160c7886117b96cefe5d9619639e412111b5c7d918174909b2c33c85713edd394e2eaf7f0be3ee16161616ae26b080813ba5959ba7ad21206ce0e7643787ecdf139604bdf51d4a881005008167f10390bcb5409ebda38bf5fed95988195840421938b8080be080b7d9414309d10c86f07b4142abea3fb3feb88ac3915c200bc88a82a4889a07a2022b8aa92b29094870a3b57d1c3f3fdc43c643e100f20a12678a01f1055c58a6c84c86103c123ecfea38243c018a2008a81a0021c209f084affd19a57) (zk2 0x39394999704042414203287ac86a0a2bfc625dd18f3e3c981f963fc50a4245f59b23f7f51a3f54a938fd0d5174376bad3030b1a81aaeb0dfbfdefe2fa6c0bac704bb0003d754d3d326d7b4104c32ec8687ff968ebb74d9139fdfa3d15e4121c6f008220627f861f713bc1e898981d3802231df12ca3a22f08a779a1d)))))))) (zk2 0x480f9efebb2c35c8bcc209591c991cb5ed254a363f05037d03eddc4c50e97445580e980a954bd5538e8434bad047e957c00ed9c3c05089203051458361bfd0817737f51412c45a4208f603403157d28a6c85909a8ffa0b))) qZJ)))))))) h (by decide +kernel)
theorem uCm9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x29 x19)
 (r4:wqZ x20 x8 x29 x19)
 (r5:0<=x21)
 (r6:wiO x21 x29 x8 x6)
 (r7:bZx x21 x29 x8 x6)
 (r8:weu x21 x12)
 (r9:zfW x22 x19)
 (r10:wvy x22 x19 x6 x17)
 (r11:zbD x22 x19 x6 x17)
 (r12:wdH x23 x6)
 (r13:wdH x23 x22)
 (r14:wqK x23 x6 x22)
 (r15:0<=x24+x32+x4)
 (r16:0<=x24+x16+x5)
 (r17:woR x24 x32 x4 x16 x5)
 (r18:zsu x25 x27 x32)
 (r19:0<=x25+x0+4*x5)
 (r20:zbz x25 x27 x32 x0 x5)
 (r21:we7 x26 x13)
 (r22:web x26 x13)
 (r23:woy x4 x5 x14)
 (r24:zTw x4 x5 x14)
 (r25:zGy x4 x5 x9)
 (r26:zQR x4 x5 x9)
 (r27:wjT x16 x10)
 (r28:we7 x6 x11)
 (r29:web x6 x11)
 (r30:0<=x6)
 (r31:0<=x17)
 (r32:wik x6 x17 x26 x30)
 (r33:weQ x29 x26 x15)
 (r34:wed x29 x26 x15)
 (r35:0<=x19)
 (r36:wdV x19 x29)
 (r37:wgw x8 x18)
 (r38:wgY x30)
 (r39:0<=x0)
 (r40:0<=x32)
 (r41:who x26 x7 x0)
 (r42:wiS x26 x7 x0)
 (r43:weQ x3 x7 x16)
 (r44:wed x3 x7 x16)
 (r45:ww0 x29 x19 x8 x6 x4)
 (r46:wed x20 x6 x4)
 (r47:whN x26 x15 x6 x4 x12 x3)
 (r48:wdH x27 x23)
 (r49:wdf x27 x23)
 (r50:wiF x27 x5)
 (r51:wkO x28 x24)
 (r52:zf2 x28 x25)
 (r53:0<=x15)
 (r54:0<=x16)
 (r55:zHm x15 x19 x6 x3)
 (r56:0<=x31)
 (r57:xNu x26 x13 x19 x6 x17)
 (r58:wsp x4 x5 x14)
 (r59:wsF x9 x2)
 (r60:znE x1 x7 x15 x32 x16 x31)
 (r61:woF x16 x10)
 (r62:0<=-1+(-2)*x18+x28+x7+(-1)*x26+(-2)*x11+(-1)*x1+(-2)*x5+(-1)*x2)
 (r63:bZV x11)
 (r64:FAX x4 x5 x9)
 (r65:bZV x4)
 (r66:bZV x13)
 (r67:bZa x10)
 (r68:bZV x9)
 (r69:bZV x14)
 (r70:wn7 x26 x13)
 (r71:qwK x30)
 (r72:bZa x20)
 (r73:wqL x26)
 (r74:wgM x18)
 (r75:bZa x11)
 (r76:wwj x9)
 (r77:bZa x14)
 (r78:bZV x5)
 (r79:wsR x8)
 (r80:wgM x14)
 (r81:bZa x9)
 (r82:wv9 x8)
 (r83:wgM x12)
 (r84:bZa x1)
 (r85:wgM x8)
 (r86:zdd x19 x8)
 (r87:bZa x13)
 (r88:bZa x3)
 (r89:wv9 x15)
 (r90:wgM x3)
 (r91:zh1 x29)
 (r92:jx3 x21 x12)
 (r93:wn7 x6 x11)
 (r94:wsR x21)
 (r95:wj2 x20)
 (r96:wgM x13)
 (r97:wj2 x1)
 (r98:wn7 x21 x12)
 (r99:wqL x8)
 : False := by
 have r:present (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) uAjs:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩⟩⟩,⟨⟨⟨⟨r25,⟨r26,r27⟩⟩,⟨r28,⟨r29,r30⟩⟩⟩,⟨⟨r31,⟨r32,r33⟩⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩,⟨⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩,⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r50,⟨r51,r52⟩⟩,⟨r53,⟨r54,r55⟩⟩⟩,⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩⟩,⟨⟨⟨r62,⟨r63,r64⟩⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,⟨r69,r70⟩⟩,⟨⟨r71,r72⟩,⟨r73,r74⟩⟩⟩⟩⟩,⟨⟨⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩,⟨⟨⟨r87,⟨r88,r89⟩⟩,⟨r90,⟨r91,r92⟩⟩⟩,⟨⟨r93,⟨r94,r95⟩⟩,⟨⟨r96,r97⟩,⟨r98,r99⟩⟩⟩⟩⟩⟩⟩
 exact (jLP 60 uCq0 uCq1) (load r)
private def znh:=tree85 d (rL8 [qSv,jDd,jJm,xD2,xCO,jCA,qHt,xYP,jg5,xxU,xAg,xva,qYE,jfM,jew,jtD,jEY,jia,JBs,JBt,JBu,JBv,JBw,JBx,JBy,JBz,JB0,JB1,JB2,JB3,JB4,JB5,JB6] qSv).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uAI),(uCw),(uZV),(uE0),(uPx),(uEM),(uVP),(uU7),(uAa),(uJa),(uBJ),(uJb),(uZa),(uCt),(uAL),(uBh),(uOJ),(uDS),(uZb),(uF3),(uF),(uFy),(uOO),(uS5),(uVl),(uGC),(uQ7),(uDW),(uVk),(uWD),(uB4),(uDR),(uQn),(uDx),(uSu),(uOY),(uCn),(uLG),(uAv),(uMi),(uCq),(uO2),(uBQ),(uIe),(uHw),(uaq),(uJ),(uWJ),(uKu),(uK5),(uJt),(uAA),(uVM),(uAJ),(uQP),(uWE),(uAX),(uC9),(uJv),(uC5),(uBi),(uAD),(uKv),(uFb),(uS),(uCc),(uBI),(uAj),(uAd),(uCQ),(uK7),(uL),(uFc),(uAC),(uN2),(uAe),(uMZ),(uB0),(uEL),(uIn),(uBK),(uWg),(uEb)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 7
theorem uCnA {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:weu x18 x8)
 (r1:wdV x18 x8)
 (r2:wdf x19 x8)
 (r3:wuj x19 x27 x18)
 (r4:wqZ x19 x8 x27 x18)
 (r5:0<=x20)
 (r6:wiO x20 x27 x8 x6)
 (r7:bZx x20 x27 x8 x6)
 (r8:weu x20 x12)
 (r9:wzr x21 x18)
 (r10:ze5 x21 x18 x6 x16)
 (r11:wyq x21 x18 x6 x16)
 (r12:zkP x22 x6)
 (r13:wdH x22 x21)
 (r14:wye x22 x6 x21)
 (r15:0<=x23+x30+x4)
 (r16:0<=x23+x15+x5)
 (r17:woR x23 x30 x4 x15 x5)
 (r18:woy x4 x5 x13)
 (r19:zQR x4 x5 x9)
 (r20:wjT x15 x10)
 (r21:zqa x15 x10)
 (r22:we7 x6 x11)
 (r23:web x6 x11)
 (r24:0<=x6)
 (r25:0<=1+x16)
 (r26:wik x6 x16 x24 x28)
 (r27:weQ x27 x24 x14)
 (r28:wed x27 x24 x14)
 (r29:0<=x18)
 (r30:wdV x18 x27)
 (r31:wwq x8 x17)
 (r32:wgY x28)
 (r33:0<=x0)
 (r34:0<=x30)
 (r35:who x24 x7 x0)
 (r36:wed x3 x7 x15)
 (r37:zkw x27 x18 x8 x6 x4)
 (r38:whw x19 x6 x4)
 (r39:whN x24 x14 x6 x4 x12 x3)
 (r40:wdf x25 x22)
 (r41:wiF x25 x5)
 (r42:wkO x26 x23)
 (r43:0<=x14)
 (r44:0<=x15)
 (r45:zeS x14 x18 x6 x3)
 (r46:0<=x29)
 (r47:wsp x4 x5 x13)
 (r48:wsF x9 x2)
 (r49:znE x1 x7 x14 x30 x15 x29)
 (r50:woF x15 x10)
 (r51:0<=-9+(-2)*x17+x26+x7+(-1)*x24+(-2)*x11+(-1)*x1+(-2)*x5+(-1)*x2)
 (r52:bZV x9)
 (r53:bZV x11)
 (r54:bZV x13)
 (r55:qSY x4)
 (r56:bZa x8)
 (r57:bZV x24)
 (r58:wqL x1)
 (r59:bZa x10)
 (r60:bZV x7)
 (r61:bZa x14)
 (r62:bZV x23)
 (r63:wwj x9)
 (r64:bZa x12)
 (r65:wgM x13)
 (r66:wgM x10)
 (r67:jx3 x20 x12)
 (r68:wgM x11)
 (r69:bZa x9)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (efAI jVlH FuC Xd8 (l (q (jVi~jVX~jVn))) (l (o (q Xir) (q (jVh~jVm~jVZ)))) ww3 (l (q (a (a (jVS~jVm) (v 8)) (v 6)))) (l (o zs7 (q (jVl~jVX~jVA~jVQ)))) (l jVjy) (l jVln) VGk (l Xlk) VNF xLu (l VLW) (l (q (a (jVU~jVa) (v 4)))) Vw1 (l (o (q (jVR~jVy~jVY)) jVlI)) (l jVkZ) FFq (l (q (jVM~zBi))) (l jV3x) jZ1 jPJ zMS XjZ (l (q (jVQ~jVr~wpd~jVu))) (l (q (jVX~jVp~wiI))) (l (q (xRa~wiA))) wtP (l (q (jVn~wvm))) Xjm xdS wmc zpo (l (q (jVf~wiD~jVj))) jOT (l (o (q (jVX~jVn~jVA)) (q (xtW~jVn~jVQ~wi6)))) VJB (l (q (a (a (a (a (jVp~jVq) (v 6)) (v 4)) jVI) (v 3)))) (l (q VFa)) (l (q (qoh~zh7))) (l (o zl9 (q jUb))) zdm zgf (l jRk) znY (l jVkb) Vzp (l (o (q (jVlU~zay)) (q (xUg~zdo)))) (l (q (jVo~zye))) (l (q (a (a (a (a (a (a (zfw~wjq~jVV) (v 7)) jVp) wf1) jVe) wkw) jVH))) zzr zh3 zh8 (l (o (q (wtS~jVY)) (q (a (k 5) (v 4))))) qtX (l jOD) (l VMw) zRY qTZ zIH xRG (l jKP) zh9 qqa xIz (l (o (q (Vlp~wgF)) (q (Fxj~wgT)))) xsr qlC)
  (d 42 (znh 0xc4d4d02c3861f89427394003e0ca80ab109f20d89e3a3861f89427394003e0c980027109f20e09e3ad83210fcfd1bf12942319ca1e8b8300900225ab2100ce7f3a5284e728f4b830090020fddab20f0befc7e8df894a118ce50f45c191300225a84a108ae3f9d294273947a5c19130020fdda84a0f89e0238d4d02c21f89425d000beb00828223109f20e09f8fc8689680178b800b60a27860c87ed832102afc3e8efa0801418e511c1097804520d88e2202d0fc8689680178b80248e0a233860d07ed4d83210e1b37a8600e70e3c627028e4c94123a4081132c1280e2adce03cbd040020c72910677808008134200f00ee4fc3f477e91410d134f2c00161452e90920f86e22e902cf83b51271f42103a4d12f7744a0e85eb4ecf01af4f8fc7e7349f8c51410d134f1431129054e90921104efce69e28a0aa69e28622520aeee90920f83e319b7cca50849a9c19d0001347edf20f02e120a971c4040b80501f87f32c30cfe19f4fe48e4ec533da641457a8aa0c3232a1680e0243) (d 49 (d 53 qSv (d 17 (d 14 (znh 0xb4f042e4f4d010b723f08a0aa000218b58c21aa909e1621014e7bd1fc6386b8208a62e83c88dd7253d21121191ed832119de7e7f32c30d367d3cbb073d59133d96b8ea049ab4fc1693e52d011a3f862c1a706040893175c00656ac8a792e21212e68fe31c340f18208a62e83c88dd7253d21121211ed83210625af4ecd0116783f0fc4a12e80041e2d4646a051aa0a4b8b21310fc7b1fc3f8cb0cbb0412478bac7243346d50d32e508a158fe103fcd89f0ca278226009f3cb00a325180f80ee08197128ac8042100a1800a0eed832e8cb1d3f3969869b3e9ecd1cadab6cb545557a8aa138de524a124229) (znh 0xe42cd011fcce35f084a78bc1e4024d275f4a5b507a111dffcce35f084a78bc1e2034d275f4a5b508a111ded83210625a10d118ff9e7c7afe1c3973c5f83f2cfa6cbfa82021b741fa12423281980ed832fd3fc73fd333130279e3131fd1e3ba0027973120532f3472708002fd427a1d1cf3fdf33313263131fd1e3ba0027973120531e27b3472708002fd427a1b9bed158ff9e7c7afe1c3973c5f83f1cfa68bfaa2429b7423a12423281980ed832fcffc77fc245e2f0787d1e77317d7c0e2f452bc982c0635c857212534281c80e7fe7a45e2f07abcee62faf81c5e8a3f8bc982c0635c857212534261b00eb4f4ecf01ad02c105bc7871f9315e00478b603a21017f446c83a0c1232e1580e73d9fc3f8cb0d7608249e2eb1cc4c57da28b6508a149ae109e3c38fc98af0023c5a01c1103f446c83a0c1232e1480e7fc3c7f338d7c2129e2ea03d1217f4a5b508a1299ed832f810fcbf50cf057e5952a1459351f03c8d8163e84083eace888a21798e2fca1b03b15150555383233016741010b62acf4221421617ee0cf054be314504144e32cc1a412a2b3c81016efcfef1fd3f9cb2c31c9b1f478bb4722b514fb6750aa1495ffcf3e7c58b06ace98b9a1c45550abc5b3d21521312e599b7cca50849a9c19d0001347edf20f02e0a12971c4040b80501e37)) (d 45 (znh 0x38d02cba941ced00110508b2aafe0fe65fb8bcbf966c5874ec3062678be17d67d9f6ad3265e3d1a1fa1c24e34c7ee1e3f99c6be2114283e0fb3d3f5a9490a509a1523e1105097c7f7af6cd8b2f6183131ebe5e29b3f62c18b4c9879930699a1922e83fee5fb8bcbf966c5874ec3062678be178a6dfb569931e64c1a19a1aa1e9a3eb878fe6318cbe210ca3080f121e042ebd4a484b88a1620eecdc11059fce7bbf2f2f0f2ef14140725387031f033f531eb26f0338f54544304383fb61f9fea29b00921105088a827ee3df4fc988a70033c3c1c9a755446e83a0c1232e1500efbc3e7f338d7c4239e1f0789d3d6b529bd09a1299efde3fb3335e44634c40f230f230b957962c54561e60e213341880e7a72d06ad832107fccb0c07e0b9c33eae4708046299ec85de0828af572161ee3fe3260c7ab0e0cf55c439e428cf3365c08142baaa2104232c1900e31) (znh 0x1001cf4f0d02c38bcc36c3e3fce78e7f3c5153203e121f70aabfd555515712a1833eda38ec950508d2aafe13e5eb13d3fa639930e998c181ca70609e18c4f5b9de71966561585b9758ce612513362400e38705f5c5e5fcb362cbd88109c98178645f39fb56a14271ba18a5e72bedbf8c0b8c34d30821fc31c33cfb2ed2493f2142fedad83211743032eff8f2727071f2674b052b07272f320b467372f37111455821ba9ec2d0382c39e5be1fc6586826104793d730349f6924986b89a14b2f0508d27c7e0f7ed8f718c6958847e47c3ecf53c63529635c9a1631e3f05ef56c5e5fcb362c190561c3834a45e8017da400096ed3a75a3571ea1db0e71e4df0fe32c34130821e4f5c8a8d5b48bb0cb89a14afed832103a09cb5dff3cb970e03f9bab0a6cf71e781970ebb90bdf6e44a5414a1c2ee3cfb5dff34b970e03f9bab0a6cf21e43334902207b90bdf6f46a5419a1caef04382cff06f58fdf3e3d087063c58b1e6040fc123f4426ab2fe3c7ab56b469726a1e2de9508d2aa3f9558fbcf1d12c7145483040f848fd47827c71d555208b92a1927efc0fae3ce38678e104a3d0f24c662618652e1a93214aced02c39f5878fe6718fce21170f83dc6a01bd4a58cb89a13abeca397e76aff0ffc7cbe1f05904861f0a050168f038fc0e7f518f54dbe944a28c465c51a21aaecad83211b4eff8f2727071f21230747072b05252f3209467372f37111475821b29ec292d02c38ba6a3894ece50508108a4f97f7fccccc4cbcc30308c7a7c9e24cc98d4c4c2c4d3130d8d29a1b28e8210a29a10f01b05097c7ff73d7b66c5af6183133d7a6178e6c9834ec5831699336697a0c423341e00e6f97e98fdc7f2c1b8c35d31044c0fbcb1d32c32ec0b8d4513f219a7e7fb97d73c5e5fcb362c3a76183133c5e98178e6c9834ed5a64cd9a17a1ca6e9a648faf1fd99997911869881e430f2185a52f16164c3c60e214321a00e7a787f8e5c38f7161c2852fe48780140492374a88123f21625e725f)))) (d 64 (znh 0xd4d02c384502d7bf99c643cfc211ac23084078009128ce5f4a5387a15c0e44fa6bdfcce321e7e108d61184203c008894272fa5987a1520e3844e0b4ec94110509faab16e7191e7e108405010207810a1221e674a4d887a16bff0d10327c7e0fcf18c6479f88407b81e67081f650947e31a949c7a18bfee4f114ff0fbcdb2ec30c33c7b0821cb1c32cf4c9b2ed2493f2163eef27c7e71fd72ec30c33c7b0821cb1c9f4c9b1ec30d2493f2173def01b15fd0fdecc583060c783260811f321d08112ac9124fe215bcef2c47c9f857cd608e2c2cdc7ac282811da823913105175125052b1eb130b4a4a263275222bbfff78fdc4e5fcb362c7817bec2042eba817867a852288f5a448dba17a1c24eefdc9e1fc99989927be614144eba413e6909013cee3ccd2929b3a2ba105232e1f80fe4f3eb99cbf9b3b1b26f3f620201e4e1e0e4e1a0df1cb4348519c79da828273ba20baeea94356c3f8cb0cf1c32c20832430493c134992ed2493f215b9e70fe32c33c702eb08244bf00b56d249388a11b6ee2eac263fce78e43e7f0c31d70c70c301f096584517e9a80230fa19b8e45c3f8cb0cf22eb0823e4735100fb490011f21195fabc3f99c643cfc211ac2308407800912a4be9485187a1637ed8321044ff32c31c722eb1f4b91c211104b1ecb675721215efc3fc6ff32c31c73cb1f47b2470844412cbb6757213afeff7b2c33cf2c7d1ec91c211104b1fcb675721215ee4fc443fc77f32c302e722eb1f4b91c8ac412cbb6750aa1436eff1bfccb0c71cf2c7d1ec91c8ac412cbb6750aa1395e443fef3260cb9b263d4b88734840931f64d9aaa210424241680e3fdecb0cf3cb1f47b24722b104b1fcb6750aa12b6e45d3f9cb2c31c722eb1f4bd1c8ad452ecb6750aa1315ef01af4fc87ec4bbfa620381cfa899980e89a265ece84a0c124301600e43f628e62439f5133301d1344c7876ce84a11b5f06b6c0ae8082420734e0249) (d 7 JBs (d 53 qSv (d 17 (znh 0xf4b4e4d0105f33e0fe18b063cd9d3175c62f8b8e7f429521521412efe32c33c7b1f478ba4722b104b2e2e75f50aa12d0ed832fc110fd47c9fc942318f52128020398ba5d4685284a13cfffe37fb38c0781e7eb19c2308407a2a2509cbe8d0ad0aa16c0e1087ea3e2e94271ea4250040731747e54685284a134ce7fbf38c879fac6708c2101e8a894271e1ee8d0ad0aa15a0ef01aec2c103cd806621153406126120a00ed071fc3f8cb0cf1ec7d1e2ed1c8ad453e2e75f50aa1436ed832fde9f9cb2c30c71ec7d1ecd1c95a8a4f865b3a8aa14ceee038d0cf5078fe67190f7e108d67300f93080de94a42b87a154de102d33f09b0fc4a138f47c3d20c98000fc6547094a214cce7ce05560fc228239a71a3069049862b3c8114be8117128805420118a1000a0ee1109ae48804040668280820a4aed04f83f862c18f3674c5ca0e309238b8e8812d21521449ed833fa53f39658618e7b3e9eca1cc497e196ba097a8aa1493e4a4fda0248ee8d0382dd77f87f19619e7b0410d304304f38545f68a2a8ab8aa1647eebbfc3f8cb0cf3d8208698218279429e5b68a2a8ab8aa16c7fd73fc3f8cb0cf1ec10434c10c13c8a955b44bd14b8aa163eed83211b948f7cca909347c8080e81f934a8cd0d8b605a13c6efc21faa47bf948c9a3e4040722c09a5d4601485a1345f0fd526d49747c8080e4581347e54601485a11c4ee0d0262689f21f03809ef14a325678dc17f1be0a2232a1480ed832107c3a68af83b311039f51301023c29e27346484d520a124341800ed64d95f12942118f521280203a8983d2a38492613c3e111efaf40890a0420742ed0e5dd83f862c18f3674c5d71190d0a8b8eec19521920e3032a1880ed832fc70fef36fe32cb0c71cf2c7d1ed72323264bb46c3550ca16c1fc3fbcfb2cb0cf3cb1f47b5c8c8c991fcb46c3550ca150fe4b) (znh 0xd0382d02e0b4ed041114ffa6757137371722f91570f0f2322391310202fa62022e1e7374f4f430343431a20d3ef2fafbf64f398e64c64f798a1433ad213e522409cee9832655154d394ae610513302080e3fee6fdc4f27f2666261e04f7cc28283d3c1c9c2409f1ca42404fda9a5252383ae2ba22d2eea94d5f0fe32c33c70cb0820c90c124f547936d24930cb89a16d1ed5f0fe32c33c702eb08244bf4c7936d249104b89a148fee2fad8321054efe52cb0c71c7b5423422811cf0890481ecb4745490aa17a7e3fccb0c71c7b5423422811c8a88904b1ecb4682490aa1639e19)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩,⟨⟨⟨r43,r44⟩,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨r52,r53⟩,⟨r54,r55⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,r62⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKI:=tree85 d (rL8 [JB7,JB8,JB9,JCA,JCB,JCC,JCD,JCF,JCG,JCE,JCH,JCI,JCJ,JCK,JCL,JCM,JCN,JCO,JCP,JCQ,JCR,JCS,JCT,JCU,JCV,JCW,JCX,JCY] JB7).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uCC),(uNp),(uVP),(uAa),(uPz),(uU7),(uZM),(uA3),(uIf),(uDz),(uBh),(uVS),(uAd),(uAe),(uAj),(uSh),(uEL),(uAL),(uCV),(uZ0),(uGI),(uHv),(uE4),(uJB),(uN8),(uF),(uEW),(uJ),(uVk),(uDR),(uVl),(uWH),(uAS),(uJt),(uGC),(uK5),(uWI),(uZs),(uAJ),(uFh),(uQP),(uFb),(uCn),(uC9),(uAv),(uH5),(uCJ),(uK3),(uK7),(uMZ),(uVn),(uOK),(uWg),(uac),(uaz)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 6 5 6
theorem uCnB {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:weu x19 x8)
 (r1:wdV x19 x8)
 (r2:wdf x20 x8)
 (r3:wuj x20 x28 x19)
 (r4:wqZ x20 x8 x28 x19)
 (r5:0<=x21)
 (r6:bZx x21 x28 x8 x6)
 (r7:weu x21 x12)
 (r8:wzr x22 x19)
 (r9:ze5 x22 x19 x6 x17)
 (r10:wyq x22 x19 x6 x17)
 (r11:zkP x23 x6)
 (r12:wye x23 x6 x22)
 (r13:0<=x24+x31+x4)
 (r14:0<=x24+x16+x5)
 (r15:woR x24 x31 x4 x16 x5)
 (r16:we7 x25 x13)
 (r17:web x25 x13)
 (r18:woy x4 x5 x14)
 (r19:zQR x4 x5 x9)
 (r20:wjT x16 x10)
 (r21:web x6 x11)
 (r22:0<=x6)
 (r23:0<=1+x17)
 (r24:wnY x6 x17 x25 x29)
 (r25:wik x6 x17 x25 x29)
 (r26:weQ x28 x25 x15)
 (r27:wed x28 x25 x15)
 (r28:0<=x19)
 (r29:wdV x19 x28)
 (r30:wwq x8 x18)
 (r31:wgY x29)
 (r32:0<=x0)
 (r33:0<=x31)
 (r34:who x25 x7 x0)
 (r35:wed x3 x7 x16)
 (r36:zkw x28 x19 x8 x6 x4)
 (r37:whw x20 x6 x4)
 (r38:whN x25 x15 x6 x4 x12 x3)
 (r39:wdf x26 x23)
 (r40:wiF x26 x5)
 (r41:wkO x27 x24)
 (r42:0<=x15)
 (r43:0<=x16)
 (r44:zeS x15 x19 x6 x3)
 (r45:0<=x30)
 (r46:wsp x4 x5 x14)
 (r47:wsF x9 x2)
 (r48:znE x1 x7 x15 x31 x16 x30)
 (r49:woF x16 x10)
 (r50:0<=-9+(-2)*x18+x27+x7+(-1)*x25+(-2)*x11+(-1)*x1+(-2)*x5+(-1)*x2)
 (r51:bZV x11)
 (r52:wn7 x6 x11)
 (r53:bZa x12)
 (r54:bZV x9)
 (r55:bZV x14)
 (r56:wgM x31)
 (r57:wwj x9)
 (r58:bZa x10)
 (r59:wgM x14)
 (r60:bZa x9)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 30 (b 15 (b 7 (b 3 jVlj (b 5 (b 4 (l (q (jVl~jVu~jVi))) (l (o Vzc (q (jVS~jVz~jVh))))) (b 6 zfR (l (o zpZ (q (jVx~jVu~jVA~jVQ))))))) (b 11 (b 9 (b 8 VtE (l (q (xqB~qew)))) (b 10 (l (q (xmi~wj6~jVQ~jVT))) (l (o (q (xP4~qnR)) (q (a (a (xUY~wj7) (v 6)) jVg)))))) (b 13 (b 12 (l (q (qXI~jVQ))) (l (o (q (a xiv (v 6))) jTE))) (b 14 (l (q (a (jVf~jVt) (v 4)))) FML)))) (b 22 (b 18 (b 16 (l (o (q (jVp~jV1~jVY)) (q VnC))) (b 17 (l (q (jVv~wir))) (l (q (Fek~whA))))) (b 20 (b 19 XdF FFq) (b 21 (l jVov) jPJ))) (b 26 (b 24 (b 23 zMS xPN) (b 25 (l (q (VFn~wzA~jVw))) (l (q (Fq7~zco~jVd))))) (b 28 (b 27 (l (q (jVu~jV9~wiq))) (l (q (VGA~whX)))) (b 29 wss (l (q (jVi~wsb)))))))) (b 45 (b 37 (b 33 (b 31 (l jVmG) (b 32 xpJ wmc)) (b 35 (b 34 zjZ (l (q jVlO))) (b 36 xTx (l (o (q (FRH~jVA)) (q (qf9~jVi~jVQ~wi6))))))) (b 41 (b 39 (b 38 (l (q jVmH)) (l (q (a (a (a (a (jV9~jVo) (v 6)) (v 4)) jVI) (v 3))))) (b 40 (l (q jUb)) (l jVlR))) (b 43 (b 42 (l (o zrk (q xRa))) zgf) (b 44 zec (l Xiv))))) (b 53 (b 49 (b 47 (b 46 zpo VSj) (b 48 Vzp (l (o (q (xUg~zib)) (q (Vt7~zay)))))) (b 51 (b 50 (l jVoy) (l (q (a (a (a (a (a (a (zfw~wjS~jVX) (v 7)) jV9) wf1) jVe) wkw) jVH)))) (b 52 zh3 (l VO3)))) (b 57 (b 55 (b 54 zh9 zzr) (b 56 zl5 (l (o (q xLd) (q FRf))))) (b 59 (b 58 (l jKP) zRY) (b 60 qj8 qlC))))))
  (d 41 (d 48 (d 44 (bKI 0x330831a866ed8d42b11bb0a2913b82add8877055ba0c6a19b0a3f30016250974002facc11e2b08909312842471f81c81e4c4bc00b8783a176251262507c7e44694d8a7705e5f2fc0801418e511c1487804520c8dd2ec3fd004673c72fc30cb87e0f8cf770011187d08192110ac0fb82f21f2fb80400a0c7291dc002c022906c5ffb0080a31ca47b0005804520a103220f01f621dc14eea19b0c192a446ec30507e8109425d000beb00823c56111e41d13897e3044344b400bc5c0125d15c30683fb82f01c7e9988938f9b1c02c9fbba250682fc9fafe4a508c4d0f43f5800b15b50941d078fe228a0aa69e58002c27fbba4248308d0784607024b) (bKI 0x336a182376c30d5f86d609209720005da6893a9c13c3186084232785626361923b0a911bb0c1452250ee0a2169d021f)) (bKI 0xd433358d860a3dbf85ca68a45c219a1043d8248205d2892ad148c5d0a52ee7705e423f5fa9c2508c63d480a0200670108fd09109424479fafcf89880e073ea0604003a24111370121284a8710fcf4e1284e3d480a02006701083f5e84884a121dc7ebc4c4873ea0604003a2411110f780909418248602a03ec30507e670942718ca0023cc11e0138448498942237fe670942718ca0023c8126a7089093128407f7e670942718ca0023c891262709a126250848fb82f210fd7e8b70942318d2901404391244c778c885a129ddfafdce1284631a5202808722c93e1110b41844a5c2903883f3c5b84a138d2901404391244c5afc6442d090be3f3f384a138d2901404391647f5f08885a111bc08dcdb0c147a3fb09427394003e0c984027088f20e09dcee0bc840fd7ea9284630f5202808018060210a862c84667febfbace301e078fd61384a101e004c4a53a1a84507112980c00e20fcf52509c7a90140400c03010853bb164212fff3f59c643cfd61384a101e004c4a5390fed42284e570235)) (d 48 (d 12 (bKI 0xf66d87f919c63f38845c3e0f102665e2fa9587a112ff705103fd3658603f05ce18fa5c8e1088925963c2ef47572152ddfe9993063d587063d4b8873484893263ecba35544295781d43336c11fc17786586bb04124f17b9111a65b68a745250aa1429cfe07a1e67197c2128f1783d1535fa49e32a154264fee0a228cd0234466d9fde386b8208a62e83c402235d725d20f20e203241401f705e526281d9fde386b8208a62e83c202a35d725d21120e203241401f7058227) (bKI 0xd4333143db0fe07a1e6719f9c425c3e0f719f01bd4658d3134279bee0a27ef9d0e5c3813cdc10216ac2953e44269e440b9e2f7c1125a35316a1c4bf6081fc17786586bb04124f17b9819e416da24aa2928550aa4efe73c32c35d8209278bdce0cf2fb4494c3250aa13c7c43f70178844cd018494482607dc166d83db24617f9487ce78e89638a2a418203e121faa61bea9a90498950ba2f76c9ed92308fe643cce33f3884941f07da6b7a8c90a626848ffbb6408dcdb0f147f919c63f38845c3e0f118c7c62fa8c8c3d08d3f23a76f0ff6d4e8b362cbd870e148050405e11178c78ba131f69cba317a19c3ea881fc2fbeff78b362c3a76183133c5f0bc736b98b4ed3165cd0bd0ce0efbdfe0f338d7c4228507c1e076f4f5197508a12bffe7bf99c6318cbe210ca3080f121e242d74bea3230f42b7b9fe0f338c7e7109283e0f03afd464622840bf2820fefce35f084a78bc1e4024cf4ebe92aea0f424779fdf9c6be1094f1783c40699e9d7d255d422848ef10ffc119e7c7afe1c3973c5f83f2cfaecbfa800217741fa12423281a01dff82b3cf8f5fc3872e78bf07e39f5d17f540852ee847424846503403ee0a2391e1fdbf4d96181798e18fa3f923842224965dabab90a1cf24f0ff6d9618f63863e8fe48e108892590b9ed5d5c84edf8bc0f70fe9b2c31d31c31f4b91c8ac492cb1ed5d42a84cd75c3f8c583067c19d521c4aa22458b36af48a90959e790420443b108b40d63c1024d)) (bKI 0x350ccc7b61829b6c74ec23c7ff673117371722f91570f0f2322391310202fcc4445c4e7dd3cbd0c0c8d0c687fbfaa3e3bfb2793331324f7cc28289d74827cd252024ee4c0d4d28a973a2ba1cedcff0df7cff09e4ccc4c3c09ef9850507a7839384813e39494809da734a2a47074c57444d7e991fc678658678e19610419218249eaa65b6914986989a15e3dfc678658678e05d61048afd34cb6d2291053134278fe5dc1441fda68658638e7b5423422811cf0892482cf6fd14a42a838c8cd868071fe6cb0c71cf6a84684502391511249659edf41148550b34fb0c14ff6338c87bf0846b08c2101e84894e55f495214c450ab3eff0799c643df842358461080f4094afe92a42988a14e5cff6338c87bf0846b08c2101e88894a55f4a68531142acbee0bc841fd7f79e19618e39ed30cb0430411ce04925f6fd14b42a838c8cd86a07febfcf38c0781efd6338461080f4544a53afbe84e8550b32e20fefe78658679ed30cb0430411ce04924fe7b7e8a5a1542dc79ff79c643dfac6708c2101e8a894a721efdf42742a8558702376663078a6d91dbc7fb6237459b1645e7d870e046b011906028178060a95284c7da72e8c5e8757fabd0ff0df3e7f1e762666261e04f3e614141e9e0e4e1204f064e52524a364e694548c4f444bbbe7bf9cb0c30c33c7b0821cb1c32c11d324924bb48a47c85d6fb1d067cfbf8f2673676364de7ec40403c9c3c1c9c341be39696908338f1fb50304677442b3e92ff0bcb362c8bcf0476c4084e4c40be7224409bb506118dd0c2be50fe6b38c879f842358461080f00122539cbe92a30f42aab9fcce338c879f842358461080f0004a5297d25461e8554f3d947f359c643cfc211ac230840780111294e5f4ab0f4297b81cdb8288e479fdbf4d961817391758fa5c8e1088925976aeae4276b8febfa6cb0c71cf2c7d1ec91c211124b2ed5d5c84ee73dfedb2c33c85d63e97238422249642e7b5757212d1dfdb658679e58fa3d9238422249678f6aeae4246b9e1fd3658638e45d63e97239158925963daba85509a7fc9fd7f4d9618e39e58fa3d9239158925976aea154276b8fedb2c33cf2c7d1ec91c8ac492cf1ed5d42a84b3f0257)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩,⟨⟨⟨⟨r30,⟨r31,r32⟩⟩,⟨⟨r33,r34⟩,⟨r35,r36⟩⟩⟩,⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,r60⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcd {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (r62:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))<=zPay))
 (r79:qen zP zd zg zzd zg1 zyy)
 (r81:((zg1%4)=0))
 :0<=((((((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zR-zT)/16)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uCm7 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq3) (x13:=zdq9) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zo) (x26:=zpi) (x27:=zs) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   wst
   zbl
   woX
   wug
   zdj
   wpE
   zdC
   zho
   wn4
   wsU
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (qbg r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (zsV r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r79)
   (wpc r81)
   (by clear*-no;omega)
   om6
   om8
   wjV
   (by clear * -;omega)
   zKN
   zz2
   zdw
   xiQ
   om8
   xFH
   wsv
   om8
   zIt
   wuk
   zcE
   zNz
   zKf
   wuk
   zk7
   wsk
   zPH
   qQf
   (by clear * -;omega)
   zRa
   wui
   wjV
   wjV
   zIW
   wuk
   wuk
   zkF
   wjV
   qRE
   qKX
   wwu
   qQ6
   zl3
   zl3
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   wuk
   (by clear * -;omega)
   (by clear * -;omega)
   wyV
   zJh
   zkF
   ze9
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq8:ℤ:=((zo)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zR-zT)/16)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uCm8 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq3) (x13:=zdq8) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wug
   wuf
   zdj
   om2
   om0
   wpE
   zdC
   zho
   wn4
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (zbB r41)
   r42
   (qqZ r51)
   (wsy r62)
   (zgT r63)
   (wrO r79)
   (wpc r81)
   (by clear*-no;omega)
   om6
   zcE
   zKN
   om6
   zz2
   om8
   wui
   wjV
   zdw
   zdw
   xiQ
   xFH
   wsv
   zkM
   om8
   qQf
   wsk
   zk7
   zPH
   zNz
   wjV
   wwu
   zKd
   wjV
   zl3
   zl3
   ze9
   wuk
   xG6
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq8:ℤ:=((zo)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zR-zT)/16)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uCm9 (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq3) (x13:=zdq8) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wug
   wuf
   zdj
   om2
   om0
   wpE
   zil
   zdC
   zho
   wn4
   om2
   om0
   r5
   (wnt r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   (zbB r41)
   r42
   (qqZ r51)
   (wsy r62)
   (zgT r63)
   (wrO r79)
   (wpc r81)
   (by clear*-no;omega)
   om6
   xFH
   om8
   om6
   wsk
   zKN
   zz2
   zcE
   xIg
   (by clear * -;omega)
   wyV
   zl3
   zdw
   xiQ
   wsv
   om8
   qQf
   zk7
   zPH
   zNz
   qRE
   wjV
   zOC
   wwu
   zdw
   wjV
   zkF
   zl3
   zkM
   xLB
   zcE
   (by clear * -;omega)
   (by clear * -;omega)
   ze9
   wuk
   qKX
   xG6
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zR-zT)/16)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uCnA (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq3) (x13:=zdq9) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zo) (x25:=zpi) (x26:=zs) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   wpE
   zho
   wn4
   wsU
   om2
   om0
   r5
   (wtJ r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wws r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r79)
   (wpc r81)
   (by clear*-no;omega)
   zKN
   om6
   zz2
   xfU
   wui
   om8
   wyV
   wsk
   om8
   wjV
   (by clear * -;omega)
   xiQ
   wxS
   zk7
   zA9
   xLB
   ze9
   zPH
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq8:ℤ:=((zo)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zR-zT)/16)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uCnB (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq3) (x13:=zdq8) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zo) (x26:=zpi) (x27:=zs) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd)
   wn2
   om5
   wvW
   wuv
   wrq
   wog
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   wyR
   wst
   zbl
   woX
   om2
   om0
   wpE
   zho
   wn4
   om0
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wws r41)
   r42
   (wsy r62)
   (zgT r63)
   (wrO r79)
   (wpc r81)
   (by clear*-no;omega)
   om6
   zcE
   wxS
   zKN
   zz2
   zl3
   xiQ
   wsk
   zk7
   zPH
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev xaQ:=(uCd 0xb540528498608581)
private abbrev xX8:=(uBl 0x28840907)
private abbrev jtS:=(uAO 0x1da8040604b4)
private abbrev FEj:=(uCd 0x9470495840445951)
private abbrev jup:=(uI 0x9b58786d)
private abbrev xYy:=(uIG 0xb4415843434662574441)
private abbrev Fmq:=(jU 3187470 0x217eb609e49af9ac06e7e0901)
private abbrev FPE:=(uAO 0x1da80c0a02b3)
private abbrev FQY:=(jU 3187477 0x1ca48e68208222602c47e72e2894958f80ba2f)
private abbrev jZh:=(jU 3187346 0x8e685c2228b23e1921536fc81cb9e9)
private abbrev jhb:=(jU 4268698 0x31eacd8703f83fd321468d2204213181528c5bf02251ab506)
private abbrev jX8:=(uIG 0x8390635484a441528581)
private abbrev FeP:=(uCd 0x8390585f84b98581)
private abbrev FFH:=(uHW 0x838d42585f84b98581)
private abbrev Fgb:=(uXZ 0xc3ca11c209fd93f093db9279862606b0d0c93cdf0fdf43e4fbea842a1a1538a704d50aa37cf8dab19ef8fd0a541b)
private abbrev VD8:=(jU 3187349 0x3dc2e0b80284ea96064a94764363c218caa6)
private abbrev jY9:=(s 7 9 9 0x147422090a8b412511aa5)
private abbrev Ff5:=(uBx 0x9b41616d50415a)
private abbrev jLv:=(s 5 8 21 0x85818d5c4e236424228280218c2c4e338641412421)
private abbrev xOr:=(jU 3187477 0x92585c221040c01c43c00c90893c91cb1e9)
private abbrev Fiu:=(uCd 0x9142704959445951)
private abbrev xE3:=(uM 0x4a0d26a)
private abbrev jOh:=(uO 0x837)
private abbrev xqe:=(uB 0x5112ca3)
private abbrev Fc4:=(jU 9605909 0x42d8bd22c5c5f88b805e381fb916639193e4a413181838ec5f2378e03e88b)
private abbrev Vmi:=(jU 11801367 0x229bb9e9b989f78ef46e70316f1341f20f4856372964f841de610263606c1b8efbc46de2681e048b)
private abbrev jP2:=(uLT 0xdb62f48b262f82fc45c02f1c1fb9166391918beac2c7e4a426303073b17d1bc703d086b47)
private abbrev FcL:=(uO 0x835)
private abbrev jLf:=(uB 0x589009a)
private abbrev FdS:=(uBx 0x8e41434b744769)
private abbrev FHI:=(uHV 0x22e418401391f4404213500)
private abbrev Vvv:=(uB 0x4698caa)
private abbrev jgC:=(uUQ 0x2d5993f924f96f96fc37e449f4070c393dd68753c3a3e0e50706308d558c2c62befc7f8741219c9cf2e353)
private abbrev jZQ:=(uDp 0x7afb899e1f61fa5e7133d005e8fa50139e7f47c4c47)
private abbrev Vrp:=(jU 6431384 0x160730a4468c05cfc3c9e073a348040dc0e2143c4f26520b11938a050e)
private abbrev VCQ:=(s 4 9 30 0x1870b1198060c18030184633190f94ca10c8a02914a18030382597c4021118964861)
private abbrev jZg:=(uTW 0xb362f48b262f82fc45c02f1c1fb9166391918beac2c7e4a4263270fa958be8de38808eb552933)
private abbrev ju3:=(uBa 0x21e)
private abbrev FQk:=(uBe 0x25225091)
private abbrev FaL:=(uLd 0x202022890982f309a62c44a9b5878f11)
private abbrev jss:=(uM 0x4a4d066)
private abbrev jwP:=(uB 0x505309f)
private abbrev FJX:=(jU 4262669 0xc7b109c0d1153502121d5503)
private abbrev FfU:=(uT8 0x8a66e7a6e6b79ef1de4dccb8307b789a1f20f08563729646de377803cde2ff791b789a0f027b)
private abbrev jUs:=(jU 7512722 0xf81fc5e3f83e17a9e7381e418a64f8440127e45fd2f53c4d)
private abbrev Vqf:=(uP6 0x3c7c3cc3cf0f723d2f133d0052b0e867fb084e1)
private abbrev Vbe:=(jU 7508628 0x7c3f9f0f0ff8f9791bc9ce2e35313f910113958cbd0fef62222f)
private abbrev FFS:=(uSX 0x2c1f03c319e078e8d2fc87880188718c3f047c08b)
private abbrev FbT:=(uAi 0x31f127e493c1b83a8ef86f8927d032c31ff589f98f9299df21b81b89c95f13dc10540dccdc0dc86cb7c7f869fbe0211371376360363)
private abbrev xSb:=(uB 0x5950094)
private abbrev FfH:=(jU 3187470 0x728293e2570215957bc88235e51)
private abbrev jZV:=(uB 0x56100a5)
private abbrev FYU:=(uB 0x535209e)
private abbrev jZz:=(uB 0x5890098)
private abbrev Fu1:=(uB 0x4418ea6)
private abbrev xRi:=(uDg 0x89414d4b4824276226227b416e2e21)
private abbrev Fjc:=(jU 6429344 0x7aa8b31e1252d271253c4f29c78fd3ab431f9a0a3030890b390ac9c84acf3f4e9d0e24c2c5f)
private abbrev VCq:=(uAp 0x1f2fac66e11ee5e8fe3e4ff0ff27f08f3f3fa3a5caf36c060763329a2c96bf3f87d5fe7e7fb7c0e0de0f6)
private abbrev FrW:=(jU 11801123 0x49f7c28923878a4c0526f0de64c24fc80e80a613f14e8f8f0f493e123d844d00201f8048ee12b2ad4c2878500a2ede7d847c984a7784900a02f)
private abbrev Vyf:=(uUm 0xe1dba9b87308d6cf00e30a53ee7f5b845f)
private abbrev xXJ:=(ua2 0x10b117922e0be48ba0378707f701651c467f9149060303a1c5f477870e8f7)
private abbrev Fpt:=(uHs 0x3b1fdf0a8fc3f7cafc7dc7899a2726e48109aa52b22a567e9fd0239122f)
private abbrev qJE:=(uSV 0xf1f0f30f3c3dc8f4bd04f3000cc00484333f98437)
private abbrev qKS:=(d 11 (uaG 0x5c3faf0ff8f9795bc7ce1e2635313f910133dcdcacfc9de868e2222759) (uHs 0x1d8fef879f87ef95f8fb8f13344e4cfd2049643766ca93f4fe811c8913a9))
private abbrev qn8:=(uB 0x5052e9a)
private abbrev qqr:=(uBe 0x25324090)
private abbrev qqJ:=(uPL 0x190e15586437c8f944c0c86ca40a6682f89e51b52be1e5e4a8cd09915ab22bd7f2373417c3d54ac8ad9a37)
private abbrev qwj:=(uM 0x4acce61)
private abbrev qJH:=(jU 4229775 0x1e3a1ce3c7d1d6c05509cda39783)
private abbrev xfQ:=(uB 0x58d0091)
private abbrev qry:=(uMT 0x3f06c70227c1f4439ff6e9c59b2e9ecf9016a040942a7f7409fd9d891)
private abbrev xgV:=(uAO 0x1ca4040104a8)
private abbrev qWR:=(uAC 0x9948432453624d564051)
private abbrev qXJ:=(uB 0x54d1c99)
private abbrev qvh:=(uB 0x5511c9a)
private abbrev qNt:=(uB 0x45990a1)
private abbrev qQk:=(uEm 0x2005009d604a0)
private abbrev qNa:=(uAc 0x20490779618c60)
private abbrev xpd:=(d 130 qQk (d 132 qNa (jU 6298272 0xbd9e4f1bb2d3d1119bc5e8b089fa3919492017454f75b7088d48d16cb229beb6174b82c2f6e43)))
private abbrev qPf:=(uAC 0x9e462f49247840574023)
private abbrev zXN:=(uIS 0x93f0fe049e20477c37c4c0124093e818e1ab086f8029ef8b927ed0ad094848c829204afbed8690eb7523)
private abbrev qOE:=(uA 0xaa544c)
private abbrev qv1:=(uA 0x8c7052)
private abbrev xeS:=(uI 0xa7574151)
private theorem bkFz {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wfW:=tree85 d (rL8 [xaQ,xX8,jtS,FEj,jup,xYy,Fmq,FPE,FQY,jZh,jhb,jX8,FeP,FFH,Fgb,VD8,jY9,Ff5,jLv,xOr,Fiu] xaQ).get (rL8 [(uM),(uB),(uPI),(uD7),(uFN),(uAl),(uFu),(uLs),(uHZ),(uFP),(uAq),(uGQ),(uGP),(uXb),(uB5),(uPL),((fun t=>jU (t%268435456) (t >>> 28))),(uKV),(uBC),(uGf),(uRr),(uLu),(uMu),(uA1),(uPM),(uAF),(uFO),(uAn),(uUe),(uAC),(uFL),(s 5 9 22),(s 5 9 28),(uK),(uQN),(uSW),(s 5 9 23),(uHS),(uGX),(uMF),(s 5 10 20),(s 4 8 29),(s 4 9 33),(uKl),(uFQ),(uIG),(uXI),(uJ4),(uUt),(uUo),(uX3),(uUP),(uZL),(uRn),(uHA),(uEI),(uV7),(uCK),(uHQ),(uBE),(uAz),(uAs),(uaB),(uNL),(uNy),(uPX),(uZJ),(s 5 7 21),(uAM),(uBu),(uSI),(s 5 7 22),(uE),(uFq),(uYm),(uIQ),(uZr),(uXE),(uLi),(s 5 8 21),(s 4 8 28),(uTA),(uXa),(uPa),(uZo),(uTr),(uY9),(uQj),(s 6 8 11),(uCd),(uBG),(uPY),(uJS),(uKK),(uFR),(uYk),(uLo),(s 5 8 20),(uYv),(uPb),(uUb),(uNb),(uGz),(uEa),(uGB),(uAO),(uSa),(uEF),(uZq),(uY8),(s 5 7 14),(uG),(uCE),(uUE)] (uM)).get (uM) 8 5 7
theorem uCnH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59:ℤ}
 (r0:weu x35 x11)
 (r1:wdV x35 x11)
 (r2:wpb x39 x35 x55)
 (r3:wk6 x39 x35 x55)
 (r4:wdf x40 x11)
 (r5:wuj x40 x55 x35)
 (r6:wqZ x40 x11 x55 x35)
 (r7:0<=x45)
 (r8:wiO x45 x55 x11 x9)
 (r9:bZx x45 x55 x11 x9)
 (r10:weu x45 x29)
 (r11:wdV x45 x29)
 (r12:wjT x47 x35)
 (r13:wvy x47 x35 x9 x32)
 (r14:zFz x47 x35 x9 x32)
 (r15:wdH x48 x47)
 (r16:wqK x48 x9 x47)
 (r17:woR x49 x59 x3 x31 x4)
 (r18:0<=x36)
 (r19:wiO x36 x55 x11 x9)
 (r20:bZx x36 x55 x11 x9)
 (r21:weu x36 x12)
 (r22:0<=x1+x10+(-2)*x13)
 (r23:0<=x37)
 (r24:bZx x37 x55 x11 x32)
 (r25:weu x37 x14)
 (r26:wdf x38 x30)
 (r27:wdf x38 x31)
 (r28:wfS x38 x30 x31)
 (r29:we7 x9 x15)
 (r30:web x9 x15)
 (r31:wwy x3 x4 x16)
 (r32:woy x3 x4 x17)
 (r33:weQ x3 x4 x18)
 (r34:0<=x6+x5+(-2)*x19)
 (r35:we7 x6 x20)
 (r36:web x6 x20)
 (r37:we7 x7 x21)
 (r38:web x7 x21)
 (r39:weQ x30 x58 x22)
 (r40:whw x30 x58 x22)
 (r41:we7 x31 x23)
 (r42:wjT x31 x24)
 (r43:zqa x31 x24)
 (r44:wwy x31 x59 x25)
 (r45:qna x31 x59 x25)
 (r46:qik x41 x25 x59)
 (r47:0<=x42+x51)
 (r48:zti x42 x51)
 (r49:0<=x51+(-1)*x4+(-1)*x59+(-2)*x26)
 (r50:0<=3+(-1)*x51+x4+x59+4*x27)
 (r51:weu x9 x28)
 (r52:wdV x9 x28)
 (r53:wdf x43 x28)
 (r54:wdf x43 x11)
 (r55:wfS x43 x28 x11)
 (r56:0<=x44)
 (r57:zMj x44 x9 x43)
 (r58:qS9 x44 x9 x43)
 (r59:(0<=x46+(-1)*x44\/0<=x46+(-1)*x50+(-2)*x58))
 (r60:0<=x9)
 (r61:0<=x32)
 (r62:wnY x9 x32 x50 x57)
 (r63:wik x9 x32 x50 x57)
 (r64:weQ x55 x50 x30)
 (r65:wed x55 x50 x30)
 (r66:0<=x35)
 (r67:wdV x35 x55)
 (r68:wgw x11 x33)
 (r69:wdf x34 x39)
 (r70:0<=x57)
 (r71:wgY x57)
 (r72:0<=x0)
 (r73:0<=1+(-1)*x0)
 (r74:0<=x59)
 (r75:who x50 x10 x0)
 (r76:wiS x50 x10 x0)
 (r77:weQ x2 x10 x31)
 (r78:wed x2 x10 x31)
 (r79:ww0 x55 x35 x11 x9 x3)
 (r80:wed x40 x9 x3)
 (r81:whN x50 x30 x9 x3 x29 x2)
 (r82:wdf x52 x48)
 (r83:wiF x52 x4)
 (r84:wkO x53 x49)
 (r85:0<=x30)
 (r86:0<=x31)
 (r87:0<=x4+x33)
 (r88:whN x50 x30 x9 x3 x12 x2)
 (r89:zeS x30 x35 x9 x2)
 (r90:0<=x58)
 (r91:wh8 x30 x58)
 (r92:wnn x6 x33 x9 x3)
 (r93:wqo x6 x33 x9 x3)
 (r94:wlJ x7 x50 x30 x34 x9 x3)
 (r95:wmP x7 x50 x30 x34 x9 x3)
 (r96:wki x5 x50 x30 x4 x9 x3)
 (r97:wk9 x5 x50 x30 x4 x9 x3)
 (r98:wj1 x8 x50 x30 x58 x9 x3)
 (r99:zbh x8 x50 x30 x58 x9 x3)
 (r100:wh8 x6 x7)
 (r101:wfS x5 x8 x7)
 (r102:wh8 x31 x59)
 (r103:0<=x1+x10)
 (r104:0<=x1+x10+(-2)*x13)
 (r105:0<=(-1)*x1+(-1)*x10+2*x13)
 (r106:zB4 x30 x3 x14 x1)
 (r107:zlb x10 x38 x1)
 (r108:qee x33 x34 x53 x10 x50 x15 x1)
 (r109:wwy x3 x4 x16)
 (r110:zfY x3 x4 x16)
 (r111:woy x3 x4 x17)
 (r112:wsp x3 x4 x17)
 (r113:weQ x3 x4 x18)
 (r114:wed x3 x4 x18)
 (r115:0<=x6+x5+(-2)*x19)
 (r116:0<=(-1)*x6+(-1)*x5+2*x19)
 (r117:qmf x30 x58 x8 x6 x20 x56)
 (r118:qmf x30 x58 x8 x6 x21 x56)
 (r119:wgw x22 x56)
 (r120:0<=4*x33+(-1)*x34+(-5)*x53+x10+2*x50+2*x15+x1+(-1)*x3+2*x56+4*x58)
 (r121:0<=21*x33+(-4)*x34+(-24)*x53+11*x10+8*x15+8*x58+3*x1+(-2)*x3+4*x56)
 (r122:0<=74*x33+(-8)*x34+(-92)*x53+38*x10+6*x50+48*x15+50*x58+(-3)*x3+25*x56)
 (r123:0<=38*x33+(-6)*x34+(-44)*x53+22*x10+(-4)*x50+20*x15+8*x58+6*x1+(-1)*x3+4*x56)
 (r124:zsc x30 x59 x1 x10 x31 x58)
 (r125:zsc x31 x58 x1 x10 x30 x59)
 (r126:we7 x31 x23)
 (r127:wdV x31 x23)
 (r128:zAf x24 x54)
 (r129:xPe x9 x32 x50 x58 x30)
 (r130:(0<=(-1)*x50+2*x10+4*x59\/0<=(-1)*x31+x59))
 (r131:wdH x54 x41)
 (r132:wdH x53 x42)
 (r133:wdf x53 x42)
 (r134:zLx x51 x59 x3 x31 x4)
 (r135:qRc x34 x50 x31 x3 x1 x10 x30 x51)
 (r136:0<=x51+(-1)*x4+(-1)*x59+(-2)*x26)
 (r137:0<=(-1)*x51+x4+x59+2*x26)
 (r138:qik x54 x27 x59)
 (r139:0<=x10+2*x59)
 (r140:0<=x50+2*x58)
 (r141:qIE x35 x10 x31 x58 x9 x46)
 (r142:0<=-1+(-1)*x33+2*x53+(-1)*x50+(-2)*x15+(-2)*x58+(-1)*x56+(-1)*x54)
 (r143:bZV x24)
 (r144:(0<=-1+x35+(-2)*x11+(-1)*x45+x55+(-1)*x30+(-1)*x58+(-1)*x22+(-1)*x50+(-1)*x57\/0<=(-1)*x35+2*x11+x45+(-1)*x55+x30+x58+x22+x50+x57))
 (r145:bZV x21)
 (r146:bZV x15)
 (r147:woo x45 x29)
 (r148:Xgo x30 x58 x22 x31 x23)
 (r149:wmN x9)
 (r150:bZV x25)
 (r151:(0<=(-1)*x11+x21+3*x50+(-1)*x30+x3+(-2)*x4+(-7)*x33+4*x34+3*x53+(-11)*x10+(-3)*x15+(-3)*x1+(-7)*x17+x22+(-1)*x56+(-1)*x58\/0<=-1+x11+(-1)*x21+(-3)*x50+x30+(-1)*x3+2*x4+7*x33+(-4)*x34+(-3)*x53+11*x10+3*x15+3*x1+7*x17+(-1)*x22+x56+x58))
 (r152:(0<=-1+(-1)*x20+x21+x51+x34+(-1)*x31\/0<=x20+(-1)*x21+(-1)*x51+(-1)*x34+x31))
 (r153:(0<=x45+(-1)*x55+x11+x9+(-1)*x29+x30+2*x10+(-1)*x2+x31+3*x3+(-1)*x4+(-1)*x16+(-1)*x23+x7\/0<=-1+(-1)*x45+x55+(-1)*x11+(-1)*x9+x29+(-1)*x30+(-2)*x10+x2+(-1)*x31+(-3)*x3+x4+x16+x23+(-1)*x7))
 (r154:(0<=-2+x31+(-2)*x24+x4+x26+x53\/0<=1+(-1)*x31+2*x24+(-1)*x4+(-1)*x26+(-1)*x53))
 (r155:qTh x31 x25 x23)
 (r156:(0<=x3+6*x17+x21+(-2)*x50+(-1)*x30+(-6)*x10+x9+(-14)*x33+x22+(-5)*x56+2*x34+17*x53+(-8)*x15+(-9)*x58+(-1)*x23+3*x24+x51\/0<=-1+(-1)*x3+(-6)*x17+(-1)*x21+2*x50+x30+6*x10+(-1)*x9+14*x33+(-1)*x22+5*x56+(-2)*x34+(-17)*x53+8*x15+9*x58+x23+(-3)*x24+(-1)*x51))
 (r157:(0<=(-1)*x30+(-1)*x4+(-1)*x18+x22+x31+(-1)*x23+2*x24+(-1)*x53+x15+x58\/0<=-1+x30+x4+x18+(-1)*x22+(-1)*x31+x23+(-2)*x24+x53+(-1)*x15+(-1)*x58))
 (r158:(0<=-1+(-1)*x11+(-3)*x3+x16+(-1)*x7+x21+x23+x51+(-2)*x59+(-1)*x27+x55+(-1)*x30+(-1)*x9+(-1)*x10\/0<=x11+3*x3+(-1)*x16+x7+(-1)*x21+(-1)*x23+(-1)*x51+2*x59+x27+(-1)*x55+x30+x9+x10))
 (r159:(0<=(-1)*x45+x55+(-1)*x11+(-1)*x9+(-1)*x31+(-1)*x3\/0<=-1+x45+(-1)*x55+x11+x9+x31+x3))
 (r160:(0<=-1+(-1)*x11+(-1)*x15+x55+(-1)*x30+(-1)*x0+(-1)*x3+(-1)*x13+x38\/0<=x11+x15+(-1)*x55+x30+x0+x3+x13+(-1)*x38))
 (r161:wmN x28)
 (r162:(0<=x35+(-1)*x11+x51+x30+(-1)*x4+(-2)*x16+x22+(-1)*x56+(-1)*x33+x53+(-1)*x15+(-1)*x58+(-1)*x31\/0<=-1+(-1)*x35+x11+(-1)*x51+(-1)*x30+x4+2*x16+(-1)*x22+x56+x33+(-1)*x53+x15+x58+x31))
 (r163:(0<=1+(-1)*x9+(-1)*x7+x51+x50+(-1)*x31+(-2)*x3+x30+(-1)*x17+x24+x38+(-1)*x59\/0<=-2+x9+x7+(-1)*x51+(-1)*x50+x31+2*x3+(-1)*x30+x17+(-1)*x24+(-1)*x38+x59))
 (r164:(0<=x55+(-1)*x11+(-1)*x9+(-1)*x7+x21+(-1)*x59+x51+(-2)*x3+x31\/0<=-1+(-1)*x55+x11+x9+x7+(-1)*x21+x59+(-1)*x51+2*x3+(-1)*x31))
 (r165:(0<=1+(-1)*x9+x16+4*x17+x23+x50+x30+(-1)*x29+(-1)*x2+x5+(-1)*x19+(-3)*x59\/0<=-2+x9+(-1)*x16+(-4)*x17+(-1)*x23+(-1)*x50+(-1)*x30+x29+x2+(-1)*x5+x19+3*x59))
 (r166:(0<=x13+2*x25+x59+x6+x9+2*x3+x22+(-1)*x53+x15+(-1)*x31\/0<=-1+(-1)*x13+(-2)*x25+(-1)*x59+(-1)*x6+(-1)*x9+(-2)*x3+(-1)*x22+x53+(-1)*x15+x31))
 (r167:(0<=(-1)*x5+x19+x10+x30+(-1)*x53\/0<=-1+x5+(-1)*x19+(-1)*x10+(-1)*x30+x53))
 (r168:(0<=1+(-1)*x7+2*x30+(-2)*x31+x50+(-1)*x9+(-2)*x3+(-1)*x17+x24+(-1)*x53+x38\/0<=-2+x7+(-2)*x30+2*x31+(-1)*x50+x9+2*x3+x17+(-1)*x24+x53+(-1)*x38))
 (r169:(0<=-1+(-1)*x9+2*x15+(-2)*x58+(-1)*x50+2*x17+x42+x51+(-1)*x26+(-1)*x24\/0<=x9+(-2)*x15+2*x58+x50+(-2)*x17+(-1)*x42+(-1)*x51+x26+x24))
 (r170:(0<=-1+(-1)*x11+(-1)*x3+x18+x21+x30+(-1)*x58+(-1)*x22+(-1)*x31\/0<=x11+x3+(-1)*x18+(-1)*x21+(-1)*x30+x58+x22+x31))
 (r171:(0<=-1+(-1)*x11+(-1)*x9+(-1)*x25+(-1)*x59+x55+(-3)*x3+(-1)*x7+x4+x16+x23+(-1)*x58+(-1)*x10\/0<=x11+x9+x25+x59+(-1)*x55+3*x3+x7+(-1)*x4+(-1)*x16+(-1)*x23+x58+x10))
 (r172:(0<=x50+2*x30+(-1)*x9+(-2)*x3+(-1)*x5+x4+x10+(-1)*x13+(-1)*x24+x38\/0<=-1+(-1)*x50+(-2)*x30+x9+2*x3+x5+(-1)*x4+(-1)*x10+x13+x24+(-1)*x38))
 (r173:(0<=-1+x21+x28+x10+(-1)*x33+x6+x3+(-1)*x5+x30\/0<=(-1)*x21+(-1)*x28+(-1)*x10+x33+(-1)*x6+(-1)*x3+x5+(-1)*x30))
 : False := by
 exact Gap74.uci (jYs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59)
  (efBy (l jVhb) (l (q VKK)) (l (q (wgW~zHS~wrr))) (l (o xh9 (q (wjc~zxy~wvV)))) (l (q (wkY~jVG))) (l (q (wkY~wrr~whJ))) (l (o (q (wh6~jVJ)) (q (wh6~wvV~wgN)))) xrM (l (q jV3Y)) (l (o jvh (q jV3Z))) (l (q (VRw~zdo))) (l (q (wok~wuL))) (l (q (wrs~xqF))) (l (q (wrs~zHS~jVC~jV3))) (l (o (q (a ws0 (m 4 wgN))) (q (a (a (ws0~zxy) (v 9)) jV5)))) (l (q (wkz~ws0))) (l jV3a) (l (o (q (zpY~qfo~jVP)) (q (zpY~jV1~jVY)))) zP0 (l (q (a (wgG~wvV~jVG) (v 9)))) (l (o qyr (q (whF~wrr~jVJ~jVC)))) (l (q (qUx~wgT))) (l jV3b) zD1 (l (o zTF (q (whr~wrr~jVJ~jV5)))) VPH (l (q (wip~jVa))) (l (q (wip~jVt))) (l (o (q (wgH~jVy)) (q (wgH~jV1)))) VhW FhW (l jVoq) (l jVor) (l (q (zs6~wjS))) (l (q (xLv~wj6))) (l (q (a (v 6) wlS))) (l (q (qd9~woT))) (l (q (a (v 7) wlH))) (l (q (zBD~wrk))) (l (q (jVa~qDV~wlj))) (l (q (juY~zkc~woi))) (l (q (jVt~wk7))) (l (q (jVt~qfD))) (l (q (jTM~zTK))) (l (q (jVt~qfo~qAY))) (l (q (jTM~zqy~qPF))) (l (q (wia~qAY~Fb7))) (l (q (whZ~wpx))) (l jV3c) (l (q jV3d)) (l (q (jV3e~quT))) (l (q (qfE~wt1))) (l (q (jVC~wsb))) (l (q (wpe~jVu))) (l (q (wpe~jVG))) (l (o (q (wlm~jVz)) (q (wlm~jVJ)))) qo9 (l jV3f) (l (o qT5 (q (a (a FiU (v 9)) wlm)))) (l (o (q (wps~wpz)) (q (wps~wzC~jqN)))) zpv zrI (l (q (a (a (a (v 9) jV3) jl7) zBN))) (l (q (jVC~jV5~xiT~zoU))) (l (q (wrr~wzC~zay))) (l (q (wvV~wrv~wsQ))) zBo (l (q (whJ~qAN))) (l (q (wf1~jV0))) (l (q (whp~wgW))) (l (q zoU)) (l (q (a (k 1) zBN))) wmc ws5 (l (q zqy)) (l jV3g) (l jV3h) (l (q (jTg~zib))) (l (q (qUs~zd3))) (l (o (q (wrr~whJ~jVJ)) (q (wrr~whJ~jVC~whD)))) (l jV3i) (l (q (a (jV3j~jVd) (v 2)))) (l (q FiR)) (l jV3k) (l (o (q wyv) (q (wyv~wzm)))) zpo zjZ (l (q (a (v 4) jV0))) (l (q (a (jV3j~jVI) (v 2)))) (l (o zNd (q (a (a whJ (v 9)) jV7)))) (l (q zkc)) (l (o zNd (q qDV))) (l (q (wkI~jV4~jV6~wmg))) (l (q (wkC~jV0~wgb~wmY))) (l (q (wi5~wzC~zay~wf0~jV6~wmg))) (l (q (wiD~wrv~wsQ~whp~wgb~wmY))) (l (q (a (a (a (a (a (v 5) wzC) zay) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~wrv~wsQ) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) wzC) jVy) qDV) (v 9)) (v 3)))) (l (q (jVA~wrv~jVa~zkc~jVC~jVP))) qsB qHC (l (o zpw (q qfo))) qgC (l jV3b) (l (q (jVe~jVD~whA))) (l (q (a (a (a jVy (v 3)) jVK) (v 1)))) (l (q (a (jVD~qdR) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jV0) qJn) xCs) zNB) Fum) whX) wng))) (l jVoq) (l (q (zBT~zeU))) (l jVor) (l (q (zBT~xHj))) (l (q (zs6~wjS))) (l (q (zBT~wkZ))) (l (q (xLv~wj6))) (l (q (jVQ~jVE~wj7))) (l (q (a (a (a (a VWV (v 8)) (v 6)) wlS) wv1))) (l (q (a (a (a (a VWV (v 8)) (v 6)) wlH) wv1))) (l (q (wlj~wv1))) (l (q (a (a (a (a (a (a (a (a (qYi~whp) (m (-5) wnk)) jVB) xiT) whX) (v 1)) jVP) qxU) (m 4 zkc)))) (l (q (a (a (a (a (a (a (a (a (m 21 jV0) qJn) (m (-24) wnk)) zNB) zZI) (m 8 zkc)) wng) whD) Vn7))) (l (q (a (a (a (a (a (a (a (a (m 74 jV0) FTf) (m (-92) wnk)) (m 38 jVB)) (m 6 wrv)) (m 48 jVM)) (m 50 zkc)) zkd) (m 25 wv1)))) (l (q (a (a (a (a (a (a (a (a (a (m 38 jV0) VT9) (m (-44) wnk)) (m 22 jVB)) Fum) (m 20 jVM)) (m 8 zkc)) zzg) jVP) Vn7))) (l (o (q (wsQ~FkQ~jVe~jVB)) (q (jVa~zqy~jV1~qDV)))) (l (o (q (zd3~qU8~jVe~jVB)) (q (jVt~zkc~jVy~qfo)))) (l (q (jVt~wk7))) (l (q (jV1~wmX))) (l (q (qfD~zoS))) (l (o (q (a (jVC~jV5~xiT) (m 4 zkc))) (q VWV))) (l (o (q (a (wzC~wgg) (m 4 zqy))) (q (jV1~zqy)))) (l (q (zoS~wnS))) (l (q (wnk~wjH))) (l (q (wyv~whZ))) (l (o jV3l (q (Vn2~jVY)))) (l (o (q (whp~wzC~zd3~whD~jVe~jVB)) (q (whp~wzC~zd3~zay~jTh)))) (l (q jV3d)) (l (q (a (a (a wxo (v 4)) zqy) wtZ))) (l (q (zoS~qMU~Fb7))) (l (q (jVB~FkQ))) (l (q (wrv~qU8))) (l (o zNv (q (a (a (a (wgg~qUZ~qU8) (v 9)) whJ) wtB)))) (l (q (qin~zO9~wzC~wiq~jqN~zlY~zMK))) (l jOD) (l (o (q (qMI~wf1~wok~wrr~jVy~qDV~jVb~wzC~zBN)) (q (VKK~wlk~wvV~jVa~zkc~jVO~wrv~zoU)))) xr4 zHa (l (o (q (VeF~jVd)) (q (wlk~jVw)))) (l (o (q (qNr~qDV~jVb~jV1~jVU)) (q (VWV~jVO~jVt~jVR)))) (l jYw) (l Xjg) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (jVJ~jVW) (m 3 wrv)) jVy) (v 3)) wi6) VIY) xQp) (m 3 wnk)) (m (-11) jVB)) zAd) zrc) (m (-7) jVT)) jVO) zlY) qDV)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (qw3~jVx) (m (-3) wrv)) jVa) jVP) wkl) (m 7 jV0)) qJn) (m (-3) wnk)) zNB) zJb) wng) (m 7 jVT)) jVb) wv1) zkc)))) (l (o (q (qhO~jVW~wpx~wf0~jV1)) (q (jVS~jVx~wxo~whp~jVt)))) (l (o (q (a (jV3Y~jVw~jVa~wgg~jVH~jVt~zim~jVY~jVr~jVR) (v 7))) (q (a (a (a (a (a (a (a (VeF~wrr~jVJ~jVC~jVd~jVy~wfP) (v 2)) jV1) zkd) (v 4)) jVc) jVU) jVF)))) (l (o (q (a (a (a (FRf~woK) (v 4)) jVV) wnk)) (q (xLd~wpd~jVY~jVs~wyv)))) (l (o (q (FRf~wzA~jVR)) (q (xLd~zco~jVU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (v 3) (m 6 jVT)) jVW) jl7) jVy) Xk1) (v 9)) (m (-14) jV0)) jVO) (m (-5) wv1)) zsr) (m 17 wnk)) xq3) (m (-9) zkc)) jVR) xfh) wpx)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a qse (m (-6) jVT)) jVx) xiT) jVa) xBf) jVC) (m 14 jV0)) jVb) (m 5 wv1)) zsQ) (m (-17) wnk)) zZI) (m 9 zkc)) jVU) xpI) wxo)))) (l (o (q (jVy~jVY~jVn~jVO~jVt~jVR~wpd~wyv~jVM~zkc)) (q (a (a (a (a (a (a (a (a (a qNr (v 4)) jVZ) jVb) jV1) jVU) woK) wnk) jVo) qDV)))) (l (o (q (zwu~zkd~jVc~jVF~jVW~jVU~wpx~Fb7~jVm~wrr~jVy~jVC~jVD)) (q (a (a (a (a (a (a (a (a (a (a (jVG~zim~jVr) (v 7)) jVx) jVR) wxo) FkQ) jVX) wvV) jVa) (v 9)) jVB)))) (l (o (q (jV3Z~jV1~jVP)) (q (a (a (a (VIo~wvV~jVG) (v 9)) jVt) (v 3))))) (l (o (q (zwu~jVo~wrr~jVy~jVj~jVP~jVk~wgH)) (q (a (a (a (a (jVG~jVM~wvV~jVa) (v 0)) (v 3)) jVL) wip)))) (l (o xRS zpl)) (l (o (q (wgN~jVJ~wpx~jVa~jVY~wjk~jVO~zlY~jV4~wnk~jVo~qDV~jV1)) (q (a (a (a (a (a (a (a (a (a (xsO~jVG~wxo~jVy) (v 4)) wiR) jVb) wv1) jV0) wyv) jVM) zkc) jVt)))) (l (o (q (zHO~jVF~wpx~wrv~jV1~whD~jVa~jVg~jVf~wgH~qfo)) (q (a (a (a (a (a (a (a (a (a (a qyA (v 7)) wxo) wzC) jVt) wj3) jVy) jVT) jVp) wip) zqy)))) (l (o (q (wrr~jVJ~jVC~jVF~jVW~qfo~wpx~whD~jVt)) (q (a (a (a (a (a (a (a (jV2~wvV~jVG) (v 9)) (v 7)) jVx) zqy) wxo) wj3) jV1)))) (l (o (q (a (a (a (zHO~jVc~zkq~jVU~wrv~jVa~jVw~jVH) (v 5)) jVi) (m (-3) zqy))) (q (a (a (a (a (qyA~jVr~zid~jVR~wzC~jVy~jVd) (v 2)) jVE) jVh) (m 3 zqy))))) (l (o (q (a (a (a (a (a (a (a (jVL~zco~zqy) (v 6)) (v 9)) wj3) jVO) wyv) jVM) jV1)) (q (zWY~wzA~qfo~jVQ~jVC~whD~jVb~wnk~jVo~jVt)))) (l (o (q (jVE~jVh~jVB~jVa~wyv)) (q (zEw~jVi~jVD~jVy~wnk)))) (l (o (q (zBD~wsQ~zib~wrv~jVC~whD~jVg~jVf~wyv~wgH)) (q (a (a (a (a (a (a (jLF~zay~zd3~wzC) (v 9)) wj3) jVT) jVp) wnk) wip)))) (l (o (q (zwj~whX~jqN~wzC~wkN~whZ~wpx~jVs~jVp)) (q (a (a (a (a (a (a (a (a (v 9) wiq) qU8) wrv) wjq) wjH) wxo) jVV) jVf)))) (l (o (q (zwu~jVP~jVZ~jVW~jVa~qDV~jVb~jV1)) (q (a (a (a (a (a (a (a jVG (v 3)) jVn) jVx) jVy) zkc) jVO) jVt)))) (l (o (q (a (a (a (a (a (zwu~jVC~jV9~qfo~wrr~zkd~jVF) (v 4)) jVc) jVU) qDV) jVD)) (q (a (a (a (a (a (a (a (a (a (a (a jVG (v 9)) jVv) zqy) wvV) zim) (v 7)) jVY) jVr) jVR) zkc) jVB)))) (l (o (q (a (a (a (a (a (wrv~wsQ~jVC~whD~jVE) (v 4)) jVB) jVk) jVp) wgH)) (q (a (a (a (a (a (a (a (a (jV2~wzC~zay) (v 9)) wj3) (v 5)) jVY) jVD) jVL) jVf) wip)))) (l (o (q (a (a (a (a (qfI~jVu~jVB~jV4) (v 6)) (v 3)) jVE) jVa)) (q (a (a (jVx~jVz~jVD~jV0~jVQ~jVP) (v 5)) jVy)))))
  (d 143 (uM 0x4e0d46b) (d 6 (wfW 0x24860860803873aa3c14650a47823e1474051078591e26c381d88f51088d12452681c4ce479fc45e364fc4623f12c40e422b0af022b7af5f07ae4c29af835f630e0f5e8521eb17d2f7d1782f635f5ac358b84e25c58866262f9af9f8f59beafd63ac7e51608658a291a04f65468ec606a5fc12f8ed877c0efbc8097e86432f1ff9fe4fb0e7485222a087a10fc116f21ecae3be7e32e9e71be91a47e12e022dca23208f45a97f04be3b61df03bed4025fa190cbc7fe7f93ec39d21488a821e843f045b507b2ec7e3be7e32e9f61be91a47e12e022dca23307e63d49f049c381528df037d84049e82430e3df37c8f1f8df498262124a52b406119c6f9f8c3bf4c531fc6101a222d06ee7d51f828f226a47e08fdab8147d032a303f43f195187190f80fb11fa0e00e19744b24b50f4573391f9fd189fabc384387f2e89623485ee7aa3e0a394548f823f0a3d04a307c2d4789b8781ec47d46118d29294a8804a10a1c8f9fc62f8da9f8c9f4a2822d04f86a8f051a3d08f047c28e80678508fe10701c7e7a1071a09c5a5811e47a79e34290bf20e4022583ee7d51f828f34588fe147d06428e1fa5dfa1f03e674a92ca5a380961c50c97c8fcfc51cbf7fa542422802eaaa753c0381e13) (d 146 (uB 0x5553a9e) (d 48 (uGQ 0x73aa3c14654c47c28e80aa0f0923c45870399e49229248648f2f91e7f5178c9df26) (d 84 (uGP 0x39d51e0a32a2f9474055078491e22c381c8e47b9248a4921923d3f5178c9df26) (d 100 (wfW 0x13c2210070d5d537829b264be5374213309e1310e25e04e627146a33e467c33066504ef15e6827194ecc678cc4b8cf8663184919c5f2bd64ca237d2ff097ea99792fcb83a197c77f12e9fd1f94b3de1dcada1df880101458ef421f843e6e2d8c65e9e0ccc77e201403b184a74775378536d39794d97044fe13c001fe78972fc33d1392317cf39e46bc979fdfca7900174633cf470b4129815c87b5f457c22bb722b97075c61fd1c5be3f899f9773c638ca98177a2ef1202421238f9752e3624726669fc65fd4c5de241483b18ca76aea9bc14db794dd0434f08043cb868213891ae78e78198199139af12f293813a162bd3c6012f9e066871509f80eb53c1a9b79a9d0636f08a439278fa43715b1fe7a1b9c20678c229b81ba052bdbc6292f9e8f1346f1108038b7517822dbc8ba0378710f701661c46a2f917c2c1647391498e71012bde3c4b8be16311295c622692f029075a4f0693671678349d0a21678af01e43bb86722b80db14fc94fc5385390dfde816830dfe2b27c59e6bc4792e53f14e34e67df11a48f65468ed81f4bfe12fe7797e5825fcb87a197e3ff8175fe9fc858995a1dfca4148822f1e21fc21f9b08bc7e59ef4b197d39d998efe521a4338b21a8253a3990ea2fa5ff097f3bcbd4c12fe5c3d0cbf1ffc0baff4fe42c4cad0efe520a441178f10fe10fcd845e3d4cf7aef3f197d3d9998efe521a4338b21a8253c3b10f89f493e124e390544ac2e09272e0f4303c77f80ba7fa3f9058b8d9e8d9e2642654043e5ea5e37010f0ba98c0f6c6cf132532668021a925383810e6af53785368c95a3029b2e089fc278003fcf12e5f867a272462f9e73c8d792f15a329bf94f200979e8e298ff6ea2f045b7917406f0e21ee02cc388d45f22f8582da4524180c0e8857bc789717c2d0e230ef11d6e783736f373a0c6de1348720f042b0dc52c7fde47840ef18441b01b03740257b78cd25fbd1e278de1b) (d 17 (uGQ 0x3ba93c126401b2b927405d1921de12439ed46f7641050832c3663f4e4b3338deaf66) (d 145 (wfW 0x10072c61f8c9f049dbc93d029851f85078ff78ef03606c49a2524a844479b85b9f1c2a28cfbc0d8b8138a4d85335c0c9e4c89c89219694443040cf5940a41c778e93c1a4d9c59e0d27428859e0dc2591f9c8ae036c53f253f14e14e437f7a05a0c37f8ac9f1679af1964b94fc538d399f7c46923d9428b02ccbf84becc5012f97035968fce1fce9d83ddc1d9075de26961dd43a874ac26148514f2c828f9619f79bab12522f18e2a60d7993e093b390024f40a613fef21a1bc9a9ab02a45c77a230564ec9d9254024416fac70a8e33ef37a512222d17e5318ef3a4f0d26dcd265c14ace06e12c8ece132b80dab38b3a29fa53f14e14eb7e1ed04d01bdfb1d9cabca586cac5e53f14e54e66df2189253c3990fb737985e10b6e42cb8013d88fb04cd8f95f4af8ac2b1b24892261da3626d15db9d89657c56558ff73dc14f093c14725383090e31cf993c24d4179265c0a27c8fe1338f8de8de3434804e4a42680710638979f258de349c0362596e0f) (d 16 (jU 11770653 0xc5e187cfaf83d7379ebd06661e8f7e061f0f80c3e4cf14c133c099813328472594b028640e848145bd33c0e789a2501c2a11e) (d 125 (d 101 (uAn 0x124fe3c50bfe46860a227fb07190b231f98d982191a00831d4c558cf65706) (d 129 (d 144 (d 141 (uUe 0x75f08f7e3d781eb0fb8673d6a00ccc3a1d33898714ce407c061923df699c5339c794096412c5f63c627e63d8c7b53a3df489d8c599d3391f6283a3311e5207c9) (d 135 (uAn 0x345c1fc7b2b78fcc1cfe2360e565276b6475251447121253d93d0cf64f7571) (d 79 (jU 13998751 0x422161f848fc5c3e2e19bee1a80b392e87e6e325c79b905f0496523cf9b8f3736b6c2d1ac7190e31ff6c48c491a9e479677673467e6e47df008981adb8b469) (d 89 xaQ (d 55 (d 28 (wfW 0xcc8209aed5b389615a06716082897c9825289b4f92cea693ca05105148a72f292361d68d0bd54689824c015eb21faee388e8229d50a2bfba6091d77f408a7c8eb028cd5089843a18cd25c2e8835a342953405080221d5767529531c8011e93ec475cd60519b1a0f8875290616a5138bd211e5220f521e104c4d26249303b3a3c7a3d9a5e4794947d4aa58d262447d8ba2568844a5cf8aa91b08312a1198877c155ac7816993b07680f121a90f0a318a98e31eca1746ab9fb8c54c4be54e4f5da5e3d8f36788f19df90f3d8f2e63b70b4daf6848894f8d843955ac7816993b07680f121a90f0a318b18eca1746ab9fb8c54c4be54e4f5da5e3d8f36788f19df90f3d8f2e63b70b4daf6848894f0d243956028545a0d010ea1223414666839369861a71a1871b2090288e10d1271a648dcb82025a02d818879d2512a3b349b4f9f030db2f169752bc29e0fc99f34c16cbce5c8d24e3456ef2397a44162dfb71e00f11f2dda4745708e0f8679ac4ecf4988633a3b91ec401a7eb8f00409a1d0dc87a04f07071135030be4864bc0074e904e982e6be364c300c5454686ac3f80219931b75e2001468a7c4b21e30e0e48e88234fd411d4603161210f2c59d99ece511e809273788a8c219a7a248ec258fdca584c45cad0274f8130c58d068c131c5f490a104012027121d31cf99f972e49e4750e4111f9944ec4e3f64f0519aa2138879862c68346098e2fa48508200b1121d31cf99f972e49e4750e4111f9944ec4e3f64f0519aa112c87325488d9563714b405b0310f944aa69369d4f27c98e27a6078bc2e493263409d2aac0b35e67fa085a1fa573fcf388008245341e90f204428081002030846254219c50276028d58c28140984c311941123363b01d01fa0e602854420506808750911b70726d31034e3430e06a13c51182191fe38ca043044b41413aa58192a51cb3434bc827f54c06145301810e4468985500244c242d1c03cf70b246248bf093096a90b020a1de49) (wfW 0x2992e9a4a28074664da547608d56c7635d350327b0af37de33d10db3536402d057e47caf95d60b55fd74d60c9ed2badfc33d107ecd4d935c451483be4779c8f95d60411a9b0e4875a458ce96d0426b7b1ba471472aa5e620421b415f391832b8c1859892a97601c5f11e310c153e3e863e86257919ad04d6e40753fdca1a453d02294a37515f3c482b2e30616623f39223a72f313e47ff76434246fb50e090e61aa52a4876649a6d3ca404a9c306acd8702f96a8428b0434a40c709e5800ec1bf91a9ec811040208245381e10e5c1e2b87b3c305c278b87adf0e379a400f6458b160438c1a87ae53a07d27d2082453c2290ec723ed82c61767d8e8a6f6f886cf4b00ad041a014a82290993f23e5779fad0c08235422310e2838330c0a8dc1b03088644411498e48211c4e6231228286e2a1850d2144da29514aa50502225aae4380444a542288e06636266d024a85d4e84e42e67470c6d1c3863ee8a21d29e442883c248e1b90b1172cf2a1bd4081b05004ecee094fca41f4907483ae84eb8bf548fc2ca2e8a7b841e104df37a91d7230e1072f40849c9508de43adc398d601876119a618c818cc13046118840104420dd8164cc60c9472ab6a049999368244bd7e430eacedf13ac65be65b2f468c28a32da89680aa86a7712ca3464cf0f99e857a7c252d09ccf4eaca900861ca1ec618ceb174b48a2a7b2109cdcdbc8d12f5733c8c9f9186ac951926439daa8a4dad58b953b357103ae215ac20ac52b38b81ca1271ea1d2b18aaeaae781006a744021e555452ea7aff3b4023a99081faafe539aeb2206136201310e6ba6b064f695d6fe19e886d9a9b26b88a29057c32c8f95f2bac19a7e47e797e8f84c31c7e18bc2e3f171cce1a82e393e720264f4d0e8df88be717c84fa19148be530c58587e724abd1871a08c4a84caa7d47825ee98f91fe7abe748be472d6c64443566a889021c295b840436c40680310f1b47af9cf680582147a91f0362606de09d881401843c1097ba3d72e6693ae14aee14ab28243a048eb6f12e818fc85d5f1b020971825cdec0dbc276929a651e7d8e67d8f1e4f483e160b6f18ebd9220e353e5090e5754952b96289cb76c0926e41)) (uFQ 0x27f84e7893f824fb7927e81cb0e8fdf9efc87e67f706f4df9d2c5be5072838a106178cb1858ca4c324c33302b9fdd4fdb1e67df91d52087b14b45c39)))))) (d 147 xX8 (d 160 xYy (d 141 (jU 11834011 0x5ff14adfb73ec29c67f645e40025e0bd06143db1309db2330180dbe0ed83f582671471132ea782faf53a13f6c57ac1b) (d 166 (uIG 0x974a45454e4a5142596e) (d 148 (wfW 0x1c2c8ddc35e65f5020cfeccfc267e65004cf9c280eade05eddc2bde45e7de87e02e3dc24fde3dc2786896f25cf952e2817e19e1970a7cb8307d6f36843c357ef56e1363fb3f46964106bda43cad327ebdca51ca2e13f730f70ed13d0f15ad976900d001490c1f8426d00be86e2b6e2b4418ebc5c92379df242e4b569b2d26ccd8743d65106bda4fde89c5c96aede757e4989165d98b69b551484a84f0fdfc7340428c410eb75c51cd7aa420fb1e761cd7c5617cf4f4be1ca4afa14d77e1bb6f2c37e5ed1c5face99702191fd13dc2c9bb345eaebcfdc91e149176dc81c79a6d2b8e76dc21b29b51abe88a2984f62a6cc6aed5d60301a9d0e88733a7f5cae38ae29dfabd0a3e7d1077a97083c8051068d5340a7e872e6490d2bd1fb6a2800519aa313c8723593ee5e8eee73ce80282824c32b0cb3f2384a91e5795cc1730e8da7cbf27c6e4a72d835e5671213df391013707e19b43311e61476a3a2c48d44ac4fd92a52b5f81b75f34561df5a411b46bea452b574fd5c95c39affe2b769ef1ca9723a10bcbc70f0ce000f0a0248cbe34234695da5741e2f02de160895dd80ac3576cba6b65003ff89d282cb485f2a0f8aba57af60c3aaeea5e5a5fd69f9705235f452355614f90ab0e82723e5a14b06bdffc88da88ebd84850d04af28220c435442990f728084d880d00621f0b12260a0085a38079ee1b) (d 9 (wfW 0x74951d1c4ea90cc5b4d8e6743e38599b3c8af08d6d720fcb4b4b50acce86f93cf82f274759fad3c1026a784221c88a942170a705b83e433dc125a9203020008c0aa8b8c1c6081c53c6e11538a9c4cc26645ef862a0cf06791c27a74852118d8c443e85860c0b1b80d001c2aa810e4825962c48945f1862df4820918c06a43ad9b8160c180f0518c9050b7f3d65ca8f0e019ab461d0fc5981448a603621ce65e1b0206c3877008e4000705aafe35110309100708181143faba307229d808591841468a804c21d6da5bcbe9f86e1bc2999de05306e224c00cf46e67ae75c81942f8f9e541acf81694f16e0115e0c67b10156274c321f1fb72cac323ae35a395cbc323770936f49830c0118668cfc3e11c8bb827b49149363b6fb19c25d25d47095f6c2639f48662da6c3031e651b327d9fb44bd004c176bc20de5d1ca4126c60037f27b603c28a0a09578f0519a9f120879e529f0fc7a3a3fcbc2b3bc39ddc4c542bafb899a3165dc3769e583fcfd28232ad3b584968bb1dba73b17280867e7eed23c0c4354e3190f50372b3b12ca4e7f67121b86e80dc14c612525824c5ba245224fc5332b04d8649f704316b35b99644cffba26261b39100d100d930ea02dd7725824d46e4e72599a9846e527093b744fc91684cab600c49a2d28887571ae045c2547aed4c08b9346178954f4a4bc0a843236f0ab50144683c2b2ca611a2131008bf51316245d13b44ed9e3c22bddd2a7d528a704eb8107041f513f2ee85aa300a39a2c23c873d34965223c575fb243aaa903c9046a29dd5f3b7a4667b55cbf321bc538e6338f91d9c797c848c75f49c1b6aef532e4d0728a2519c872af2ad438bb1c0f8cae878347c9e4fcdb375fe36b81d3ccddc18b0f5f269199fd99cdbf3e8ee0619a2214c87228a1d1ccf818478893e2430891e2878830b61af32135a470c14751289b01050119de2cf2f344ced67e9e98c2b38ee56d47e058c0f091d3c123a8f4d57f27aaa8058e6f4afa7d1fe5a8019b7e228f4711018478891e2630891e2df79c4a27158b205a4337c47ef28a7e23f19450822236e6ec3c0d063e13fb27e127b724f30c4c0d61a3ef87efa1f27df41a27886a524a426a84286ce41c9932b24b0de7d3f7c7c354f09a4919daf9d4a96d3e261b1ec2f0bb87c4cf0832348b25e87a2df9bcf91052e1f6353f1e8d12a0618a99108871163e5564441dbd0cc5e0f0bbcdd2c95c58a9ec64f8f9c4b1b040929a0e487177614c1b07c7700d0805abe3e5c0c56c9324ca0a0c0cadf4185d3f6dd70280f9a7125ea8230a05c11d4429d14ac44d1942a35e28a828a948084883919fd3d12ec1eb4e33) (wfW 0x27438594b209b4ae58f14c1970a3995c24eaf2812b32030a012c28fe27c48793f995305234ca794f65289cdf288f44c09ff98fe9929452231c5eb66653a7c46950604e44cd0a2c08d220868abae4ea25479213c7fc2582a89fa22add08dd208e2b27272bbe3d155b5406145301810fc1dfce62f0713bc49f8ce4705d5ea5a38d0e1fca903cbcac1846e2bd91c3ad5ee56dc2a414cc7f478e06217c4e2620af18140043bce86bc5d60bb1dd887635e057b2544c292a4152353343b93bf8c1c8d9e5e223e143f5492a50a8216936484490ea4695c55098cf53c1cdd37dd1242604a485c08bea83ea90bae024e275a954291a5516a2c6c09bde88d30a9851d68faaa52132a2148253e3710fb4ae58f14c1970a3995c24eaf28a40614025854097f89f121e4fe654c148d329e53d94a2737ca04acfe8a7f98fe9929452231c5e91cc71481960a332b824dbc9318200582805fe0f821d0959c9520a0d25394eca226b7a08e4a92551f91fd24a22822e44f0ea853a086979c2dc25600811f527707a4982727d80e6625801f93de6d0a04c2082253a1f10ecc144da693e448b0604248911a04ec10235289bac52cd3c90961f7c100a00630570a39ae01c81c012ac44be40c004b04018518c860439da08e689c8a005102b5c23740dc22b572b9e451281045714018514e870438d222f3fc5f0c3812f91247254dfc39b712127d7063d9923ad7ec49e984cbe7eba6c2042eb1f3fd248f6120d88f97137b887a098113d10d51221c47a1c61391963c3dfd4f05334f5065061b29b7c804cb08480b1eacf7e6d4e14e8a6265323a41ecc9b4c84e12e4f5d1b919759709a61518c70e305c2bae08493d711e7082444aa3c54e78e32e77257a42e65e2127f5c4d70272a824b02e0040251a80272bd38ff1cb1d82906a9c8621e7c968948424e1e8756724c7d9d7c5df15b30e121f0b34ea859a4b7c3c7c3d9cbefc31d7d5e3dede4e49daa167025264ea0e4c4121a44e572f56c736106254a3a10e381f4ac8b2b1a0e7616cca6b856130a22260654ef8b818b94b5b7e5e103e97b3be20a3453c2510e47e17972c9631dc46f821fc87c446d770fdf09b10b45c04416e916537d5d357183f81d9936962da9d041a7388b852771d96d6fc77debcea5f26bd425a3c287dd5a48c896a96917f1f29c8ced1c45f8894e51c4a5478293a56fee46a4ae533744514944d2909392a51f4872ef155c2efacd123c29e60b966e277aba5f4066e873308724955b5c841c943547e2ab47456685ded06aa2e9c78ae2e3d3327d76fa77577647a2f8e3838eaba571205fff0271e7f3f362ce0cc6818232149682028fd1851c5cd908504823d836a087889b1e8e9de49f852989fd2d6159f7ee5742473962981d3051cc37049f0220a649c614025858723c917763e54c148d329e53d94a27338527d1320ddc8e7c7f4c94a2911a1ef424fcd869025e72224731c5208d828ccae0936f24c608016087254707c10e4fe4a90506929ca7651bf41806997f91fd24a22822b3be68c389ee1bf0a8d10743b2f48ab23e082461c1290e6a782041826c04f1160313091a850f87969f0a04c082462c1810e3f)))))))) (wfW 0x4a0253aa4499994e6a785af1334246a4ee0f49304e4fb01ccc63549ef368502610c657b9543d8381317c1a68981a1a1f41c6469044c4c5c5c60646594cc44550f2769051a29d11887a0c70a408d814632b8127a4986040058140512a1c0f810e9e4548140d229c539946fe83a6be4f489422811564f0a66d4f0c370118e0080ab9e8e2e50421f99042ce2d5448208245301a90e3eb061782f102c33ad362352b2c7b20ec7a253fce850640208245301b90f3a93327c616dc0ce01188f07c4e25dad297b44a0f5066b3f93820894c06a43857b24d4d880d00548e13))) (d 14 (d 148 (uE 0x9540726168) (d 101 (jU 11801373 0x61ef7a93f093d3b1792798646d01ac323c983f32624d0f89f7c0901221e134b03652c26b669d169e33df0244483e1e1b) (d 55 (d 141 (uIQ 0x30f4c7c25f64fc24f158cc93cc313035868fae1fae87c7c6c0b8df002004ce89a5a4b00a1e9c1e0a4157e5d3f7c009011f9d1b) (d 144 (d 160 xYy (d 161 (d 28 (wfW 0x199046b0e983e275269b55a693ca71da2509958a88410cd0cc405c4934c14e5090cacd3d112ce54c88f2e91838a1c515af4f4f8f4e96a948c611fca6f981b6159c096c276723e4f348f092d5c810409aa010487822f9cf4ea6a13a443091e497be612eb0ad612b6e2bdf48c644a7a751ca0ab75ec08134462390e9ead52024abd45ae0aac20b095209824001fc78df1860be9259653878293c207e082363c1f90f3ec182858287445d40434c444b22504943424c47c8600aa7f729239a082088980b0ed9cb8a252563e02ef030a3150ac8713ca76fd3f53d59782fbbccf09d37641626785611d278ddfa38fec5c97a31b43d95b3f0feef7132a782fcb8631741c789c78838287c09bf49bc35c8062d318f842d67e31f10f803d1ae02a0150acc6d626b08392ed3860c349fae02a095181ce16846403a10e2e3ecfc2f4ff4c5e33b8d90c262f1b8c0852294ae3e40927a51f15709b3515749016fccd54e79ef1cccefc28c5e37191dc2f4a104057f99a28623a53e345e88ab093c9938aefedcced64de08c45c484b5cc060ccc04803269d1441008a704121c8859b49a045f0f44b465ee179a905e30dc533362c8b525e8a661d0c97a8423712644abd2f42251e44b2f19978d325eb096112f440e963a75f0be365a4ea8375cbfa6363e52f567cdf965ef6cb25678c4d04d4ca18d7c405031959c8f2ae5538dfb4450d1456f0d90d0ed04d4763397fb61528f8f624322421940104022661926674018635c11532d401a241c6a54410e2870a466d3a4f49a9134090a0d1b302348d100a50c3d823520991224d819c486143528dcc818114e07443cfb060a160a1d114929010d31112c89412519311f21802a9fc8e08e681c6c898061087c0e6f8e4e4e4a418743e022894477a40c28a743a21e144086d420421590041119444199dc64f0b58acb59047c409640ef0de3d23af0699f2c42573516aea3c1046a6c3c21c2b8b139dee1e4ce468cce662f763983854e101534ee70e2b2e47dca0f364eb849c68f4e69c69101e3a8e4448a996f328d39d7c29e34f8d737a2719a2725a0018221152905c23a628e4980a9e4515553018514e06a43917b1e52549e529228ec8647e9581d2faa6040a3100a0878256fc7c0a050670c32110380f3e39029c30782436099991248a280d244028792254ce5404612e676241) (wfW 0x1048d44768498608581042cf5b4da05071c82c6a9094882a50b020b58f5a4f5621d569d49a6948090ebef9eb8841d52910c2376af790bd28066723e870d9b478fe4408184d4f87843d3bd3f25d58799a1248c00650b3ba5c6211c554f4ff789e969430c47a9fbd3c1046a784321e7d62e4eae4ef24d5fe396692b0a87d31c50c344f70a006145301890eaa5058d4464424c01a8c6f5b6c29494e3d0e18c8e1f89e040353e1a90e35737769750cbeaa0cc4c524d40911cfb2314e36c4b0e6d478bb1866a3f35d746aac498a08025462790e342be6fcb2f7b6592b3c626826a650c7005031959c8f2ae5538be57da2285b28ade1b21a1da09a8ec670fc7e9fdb0b35fbefebec974b1293081e335eac7252ed26daecf8aef37a6145d97704572ba3b6aebc3c88b5b8fad8f8a15c5366407ba8fe0c4b969da88a25c60c5c1afe0571c7934aeab8828914e888438c0502f541c9cdc498ae0d4c148fab610119231a03edd1c842064240dcd051c2b8005042f47c1468a885021e4d341c3d5ce0f0e2ab113881c508084829b33c2473b8271546123cadc147a4c400c58f0409aa5124871a14e4bcafb354e9831c8aa2c38585b9610a99302bf259f4e50f2707ca986c1b5c43c42106a8998f4fd4755f3e6654c364d8dd517a6468abe0c55a27)) (wfW 0x16ccc5949aa5369d412a87d491b6729c21b3e45389ee2497f914910826008c05d50afc84607c620727e154ea9d3326634e274e665476f89fc27f4e42904a786b21c602efe7ba3d8d99639347a2d7ab54095d9b57ed9736aadf465d3d3aa341a3b67e1d7abb4620c334442790f329a43a7812a25229c47976787d6e28e2fd5d1e89e0e4f0195e2775f707108528748e2e28e9e232a1d3c1c8ebf56252fc3e8844aec2c57e2392384e0655e1608e0ecac8244e1221009ec68f579a8e1062b1589792f321aa1e9c250a75599ed2284ce26259e0c281754c6306c8b3005a1600b06d469f1ecc65a2258f2c0426faf516c0a2453c2390e43dc108649a565e1c816d60988418822a28990d4b568709c27088577408710210921c48c6b9c8b910a1c850e685529584213321cdfc9e1ee2186463c3c10f44a4164f5cd81e18364a560ad43d04ce7932793cb163400b5e45828d3f9bbe00020914e88643cccce1e60fb3330b5301e8e6f3f3ce908d9e23ae7e3f3839b0631bc41f24e5b0541b0bc843114145dd6835dd084e1c749525494250d636ecf4064d9fbaee80ec88830114f0a64390580a1516834043a8488d43341c9b4c40d30826861c0d7544608689391361dce8eb820c30e0af13861e7efb3c927d087643a7c9ec3a640c120d10440ce9a19c83bd66619f9e07b30e8e68989a08c56bd19a278253c9f4da453a4a1ad266b0ba62d1729820461a44c935cfe11db9d823131c532461033c34c923d73ce518a90519aa0138871b866783307e5330c171c5a197c5a1668fe7c9ed4f8270857247a23849f878b23a7664a57f2271190619aa315c871fb6817a331d0782c2c46230d80c5d90a7603f37f8c25636110ad25a36161eafc8c974fd8a01621a806222a11608758fd0cc7c0e0903f7fa35d66335507c000012a248ac571a7fe0008164ce1062229910c871a8dc668608968282754b03254a396686c14827f54c06145321810e45fb7a03d1523d0f63f74e3cc8021e6851020825e7a65cf0d9f4981448a603b21c281636880a70930c10b020859e35))) (d 28 (d 151 (jU 12589722 0x643a74d34da2714b2181906f190074d004c88e09ead5ecf0a35d43ba8408198591d33b0a674c642f8c06edec9a7ce995ec2a3219) (d 58 (wfW 0x934e21d2a9954a58b2663e0b9fc9ecc68ee26131295c960e28994d6f0ac527bfcfdc64f0712974f626fd363a1ca7662314aa4dfd699ed857cfe693a094953a1ce3188511e27c1c92989d13994b148535c1abc01362686e7a02110be6171cd258539d3a9634f6484737a03f4b4bf0948400d118d843e6998b3304e178661f856c4c77e019999f0ac1c57e5311147e2c1f9e091bf07e8d3b0899bb948043044a8206a0aea9580192a41d90d1f249f953018514c864438d118ad636680aae16b0167c0b8e30970fba4463fb811a7a198349301820c683111c8491a4c1af1903c7fea8386e68f88d35f2969baf5103d16a11cf2f7c09ce517b850609f387b60a278549cb24e3c195e2f1324050a48bd903253e51e804d0090cf345ec22f72d7910b0d8237ccaf134760a5e2f11ea4a93937daf62167b05139891193b74bc142dc45124b30995c5a34c5c4cae0f0c6310f69826239456e4b7573a5ccb8b4349b09924a35be2abb986c8380d508c24389ccb6de14117b4144e15266d0e3c133c14f03b40a7c2030a7c47a0068010ce4ff208850d806f92bc4c3b01dcf023c076d34e427c2a9149c37f90c429ec089c89018ffdbd0644964cdb54a34c9718c0221f912a7882053a830598b84a7948664fa69346d3a1e250d71388d90908a0a008630ecce190504908428c3e68f5a69ae1861928884f6821fa78ceb0b69008bf964b4b63befe08236341c90e34672b612407dc08d8c27020720c640c2a1000aa18124848641e410f4e71490240c914314332447c1a621d1af39e48921120463c1d9936817fd29c864f71c7633f830da849a93e099138fc9bc10a847f4fd26da923fdaa9a8023ab2ac727d623f7cbe7fabaa8a88bd13ada7c944961c60380c2c0411f0c209e61472d763c72ea9828bfd07f492e4364f8bb824384f859fc1a6da489b6a9f02ba88b8fcb0782829223928d928d44c89fef8a497f7394bc82b46f2c9924fabc9febfa3fbf97d2fe7e9f29ca264485bdc8e2692cee1a19d4eef0ddb7376129260912546007cdc9b83f722e4e53c1c070f6bbaf0bc0df76f743ee8bca78388e13f63eec8c977a09f187f2ab1743a61f861d9e2195d187014500125551fd1849a5d193e4c79b5164c3f06e8f22c1ba3fa2cef048cae57413d20464947e1e387951694588f573c08e36060204c1f19c23102029e20a1f37f1324c8891244e0d3bfa174fd375c0a03f69d6d486629db3c30d8c7049ea6091943a131e9977cda775d34c3c80b967749da7a67d7470028c94f0904388461e21e2668403ea1830fc5de6f488a8407a05158f4fc7f50d820894f07643ad4e430e82c1206e0c8b1c8180a7640a1c6e59ec2381384c16131b0f832125daad3f1298745050003111510ac43dbdd50b60e41fb19f8221fb8fc67221f81133ffc475a47c3de1f63b3f69e30445c93529a97f8dfb2455f1c99f9f7ecfe4b08448b0d11789146e549e316391f0647cc86323828dc029146efb214adecade9f0d67241fbcba1c48e29971cbb22c11628b222bbb151f22ae83faf9761b2df12b3f9293589ea6ea3cae3744a20e14a23c28c2851e7ecbc838b64b6883283c5105125142872ba029348e0cf41e0901a9c188870a3f) (wfW 0x49a053a090a17176f299d148ea3d0fa4f52f508d4921b436494482baaa7ae7ea4268877ab8d38302c6e0320080aae1c904b2c58912f7a0851862df4820914c06a43bda10f320504805a019a7d6860122b6f9c2ec2b82b0ae07489d88a8339d8fa935a80984ecd5c1b2c3363d4651819d4c3b0765c1caedd592b6061a2a2170879f2d9379c40e067808e47ceafd317c6530afec58563f3a2802c61d257f1305604238837c038fe11f474ae6c48da97c40d041d7f4ccb212a8cfec95841d1c857904101c0d208f8648519fa2a8d21e0f2825a4e074841028a683521e90cc09410504be8a668163d46dc504cd39342f9e19a081098054090e7803e1f6140f2a01fd880980987a81417a99b309c06006be2833d880990989bd50a04cf042d24a887f21e69edd9d5c2081ca49210609e87da3a4f1400d847e87993c420206145381c10e36b13e7c4da78230e22ec7c186397192f051d3f4142b3578bc9898a8a8f8208fc3f82a0db762f7571000c3453c2690e71e846c479f1209c523b204ac42e6bc9aa1b9d3f127c9d43ecc8b2b336408fc5cc294f13e3a1d2360e425442b90e447cb5c213439087b8477919110012ebe605d649dc85800c28a643321e9ddeb71b081c0d202b94e5040ac9c2176883b5eac65bb94c06145341a90f3454920545508621048c01c87c09b8145124e3ec0cc1c9020229c0cc87a3369f0f748b99ec79462786941af660c699ac4e101628f0423e1e8341ed8cf04099375e20028915009643d507294271537681c74a90241a4342749e49c9cd628f813fec97240c28a703a21cf4f4e0e3040e068138b5a9ac8513838b94504d6bd58c9e274840c28a743a21c88489d17d08cd6194616593a78b9c437e2160130156043ea03e0fbd41e5383e86c1302628d51a284501ba3138180349a1b04c8984e8c3e9e42904c807421dcc3a092e47daa5ccc89d3073a4dcf85ce6c18efa2e74b9c8930a80d10fd79744c52c7e5c3fc4cde8f8a1ef8fc2a9f1b5133972bf113762344beb6091647e8fd9f93f3c783f3c6c8c970a3c3871ff57b44543f8f94563fd1fcae54970e3f29e567fd78d83909508ac43d0c45d404c380f83431007034347c8d9001fb31e5a01160f6b5530633f162a0030d14f08c43991f4cecb9cbf38d83513c8fabb4091c755131fccd9e8747faa364cc9abe26c830c94e88c43a86cd1c3072286cd3c307257e1ce9a6050d99cf1dc19e3b99fb10c1d0cf1d057e1c02408acbb67438d3a9e05e80916f155518d0d83f4770dc6bea183b46be3333a1c3073f854c3d80210e20438b23b86af1afb08b8d5095a43c10a3d))) (wfW 0x15a5b4982504187942112c27f64fc24f5e49e927986493e035868fbe1fbe87d1279bdf542150d0a9c5382606551be7c7d28127a49e8f7c7e852a09a810b412a01d0878161e50844b09fd93f093d9927849e618981ac347df0fdf43e893cdefaa10a86854e29c13032a8df3e3e94093d24f47be3f429504d408d4d78a2992ca74db06acd8702f926850851c34a40796084f303b06fe43c722044fa08041048a743e21e2be0fbf9f3c5f83e39bd07169fe3cf91d85f57e8891b3e3d0ec7fcba703f2fcbb081c388c1848a6736819bfd62690e9f124b0b84420818008a23e18a18449e48e00240f4818518c05e43d3a85244daa71e9c052a948c6119d912eb8513533a004ace47d0f1999c008e7e22041026a8c4421f9f5af898381b2a81191e3602f4f13458a9e7733b3cc6c1024a683421d3e5f93194772aa0ffe093ca6a27aaa81278981032032c323f7ccbfd3791f7c421df35544b00314b13d55075509f54f1551550df0fd5495582d06c847721c6916b4054962b684c504172ced033bb902c1e303c267c123a8fcf57f648429041a649d8f8fc23e18e3f2d4a0073b7c08c3ca11c209fd93f093d9927849e618981ac347df0fdf43e893cdefaa10a86854e29c13542a8df3e36ac493d24f47be3f429506c6797e7d541a91eaf0b02f05668150a41648e4bcdacff5020938d8055f10c9943219459ddc21010f671abd8315c505c233d04047e9497f9f5bf52618591226809226b1fb233d1fa6b2800519a9f1248725f840e207033c04723e757e9423210c71b1e9f8fe560b2370a12c0e98fc27f80b127f093edc93e6044c0eb0e8fbf0fdfa1fa2499bdfaa18549a1a9ca9c80587948a75be7e4649349268f7e36a10ad4a9132511c60f30f3c204fe64fc127b79278c34032c347ef9ef90f9127edf2a10541a129c29c4541546fcfb2b0927924f47df650050254618b5f822b)))) (uUE 0x1878f0809fc64fc093f493c30c8062c347f7c7be21f38d877c74a44b12591502069a10d08541b3e65666faa948a01)))) (jU 12917403 0x994187e7d7e3d737faea039e1e8f1fc30f40fc18764cf94cf84cc1331423c25c89748c443f3d81eef219d33e1331d8062c5423e))))))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,r72⟩⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r87,r88⟩,⟨r89,⟨r90,r91⟩⟩⟩,⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,r98⟩,⟨r99,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨r105,⟨r106,r107⟩⟩⟩⟩⟩,⟨⟨⟨⟨r108,r109⟩,⟨r110,⟨r111,r112⟩⟩⟩,⟨⟨r113,⟨r114,r115⟩⟩,⟨r116,⟨r117,r118⟩⟩⟩⟩,⟨⟨⟨r119,r120⟩,⟨r121,⟨r122,r123⟩⟩⟩,⟨⟨r124,⟨r125,r126⟩⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r130,r131⟩,⟨r132,⟨r133,r134⟩⟩⟩,⟨⟨r135,⟨r136,r137⟩⟩,⟨r138,⟨r139,r140⟩⟩⟩⟩,⟨⟨⟨r141,r142⟩,⟨r143,⟨r144,r145⟩⟩⟩,⟨⟨r146,⟨r147,r148⟩⟩,⟨r149,⟨r150,r151⟩⟩⟩⟩⟩,⟨⟨⟨⟨r152,r153⟩,⟨r154,⟨r155,r156⟩⟩⟩,⟨⟨r157,⟨r158,r159⟩⟩,⟨r160,⟨r161,r162⟩⟩⟩⟩,⟨⟨⟨r163,r164⟩,⟨r165,⟨r166,r167⟩⟩⟩,⟨⟨r168,⟨r169,r170⟩⟩,⟨r171,⟨r172,r173⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wwE:=tree85 d (rL8 [xE3,jOh,xqe,Fc4,Vmi,jP2,FcL,jLf,FdS,FHI,Vvv,jgC,jZQ,Vrp,VCQ,jZg] xE3).get (rL8 [(uB),(uEC),(uXL),(uPP),(uMN),(uCN),((fun t=>jU (t%268435456) (t >>> 28))),(uE2),(uKQ),(uJL),(uGd),(uPV),(uOi),(uI5),(uED),(uLU),(uNa),(uIK),(uBC),(uBf),(uHa),(uAH),(uNJ),(uCe),(uD2),(uYp),(uIG),(uAK),(uRl),(uQi),(uTs),(uY9),(uEQ),(uLf),(uOF),(uQJ),(uAZ),(uSo),(uNK),(uQN),(uGe),(uIb),(uPN),(uPO),(uHY),(uE),(uEj),(uBl),(uCK),(uAi),(uXz),(uAO),(uKW),(uXy),(s 4 10 34),(uaB),(uYv),(s 4 17 34),(uEp),(s 6 8 11),(uUb),(uZJ),(uMF),(uPU),(uUJ),(uCg),(uBM),(uKb),(uIS),(uXZ),(uPX),(uMs),(uIQ),(uXu),(uC1),(uNY),(uKR),(uIc),(uPW),(uT2),(uEI),(uPL),(uLw),(uEG),(uLW),(uEd),(uRn),(uBx),(uXA),(uUK)] (uB)).get (uB) 8 4 7
theorem uCnI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59:ℤ}
 (r0:xso x9 x33 x11)
 (r1:wdV x33 x12)
 (r2:wpb x39 x33 x55)
 (r3:wk6 x39 x33 x55)
 (r4:wdf x40 x12)
 (r5:wuj x40 x55 x33)
 (r6:wqZ x40 x12 x55 x33)
 (r7:0<=x45)
 (r8:wiO x45 x55 x12 x9)
 (r9:bZx x45 x55 x12 x9)
 (r10:weu x45 x27)
 (r11:wdV x45 x27)
 (r12:zfW x47 x33)
 (r13:wvy x47 x33 x9 x30)
 (r14:zbD x47 x33 x9 x30)
 (r15:wdH x48 x9)
 (r16:wdH x48 x47)
 (r17:wqK x48 x9 x47)
 (r18:zsu x49 x52 x59)
 (r19:0<=x49+x0+4*x4)
 (r20:zbz x49 x52 x59 x0 x4)
 (r21:wpJ x28 x34)
 (r22:wqA x28 x34)
 (r23:wpJ x29 x35)
 (r24:wqA x29 x35)
 (r25:0<=x36)
 (r26:zuX x36 x55 x12 x9)
 (r27:weu x36 x13)
 (r28:0<=x37)
 (r29:bZx x37 x55 x12 x30)
 (r30:weu x37 x14)
 (r31:wdf x38 x28)
 (r32:wdf x38 x29)
 (r33:wfS x38 x28 x29)
 (r34:we7 x9 x15)
 (r35:web x9 x15)
 (r36:wwy x3 x4 x16)
 (r37:woy x3 x4 x17)
 (r38:web x6 x18)
 (r39:web x7 x19)
 (r40:whw x28 x58 x20)
 (r41:we7 x29 x21)
 (r42:zqa x29 x22)
 (r43:qna x29 x59 x23)
 (r44:0<=3+x53+x4+x59+4*x24)
 (r45:qik x41 x23 x59)
 (r46:qik x41 x24 x59)
 (r47:0<=x42+x51)
 (r48:zti x42 x51)
 (r49:0<=3+(-1)*x51+x4+x59+4*x25)
 (r50:0<=4+x9+(-2)*x26)
 (r51:xLM x9 x26)
 (r52:wdf x43 x26)
 (r53:xD3 x43 x26 x12)
 (r54:zMj x44 x9 x43)
 (r55:whw x46 x50 x58)
 (r56:qeX x46 x44 x50 x58)
 (r57:jzM x33 x9 x11)
 (r58:0<=x9)
 (r59:0<=x30)
 (r60:wnY x9 x30 x50 x57)
 (r61:wik x9 x30 x50 x57)
 (r62:weQ x55 x50 x28)
 (r63:wed x55 x50 x28)
 (r64:0<=x33)
 (r65:wdV x33 x55)
 (r66:wgw x12 x31)
 (r67:wdf x32 x39)
 (r68:0<=x57)
 (r69:wgY x57)
 (r70:0<=x0)
 (r71:0<=1+(-1)*x0)
 (r72:0<=x59)
 (r73:who x50 x10 x0)
 (r74:wiS x50 x10 x0)
 (r75:weQ x2 x10 x29)
 (r76:wed x2 x10 x29)
 (r77:ww0 x55 x33 x12 x9 x3)
 (r78:wed x40 x9 x3)
 (r79:whN x50 x28 x9 x3 x27 x2)
 (r80:wdH x52 x48)
 (r81:wdf x52 x48)
 (r82:wiF x52 x4)
 (r83:0<=x28)
 (r84:0<=x29)
 (r85:wdH x57 x34)
 (r86:wdf x57 x34)
 (r87:wdH x0 x35)
 (r88:0<=x53)
 (r89:0<=x4+x31)
 (r90:whN x50 x28 x9 x3 x13 x2)
 (r91:0<=x58)
 (r92:wh8 x28 x58)
 (r93:wnn x6 x31 x9 x3)
 (r94:wqo x6 x31 x9 x3)
 (r95:wlJ x7 x50 x28 x32 x9 x3)
 (r96:wk9 x5 x50 x28 x4 x9 x3)
 (r97:wj1 x8 x50 x28 x58 x9 x3)
 (r98:zbh x8 x50 x28 x58 x9 x3)
 (r99:wjW x7 x6)
 (r100:wh8 x6 x7)
 (r101:wfS x5 x8 x7)
 (r102:wh8 x29 x59)
 (r103:0<=x1+x10)
 (r104:zB4 x28 x3 x14 x1)
 (r105:qee x31 x32 x53 x10 x50 x15 x1)
 (r106:zfY x3 x4 x16)
 (r107:wsp x3 x4 x17)
 (r108:qmf x28 x58 x8 x6 x18 x56)
 (r109:qmf x28 x58 x8 x6 x19 x56)
 (r110:wgw x20 x56)
 (r111:0<=74*x31+(-8)*x32+(-92)*x53+38*x10+6*x50+48*x15+50*x58+(-3)*x3+25*x56)
 (r112:zsc x28 x59 x1 x10 x29 x58)
 (r113:wdV x29 x21)
 (r114:zAf x22 x54)
 (r115:wdH x54 x41)
 (r116:wdH x53 x42)
 (r117:wdf x53 x42)
 (r118:zLx x51 x59 x3 x29 x4)
 (r119:qRc x32 x50 x29 x3 x1 x10 x28 x51)
 (r120:qik x54 x25 x59)
 (r121:0<=x10+2*x59)
 (r122:xFE x33 x10 x29 x58 x9 x46)
 (r123:0<=-1+(-1)*x31+2*x53+(-1)*x50+(-2)*x15+(-2)*x58+(-1)*x56+(-1)*x54)
 (r124:wgM x26)
 (r125:bZV x22)
 (r126:wmN x13)
 (r127:bZV x15)
 (r128:(0<=x33+(-1)*x12+(-1)*x28+(-1)*x10+(-1)*x29\/0<=-1+(-1)*x33+x12+x28+x10+x29))
 (r129:bZMc x40 x55 x33 x17 x22)
 (r130:(0<=-2+(-1)*x4+(-1)*x53+x15+x3\/0<=1+x4+x53+(-1)*x15+(-1)*x3))
 (r131:(0<=-1+4*x17+x21+x12+(-1)*x31\/0<=(-4)*x17+(-1)*x21+(-1)*x12+x31))
 (r132:(0<=-2+x9+x3+(-1)*x53+x33\/0<=1+(-1)*x9+(-1)*x3+x53+(-1)*x33))
 (r133:(0<=-1+(-1)*x19+x55+(-1)*x9+(-2)*x3+(-1)*x33\/0<=x19+(-1)*x55+x9+2*x3+x33))
 (r134:(0<=-2+x13+(-1)*x4+2*x17+(-2)*x22+(-1)*x53+(-1)*x59+(-1)*x24+(-1)*x50+(-1)*x28+x10+x9\/0<=1+(-1)*x13+x4+(-2)*x17+2*x22+x53+x59+x24+x50+x28+(-1)*x10+(-1)*x9))
 (r135:(0<=-2+x21+x59+2*x22+(-1)*x54\/0<=1+(-1)*x21+(-1)*x59+(-2)*x22+x54))
 (r136:VSl x9 x11 x15 x12 x31 x4)
 (r137:(0<=-1+(-1)*x12+4*x17+x29+(-1)*x21\/0<=x12+(-4)*x17+(-1)*x29+x21))
 (r138:(0<=-1+(-2)*x58+(-1)*x50+x55+(-1)*x10+(-1)*x29+(-1)*x3+(-1)*x56+(-1)*x31+x53+(-1)*x15+(-1)*x59\/0<=2*x58+x50+(-1)*x55+x10+x29+x3+x56+x31+(-1)*x53+x15+x59))
 (r139:(0<=-1+3*x33+(-1)*x49+(-4)*x59+x0+(-1)*x9+(-2)*x3+2*x28+(-1)*x42+x51+x50+x55+x10+(-1)*x2+x32+(-1)*x16+3*x22\/0<=(-3)*x33+x49+4*x59+(-1)*x0+x9+2*x3+(-2)*x28+x42+(-1)*x51+(-1)*x50+(-1)*x55+(-1)*x10+x2+(-1)*x32+x16+(-3)*x22))
 (r140:qTh x29 x22 x21)
 (r141:wmN x27)
 (r142:(0<=1+(-1)*x9+x15+x28+2*x58+x24+x59+2*x50+(-1)*x3+(-2)*x17+x56+x31+(-1)*x53+2*x22+(-1)*x33\/0<=-2+x9+(-1)*x15+(-1)*x28+(-2)*x58+(-1)*x24+(-1)*x59+(-2)*x50+x3+2*x17+(-1)*x56+(-1)*x31+x53+(-2)*x22+x33))
 (r143:(0<=-1+4*x33+(-1)*x49+(-5)*x59+(-1)*x20+2*x22\/0<=(-4)*x33+x49+5*x59+x20+(-2)*x22))
 : False := by
 exact Gap74.uci (jYs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59)
  (efBU (l (q (qfE~jV4~wf1))) (l (q (jV4~wgF))) (l (q (wgW~zrU~wrr))) (l (o xh9 (q (wjc~znR~wvV)))) (l jVkH) (l (q (wkY~wrr~jV4))) (l (o jVkI (q (wh6~wvV~jV0)))) xrM (l (q (a (wlk~wvV~jVI) (v 9)))) (l (o jvh (q (wok~wrr~jVN~jVC)))) (l (q (VRw~wxt))) (l (q (wok~wvm))) (l (q (a (a (k 1) wrs) qkn))) (l (q (wrs~zrU~jVC~jVa))) (l (o (q (jV2~ws0~qYi)) (q (a (a (ws0~znR) (v 9)) jVy)))) (l (q (wkz~jVC))) (l (q (wkz~ws0))) (l jV3a) (l (q (a (wzm~zoE) (m 4 zqy)))) (l (q (a (a wzm (v 0)) wtN))) (l (o (q (a (zpY~wvJ) (m (-4) zqy))) (q (zpY~jVj~wur)))) (l VOy) jVif (l Xco) (l VBU) zP0 (l (o qyr (q (xtM~wrr~jVN~jVC)))) (l (q (qUx~wir))) zD1 (l (o zTF (q (whr~wrr~jVN~jVy)))) VPH (l (q (wip~jVu))) (l jVhU) (l (o (q FWE) jVhT)) VhW FhW (l jVoq) (l jVor) Xec (l (q (zBD~wj7))) (l (q (zUP~zkc~woT))) (l (q (jVd~wlH))) (l jVkW) (l (q (VVE~zqy~qfs))) (l (q (a (a (a (a (k 3) wnk) (v 4)) zqy) zTK))) (l (q (wia~zEm~Fb7))) (l (q (wia~qfD~Fb7))) (l (q (whZ~wpx))) (l jV3c) (l (q (jV3e~qPF))) (l (q (FGL~wuu))) (l (q (jOZ~wtZ))) (l (q (wpe~jVV))) (l (o (q (wlm~jVs)) (q (wh9~wlm~jVN)))) (l jV3f) (l (q (a (a (a (k 1) wtB) wrv) qU8))) (l (o (q (wps~wpz)) (q (jV2~wps~wzC~jqN)))) (l (o zuZ (o (q (qfE~jV4)) (q (zwj~jV0~wgh))))) zpv zpo (l (q (a (a (a (v 9) jVa) jl7) zBN))) (l (q (jVC~jVy~xiT~zoU))) (l (q (wrr~wzC~wt1))) (l (q (wvV~wrv~wsb))) zgQ (l (q (jV4~qAN))) (l jVkV) (l (q XnX)) (l (q zoU)) (l (q (a (k 1) zBN))) wmc ws5 (l (q zqy)) (l jV3g) (l jV3h) (l (q (jTg~zdo))) (l (q (qUs~wuL))) (l (o (q (wrr~jV4~jVN)) (q (wrr~jV4~jVC~whD)))) (l jV3i) (l (q (a (jV3m~jVX) (v 2)))) (l (q VVU)) (l (q FiR)) (l jV3k) zoO znY (l (q XdY)) (l (q (zBN~wf0))) VL0 XmZ (l (q (a (v 4) jVt))) (l (q (a (jV3m~jVL) (v 2)))) (l (q zkc)) (l (o zpl (q qDV))) (l (q jV3n)) (l (q jV3o)) (l (q (wi5~wzC~wt1~jV3~jV6~wmg))) (l (q (a (a (a (jVE~wrv~wsb) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) wzC) jVz) qDV) (v 9)) (v 3)))) (l (q (jVA~wrv~jVu~zkc~jVC~jVP))) qSc qsB qHC (l (o zsT (q qfo))) qgC (l (q (a (a (a jVz (v 3)) jVK) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jVt) qAi) xCs) zNB) Fum) whX) wng))) (l (q (zBT~zeU))) (l (q (zBT~xHj))) (l (q (jV3p~wjS~wv1))) (l (q (jV3p~wj6~wv1))) (l (q (wlS~wv1))) (l (q (a (a (a (a (a (a (a (a (m 74 jVt) VS2) (m (-92) wnk)) (m 38 jVB)) (m 6 wrv)) (m 48 jVM)) (m 50 zkc)) zkd) (m 25 wv1)))) (l (o (q (wsb~FkQ~jVe~jVB)) (q (jVu~zqy~jVw~qDV)))) (l (q (jVw~wrk))) (l (q (zGC~zoS))) (l (q (zoS~wnS))) (l (q (wnk~wjH))) (l (q (wyv~whZ))) (l (o jV3l (q (wpx~jVw~jVY)))) (l (o (q (jV5~wzC~wuL~whD~jVe~jVB)) (q (jV5~wzC~wuL~wt1~jTh)))) (l (q (zoS~qAY~Fb7))) (l (q (jVB~FkQ))) (l (o zuZ (q (a (a (a (jTU~qAV~qU8) (v 9)) jV4) wtB)))) (l (q (qOA~zO9~wzC~wiq~jqN~zlY~zMK))) (l VL7) (l FH6) xiV zHa (l (o (q (Xg6~jVz~jVD~jVw)) (q (qin~jVI~jVu~jVB~jVd)))) (l (o (q (xJg~wvV~jV0~jVg~jVO)) (q (wh9~wkY~wrr~jV4~jVT~jVb)))) (l (o (q (a (wh9~jVY~wyv~jVM) (v 3))) (q (a (a (a (a (k 1) (v 4)) wnk) jVo) jVP)))) (l (o (q (jV2~zkq~jVW~jVI~jV1)) (q (zid~jVx~jVN~jVt)))) (l (o (q (a (a (a qyA (v 3)) wyv) jV0)) (q (zHO~jVP~wnk~jV4)))) (l (o (q (qdS~wrr~jVC~whD~jV4)) (q (a (a (a (jVh~wvV) (v 9)) wj3) jV0)))) (l (o (q (a (qTA~jVY~wkN~wlj~wyv~qfo~jVp~wzC~jVz~jVB) (v 9))) (q (a (a (a (a (a (a (a (a (a (a zxo (v 4)) wjq) woi) wnk) zqy) jVf) wrv) jVu) jVD) jVC)))) (l (o (q (VUu~zqy~woi~zMK)) (q (qSG~qfo~wlj~zoS)))) (l (o (q (zwj~jVG~jVM~jVI~jV1~jVY)) (q (a (a (a (a (a (v 9) jVJ) jVo) jVN) jVt) (v 4))))) (l (o (q (zTe~zkq~jVd~jVx)) (q (jVI~zid~jVw~jVW)))) (l (o (q (jV2~jqN~wzC~wrr~jVD~jVw~jVP~zlY~jV1~wnk~jVo~qfo)) (q (a (a (a (a (a (a (qU8~wrv~wvV~jVB~jVd) (v 3)) wv1) jVt) wyv) jVM) zqy)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (jV2~xNR~zpY) (m (-4) zqy)) (v 0)) jVC) whD) wsb) wjH) wpx) wrv) wrr) jVB) jVH) jV3) jVr) qsj)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (jBn~wzm) (m 4 zqy)) jVj) (v 9)) wj3) wt1) whZ) wxo) wzC) wvV) jVD) (v 2)) jV5) jVc) qvD)))) (l (o jV3q jV3r)) (l (o xIq zrk)) (l (o (q (zHO~jVM~jVu~qU8~jVf~zqy~xiT~jVP~wjq~wv1~jVt~wyv~woi~jV4)) (q (a (a (a (a (a (a (a (qyA~jVo~jVz~jqN~jVp~qfo~jl7) (v 3)) wkN) zlY) jV1) wnk) wlj) jV0)))) (l (o (q (a (a (a (jV2~qYi~zpY) (m (-5) zqy)) jVl) woi)) (q (a (a (a (qkn~wzm) (m 5 zqy)) jVS) wlj)))))
  (d 53 (d 56 (d 124 (uB 0x5050cb3) (d 125 xE3 (d 6 (wwE 0x180b85160a997f320c0ec110718f64fa49d31be0df893c089cf27df3ca3c7ce4c1237d6c367e5529328e6412eab1befce797e087c7b69b3ee87479c45e23d20ee93d3499329f853f8d2702859c0dc2587cee59c8ae036ace3653f54e14e3ed04d01bdf899589ca7e7ece06e12c87670f53a538fefc6fc3dbe47521f1d93c4824c98de0df127004cf07de788e5637ad0d1f92909a020444d05212121226379f99e29b51c501ff1f327e308127c1bf037e893d0301874f7e87c8e4ca7a35496037e65a2c08e164498932c21843086141bf3f1878f267f6a8684651dc87b27a49971be24e0099e0fbcf11c3e62643392909a020449090ac6f3f33c0f897916c461bcc0ec11070cb62f48b4c5f05f88b805e387ee4598e468c5f56167e4a4464de860eac5f8de383c8cde3d6967de1e3ce45519d4c6e93d349a653f0a7f1a4e050b385780f1f3b96722b80dab39b29faa70a73ed04d037bf7653f7ece15e03c3caccece3d4e94e7f7e37e3dbe47217d544d24c0fe760883839fb47f28c147c991fc23fc51f81c0a3c7f2b7f47e0fc9c8fec788f496272ea5c388fb8917e87868c518a31462647f3e28f1fd0c71e4e3d08657c174b1325218825484286ef424f387c38030e1c199f067d1874043881f573e43c07a1f6560ac8925e2bcd21060b81700e10cfbfe207dfc9aab2567f6c241ad119c571cfb47e51051e10c8f23f08fe28f8181471f95bf47c1f2723f6388e9289cb52c381f705c0149688a2288a22647e7c51c7e8638e4e3a8e3e944c910b392a41f03773ed1f9441479323f08fe28f8181471f95bf47c1f2723f6388e9289cb52c3813249c1702e1a2288a2288991f9f1471fa18e3938e56944c910b392a31dc376c6d1f8a20a3d8f447e11fc51f018a307eacfd0f81f7f6a4e4d4981426b48508a2510a2144289323f7e8c1f8f0e67c6fed49ad119c4f268fca20a3d723f8a3e06051c7eadfa3e0fbf4a4e5a961c13249c1700c65a2288a2289323f7c51c7e3c73f31c7fd2932446011d982e303b0441c7ef29e4e27b8fe7e7d7cf0c134d047c9a689b4894e9dfe4fab4e135d247d863c91043f7a1f018028f0fb1f9fd5a7293007d4e93c840133dfc9eaf097107d08f0828890f87e1b903804720a403045e0c422702e17be384f23c0f2c79dfac3871e0001f7493df26a3c3288f85a13947e68e38728f847ca8e40305180fdbde63f20f807c94670f371a2d521e472d29c49f1f1fa8c07e6e72fc3d0eb542d08be0f8a3f251e4c3d91fa28f4180a38fd987dfe4f83e428ec87d8e3c95087d1d252034f23f3f1471f98e7af90fc3ca8908b80b8b9b300201e37) (d 48 (d 127 xqe (uBC 0x39cd1e14051d23d1468015078489e22a381cff24914924324d0a8140a05211e7f507849ff26)) (d 127 xqe (d 118 (jU 13931166 0xcb362ff48bf2646f846fc45fc0b02738bf2b5fa2f82f9f8aa64dc608df5c61e870221b991b9c89c89c89c94e2237cf89ce2fc3c24e62a993439) (d 17 (jU 9605793 0xe768f380a32647847c51c0150f12271163839391ec445484e4a4272321b505050524123cfd43c494e25721b) (d 101 (jU 11836192 0x147cddf8d705dd11bc237abb900424a01f0fd1bda17846f00f00789e8df65c8252129b4c0b447834f8eb835c1ae0d722378fe4a01f41e5c8d31) (d 77 (d 14 (d 122 (uBf 0x63cc9f1801270e18df037d1274080c3477d1f03cae37ca609904119ca52b40968e0180601820df3f1876e99263f09111) (uBf 0x33e65f8c8097874c7781de897a04065a3be8f81ea1b280a104129887421f44888e40a0641920ef3f1976ea1283f09121)) (uHa 0x31f327e308127c1bf037e893d030187477e8fc0f95c6fca704e414189cb296828609a7066384308610c2837e7e30f6e9c938fc2a181)) (d 14 (wwE 0x7a3f05c2a163310391c970ee66422290c894006163e2a6e11c1958d95b16c9839d92a3f57b04ead0808cc13ab279aa91ed93410b43da9111dc4c4fe2c2817c6b823123f59812702c918a3265e0d794688ca7a41f05fe17f17cd1813745ee5a0b4648c1f72055d8a91474de51a2b04665c49ab97b57cad15a771dd37b9e1453de08c12a34b787e6003a4462b0be2f05dd0568bd2ed38879fa2048f5cc4614d339745d1745f3a10619a2617037701c2234c5d844e9161e191940e5b26810ff55b62e9f07b48ab06f08132ae06383f19828c94f8941b9b82edb3f1c97b4e1388e402d344ba0180923572e0ba7b329d1f2bcd23b37f10a5e9c8332cdb3a9f0a097c226a021af101b24a52991162083493b82305f5793757b2689337f3cd868c09fab902134575da9f140f83e79b2a45dd6f576143f6c2323f4c585118b0761533f4605ddf8f4f07432472020e42c853c5de595059d1a72828770e917a630c0430948f2017c12008421290209350308522e5319058a2412493c1b21f49e7c8fdfdb29bb79a94cd3764dd2ddb3cc092d1b88d82361333fc33da2cd4ee402303450508898dd06e83741ba46e74da23db7688f2b8ff02c7867c37e1ded30500d1310c1b89352c32171549222609d0018238f83c07490ae45e00001212b9174f4f9505415055099fb0872f402007e870380d500bc1bc3a0d126408bad0e7ee24050354e97503f93ddc1d1df46111162f1d7eaf08184d4e8741bc84c11645f861c11d0a5c1172ac582a27b344f6cc00306947fd317d2bd087683b99026e8101a856eab720063048e60808b4321bca219d48184d4f06a1b9e0f6fbbd6078cdf0fe3e9d73a001e781f72d70c70d1fb8607a3dbf5083b8787fc231e05127ca409393c3f78de893c04611f36e1f133e07a8e42af0264c13130abc21d401054150805bc7f0a1f811c4c9a2676319ee8b800c1090cc1a404411c86194000123f21c03f902061353a1886f8b2c0201f8f02893e0a049c301fbc6f449e0230919f133e0789855044c98262615410f223e44912d83005c300c0925bc7f0a1c111c4c9a267614725463806eabd2947d4051c80e47c47ca51ca0828cfaaf8a7878f28a24d31919328a24cf29f2872863f540b94141247de28cf93baa24c4bd318b1ba146144a3a06f2b81c22847af527a7be37c988f526200c61a33f267e07c7fa8a15384c9c138f4a142a70faa1f477be8c498ac326acbe70fa8f2744eec29048846f0dd982e170df3b45f0beb62b1da0cae1f4f83cf617018a7c1008d61724f9eb775f7fb45afa79d98884ee279dee114224fd24f4f7c6fa24f80c619f6307e4cfc0f8fc3142a709938271e942854e1f543e8ef7cfe193565f3870c793a2776311ce63c1f093e0501270c0f786f224e80861239f43e03d0f8fc981331807cb31664222c1980b0060248b78ff0a1c93d2644cee311be34030b999008241a1d1284431c8fae5c238e340b8a73c4f2c399745e75fe55102223cab332b468549e5a97b55eaa247e581866890500dde9f2bbc747f25e4116392e17239e97c4f18deb85d2f6283fd81446c5c390dc4b5034416c16826934a7d2786834718920909525c4beafc0c06a6c360dcf6c5a3063cf780107eac9f8219841048c34230de1804248405b5651464365050d78143a20723961a64f48609e19a5add40034d0c8eaa08a0a6a8e875420ce8862679783f73e6c6dacec7e5eaf62e2a88087a6ac64aba87b2337aaa120fd3cba07863899e1fbf268f9bc7cfac8feb2018e1caf87261830d89691808c1d9cc96aa3361a910f1f871fd90bbeae4b58c14607efdfa51986a4d4d8d81bcb0bc3e5327800b00658645b2d287d7c4b32001c727cc080267e5d95e508477e8288d100881bc05468c202048447621790098608365f9d309c24f860049c303de1bc893a02184fc9383e87c07a1f2cc84c0998c03e5993d83301600c1379fe1520c8c1196652644d9c888d05be3c9c49f30049cc078df06fc49e040c38df26f83c9be7d3098f303e866c335bc09a070380c098df7c61e7188d1275d349b34485189110d81bb1f0f449f8c2093c371fbe37d127c0630d1e193c30c2cc18032052706a0d20a3422c20a43086127be7f0d98f01e460c818f8f11808240885a09118ea1bbb8f327c30024e201ef0de449d010c2473e87c0795f789302640912925422281168b00600c01826f1fe15b932263f04c2f15e5f) (uGe 0x38b327e308127c1bf037e893d030187477e8fc0f95c6fca704e4152594b446304e01610c218430a0df9f8c3d34874e5004c2856))))))))))) (d 125 xE3 (d 48 (d 127 xqe (d 100 (jU 13898521 0x6a7b34fa4d38b8f9f134f078121cff11cb9ff4fe0cd090e8e12fc12f9200fd01a00343640c80f8138f9e3e2439fe9f) (jU 13931289 0x148f7b1f4ec717313e3b1e0b8211c7388d2e5ce97e0e6884747e3ae388403ed02d005a36106102b027313c7c8471ce9f))) (d 22 (d 127 xqe (d 118 (d 100 (jU 13963929 0x789b90fa643af9af9c7ce8c8781713585fc8ed72bfa2fc95666b47b055821181f460a3057f38fcd617f0f0f8cfeb5b) (d 3 jgC (uIb 0xb5f73a3c3ec3f27c4d0fd1d488a30f4462b3cfe2619af2d39))) (d 17 jZQ (d 122 (d 14 (uMN 0x7c5f1c0799e07963d2fc390f1002d3ac3df2ebc80a02d) (uMN 0x98be38119e07963d2fc390f1002d3a1947be5179010e)) (d 14 (d 57 (jU 5317273 0x1717c70233c0f2c7a5f873000e890274658273df2abc80a02d) (d 6 (jU 11768482 0x261bafe9af9ec3cf7c3df8d7e06085c7e56fd1f07d10bb9c6f08c292898c7c31e421714b61184bd8f9ef9f2171f879e47c2b08f8cb82963f29) (d 101 (uPV 0x2a9b11f488e2d4796bc2d7c4478062fe07e7cb5e794bc2d781f01f48afcf224e02a023309b63f2233073096a7cb5efdfc0fc79b99905ffc8936d9) (d 23 (uPN 0xe1193f249e294f7c37c893d01861a39fa1f80f9e1a393813902a7897882a30282a0aa1529fef9fe1a2b2f9b788f4272273f056) (d 57 (uPO 0x1c2327e493c1b9ef86f9127a030c3473f43f01f3c338342702720548335460505415416d0373fdf3fc34565f8308f4272273f056) (d 24 (d 102 (uEC 0xcd98) (d 21 FcL (d 119 (uEQ 0x28bf3c0071406c1b5cfa023e0dc3631f32e8e90be26940fcd9ff4657605e1d211) (d 33 (wwE 0x211144d4423c288c45b5e698c45980861488e402f824010e9549a0104202789d4c64162492011492783643f9a618e03d3563c08f062c2fa7e38cd247a92a7cfa1f0c0345a6dc0b9c71be58f89fec76ce24f9c73970573629e9c4ccfe1f8f3b03f4af185851183f4ae0c8eaae123fe72eb0f0eaf1bcb0b615771189bf707a6ac7811e0c585f3ab1e402d247a92a7cfa1f91e2d36e020914c06a1b8d3db45cf023783cb1eb7a402d640f8ca813bddfb830a478b4db5841048a683b0ddf90e91c8021820209201cd80608a010091490336118031de688813802880587760c23908213ade30822188e2c155b785d963574d39e6f939b9a59161c161d1cdd02c092efcaee17e8bf02f9925de6d1000803ab9e6d3e66ee5877e497cdb06d9ff0c336a8024033aac4706be189e77df1fd91ece0e807e1a3b783b793b83bc82a086b4774bbf8afa57c15e686b1df2401a39724f7c90069e41dce81f9dbc9dd50d73a23470a391d0070e5c9c3f34f1a1a0b92011a8244018cfbf2389a8c45851aae07b531c613fdf47c0f74d0044cf03ca87ce9b1696264792248f028514b8781b8e927f81eb5723779683943f8f78157d1bbd02c092ee4e787fae497157486a236ca50d1a3ca68df8c86e250d67f7b125e12bec3421ad0d1188236ca36da36ea50e21848365dc11e125c1bba55fc4229f0008be53fc55810bcf7005024b756795aaed0eaec629f6957ca0a9a41b35311b31b3280239a3a6e66e14d43b18b19b1aa7de1d58f217c6f4b9df82430bee8b5c16ba3bf2c6e0381879fba38fe9fc1f9a8bb5f9cfd29c9b37a7b962433f2d766cdcfd1b12af5f5f96e81fa4bf4b7e9671d947173f5efda7da79400465666b81ef0f7e93f400e8116367bc03e8383191bf5c8b1b26e7bdf8a5c2f7e28bce7d626280beb9cc8b1a5ce2a0455d82bb1382070549b9cf7e3efcfdfaa5c60e59a2426437a6d2c5f1c388f03cb1e73eb0e148001c352b8f7c828f04a081020c0414408703d0dcc35c92df0cb5a053d71bd0de9a20a3a02184a8a9f43e03cf0840699a2a054526980d3304067816f6f4d15c2894df66aa8951fc9b824e6888700ddd090a7abbdda2de001b6be1f50844cffe1f4f83ce26cedd5f27aa0e00ffe3f89ed78d7d7a9c29d37628c8a2c394120084810bfa6a1c85109244a49a888a84a842888280bc82102ef29177680d2052decd1199dde4ddce61cc8dda0419c5532f2542bc0b9e7370840081cf3709f3ddf99fe7154420738673f160e148110674e2302ce3f) (wwE 0x9a8041a1d081966f0f782195c5da58ff2be6f9044a3f66aa3fbd4743bec50fd60d5f78c1a3220c9a3020ca85324c8a3a6750007b0f2f5da3baa087018114d06c1bd30c3b37b7bc10c9e1fb3fd5f179d000d3db2593f7d410cb6fd421dc1046870390de18645053eaf8a7428269b0d920d8a76bfcaa0007439543d1fb6499df2f9fd5040cfc43f7bd73ce0fabdb462e0830185b5b1c3638907041e406432e91074a4dc19f433e033cf2e841f2a7647304307ca9db1632898c8307fb1c483ae5d471e5fa76873048d4448279c698a80a54c8cac828880af020b3befc8e47a2c288c2bc17eb9a3879b7c7939b9fdfc2fe2fc17db8b8b6e1a41a59ac17d698aa8888979f9ff15c39d83afb6d17d1a51a73888410d120cc1bd30e8c4f85f7d9a701f7be07f747bf97e17df1e2f72034b6b0be86c722b448921f7eff91c73171d7ded2fa694d39c8838cd120be1bd309e56255e82be6c113450afc720a14d170207943e0a1f96dade563049c952b239aa2f28525ac2ca1154c9858c2cbd6432546d2a2be91a88d4cc9524a8f254bac8d384486289119181b987c31f97bf025064ea4c24cafc81c187a3bfa3f81f8fd82ec2abb4d87849fa3c60de251fc99b19e1f4c638e2062063f60ac1030a9c2af0ab38e4ebc58511487461d961d3833e69c28f7223bb22f4d7967e3a7c387a32d5ab12ea7d09e0a87802065cb9f8f5ae5cec1884888550de9855d583f4fb14e97893ee239a0c3b2a49617c5e2cec138b1573c3c9397e451f23fbe696cc811afab565e5e3f4f1441886a98620de30e2ff08fafd03e05ee9e05e4806df22b1f91f08f7c78ad6604fb4b847a13cf6c2f7ebf250fe3988c05efad5244014fa4fe762103344a3586f495e02ac422ca1f72058303aa402fe018f022ae0ac110020031042ae02b17062020d0e26d18e20f1608a402e60143fc1b43922002ae50c42320068b03458b0ab850c4638871c45e2c3122e7ba2c5f1c00311e07963ce7d61c31000347253073df20ac11410c020a204361d86e31))))) jOh)))))) (d 100 (uPU 0x329b34f49a69fcc7cd134e0389083fa32593fa1f80ca909bf993e03e1f4ba4b8581f581d52bf99f9083f8f0a33d0933e27c93e33) (uUJ 0x1346f63d3b1a66270c4f1d8e0b04231cd1a59734be0e5108db313b88310ff1ae302717c4e29616b313be4231cc794332d1a7888626e233))))))) (wwE 0x1fd1e093b044c8650718fcc9fc927e0dfc0dfd127d0380c3d1dcc02cdcc0fcc61f18446fe5481487f2e52e86231e2c23c6571bf9f8c3e3d85148a044b88ac4ad45447197de82a645cf2f9c133c1eb3d2f8e2a000fd1f83b23f3cff43a3984222a821950e63f327f249f0a13df86fc893e80e187239cc01667301f9e1c8e520290fe725394290d4d9423fdf8ff0e87638e1cca44524568ab54ac23641e63f64fe927ce387efc6fd127e038c3919cc02c3ce607e1f8713309df9290290fa5d25c4c8e51e4c296e4fbf1fc3a39844ca49680c26e189253c3986f8fd93fa49f27bf1bf449f80e30e47bf07f5bf1bf03f0f347936890789b5d35d40d40c4c0808e11e5a25a257bf1fc3a3b44bcd610a4322e4223890e2a643913dd1f4d1c991f847f1a3c14df02b67c47d21b9792e4647ec711c7f8ae26baac46feae5e47e8ef815b8657e3e3aae47a62588b98234cfeca630d17b497d292e4f1b8c6e8a4bc09c663239961438496a65827e4a19cc6378dc85a01687d7ba5ee26534ad73bc6e3f98d2f318785a41684c1d90762e074872c94f1021b8d17b497d292e4f1b8c6e8a4bc09c6632399601d8496a65827e4a19cc6378dc85a01687d7ba5ee26534ad73bc6e3f98d2f318785a41684c1d90762e074872c94f1021b98176597a4b2c9ddb176d12cb811874211f8fddb110d39b176c11f240492fb26328ddb2b5569558995e2cac8ca33bb63ee8423f431943288d8ca03283c3690da2e0d8872c9509181bb20427703d303264de137c6070402ce1f0c07d79a09381e859c9ac24decd1347ef2bc2700400206ac2b0ac9bcf8b387c303f5827351c699fc427703d303264de137c6070402ce4f0007d79a09381e859c9ac24decd1347ef2bc2700400206ac2b0ac9bcf8b393c003f5827351c699fd900618fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4cc266971bf29743527204b1392612612bdf8fe1d1cc266892890f1a92211967718fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4cc266971bf29743525709c1392612612bdf8fe1d1cc266892890f1a92211967726dfbbf04e2112f9004f0a87e532a1c941300769088a4130c06071dc4233c2a9b0831317120371532ec11321941c269b27f493e9efc6fd127e038c3a3398058f3981f8fc393019df9290291f4ba4b93529a590192b2bdf9fc3932d33018bb8f292293b1a9ff8d3185ce0143b7e1cfafd49fa7bf8dfc98e3d7263803c61e8e2b295a8ac0fe3fd71f39931500a8687543a9ccfaa66a777bfa31c98eb0f26adaf9ccfae3c5442a3b0c512212003766537a77709ae2f628e130a855495187e20a67eaa93c6b9fc268bd372b87137a876fc3993fd24fd3dfc6fe893f80f1879f63c45652b51581fc7e1e3e73262a0150d0ea875399f54cd4eef7f3f879356d7ce670f1e2a2151d86a890f0f01b943b7e1cc9fe927e9efe37f449fc078c3d1c5652b51581fc7e1e8c5402a1a1d50ea735399354cd4eef7f3f879356d7b1e70f1e2a2151d86a890e8e81b9db76fb7a5f6c9e9b1a6d17db8178e7a47a6c0470f8d69b05fc9f13cf44c2d1d3656e3d38f1316a4b590b483693e9b1fe7a8e1685d11b0b402d1b872c94e8f81b94120084810bfd46c9fa49e9ef8df449f018c347be0fd6f8df03e3cd1d38c20e23c7b5a6b502a051c618c57be7f0c98f338c5e6a0d538bf33873d4d2673f3c9f3841c10747cd030aa0fc8e54cbf23e2d06ab10728010190772ca59862ea82c9e41cfea83f47d53404810680d238c65795fcc0fc903e0c5c0c5d103d0304a8378290fdac7088dc004a55862e588188c492e10a11b34ee3173f9506f05243ca9b113122b02b33308dd2fb20d764f4932637837c49c0133c1f79e2387cc4c846f5a1a3f25213404089212158de7e6781e32f209b51c531fd5060a13f9f31cf43e0fae7d2e44f2e4b675a247fc38f2b9f3fc8fe24dfd83695c441c2d5f9a7dbaba51f4c8fe11fe28fc0714707f567f43f03f5a22779488956aad64d2e31252e7ed62f248bf591fdf7603f8f13b3bc95aa5aa5a9fb59b1da4fa2ff92edd0fa3fb4ca2e145e1fdc0605661fab3f43e07d14fd3bc4a64a2f0b5d34b4963ed45a8fbc378aca2ef8983f1edccef0945e28bc5177c5ae9da90c4122220437124fce7ed69d28f9323f847f8a3f01c51c1fcacfe87e07ead8273546d5492ad626971f52971321a7189a99a9591fcfc881fd0e6a492892576b1b1d08769b47a51a647847c51c07c0a338e33873e6bc9906984a11e84ab8831935647c7e0519199bf20d3105092121c160371532c8763d1342e706e7fc2617d24f1f43f7c6fa24f48bc031864e7e263e1e6fe3e4416119c87e48f939892584b13e8fef8fef89ab17c882c042e9ba78d123d4ff78d9cee0b9afc2fd6e2b8ee83a7e8f9d8238f24ffcd3e3d23fecb8fd7e7e858b97f91b0554f89f1f8dcffc230be493c281ef86f9127a030c3279fa0f9d39bce4e7008bcb222a0f1b280ff7c7fbe8ac5f631a71374f8b513b14fd5fef59d40f8ad0f317862f903f0344ac01c5f47dae70a8de006990365f1bcd87edc1eed788de6c6d5a3e62f3f8e00717d4364162a3b348e51b9b9f98fb0be9279680cd6f8df449f0184f2e63e7e5cd0f87998def95b28af25a26545544ccc9f7c7dacb9a59ba78b71781aa3327e493e6f86f9127a030c327baa1d1e1a2b14b93d2c37c52c8684d4540558558afbe3fc341e33ab25c68c5889c94fe63f9919c927f37f0dfc893f407861e4f75d0eb3bf11b12f2882564bc3a514bc86b112c49716c458b2befe3fc891ed8984a212904a4f1acc7387dd8ca4d33fa5cf7c9ee7c3e47b400b8b19e17160bc0e2b1ab7d9e72098b99e8427fc7f91621ea234f8950b8a67f3e39b3f92f9cff87fc8be681413715732bc0ce2ae157815c46630d6ffb37cda01a313e337d08c4fff8fec22ae43c344a68f3788d7078d3f28fb007481e4e5e25e881f01c0bc1fc23c6dee21e42e5ee07e48e640372f2b4b822944898dc9bcee5e3e3607f08f4390106a7862494f0e01b9bcfd015dcdaf4cf6c9f0f8e1f467b703400370d1e23907fd9cfba234728d6660de36f943a3cbe5098df937f1307c27e1f1f06f0d1e23913c1bd0379f87b094e1001b925f))))) (wwE 0xfa7f089906003429d82c65384c9fa49e4f7c6fa24f80c6191ef8050fdf0e41f86266077cad2d25a522468281813017207081d813be3f8626ac666096a46048cf5baa364fd24f27be37d127c0630c8f7c3aadf1be0e83cd1c9b41df2b4b4968689192c2d05a05c8c119113be3f86263c66d0963444485a09500de1b870c99ff5f7d64d33c4cfbd680670eaf0e8bc1869d33d4c84c9f25a2588c11f13e908c145f5e4bc92f525d4cf8d7a3f16ce31d34ca8b13e231f149742d248847c0ddca7e45e922d3207840f89170317f022d7d888cb63707e9c81ec08813f08a10471be511c638baedc5dba5db481f1860116c33bcc8ee9c0a81665db476b3cf264fa49d6eb78de893c043b2947e694a9307bb4782a08004b15a621004015ef1f7652a4cfe583c4fb1e81116d0d5d8d0c0eafdd81c31d93d24c9ee37449c02c07d938230af7268347d2492103cc0f340c26180c827727c14cd4695a20c00914eafe3da1f4a1c9917845f143c064dc538fba9df4ac06c9c8bd4508a3e9692d1b07ab13e98d32d248bd19b8a7534548a571a15834919ab759d93e9275bade37a24f015847f59c29a97b72782a0a4a460180c9def27c284bfa50f0a392971303731d93d24c5c6f8938026781f79e2383e6479290203d01022484822271bc7e6789b092931812437303b039e9698bd22c9de2f445c013c383eb9b10e4323bc960b1f492426191c9caf0af6b37919e1c4b23968b33ac8a757a2698058ec640c764f4932637837c49c0133c1f79e2387cc4c846f5a1a3f2521340408921201938de7e6787e4136a38a43f8c764f4932637837c49c0130f0c1f79e2387cc4c846f5a1a3f2521340408921201938de7e61e187e4136a38ad53b200cc7e64fe493f37e1bf224fa03861c9eeb43a9e1d1d6444f4f4b86fc52e43511688945d62cc2befc7f8747bad03c01e20f13c6a63353f8fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4dd6889e9d2e37e52e86a42402404a5d65d657bf1fc3a3bad2c6a1e18925343306e447773d37313ef1de8dce062de2683e41e90ac6e52c9f083bcc204c6c0d837098109fbc46de26936168262e2b86eecc5900661664fc92796f2df0df224f4061864f7543a3c347c194183808d20d0380aa95f7c7f86808672df8340344344f1a317297b4403721d3214f57c8f946430289a0be476a57d1792a3348f201f4c80551f552aa57f23f3417d0fe96c51a3d90cf9bd8fa7638b989f1d8f05c108e39c46972e74bf0734423a3f1d71c4201f6816802d1b0830815989e3e4238e709d61161a926323406e44cd9a7d269c5c7cf89a783c090e7f88e5cffa7f066848747097e097c9007e80d001a1b20640563e78f890e7f84fe1161a826323386e48235))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r72,r73⟩,⟨r74,r75⟩⟩,⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨r81,r82⟩,⟨r83,r84⟩⟩,⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩⟩⟩,⟨⟨⟨⟨r90,r91⟩,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨r96,⟨r97,r98⟩⟩⟩⟩,⟨⟨⟨r99,r100⟩,⟨r101,r102⟩⟩,⟨⟨r103,r104⟩,⟨r105,⟨r106,r107⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r108,r109⟩,⟨r110,r111⟩⟩,⟨⟨r112,r113⟩,⟨r114,⟨r115,r116⟩⟩⟩⟩,⟨⟨⟨r117,r118⟩,⟨r119,r120⟩⟩,⟨⟨r121,r122⟩,⟨r123,⟨r124,r125⟩⟩⟩⟩⟩,⟨⟨⟨⟨r126,r127⟩,⟨r128,r129⟩⟩,⟨⟨r130,r131⟩,⟨r132,⟨r133,r134⟩⟩⟩⟩,⟨⟨⟨r135,r136⟩,⟨r137,r138⟩⟩,⟨⟨r139,r140⟩,⟨r141,⟨r142,r143⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wq8:=tree85 d (rL8 [ju3,FQk,FaL,jss,jwP,FJX,FfU,jUs,Vqf,Vbe,FFS,FbT,xSb,FfH,jZV,FYU,jZz,Fu1,xRi,Fjc,VCq,FrW,Vyf,xXJ,Fpt,qJE,qKS] ju3).get (rL8 [(uI),(uO),(uEC),(uNj),(s 4 15 21),((fun t=>jU (t%268435456) (t >>> 28))),(uQA),(s 7 8 5),(uNu),(uSX),(uHs),(uUC),(uMv),(uLw),(uPM),(uYi),(uH5),(uLV),(uBf),(uT7),(s 4 15 33),(uMP),(uF0),(uFf),(uLS),(uJn),(uGq),(uIh),(s 4 9 30),(ual),(uTA),(uQj),(uYp),(uFZ),(uAO),(s 4 10 31),(uFL),(uPg),(uI8),(uN5),(uPV),(uII),(uUB),(uU),(uTt),(uAb),(uaB),(uNK),(uY7),(uW4),(uVt),(uON),(uVu),(uRU),(uJH),(uLW),(uAM),(uW2),(uCN),(uJF),(uQt),(uWN),(uZ1),(uBI),(uGR),(uIK),(uRl),(uW9),(uQM),(uUP),(uVx),(uQX),(uA0),(uXv),(uPK),(uKK),(uIb),(uNh),(uKJ),(uWl),(uDp),(uJK),(uDD),(uOi),(uCq),(uUu),(uJY),(uIc),(uKq),(uE0),(uVS),(uI5),(uXY),(uT9),(uLU),(uJL)] (uI)).get (uI) 8 5 7
theorem uCnJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55:ℤ}
 (r0:weu x31 x11)
 (r1:wdV x31 x11)
 (r2:0<=x37)
 (r3:wpb x37 x31 x51)
 (r4:wk6 x37 x31 x51)
 (r5:wiO x42 x51 x11 x9)
 (r6:bZx x42 x51 x11 x9)
 (r7:weu x42 x25)
 (r8:wdV x42 x25)
 (r9:zfW x44 x31)
 (r10:wvy x44 x31 x9 x28)
 (r11:zbD x44 x31 x9 x28)
 (r12:wdH x45 x44)
 (r13:wqK x45 x9 x44)
 (r14:wpJ x26 x32)
 (r15:wqA x26 x32)
 (r16:wpJ x27 x33)
 (r17:wqA x27 x33)
 (r18:0<=x34)
 (r19:zJ3 x34 x51 x11 x9)
 (r20:zuX x34 x51 x11 x9)
 (r21:weu x34 x12)
 (r22:wdV x34 x12)
 (r23:wiO x35 x51 x11 x28)
 (r24:bZx x35 x51 x11 x28)
 (r25:weu x35 x13)
 (r26:wdV x35 x13)
 (r27:wdf x36 x26)
 (r28:wdf x36 x27)
 (r29:wfS x36 x26 x27)
 (r30:we7 x9 x14)
 (r31:web x9 x14)
 (r32:wwy x3 x4 x15)
 (r33:we7 x6 x16)
 (r34:web x6 x16)
 (r35:web x7 x17)
 (r36:whw x26 x54 x18)
 (r37:we7 x27 x19)
 (r38:zqa x27 x20)
 (r39:qna x27 x55 x21)
 (r40:0<=3+x49+x4+x55+4*x22)
 (r41:qik x38 x21 x55)
 (r42:qik x38 x22 x55)
 (r43:0<=x39)
 (r44:zti x39 x47)
 (r45:0<=3+(-1)*x47+x4+x55+4*x23)
 (r46:0<=4+x9+(-2)*x24)
 (r47:xLM x9 x24)
 (r48:wdf x40 x24)
 (r49:wyB x40 x11)
 (r50:xD3 x40 x24 x11)
 (r51:zMj x41 x9 x40)
 (r52:qS9 x41 x9 x40)
 (r53:wdf x43 x41)
 (r54:whw x43 x46 x54)
 (r55:qeX x43 x41 x46 x54)
 (r56:0<=x9)
 (r57:0<=x28)
 (r58:wnY x9 x28 x46 x53)
 (r59:wik x9 x28 x46 x53)
 (r60:weQ x51 x46 x26)
 (r61:wed x51 x46 x26)
 (r62:0<=x31)
 (r63:wdV x31 x51)
 (r64:wgw x11 x29)
 (r65:wdf x30 x37)
 (r66:0<=x53)
 (r67:wgY x53)
 (r68:0<=x0)
 (r69:0<=1+(-1)*x0)
 (r70:0<=x55)
 (r71:who x46 x10 x0)
 (r72:wiS x46 x10 x0)
 (r73:wed x2 x10 x27)
 (r74:ww0 x51 x31 x11 x9 x3)
 (r75:whN x46 x26 x9 x3 x25 x2)
 (r76:wdf x48 x45)
 (r77:wiF x48 x4)
 (r78:0<=x26)
 (r79:0<=x27)
 (r80:wdH x53 x32)
 (r81:wdf x53 x32)
 (r82:wdH x0 x33)
 (r83:0<=x49)
 (r84:0<=x4+x29)
 (r85:whN x46 x26 x9 x3 x12 x2)
 (r86:0<=x54)
 (r87:qbX x6 x29 x9 x3)
 (r88:qvm x6 x29 x9 x3)
 (r89:wlJ x7 x46 x26 x30 x9 x3)
 (r90:wki x5 x46 x26 x4 x9 x3)
 (r91:wj1 x8 x46 x26 x54 x9 x3)
 (r92:zbh x8 x46 x26 x54 x9 x3)
 (r93:wh8 x6 x7)
 (r94:wfS x7 x5 x8)
 (r95:wh8 x27 x55)
 (r96:zB4 x26 x3 x13 x1)
 (r97:zlb x10 x36 x1)
 (r98:qee x29 x30 x49 x10 x46 x14 x1)
 (r99:wwy x3 x4 x15)
 (r100:zfY x3 x4 x15)
 (r101:qmf x26 x54 x8 x6 x16 x52)
 (r102:qmf x26 x54 x8 x6 x17 x52)
 (r103:wgw x18 x52)
 (r104:0<=4*x29+(-1)*x30+(-5)*x49+x10+2*x46+2*x14+x1+(-1)*x3+2*x52+4*x54)
 (r105:0<=21*x29+(-4)*x30+(-24)*x49+11*x10+8*x14+8*x54+3*x1+(-2)*x3+4*x52)
 (r106:0<=74*x29+(-8)*x30+(-92)*x49+38*x10+6*x46+48*x14+50*x54+(-3)*x3+25*x52)
 (r107:0<=38*x29+(-6)*x30+(-44)*x49+22*x10+(-4)*x46+20*x14+8*x54+6*x1+(-1)*x3+4*x52)
 (r108:zsc x26 x55 x1 x10 x27 x54)
 (r109:zsc x27 x54 x1 x10 x26 x55)
 (r110:we7 x27 x19)
 (r111:wdV x27 x19)
 (r112:zAf x20 x50)
 (r113:wdH x50 x38)
 (r114:wdf x49 x39)
 (r115:zLx x47 x55 x3 x27 x4)
 (r116:qik x50 x23 x55)
 (r117:0<=x10+2*x55)
 (r118:xFE x31 x10 x27 x54 x9 x43)
 (r119:0<=-1+(-1)*x29+2*x49+(-1)*x46+(-2)*x14+(-2)*x54+(-1)*x52+(-1)*x50)
 (r120:zvb x26 x54 x18)
 (r121:bZV x20)
 (r122:bZV x14)
 (r123:wmN x12)
 (r124:wmN x13)
 (r125:(0<=1+x14+(-1)*x24\/0<=-2+(-1)*x14+x24))
 (r126:(0<=1+x31+(-1)*x11+(-1)*x46+(-1)*x26+x10+(-1)*x27\/0<=-2+(-1)*x31+x11+x46+x26+(-1)*x10+x27))
 (r127:zsL x19 x20)
 (r128:(0<=x26+(-1)*x54+(-1)*x18+(-2)*x55+x36+(-1)*x1+2*x20\/0<=-1+(-1)*x26+x54+x18+2*x55+(-1)*x36+x1+(-2)*x20))
 (r129:(0<=1+(-1)*x9+2*x14+(-1)*x19+2*x20+(-2)*x55\/0<=-2+x9+(-2)*x14+x19+(-2)*x20+2*x55))
 (r130:(0<=-2+(-1)*x55+(-3)*x21+x19+x20\/0<=1+x55+3*x21+(-1)*x19+(-1)*x20))
 (r131:(0<=-2+(-1)*x55+(-3)*x23+x19+x20\/0<=1+x55+3*x23+(-1)*x19+(-1)*x20))
 (r132:(0<=-3+(-3)*x22+x27+(-1)*x20\/0<=2+3*x22+(-1)*x27+x20))
 (r133:(0<=-1+(-1)*x27+(-1)*x26+x51+(-1)*x46+(-1)*x15+2*x19+(-1)*x20+(-1)*x55\/0<=x27+x26+(-1)*x51+x46+x15+(-2)*x19+x20+x55))
 (r134:(0<=x31+x9+(-2)*x14+(-1)*x6+x16+(-1)*x46+(-2)*x26+(-1)*x55\/0<=-1+(-1)*x31+(-1)*x9+2*x14+x6+(-1)*x16+x46+2*x26+x55))
 (r135:(0<=-2+3*x15+x6+(-1)*x16+(-1)*x29+(-1)*x55+(-1)*x20\/0<=1+(-3)*x15+(-1)*x6+x16+x29+x55+x20))
 (r136:(0<=-1+(-1)*x37+(-1)*x34+(-1)*x9+x12+x14+3*x26+(-1)*x54+x46+(-1)*x4+(-1)*x7+(-3)*x3+(-3)*x15+x19+3*x20+(-1)*x49\/0<=x37+x34+x9+(-1)*x12+(-1)*x14+(-3)*x26+x54+(-1)*x46+x4+x7+3*x3+3*x15+(-1)*x19+(-3)*x20+x49))
 (r137:(0<=-1+x13+x9+(-2)*x14+(-1)*x4+x15+x43+(-2)*x46+(-2)*x54+x28+(-1)*x51+(-1)*x26+(-1)*x29+(-2)*x27+x19+(-1)*x55+x31+(-1)*x20\/0<=(-1)*x13+(-1)*x9+2*x14+x4+(-1)*x15+(-1)*x43+2*x46+2*x54+(-1)*x28+x51+x26+x29+2*x27+(-1)*x19+x55+(-1)*x31+x20))
 (r138:(0<=2+(-1)*x26+(-2)*x54+(-1)*x46+(-1)*x51+(-1)*x29+(-2)*x4+2*x3+(-3)*x27+(-1)*x19+2*x20+(-1)*x55+x43+x31\/0<=-3+x26+2*x54+x46+x51+x29+2*x4+(-2)*x3+3*x27+x19+(-2)*x20+x55+(-1)*x43+(-1)*x31))
 (r139:(0<=3+x51+(-1)*x9+(-1)*x25+(-1)*x24+(-1)*x46+(-2)*x26+x10+(-1)*x4+2*x18+(-2)*x27+(-1)*x19+2*x20+(-1)*x49+x14+x43+x55\/0<=-4+(-1)*x51+x9+x25+x24+x46+2*x26+(-1)*x10+x4+(-2)*x18+2*x27+x19+(-2)*x20+x49+(-1)*x14+(-1)*x43+(-1)*x55))
 (r140:(0<=3+(-1)*x26+(-2)*x54+(-1)*x18+(-2)*x9+x51+(-1)*x46+(-5)*x4+(-1)*x6+(-3)*x3+(-1)*x7+(-1)*x15+(-2)*x27+(-1)*x19+x14+(-4)*x31+(-1)*x20\/0<=-4+x26+2*x54+x18+2*x9+(-1)*x51+x46+5*x4+x6+3*x3+x7+x15+2*x27+x19+(-1)*x14+4*x31+x20))
 (r141:(0<=2+x51+x11+(-1)*x9+(-1)*x25+(-2)*x3+x15+x26+(-1)*x24+(-1)*x29+x10+x20+(-1)*x31\/0<=-3+(-1)*x51+(-1)*x11+x9+x25+2*x3+(-1)*x15+(-1)*x26+x24+x29+(-1)*x10+(-1)*x20+x31))
 : False := by
 exact Gap74.uci (jYe x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55)
  (efBS (l (q (qu9~wf1))) (l (q (jV1~wgh))) zD1 (l (q (wfR~zib~wpx))) (l (o zTF (q (whr~zd3~wxo)))) (l (q (a (whZ~wxo~jVG) (v 9)))) (l (o xvN (q (wjH~wpx~jVJ~jVC)))) (l (q (a (a (k 1) whZ) wzA))) (l (q (wjH~zco))) (l (q (Vts~qSZ))) (l (q (woz~zib~jVC~jVu))) (l (o (q (FiU~qUZ)) (q (a (a (wpz~zd3) (v 9)) jVz)))) (l jVkT) (l (o (q (a wok (v 9))) jVkU)) (l (o zl9 (q qUS))) (l (o jgn zGM)) (l jVha) (l (o xIq zuZ)) zMw (l (q (a (qoN~wxo~jVG) (v 9)))) (l (o zRt (q (xVX~wpx~jVJ~jVC)))) (l (q (qoN~wgT))) (l (q (whp~wgF))) (l (q (wgN~wxo~jVG~jVu))) (l (o zNv (q (whJ~wpx~jVJ~jVz)))) (l (q (qTB~wir))) (l (q (whJ~whA))) (l (q (whF~jVV))) (l (q (whF~jVX))) (l (o (q (wgG~jVs)) (q (wgG~jVm)))) FuA jMg (l (q (zs6~zxj))) VvZ Xin (l jVid) (l (q (qEl~zoS~wkZ))) (l (q (jVX~wj6))) (l (q (xPa~zMn))) (l (q (xPa~wrr~zYK))) (l (q (a (a (a (a (k 3) wzm) (v 4)) wrr) zKW))) (l (q (wgH~zRM~qRw))) (l (q (wgH~zGC~qRw))) qyN (l (o xh9 (q (wjc~ws0)))) (l (q (a (a (a (a (k 3) ws0) (v 4)) wrr) qfs))) (l (q (FGL~woK))) (l (q (jOZ~wpd))) (l (q (wkY~jVf))) (l (q (a (a (k 2) wkY) jVG))) (l (o (q (wh6~jVp)) (q (wh9~wh6~jVJ)))) (l (q (Fb8~jVC~wkY))) (l (o xBn (q (a (a jMR (v 9)) wh6)))) (l (q (wpe~wia))) (l (q (FgI~wps~qO7))) (l (o (q (wlm~wnS)) (q (XhX~wtB~xbC)))) zpv zoO (l (q (a (a (a (v 9) jVu) juo) wyv))) (l (q (jVC~jVz~xgT~wnk))) (l (q (wpx~wtB~wuu))) (l (q (wxo~wps~wtZ))) zjZ (l (q (jV1~jUk))) (l (q (wf1~jVd))) (l (q (jVy~wfR))) XmZ (l (q (a (k 1) wyv))) wmc ws5 Fef (l (q (wps~wfP~jVj))) (l (q (a (wtB~wgg) (v 0)))) (l (q (qUs~wvm))) (l (o (q (Vn2~jVJ)) (q (Vn2~jVC~whD)))) (l (q (a (jV3s~jVv) (v 2)))) (l (q (woj~wlk))) (l (q (a (a (k 1) wkz) wtN))) zfM zfE (l (q (wnk~jV5))) (l (q (wyv~jV3))) (l (q (a (v 0) jV4))) XmH (l (q (a (v 4) jVd))) (l (q (a (jV3s~jVI) (v 2)))) FhC (l (q (wmT~wkI~jVw~jV6~wmg))) (l (q (a (a (a (a (k 4) wkC) jVd) wgb) wmY))) (l (q (wi5~wtB~wuu~jVa~jV6~wmg))) (l (q (a (a (a (a (a (v 5) wtB) wuu) jVY) (v 9)) wj3))) (l (q (a (a (a (a (a (v 8) wtB) jVs) zMK) (v 9)) (v 3)))) (l (q (jVA~wps~jVV~zoS~jVC~jVP))) qsB qpe (l (o zrk (q wvV))) (l (q (a (a (a jVs (v 3)) jVL) (v 1)))) (l (q (a (jVD~qeE) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jVd) xAT) (m (-2) wzm)) zNB) FCx) wiA) wng))) (l (q (zs6~zxj))) (l (q (zBT~zu6))) (l (q (a (a (a (a VFU (v 8)) (v 6)) wjk) wvJ))) (l (q (a (a (a (a VFU (v 8)) (v 6)) wjq) wvJ))) (l (q (wjS~wvJ))) (l (q (a (a (a (a (a (a (a (a (qAV~jVy) (m (-5) wzm)) jVB) xgT) wiA) (v 1)) jVP) xsi) Voa))) (l (q (a (a (a (a (a (a (a (a (m 21 jVd) xAT) (m (-24) wzm)) zNB) qGQ) (m 8 zoS)) wng) whD) (m 4 wvJ)))) (l (q (a (a (a (a (a (a (a (a (m 74 jVd) (m (-8) jVa)) (m (-92) wzm)) (m 38 jVB)) (m 6 wps)) (m 48 jVK)) (m 50 zoS)) zkd) (m 25 wvJ)))) (l (q (a (a (a (a (a (a (a (a (a (m 38 jVd) VQO) (m (-44) wzm)) (m 22 jVB)) FCx) (m 20 jVK)) (m 8 zoS)) zzg) jVP) (m 4 wvJ)))) (l (o (q (wtZ~qAN~jVe~jVB)) (q jVvR))) (l (o (q (wvm~qO7~jVe~jVB)) (q jVvS))) (l (q (jVX~wj6))) (l (q (jVm~wj7))) (l (q (zMt~wrv))) (l (q (wrv~wip))) (l (q (zpY~wgW))) (l (o (q (wrs~wvV~jVP)) (q (wrs~jVm~jVY)))) (l (q (wrv~zEm~qRw))) (l (q (jVB~qAN))) (l (o zpw (q (a (a (a (jTU~quT~qO7) (v 9)) jV1) wpe)))) (l (q (xMT~FYn~wtB~wiI~xbC~zoE~wzC))) (l (o (q (qpD~zMK~jVn)) (q (VFU~jVZ)))) qBM zl5 qwm xiV (l (o (q (xvR~jVp)) (q (XnW~jVf)))) (l (o (q (qu9~jVJ~wtB~jVs~jVB~jVm)) (q (wh9~jV1~jVG~wps~jVV~jVD~jVX)))) (l jVsE) (l (o (q (jVV~zMK~jVn~qRw~wgG~jVe~woT)) (q (a (a (zII~zoS~jVZ~qAN~whF) (v 1)) wlS)))) (l (o (q (zHO~wiA~jVi~woT~qRw)) (q (qyA~wiI~jVh~wlS~qAN)))) (l (o (q (wh9~wvV~qOS~jVh~jVS)) (q (a (a (a (a (k 1) wrr) qeb) jVi) jVl)))) (l (o (q (wh9~wvV~qe4~jVh~jVS)) (q (a (a (a (a (k 1) wrr) qFG) jVi) jVl)))) (l (o (q (wh7~qvD~jVX~jVl)) (q (a (a (a (k 2) qsj) jVm) jVS)))) (l (o (q (qfH~jVs~wpx~wtB~jVo~wj7~jVl~wvV)) (q (jVX~jVV~wxo~wps~jVM~wj6~jVS~wrr)))) (l (o (q (a (a (a (a (a (a (a jVt (v 9)) wiI) jVQ) jVc) wtB) wuu) wvV)) (q (a (a (a (a (a (qOA~jVC~wiA) (v 6)) jVr) wps) wtZ) wrr)))) (l (o (q (a (a (a (a (a (wh9~zJb) (v 6)) jVr) jVw) wvV) jVl)) (q (a (a (a (a (a (a (k 1) zAd) jVQ) jVc) jVd) wrr) jVS)))) (l (o (q (xVC~whp~jVC~jVI~jVK~xth~zMK~wps~jVY~jVF~zkd~zAd~jVh~xFA~zpY)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (wfR~wf0) (v 9)) jVN) jVq) qKo) zoS) wtB) (v 4)) (v 7)) zim) zJb) jVi) (m (-3) jVS)) wzm)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a zM5 (v 9)) wiI) jVY) jVM) wlm) juo) xbC) jVu) wxo) jVs) jVw) wxt) jVh) wvV) jVt) jVl)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (jVk~jVC~wiA) (v 4)) jVo) wpe) xgT) qO7) jVz) wpx) jVV) jVd) wvm) jVi) wrr) jV1) jVS)))) (l (o (q (jnU~xbC~wtB~wxo~jVw~wi6~wj3~qZO~jVi~woT~wvV~wlm~jVt)) (q (xAi~qO7~wps~wpx~jVd~wkl~whD~xNE~jVh~wlS~wrr~wpe~jV1)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) wpx) jVC) jV9) jVp) wtB) wuu) jVB) jVY) wkZ) wxt) jVi) woT) zpY) jVK) wlm) wrr)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (wmT~wxo) (v 9)) jVv) jVf) wps) wtZ) jVD) (v 4)) wjS) wvm) jVh) wlS) wzm) jVq) wpe) wvV)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (xII~xbC~jVn~wgb~wpx~wtB) (m (-5) (v 4))) jVQ) zkd) jVF) jVo) wxt) jVi) jVK) qSZ) jVl)) (q (a (a (a (a (a (a (a (a (a (Vdb~qO7~jVZ~jV6~wxo~wps~jik) (v 6)) zim) (v 7)) jVM) wvm) jVh) jVq) qUZ) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) wpx) jVG) jVC) jV9) whD) jVM) jVV) jVp) jVw) jVB) jVS) jV1)) (q (a (a (a (a (a (a (a (a (a (a (wh7~wxo~jVJ) (v 9)) jVv) wj3) jVo) jVs) jVf) jVd) jVD) jVl) jVt)))))
  (d 50 (d 55 (d 14 (wq8 0x7807844f2104180060796174e67a0682ca528288d649f861e1278fdf1be493cb81ac3273f0f1f0fa11f3706e6285099c538364d30f7cdd488d40549582c68dc9b93aa117c771c2127e0c3c127bdf0df124fa065864f3f31f3a11f9b81b8c50508ce14e22a0934c3ef99d589ea00a06c646e26e5f1746f438e49e09e1263c6f06f4932e0533c1f78e238f808de0c34344e4a426c0c192020331bd3f12c05a6e278ce441024fc187824f7be1be249f40cb0c9eea6748f4b0df14b21a18c0560fe4512fef99f1dae348248be49fc187c127defc37e249fa072c393dd667547a5c37e29721a8bf81fc1fd45197f7e67c7b5c6a8189352a2a85ef4730682c3f1fdf0f3f0fdf2bf1f71e26689c99fa4089cd197466e7e9fd3fc113204e1e0ae944a84e9922f42a4468817ce67916034167c0f0c6781e3a34bf3001887180967e6d3cc08b09c4f4a2e851f0f30f3c3dc8f47c65130051949cb265af3d9e4e8ca54109d21908ed88c88c4828e0283f29fe151e2b334038403804c29f34940033a8d05928dc6ff35fce0b2ecd1000400500e20b1ecd3d00f1295f403a04c4133f8c53d050414fb324005005f0c51a202002f1fc0fc3c67e07e3e8f4b94c44ec4020ba8c3e4f59fe7b4fcc824b07202150f02f3e078633c0f1d1a5f98001540726b3f369e6044810a437e40cc92230fbab107c004cd722af1bc843703092950a82f1214b0ba7902049f830f049e4adcef86f8927d032c33f3af2ea674df2656fbe54684d45411457f7d9f1ddfe57c6902d0685c570bd2800c4012813fc2380070092850084311d8e08763076c52ccff314b5037014ac7060c8e297606d04f09c2900c5e1e44713cf66b03b00f4adeb0b254fa61bc0438560fbc8485cd910101783000c0f0342e2aa9c0400e49) (d 15 (d 121 jss (d 122 jwP (d 44 (uYi 0x583c6438d143e97850c40987794eb61) (d 115 (d 93 (jU 12882584 0x893374e9ba5789f18f193749706a0406f8968f906c20dc6f2960084012fc12c12ff8c7c101be25a96e83f) (d 4 (jU 13963931 0x18fe49fe927eb7e77f1bf924fcb81eb0f2775c3ceb53d9dc1ea0f0b411ac5d682b41124092849024a0916fe3f87a9939eac6b13) (jU 12882589 0x31f927f493eb7cefc6fc927cb81d61c9dd61e7549b3b83a8381d11a93595091d11d13a83aa3a83aa1d2df8fe1d4e5e563513))) (d 13 (uQA 0x260f8e33c0f1d1a1f8721e20042742b0f7ca3b08d) (d 93 (wq8 0xb17645e91678be0be916b807bc70fdc0b31c8cf8beac2c9c9480cf8ced98bf1bc70781dbcacdcad389e43bb1283c675e9d64691f11f4eb2e0223c3c083fb8510e535f8da61335ad96c3758bc61f188d2291f3e47878103da434ca65e12625423285e53c7fd1fcba3fc3fd1fd18bebc7ce1e26344393f97071babab8ddc5ee1f7174b47f9f17d787cd0dc5c4eb22b11e8d917a4582fc2f82fa45ae01ef1c3f702cc7233e2fab0b27252033e323662fc6f1c1f876f2b2b5e2790e07) (d 11 (d 118 (uH5 0x4cc93d24c1be1bc1bd24d70299e1f78e23a99b1bd68693929069f696b31bdf99e0fd3b11d696af) (d 74 (uBf 0x51625792562f233e0cf925740217e5c1f9e0e10e825e1e300403b908542176eb79de1792e467cfc5f970e443c03013db1) (d 109 (d 16 (d 20 (jU 15045156 0x17ef231fa463c55ab518d4648c7c0ad01b20ac5b34e85c790b1f0ecf9a806a0bf510ecf0b5c2c1062efd49062418aad1eab42ad45596a33f6cdda1d0874799c720d93504d42f) (jU 13963810 0x10df2fbf4bef125447f847fa5f7c4fa02c93e38b4eff8f3fc7c9e7d1f08f9b1449e7d15e89bfb498601251e92849512488ff7f8b7693849c797df23e51f4e499)) (d 95 (d 20 (uT7 0xd2c93f493c615be37c927ae06b0cf927a7e3c7c79facd266e0dcac83f39a7c8cd097611ec2185182df3f865c2918f81f1f9a8dc9baf) (jU 11801122 0x79649fa49e30adf1be493d7035867c93d3f1e3e3cfd66933706e5641f9cd3e26684bb08f610c28c16f9fc32e548c7c0f8fcd46e4dd3879)) (d 108 (wq8 0x81d3f21cfa813f9ecb898870ca584ae2e56167ebcf8238a45b5200a096e7eb811d25618be1c20ef8804522c0c147a7b2ee79731f78f5f17df1e7fcfba77166d02130e2d593463cc18ff1fe3cbafbe7f39a3260cda141ee1cd83909130ba17b14bf61dda8c6c59847f1fd1e01ca93a4e15b3f7b708c060309a9b0d02f8d0a079f1eae3c30699e3f1d2f8be9f88ef9fc64cfe7f5a4d83151e7539daee3dc3a14beffbb70e3f53164f241c848905b0bd88fffa4da604b87168ed3db7938a700044ee05d052640952e7ecdbfa68082e5c32028cd1009017c2851f318b38b9c7af9bf87f3f06f2f5fabc53d3fe1b11a2814330f88d864343bf9ffcce5f1fbc1e63250a8be2a1fe7d57c37b6f5f37f0fe7e0de5ebf578fd3de0368040560f0994d36737f7f7ff3380c7e7e703b4060be0e534402c05ebf3e770785788f71e93c2fa9f13e53c5c5ea9e8e7f67334e07055d4d91d6d0f3e7ff4d8bccf32e0f0be299ef791d6383ec7a8e0ba5c2ed474bc7afa3410faa9ea8fe38fe3f8e5cbb65c5e99f63dd74e8a5e0c324462905e30804581918143d9c3890655b25860f32e4ba9664fa5bff2f2674f513f10f3137d492e61e6062f2eff478c1539c1c7c5df083949110ba17b13e1f27ec65c5c0e4fece5f0f95cae74babc5e4b64508a5633299bc064b54f69e13efc7ebf6e8a515bc1e2f40729aa21782f6beb83c97317cae173867f9fef9d1890516cf18b3c355df9f0bb047e8c08a6812250511a231282f36b0991a958d21b5cbb22685793f1ad2b91460c9b9b4498559abbe34c484f1027dc883268d19705012251502f89452302ebd567e515779424e186b8c71aa1132e0948ae9f57338f1c165fb3ee2ecdb4842f38f9c4e8a4e37d9e78a9279f6eda2301de405106040385c4a33322884812088d2284123c1e82549bd5c6e076b19182278bd928221cf3f9fc7f7ace218fe66790f2071f987c87d43c53cfa1f1f134fd5c4ebbeff5d87632fcef9b66b7afea187c310c5e1f3e87cf77dfe3b1ec5e12725483b05fbe5b86b1ae2c6541fb1beead6cc0c38d4444034966be6c35ae30c74c2d61d9bf05c9e5dfde254b9392a793d4e79f4f5b332624d8311422faee84bc8f9125e7be9e74cf714c59783109100a217bd7e8e3dafe7cd01ed3e003c5f8cd0cd578f67caf25e1c11940c0d77d401ecfe850fe9b934f3ec79785ed87f9c9d9fbf8dc27964bd360c4dc4f4beb47fcbdf71fe2cb7abf597cc59789e6793f6bc23858a7bb82c27caf85f3747b94d27e7a78b8d9c00005209e6ce7d9d59ac16abf91c5d3aef6680204f888394d110c217c514356327a4b878d40c93878927a6f86fa93ae1461af279ff1ef36c4a7b1b3c4c4cfc2e7a8147a87ac046fbef5b727e6c4db3b4e25a3218ef5ecfa803e204fe854321cd0d094702f64ef4cdc1b9d02b4e9a4e9171e409d6a2020a8139d5737f377f2cecfa4828be2497fe2e55b002cae82f07e8168462499d59f88608126241505f27f307cfd1c70c513ce8968794c6cafa8093b0f99d17c2ebf97c244352de2fce27c3d87f1cb1d71368fc33c4c0058e793b43e6eb9ccfa0417868578c21f4d97c6173ab67f7ad9e720013e9fac0120a2093639f64e15c5ee39fe70042764146488c490be0b2811322c8c4ca009783ba197812f0594280225ec81b82831b9033904ee8d86212f025e2e34986052c871aa4c800191320264b2f1f0f33bcc61844bc497d8f853bd143f1fce0e6e51b838c13d0fa000e2929fbbcd05c096061452a1605ee5ab15a5d) (wq8 0x10f87d3da210aaafeb58ebdbc76499f653d4711db476bcdd9f5794d31024fc5754c27b95abf79da3b6be593234f97029a129c244dd9307212251882f72414e0c00e130680202c0a0cc130ce1bc8a30200d3c0218c8e0384e038a83b0845900c20220b8462723e287e46a1cfe0640a8cd1654023500850311772fd1c7b5f6ebee680f69f001e2fc66866abc7b3ecbc382328181ae3eff49b4c0970e2c8ecdab6f2714e00089dc0ba0a4c812a5c7ed3e9a020b970c80a335402405ed58bd18469f4fe7e03205461d34fcfcf81ed7ab8f5f5f73407b4f800f17e3343359e7d9787046503443fede3e3fd3da67f221eebfc7fa7f11ef9fe393f7f7e5d1d3b4ff1ef3e5f0d5f1f2eff7cfe99fd7f0f27f0e9e8f783a8554ea020a48946b0bc507b0d9d5de4e79e82f075e4eb8830282a2f4335a08126281705e7c2c1cb961e8d767ba7a958b84ca9c5a8b1e585cb14bc5003e56668a0a125341f85ee5e8fcbf2604b87164766d5b7938a700044ee05d04404c8124571fb4fa68082e5c32028cd5009017c15a2f)))) (d 16 (d 6 (jU 13963940 0x1f3e5c7e971e37a02b245f845fa5c7c2ba04d7a64e9f8793e5e8b845c5fe2a117f9267e267c2f85ea125f12f8b7a1ede86f51bc88bf3fe9a7a3be64e51728b87afe17f1b) (jU 15045285 0xaef902fd205e0090a8ce1f187c902faa3a036aad939bf0f1be5e61c18717fc49517fce6f59bc02417f2a4121048404878090025004587c7eada7969f19b930e4c387aff0bfc4cbf9)) (d 124 (wq8 0xc0d1168a021f4fe8c3f2caf09f28f67354c8722be905cf417882f482f23cb905e3ef827fbdf44f6ec336b052b4b32b02b03350a55351352e82f6d2e3763c4e454ef26de5647251c51d9a728f7f173d78bd2e53e5e3362b8dad13b9f5e1378f2ba569259af7f8f2ae0a41eecda2427ef65f1792956a4c7905231c528f9b2f4d4de26f66c3b9f9b3ffed2f262ea9530958cba30a52c25b5954898d148f290525d37bf063c2c6417630c67d84ac6cf208520913104179bf93fd667fa4869c3f8f3069d2e2b3cc4dc31374b8ad3be07fa80ed1139be8f0ab9f8f1df037e8869ecdd3f4020869dcdd1e9845e9fca6114c227fa3cff41fe9731377fde4786f8550779ba2e35f87b091214817b15f0a17f6bab8fdae11f4d995bdce339661875475d9a5e4e475ef9be7f87653763a6146155e3f94dd7be3edfa3aae3eb8ae5f39f49eb8e23a7e1f8f4dd8e1855856efa86424e48b08a0be1eaaebbdac70de988c0d87b48e11d118ef456b88e21a77742e7a4d43a5b90e8de7f0fe8b6a1d7499f5f86f31cf638c75c8efaaeb1b83785a0b4f43a371fcbf9b49c1b424048b08d0bc7fbb8908b9b50bdf67622489e09e6760fe4c0a94a87e4ef65cfe4fe4f0847ea862864acb085c9e3f2487e09602c2243e242245c9e7e4aad161167f0847e2866866c9e88a42d248a4900bdcbd39e7f40be2fff92c5e54312abe0aaf92c5e8457a07c87f7a7bfe67fa00e380a3820e0a602686288d72860a180e2039e6e7839e4739155fc7380fef9fc043a717045c16a6c29b30e51aa42502f850897a693be390be991d3339ab362cd923a62d8749dfc0855974e87c790f27eb491f3761a9dc2771334f11f39dedad860b539e88c2231e88c911366cfd971f2745b92e90bc485ef91f376189dc67727242e872c91395217830a72ae9d7e347aedd39ea9c53a6fa3adfd5db8b1a7c3e6575c6793d1a6404990c8f70a9db838a74e92f188cfdc58c3e5f1f48a49cc420c4894710be1033093a6ef979fdc9c61171ff4f70f7234f1aedfadebc6b69e0f13ae78e75ce6d563eb158f0c9eec64d7f0af4fd2ed86cfbc6b61e2f0f64324cd212624503d85efe2302fe3be3df933c726d65e32fdfdbf94e7b42c0b120d76761164959b06c144d1044c81cbddceb708d1177ec8b12cd10a417519537730a17e2e8fd1d3f2681c1f4a3c51e2d8a70bfd60e5d03cb40eef9774a41485f88317e77c9d73cee35c3e7c4f87cf80f4a3e5b2b690c3d1c518ba9f14f9fdf2ee148a913d390a412a92382f0441050f23f17d26bcd9f1e2c18f2fcbfa5f956b23063c38f2ad3cf984fc787f87fab2751760c1f060ab5819327720c4254e2e85ef68d3faaa5e6794788f5143545153ac6ec682620a80b09fa1aca9c9dc428a7241004a74400bdcfbcdeaef8e384e7b8abcfe1f8ee4cfbba7e9db4dce0d73a7219100414e3a7ad318754b41a5e179de0f75fb2fc0e6f83ea18067fa72181024149d49c34e0418d1610217b117f5d1fda7d7be4ceb93c23f51788bd3aeccf10bae75e8efcebacfd5e940500bf8ec17f59fcf25e5e4f78de3f784e917a73de564c8baebc2f3ecfd5e141509cb90a392282202fcf95cf9f18bf92e3cd72245f822fc971ebd3204cbd3219d93f327dad8222c4fd03f44ed2b60c51520948a222899c8bfccf87a69fb6026113f44fd661018431f52fd1500401022419e03d278235) (wq8 0x7b3e97c680446a2cd885557f7cbaf16163d39c6548bab3bd6479c27494bb1de369889a2728085a186ec3b982431f83bb7695d8b0a4cad5cf204d4c858b3f695095b7224be080352c1985efe8043a140c1d0bccf03c25f83a23e0ef599a5e12f39845e874ccff39fe7a3e231cd200804cf08f9cd5dbf979de17aa5efcbfcff97bebe6500c06b82e8588498d130ec1789cf386704e9fc12f876459c272ce67bc1ef39c0abafe99ca1a59f9e59d147888110b702ce4a3d70689cd382753defe7b7f6728e910a232604d1388ecbf8e6e0e0ebe1625e2c1c9ccbc17970b22f8e4665e1fd3ec89e1010f85893abda39b83a979ffa7c9d109198785a8b2bb97f63c1f85037086ec1413c9782f362efac8bfba1a757e80865d4796959569d35350552f7f69c9a5acebdca48390d118be17e7cfdbef60ff4311a0c0de968341a7cde067230d843c95e1008330d895c57d1e6c718b3ccdc9fdbcae88242f8b0b7b0d455545222e616a95f17d612e01241303184558bc78bd54295324c5c17608526643147050d7cfd54f9985d174e4484009508ca17b99249f8c01181f03da8938605bc378927293ca31025859191f31e67cbc21b0362f80f8f80968ef9581b0060bbd1bbac2801dfc11b136be35acefe8440214d824fe72478795270154df0df327093f901e80d30cfc53d1f8f0fa49f848fb0a4d021027e2091ee155956d30a8f0a80aa0526f9f618f938453bc2a40940af0c492232082f1d0fe9b934f3ec79785ed87f5c393b3f5f3a7964bd360c4dc4f4beb47fcbdf71fe2cbfadf597cc59789e67c321c68684859ba277a6dc371008124e9a4e99e3c8275a88082a09ceab9bfb730b2cecfa4828be0c434402805edf2f1f1cce3e990e463e190c46b3a693464c0dcd1e3c386ea66b6d93140a5594db69d5c386a33edda747676e148a5e0e025463285f24895eed6971cd8b1a14595565cefca8fc871a19aa44b33548132206b460a24a55aa1c1466a8c4b0bcbeafabd71eb216937418962bb364db06179f8385d051ac598bc78bd6e16cf24ce03871c2d5e49f478e7c4c131e2684b367e3e7bcc709c272f42004aa0790be088b603089ef261ba01257dca07ffc13a497440ee5c25c481d4b90194f9903d727672737c529e17017225389743530c2e97540c00c80c00d65cfe7d0c3fba53a2e12e240f481e0d4e0f2ab8ce03d05ab9097a425b0b9d0c686484bac7406ab1cface4df1e378f0f54684cd006813a407a6341e19a0653c443377a19fb1d3866833371a0b9c9a04d0369604b0786a891211417882e2a0100934f01ca78f1c382c9bc7abdf54ada504e209df555b680956d9fcd3a4f8f13c7b82e4f7a6820410a09c705a9ef3de3478a8bcbc6ed04efdb64dad26f1a78cda7bc8fda8214117862891191617bd143f1fd65cb5623d)))))) (uW4 0xc7927d24e3c6f837d24e5c1539e47df1ca3d463637d6c36272a94343ed114a8201408050086f9f9cf29623d6cee5b27)))))))) ju3)) (d 121 jss (d 122 jwP (d 4 (wq8 0x17458730682d8e24f249bdc37124e80418d83f5c2c22c836dc4d035122480010ccd1004e01cbfb8fc31b14e689ac881a62ab8eecf72af4ab2689f09f4ab2e05f3c1f78e23af958dc0404c4d84d0e2f7272700132b27cffcf14e060377170f155bfc724f4932686f06f4932e0533c1f78e23a98d8deb4344e4a4082f12424112f1bcfccf14da5a371110f1488f63c49f249def0de249e814c23f661848c93f789b036894929091180300ca112fef27e1539b2389413db731e49f4938fde37924e5c089e11fd630a6a569c6d28de5281252920080424491267bc9f0bba513139af63c49f249e6f124f40a611fb30c24651e94929091180300ca2d2fef27e1778940a39a9411c2f2c39834ec0b61572fd2f2d2f8be97a373e3ee3c4cc3937368104ed5811732244d95af9f73e851d0a0d9830f129a70b3f1fdf0a8fc3f7cafc7dc7899a27267e9024b2085e7e9fd4c891786acffe3fbe2d1f87ef95f8fb8f13344e4cfd2049ee5e7e9fd4c8917866cbd307f1f19f81f8fabcee0f21889d0fc4804ff9fcf8d10f26839114906e1799ba19) (d 44 (d 93 xXJ (uW2 0x121927d24e4c6fa49cb828322ecfe205dcc20cee55280090512d100806637cf8645d8fb19c813)) (wq8 0x783805e0e60d0594a5174285c7c3cc3cf0f723d1f18d8028ca91b2e19edd2346513084e90c667341f449f861e1279e37e0dfa49eb83430f3bf1e7d631bcfb70dcf11bc883c20e9ed2536bb12c4311ec498237f9888cedc372f8c372dd7859c9108e4178c7927c30e1271fbc6f249cb815849cf878f456c9823bc9b06c9c4952513a44c2a0882358d61587f7b982050c364d978bf2fa5439574a8c93f0c3c24f3f7c6f924f5c0d61a7751e747d5915bb69637ca5a1a26a540ab15667becc79fab2b1a262a4ae807321e135c3218ff98f993219705a9a85f91dac2fd17c9545d568abe6dc63e65c6261e01e03d2ab2ab33f991afd3d567e3149f42e2aa9c0400eec5d069cc16a724f4930d5b8dc926b80932e1f3c388749a3341a4e050034f9a6226abdcfa65c43bf8c9a54232713e070e08128be7c428d0d849fac6d4989c02a5bc37993093f203a02984fc7fa3e3c3d2659f9a4d002016659aacf4539c56de7d847c9855779a900a02f18e178209f43ad28b8185785e028220a754a2ed484fe3a7cae30a14050bc50abe0940b60d9b6268de42a2e6982eef0914252f8418d118ca178f6fa627ef794dde0850a9f853f1dde0947aef2205ca4bb7790da7c97f317e4f6fbf3289181230f062f32ae868cf0035ac2b59d6b156a34fd1277525cded84af77f3249185232f86acd1212a17cac21064a2790480632802923bfaff67e9be7727c232fc3f17c5bf9f2bd9732c9f10c634080248c2feb712c1b27b9dce357fcfdf40d372dda32084262d020c6890660be28c20d027e3d87c4ca05b2c20982c2e1759f96fdf8e5b44282458b6884abaf512e174006289102197c144688c4c0bdfd10141e6e4c186bc43de09e5f17df08eff9f277d1f9234d8313b88e73b5c9eb5f7fc7daff1e4731637e948a11fb1f475f1e5e68e3419cb786f28e3cfd1d5a679d3e26726e4fe383a1fde07205d576f7e8f0de7fa1fa7173f0315a37730ae1f3e6e4d76e9c9c04137c37cc9c339d301a619f97fa3f1e1f4c31e5c3924a80a831b45c5660b7242b4420adbe7d863f863fe5cbb6176df2e1c905415427bb11fe2f7f401b43fb3dfd8383f2bc2f363616b64e89c998a58af80008be89bbaeaebdfda5bbaf4020c282344f10140f62f07aef66f446f4e78aee00f2a55e8cd6820494905617da8ef8fae3972761399cb11c8f5d9feeda3b38d34408a3b1cf6e349eb8efd9346b9832a547e34c1123769483109130ba17bd8748fdfcb829fb37f676e50bca97852f276e2fc4abe9dbad73bf0abf29676a73e076e503caf92002014f8a07db53c925f6f52f7e63f0a5ccb9af82fa91f940f2be0802807ed225e216834524a05e9f870af49f262ce53c279991d665344f293224c7a2947ea90ef52412ce9f91c3d2632e21d4c267fd14a7909220e534463005e28101c9c2316fb16966521f8235e51030a30f08c2f6244aa35a7168c1ea85c953d14c0275401f54672061252c1685ee4672793c41e41e3d067f3eb8f396a2004db3a80195bdfd5a13ed40113841044884410bc49f6e39324e40070d8ae6f249d702b09f4be9f1e3d611e6bd3e8d8364e235f3c047c033013b77379b49e61278cba308cf9af4f8364da72247087e09c224fd24f2956f8df249eb81ac33e6de9f8f1f5863fc499b837272bc47aa17392a8550d2abdf3f864d59df888f26e4dd78c50bb1642f48595a2be15f485ae0213eb87cf0e21d09f7b3f1370386f5f0f4cbde53299ad595f7c4fae229dfc9c2e275c8bb07d224f493375b8dc926b80932e1f3c388749a3341a4c958950d3e6934eeaf73e997138ed4f232693578a30381163ee72787ba3d3e3d5bb52228c7a23333dfc98fd7ad590b9ff5b686f09cc1dbd845004f3a041130c0782f730682d8528dc7f47ce8fc3f47d1f3c7f8e26c724e6d045aeb822ec924f2b3f3fcf451d145e203efbc7fa3f3d1fc3fa3f47e7c7dc78998f24736c18baf5e0c5dc9933e567f3fe7d1a3b16273224bde5f97f4be4d2fc5fa5f565f3f705f26b47726f2808139a9820da41090ccad7e9cbf2e65046929426bce78cc1e9835b9de379306b821ebc463fdc7645ca37f51541e1c7837fbd1af119007edd58320c072273be20e644640104b44e85205040bbae5f)))))) (wq8 0x3cf479020b0e60d2e82c94151927e9279e37e0dfa49eb86861e7fc7be861d3c08dfbb8dcf2825e0974e32206e04345b8cc651237ef8c3a6f3fc0ee774e890b312201b42f18f24fa49c78df06fa49cb82a73c8fbe3947a9c4c9237d6c365d52a944c231924ca36793c8e46f9f9cf296496cb64eb10a312a219c2f4a38449fa49e7ef8df249eb81ac34e7e3c7d6193303be4dc1b93949692c9919812604c0d903a40ec09df3f864d59f9813726e9e048cf7f93649e92678de0de926b814cf0fbc711d4c9908deb434c54948dc49090d8e68e6f08defccf129f90b4b5389684949110be17e95d63927a498f1bc1bd24cb814cf07de388ea6264237ad0d1392909a0204490900cbc6f3f33c4b2169b8a17b9d5d151893f249ef7c37c493e81961a7ba99d161a2b14bb2586f8a590d09a8a80ab0ab33ef9fe1a0f3fab2b8d20ad779a1948e9488fe418a4a44b8227b09e474213d139280f626a2b2c6d787215e23512a267c80786dec27a7a89f8af73aeb1c93d24c98de9265c0a6783ef1c475313213c9484d010224848225e379f99e2590fc44b7c5b88bc91705f245d01bc381fdc05947118ff22920c06074a0be2f91de1c45c24a6c54450bdccf02c0682cbcbe2f0b8f5e2f4ba32f2cbd15e172119a45b116cd7f38c61b421e1b5ae5e2f85e0bb5e1792e8e5e5cbc5e608cf897875fef0cd86617d9f94a9603416387ce187f1cb23687cb44f200432599f1fea648248270b2c730f9c30fe39646d0f9689e40086491be79678ff1327e48209d90cebfe1f3861fc72c8da1f2d13c8010c92017f1fea648370aab72c1e07090e3450f3a10f86204c3b9d4e36108eaf2c2e863c93e9271fbc6f249cb8113c23fac614d47c4a4e36946f295252401008489224cf793e14b1256944c529ddc32e3a5c47fc1f09712e083d787a3fe46d45ca40f3c45a5e36e07c2e08c591667f08d787a962cfc4f6bd7487927a49a637a49ae0533c3ef1c47532644f252268081124246637bf33c1f17647e21d4f746910d2e9e8f22c3982c45927a499e37837a49ae0533c3ef1c47533637ad0d272520d3ed3b3637a37bb237bf33c4e7e23ad2d4fb22ad3ea449e9267ee37249ae024cb87cf0e21d266f7268349a492069f349a6cdf4df773b9f4cb89c7f19349a9f722b52e08119927e927ade77c6f924f5c0d61a7751e74b0ddc1a830e046898d0702e06dacb59353be7f0c99d3f2dfac691a916e8f16ac93fa49f5be77e37e493eb81d61d3bac79d561ddc1d41c3188d4bb18b199efcfe1c9891f939eb1a930c4921716c2f63927a49931bd24cb814cf07de388ea6772520d1f6968d178de7e6789623bf09292961142f1a45e8f22c39b489f8ffdfe4f98e239fe2e043cf85a3f344d43c963f6a0396a1e0882478e467c2d4b3e6e08851c94c0a017db917a459317d22cb803de383f702cc7233f929018f8c8c60bc5f46f1c4b79f849494b08c178d22f2040b6090a3bcc10a026390208d8583417bd0b0e63c7dc3cf0f723d0f3899e802347d280bcf3fa9e4370aa875d63927a49ad9dc6e4932e022cc83f78912e8b3b81400a278b944a33dc7cb3225f65678988d3f9d72f7a5ed66738ce4bd97048185e1f0fef1b91727c033ba4a90003e008033ce3e0c2f0f92d99f89d3b9c7b133b23a1d2ca68405e73f539bc83d37911a57))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩,⟨⟨⟨r44,r45⟩,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,⟨r51,r52⟩⟩⟩⟩⟩,⟨⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,⟨r60,r61⟩⟩⟩⟩,⟨⟨⟨r62,r63⟩,⟨r64,r65⟩⟩,⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r71,r72⟩,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩,⟨⟨⟨r79,r80⟩,⟨r81,r82⟩⟩,⟨⟨r83,r84⟩,⟨r85,⟨r86,r87⟩⟩⟩⟩⟩,⟨⟨⟨⟨r88,r89⟩,⟨r90,r91⟩⟩,⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,r98⟩,⟨r99,r100⟩⟩,⟨⟨r101,r102⟩,⟨r103,⟨r104,r105⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r106,r107⟩,⟨r108,r109⟩⟩,⟨⟨r110,r111⟩,⟨r112,⟨r113,r114⟩⟩⟩⟩,⟨⟨⟨r115,r116⟩,⟨r117,r118⟩⟩,⟨⟨r119,r120⟩,⟨r121,⟨r122,r123⟩⟩⟩⟩⟩,⟨⟨⟨⟨r124,r125⟩,⟨r126,r127⟩⟩,⟨⟨r128,r129⟩,⟨r130,⟨r131,r132⟩⟩⟩⟩,⟨⟨⟨r133,r134⟩,⟨r135,r136⟩⟩,⟨⟨r137,r138⟩,⟨r139,⟨r140,r141⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def wnW:=tree85 d (rL8 [qn8,qqr,qqJ,qwj,qJH,xfQ,qry,xgV,qWR,qXJ,qvh,qNt,qQk,qNa,xpd,qPf,zXN] qn8).get (rL8 [(uBa),(s 5 7 19),(uPW),(uMO),(uZG),(uYi),(uXw),(uQA),(uEC),(uEN),(uA9),(uVD),(uAz),(uWm),(uUZ),(uF5),(uAF),((fun t=>jU (t%268435456) (t >>> 28))),(uC6),(uA2),(uG),(uXP),(uIT),(uNu),(uNZ),(uKp),(uUQ),(uJM),(uDY),(uLy),(uM1),(uLw),(uKL),(uCf),(uFw),(uEG),(uFO),(uAl),(uXY),(uHj),(uFT),(uMV),(uAi),(uF9),(uaf),(uF0),(uCk),(uU),(uUl),(uNO),(uYo),(uZd),(uB),(uBe),(uCy),(uMF),(uSI),(uGz),(uDP),(uKT),(uDw),(uJ1),(uHE),(uNy),(uFp),(uCp),(uaB),(uGF),(uVH),(uAO),(uAb),(uAY),(uEI),(uLz),(uJL),(uKW),(uPX),(uGf),(uGg),(uEk),(uPC),(uPM),(uNc),(uFl),(uCh),(uBf),(uEE),(uPN),(uYI),(uKX),(uAs)] (uBa)).get (uBa) 8 5 7
theorem uCnK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57:ℤ}
 (r0:weu x33 x11)
 (r1:wdV x33 x11)
 (r2:wpb x38 x33 x53)
 (r3:wk6 x38 x33 x53)
 (r4:wuj x39 x53 x33)
 (r5:wqZ x39 x11 x53 x33)
 (r6:wiO x44 x53 x11 x9)
 (r7:bZx x44 x53 x11 x9)
 (r8:weu x44 x27)
 (r9:wzr x46 x33)
 (r10:ze5 x46 x33 x9 x30)
 (r11:wyq x46 x33 x9 x30)
 (r12:wye x47 x9 x46)
 (r13:wpJ x28 x34)
 (r14:wqA x28 x34)
 (r15:wpJ x29 x35)
 (r16:wqA x29 x35)
 (r17:bZx x36 x53 x11 x9)
 (r18:weu x36 x12)
 (r19:wjT x30 x13)
 (r20:zqa x30 x13)
 (r21:0<=x37)
 (r22:zJ3 x37 x53 x11 x30)
 (r23:zuX x37 x53 x11 x30)
 (r24:weu x37 x14)
 (r25:we7 x9 x15)
 (r26:web x9 x15)
 (r27:woy x3 x4 x16)
 (r28:0<=x6+x5+(-2)*x17)
 (r29:web x6 x18)
 (r30:web x7 x19)
 (r31:whw x28 x56 x20)
 (r32:we7 x29 x21)
 (r33:zqa x29 x22)
 (r34:qna x29 x57 x23)
 (r35:0<=3+x51+x4+x57+4*x24)
 (r36:qik x40 x23 x57)
 (r37:qik x40 x24 x57)
 (r38:zti x41 x49)
 (r39:0<=3+(-1)*x49+x4+x57+4*x25)
 (r40:weu x9 x26)
 (r41:wdV x9 x26)
 (r42:wdf x42 x26)
 (r43:xmM x42 x26 x11)
 (r44:0<=x43)
 (r45:zMj x43 x9 x42)
 (r46:qS9 x43 x9 x42)
 (r47:wdf x45 x43)
 (r48:whw x45 x48 x56)
 (r49:qeX x45 x43 x48 x56)
 (r50:0<=x9)
 (r51:0<=1+x30)
 (r52:wnY x9 x30 x48 x55)
 (r53:wik x9 x30 x48 x55)
 (r54:weQ x53 x48 x28)
 (r55:wed x53 x48 x28)
 (r56:0<=x33)
 (r57:wdV x33 x53)
 (r58:wwq x11 x31)
 (r59:wyB x32 x38)
 (r60:0<=x55)
 (r61:wgY x55)
 (r62:0<=x0)
 (r63:0<=1+(-1)*x0)
 (r64:0<=x57)
 (r65:who x48 x10 x0)
 (r66:wiS x48 x10 x0)
 (r67:wed x2 x10 x29)
 (r68:zkw x53 x33 x11 x9 x3)
 (r69:whw x39 x9 x3)
 (r70:whN x48 x28 x9 x3 x27 x2)
 (r71:wdf x50 x47)
 (r72:wiF x50 x4)
 (r73:0<=x29)
 (r74:wdH x55 x34)
 (r75:wdf x55 x34)
 (r76:wdH x0 x35)
 (r77:wdf x0 x35)
 (r78:0<=3+x4+x31)
 (r79:whN x48 x28 x9 x3 x12 x2)
 (r80:zeS x28 x33 x9 x2)
 (r81:0<=x56)
 (r82:wh8 x28 x56)
 (r83:wnn x6 x31 x9 x3)
 (r84:wqo x6 x31 x9 x3)
 (r85:wlJ x7 x48 x28 x32 x9 x3)
 (r86:wki x5 x48 x28 x4 x9 x3)
 (r87:wk9 x5 x48 x28 x4 x9 x3)
 (r88:wj1 x8 x48 x28 x56 x9 x3)
 (r89:zbh x8 x48 x28 x56 x9 x3)
 (r90:wjW x7 x6)
 (r91:wh8 x6 x7)
 (r92:wfS x5 x8 x7)
 (r93:0<=x1+x10)
 (r94:0<=1+(-1)*x28+x3+x14+x1)
 (r95:wsp x3 x4 x16)
 (r96:0<=(-1)*x6+(-1)*x5+2*x17)
 (r97:qmf x28 x56 x8 x6 x18 x54)
 (r98:qmf x28 x56 x8 x6 x19 x54)
 (r99:wgw x20 x54)
 (r100:0<=74+21*x31+(-4)*x32+(-24)*x51+11*x10+8*x15+8*x56+3*x1+(-2)*x3+4*x54)
 (r101:0<=265+74*x31+(-8)*x32+(-92)*x51+38*x10+6*x48+48*x15+50*x56+(-3)*x3+25*x54)
 (r102:0<=87+25*x31+(-5)*x32+(-28)*x51+12*x10+12*x15+8*x56+4*x1+(-2)*x3+4*x54)
 (r103:0<=131+38*x31+(-6)*x32+(-44)*x51+22*x10+(-4)*x48+20*x15+8*x56+6*x1+(-1)*x3+4*x54)
 (r104:zsc x28 x57 x1 x10 x29 x56)
 (r105:zsc x29 x56 x1 x10 x28 x57)
 (r106:wdV x29 x21)
 (r107:zAf x22 x52)
 (r108:jCa x48 x10 x57 x29)
 (r109:VUw x48 x10 x57 x9 x30 x56 x1)
 (r110:wdH x52 x40)
 (r111:wdf x51 x41)
 (r112:zLx x49 x57 x3 x29 x4)
 (r113:qik x52 x25 x57)
 (r114:qIE x33 x10 x29 x56 x9 x45)
 (r115:0<=-5+(-1)*x31+2*x51+(-1)*x48+(-2)*x15+(-2)*x56+(-1)*x54+(-1)*x52)
 (r116:bZV x15)
 (r117:bZV x22)
 (r118:wmN x12)
 (r119:woo x30 x13)
 (r120:zhZ x26 x43)
 (r121:woo x37 x14)
 (r122:(0<=-4+x12+x9+(-1)*x26+(-1)*x48+(-2)*x28+2*x11+(-1)*x31+(-1)*x4+x5+(-1)*x17\/0<=3+(-1)*x12+(-1)*x9+x26+x48+2*x28+(-2)*x11+x31+x4+(-1)*x5+x17))
 (r123:(0<=-2+x39+(-1)*x53+(-1)*x5+x17+(-1)*x18+x48+2*x28+(-1)*x9+(-2)*x3\/0<=1+(-1)*x39+x53+x5+(-1)*x17+x18+(-1)*x48+(-2)*x28+x9+2*x3))
 (r124:Fj0 x9 x15 x26)
 (r125:(0<=1+x15+(-1)*x28+(-1)*x29+(-1)*x4+x20+2*x22+(-1)*x51+x56+x57\/0<=-2+(-1)*x15+x28+x29+x4+(-1)*x20+(-2)*x22+x51+(-1)*x56+(-1)*x57))
 (r126:zvb x9 x15 x26)
 (r127:(0<=x9+(-1)*x48+x3+(-1)*x4+x20+2*x22+(-1)*x51+x15+(-1)*x29+x57\/0<=-1+(-1)*x9+x48+(-1)*x3+x4+(-1)*x20+(-2)*x22+x51+(-1)*x15+x29+(-1)*x57))
 (r128:(0<=1+(-1)*x30+x13+(-1)*x9+x48+x55+(-1)*x28+x0+(-2)*x4+x7+x3+2*x20+4*x22+(-2)*x51+2*x15+x56+(-2)*x29+x26+x57\/0<=-2+x30+(-1)*x13+x9+(-1)*x48+(-1)*x55+x28+(-1)*x0+2*x4+(-1)*x7+(-1)*x3+(-2)*x20+(-4)*x22+2*x51+(-2)*x15+(-1)*x56+2*x29+(-1)*x26+(-1)*x57))
 (r129:qTh x29 x22 x21)
 (r130:bZNU x29 x57 x23 x22)
 (r131:(0<=1+(-1)*x11+x17+(-1)*x9+(-1)*x4+x3+x20+2*x22+(-1)*x51+x15+(-1)*x29+x57+x26\/0<=-2+x11+(-1)*x17+x9+x4+(-1)*x3+(-1)*x20+(-2)*x22+x51+(-1)*x15+x29+(-1)*x57+(-1)*x26))
 (r132:bZNU x29 x57 x25 x22)
 (r133:bZNU x29 x57 x24 x22)
 (r134:(0<=x28+(-1)*x56+(-1)*x20+(-1)*x29+x21+x57+(-1)*x9+(-1)*x16+x22+x26\/0<=-1+(-1)*x28+x56+x20+x29+(-1)*x21+(-1)*x57+x9+x16+(-1)*x22+(-1)*x26))
 (r135:(0<=-4+(-1)*x33+(-1)*x11+(-1)*x44+(-1)*x9+x27+(-1)*x5+x17+x48+3*x28+(-1)*x4+(-1)*x31+(-1)*x3+(-1)*x7+x10+2*x57\/0<=3+x33+x11+x44+x9+(-1)*x27+x5+(-1)*x17+(-1)*x48+(-3)*x28+x4+x31+x3+x7+(-1)*x10+(-2)*x57))
 (r136:(0<=-1+3*x3+2*x16+x17+(-1)*x56+(-1)*x53+x9+(-1)*x25+x33+(-1)*x29+(-1)*x10+x43+(-1)*x23+(-1)*x22\/0<=(-3)*x3+(-2)*x16+(-1)*x17+x56+x53+(-1)*x9+x25+(-1)*x33+x29+x10+(-1)*x43+x23+x22))
 (r137:bZa x21)
 (r138:(0<=-3+(-1)*x11+2*x23+2*x57+(-1)*x26+(-1)*x48+(-3)*x3+(-1)*x4+x56+(-1)*x7+(-2)*x16+(-1)*x17+x20+x22+(-1)*x52+2*x25+(-1)*x51+x15\/0<=2+x11+(-2)*x23+(-2)*x57+x26+x48+3*x3+x4+(-1)*x56+x7+2*x16+x17+(-1)*x20+(-1)*x22+x52+(-2)*x25+x51+(-1)*x15))
 (r139:(0<=-3+(-1)*x11+x9+2*x15+x3+(-1)*x4+2*x16+x6+(-1)*x5+x17+(-1)*x40+2*x23+2*x57+x24+(-1)*x53+(-1)*x31+x56+x20+2*x22+(-1)*x52+2*x25+(-1)*x51+x29\/0<=2+x11+(-1)*x9+(-2)*x15+(-1)*x3+x4+(-2)*x16+(-1)*x6+x5+(-1)*x17+x40+(-2)*x23+(-2)*x57+(-1)*x24+x53+x31+(-1)*x56+(-1)*x20+(-2)*x22+x52+(-2)*x25+x51+(-1)*x29))
 (r140:(0<=-6+(-1)*x33+(-1)*x11+(-1)*x37+x9+x15+x6+(-1)*x5+2*x17+2*x57+(-2)*x23+(-1)*x48+2*x28+2*x3+(-1)*x4+(-1)*x31+(-1)*x56+(-1)*x7+(-2)*x16+(-1)*x52+2*x25+(-1)*x24+x43\/0<=5+x33+x11+x37+(-1)*x9+(-1)*x15+(-1)*x6+x5+(-2)*x17+(-2)*x57+2*x23+x48+(-2)*x28+(-2)*x3+x4+x31+x56+x7+2*x16+x52+(-2)*x25+x24+(-1)*x43))
 (r141:(0<=-4+(-1)*x9+x15+(-2)*x56+(-2)*x20+2*x57+(-1)*x48+(-1)*x3+(-1)*x4+(-1)*x6+(-6)*x16+2*x22+(-1)*x52+x51+x43+(-1)*x23\/0<=3+x9+(-1)*x15+2*x56+2*x20+(-2)*x57+x48+x3+x4+x6+6*x16+(-2)*x22+x52+(-1)*x51+(-1)*x43+x23))
 (r142:(0<=x9+(-1)*x15+(-1)*x5+x17+x28+x56+x24+x57+(-1)*x26+x48+(-1)*x51+(-1)*x22\/0<=-1+(-1)*x9+x15+x5+(-1)*x17+(-1)*x28+(-1)*x56+(-1)*x24+(-1)*x57+x26+(-1)*x48+x51+x22))
 (r143:(0<=-4+x9+(-2)*x15+(-3)*x3+2*x16+(-1)*x40+3*x23+x57+x24+(-1)*x43+x48+(-1)*x10+(-1)*x6+x20+x56+(-1)*x22\/0<=3+(-1)*x9+2*x15+3*x3+(-2)*x16+x40+(-3)*x23+(-1)*x57+(-1)*x24+x43+(-1)*x48+x10+x6+(-1)*x20+(-1)*x56+x22))
 (r144:(0<=-3+x33+x11+x17+x24+x57+(-2)*x26+2*x9+x55+(-1)*x53+(-2)*x29+x3+(-1)*x31+(-1)*x7+(-2)*x16+(-1)*x20+(-1)*x52+x51+(-2)*x15+(-1)*x56\/0<=2+(-1)*x33+(-1)*x11+(-1)*x17+(-1)*x24+(-1)*x57+2*x26+(-2)*x9+(-1)*x55+x53+2*x29+(-1)*x3+x31+x7+2*x16+x20+x52+(-1)*x51+2*x15+x56))
 (r145:VA9 x26 x48)
 : False := by
 exact Gap74.uci (eb6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57)
  (efBW (l (q (zTL~wf1))) (l (q (jV4~wgh))) (l (q (wgH~zrU~wnk))) (l (o xpK (q (wip~znR~wyv)))) (l (q (wjc~wnk~jV4))) (l (o (q (wgW~jVJ)) (q (wgW~wyv~jV0)))) (l (q (a (woz~wyv~jVG) (v 9)))) (l (o qT5 (q (wpz~wnk~jVJ~jVC)))) (l (q (Vts~wxt))) (l (q (wh7~wps~qkn))) (l (q (wh9~wps~zrU~jVC~jVa))) (l (o (q (a (a (k 3) wtB) qYi)) (q (a (a (a (a (k 2) wtB) znR) (v 9)) jVy)))) (l (o (q (a (a (k 3) ws0) (v 9))) (q (ws0~wps)))) (l VOy) jVif (l Xco) (l VBU) (l (o qyr (q (whF~wnk~jVJ~jVC)))) (l (q (qUx~wgT))) (l (q (jVa~zky))) (l (q (FWf~zuz))) zD1 (l (q (qVM~wyv~jVG~jVa))) (l (o zTF (q (xVC~wnk~jVJ~jVy)))) VPH VhW FhW (l (q (zs6~jaT))) (l (q VO8)) Xec (l (q (zBD~wj7))) (l (q (zUP~wv1~woT))) (l (q (jVd~wlH))) (l jVkW) (l (q (VVE~zoU~qfs))) (l (q (a (a (a (a (k 3) wpx) (v 4)) zoU) zTK))) (l (q (wh6~zEm~xN9))) (l (q (wh6~qfD~xN9))) (l (o xBn (q (wnS~zpY)))) (l (q (a (a (a (a (k 3) zpY) (v 4)) zoU) qPF))) (l (q (qfE~wuu))) (l (q (jVC~wtZ))) (l (q (wjH~jVV))) (l (o (q (whZ~jVs)) (q (jV2~whZ~jVJ)))) xr2 (l (q (jTk~jVC~wjH))) (l (o (q wpe) (q (a (a (jV2~wpe) (v 9)) whZ)))) (l (q (wok~wlm))) (l (q (a (a (a (k 1) wok) wkz) qxU))) (l (o (q (wlk~wpe)) (q (VIo~woj~qTa)))) zpv (l (q qon)) (l (q (a (a (a (v 9) jVa) qpK) wvV))) (l (q (jVC~jVy~qw1~wrr))) (l (q (wnk~woj~wt1))) (l (q (wyv~wkz~wsb))) zgQ (l (q (jV4~zO9))) (l (q (xEa~jVt))) (l (q (FM4~wgH))) Fef (l (q (a (k 1) wvV))) wmc ws5 (l (q zoU)) (l jVwX) (l jVwY) (l (q (qUs~wuL))) (l (o (q (wnk~jV4~jVJ)) (q (jV2~wnk~jV4~jVC~whD)))) (l (q (a (a jRW (v 9)) wj3))) (l (q (a (jV3t~jVX) (v 2)))) (l (q (wzC~wrs))) (l (q (Xg2~wtN))) znY (l (q (wrr~whp))) (l (q (wvV~wf0))) VL0 VFv (l (q (xWg~jVt))) (l (q (a (jV3t~jVI) (v 2)))) (l (o zpl (q (a (a jV4 (v 9)) jV7)))) Fvv (l (o zpl (q zlY))) (l (q jV3n)) (l (q jV3o)) (l (q (wi5~woj~wt1~jV3~jV6~wmg))) (l (q (a (a (a (a (a (v 5) woj) wt1) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~wkz~wsb) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) woj) jVz) zlY) (v 9)) (v 3)))) (l (q (jVA~wkz~jVu~wv1~jVC~jVP))) qSc qsB qHC qgC (l (q (a (a (a zUP (v 3)) jVK) (v 1)))) (l (q (zBT~xb2))) (l (q (jVQ~jVE~wkN))) (l (q (jV3u~wjS~zoS))) (l (q (jV3u~wj6~zoS))) (l (q (wlS~zoS))) (l (q (a (a (a (a (a (a (a (a (a (k 74) (m 21 jVt)) qAi) (m (-24) wpx)) zNB) zZI) (m 8 wv1)) wng) whD) Voa))) (l (q (a (a (a (a (a (a (a (a (a (k 265) (m 74 jVt)) VS2) (m (-92) wpx)) (m 38 jVB)) (m 6 wkz)) (m 48 jVM)) (m 50 wv1)) zkd) (m 25 zoS)))) (l (q (a (a (a (a (a (a (a (a (a (k 87) (m 25 jVt)) (m (-5) jV3)) (m (-28) wpx)) (m 12 jVB)) (m 12 jVM)) (m 8 wv1)) wrt) whD) Voa))) (l (q (a (a (a (a (a (a (a (a (a (a (k 131) (m 38 jVt)) XbO) (m (-44) wpx)) (m 22 jVB)) xK8) (m 20 jVM)) (m 8 wv1)) zzg) jVP) Voa))) (l (o (q (wsb~jAL~jVe~jVB)) (q (jVu~zoU~jVw~zlY)))) (l (o (q (wuL~qxU~jVe~jVB)) (q (jVd~wv1~jVz~zBN)))) (l (q (jVw~wrk))) (l (q (zGC~wvJ))) (l (o (q (a (jV2~wkz~wfP) (m (-4) zoU))) (q (wkz~wfP~qVq)))) (l (o (q (a (a (a (a (a (m 3 wkz) wfP) (m (-4) zoU)) jVC) jVy) Vn7)) (q (wkz~wuD~Vn7)))) (l (q (wvJ~wkY))) (l (q (wxo~wia))) (l (o (q (wzm~zBN~jVP)) (q (wzm~jVw~jVY)))) (l (q (wvJ~qAY~xN9))) (l (o zuZ (q (a (a (a (wgg~qAV~qxU) (v 9)) jV4) wok)))) (l (q (wpB~jV1~jUk~woj~wiq~qTa~zMK~zoE))) zHa (l FH6) qwm jVir (l (o (q (qpD~wpe)) (q (jVs~wlm)))) (l (o (q (xVC~jVK)) (q (wfR~jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a (wmT~jVI) (v 9)) jVs) woj) wt1) wgh) jV1) jVY) (v 5)) jVg)) (q (a (a (a (a (a (a (a (a (a (a (k 3) jVN) jVC) jVV) wkz) wsb) wf1) jVt) (v 4)) jVE) jVT)))) (l (o (q (wh9~wgW~wyv~jVE~jVT~jVn~wkz~wsb~jVC~whD)) (q (a (a (a (a (a (a (a (jRW~wnk) (v 5)) jVg) jVZ) woj) wt1) (v 9)) wj3)))) (l (o (q (zwj~jVM~jVV)) (q (a (a (v 9) jVo) jVs)))) (l (o (q (jzg~jVz~jVw~jVY~jVS~woi~wxo~wv1~zoU)) (q (a (a (a (a (a (a (jPK~jVu~jVd) (v 4)) jVl) wlj) wpx) zlY) zBN)))) (l (o (q (zHg~jVo~jVs)) (q (jVC~jVM~jVV)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 9) woj) (v 3)) jVY) jVS) woi) wxo) jVM) jVw) zoU)) (q (a (a (a (a (a (a (a (zwj~wkz~jVP) (v 4)) jVl) wlj) wpx) jVo) jVd) zBN)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (juY~jVL~jVC~wkz~wrr~jVz) (v 0)) wi6) (v 7)) (v 3)) woT) zKW) jTh) whX) wv1) zdo) jVV) zoU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (Xeg~jVk) (v 9)) woj) wvV) jVu) jVj) wkl) jVF) jVP) wlS) zGC) jUk) wiq) zlY) wuL) jVs) zBN)))) (l (o jV3q jV3r)) (l (o (q (jU1~zBN~qe4~jVb)) (q (VjN~zoU~qFG~jVO)))) (l (o (q (a (a (a (a (a (a (a (a (qBx~jVT~jVC~jVY) (v 3)) jVS) woi) wxo) jVM) jVw) zoU) jVV)) (q (a (a (a (a (a (a (a (a (a (a (xES~jVg) (v 9)) (v 4)) jVP) jVl) wlj) wpx) jVo) jVd) zBN) jVs)))) (l (o (q (jU1~zBN~xvP~jVb)) (q (VjN~zoU~xMp~jVO)))) (l (o (q (jU1~zBN~xpI~jVb)) (q (VjN~zoU~xfh~jVO)))) (l (o (q (jVu~zlY~jVl~jVw~jVW~zoU~jVC~jVr~jVO~jVV)) (q (a (a (a (a (quV~wv1~jVS~jVd~jVx~zBN) (v 9)) jVc) jVb) jVs)))) (l (o (q (wmT~jV4~jVJ~wpz~jVC~jVX~jVE~jVT~wkz~FxN~jVY~jV1~jVP~jVF~jVB~jAL)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jV0) jVG) woz) (v 9)) jVm) (v 5)) jVg) woj) qTJ) (v 4)) jVt) (v 3)) (v 7)) jVD) xN9)))) (l (o (q (a (a (a (a (a (a (a (a (jV2~zim~wiR~jVT~zlY~wyv) (v 9)) jV9) jV0) jVw) jVD) wlm) jVR) jVb)) (q (zkd~wjk~jVg~wv1~wnk~jVC~jVv~jV4~jVd~jVB~wpe~jVU~jVO)))) qRh (l (o (q (jZj~wmX~jAL~jVs~woj~zkd~jVY~wv1~jVF~wjk~jVg~jVS~jVO~zoE~zco~wxo~jVM)) (q (a (a (a (a (a (a (a (a (a (a (a (jLq~wk7~xN9~jVV~wkz~zim) (v 4)) zlY) (v 7)) wiR) jVT) jVl) jVb) wvJ) wzA) wpx) jVo)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jZj (v 9)) whX) (v 3)) jVY) wiR) (v 6)) jVE) jVT) wkY) wmX) jAL) jVf) wyv) jV1) wv1) jVS) woi) zoE) zco) wxo) jVd)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (jLq~jVC~wiq~jVP) (v 4)) wjk) jVQ) (v 5)) jVg) wh6) wk7) xN9) jVp) wnk) jVt) zlY) jVl) wlj) wvJ) wzA) wpx) jVw)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (wtS~jV4~jVJ~whr) (v 9)) jVM) (v 6)) jVE) wkN) jAL) wk7) woj) wsb) wj3) jVY) jV1) zlY) jVF) wjk) zoE) zco) jVp) wlm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 5) jV0) jVG) wfR) jVC) jVo) jVQ) (v 5)) wjq) xN9) wmX) wkz) wt1) whD) (v 4)) jVt) wv1) (v 7)) wiR) wvJ) wzA) jVf) wpe)))) (l (o (q (a (a (a (a (a (a (wmT~jVC~jVM~qTa~wlS~jAL~woj~jVP~jVY~jVQ) (m (-6) jVc)) woi) zoE) wpx) wlm) jVR)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) (v 9)) jVo) qxU) woT) xN9) wkz) (v 3)) (v 4)) (v 6)) Vp2) wlj) wvJ) wxo) wpe) jVU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (v 9) jVo) jVE) jVT) jVu) wv1) jVf) zoU) jVs) wkz) wxo) jVb)) (q (a (a (a (a (a (a (a (a (a (a (zwj~jVM) (v 5)) jVg) jVz) zlY) jVp) zBN) jVV) woj) wpx) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a wmT (v 9)) wiq) zkd) wiR) wkY) qFG) zoU) jVf) wpe) wkz) jVD) jVQ) jVS) wv1) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVC) whX) zim) wjk) wh6) qe4) zBN) jVp) wlm) woj) jVB) (v 6)) jVl) zlY) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (FBW~jVG~jVT~jVf~zoU~wuu~jV6~wrr~wyv~zdo) (v 3)) jV1) jVF) wjk) jVl) zoE) wpx) wiq) zlY)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jV4) jVJ) jVg) jVp) zBN) wtZ) wgb) wvV) wnk) wuL) jVP) jVt) (v 7)) wiR) jVS) wvJ) wxo) whX) wv1)))) (l (o (q (xNJ~woj)) (q (qEl~wkz)))))
  (d 91 (d 16 (wnW 0x79a0d834908dd1002467743a898e05c28030161f078c8f07a032d3479eb500408147e8e673f6775d80884f0c09f5a7f0dcf47e1fc63cff9b70e1d38f33e0c93ae0007baf427c48b33f6fc98a7f1e00178864b8fe1b9e8fc3f8c79ff36e5d38f33e0c93ae0007baf427c48b33f6fc98a7f1e00178842b9fc3e078be0f8de9794e17946499440129e45fd0f67c626039514906c478871680434846e8802043bf0f9d1f0f8fe3f4913a1a6287925e270d0fa2802f3e6e92667e186a3f990f88078643df38f9d0000c87beb40b99ac2fe6ed72bf8f2fc9564caf4dc656e30f654fb2a59501eaff9cdcd617f6ff58719f8cc3bb8f1670e31e87c9038e25e00f60f060b9e5c0f1c3d0f9f0a9ccea1308b8bd0f37d83c18664bbb9c89e378502d834908dd10024670d0708740301dd44c703a030a00b0f81e188f03cf3e8fe2ca004a743b0f6dc78e1008448562fa207f0dcf47e1fc63cff9f73e67c19275c81270ebd0977224599fb7e4c53f8f204bc4115cfc36747c3f11c7fa3f04f1720a61ae80bb208333e6f89827e1e4127243913f06380411cf81e188f03cf3e8fe2ca004a7428059edb8f1c230290fc08c879321af987cccc8741633505fb5ac57e65f12a8cd51c6aee30f99328fd942ca0220dff9b4d417e6403aee30fabb8bc1bbc6339cf47e9f850c40805b3b495d9083e1785263a170ea702d2f172a5c5e02a22745c86186987935720ac35ae6e9dae034dc3109cbc5ca971780a889d172196987935720ac35ae6e9dae034dc3007c48575380c8785570c877cc7cd328190ecaa0599a85f89e547cc5ad4cc7cc97c954994c9eb8af5cd7f31b9a85f87aac9fe635c4ca6dc6305c48502e81011c0428d22556c32a163050a25c895a10880f0243e0180e41) (wnW 0x361d0ea0d1303843a0180ea0700602c269e4d4134ef98f9a3e0269ae0732107f364b27f1e3f0195210f93e7c07c1ff33145140333e332b067f3372107f1f0e5fa127c07c5e3598ee43109a793504d33e67e63e6aec09a6b81cc841fcd92c9fc78fc06548519f01f0bc514502c0fac0ac0fcd5fccdc841fc7c397e849f01f178d6639584d3e12be134e2427e71f3a09c134eb81e64307f9b25c9fe3c7f019af3e41f25e295148340f9a04d02908f484962e11a6c687e7372183fc79f6bf4327c83e53d8a4354488c8923cf859849e1f231fd2d38b800fca93343d2911e6f130bf200bc312fc4d3c3dc09a61223f30f9939009a740e32103fb12c4fe63f00c94842c23f3e01f0cb0e6285145ffcda4207f39697f4227c03e17c672df9ef09fb839ed176e0bb7673dd05c76505fd8e315fccbf0134b65033da9b05d8176367c6972a5c1aa433c9aa16a99cbb7db282fefe4e595d99c35468787923e5970c0b096585db05db83c09655c227a023e6c44363e3d1e5007a003ccc7a6aa05db6aa2404c3ca40640cc5db6fa023efc5e1ec35248706e23f06380411df1c19f364f6a45a863c18a4bfc8edbf041466a3c2823dc04c5c2d0fcf139cfca8988987fe45c0e63242e27130ab09301731323f2553191f898fa5d25c4c4404408a87131b8c90b9fc64dc2d24a6c6623cfcf139cfca8988987fe45c0e63242e271301709301731323f2553191f898fa5d25c4c4404408a87131b8c90b9fc64dc2d24a6c6623cfcf139cfca8988987fe45c0e40a0fe156271312b21731323f2553191f898fa5d25c4c4404408a87131b0283f8559fc64dc2d24a706923c8930fcf139c3f3889c22784bc3f32e1c851fc0ab97257495c7bf354851f4bf4644e6d104422a19139b0a3f81577e14dc5c2bc88d02bc4a20cbca00594e25)) (d 38 (d 116 qn8 (d 117 qwj (uKp 0x7c26333de3fd1fa7c2c00242208673f6a2ff1))) (d 117 qwj (d 116 qn8 (d 12 (wnW 0x6d3817049fc130c127d6fc37e261124fd038e1d58607300599cc47e5fdf81480a4af927ca11c08e08f43efdb0e85e37948ce18935343211e24fc6c8127adf0df14d124fa06386b360e607e4e60e623e5fdf01a01a59929942302304743efb61a2d1bc68ce2c9fe0631f0dc319570ae25071a032a6a6457a974fa40ae290818a20341050f5da9a2f5b833110f731f0dc319570ae25071a032a6a6457a974fa40ae290818a00401050f5da9a2f5b833110f7702e049fc18fc127d0dfc0dfce1124fd0e230fdcc059f317e5f1bf8a41495a80c3cb548e11c023ef08022f8dff0c3e5e919c5f3bd2785d849db8dca44935c0379009b60f4d06c8ebf703018d92ed9008088f499ee6ef20209b8ccc4d39c0c93f0416093d6f86f8980927d031c31fbaa9d27c680d1c8d10d0ad81284e19819f7db0d1116e346271be49fc105c127d6fc37e261124fd038e1c7eeb53aa7c6a068f23521a8a7013813933099f7ed87444adc6a62a1ae0f) (d 3 (wnW 0x1c0166c0703443a0180eb893f831f824fadf86fcc93f40e3876df802cf7e2e53c3a82c77e3f4b925c94a24a025025441620b33efdb0e8705855c9ea5318d1f24f863c24f6f1bc79275c08fc24f78d6868de5a8fde5c49de7d2a4a929200804244912cf7a3c2ec488e9d28f161173d7e317cf5d267c4cfc4b8f5cb80eb0f36c99c3c7ca218756e5f133099a74a0c228794941f359a67dfc3dfa51d4cc5485702f088f0c5121c1c08f37784ae0dda29e0a7ae00ddd087b115b6f115ad73ec7e53c5214b1c74718e3a89c3c0165f29fbb115b0f48523f9425217d0f0d368a02f0750e0a02d11eb823d72cf04a02d841103a233ce18da4ed13b62c6cd3d818d2b91eb88f411e97c31786611eb84fcbe47af8679c31b47c7a08f43f11eb023d683d66a788a23d41d8fc291f0763d189f0627cc222763e85e2423c39ec978b9e6bf81ce716aa2c1cb8626189988b73d58108f3d5b0b4748b00ce67313f8847873d0e8b06261d30124c2d1c0b4741ca35464911e58af8416f058ae893bc12779634258af42388c6b856ec71c55b9a3f02b6631af58d01277893a127551e00c6b94788e7c4755d31a6f24efc31ae15ba0ef5f634127424e9ff6b0ed641eb34444b91f62bc20b7058ad1277049dd962ba1188c6b0adb1c62ad9a3e05690c6b3f24ee24e09396ab2aad1cf11d570e49df0c6b0ada0ee5f18d624e09387fda876a41ca353c4111e49f059c1275bc379927a04f0aeb1c26d53e94378a524a2680d03543ef23e1212b74a622a0e13) (d 112 (uFO 0x93e095824eb786f324f408bb14ab34529a63767f4a1bc5280e12c2b46208e11c67decec529185b963) (d 109 (d 92 (d 7 (uAl 0x24fc151824f5be1be2ba249f40c70db7c18cb7c37c4c4cac7f2e44644645de82844448c4d44285a0cfbed8683c8f110113113) (jU 11801248 0x93f0bac24fb7c6f95d249e5c0ce18def8635be37c9887958fcba234468bbe0a2224689a90a2d067be378626188e220443c44841)) (d 114 (uXY 0x49f863e12790277c6f930249e5c0ce18def8050fdf2e45fbe3e3430c8d2522468291802a2fdf1bc36f520f) (d 108 (d 16 (d 118 (wnW 0x44625a3c1f8fa883f3d1c9d3ca3396178bc67a3eb86b826b915932fbef4c89e55724ae5d7ac997cd86dc8a4890cfc0a0cdd8f8dc3f36694598f23eb0a3eab43ccdd5654b1743d784a8c0f30244d95c7974711c9959f1026ea1e0e425442c91e5cf577cc15431fec866b3024f4a1d192045149ede72fec78710c1978211fc6305f0ff30746339ee1f434079c27c9001f47efad023024a1d3013a79f7421c347e1d05d0740983e4709f57f04f2c10471ed5fa708dac7b15a7cea05047f6a44d4b8c803de1378420f30ea54d13239048281431a0125fdf87ce093e1f88e7f9ba5aa4127a27bf4482601249567dbeefb303c365dd105660f83c64783de3fdb4c53cb4382a820fcb05984fd99d040f674710d56f782905c1a7a3ea203fd7f5727f6e57e7cbc2fc5f8f3f47f530f46309e7949654878f88f1a7dfa6593ec86ae697ebc997df1919f1a72cb922face5c81395b087fb7fcf5c5f15c5fe3f0678fc1fe1fea747fd947216680944f304c354fb7fca115243267add0327fb7cbf24b87cc310cfc34fa05910831a261c48f81355a3f5c78af3c0f8ebc0f9f9fcae23254113ee9b3b956099753b262c5970e6c9e549b221abe8453624fc1f7824f06e3be1be506049f40c70db7c014f7c5c8d4d0e83ecd0148e208d08dd0dd77db0d4cc4d04d0a98298c93d3d485b446b55de80a7c3e9f85c81440fc3d1105e17654600209c27088947cb04b6454168e264f898a1471a729e04f3c494c1846a844b23dcad814121110edca81794cd8600082709c1184764c0936225291e24f84c2844a9c93604f3e0931054f2ede4edeb050e050b0b42472e2c89102bfb91c5171c907ebc54b05bf130501a991048f6ac56a94e38f34ca613d0133f4f3f173c0a26af0133fe69aec8350a6fe2a90d9474bf078c8f07bc7fb698a79687055082f9fb1f8029eaf0408821827e8483c2c48e0e811fda911423093c123c1d0e7d53426f0841026a703423ce992a49) (d 121 (uB 0x5810495) (d 119 (uBe 0x24367c93) (d 133 (d 129 qNt (uU 0x81a4180ee2cb098460)) (d 68 (d 49 qry (uCy 0xf879809e1f033f9bc9e51fad3a3f414b8422b3dbddecd21)) (d 43 (d 123 qPf (d 5 (jU 7475746 0x72761fc3b3d1f87f28f3f64c18fb467ca8fb363d3b8b45f1151f2489333f6ec9827756e5499) (d 131 (wnW 0x3c0b9eaef396c863fd945901279c123a3aa22408a8f6f397f5ba20e219b7f1484442091ade8793e279cafb9b662784dede378360286e464dcdad13b24709a979b62691ad36d38f26384ce20a365c5f79363eac4f3ad3d691c5590a392a41cc8f5f4e9e3c9d3df95b1e7074962faf47b226b6b0b4c3bf0d2708f8aaa981611a1081809d79f38ded4d42d7619907292a317c8f2fa9e4a78ffd394f1ed1ca64ba765791d30f2e9489cd2501151d412323e4d07c44942153804491138e46ed2cf2e8d1a39e47d286990a392a21c48fbfc4f9f85cad72fbb1f9da2fc2fcecba47d8dea26a1ad0d541ebee0a4ee98fbcba20d683ce241a41936bcf97e76af57a35cbc97f5da25909312a61d48f1e1fc2f565ed98f2d2fb6548ec6d44c8d20a8bdb0a46a6d17ca484e0295132f36bed91da479ea48d907212a21608f1e4c6bd9a588f4f2920c3ef1e3964d6b47bd48f4e213167ad50997af6e20ead15dabd05012a01308f3a0f) (d 137 (uB 0x479b290) (d 126 qvh (d 13 (uSI 0x20f1091c1d023fb52238c24f048f021a1cfa833c9e3) (d 104 (wnW 0x17189e05c8e409f4a4711232aeac0bd3c8205ac359205021f915991cb18153bc1d1c80862182bb5d2b05f396f0625c3f0c7a401d4749bc08e88e8a0b640a0c20d1adacfd62b15a5c6e25158951cba02811ce9e5cdc34128a15d074e114112c90ce4fb8ac420a689c6923e2910137d23f4ce28aeb0c4a3e308e19f684b02383b7876f08e3260ba4c29da490611c184555e1a19f3124184a69e60586138e9847cc390af8984a7841c48bc917c76f28e84fe7ec29ff330b41aab2608f8b3e2091e8434a3125f8c97e692ff787f808e64e67b0a6e2e679a132c316838db8636e6ed28bf47c1b18616306e924a4c88a6e346685df26bb67258d8b9588e693aaa9451402110b309669feb4054fb93168525f9c97e38768e36ece599b71e0e59953ee9e693af80c2220e34546591fd31479c7c9964bf1477698e736147147768eeba61d3359736fe28e88ef28e314727ecd4819299b03293dea19b170806c2b23891a923105620054d79ebc53dcf4c9f030119add3f52147f216935564e11ea48c4804ebebb471efeb265d40e701cad661acc8b20644113080c81ea148abbb27e368e71d8c55077e79acd0a3808d09ea56f388626159f0b8eb369e269d4002a8816428df8231ade24ac435668909623c95c1702e28c7e5cda7307bde0ed969dbd0b825c0b85f1860e5976ebd38e0eded2264240c1eb787927b0a378b4eddb26409123aa23570c588b42e11d4592772239f3238c424e6ab48f23e40371b413dd3150856d35209ef2de029277930405ff0bfe96614f3f779dc9624a746e5b8c410973c8a429e653614827893c6dc7104c31de4136826573caffebf9965104c96d8a69edc66ce216934544e11e3ec1188f5f2332f6ac4099760e080b586b06a59c669eda0ed1c7693794e5342b9b3556afd82accb8bf5b6535ad2b744088d91b6b0228f16cd45bcfa6989210035564191e6bf1bf1f456fe11f847f18fe225ce444ee745112e7643ce8adfc15bf8d7e4dccba2a10f3a6be3d144825e13ab96d6343c193fc10cfa1e87758556613a21ba06dacca7b50ed5a75a2eb41d69bad32b7fa939f083809f0a1dab3e3cfeb0a7b6b181421eb345c6511ed53c13a7531b13f47e7f6521a2fe1dd88fe489dea15961432e36066af64ff18248174d3ca7b30770a066fd1c12edd8c5d85d8a52be15f8af98e8e3c299232664af857d4306654d19a53154c1b3fa22814343c598313a6cccabf829330d35f762af857ed7249c573a69f4d3c509510939a271f08f16fc9adca9d6fc5f8e25677e1eb6edbd7e4b10251d2b135b79be16e25662dc9eccabda6f3173c71832740338e5686145a6d57b1e6f38d2ae6dd122de672b4f57b5bcd0b492a62308f2ec9ed3c3c93d5c222be17c44720527a5ca62f1ca2d960a46e4a69e73a7451607c94251a8c4aebe22b74193d3ec30729aa518c8f5b95bf4dbefd993aac8388adf0b7d4e02c913a2c96d82d8138a678ae3322da2de67c111621611b1990c724f11b14317123c98adfae5c44f96e44e9f9930a41aa62048f5abe8fed1e2a282f0a6bcc1aa2f8a36b60a16b64f2374532351466c2ced17b715e9796a953ea2420c435442a11f0239775be8f2eb1328598f23c2859395743d4c9acd0b8c7b3e87efd134145a312bed3b1e539f8f0a27b08e7e2628f40f07292a41948f5a75491c7d5f4778dd6ed7328afc2fd44be477d429970c448e6e0527dc2e52f481702c902814094ca25240afe1c6edf718af07bd10f6d74838e552703a99a1275ca24f39183e28e507078b0e907982a021077e83bd8b00207f0dcbf1fdddf4e53f04f41c9fa46381fe327d3d3c7e79c544c8382ecb72a4701b44a8012c168b259563f27c4f0c3b7fc5fc73fdaf1526c2f8b35f3c6a8bf144be978b02f31ecbd91d23f4b38223567636abefc57d2f92223367e473ec6041c868946323cfff3783891c1d0254a469112c4a65238e40339e9c4fe9e4f084102687c3a23df502f33fb47e239538b25f85f8b111a3db08e08cc197c91c293c4608ea5eac6014c82ceebf1683f05f8a56169783161f75afe82442347c7e76286ce24866cc2daf87c1a3938a2dc88d52a2a07a218e93ea086bde28d44f28640a9f0281c8f738a7d460e535463011f1ce9eb394d893bb5d12d3c7226f4662320e9e1d3c0c8170104bc7433237703218e26570d6ce50ee993787332e525b04deb25e6504e9651173338b390b8ba79194e93fc74f2e4fca30b41a2b2548f78478b953133808d5d5f677c2bd24e5df0cca3bc1de1982ca809115f19963782bcadf03b25b84c624e0674f5bc24eac585bb2dd1d776bbb3bc089667499c2be7cb76140354a4211f7e17e7f393e478c11e631fea2a114946474788c6f65c5738c1727de11858561ae6b91e9f14ef555fabd234fae62d3de36467f3d789554957170d216989892585222f75194f28aa7c13127dcde5c544d1c62e933e260a035442911f7e17e7f393e478c2ce631fea2a114946474788c6f65c5738c1727de11858561ae6b93d4e54f7555fabd234fae62d3de5c8440238efea47c93f81b710be38bcb719d2d2f3a440448081dff077fd180b74b5080932f1a5a2b853988c88132e38bc7ce82993316a518c79d0c5e34f9e4883910328d88f991f126e277ff3bf308e74b48c5b18b4f91061cb34565711e3beafa9703e47dc783b6b2b4556a2f05e2b4b2b5995b164b8c2927014e688594fd11a28ee1c338475f6becbc56d8f54e05c5fa599f386100354c3a11ebe81c0f91f3de2fea9ae351f014a20894a723e2998f0beefd0ba8f3c61dd3d7c719263904ed1eceafb5f34e8151cbc0bb536773e10035483791e383fc5dd2a54979a34ea54a3528a5a149f4291788d1fd79a6fa9f461bbcf37d3389078cf2771677662e97fd6e94d8a6898288f23179ba862e4d1e2579d10592ef15ff578270bfe1d09d0f4420cb448e9bf20c66c5348f66136662f3fa263fbbee4fe1774a954a34ea54a3528a5a149f4291788d23e92f57a9f461a3af9c7ae5e5ed61e4e9e422e2fe3b3e202fcf8093df8f5667c38e419af8a3e18672fe621b9e55) (wnW 0x4723cf87d09f47f3717f878b9de1a8f91f067a4634671e53268b687255e9dc89394c3bdcfaa6816a86a6a57331f062ff6fa0784149510c647c8339158e52566d2e2153aa744ea1006afe7535bed92e5089ab210d6d368b0214971099d9192335d14cee436320133a6cf4220c4200688c6c23de0fe3137d1e353c4ec12aaf756b0b590c0b501936e7fa8004da1564f1685cb2bd8709f182f6a5387802479065f8056bd137cf318a3f805f477a6c262307afd53e13e520435fb9ad08e662b178fc164f278f86c74f26731d8c0ae114fe795cc87998ab1b972202d02cba464df397313b1af36b98b7cf4a240dd8dd8244b19f7a662c12ed8c9bc69fa98a8f6ade3769ce316f54906702957f4fd0ff8fd4e91a91936ed12099afbcfd1e14025504611f147a41211161734a3139e3f2f1aaf9955fdf1fcec720d47f9dc72b1c9ad92cfd3e566d80ec19228ed7cac478e23f3a2c144a9f71caeb1931dc7144082c94c36dc4de4267b864b79378612ce6caaf9d57c4a9e28e0f922198364c0386555f4fcf7071be220d354e5e11f2283711671e0b64ce43e57e264e2e3c2b9a4fa327700f16c1440d8233cf0bd80768656df29bca9f8237893e0abd3de3c24f96a1251297654fe9eb7b9fb9bd01ec7a5d4fc9db90b41aa72448f15343a0514a80322f7d811847af88cb26b4c268b242310e51ac1ac0d49383fcab28e591c2b0a1e38c9701865815e1a2c0592052a424b8cb0947446c464584d60228e9f6080a39f2e15390901aaa2288f128318c4506054be282e7ebeae3a5300aacaeaf385c80423294c06cd10b38abe1c84432e9b0601a9e1448f50e14a73abf816fd91520a2718f382685a788f3db128f39a77193efa35d818eccfd3b8f4e87c697b3cb30438f4e85e7b6257dfb076c4576a263115b653cb34c6206508728494a73a53a035d54a659670081aff9663ff810f69aa72d48f1c61c61705a858a63ae72ef579071f5964161de12aa749f36ce88b0473a405035448b13257aaa06e5df36115a54584bbc5853bcaa826200fbec1efb4f9b4ac875516590c493272348f23a337546faa88c4748e516ad2388e59823b561e8e4d4de2a51d3b57c0ed513759e1752a57051cb54fef8f107212a51788f5f1e85e97c4fa6fde0de3f6f566f724cb0a8bf96f0f64fb06f3628e57cb01781181ded27630721b1c1448f5e3781e5b6be5b17d7726d2126c713fee8d826becc256102739be3ca79f17c9f2ecf12b09d2b8952561765c856260bdf584d90701aa71b08f1e5b230caaf10e12ece2767843847cfa6c3680178fbe8b7034a79333de4da1e47ab41c23d88c04a77905ddc91d9e4dd39b33155f90f09312a41c88f3a9d2a3486778e6043a8a1380152d038367f080040a3150b88f4bfc4f23be4b89c71f45e6699f19f1990a46cd330f7227549c364b728b881a742117a0f869380582e5a11a468bff3fc4d9f298be467c735b381e127254c3c91f7a3f6bcfd72b85e2e69af17d56820a8b8a4fa0ba688d23d76c574b9ab7461e44e27)))))))) (uEI 0x1f1864783de3fdb4c53cb4382886083f2c16613f6893cf67461))))))) (uG 0x5e251065e50)) (wnW 0xc527e384093c408ef86f8980248127d031c36df0053df1724fa90618a91290919051180c095f7db0d1596ea462b9fef62b127f0c7e127c379df8df905124f97039c38defc02c3f7e5ca9efc02b2fc4a524741540a2ad03d4ad32707923c3bf1bc3b7a94a4c8d13382968ec42d356171f06ab05c70b1122f822fa7d8171e8246c62850429ea4612085122f927aeacbfab1a495250b22b35589ac4562258222feb1a1214f0b51d25f11771bbe25786ee49129f0a7e6e06eeb82924b6ca7def453e97975f4f9057ce2ac53eb84e4879f85207e47d14fb64979b586b5f903cd48d72b9529d7e9e140e0fa63ec49be09be97c0fa743847de5e814cc86e75c1e849be6845ad1e37143714528529f671a0da11a28c44dfc3ef24cbfa712931ce4f26d777e12be0dde3a44a7e0a7e9040ddf42c474e5dc134c9469dc4a7e44a33e317431759061cbd26fe0d20fe27e453fc3a7252bfd703b0c816b11d24f7a0f)))) (wnW 0x3c970e487189b104b88817129cbf24bc1f1fe1fc62069025ec1990f8d41d87f4fe2fd0e60da7c4e678d68e518a114e28a21fec43e6f10e0b53e9c4b08c56bb767bbf3bb814e34f853e2b304281bba816325a376088853e94f8a9e8732ce14f0ef11ac4b3593c5a7069cda7134c69f692d25726ed3e7798e167dc9f92e4f08ce2467e08cfcbc2011d082e4f600e20963f36bdb20467e01d4c8cfcc8521d6cce3a1e33d206325d18b9d839d9b9d89ce8919fef9b4fb75bb3d096c8905638804e4e4390280570204395b77e257c3778a7253f0a7e8289bbcb82c925cb85414fc088794fdac27e596593e09ad0804e1e0cea1e7761564aa4a7e6c92fbdf05ba43124a787223d68f07e3602cc2ac2527e080c1278611df0df229024fa06386d3e00a73e2a4ce1e01eb0650646424622861e2c2afbed8682ade1e01e7e6463257e0e3ff47aa6b54cba3f83f4e0e8f8aa6275fc1d7f4e8c0e8fd04e2553d1ff3c8600ecc843927e23fd5c4f009e07fe4ffc65387ff194e849c727ad53573aff8aa7c076de27804f1bff3f0e59a2325c8f7fe8e6597996afbf992c17df26593cfe1e7f97d82fbeb81724cbe3fe3ead80463fad917e47fab1f007c07fe9ff972e3ff972e3cff862e71797996acf3fb64cbd3846dc7c01f03dff9f0e592242648f1728149fa4b07e52fe095c12f87e23fe07fcff019304bec3990fcd618c07fcb121ff3988b7e3d93ddb06c690ad93f2b8ffe21f8a44785b4fb615a237d6eace5f8276097a1fe07f98404b825ec3321f2b11fe5321fe7524c5f33fe497da80e88a2c9280b19c7fe21f202ad3ee8aa230d5e6f42981bca4fe085e093e0de3bf0df88a420e049fa071c3a14c77e21d2df8b4134e7f41fb3482404f82d223491bcafbf6c3a12c8d221547a4046823b54e0e9b778f7f87f3e8fe1fd3828f9ffa497921ad4573c8cfebe8febc16499d79fdbf9f7bb28c97991329f814f1fab9c1f82f704bebfc3fc50c284097d83990fc571ff1712ff1463bc99499287c1612d14443ffa93810fc212573ba482498b18ce97ad5275f4f857bc1f4e3e8955e0aaf217993e9dbb3371e862e0aaf074044f455790d34844e9e35f9f8f5e87af4f91f27d3ce054338b322abf1b8fbef8c73a5d105693f1fc127dbe37c98124f2e0670c5d846f8050fdf2e45fbe3ef89f1291234145640e103b0277c6f0c4e1d6d48c091728f6c18a0bb103893f0fe049eb7c37c4c0124093e818e1ab086fa6f8b7a903abbd81039b42b424f12317343efb61a43add3cc593fc45e84bf06fc12f0ac7f87f116068097b06643f7f4fe2fd4eab8c03a32ca5927324aacc4821012210bfb10fceb416b7a712c23150e551a47b1082e022b2510e47ca4d028270904229fcc44bf060c12f0307f87f14224bd83321f5587f0027fc6017e5a2d29c5389418451857fec43e0e5ba812c229a4f2fe0c1c12f8191ff0ff136125f60e643f4f43fc00cffc604bf2e8b65205204a2612a32832bfec43f0756ea225a22dcef27e0c1c1278811df0df130124fa06386ac21be00a7be2e45fdf1fbe13e1290919051ff7db0d0156ea4629cde333f8e46333d5478a8f2a24733c4c11c00999bb17905151e16b55478a8f25ac5f51e3ef5c9eb9067119d24d88751e3737626b5ab619c1e1cc25343a91eb02092a03b4e39)))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r73,r74⟩,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,⟨r80,r81⟩⟩⟩⟩,⟨⟨⟨r82,r83⟩,⟨r84,r85⟩⟩,⟨⟨r86,r87⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩,⟨⟨⟨⟨r91,r92⟩,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,⟨r98,r99⟩⟩⟩⟩,⟨⟨⟨r100,r101⟩,⟨r102,r103⟩⟩,⟨⟨r104,r105⟩,⟨r106,⟨r107,r108⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r109,r110⟩,⟨r111,r112⟩⟩,⟨⟨r113,r114⟩,⟨r115,⟨r116,r117⟩⟩⟩⟩,⟨⟨⟨r118,r119⟩,⟨r120,r121⟩⟩,⟨⟨r122,r123⟩,⟨r124,⟨r125,r126⟩⟩⟩⟩⟩,⟨⟨⟨⟨r127,r128⟩,⟨r129,r130⟩⟩,⟨⟨r131,r132⟩,⟨r133,⟨r134,r135⟩⟩⟩⟩,⟨⟨⟨r136,r137⟩,⟨r138,⟨r139,r140⟩⟩⟩,⟨⟨r141,r142⟩,⟨r143,⟨r144,r145⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def zIL:=tree85 d (fun i=>[qOE,qv1,xeS].getD i qOE) (rL8 [(uM),((fun t=>jU (t%268435456) (t >>> 28))),(uT8),(uWl),(uHO),(uMu),(uX5),(uKR),(uPU),(uNZ),(uGf),(uRo),(uTW),(uLT),(uMv),(uRm),(uB),(uE),(uJv),(uA9),(uUK),(uGx),(uRT),(uJK),(uXf),(s 3 16 34),(uDQ),(uAt)] (uM)).get (uM) 7 2 5
theorem uCnL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48:ℤ}
 (r0:wdV x27 x9)
 (r1:wqZ x29 x9 x44 x27)
 (r2:wiO x34 x44 x9 x7)
 (r3:bZx x34 x44 x9 x7)
 (r4:weu x34 x21)
 (r5:wdV x34 x21)
 (r6:wzr x36 x27)
 (r7:wyq x36 x27 x7 x24)
 (r8:wye x37 x7 x36)
 (r9:woR x38 x48 x2 x23 x3)
 (r10:wpJ x23 x28)
 (r11:we7 x7 x10)
 (r12:web x7 x10)
 (r13:woy x2 x3 x11)
 (r14:web x4 x12)
 (r15:web x5 x13)
 (r16:whw x22 x47 x14)
 (r17:we7 x23 x15)
 (r18:zqa x23 x16)
 (r19:qna x23 x48 x17)
 (r20:0<=3+x42+x3+x48+4*x18)
 (r21:qik x30 x17 x48)
 (r22:qik x30 x18 x48)
 (r23:0<=x31+x40)
 (r24:0<=3+(-1)*x40+x3+x48+4*x19)
 (r25:weu x7 x20)
 (r26:wdV x7 x20)
 (r27:wdf x32 x20)
 (r28:xmM x32 x20 x9)
 (r29:0<=x33)
 (r30:zMj x33 x7 x32)
 (r31:whw x35 x39 x47)
 (r32:qeX x35 x33 x39 x47)
 (r33:0<=x7)
 (r34:0<=1+x24)
 (r35:wik x7 x24 x39 x46)
 (r36:wed x44 x39 x22)
 (r37:0<=x27)
 (r38:wdV x27 x44)
 (r39:wwq x9 x25)
 (r40:wgY x46)
 (r41:0<=x0)
 (r42:0<=1+(-1)*x0)
 (r43:0<=x48)
 (r44:who x39 x8 x0)
 (r45:wiS x39 x8 x0)
 (r46:wed x1 x8 x23)
 (r47:zkw x44 x27 x9 x7 x2)
 (r48:whw x29 x7 x2)
 (r49:whN x39 x22 x7 x2 x21 x1)
 (r50:wdf x41 x37)
 (r51:wiF x41 x3)
 (r52:wkO x42 x38)
 (r53:0<=x23)
 (r54:wdH x0 x28)
 (r55:0<=3+x3+x25)
 (r56:0<=x47)
 (r57:wnn x4 x25 x7 x2)
 (r58:wqo x4 x25 x7 x2)
 (r59:wlJ x5 x39 x22 x26 x7 x2)
 (r60:zbh x6 x39 x22 x47 x7 x2)
 (r61:wh8 x4 x5)
 (r62:wsp x2 x3 x11)
 (r63:qmf x22 x47 x6 x4 x12 x45)
 (r64:qmf x22 x47 x6 x4 x13 x45)
 (r65:wgw x14 x45)
 (r66:0<=209+74*x25+(-8)*x26+(-92)*x42+38*x8+6*x39+48*x10+50*x47+(-3)*x2+25*x45)
 (r67:wdV x23 x15)
 (r68:zAf x16 x43)
 (r69:wdH x43 x30)
 (r70:wdH x42 x31)
 (r71:qik x43 x19 x48)
 (r72:0<=1+x39+2*x47)
 (r73:qIE x27 x8 x23 x47 x7 x35)
 (r74:0<=-5+(-1)*x25+2*x42+(-1)*x39+(-2)*x10+(-2)*x47+(-1)*x45+(-1)*x43)
 (r75:bZV x16)
 (r76:bZV x10)
 (r77:wmN x21)
 (r78:zhZ x7 x33)
 (r79:(0<=-3+(-1)*x3+(-1)*x23+x48+(-1)*x44+(-1)*x25+x42\/0<=2+x3+x23+(-1)*x48+x44+x25+(-1)*x42))
 (r80:qTh x23 x16 x15)
 (r81:zga x8)
 (r82:(0<=-9+(-1)*x3+(-2)*x47+x48+(-1)*x17+(-1)*x39+2*x9+(-3)*x25+(-1)*x45+3*x42+(-1)*x10+x16+(-1)*x27\/0<=8+x3+2*x47+(-1)*x48+x17+x39+(-2)*x9+3*x25+x45+(-3)*x42+x10+(-1)*x16+x27))
 (r83:(0<=-2+x15+(-1)*x48+(-2)*x17\/0<=1+(-1)*x15+x48+2*x17))
 (r84:(0<=-9+(-1)*x3+(-1)*x7+(-2)*x47+3*x42+2*x48+(-1)*x18+2*x17+(-1)*x39+(-1)*x45+(-2)*x25+(-1)*x16+(-1)*x43+x23+(-1)*x27\/0<=8+x3+x7+2*x47+(-3)*x42+(-2)*x48+x18+(-2)*x17+x39+x45+2*x25+x16+x43+(-1)*x23+x27))
 (r85:(0<=-9+(-1)*x27+(-1)*x3+(-2)*x47+2*x17+2*x48+(-1)*x19+(-1)*x39+(-1)*x45+(-2)*x25+3*x42+(-1)*x10+(-1)*x16+(-1)*x43+x23\/0<=8+x27+x3+2*x47+(-2)*x17+(-2)*x48+x19+x39+x45+2*x25+(-3)*x42+x10+x16+x43+(-1)*x23))
 (r86:(0<=-4+2*x17+2*x48+(-1)*x39+x14+(-1)*x45+2*x16+(-2)*x43+2*x19+(-1)*x10+2*x42+(-1)*x23+(-2)*x47+(-1)*x25\/0<=3+(-2)*x17+(-2)*x48+x39+(-1)*x14+x45+(-2)*x16+2*x43+(-2)*x19+x10+(-2)*x42+x23+2*x47+x25))
 (r87:(0<=-2+x7+(-2)*x10+2*x11+(-1)*x22+(-1)*x8+x23+(-1)*x15+(-1)*x16+(-1)*x48\/0<=1+(-1)*x7+2*x10+(-2)*x11+x22+x8+(-1)*x23+x15+x16+x48))
 : False := by
 exact Gap74.uci (jYP x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48)
  (efAa (l (q (jVm~jV6))) (l (o (q (jVd~jVC)) (q (jVd~wpz~jVX)))) (l (q (a (a (wf0~wpz) (v 9)) (v 7)))) (l (o zRt (q (whp~woz~jVC~jVF)))) (l (q (qoN~wlH))) (l (q (whp~wrk))) (l (q (Vp0~qMU))) (l (o (q (XaC~quT)) (q (a (a (FiV~wvm) (v 7)) jVp)))) (l (o (q (a XmP (v 7))) (q Xl1))) (l (o (q (wip~woj~jVH)) (q (wip~jVR~jVP)))) (l (o ziO xRS)) (l (q (a (v 7) wfP))) (l (q (zBD~wgg))) (l (q (zG0~qXG))) (l (q (qUL~wgF))) VaZ (l (q (qEW~wrs~wiA))) (l (q (jVU~wiq))) (l (q (xiv~zeU))) (l (q (xiv~wkz~zkq))) (l (q (a (a (a (a (k 3) whZ) (v 3)) wkz) zEo))) (l (q (jVa~zid~qpK))) (l (q (jVa~zMR~qpK))) (l (q (jVt~wh6))) (l (q (a (a (a (a (k 3) wkY) (v 3)) wkz) qnR))) (l (q (a (a (k 1) (v 7)) wlS))) (l (q (jVF~woT))) (l (q (jV5~jVS))) (l (o (q (jV3~jVl)) (q (qUS~jVC)))) zgQ (l (q (zTL~jVF~jV5))) (l (q (Xix~wgW~qTq))) (l (o (q (wgN~jV4)) (q (qMI~wjc~xYr)))) xuK (l (q qgE)) (l (q (jVF~jVp~zPE~wps))) (l (q (wpz~wgW~woi))) zfE (l (q (jVm~que))) (l (q (a (a (k 2) wgb) jVv))) (l (q (a (k 1) wtB))) wmc ws5 VFp (l (q (wgW~wgA~jVj))) (l (q (a (wjc~wf8) (v 0)))) (l (q (a (a jVe (v 8)) wmX))) (l (o (q (woz~jVm~jVC)) (q (jV2~woz~jVm~jVF~jV8)))) (l (q (a (a xsA (v 7)) jV7))) (l (q (a (a (a (a (wjc~jVb) (v 7)) (v 2)) jVW) (v 1)))) (l (q jXH)) (l (q (Fb8~wmg))) (l jV3v) wv8 Xmq (l (q (qHn~jVv))) VMA (l (q (wkl~jV9~wi5~wmr))) (l (q (wi6~jVv~wiD~wtK))) (l (q (wlU~wjc~wlj~jVV~wi5~wmr))) (l (q (jVQ~wgW~jVO~wrs~jVF~jVH))) xpZ (l (q (zQs~qKu))) (l (q (jV3w~wgT~wlk))) (l (q (jV3w~wir~wlk))) (l (q (wiI~wlk))) (l (q (a (a (a (a (a (a (a (a (a (k 209) (m 74 jVv)) xQo) (m (-92) whZ)) (m 38 (v 8))) (m 6 wgW)) (m 48 jVB)) (m 50 wrs)) zxP) (m 25 wlk)))) (l (q (jVR~whX))) (l (q (zlh~wlm))) (l (q (wlm~jVy))) (l (q (whZ~jV1))) (l (q (wlm~qew~qpK))) (l (q (xRC~qTq))) (l (o zrk (q (a (a (a (wf8~qfs~qTq) (v 7)) jVm) whJ)))) (l (q (wpB~jV9~zuL~wjc~wfP~xYr~wok~wpe))) zSb zSG (l (o xw7 zpZ)) (l (o (q (zQS~jV4)) (q (jVF~jV0)))) (l (o (q (wh7~jVP~jVR~wkz~wpz~jV9~whZ)) (q (a (a (a (a (a (a (k 2) (v 3)) jVU) woj) woz) jVv) wjH)))) (l (o (q (xMk~wjk~jVo)) (q (qnb~wiR~jVM)))) (l (o (q (v 8)) (q zj1))) (l (o (q (a (a (a (a (zfw~jVP~xYr~wkz~jVg~wjc~jV6~xvP~wok) (m 3 whZ)) jVD) jVc) jVm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (k 8) (v 3)) qTq) woj) jVT) wgW) wgb) xMp) wlk) FTm) jVB) jVr) jVX)))) (l (o (q (jC0~woj~wjq)) (q (zDE~wkz~wkN)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (zfw~jVP~jVF~xYr) (m 3 whZ)) qw1) jVn) wkN) wjc) wok) wzA) jVr) wpe) jVU) jVm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 8) (v 3)) (v 7)) qTq) FTm) qpK) jVZ) wjq) wgW) wlk) zco) jVc) wlm) jVR) jVX)))) (l (o (q (a (a (a (a (a (zfw~jVm~jVP~xYr~wkN~qw1~jVi~wjc~wok~wzA) (m 3 whZ)) jVD) jVr) wpe) jVU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 8) jVX) (v 3)) qTq) wjq) qpK) jVh) wgW) wlk) zco) FTm) jVB) jVc) wlm) jVR)))) (l (o (q (wmT~wkN~qw1~wjc~jVK~wok~wiR~xWO~wj7~jVD~zuL~jVR~xYr~jV9)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) wjq) qpK) wgW) jVq) wlk) wjk) qpv) wj6) jVB) qWA) jVU) qTq) jVv)))) (l (o (q (jLF~wfP~wgh~jVb~jVA~jVU~jVo~jVr~woj)) (q (a (a (a (a (a (zBD~wgg~wf1~jVO) (v 8)) jVR) jVM) jVc) wkz)))))
  (d 61 (zIL 0x4b340908490708bc22cb91680bc70dc0b21c8c3c5f05f16162f25243273502cc778e116e17c58a848d88c5e8130bc4c39aff0d7e3dc99afd03821787f59707f03f28b042f3368f7e24024152d63d63c2147d2c214214bddf90bc3fa1ea3df8900903e3427a61e6bfe1afe7bc99afe83c10be3fd25c3fc1fc0cc90be7ad1efe5d05d10a5f0c7f0c7e42c78a5e42c42cfbdf90be3fd1ed1efe5d05d0dd2c06a49100f01e2bc29aff0d7e3dc04c79afd03821787f59707f03f28b39b18f27bf120120a96b1e7e96bb61ee9eecc85e1fd14fdc783df8900903e3223cc33f30fc30f1c49987a0638c1fab707e07c9d99b467e20040522af55e93911ee29c59f183f4ae49c19f880100f8b27e228d7fc35fc7bc04e3cd7f40f042f87fa25c1fe07f019a7ac63e4f7f1740ba2a5d63e7e975db87bd3decc85f0ff453fb8f83dfc5d02e86d4b01aa243e3b07cc19fe61fe187e71c9987e83c0e3e3fd25c3fc1fc0cd52d19fe530531091f0bdf0bde9891e7f1d71d98e3e3fd57ca7c19fe530530dc8c0d66e21c22f08b262645a02f1c3702c87230f17c17c5858bc9490c9cac0db1de3845b85f16163e2317a2f08b2b1322d009e1c2b8b00e430fbc5e0b058ba4924191d10b1cf0e1b55e0b058f8884e8bc22cb916804f0e15c58072187de2f0582c5d24920c06075b239e1c36abc1646208fee786e65cdcd062de268907842a1b94b13ef1f841de6110d81b06e88a63b789a244777938902e24f093521e49a0130f0c2f1c071b1bcfc9492020450fb0e61e1846366125252c2007a2a622900e0e1f) (zIL 0x4c4b34090849072c649f0939724e82273c97c720f53a1be0df1b0d8bcaa504944c6091c23ce792521be362e090d851894e8a81e80bc29414d595545c727d3e31efd5e44553d1b1e4db44d88c28d10430f904d976c9ce1aeff1e57b63c7c367944dc19f47650be7d08bd34323e9fa73e8a13d386baf3d5f0100025f05df009085e123be000364ef860640c2c66402320413427a23de00578057845aa47a2604d6eb2004d004d2036eef80ef8ac001724607f27a21de005780578e4467d10c3cc5b5b8c598563ee26505840000083184f7e4fb6df8dc374e490440d6350a0656158d07f08c24026c3edbf1b86ef849c8d10cc1f5c3f07fc7fb0843dec7b139a2fca641061c787c9ea128baaf8b85d28917baa4817e8ffe3f5e30a1dd1715f170bbe12623423087d6cf8e0712c3ef3fcb67c73cfae86f1f9c70b40e29ac87cc528c7fcfcbe7d367c820cbc178831220c4c9caf020cbc35cc8dbdf9c719c72b40e9ee9d56cc4ee3a0830f05e20c488312f87b49109321f448fa7c6979cde318a510c8f1a3d27184619fe1bc5659dbed9b1786aacfc156558d4b5479d2ec9adf6cd9e105143c2d87bfc9a69931ebf8c5909fc9fc2e3a091e91e9f24f49a6b57a8be22c22d241357ae393041f64567f1e98e5a47dccb5788be22c22cf8d18f2bc224fc24f2049927a0630c79f91f5863f7c1b837472b356683024660418030302ff0c7ab124f37c1b8373e2b5f8c3791dfc23be049f4c8efa1702d7c73a4b87385f839916be62d127f3d83d88397c20be105e5ac7872f2d62d6424ffe2d7c73a49a24fe7b07b0df2c07249100fc1ebc7025737786ec524cdda0810f4515e0502e6ca78a429495625891a36c7c3064433e435269190f451329e290a4dbc02d5b8a4d504e565352545737fc457a66f1e3e99d8208c657ba2f29288ae33418411c01c25fedf83f91f9376aae479046e70208d76aae50247d3e929a44c8ae115c66976ebaeed51c8f386249111081f3de6df9614c76c093b56cec0004254b714be8f506ddc5a312ac0003e1b57a97cdcef892ecfd4ac5e5603e01626bf25f1b2987d07d09f9f989f88995c72261ff72e5f6e9629de2987d07d0f85a494d0c21e25ec3eabedde81134666a1e0152c671f3d5a838f95c57134a6134a82e98f41e04fcb12ce710d2ee26e9ba22818f95c5736af812724463607d14f14df29be29be348eb42e13723f964edea9befa6d14de04218ab7c3e50f6e62f3771bb8c14ede3051442a20e901b4f94173481a4126e426e774d8a6db778f73179bb8ddc99bf19bf06a88d312c1ec3cc3b5b8c7984a8663ee267e1204831847bf27cdb7e370dc286a2a28610440d6350b4a561593e1184b810c3b6df8dc373e12724443507d4571bfe22bd3378f1f4a4e7b52c569ba2f3c8ae6686108e01c25fe1bf8fe4fd149d8b4ae479a9697346a5b1695d409c46f22b8457334bb75cf7631691c8f38f54ea33e0abaf2b0dd3c92f0fd68b5d1578f0ab4c03c0c313b63f0fcb0fa92f204e7f8c6a20d4405ae519f85ae409c9b74f1f2cc26fbc2ac0559ba8754662647a04e3f8c6a20d443e1cc24464a07d4fb0f86e1ac406e1dee09b3b5333ea70ec010084010c27c1e5074c41525b08f1cd0e68f70f983dc2a4b5d4a2cc5bea7153976010e3db62ba92c8478e68734f862891190c1f34debd37ac223c1bdcbcaa9baa6e537b10dd6791fa23e9c48afde0fd83f7104d12298d0fc9ec22553a9b9ea6e0d99ec31223f783f60fda747416524423c07f7c02040ad0151ea0d39414d595471e4bef2a2441a9e2937067d5d1f525049a05edf0f57e4e9a0a1e4e44a401e4fcf573cf3f3347af5bc82748031efe99f17d20aeb7762302dcc7e631f93fe9f5fc57715dd4b52a7fdf74cbc87badceb7b5b7ade72603febafe2bb8aeeb8cc6562061c4d190a1e61ac358e184d888d6b133d84809030c23cfc8f939c3be0dc1b8a1314284ce1fd25ec2184b808c326a42706f83706eaa454a54014824443687a3f25e4baa94d68c29547adb1b68430cff979378adf3636b89e2ff07aa40a76da791e02f11be6c6cf8a32f2bdf008102b40547a90804180f0e0c95e6ef86ee092a66ee8504967df2bcd94f94c5317c88697c934c4d31d23ca7892b9c2a19cb34e496b9bb853e5314d2f0bd17016724403607895e6ef86ee49133774141259ebe4bcd94f8a614c2f9860be49a62698d4f90f9230e028439434e496b9bb853e2985345e0bc78cafe9e791dfc23be49e4c8efa0b816be1ce89707382fc0e650f0c5a24fe3d81ec5cba105f082f0431fcb810c08664f527b316be1ce9bb449fc7b03d86dcb01ca244240078731c93c24c90387926804cf0bc701d0d0de0de34345e4a4005062001c8f33c131bc6868f88eef8e49e1260ba243c934026785e380e2e378378d0d179292418a621ccf04c6f1a1a3e21b7b1c93c24d387926804cf0bc701d0d0de0de34345e4a40050102200008f33c131bc69188ace0505893f049f493c8186199f88f9619ef99a9a586f8a58180ad81284081801823f0cd10b7c7e6a226afc1624fc127d24f20618667e23e5867be66a6961be2960602800b61020600608fc33442df1f9a80d00a0aec724f0932e49a0133c2f1c07530f1bcfc94810a020441010450e67876125252e2007a2a622900e0e25b))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩,⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r44,r45⟩,⟨r46,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩,⟨⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,⟨r80,r81⟩⟩⟩,⟨⟨r82,⟨r83,r84⟩⟩,⟨r85,⟨r86,r87⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcf {zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zsec zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs>=0))
 (r37:zHk zT zk zi)
 (r40:zTW zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r43:wkM zg zyy)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r54:wkM zg1 zzd)
 (r56:((zP+zd)>=0))
 (r57:(((zP+zd)%2)=0))
 (r58:qlA zg zi zR zth zm zh zP)
 (r59:qDH zd zg zg1 zP)
 (r60:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))
 (r61:(((zR-zT)%4)=0))
 (r62:(((zR-zT)%8)=0))
 (r64:(((zR-zT)%2)=0))
 (r65:(((zX+zU)%2)=0))
 (r66:((((zg-zyy)-zZz)-(zX%2))<=zv))
 (r67:((((((zg-zyy)-zZz)+zY)-zX)-(zY%2))<=zv))
 (r68:(((zg-zyy)-((zg-zyy)%2))<=zv))
 (r69:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))
 (r72:(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*(za%2)))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))>=0))
 (r74:(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*(za%2)))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))>=0))
 (r76:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*(za%2)))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))>=0))
 (r78:((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*(za%2)))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))>=0))
 (r79:qen zP zd zg zzd zg1 zyy)
 (r81:((zg1%2)=0))
 (r83:((zg1-(zg1%4))<=zsec))
 (r84:zEH ze za zh zo zyy zg)
 (r85:zYa ze zo zd zzd zg1)
 (r86:xwT za zh zo zyy zd zzd zP)
 (r87:(zsec>=(max (((zg1-zzd)-((zg1-zzd)%4))+(2*zzd)) (((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%4))+(2*zzd)))))
 (r88:(zs=(max 0 (-zoPhi2))))
 (r89:qn3 zzd zR zg1 zT zoPhi2)
 (r91:qkf zl zo zg1 zzd zg zyy zR zP zd zoPhi2)
 (r92:((((zoPhi2-zT)-zzd)%2)=0))
 (r93:(zsec>=((((zoPhi2-zT)-zzd)-(((zoPhi2-zT)-zzd)%4))+(2*zzd))))
 (r94:((zd+(2*zzd))>=(-zi)))
 (r95:(((ze+zo)+(2*zyy))>=0))
 (r96:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))
 :0<=(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(4*zi))+(2*zyy))+(1*zv))+(1*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-0+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zdq15:ℤ:=((zP+zd)/2)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq20:ℤ:=((zR-zT)/4)
  let zdq21:ℤ:=((zR-zT)/8)
  let zdq22:ℤ:=((zR-zT)/2)
  let zdq23:ℤ:=((zX+zU)/2)
  let zdq24:ℤ:=((zX)/2)
  let zdq25:ℤ:=((zY)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq29:ℤ:=((zg1)/2)
  let zdq30:ℤ:=((zg1)/4)
  let zdq31:ℤ:=((zg1-zzd)/4)
  let zdq32:ℤ:=((-zs-zT-zzd)/4)
  let zmx33:ℤ:=(max (4*zdq31+2*zzd) (4*zdq32+2*zzd))
  let zmx34:ℤ:=(max (0) (-zoPhi2))
  let zdq35:ℤ:=((zoPhi2-zT-zzd)/2)
  let zdq36:ℤ:=((zoPhi2-zT-zzd)/4)
  let zdq37:ℤ:=((1+za+3*0-3*0)/2)
  let zmx38:ℤ:=(min (zdq37) (zdq1+2*0-0))
  let zmx39:ℤ:=(max (0) (-1+za+zmx38))
  let zmx40:ℤ:=(min (zmx39) (0+zo+2*zyy))
  exact uCnH (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq13) (x13:=zdq15) (x14:=zdq17) (x15:=zdq19) (x16:=zdq20) (x17:=zdq21) (x18:=zdq22) (x19:=zdq23) (x20:=zdq24) (x21:=zdq25) (x22:=zdq26) (x23:=zdq29) (x24:=zdq30) (x25:=zdq31) (x26:=zdq35) (x27:=zdq36) (x28:=zdq37) (x29:=zdq5) (x30:=zg) (x31:=zg1) (x32:=zh) (x33:=zk) (x34:=zl) (x35:=zm) (x36:=zmx12) (x37:=zmx16) (x38:=zmx18) (x39:=zmx2) (x40:=zmx3) (x41:=zmx33) (x42:=zmx34) (x43:=zmx38) (x44:=zmx39) (x45:=zmx4) (x46:=zmx40) (x47:=zmx6) (x48:=zmx7) (x49:=zmx8) (x50:=zo) (x51:=zoPhi2) (x52:=zpi) (x53:=zs) (x54:=zsec) (x55:=zth) (x56:=zv) (x57:=zy) (x58:=zyy) (x59:=zzd)
   wn2
   om5
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zas
   zjt
   zaL
   zkI
   zaD
   woX
   xHa
   xzH
   qxH
   qt8
   zXq
   zhH
   wxG
   wxy
   wvp
   zaI
   wtt
   om2
   om0
   wzY
   wpE
   wyp
   zXq
   om2
   om0
   om2
   om0
   wyp
   wlI
   om2
   wn4
   wsU
   wzY
   zpE
   xnx
   zJQ
   zmu
   (by clear * -;omega)
   qYt
   jbP
   jJ3
   jxY
   jc9
   xYT
   jgh
   jp7
   (by clear * -;omega)
   joi
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wyN r37)
   (qHX r40)
   (zsV r41)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wsB r48)
   (wsd r49)
   (wpK r54)
   (zkQ r56)
   (by clear*-r57;omega)
   (juu r57)
   (wx8 r58)
   (wuo r59)
   (zqv r60)
   (xur r61)
   (zg0 r61)
   (xJ3 r62)
   (wsy r62)
   (jEK r64)
   (zfZ r64)
   (by clear*-r65;omega)
   (juu r65)
   (zOL r66)
   (xgQ r67)
   (wut r68)
   (by clear*-r69;omega)
   (by clear*-r72;omega)
   (jxk r74)
   (by clear*-r78;omega)
   (zkJ r79)
   (zKi r79)
   (jjd r81)
   (ww9 r81)
   (zhI r83)
   (qxn r84)
   (jHz r85)
   (xoI r87)
   (zBt r88)
   (zkZ r88)
   (zsK r89)
   (qrG r91)
   (by clear*-r92;omega)
   (by clear*-r92;omega)
   (xie r93)
   (qaI r94)
   (by clear*-r95;omega)
   (jfP r96)
   (by clear*-no;omega)
   zd6
   (by clear * -;omega)
   om6
   om6
   wy4
   (by clear * -;omega)
   (by clear * -;omega)
   zL8
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq20:ℤ:=((zR-zT)/4)
  let zdq21:ℤ:=((zR-zT)/8)
  let zdq24:ℤ:=((zX)/2)
  let zdq25:ℤ:=((zY)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq29:ℤ:=((zg1)/2)
  let zdq30:ℤ:=((zg1)/4)
  let zdq31:ℤ:=((zg1-zzd)/4)
  let zdq32:ℤ:=((-zs-zT-zzd)/4)
  let zmx33:ℤ:=(max (4*zdq31+2*zzd) (4*zdq32+2*zzd))
  let zmx34:ℤ:=(max (0) (-zoPhi2))
  let zdq36:ℤ:=((zoPhi2-zT-zzd)/4)
  let zdq37:ℤ:=((1+za+3*1-3*0)/2)
  let zmx38:ℤ:=(min (zdq37) (zdq1+2*1-0))
  let zmx39:ℤ:=(max (0) (-1+za+zmx38))
  let zmx40:ℤ:=(min (zmx39) (1+zo+2*zyy))
  exact uCnI (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq1) (x13:=zdq13) (x14:=zdq17) (x15:=zdq19) (x16:=zdq20) (x17:=zdq21) (x18:=zdq24) (x19:=zdq25) (x20:=zdq26) (x21:=zdq29) (x22:=zdq30) (x23:=zdq31) (x24:=zdq32) (x25:=zdq36) (x26:=zdq37) (x27:=zdq5) (x28:=zg) (x29:=zg1) (x30:=zh) (x31:=zk) (x32:=zl) (x33:=zm) (x34:=zmx10) (x35:=zmx11) (x36:=zmx12) (x37:=zmx16) (x38:=zmx18) (x39:=zmx2) (x40:=zmx3) (x41:=zmx33) (x42:=zmx34) (x43:=zmx38) (x44:=zmx39) (x45:=zmx4) (x46:=zmx40) (x47:=zmx6) (x48:=zmx7) (x49:=zmx9) (x50:=zo) (x51:=zoPhi2) (x52:=zpi) (x53:=zs) (x54:=zsec) (x55:=zth) (x56:=zv) (x57:=zy) (x58:=zyy) (x59:=zzd)
   qcq
   om5
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wug
   wuf
   zdj
   wrx
   wqM
   wrx
   wqM
   zkA
   zjD
   ziP
   zhH
   wxG
   wxy
   wvp
   zaI
   wtt
   om2
   om0
   wzY
   wpE
   om0
   om0
   wlI
   om2
   wsU
   zpE
   xuP
   xnx
   xwQ
   zJQ
   zmu
   qYt
   qgN
   qmn
   qii
   qls
   qif
   qlK
   qkh
   (qKP r4)
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   r28
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   r32
   (wyN r37)
   (zjg r40)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wpK r54)
   (zkQ r56)
   (wx8 r58)
   (zqv r60)
   (zg0 r61)
   (wsy r62)
   (zOL r66)
   (xgQ r67)
   (wut r68)
   (jxk r74)
   (zkJ r79)
   (ww9 r81)
   (zhI r83)
   (xoI r87)
   (zBt r88)
   (zkZ r88)
   (zsK r89)
   (qrG r91)
   (xie r93)
   (qaI r94)
   (qsM r96)
   (by clear*-no;omega)
   qwH
   zd6
   zQ2
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jI0
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zmx18:ℤ:=(min (zg) (zg1))
  let zdq19:ℤ:=((za)/2)
  let zdq20:ℤ:=((zR-zT)/4)
  let zdq24:ℤ:=((zX)/2)
  let zdq25:ℤ:=((zY)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq29:ℤ:=((zg1)/2)
  let zdq30:ℤ:=((zg1)/4)
  let zdq31:ℤ:=((zg1-zzd)/4)
  let zdq32:ℤ:=((-zs-zT-zzd)/4)
  let zmx33:ℤ:=(max (4*zdq31+2*zzd) (4*zdq32+2*zzd))
  let zmx34:ℤ:=(max (0) (-zoPhi2))
  let zdq36:ℤ:=((zoPhi2-zT-zzd)/4)
  let zdq37:ℤ:=((1+za+3*1-3*0)/2)
  let zmx38:ℤ:=(min (zdq37) (zdq1+2*1-0))
  let zmx39:ℤ:=(max (0) (-1+za+zmx38))
  let zmx40:ℤ:=(min (zmx39) (1+zo+2*zyy))
  exact uCnJ (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq13) (x13:=zdq17) (x14:=zdq19) (x15:=zdq20) (x16:=zdq24) (x17:=zdq25) (x18:=zdq26) (x19:=zdq29) (x20:=zdq30) (x21:=zdq31) (x22:=zdq32) (x23:=zdq36) (x24:=zdq37) (x25:=zdq5) (x26:=zg) (x27:=zg1) (x28:=zh) (x29:=zk) (x30:=zl) (x31:=zm) (x32:=zmx10) (x33:=zmx11) (x34:=zmx12) (x35:=zmx16) (x36:=zmx18) (x37:=zmx2) (x38:=zmx33) (x39:=zmx34) (x40:=zmx38) (x41:=zmx39) (x42:=zmx4) (x43:=zmx40) (x44:=zmx6) (x45:=zmx7) (x46:=zo) (x47:=zoPhi2) (x48:=zpi) (x49:=zs) (x50:=zsec) (x51:=zth) (x52:=zv) (x53:=zy) (x54:=zyy) (x55:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wnx
   wjO
   wjP
   zgi
   zha
   zki
   zdr
   wqV
   zde
   wrx
   wqM
   wrx
   wqM
   zkA
   zzX
   zjD
   ziP
   qqt
   zbE
   wxG
   wxy
   zwl
   wvp
   zaI
   wtt
   om2
   om0
   wzY
   om2
   om0
   om0
   wlI
   om2
   wsU
   zpE
   xuP
   xnx
   xwQ
   zXY
   zmu
   qYt
   qgN
   qmn
   qii
   qKH
   qls
   qif
   xvn
   xvk
   qlK
   qkh
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   r28
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   r32
   (wyN r37)
   (zjg r40)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wj8 r47)
   (zca r47)
   (wsB r48)
   (wnT r49)
   (wpK r54)
   (wx8 r58)
   (wuo r59)
   (zqv r60)
   (xur r61)
   (zg0 r61)
   (zOL r66)
   (xgQ r67)
   (wut r68)
   (by clear*-r69;omega)
   (by clear*-r72;omega)
   (jxk r74)
   (by clear*-r78;omega)
   (zkJ r79)
   (zKi r79)
   (jjd r81)
   (ww9 r81)
   (zhI r83)
   (xoI r87)
   (zkZ r88)
   (zsK r89)
   (xie r93)
   (qaI r94)
   (qsM r96)
   (by clear*-no;omega)
   qxC
   zd6
   om6
   zQ2
   qbJ
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+1))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zdq14:ℤ:=((zh)/4)
  let zmx16:ℤ:=(max (0) (zth-zdq1-zh-1))
  let zdq17:ℤ:=((1+zmx16)/2)
  let zdq19:ℤ:=((za)/2)
  let zdq21:ℤ:=((zR-zT)/8)
  let zdq23:ℤ:=((zX+zU)/2)
  let zdq24:ℤ:=((zX)/2)
  let zdq25:ℤ:=((zY)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq29:ℤ:=((zg1)/2)
  let zdq30:ℤ:=((zg1)/4)
  let zdq31:ℤ:=((zg1-zzd)/4)
  let zdq32:ℤ:=((-zs-zT-zzd)/4)
  let zmx33:ℤ:=(max (4*zdq31+2*zzd) (4*zdq32+2*zzd))
  let zmx34:ℤ:=(max (0) (-zoPhi2))
  let zdq36:ℤ:=((zoPhi2-zT-zzd)/4)
  let zdq37:ℤ:=((1+za+3*1-3*1)/2)
  let zmx38:ℤ:=(min (zdq37) (zdq1+2*1-1))
  let zmx39:ℤ:=(max (0) (-1+za+zmx38))
  let zmx40:ℤ:=(min (zmx39) (1+zo+2*zyy))
  exact uCnK (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq13) (x13:=zdq14) (x14:=zdq17) (x15:=zdq19) (x16:=zdq21) (x17:=zdq23) (x18:=zdq24) (x19:=zdq25) (x20:=zdq26) (x21:=zdq29) (x22:=zdq30) (x23:=zdq31) (x24:=zdq32) (x25:=zdq36) (x26:=zdq37) (x27:=zdq5) (x28:=zg) (x29:=zg1) (x30:=zh) (x31:=zk) (x32:=zl) (x33:=zm) (x34:=zmx10) (x35:=zmx11) (x36:=zmx12) (x37:=zmx16) (x38:=zmx2) (x39:=zmx3) (x40:=zmx33) (x41:=zmx34) (x42:=zmx38) (x43:=zmx39) (x44:=zmx4) (x45:=zmx40) (x46:=zmx6) (x47:=zmx7) (x48:=zo) (x49:=zoPhi2) (x50:=zpi) (x51:=zs) (x52:=zsec) (x53:=zth) (x54:=zv) (x55:=zy) (x56:=zyy) (x57:=zzd)
   wn2
   om5
   wri
   wlh
   wuv
   wrq
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   wyR
   wrx
   wqM
   wrx
   wqM
   qiU
   qaK
   wn4
   wsU
   qIy
   qRg
   qcx
   zOc
   om2
   om0
   wpE
   zXq
   om0
   om0
   wlI
   om2
   wsU
   zpE
   xuP
   xnx
   xwQ
   zmu
   qYt
   qjc
   qgW
   qiy
   qka
   qjR
   qog
   xH5
   joG
   qwG
   qjU
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (wsT r37)
   (qfR r40)
   (wws r41)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkQ r56)
   (qci r58)
   (wsy r62)
   (juu r65)
   (zOL r66)
   (xgQ r67)
   (wut r68)
   (by clear*-r72;omega)
   (by clear*-r74;omega)
   (by clear*-r76;omega)
   (by clear*-r78;omega)
   (zkJ r79)
   (zKi r79)
   (ww9 r81)
   (zhI r83)
   (qPH r85)
   (jlQ r86)
   (xoI r87)
   (zkZ r88)
   (zsK r89)
   (xie r93)
   (qu1 r96)
   (by clear*-no;omega)
   om6
   zd6
   qOV
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   jI0
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   zdw
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq19:ℤ:=((za)/2)
  let zdq21:ℤ:=((zR-zT)/8)
  let zdq24:ℤ:=((zX)/2)
  let zdq25:ℤ:=((zY)/2)
  let zdq26:ℤ:=((zg-zyy)/2)
  let zdq29:ℤ:=((zg1)/2)
  let zdq30:ℤ:=((zg1)/4)
  let zdq31:ℤ:=((zg1-zzd)/4)
  let zdq32:ℤ:=((-zs-zT-zzd)/4)
  let zmx33:ℤ:=(max (4*zdq31+2*zzd) (4*zdq32+2*zzd))
  let zmx34:ℤ:=(max (0) (-zoPhi2))
  let zdq36:ℤ:=((zoPhi2-zT-zzd)/4)
  let zdq37:ℤ:=((1+za+3*1-3*1)/2)
  let zmx38:ℤ:=(min (zdq37) (zdq1+2*1-1))
  let zmx39:ℤ:=(max (0) (-1+za+zmx38))
  let zmx40:ℤ:=(min (zmx39) (1+zo+2*zyy))
  exact uCnL (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zX) (x5:=zY) (x6:=zZz) (x7:=za) (x8:=zd) (x9:=zdq1) (x10:=zdq19) (x11:=zdq21) (x12:=zdq24) (x13:=zdq25) (x14:=zdq26) (x15:=zdq29) (x16:=zdq30) (x17:=zdq31) (x18:=zdq32) (x19:=zdq36) (x20:=zdq37) (x21:=zdq5) (x22:=zg) (x23:=zg1) (x24:=zh) (x25:=zk) (x26:=zl) (x27:=zm) (x28:=zmx11) (x29:=zmx3) (x30:=zmx33) (x31:=zmx34) (x32:=zmx38) (x33:=zmx39) (x34:=zmx4) (x35:=zmx40) (x36:=zmx6) (x37:=zmx7) (x38:=zmx8) (x39:=zo) (x40:=zoPhi2) (x41:=zpi) (x42:=zs) (x43:=zsec) (x44:=zth) (x45:=zv) (x46:=zy) (x47:=zyy) (x48:=zzd)
   om5
   wrq
   wnx
   wjO
   wjP
   zgi
   zbn
   wyF
   wyR
   woX
   wrx
   om2
   om0
   wpE
   om0
   om0
   wlI
   om2
   wsU
   zpE
   xuP
   xnx
   xwQ
   zJQ
   qYt
   qjc
   qgW
   qiy
   qka
   qjR
   qog
   qwG
   qjU
   r5
   (wtJ r6)
   (om7 r7)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r29
   (zdl r30)
   (wsT r37)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (zca r47)
   (wsB r48)
   (wsy r62)
   (zOL r66)
   (xgQ r67)
   (wut r68)
   (by clear*-r74;omega)
   (ww9 r81)
   (zhI r83)
   (xoI r87)
   (zBt r88)
   (xie r93)
   (by clear*-r95;omega)
   (qu1 r96)
   (by clear*-no;omega)
   zd6
   om6
   zlm
   (by clear * -;omega)
   (by clear * -;omega)
   jI0
   zRj
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev xwW:=(jU 5315340 0x5d44480c58978582c8f491d255f)
private abbrev VLD:=(uI 0x9940605c)
private abbrev VZ4:=(uR 0x9f4b606c4353626843)
private abbrev VRR:=(s 7 13 4 0xe0004201120cc)
private abbrev Vzy:=(uE 0xb94741405e)
private abbrev JFGz:=(uI 0xa9645641)
private abbrev VV4:=(uAy 0x802efc21bd9)
private abbrev JHGz:=(jU 11835929 0xabface2efe0768fdf44c30a9064f3df295964ce8bdce8bf0cbd0fc74544abf45412a368cff00bd3fc33aafa)
private abbrev JIGz:=(uM0 0xfe5d7ba7f09a34fd363c7614f53fb1aa63effbb8d0b41fd1e767dd95ddb583f413fe4b0fe9ffa)
private abbrev JJGz:=(uAB 0x9244304823275624)
private abbrev JKGz:=(s 5 14 12 0x6b0c6811024021b08820504230502f04bc50870bc1)
private abbrev JLGz:=(uAF 0x44146c26db0d88cf)
private abbrev VJW:=(s 6 11 9 0x107c1088c610df18830865301)
private abbrev Xbh:=(jU 4268811 0x19ef0a3f8514f8d0e24294b1)
private abbrev JOGz:=(d 12 VJW Xbh)
private abbrev JPGz:=(jU 12817039 0x5bba624b42c31013204217d2dc45dc27c4ccb9045208a720b8ab9045)
private abbrev JQGz:=(s 5 14 13 0x248d6b0c6811024021b0882050410bc1c10b0570833051)
private abbrev JRGz:=(s 5 14 15 0x32253f9e5832404584011ad203f842c50590f2341a106f0b25074)
private abbrev VQM:=(uW 0x9b41412653604228556241)
private abbrev JTGz:=(uCu 0x1048b8401904212901)
private abbrev JUGz:=(jU 12917394 0x9a1b390aa089bde2240c80082a3dd972b14765a208b77420848247bc62e6765a7d623f)
private abbrev JVGz:=(uXn 0x17ff8acc7a7ff20cfbaeaac82ee430f053e1702e417793646c048cf5122245797f1b2233f829f2b8971fcf4)
private abbrev JWGz:=(uAO 0x142432050c98)
private abbrev JXGz:=(jU 4201232 0x1288fd419700829c4028d0e93cba4fc8f)
private abbrev JYGz:=(jU 15014427 0x21ffcf9cd9728dcc532cdc8617f7237f10df883020c121be4617821be3bf2efcfca4fc77c0872cdccc2fc437e60c28308437810dfa1b1)
private abbrev JZGz:=(jU 6429327 0x33d223b74e5a86a8042de686a39f11f99fca7)
private abbrev JaGz:=(uIJ 0x81d152880402050681)
private abbrev JbGz:=(jU 7478029 0x538fe47313cfd6ec0c7a83e831b168ea1b8)
private abbrev FuZ:=(s 5 17 17 0xad4c0f0104c04540850010120ae54aaf0859c4abc2a0e0059d450012ce355e24b38a2ce1)
private abbrev JdGz:=(jU 3185419 0x3872fd477362c42616f1)
private abbrev jTL:=(jU 9642640 0x46522c03396959d4b302cfa3f7d45a86c3d81b0002ab42cfbf)
private abbrev Xhx:=(s 5 16 19 0xd035840080900490406020e60875841b08058412c22178117822c212c204ae91ac9b0971783)
private abbrev FSG:=(uO 0x83c)
private abbrev VTx:=(uEC 0xc69d)
private abbrev jyI:=(uB 0x51d12a5)
private abbrev FBQ:=(jU 9577228 0x6ac06740fe40160c799dd819fe5d8976beafcbb3)
private abbrev jXZ:=(uO 0x83a)
private abbrev Xns:=(jU 11541143 0x71e065c0bec05e4a613fd38424c6ee77210927f4c6ce7744fd24b84fe9d8decee821230409fd4ff5c5b)
private abbrev FOW:=(uEC 0xc0a2)
private abbrev jTx:=(uB 0x55d049e)
private abbrev Fqi:=(uL 0x3b5b)
private abbrev Foz:=(uL 0x3c5b)
private abbrev VXG:=(uAc 0x27e472090096a3)
private abbrev JrGz:=(jU 11735583 0x4ffbe8a70c84d9c8f1bbce62e3470f1be586c04cd1d84083a0014cc4e602915264c26ce487dc67974020258740a04f31b)
private abbrev JsGz:=(uQy 0x14f06035ef93ccd21fe9bbd7cbfc4cf69f0c9342aea7741ef733069d3c6f79df26c9f4289ad06854f68b467e8f)
private abbrev JtGz:=(jU 12849825 0x1cff3e185ece27508e44c7cd0a4021ea8447ab222e2e2214944c47e868974681e0e43c9a13447299c4d687c5c09762504a444312a2543)
private abbrev JuGz:=(uXl 0x7ffbec9f00c1f6250b37c5d43828f1c6358848183625a927f2c411fbc61004359044119c93)
private abbrev XkX:=(jU 7383942 0x3f8a293be3c094)
private abbrev JwGz:=(uRE 0x17a94ec41950d18a9926d4a0a9a6866194e5f2debeccf667eded3ca676f53defb3b7)
private abbrev VTj:=(uAF 0x40978472092c80a3)
private abbrev VHs:=(uMm 0x19c34fa070093cee8e36091ddf47ed31209290d10cb87ee1725e979a6a49f)
private abbrev JzGz:=(jU 9542291 0x3ee077823aa3fcbd1d77c5dd60404e42eee577b474fff070606ee9779f)
private abbrev J0Gz:=(uHT 0x119004219c1cc0622009d0284)
private abbrev VHg:=(uE 0x9d554d615d)
private abbrev VS9:=(uA7 0xa12092ea3)
private abbrev VPg:=(s 4 18 24 0xf71450c10bc104d0106800924841c14838020e1464588f10464578f120838329f204d0109110838120e1e3c4219148a7c110de841c3)
private abbrev J4Gz:=(uQb 0x258ab838dcc0cf61157d2c4bde5c301833504b0351e703579944d7b3318d9e5cb058c313)
private abbrev J5Gz:=(uIk 0xd003c477585361266f0fd481015929181444082c3f74fba6514a1214f46)
private abbrev FfD:=(uO 0x830)
private abbrev FcS:=(uA 0xbb4656)
private abbrev XnK:=(uAt 0xd80ff264fe88fe220bd4ae4de09bd1f4fdcf1cbf4fda17dc7667c)
private abbrev J9Gz:=(uOP 0xce0c850dd2da3786eb50ded9c7eb3625b2b69858194df5bfad8)
private abbrev jj2:=(d 11 (uE0 0xec664d974fe3e34eb9910af49926be5c4a8d7515c98) (d 8 (d 72 (uTH 0xab813b31b3ba9fc34713c393db9c490dbd33ef3b83591dbac2c3f338) (uFk 0x858f328b2da7dc36158363ab98460abd228011572d83561aba8283f228)) (uCj 0x763326cba7f1f1a75cc8857a4ce931712a35d450fc98)))
private abbrev jpl:=(d 70 (jU 10656401 0x1ef814f265f252f7219560fce3ce1f4e39fbcd2f36e57ea71e1de68) (jU 10656400 0xf7c0a7932f9297d9560fce3ce1f4e39fbcd2f36e57ea71e1de68))
private abbrev jHs:=(uIg 0x8218ac88e2a07f520da3f4a52d2ad6a1d28)
private abbrev jKd:=(uAF 0x4b1048123904805d)
private abbrev jlC:=(uA 0x926e59)
private abbrev xbT:=(uU 0x90a290847209009691)
private abbrev xyG:=(uGq 0x7b38e236664dc350c610d7d085643ccb54cd3b2e3f27cb54d5fdb)
private abbrev jjL:=(jU 7375495 0x7fa41c0683f39)
private abbrev jdJ:=(d 95 (jU 8589725 0x1fa87bc36df4f33ba57af9dc4dead4659fb538402123dfd7e077c723afd36d7eca9e2110dc3d) (jU 8395292 0xcf4eec1f1fc67ace0fd1393354e18ca1ea70300616394f49e0acbbd2b256c9d9bde734e8610c47))
private abbrev jry:=(jU 7346717 0x2bb0b97b04252fa5895e3ea724c15e1e34f3ecf213c24b93ae0912497c53138ea7ed7aeb90)
private abbrev jrd:=(s 3 12 28 0xc430261041a1642641101640ce23211025042a12a00f80fc4e24e01171113021040e72a20fa1f10fcc41)
private abbrev xEr:=(d 3 xyG (uOo 0x4cdc64790c4f18f52cf92d4edc624baf19c719f92d92f78dcf70ea6b193a67e4b5e99a69c36388dc))
private abbrev jKD:=(uB 0x55d0084)
private abbrev jct:=(jU 16023962 0x83ffa2750d841c42a555583aa0dd0a4080e4101c2ec1766854553aa84111448020e507272a2148101d2ecaee2bb6)
private abbrev xKa:=(s 4 16 23 0xbfc309b40262018323b1bce15c82bce2be522e41bce26554655165562042204041174111411601801b77655cbfc1)
private abbrev jjc:=(jU 7381766 0x7f62ce7c204c)
private abbrev xBj:=(jU 11731359 0x1ffdae27b87f919fa3804fc9c83217723cea7329f0d03445de6730c6749c0310c4f40ff01be4cfdce253e9a269273)
private abbrev xib:=(jU 22485528 0x2005ffa161a014640cf8002e45a9ac24ea849b3bcae0bcc02f3069039240e22d49f8b523a6d881002f019f0217d1e572795c97982bcc457986)
private abbrev jCE:=(jU 22479257 0x8017fe858680519033e000b916a6b093aa126e90393cae2f2b82f300bcc1a40e82d4b8b523a6d881002f019f0217d12072795c97982bcc457986)
private abbrev jnD:=(uUv 0x4ce1284f527aed146090fcc00)
private abbrev jBM:=(uFr 0x40300422441b9d044444f988443a0d1d3540)
private abbrev xKY:=(jU 4227602 0x108340d2003c9159cfe1c318200e70)
private abbrev jer:=(d 70 xKY (jU 12878356 0x2fe17786be207971e4bf870e45f8186720fa45fd483ee8177852c83e37f1c083020408e8170))
private abbrev jpZ:=(uBz 0x1651d1d6d104fe48ec811ee015d3853c0070c078)
private abbrev xus:=(jU 7471510 0x3051957323a6a2e7660a0e9df4b9046b5d4ecc1a0a06843258)
private abbrev jsa:=(d 70 (uBz 0x11d3d5d104fcf28e11d3df9f128fd33ca608102c78) xus)
private abbrev jCm:=(d 81 (jU 13926811 0x5b46ece22aea01880d32a4cc1a662cb306b0550662f899d33065983b133c6512c51942714019c9ce2674cc1d2c0160eda34b10) (jU 10650012 0x936c23911b06814d2934a4c0c149a9ba0a4a1a3734a4ca93adce54a6951590d7e6dcd293a9049c9b530))
private abbrev qxu:=(uO 0x837)
private abbrev qlI:=(uB 0x505189a)
private abbrev xjN:=(uI 0xb5594258)
private abbrev xIJ:=(uL 0x3f58)
private abbrev xed:=(uE 0xba47414d5a)
private abbrev xw9:=(uAF 0x494a089219253845)
private abbrev xHI:=(jU 12884504 0x67fc985e3a6cea42da33e11e58df74df69f6b7154bba25da25d9ed0952c769dc6678543c8b5d12ef1e5c12e5f)
private abbrev xHP:=(jU 7381895 0x1fde3302a0f8213f)
private abbrev jrT:=(jU 7373573 0x1fcc300f0d17)
private abbrev jE1:=(jU 6431380 0x55d6e02153b9044a4866a1d0215964a241204eea05548157f)
private abbrev jnC:=(uJ5 0x59f753c16befa3e3d92e6ef92e1d8fbe2afaba7dd7dc882217aead6fbef9fae9f7a22886d6f16f4eda)
private abbrev xKh:=(uIF 0x80531418401a84213102)
private abbrev xvl:=(uB 0x589008b)
private abbrev xDI:=(uU 0x94a310847209009c98)
private abbrev jby:=(uVe 0x2ac2746e0434fc845490ce84d82194f1f808026f415757f)
private abbrev JAqGz:=(jU 10754707 0x11414c7e2683e2a5e5f5078d3879d45e31e1f5f397cf0e3e3a83c65c3d6a1fdf3a)
private abbrev JArGz:=(jU 9640595 0x1da46228ff2fa93a7926986ddcb0a28eee0545de9cfb9bbab8550b8cebba)
private abbrev JAsGz:=(jU 10754709 0x450531f89a0f8a9797d41e34e1e75178c787d7ce525350be3e3a83c65c3d6a16a19df3a)
private abbrev JAtGz:=(uJq 0x13c9f40ccfe59e4f469e4c5d813dfa4f29d60dfc5397999a1fcb17cd3cc3f9a)
private abbrev JAuGz:=(jU 12851861 0x154c2f9908d2e006a42a9ec04a7b10466c14a7a60d746ea04224846ff0a653d4823560560671baa)
private abbrev JAvGz:=(jU 10754707 0x3cd6f5f0531f89a0f8a973f1960c5e32e1e7878e10e15e36b8f8e38f1970f5c297)
private abbrev JAwGz:=(uHW 0x85a24b4442474c9548)
private abbrev JAxGz:=(jU 7373575 0x219fcb1104022d1f)
private abbrev JAyGz:=(uU 0x95929048920900a056)
private abbrev FiZ:=(uAN 0xa881eb9)
private abbrev JA0Gz:=(uB6 0x13d0295294b3c44c1e20)
private abbrev JA1Gz:=(s 5 11 16 0xe00a1c41042308206c12c0588925241602c0b2941a51)
private abbrev JA2Gz:=(uB 0x5050089)
private abbrev JA3Gz:=(uSt 0xc8cfcdbaf073f19efb84044f33f31d051f3b3ee3b84091467)
private abbrev FHW:=(uA 0xba4555)
private abbrev JA5Gz:=(uX8 0x880c48deb77ca1e4d2f20886c4e21c25e09722194bc2aee147e7bf6e55c2ae1f57791aa8d4a8cefa8cea8cf25e5f6279fb72ae1573b)
private abbrev JA6Gz:=(uBK 0x45bd9b3f40613cfc1f3cfc371acfa330c3dbc8a107c108fcf3570d8728cc33b)
private abbrev JA7Gz:=(d 9 (jU 10717723 0x6bdaffce5c7763c70cbfd5d9c4541e68340838ca5883b8a2b43406942071e38abfc7c441e68341e09053) (uNI 0xd7e7fecb9bb38e25febbb0e2483c34068041c94b041c714718280e6300e71c97f9e2083c3406870420aa03))
private abbrev JA8Gz:=(s 5 11 15 0x14078408208461040d82580b1124a482c058167251)
private abbrev JA9Gz:=(uR 0x248494582552212043)
private abbrev JBAGz:=(uAC 0x806a54296041223c2029)
private theorem VYL {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def wm2:=tree85 d (rL8 [xwW,VLD,VZ4,VRR,Vzy,JFGz,VV4,JHGz,JIGz,JJGz,JKGz,JLGz,JOGz,JPGz,JQGz,JRGz,VQM,JTGz,JUGz,JVGz,JWGz,JXGz,JYGz,JZGz,Xbh,JaGz,JbGz,FuZ,JdGz,VJW] xwW).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uA),(s 5 14 12),(uAc),(uXE),(s 3 12 31),(ubE),(uDD),(uIy),(uR),(uWW),(uK),(s 3 15 29),(uHu),(uQi),(uFG),(uEb),(s 4 12 27),(uS9),(uDY),(uO5),(uLf),(uSH),(uPH),(uA4),(uNM),(ua0),(uG7),(uAF),(uL9),(s 4 10 21),(uAo),(uUL),(s 4 14 22),(uCo),(uGT),(uI),(uWS),(uGj),(uFr),(uUu),(uSZ),(uLZ),(s 4 19 21),(uQZ),(uai),(uQh),(uH0),(uH1),(uGJ),(uRE),(uC3),(s 4 13 24),(uGS),(uHG),(s 3 16 28),(uRt),(s 4 18 27),(uYA),(s 3 14 32),(uIk),(uRp),(ubA),(uMb),(uQ0),(s 5 16 12),(s 5 14 14),(s 3 14 29),(uL0),(s 3 16 32),(uUF),(uGO),(uGc),(uW2),(uQz),(uOF),(s 7 9 7),(uTp),(uFB),(uS6),(uQc),(uKM),(uRc),(uZg),(s 6 13 4),(uRW),(uKR),(s 4 13 26),(uDA),(uOt),(s 4 15 25),(uIP),(uRz),(uYK),(uU),(uJG),(s 4 12 26),(uEO),(uHH),(uCZ),(uWt),(uXS),(uBq),(uWU),(s 5 13 15),(uPc),(uNX),(s 4 15 22),(s 4 13 20),(uOT),(uKN),(uRi),(uB),(s 4 11 21),(s 4 18 25),(s 4 22 24),(s 5 12 14),(uXb),(uAZ),(uYh),(uOk),(uIF),(uFY),(uLm),(uDX),(s 4 12 18),(s 4 13 17),(uD6),(s 4 13 25),(uRI)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 8
theorem uCkw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40:ℤ}
 (r0:weu x24 x11)
 (r1:wdV x24 x11)
 (r2:0<=x26)
 (r3:wpb x26 x24 x36)
 (r4:wk6 x26 x24 x36)
 (r5:wdf x27 x11)
 (r6:wuj x27 x36 x24)
 (r7:wqZ x27 x11 x36 x24)
 (r8:bZx x28 x36 x11 x9)
 (r9:weu x28 x18)
 (r10:wjT x29 x24)
 (r11:wvy x29 x24 x9 x21)
 (r12:zFz x29 x24 x9 x21)
 (r13:wdH x30 x9)
 (r14:wdH x30 x29)
 (r15:wqK x30 x9 x29)
 (r16:0<=x31+x20+x4)
 (r17:woR x31 x40 x3 x20 x4)
 (r18:zsu x32 x34 x40)
 (r19:0<=x32+x0+4*x4)
 (r20:zbz x32 x34 x40 x0 x4)
 (r21:wdf x25 x20)
 (r22:wfS x25 x19 x20)
 (r23:we7 x9 x12)
 (r24:web x9 x12)
 (r25:weQ x3 x4 x13)
 (r26:wwQ x6 x5 x14)
 (r27:web x6 x15)
 (r28:whw x19 x39 x16)
 (r29:qUV x3 x4 x17)
 (r30:0<=x9)
 (r31:0<=x21)
 (r32:wnY x9 x21 x33 x38)
 (r33:wik x9 x21 x33 x38)
 (r34:weQ x36 x33 x19)
 (r35:wed x36 x33 x19)
 (r36:0<=x24)
 (r37:wdV x24 x36)
 (r38:wgw x11 x22)
 (r39:wdf x23 x26)
 (r40:0<=x38)
 (r41:wgY x38)
 (r42:0<=x0)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x40)
 (r45:who x33 x10 x0)
 (r46:wiS x33 x10 x0)
 (r47:wed x2 x10 x20)
 (r48:ww0 x36 x24 x11 x9 x3)
 (r49:wed x27 x9 x3)
 (r50:whN x33 x19 x9 x3 x18 x2)
 (r51:wdH x34 x30)
 (r52:wdf x34 x30)
 (r53:wiF x34 x4)
 (r54:wkO x35 x31)
 (r55:zf2 x35 x32)
 (r56:0<=x19)
 (r57:0<=x20)
 (r58:0<=x35)
 (r59:0<=x4+x22)
 (r60:wiF x34 x3)
 (r61:zeS x19 x24 x9 x2)
 (r62:0<=x39)
 (r63:wnn x6 x22 x9 x3)
 (r64:wqo x6 x22 x9 x3)
 (r65:wlJ x7 x33 x19 x23 x9 x3)
 (r66:wmP x7 x33 x19 x23 x9 x3)
 (r67:wki x5 x33 x19 x4 x9 x3)
 (r68:wk9 x5 x33 x19 x4 x9 x3)
 (r69:wj1 x8 x33 x19 x39 x9 x3)
 (r70:wjW x6 x7)
 (r71:wjW x7 x6)
 (r72:wdf x10 x1)
 (r73:0<=x1+x10)
 (r74:zlb x10 x25 x1)
 (r75:qee x22 x23 x35 x10 x33 x12 x1)
 (r76:wed x3 x4 x13)
 (r77:zhS x6 x5 x14 x37)
 (r78:zru x6 x15 x7 x37 x8 x19 x39 x16)
 (r79:xki x22 x23 x35 x10 x33 x1 x3 x37)
 (r80:qDn x22 x23 x35 x10 x12 x1 x3 x4 x37)
 (r81:joj x22 x23 x35 x10 x33 x12 x1 x3 x37)
 (r82:qyP x22 x23 x35 x33 x12 x1 x37)
 (r83:qYx x22 x23 x35 x10 x12 x1 x3 x37)
 (r84:xAv x22 x23 x35 x33 x12 x1 x3 x37)
 (r85:jOA x22 x23 x35 x33 x12 x1 x3 x37)
 (r86:0<=(-1)*x3+x4+64*x17)
 (r87:0<=-1+(-15)*x22+5*x23+21*x35+(-7)*x10+(-3)*x33+(-14)*x12+(-13)*x1+8*x3+(-8)*x37)
 (r88:zvb x19 x39 x16)
 (r89:bZV x15)
 (r90:wyk x19 x10)
 (r91:bZV x12)
 (r92:wwj x14)
 (r93:bZa x13)
 (r94:wgM x11)
 (r95:(0<=(-1)*x3+x4+x13+4*x17\/0<=-1+x3+(-1)*x4+(-1)*x13+(-4)*x17))
 (r96:bZa x17)
 (r97:(0<=-1+(-1)*x26+(-2)*x24+(-3)*x4+(-1)*x7+(-1)*x9+(-2)*x3\/0<=x26+2*x24+3*x4+x7+x9+2*x3))
 (r98:(0<=-1+(-1)*x24+x5+(-1)*x14+x36+(-1)*x33+(-2)*x19+(-1)*x22+x23+(-1)*x4+x7+x9+2*x3\/0<=x24+(-1)*x5+x14+(-1)*x36+x33+2*x19+x22+(-1)*x23+x4+(-1)*x7+(-1)*x9+(-2)*x3))
 (r99:bZV x33)
 (r100:bZa x11)
 (r101:zdd x24 x11)
 (r102:xqQ x36 x19 x11)
 (r103:qCK x24 x11 x12 x2)
 (r104:wmN x18)
 (r105:zga x4)
 (r106:bZV x13)
 (r107:qCK x9 x12 x33 x38)
 (r108:(0<=-1+(-2)*x12+3*x35+3*x40\/0<=2*x12+(-3)*x35+(-3)*x40))
 : False := by
 exact Gap74.uci (jYO x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40)
  (efAv (l (q (qgE~wf1))) VQ2 zfM (l (q (jVV~woK~wgG))) (l (o zl9 (q (jVs~wpd~whF)))) (l (q (jVm~jVG))) (l (q (jVm~wgG~jVp))) (l (o (q (jVX~jVJ)) (q (jVX~whF~jVf)))) (l (o zpl (q (jVz~wgG~jVJ~jVC)))) (l (q (qsa~wjS))) (l (q (jVd~qfD))) (l (q (jVd~woK~jVC~jVW))) (l (o (q (jVw~zTK)) (q (a (a (jVw~wpd) (v 9)) jVx)))) (l jVjC) (l jVjD) (l jVs3) (l (q (a (jVt~jVS) (v 4)))) (l (o (q (jV1~wkY~jVP)) (q (jV1~jVl~jVY)))) (l (q (a (jV3~whp) (m 4 wh6)))) (l (q (a (a jV3 (v 0)) wtN))) (l (o (q (jV5~wf0~xUS)) (q (jV5~jVj~wur)))) (l jViE) (l (o (q (jVv~jVi)) (q (jVv~jVl)))) (l jVjE) (l (q (zHO~wgF))) (l (q (zs6~wir))) (l jVjF) (l (q (qd9~whX))) (l jVs4) (l jVs5) zpv zfR (l jVs6) (l jVs7) VXI VY6 wyf (l jVjG) xGZ (l (q (jVR~jVV))) qg9 (l (q Xlp)) wmc ws5 qTK (l jVjH) (l jVjI) jX4 (l (o (q (VHC~jVJ)) (q (VHC~jVC~whD)))) (l jViw) (l (q (a jVs8 (v 2)))) (l (q (wf0~jVy))) (l (q (whp~jVa))) (l (q (qoN~wtN))) (l (o zNv (q (whJ~jVt)))) (l (o zNv (q (xqF~jV3)))) wss ww3 zBo (l jVjJ) (l (q (qoN~wmg))) (l Vkl) qyN Fwj Vh6 (l jVs9) (l jVtA) (l (q (a (a (a (a (a (v 5) jV4) wj6) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~jV0~wj7) (v 4)) jVC) whD))) (l jVtB) qVQ qSc qDv qgC (l jVtC) (l (q (jcC~zEm~zHS~zNB~qkn~wgF~wng))) (l (q (zBT~whA))) (l jVtD) (l (o (q jVtE) (q jVtF))) (l (q (FAd~VCf~jVD~znR~wng~whD~zhT))) (l (q (a (a (a (a (a (a (a (VzZ~zEm) (m (-10) wgN)) zye) wgF) wrt) whD) (v 4)) zhT))) (l (q (a (a (a (a (a (a (a (FLy~Fjg) (m (-43) wgN)) qVF) (m 24 jV0)) (m 34 jVI)) zOS) xio) (m 32 wfR)))) (l (q (qET~wk7~xqF~jV0~wgF~wph~zhT))) (l (q (FAd~VCf~qtk~wgF~wng~whD~zhT))) (l (q (a (qET~qe4~VCf~xNR~zUO~zzg~wmY) (m 4 wfR)))) (l (q (a (a (a (a (a (a (Fzh~xmb) (m (-22) wgN)) (m 5 jV0)) (m 16 jVI)) qe2) xqu) (m 13 wfR)))) jVtG (l (q (a (a (a (a (a (a (a (a (a jV2 (m (-15) jVO)) (m 5 jVU)) (m 21 wgN)) xCd) jBn) (m (-14) jVI)) jIg) zyW) (m (-8) wfR)))) (l (o jVtH jVtI)) zHa (l jVtJ) zre (l (o (q XnW) (q xvR))) zjV xsr (l (o (q (zBT~jVL~zkq)) (q (xpw~jVY~jVk~zid)))) xll (l (o (q (zII~woK~qw5~jVF~jVC~whD)) (q (a (a (a (jVV~wpd~qei) (v 7)) (v 9)) wj3)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a qcQ (v 5)) jVq) wgG) jV4) wj6) jVb) jVU) jVY) (v 7)) (v 9)) wj3)) (q (a (a (a (a (jVf~jVE~jVK~whF~jV0~wj7~jVO~jVR) (v 4)) jVF) jVC) whD)))) (l (o (q qin) (q jV0))) zHD (l (o (q (qcQ~wgh)) (q (jVf~wf1)))) (l (o (q (whF~jVh~jVG)) (q (jXC~jVi~jVJ)))) (l (o (q (qFf~jVJ~jVN~jVH)) (q (a (jVp~jVG~jVI) (v 2))))) (l VQa) (l (o jsh (q jHq))) zh8 (l (o (q (zHg~jVN~jV4~wip)) (q (jVC~jVI~jV0~wgH)))) (l (o (q (a (FkC~VDy) (m 3 wh6))) (q (a (a wgF (m (-3) wgN)) (m (-3) wh6))))))
  (d 54 (wm2 0x232d9ac31a044090086c220814109c13cbc12f1421c2f042a02f788ab00300f9cb045e3a2b8036138b4646b528f9160f2030a3c9e1a50f1863031b8f0b4130f0f00393f8d2b85db4715d27e361e4184fabb9f7f59dc3f71b840577266af849894907c01fd44dc093e9b92c8a4fa7b787460f6d3fdccfd149157a03a00e8e1b91bb7c2d06a444300e09) (d 90 (uAc 0x256824290080a3) (d 91 (uA 0xbc4558) (d 89 (d 70 (d 55 xwW (d 17 (jU 9605779 0x89ce1d23d2924550faca0eec4e4d13304fd4a7ea6e8ff4f43dc398737d4c7) (d 71 (d 88 (wm2 0x1e862fb007b327021ce008e74480876073483460d006854020115e22e4704455541b3350485819ab904112f39424500010404a708940243b80706a40dc2f093853804e04f8e873864e4f064ed3824e44eee849c22888f83fe9ee8f13361a60d051420ce60cba09b040702031742eab333e667bcc19834066c101abaaecaeab0e4121816003a9fbdbe1d3d59d3c99c1cade44d91e4444988e151493b7c7a9e13aa0f2de99cb91ec50d288b38ce09e21c235f0592eae591df3b0ec5af04990e8d70d034898324c8e037a5e1808a4d7c2d4d72458a8aa6bd04d0ff38b8f08e51aa0eaa62b8e01ccb6c17195d78a4e949c520522925a24b3c824af790790975e1faa939a457257816834322e807389782cf255d20072007532b1714f389438a45c4bc660e9983866006605b952b9518a81b7358a818a82712e001cc93d5983966057b7340e61a1a1d0038d304b7ea73eb871b1f1457cd1670913233e022a8a4456b151c6c7c1c6c7119a04e363e2a420a5484167e3623fe3623c6c4704b01c6c78273eb07c041825bc0c843e548418f1379a99240038f04615f60164e5e6729e9496f151d7dbc9801457d74840be263b4fb1309a7b9090426502ca131992fdf39f666533f2a09c1dcab05787bff909074de60e8e7e6ce7de07e8ee27e0bad4e0420427ee17621a41a02824e63e22822815c007be0fd73d29c484884ff5c8120c87a0d108e601f1b232b30a339bc4fc6923e1a3fcd2cb451c7c88311f929b5823e6f0b671b2efacb95923e7e1744420de5738ed01da208823a8c13982409e03588004893201e0200424c84f0306d83c021b71da11b640c86b218f02d8810db4780436d06df1d843a846d0ce56010101c935880c0be4bdf24b7a381a49abe9e922c3e448c4318226cb55bbe8468e9541b4668b56f3f2821057802a995b25572120410482791441ffc299d1c238d90cf434e10445d91e70a7e2ee5a4d020a938041209c4238d8869267e14fcfc40a29a1c15803b011ffc8b1071094f4f2181680634312333c94d101301334f1632633f4f44b04710304f3081c689e8889909b386a0d0d8bc01e705529ae58123dcc9b2e4e38aa2cc3ed78f4ba32548c8641218ad8c83eb3ee7291c44208e2308bff20a418cc050402c8d37e3960f185104c6009804c6c7163931dd4688d045863011a81c34630f18226213388c8c621c9033a348071bdc0feab5371efe7c1021a830899fef9de6396b0ca358600a328bdfcf061c67b9fa4d046f30e3ab1c38c673074749c673031c38b1c389dc083dfcf15a9a07fbe0ee07c3d54b3411bcf19cc5d1d22250343c5100713707f86fabf8a383a7fc794a2861f7f487877a51949b53c64324ca76c56024abe7bc4924a28c2fe753d65327d9d1e1e2e03f9c28c222f1d9f09ca2aa74c65f384e69f87cca3e0bad00becbc2098e02e295bfe25c4b923efe815f67d0c7f31481b893c28800a20a5284462c802835006416c012513848125c2411209621216434211211226c725812148125a25fa604231741789e117cb7c13473e4d03d3fe273de12bb6e14c7a9a68e39072274e63d478032a9cfbb20640d5b89f04e8da3ae49c8fc1f2ec78ca09e70a87e3a7583c0732705d1cd31852a1f20b8f21ee150f5927a7109e884e11090884d7924fe4926c93d31d25e213a5d4c6485920c92bc39648647100f5f9f2376a7fe83be83be909e5cb69671e995f9c2ce3aafcf4e6caf4d95c26ca84d955e516a5166bf27ebf24d5f9e077d0fccdcd95d31c78afc2afc15f95e20d2436418070a45) (d 93 (jU 13965973 0x3a474479868bcd842bc809e6691ba469b85119891e723c14215ec94f64b3a323f4645193345d15c79ec98f) (d 95 VV4 (wm2 0x51803d8da538304af0eff81e47fe92c10707c7f94f21e6ffba63782f2d348265c578c1179f6f3a6978963348ae2611f7a603bd4bffa72392bc04ff827a39fc9af629304f99fd31e87b2d190a574c347c2901483cef1a3af3bcba5e4574859b0d1f4a4452330f5121b1b803e725953bb8ff64ff07239fe12c20c3c4fe89e8e6c394f1a0d1dc14e8fd2ba3e9e745a3388a45caa9ae01400010420084c02100200a0045010403080c00654085a016a95105a0ad1c54205a416e09843d802128c0825effc6f1e7107473f42504110b1e4883ba3948a40241c8894b5c9c89a400a03d8d9b14a241241fdca06a0d0d0b601cc453ff814f24ff22d1efa380c4254f824701678ef864048312397cc2bf624790c1388cff3e490520fc57f030e68645d00e3107fe3a989b068c19050d5141aa0b02034080c2e82eb33933abdd8c18c191bb02032ba5762baae1c8342e2a007087a2c7ff85886f93d1c3fd8cfbbce720c45dc8f3c29f0d03485de5b26c0919d270244913c45bd069933f853e5a268fe740b31a1e18c03997ff8117f273c44fa3cff39ae2d1c09fa31f22262d1c429cf0347e0bb0176336e1a3c17b92f73f36e833c1978de7409afc0d1f92ec45d95c6d8882cd0e0f601c8ffa714832111a72f00092661052103681d0b401c070f4e58a627d3934a119529f411c872b26430e48685400e4653ff94e26e2168ebe8ee0462307922166df65f6090090cf9a72288604e2f69ff62904907e2bf12262910733776d32c85593730646346851fd67d2a8f0519a900a803919ccac208172f4fafe2d1afd385954bf8eedd9dfbdf78da9a143fa48ea9ffdda8aa50517b931087f882a45000e452a08f94008220938e624866e4b0a6871259e4a08186a3df3133eb6c757f0ecd9f957e9eb84cea0f15fc5660cdb597f0d622845177f4e99c99f5c50f7f4d6629ba67429048645a00fa5f1caccf44570d9c90fca105e0c0ef51d32872195a428204073bfcf94fe0d1fc9a78b073f53432f4f5394145654fe14458b252536e374ed1f87c37c83fe9f28f13361a60d051420ce60cba09b040702031742eab333e664cc2c8833069c101abafc39048585300e342300798128c4e617cbc5f4fe4d1a7e9be6241ca7f18f0c7cbee3e9063e90796f0c64c8c610b8ee90a559163e9110ffd0b68a635d0a27fe71cc4ec15189a4dc0ee2a331b89451fa69a24d3826ba1d88dd06e03b1d48c4c62641d34d2268ada2d251ba07a40cd8c401f2271e92fc71a9ff83e8ffc9ec8c507e7fd4fa1f34e597a74fd411ebe14fa82107c1c99d2f90e21c6e607a084134fd41482cc5e19ec7c69f95e14d8495d745c57aa4e2eacb4d834d87add33ab70ce99ae5bf764d365666220c77a2cffe9963cf4611e6e867e1c9ce8322ee8f3a653eb44cbbd6c06ba0024ce4e7049249e423cdc869a67eb41a253eb49a3f3930b312211a4038d7ffa7e9c788b46f7c07f56cc967065c9abb432c967211ff3cbb0b3e4bb0f5ee167881e6ed881e7d7b934ee1af97be03f8f0b67a5d959f25d9176565ec882c90f90401e2ffe020bb14880da36bf9023a2c484620fce4122ccb44f412d13d1d1c71e3eb0c79fd1d23611718db1e8a5a27a23d2ba8c43d268706a00ec7a72fcb5307275a2f93b8b91d1507d4f4c6a827823182b63a10525241c8079cc2ba5e54eb2f3b2745d65d37e9059c32565e343860fbbd77c5b237c5b27cb3eb23c61d2536cb3b2b7c51672cab26ee931785f9d2ff809b244c0d404d55490e143f09f780a35a247f0919a120c0038dc0181e9cc25569e0453c6a81d44913d5d97a3face7130885ba139ff9a661ec0a2e690e05e2e6a728da688488e113a171375171a100107317364444428914453740d4019915403ce6175d56dc0d45b7c28c9586591dba2dda80b1b731d0202ebc357872fd747de1b3baf8eb985a4d4989a01ce97ff80bf63b0e37a72068deaba3aa4fb1200ff4308ea308c0b05e37b3e049beae3a0618d0c09401c7a72c5c02110c22e4c1381c874a8d84e1613bf1086ee39584e4779038c3615effe38e46a8e8990c7968628ea12ca888b7099d676a0e0388ecb0026b12c7e2cc5a6218a79cb7855af78fa80b9ee9ac64e4107bde1009ce6ce6ce273673e9fc9974ca6ce7539b3a4c266d3098f13c4f8e7fe034ec7b051e6808785e3cd5ca6d388510fc22745c5ba9712e118398f36889115dba069cd0b89e01fb8098adc1826e100f00e5f)))) (uI 0x91406a5b)))) (uA 0x926a5b)) (d 7 (d 98 (d 88 (wm2 0x3763693d460c0f11041f4f57024eb8f74104b2793d02157275f97ccd92f13a8325532ad9ca86fe27d1e8ba55ad09061f221f9c69ff327858bd4eca74a7140a2b946606785137cf8ed94e684633c599bc03f2ff4f31f3853de730289d46991534a630185710a5443b478b594ce0b07e926321e9772c5ae3ef253d840444c752e45b05362ade6563912531300130044c07912536798041d4b92f84e89299980298042603d130191061a951ac03947de3ce934b992c6449f66634a8aa42c6d5183f60b12e24775458bf86c5bf3e3cd252ccec0893d9314a13309a7eae807e02096246e9135fc332ce3d90457d8058104797ff29f4f0fe867b08e423908f05d92ff0a788110bb903680d88225ec183c86390d24cfc29e614460c44ba221433440308079a52bff176cc59c436d002551a454744c0d4605044528ec0e480e49666ca66de61d0c0c14ad8261f1476747627244724930e130e8986222c0334390071a86dc9d981c1d52807e31b20207fc47e38072ae67944cf29096f383952309080e5441ca8876621b200ecc007a4b33ca925bce3215f9314a0531f1e67435a099e496438b9cfab3d2c678f1334419a371e9c51ff1584cf221fbc7a1d2e1c42e20e297c3526a585b00f8fc78e4ffc491243f17d4f4ace412c41f67e93a7c7efb7e369c888d83c4f07cbe2095708823c30393f479d6a8e591800ac16ea3904a65958407db261494f1280793c7e631140e3400634ced0d410ed408ca3b93f479d6a8e591800ac16ee39042659582b6c9828c94985c01c284214410949a0504402b202862520a5642a0a08484fe30a1e9139c8546b396a819f7999382947b19c2258c6685064410ce0a08a2778feb319a7912a9140b41a93128038f6c3563b0bc74f16d8870480100043066d25c4ae11c45c4f53b5294894a640178938b4a5221874524240075a8b8327d1e6aa1956db631b4aaed260e9372318a48d7c4488a023f2a2ce164164abf47d1f2591a8fea35257caafc3325e3f) (d 15 (wm2 0x40deae6421460c66dcb75a6de3c4541d059b9823e0610852ef38c3886c67e3361ab76314693478f1c9ff9ca04197d4f433dd227883c6d2900ceb00c09f8ee74a1e2af3a07a65dead22a5af5c481158475e4d68d614325682968a84065a9ae1ae40410d6651e95e5b03d31e0f) (wm2 0x271bb63927d6db957c1ac58abe42dabc2a283451926fa42b66936e99a8ac8eab1dba43e40e51a4303b9f57d3ebfc1bd8be2aff3060aae95fc2bc507d15cde3dd6c52d425adada5556be3551ab78af155f75b44b55016754ae16934363400722087a13db6f9fc68cfd35b2a3f09d4784d273cf2539b67a35092f2a1f4924c9d725bb32fa9114ff9fcda9f2fe0b477c9a5e0357c3f3bd1f21ccee7be4e7d5e52c174cd1bf2ef9fcb45c8887dc9f691ea7f82b60f14ff1fbb4fe13c7bc89ce9bbbe127027683250a92ce7d1d3d6f909c89cfd2d029068605500e4fec7d4fe04f84fb4fe55e1e49f813c9dea672bb2ac2be2814239dc15f26d83a93e4e27413e95695f342a21d4621250340310077d6aed57aafc1b62e2afc85dabe158a0e8a9bc6eb13e992ab6b85723ab5aca70939a94118038c10f4f83b381a83f0536238a0fc44f0fb241f0831c59104c767d02e81fc13a3e9299a8389f4527620c6a47d04e817415d4cc8c67bc89e8af6eafabf1b36b957d34cc38e57caca0f2a652ab9f804bdc0992e8e1874712a22e2bd94ca4eb2f824bdc160ac8b45c07e7b5f57c1b18af8fc192f0e29d18b899d15338572e6dd7a3bad25152bb721d9e7371b5c2dc004660f05b8494804c26e006e152883730c8cc681304c6a098c860d984860098a2b2370426109906e531a84c131a8c6c09963e11c0ef8af55aaf01b82cabc856ae054a0a0a612eb53ca514b6e3340ad1c571db88400d4a08401f6231a8b397d111c8524d191eb4cac972086c918fe47fa6d2af1fc8490d4886e01e3348b35822f8628347371d51ff484f245828ea928c262a3fba0c55d1dc448f7ca7acf813e29be46f8d06245a2124975cdc456b479f092eb26f8d3f6c9d86835468747600e458cf59d8492fb1f439b099c57f5bcc4a7005cfd790f140bf1443eb9a3df105238e8a4171b8fcf6b949492500a4724024bdbe001488528593b887e371f9cb1983b1d712548e30980033a3047c41096801800049983e213000d3163471853b721bc8662c1d190581e26079d1c624718d26700508912541f10d1c68607b12672050847a39e445232a33fd9d33e482972b970a3380b5d8414b17210519fcd23c0cb6f829119720bc250d0938b4e7c25c9e3781e948e357648290291c548e99b33148fe3781e0523f8e4b93aabb109726445a687c9b00e3e69bbaa5fd2139456921109c6f0d134dd9562a1e9b79e9cfda04daa236ee101a05a0694937614be055b0e7a754812dab158b2331c722ba18ee7e96d40e7df3193c14c50cfa433e319d18ce0a8d0546d7148c8d4522ab7cef83b9e3f6c63392a352a364a8db2340d49a1819003bd5f604d1a6534920e051f44bb84296412585dd5636c9a44c9281e46c6c64025d369d3604d204d354289428ca84d3490bb8c9a41071dd3644d284d3ca8507037e25efc7ae34ff0c789e2d99dd53ca74c86f94cd4114949fcecda9e721d35021e9b71878f2d07427d3606fb7a2f1b7859c89d1a359584689a84f925cee9138dc8e59aacac1118d7d122181d7ce4bef1d33791cb4261399b22390be9597d1e4b100e314f0526b17bf8a870bd72967475ef44bee97bc179d25f45fdc6f9385efed7bf9bd72bd7496754b310e61a1e21803c23221f55622b89b6241b056446831a3659c4231b91f47fd22cbc2200882c425109fa21e0ae7109c59c2cbdacbca20488338628d0d8d401de8cb060e0c4043908802c08a01e8a5814e08612989fc4cf27f1efe0b08580a387d09fc9cf2b3c44e34f8cdc50f489ceb6420a69a1e214a111fbc2480920420a8fbb2d0ac68ecb28288ddf7ef0eaccecb92b1b862514889401d8d152442208c3adf1a5c8dc99c491c92c9a740d4f6ee9d6f1d6e2d569c3cbe006015868d49f2ed63ade868e6c99d6eb351e01600fd49e986a490d0d201ffbf7e3c5c05d1940031791703f1d4040ebd01868a3c2b00e55))) (wm2 0x22c69cb01ed2182e70f5f017c072af8cf0474af457d073a75a70820825711d2b911973e4fed394126192022b82bc1590901a9a16003e43d2af8eb3d57f05ec1e2afe6582c74afd57a698b779a7c30030234fa8e4a655e28e28ed16da7cb0130257857b0aea5d15d1f5cbfc03c8efe4065864fe47e8c3ca18a8f4a3c200202c1941a4992078f51e500901103840f85051f16ae964f752ae08d80d49b84d5528da0ad3349d1d5693e92937336d2f5f86ca1eae03d6b0c0f4632357a1ffe307e803973be806940a06f9d0e0efa1de5a193be4e79a9e62400900ad3ca315200857a0687c3beae79990080901b2015892c90d0e201c21a97ce011b89c8226e387c8d30701298a44085662f09f0a28f41ab295118a4e5f84c434feb9fad5e7e064357a6c93e1e7f02795fc3ba3b870395fa24fa5123a5fd73b971745ca4f823a778c27ffc70c8353d1b2013e0f21c6713c0736cbb0d83643c4721d47570009f83ccb6ec767f0e31a1913803919c56a217968e13a1414664b1f98119565a6e1e70e701c15ed3fb4ed4b2cf046dc3bc1f8909bf3878b231f6aefff18ef3613cedf1e15df3cbb8dbe9b7917676f8099ba13274c423e26609989899bd2f68bd83c67cf193c65778dbe3f1f915dfa6211f53324cccc41648748000f901185957829cbdb592de2a3afb793025f5d35f131b39f7bdc8482136284c664bf7ce7dcf281456823097cc9e04f10bc49c60d30605406a300301245980a020c8998540f3269e3824daaca05a324cb0ce44e1138d3a00804030134804302099c6e7c0434753c51fcd81430643ca4507cfe9e6f1d8b15f5d4a73ec2c7503a4be27088ca92e51c70349357d3d28d87cd904698d196ab7a33f8c2629da357ade78589cc414ae24b861a5679c755c15131c4e943cc1c3f81e1206641e5a35e6a35131972c81ab35e8d17203455ae144f49e22afca1ad5e05a3df20404965f25e705d14387ac14028b88b11fb7682f61b83d6cf59284511b837436229a478c1ca7ffc5cc320d4f4300e1013e0f21c6713c0e6ec360d91d5739490027e0f57ec767f0e31a1813003a6d5d1fe3a6ae3037938bd1966b74a3f9178f203c28fd637d3869e869c21a421a6bb34fd9a4d8dfae1a74b371662b30b35786a890c8d401cad10ad983663edff80b90367c08a1ed8856cbf9d0aa6c89b20360ece8096b4096b896989a4269a386d9aece2528a5ac096b9e96ab66220a34363700718d21e190f95f4757f91bd8071afc0af343f853d0af02bc5b74c5c637ea37e2d40b50bc73f29d95f029c583fb0768df9b50959e6922f1d5e310c51a1d1cc038cff5d1cbf274098be1664d8aa2c163d3e80de53f49f83f4272867ea6b8291c6bc9f953c2894635088a28fd205a9856ce67215f233321e385882bc2a763309a2a0a8ec867138bb58bb9fac950099b3e2ee2a2a95c30c6a605900f7c3cf584599c1030fb14803420427f547b2370039fc7814003f15afc060848a48a123bf492f9411a4726123080349cc710006883513276bf24be7d04a04837237ba2769050c07873ec4abfecff624c8f27370157bcc8c09a6e2afe2bbafcc0706038be548991e6c2e92f2f0c54062a254d1cb284994265d13780f7d499ddd7e4bcbcb15098a8fcfb410681a025c0395230266037a81690108c0066734801180330143d12df4118008c123022df13d44b7c02568256a2fb15be02992299729940b6787a4b7c1256a256c7c404c943e21201178922e8fcf7a568d08808df34411447cf719311408922ee353d1b7ab7829c29e266576575f57534273b7929e29d3a0c7a535050a0121e1a80389284ccbc7ed536533e4c20f15030933c2641e3e8ede24a89904c8e010ad25f0e9f0e0b0a0b0b1f333df99df0e4c3e09864c2b8cc89c700542b80d7a154041c401cca800a8d11013502a00a8469431063028c1181706303b9150018b0b8d7078c10188062d81530246543e4760f341b8440101800a4040ef1219273a53584d69042064f35843142edc51a4902ef2cfcf2f4c3a0fe01c9ffe67d789cd1e517940f2438e651a70f2f9469a4e5bcb04e453948644cbbd469cf3cbef9621aa34323400780a94d8e0c78112080c8cc34e433780607030cd3537886110c10b8f644962b5041610c4e043024018611c64300303c99049948303c99042f41e5d)) (d 88 (wm2 0x4574f43d8d80591810319fff1c1d3cfd19c7bd5dc864cfca9c2442450cc0d48d449849c44cc9840adc819fa3f1376a719120269344a4e81e83436308078e19ffc79b914d0ae27bfa66bd104f04138bcf971de563e3dc1ee4bcfcbcc9e60831104e082610628313391efe4e6f39afcac7cfb8bdc7e209c1c5738fff0598f4ffe433ea784734e40c45dc8f3c29f0680d217793646c048a744e0244488f2fe3a44cfe14f934468fd3a0bab7c60e7ff0acc1481186c8bce055008bd97c14414517c408808839d4479c86cd7d17c54494539c79c3d839c9cc039006705d00fcffe2b30a4118d92f302076012f6be14428a5f1044088723d10039e8d9df4be344a8a045f2117c047d0117d022f01c7343831807189c1cfc07467e804a081f47e87c7c1f4e8d51828050ae4d358fe712655dd07cf3537464a1649a05ce79c98380a4121b17003907ffd5f077806d82e2af36089244ae62b14189dc16ed5b06a03512dea47633811c7c62041f0773558e0d2b62d42cd8b188ce267419808240d00e601e7180bbff83e98eec138ede615df36f26dcf6f0099b2149f0423c23608d99760266e4bd22f413074c053015dc36f3b804577e0847946c91b42ec4bb417403d4067c7e00f9d91859811787de986913c8a3a3ed6d390fa08fa2ccbc28f8ec4a7979d27c5ce452143b24d5a21d8f648fdb6e5e79cc382a87f7780ef088b09da309e612c2f10df58018035631d01e210be14742f11f8d3778b9c0cf117eb271a90d821b011611a411796b8e05c87448014206380c068bc0821e313d4ce3940792cd129c954e0380600c187eb3c22a64de8a73d65455980300313b859883a2b0fb3eec3c1fefc8b2d2e3e3f25a851f79ca704758e903282b625548b8898a40447139808040213989000906962ff2ba0168a482619ab009024822057fb15482a2bf12c05532b64aa84246420904f2bffec733a2d3341e77b2bf8f3414bad6df3aae7c3e43cdbaeae9707b63cc3c9e47277e39ee579d577e5f263cfe146233c300079c181255e2f80e8cfd00861267e87c7b57bf460a014174148261d358fd710e4a2e6af3cd49679463e8c942bd328b5ceb971795bb054ffca5cc47605c60f3c44435283c907383c13d1c5d027bc18c063195213d8262498aa66388aaa610799262188f027bc98c4633387a8d0e0de01c8abf286b578168f7c81012597c979c17450e1eb0500a1b71c4588fdbb417b0dc1eb67ac94228ae6c45155e3020ffe9a2cd7c85cd81cabc7c5cf95c95d1a4abc9e9c2fc2fc9b4c1951950d117cafd0d03948107d32c9022fa7a72bf51a25a56209243a368076010b24dffc674e939c7871a7d75d0eec9cfd34cdf13202641266f788c13379156a2acba7f930475c4dd3eb95132743e9a66fa99093214cd899b461ec24343b807bbffcc066224409a023160676a4fcc0b4c110831a0831831c0638e138c6f28de7f09d18182ef1606816a78106326388c72ba1311059a191b803c00810c07c02c81aa9c88ff3cfd3b6e0c58013ece811a2e3d1803ea7c29300fc94cbc183a4660900e66fb382601e03321d8a15d299789807a4c03e782a7f299114636c94cb12990ca64494cb97d9c56e264c03e7929964e4f32532c88b8d0c90801e532f060e9198240399bece21990ec50ae94cbbf4c03e782a89807a94c88a31b64a65894c8653224a65cbece2b7132601f3c94cb2727992996445c685c7900e3b) (d 99 Vzy (d 108 (d 55 (d 17 (jU 8557201 0x191e47d561fea158115b64ca1cf459f97c7fd0d64ff3f0ff9) (d 70 xwW (jU 9542163 0x1578e447915e16f3d05741587293a4e5a0e9ff4dab8574e99ec59b1))) (d 98 (d 4 (jU 11737745 0x179f82adea5c86c56204cbce579d179b58d9f3dd0bcebebcf2f79e6f3c1eec) (uYK 0xfde681f4f855f4b98a9)) (d 48 (wm2 0x1ec228d2bec08c22188017fe38586a0519833e200b916a63093aa1268e3ca8af300bcc2a40e453888b527e2d48e9b620400ba067c485f31e5517982bcc45798571571a171d803843d16490bff844cba78bfa26f7acd20b5223324c70fbef704672a49480e1a48900708e12e42fe44f4a6fc3efce2729d88b6dfcbc21ffe63ccae23370d96fc55e2af30b895c95e28b4057f0ac0561f5c2be1bb2ddbe9d61e41b306ff80afe5584ac71793ac43d206746b00e79ffe4373206227d9f798a37523641bcf23fccf20a9805307c1c783952230267bcd11b83cf473c88a6094c1f8132706220b343033807138cfff1869df1f382c80ef3d33da350d42a4ea014da6052280266019f9f2d8f509d4aa26123d091e04b70233c091c0e3121d19403d53feb1931943b7f88b080be410b38154e026ae4a8319826ad0831880808808154d7f8c23026ae7caa9888820d0b8b801e708860eef0f5fc17b078abf9960b1d2bf55ed07de98a7509d5d78e9a58ad78d88d47c9fde9a2754f8cdb11d5c4546eef410f09d59d3f81a3fd24082be53408bbb901d6603092bad5c27223b39c9221d36f66298c530aa826000320c08390318da00c063805a40fe07ec7434c70fff480983105b38cb35b014000081080080808c804904800880249016c0652049d813b369025229a47148427644ee8d208a6d7c9ffe1730e41d4fa3733e43ccf94f4ee84c049f720e610c388719e07cc5b774f26a10434e68604c00e311941ffc3d1af10b60315746702352b12b45733415f05f4f343f2b2e01020f8606688be5c030045625682a01e834362e8077a2c0822408bffa64675c97a36b022789befbb13544674a6699f7d78308cf54d2981d2f04dd80e91d25e844e89ed4dfa67dfcfe920918dab9d73fa6b1e04e72009768272021e001223a40202e0203c471f32222009a4d1810100859490e09601de6507ffc8bc6bf10ad1d5f206c1e739dd08b07ac8f353605e007811e743608f7322d1cb0020ff79e26c23c04f0202bbe415df00c73805bdd015de045468787d00e206ffe5efc581e23e310efa016c4c0e7e633f18188c0d174e693615218290cf6be3c1729701fed7d181e103760798f293645219290d5db5e226d34323c00711ffc716c0c6ba822f55a045e41076d05202420e19c739323fbe809f88e35ca79b444849103ab3113da78d3e1e7f17efd1695d4d198a6238ccf5d2156c601480902ad9c02639aac18e1c70f14b460e2f813ade019c809b5610d49a1818803c6260a5a76818e0440008a870168420a0843c19aa0d5e10935a062d1eece0c641ef0756ff0747fa04a0c7d7e9f5742a07be3e8f169af3e4b29b6f51f413a120d615886cff0913d23bf17abe2cd8cabd35d85b95f15d34983abf6421ec8795c9a4bc657ad23e4a1ec9495d4890cdc4e1e4d7e05a35f809620be5f8bc9afb42d0a4650a463d7c7a9a35f764750a4711ab2f42004a604d00e4cfc7e8f85932c7a3d36b8ba47d1aba83e6a4189c7e5e053be8c82cea4f9a958011e1978ba2518718c8d0faeefe47e4075ef9034502c37d5de2ef479e14f0967c77ce79d1bc929dbbc0de2d87b2273c49e12f19da12cfbf0b49a1a18c03e122d2ba7a082cce15dda61c675cd8fcb14731f69ea0730f9918f43964cee4199bc49060d5c4879bc05ee839087b1f301c43aab29eb3782f0c199bc579120d6341c59795b63d9762f5af49a3d619a4d5d05f196ab417ad3d1d3a81cf1a32f2bc7db13323d98caa6b4f479ea2b6b9915593de6a3ca9f2bfc8ba3dfa5c83eabb8af93eb3ef07410459a3f628e08fea0f6ee66694688e08e2fbcc114125bb307c52b132d8520d0f8d401c4d11e5164ee488fd04a206240833281922940dc10372a82dc98cafc18df98e12e11e5c90372ba554b645363e43dfafb2f91a0cee2af44707558ad3625f2402f92125c1fdcc86cb0188dae6422f9211112f7e226b173959df0caf2892978a751ad64d0b2692305e7af74ea7d2b26954475d90e587ccfe3e63e568b347c6b8ba91c91e3e019e705270df79741253b2380b3e099e705a009c9ec5c896b1f48608a7319cba3000321811e0090980865ad07f0bf0198198cf184848cd1c4485e1951bf059899a02c47844e60ee5fa17efc838e7e2702f0003e2b34d530c4314bc23c1494600852df1bd4cb14c62f6309120e0343828007f7f16fae7d10a17768ec3d4b636c16a4f485e28050222e143b85e8f1f9e1de97c4bde85e68150422f4a191557f89c29053e484810a42420497b94690be1bf20856c37c323f1130173c26c028c98704a01e31edd5a59) (d 104 (wm2 0x41eb208b3af8207b00b06099c3ff1814e3d19362489010ddd4a4380e07e924d13231042630812340c3c148d2cc9a92e1010965aaa6a934a038e48786100f9ffc737453265727bfccd7e6bcfae3ba758f9ee1ee1e413979faf34f30832413ae8328326747bfa737b9afa758fbee5ee3e413a61a92436378071830ffc6e60d3cf933777694c1b0363e229c939140267748a0330260061d1f302ee299d316c52048a9340e39a1b16403d91ba47860fe8cc9cfedb060fd43d3f65a591ba6e68d5a01c84a3c2c00f01011282c1c01c63a239c1c41c9503501181184a80153a7d2b32f013d844d0da272100e0fd5102b6c4015e189df0204788865aa031e75028dacc79c213d84263ce41a1b501c84109df00e4203b1e70e599781665e059978828daa4239f2a759b462119623ccf8420e497cad3a24ad5476fa256fd03a0745e8210645241e807cb90457d803c303ff17e7000d384440b6821812246160f00721ffcf9cd9728dcc532cdd0617d730be48dfc437e20c0830486f9185e086f8efcbbf3f293f1df021cb3747437e60c28308437810dfa1b10e51a1b1d4038fff5760cf91e8007cdf00182e3d18058cd8604a01c697b51beac982019768616c0838120071269d534e32a386547008ce254701c0e4703a0b284c4aa1c0e01821b040ea8e3b9f80e7e008cea23388e2e5da8e3c2e30928042885041501a5215494a7890220341129da83502aa5443a71f955e402200770e29) (wm2 0x9cc22808d2c8ba222c119e60695946d23605a3c603049bc8c4ed9678fbb8ccafa2332508a04d30829799a3350c04a018337c7df3b0416607fe313cd742d02a1006214201f26301c8d424786b427e0df82bc07e4a006db01f02e81007189f8c27a0a301cbcf20f4bf017417a5f8a5022fa17e77cb3a08fd06bf86e45f3dce07ec20b3a1887efc202686c4c00e296105a3e1fe0747fc547008b0048afc9f57a14a35423646b8e05f16c5b6d4e86728eb02243ff17f237100cebb9869ef9a4102a6dd9a8c78a88e0926679beaa3fce48d90931a15104038c8a9fde586481162009ad207fc3c9a0d82c283705b85a50781610b2870fdd8c4616a0b000321810e418c9808f1ad0cfe0fe0204938ffcb0050c367de3d9c31902efbedf81e81cf7901144c2f2de4dd5e514a30e72ba2e4bb82e2dc4b8a77b29ca494485974ae127343229807c3904428f060e3f9a7fc3d19ff064c50c18ffbf3683a747b81351dc030eb94e3e7f7780c0d1ee0b066263e74577d9f09a2e66781cd5f11919eb35fa1e2172874892ce0b9398a228a0e273ea1e7a176810931a1814003f5e2b7487888637cfd0b1f0604b03a4305831f20a698283b8ee756b56234234c3b8535464526899a5b56634a351d0ac24068685800e248b5f95476ce13a32336715c88846cd616562868cf788564f7494cb29e029452b1c9d3de7a15654c4f7be7e7fbfd426f22a14b4f815447ab01069ca748930143d7c1d1f264811024028082051e7e967640f115d5f60160c0b970f357fed97903462e01d199b0700643cdc5a530d01a08b99702e06d0d9194364c64ff902af4c6cb393532d0b94be28730e4c9c07a09110e201dc313f4c337fc6ca60b9a6029776c1191009ace9e2e6c362e1bf8c0d1d0e3544fdd9d4ea45269c09bbd3c5dd96ccc5c78e3089ff8e0c81a8f3367e1d93a3b092124c040c9b2364391890e0fe2044e4790b1e60ecdd8c92011d310a78cf44e01e7343a3080799bdf9bff8dd3a9ce3c71afae8743fb273f4d337c9902641266f4711c266f0455e11575e7f930475c9bafae68993a1f4d337d990a64330f592191d0038d322d902d646e4f5747a7fd18e002d380a0ae8d187702d5dcd45a5746d6c8444188a8fe6816c096c4780a3c7995d1cf8887e1cb342e34007db73f07e3a0f018a347006136140c807ba1e185e7cfc0390e021c9e22467105ddf93cf9f80723e8727889199c8204d8603c01c99f3f801c8f88791e1941028c281b00e894d20a70c4e4c80426e8246820d3b7e2446422b4447e95d88f35a02ceac22671e25b3a82eeb1ac2b23942a82a8f82e9ea8aaa146352a25007d410700cd523718ed10407394497cb8e90389f228824ba4109537901a925bd29244a25e05e34a14a45117239233deaaf0890ebc7b236b15a4d))))) (d 70 (d 78 (jU 16028303 0x62e31d0b5c8f913a9811340f7b75e91e85e4d7e643f72642d61145cf9455a71f5f) (jU 7478032 0x5147c595f1c5e9e05f1954182f6521053feb9010251f)) (jU 9607825 0xa1c7bc883227a090577f5d571dce9e5d37499a4e57a9fcea6e9))))))))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨r67,⟨r68,r69⟩⟩,⟨⟨r70,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,r80⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨⟨r105,r106⟩,⟨r107,r108⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def uAjq : RArray Formula := (efBG (l (q (qfE~jVz~wf1))) (l (q (jVC~jVu~wgh))) (l jVic) (l (q VX4)) zrI (l (q (jV3~wt1~whZ))) (l (o zGM (q (jV5~wsb~wjH)))) (l (q (jV4~jVI))) (l (q (jV4~whZ~jVz))) (l (o (q Xg6) (q (jV0~wjH~jVu)))) zMw (l (q (a (VZq~jVI) (v 9)))) (l (o zRt (q (Xl3~jVN~jVC)))) (l (q (qoN~wlj))) (l (q (qTB~qdW))) (l (q (wgN~wt1~jVC~jVv))) (l (o (q (xsO~qz8)) (q (a (a (whJ~wsb) (v 9)) jV9)))) (l (q (wgG~jVC))) (l jVil) (l (o (q (a whF (v 9))) jVim)) (l (q (a (wfR~wps) (v 3)))) (l (q (a (wfR~jVf) (v 4)))) (l (o (q (whr~wtB~jVP)) (q (whr~jVp~jVY)))) (l (q jVtK)) (l (q (a (a wgH (v 0)) wtN))) (l (o jVtL (q (wip~jVj~wur)))) jVjK jVhS (l (o zgh jzl)) jViy zjZ (l (q (a (qu9~wjH~jVI) (v 9)))) (l (o zpw (q (qOA~whZ~jVN~jVC)))) (l (q (qu9~wir))) (l (q (wgW~wiI))) (l (q (jRW~wiA))) VhW FhW (l (q (jVf~wtB~wjk))) (l (q (jai~wkN))) Xec (l (q (jVU~wok~wj6))) (l (q (qnb~wlk~wj7))) (l (q (a (v 7) wlS))) (l (q (zBD~woT))) (l (q (a zs6 (m (-64) jVW)))) (l (o zpl (o (q (qfE~jVz)) (q (zwj~jVu~wgh))))) zpv wvA (l (q (a (a (a (v 9) jVv) zYA) wpz))) (l (q (jVC~jV9~zPE~woz))) (l (q (XnQ~wk7))) (l (q (VHz~wmX))) zoO (l (q (jVz~zuL))) (l jVie) (l (q (jVm~jV3))) qo9 (l jVi0) wmc ws5 jpd (l (q (wgW~wfP~jVj))) (l (q (a (wjc~wgg) (v 0)))) (l (q (qUs~wpd))) (l (o (q (whZ~jVz~jVN)) (q (whZ~jVz~jVC~whD)))) (l (q (a (a jV4 (v 9)) wj3))) (l (q (a (jVtM~jVO) (v 2)))) (l (q (wh6~whF))) (l (q Vwz)) (l (q (xJg~wtN))) (l (o xBn (q jXH))) wv8 wyf (l (q (woz~jVw))) (l (q (wpz~jVd))) VYD (l (q (jVj~jVa))) xti (l (q (a (v 4) jVV))) (l (q (wh6~wmg))) (l (q (a (jVtM~jVL) (v 2)))) (l (o ziO (q (a (a zUP (v 9)) jV7)))) xrM (l (o ziO jvh)) (l (q (wkI~jVs~jV6~wmg))) (l (q (VWq~wgb~wmY))) (l (q (wi5~wjc~wk7~jVX~jV6~wmg))) (l (q (wiD~wgW~wmX~jVm~wgb~wmY))) (l (q (a (a (a (a (a (v 5) wjc) wk7) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~wgW~wmX) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) wjc) jVR) wok) (v 9)) (v 3)))) (l (q (jVA~wgW~jVU~wlk~jVC~jVP))) qVQ qSc qsB qHC (l VL2) qpe (l (o (q (jV2~wjc~wiA)) (o (q (jV2~wgW~wiI)) (o (q FI1) (q (wt1~jVv)))))) (l (o zgh jeR)) qDv qgC (l (q (Frr~qMU~qmx~zNB~xN0~whX~wng))) (l (q (jVp~wps~wiR))) (l (q (VO8~wlm))) (l (o (q (a (a (a (v 6) wjS) (v 7)) wlm)) (q (jVtN~wlm)))) (l (o (q (a (a (a (v 7) wlS) (v 6)) wlm)) (q (jVtN~wlm)))) (l (q (FPd~jLm~jVD~zPE~wng~whD~qpv))) (l (q (a (a (a (a (a (a (a jVsD (m (-43) wia)) qVF) (m 24 wgW)) (m 34 jVM)) zOS) xio) (m 32 wlm)))) (l (q (jZx~wxt~xYx~wgW~whX~wph~qpv))) (l (q (FPd~jLm~qtk~whX~wng~whD~qpv))) (l (q (a (a (a (a (a (jZx~qZO~jLm) (m 3 wgW)) zZI) zzg) wmY) FVP))) (l (q (a (a (a (a (a (a (a (m 21 jVV) xw2) (m (-22) wia)) (m 5 wgW)) xpi) qe2) xqu) (m 13 wlm)))) (l (o (q (qD9~wk7~juo)) (q (qD9~woK~qDY)))) (l (o (q (wmX~xgT~jVe~jVB)) (q (jVU~wps~jVp~wok)))) (l (o (q (wpd~qeF~jVe~jVB)) (q (jVf~wlk~jVR~wtB)))) (l (q (a zBT (m 64 jVW)))) (l (q (a (a (a (a (a (a (a (a (a jV2 (m (-15) jVV)) Vk9) (m 21 wia)) xCd) (m (-3) wgW)) (m (-14) jVM)) jIg) zyW) (m (-8) wlm)))) zHa (l (o (q (zQS~jVl)) (q (jVF~jVS)))) (l (o (q (qOA~jVL)) (q (jVt~jVk)))) zl5 zC6 (l (o (q (wmT~jVJ)) (q (a (k 3) jVG)))) (l (o (q (jVb~jVJ)) (q (qf4~jVG)))) qRh qGX zIH (l (o (q (jVD~jVK)) (q (zss~jVq)))))
private def wvM:=tree85 d (rL8 [jTL,Xhx,FSG,VTx,jyI,FBQ,jXZ,Xns,FOW,jTx,Fqi,Foz,VXG,JrGz,JsGz,JtGz,JuGz,XkX] jTL).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uHI),(s 5 19 16),(uWS),(s 5 16 21),(s 5 16 20),(uEP),(s 4 14 25),(uDH),(uRo),(s 5 14 18),(uQZ),(s 5 15 16),(uQ1),(s 4 14 21),(uIe),(s 4 12 25),(s 6 7 5),(uLZ),(uFD),(uDM),(uaI),(uLC),(uD1),(uK1),(uDT),(uV9),(uRz),(s 4 18 25),(uT9),(s 4 14 28),(uRp),(uJ1),(uNZ),(uXr),(uPM),(uDU),(uE8),(uH6),(uQo),(uIz),(uA7),(uB),(uXS),(uBN),(uS7),(uCZ),(uJx),(uEZ),(uEG),(uFG),(uYA),(s 4 9 27),(uAc),(uHH),(uBj),(uIR),(uYF),(uIy),(uJp),(uXk),(uAg),(uWZ),(uV3),(ubB),(uE),(uLI),(uLX),(uX2),(uKJ),(uRc),(uBB),(uMs),(uJv),(uSa),(uFf),(uL2),(uTE),(uWh),(uHk),(uBw),(uOl),(uZm),(uD8),(uRT),(uTy),(uLP),(uDG),(s 4 14 27),(s 4 19 30)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 7
private theorem uCo5 {c:Context} (h:known c (follow uAjq.get 25 false)) : False :=
 Gap74.udq (d 71 (wvM 0x1b1d775d14c04d02c83c3c6650164dc390890ae8f8cf909838914785c038ea6db5e476f4d8368ecce26e3b9fb33fe3cb0e0c8f6672ff98641b9138c8e6bae4d0358400809004904060202b0872c23608758425844178117822c212c204ae91ac7b0812c37178313c2fd02b08058400809004904060202b0872c23608758425844178117822c212c204ae91ac7b0812c37178314c278c4b39116019cb12cecb3a96605992cef60e3f7d45aa6c0d80015599671b1bf0932294118073433ad75dc548c090eb49b3502ecc3f35cecc9e0d6b6ca39594751cfecdea33b6b86a0ff708181bcf5f320c2bfb93fd3968fec73273be5e7ff639cd8410d4806a03911a26eb090390eb0a32fdc1a61b211d18068517ef696385fbe17ee096385fbbf2d6e3dc5fb8f2c9ebf05fa8665b7dfa17e9796cf5f8c3546a5c6401fdf194d4001b8021d98876086d255350676e014d4214d401db9d3d1dd230390ec10d50ea6a744b05c29354a203867210e07c988a644e9d9c2ed22ed35db02ed12ed872126145db05db3bb7df859d14989a03f21d1c64b386991912ecbe12e92eaec972876973493f43c90fe4320479fcc483f4394bef88807f0c963834c46225ccbe09724b95cc977a4ba1c90e323c832023de6121d2e297df841514b0900385022b) (d 22 (wvM 0x771b1a19263a2014e1342c811f9a0f3a7809ee603939815ee64f6506c771805072ef730037dc9d405019e531249f2be1f43497464dc7a7b09c3b0b9b15c330bd20c1c65c767649ee1ae3dc2eac2b0ce41b1189738bac8e64ea1d615a0248f20800823694010a08080c60651b37649411b67602831b13651b94012a87616c39421b21bc36312887be361253cf9812ecfd68d3c8e664e1fd2ffcf9d1d3d8ea299cbb0c87f16c00a314010c817260c24184144d404b9045165002e45513d4010c21405b9085121471443128771b7d0c0371bc4781618ec4bd4d405e6940689ac39e29439e86846a1bc48229406939ede100452c2500f0c0371bc4781618ec5ad4d405e6940689ac39e29439e86846a1bc48229406939ede100452c2500e24e85384d0b2047e8b083a78090e6039398150e64f65194a01812e8730249d407f94c411bce398682e6044090082c32e608d61251b98135b4cc1333cd67e60b983e608d6f330c3f15ee9ac00d0410120102c242c462c4ab123040ac47c10a0d841bf6082589e0d8c3c19eb06564f3f2e09e8e5f6c2d60dbe439866f0af5e7e608edf61d427c3617c48960ea998240399bece219906c50f79807cf0552601ea5322518db4a65894c8653223bece2b7113e532f2601ece94cb27279a532d8838d4a8dc03862a03e87e3f4dfefdf15e77a3223e27db28322648e7e4913f2e77b3aba6528a32d8400d4b090039d5d1310617236002e196c01410d8ec722d88b6216d26b1ad833639ac33620d746b34d9e35307e2b8fb03b332f04640aef46233ba6ee5188dc8ceccebacb2714cb12250988f33b2cbf0ddd2312331bac698a427f23561999f707c9e003223ef8fbd3ef4fca27dde516073e91f7389d7d47c5f47ea5cfb97df3138646bff55f18ac2391fc0899f4f014e202dee528badafeb1294442cbad8da2e9d3920f474e33c80a823fad8ba7f3f5914a2294c42d54a986acd4c0ca039da7027817447f0f4741e20d41a2b27283a464f60c5f9693a41bfc30819a930f0072c510186022f22a8555015480f161c437883c18708aa15c086f22a84aa818043470f06a848730de25c086f315c3fe46a40671ac180fd2014fec1ed81d2c22583160705831b009961be0ac01b028007b076607cb096f830b4a29515807eac0e33305c116400b006ff34de60a460d9959c183670526f47402c1470553b05f0d3767c1574030d51a94158072237) (d 119 jyI (d 19 (wvM 0x75743ec3a889043fcba3aef5cb40123b9eeceecaee843a7ffdcf40d07769773e10635282180e6cb17980230dac7d7cbdc5c8e3589a717ca7682ec6d3ab89895887e3589a0a1a7a89e2196e596633942049d7d6e0ba234e9c69c685631a7281e01828678d15f1a0281a72a27e2115fa945ccd57c94cd30aecc6195c1f822e90ff3d9ad3e1414f74878f986ccdd1d16218ba84ebb6282a60a9dccb35b92f3fd8bb62a2a73e14635222080e9a026190a657a38ac1319a125d5e8f43d5b4ad4f8a5b8febdd5eaf53e12635262000e0b) (d 99 FOW (d 26 (wvM 0xe8da0880a6489aa02387afa69da326c9bc1e6625772e80a55b6899cba7685b9c38c9dcb8cd03c454bc6270a8402c068f7e9b57cd8979d02f06a57e908a15f823f027a6a8f16162beacacac2c8e5ac4949ef883e45899382f39646b4e5cabcfd593b628f3b2eeef7137f58bc37f139d777374662fedb62d69e770ee2eef772ee5be37ccc6347ca713132d02468797749ce1f53479cea4ec84f3683c206a4e5f418147eda9b43e4824293d22910e0723d03c24c4a745d01c8303505b74916fb45ed089f159f1ec159e89d6decce465c02eb366b365d0e6c5a2e474edd126c9d19ed3a4fdc029a7e1d01d06b369d09d19d34c6e45c96f3e84cd03183b44cd04d9de9beb577d6c76d9e0fea24dd15ba2af21f432e994f2f1d0ca24df0f9a15c1fd448ac78f20f237459e49e4cd423c7343c6786d0f00c9e8b0db87a1e07b1e7f8cb4c03a73a7301d62eb30747ac60141cbcb4c00cf100403a7501406754c5941ee89b814e05e00b4f3ac25e7e0be02d1de673d99ec93cd2f2a399ee96692f80bc7bcca5f04f0278cf689e44f33a96c2806a686201f50d6ab7009a15d1de7ee712b991c0e645755b1704e609cc10f1e3d31827bbb2c7a795d9d6c52378820410609d410a08cea0ec633fc8801710200121420208055c74e148c02721f73b706dc12dcde815006dc87a102060829f72ae00b702dc6dc22dc8b7c3d0c623dcc90606a166a44ee5c47d38d18fe0f831fa2ff63e7fe7f2ee098099599d333a4d3f4d61f49b3f9774c7ee5dd131268933b8b477b4e292f8401000ad02010210188e502b940472039240f60a0032a00caabcf84f3e10654e19540040431a3d8284e601d82840ca9065420caf0e07388da04cc7665b225de959f0acf0567e2b3d985efd6ff32e5157d0f7ab265931193d64d3cb62327bf81dd2ede25c12e181dc92ee25c5931323b8e46fea1ac06bf88004013e7e2793e36b7a30300c5b8ae5d85be7eca32df3a32308c8787e6bc15f1c792011ca787433fb13167be7eea8e6cfe3c7071a98471a5a7f370cdfdb23dcf71eb8b99c8d88c678f14e04cfe263ab63f55f152f4861818db8f1f27b767f6f210f16ee1a6264387c63a51244c16c5f8b806033d4df3b2badf76190646cf1388e767a17dd7f3bb2cf9eecb22ca1e105452e2600e783adab839181be7347777f7e2020cbca7a4f7e5f1d9c1d3efd37bbf5050cf662017e29) (d 27 (d 82 Fqi (d 121 jTx (d 16 (d 93 (d 6 (d 106 (jU 11833887 0x53708a5c4c5d92192951e3d5b5d78c6ad3dae8ee6669d9a13d799a09a781a5ed4ffe9069069f64864aff399a09a19a7a68a689eec4fe97) (jU 11835935 0xaae07aa165c99a9bc7cbb39334c90cbab260ad47e98c8b991256c644122e95a2d56fdc2ad156ae4ddd3fcc88244322ea445224fa891ee5)) (d 116 (d 84 Foz (d 29 (wvM 0xe04b031b93c3f2f0cffdfcdcd9af25332b91eff5c827a209ccd7c2f3e9c774f34ac7c7b83dc979f9799a0c441382098418a0c8cea7bf939be3bcd6b1f5ee2f7278827835268787d01f5b19ac19fb1fb00415e47f0fc1fe7f6d60daaf3f8fa78797a1fe7ebd57ffd83a77f581997f7cc0002f97d3e1f67fb3581b2adffcbe3f17a3c3e3f5fb3daf2affbd84075fffdde02c0798cfefeaf3c443dcf406267e05dd0f3bf29f01803217793646c048cf49e0244490f08eda5dca7d0620c9f3d82ce687c6901c52ffab206e03a14a4b2250c96222c58a584587667103f056e7e644642583f2c12c42c34b27841fc0adedc5573c4019123d810268b10362e9a5d25150d8c62295a174c37526264acc24bd4cdd4048849a00c8b1743f1202b52e9ce6eb7d4c6271fdb504364c03c3fe458dce06d23e689a214760f511f9120539a14f6a86dc376ff1baed2e0a6837f70b88cf6575baba0dfbac180cbf1f98f8ec5a8d0d919f5c2e0ebaedf8eb462327b58506dc46f1e52c3c3c819ffc7e590f15f0df2e37e5c7c539f46eaa36a89df283ea1507ff1f846e044e29d542a51bcaa550c28c4a746401c8310492935c26c0e6bfd311c30e209403170605c980709530677aa21c24834004430813bd44495c42a0c3d69ff392f0cffdfa6e6cd7914cc5723dfeb904f6094cd7c2f3e9c777f58f83e81ee4bcfc9e61e79106304a4120418906433a9efe4e6fbe7981e6358fa7b89ee4f82587b67f50a7a1c07333dffec53c1cbf28c83187c6647bbf53c1405219e1b26cc340d1ff4ccfd4fca7a288a4f0d85265cffed733cc67df8478dd4b41d6720c4cfc0bba1e77e53e1a0690bbcb64d80633a4e0188647a0478dc437fb94fa689a4f9d82cc68806901f51eaba04b7885c6e8533cb9c6e39a3adbe1939a38c1e65dbb3f3030059cedc1c06a584301e09014ffe39cc1f6651891681da5af51f6b5dac9b55ecd3cecf08982267b107660ad8a8c615b3f29e6310229ad7aaec83b29e767a44c913673b0c35468747701d7ffd350479ee05040d656291c9ef49eea7abd9279d9c1640b27670ec82904dc61483fb3b0bd58a27137603b09e76745922ca1c6663d1ffe8b0093811fa7a3c9c8f2a3fd10200202030671631081c319849aca258a3a2795f45b4488088180c8248ccc3506a6c6101cffefef6ecc4443ff986740040cccca09c9b740b5d0594cb5c02e042c9df49912f95d2f8d2f97cccc52f8ff49876ed34999d2f952f8c49868647201d8a0b662ba52dc3a28e1c61d0804587763fdac4ba89444c2640e36bd0612618e573a3fdaedae74ba9138d8a6c3f8726b7b53d96c0cccfbefff27a43c655d4e2814433868a9c34682303bca0d17e6a7047753aa15186031191ed8a2bbd3d96c0cccfbe4a7cff27a43c655d4e688670d2229a08c0ef28345fa10fe9ee814153aa15186031191ed8a8bffa6363263f03781999f7cfe8be707933d95dfa9c2412a4f44f341d99c684494f4f4a5df29d2492c470473b2898a6bb99cf8080999ef3f29be60e4cecadfa9840452744ef4ccfddb08ce5de534848c4608ce941890b7fb7c14d7719c6f02047c9af3f2b8c38a673d4f298810b986bb4c768e33ce5aecc74a6520a436244368a816804145100b403e2094cb0667f1b80679b3e3f30447f0af31fa4c7b2c3c5c5729c1a0a21764606c9953dcb22ca1ff1e300c253a509463dc1ef3d14a48d0b3ae2e7e0ffecb98f319fd1c5ba8b6746467e05dd0cbbf29f0201221779361bc818cf50620c8784746e3bd7cd81b129f4909234f09e33c9398d2afb877fd07f5b4b9e7e4e1bf6041e38769b52014e44621e3931f173864391b21c861407256d4c2b04adf66375832f70689a4507f592ffd4df6666e0d0e0d133830789b494e11003a9aac4080eabd3100ac40812a7d3c4c7e0301999f7c94f12be707933c14eba9cd114e42323d815d1cfded93f67ba05054ea8546238239d91ed8b0a3b1d470b31f913df3347f1f472f347bf838e0e53793f837935279313034f6783e83ae2e627827c13b1313f178934f3ab616229f6cacf6ffcc7072ab99f0aefd3e5b585a7f9ef35c5cc9e13e13b110cfe48bc6818f19e3faf3bd3491de33c14eb29c90a23dd29d083a21493482120f45d3f9a1f98f080929ea2a1b3de4a1ecf0929222190074fe06f033da3fcae8e77c988efdca7140a123e9e237879f9d1e49fcfa794f8a7542a325e0e84bb13937124b) (wvM 0x7d7a1c09c618fcd4c63780ebdf93ce5055d3f5f8f5e27a7e14a4e629753d3e4e984a7fa415ae4eb8416b04dfb38a69f4f83e54f8fa3e9eb9b17e07c487ff7c16bcbe4d3672a2fe4ece7be876566bbe5d843c365f65044de8de07e4105e629775962962a87a2f93299f610f4104117da4124121b8759599b3a8f0f492242080735f7d331a787fc7797c5fe131ec9f55cb539539d1671d3acd55e731cd5f46cfd7251e740d054eb42d0d5e55fab30831a21188071bfe1e6d55e1960499e4779e45c84e2937ce6d9c9a13b6813f45049e89e40924a6c98658126899c69674e2727374ea74381cbf4834380b312231cc0734fffbf15b0d3f4117203360f102713f7f953fc03fc77d3f3d0b2d0b54d5133c0336234814d514d5571af47cd70e734d3f476850685533c267931261a1b1ec07fcd4c413fc047c05f3a309287189104651350b8e834122a4664a3088c542a2491d0c7ee3201068442214422bf100a29a2317007822fff02af6c1d79f936746e4c9c9f93704e44d1f8f6330c3e9cd39361e5e53ceda432e5e50ca1a5f47e4cdcfc30f3606c69d1b2365562ad7d580d412241e40727f835f7d3327fc7797c5fe131ec9f55cb539539d0d5e671d3acd55e731cd5f46cfd7251e740d054eb42d093e13f1eb24f80831a231a8071ffc03de0afbd32ce7519757220a60c064383c9e2a10a1c142a27a3c9aee0a68c462f002482a04c43e00b29a2016807331bf9f85286630fc010d23cdebd7e438b98c706250620438954025a811f672f0154035404748f14341f90e01ce003647998c474180abc06a342d425a931261a9c20807fcd4c47b045bfef8aafaf2611dbe2e6bd2590b55e0203827b450b87369d0f2d0203a4a3ad1c9211e164e49ca5b55e4e64f8a011ce3a074439b8e91d2721361a824443d00ee5ac1627027f35311ec12dfe7c517d71308ec844c59ae5086c42aae020304f5242e1cd5287960203490097c705cb1384e25aab89cc1f2404732509487364a92a1861c9510e803fa63631b012f789e4a58ae4d3d795712669e1e929a3d4d53642f332f259f4b92c9bccd35a7642454e929218a0ff9afbe998a7c3fe3bcbe2ff098f64faae5a9ca9ce86af338e9d66aaf398e6afa367eb928f3a0682a75a168cf598b2fbb957ec351c9e19be939be21826643abc628221e77021ccc0479f91e48f5f0c15fceb823ca0080c64812087151ef6aebf8e5850e9032018701c7e2a84011dfa3e4b91088204c9c44c532b9047e03f4e92ee0b8224bce33))) (wvM 0x547b5f606a24f76e076323d9faef9238d9a48f9be123d5992cfcf6dc9232f86df274726cfbe726ce4804836dd1211233c998b31bfe721ff9bf60b9ee4bfc85052ec3323762eec6d07841e9e3e83c401009a0fbb9f8713761998e7683e4090218a717a047fe41630ff06f9adfd3be99fa7adfeadfd27e81c86369ee3f03000c09c782ae36ff0ab9fd2693e884699fb10e149a0e68e3f43010c0cea498e31398ffc49dcd68e048f6eb3a227e267eaada41fb20fa21be46824ee9f4af8c00c0452bd759f84eb24ebe6344cfd14a24ef023794afac02c04386a0d4e0ee03c522e5d13cc251a667be207d1c2f8489004002a7fd6171633feb03feb25c51dc58cbacddba7e5ba7c8b88e5c412e2442f81172c22a1cdd3f6f0f622981dc078269dcc2a28bb11f7cc8ba37cfd822f1637ef598191e4df339840584c8b8f3ff81a79e01017ad40a09e1614e1fd47fcb13db14db34018bf119b3208131c41bf7d9e3279339b9842bf27cfb33fe7e0e17dae2e6713b13a17c17b28bc5cc514f6d721f90fd08a77f47541828c514f876fbf759cf40c9af287f9afbc2942fc9af83f61f8982f9fa01d01759d740ba0ce26bb1c8df864b53785b02a0f5a15))) (wvM 0x393d0331b18e8d786687cbf63969e8f60e47e45e0e7073816cf383a69c830c670c1a74e3c7f2250f380300e0eb016027c317e18cc5ca7f400f11dd614d8499bc3f5245645c2c60511020b0fdd3ee99110115284853d183fa5d005bf8463eca8e3e8daa3e57ff9b7fa59756fd8d9f5e74ea4d6fd3a8eba591598fb7959159238f97d9375b59a4cea0ea579e3aa3aa747b7123ac3c2d248847b01cebc31097c86cef9e63d82ff08f2bfa4c6325fef8653929ca8b3894e8df4ba1be4df897b7c5b3ff052f2a028253a5094675cc5ea3e088aa21162711a0d10884688c4024110c020a1f3e43677cf315388fc77b8f84c7b4760b539539e0d7e671e3a9d57e6719d19edf16cfd82771e038153ae0b867bcc5b7dcbb13e00c03b678e7f51a96c2722cb3cddb1bb4e4a65d90d14e9393044e29cd3e1f93597686cb592905269d14a29cec0c20068886701f1b1c79022377648db1afd288257c44031d1c7916fe09512a8a4f18369fcebf2f0cffbf26cd9ae42930acbdf578255044cd785e7c9116b1e6be4bcf91e42bee84114101c76d04010444120cd7df1e6cfe443af82be1ac7aaf8abe4f4109c76c31468848401c7fd94c6633c7fa892611449004cf02ea1ddf94e4c85d9306c8029001a4002021afc76be603094e8c464f4900c599de0ea116d9984fc7e81914fc7e83f20606e8d67ea318321bc428207e0428fe0d4fd0f946b164389137fe0cffcfd37366bc8a662b8904e3ab43c1299af85e7d38ee7f58f97b92f3f27981eee0fa120c6094824083120c8674209c7562737afbdc0f70d63e9ee27b89f04b101338a7fd819eaf01c00a74047b0d3711cf33f823e132cc7e087911273114fb8a63f06dd88020826e5301084438698d4d0ba03f808d782702a0d644f1d8e958316a8f628e612c6011e1cbe47577680da301028ea0a13d5c728932fa07b3b13a801eca3e5ec6cacce993f4a44df09b461f10f8746a11904d31449e0d87b2b9d1c09fc1ffd05fc0d9df0bcb33f5d8b3ccaf3f0a700018819e4b54d5cf57c5b4709745816214e8c2313d360b31a1a1580761bffae780fb0c363f076617c89182bf4fd7f3794a0a97923c95fc1558c7b22be576c95f895f2b85f557e0afc9e50067223c04784152f447893f015f2ff3b31159a9f2140714f3cae0c799e3f853d6f3674cf3ead4ed099fc3ae1499833a692947f253f1f3e82854f51513cd19cf14a4f19f3be44c2c7a8e35fc938df27d93d51dcfa99ffbbc93cfbc8e7d428fd59a0d03dde9afd389e7dbe4727ef72b94f58acc7cf08312231ac07630480946b01cf900c7e5882af949e97291b41283437f16a2e499930fcb6c44b4481214ba489233e062648fed7c27f8952b933130822659ae032001f44ae93bb052f47e5eae7f7aaa54ae9eb35e6cd4d66bc152b9b350b85f4759af67eec027f52a57d66a166a2b35eacd4acd50e1ec35384400e93b2d819fc8ff12011a64f4a92cfd261008323b89d097d163ff824e8c064749a41210e2347e401f4b77cdf0f181e20c7c96100780f572ddefac7c6e784013e0f188e16ef1efd2167cb8c4742cfa11dd192cfbc4cb77932cfebf43f48dcfa7cba41267e1c9253c4100e432c9bc7a11717f4e05a72fcd8be3c485c233df485eed63c61b8485c3016dd8f0f71b7a17186ede86f4566827537eed636b290bedad6d6cf0d1e1ca24383d80e35)) (wvM 0xbaf43ae4c2400c201b883be536b80f36d10d802bec0abdf886ee2338886f110d8446720efb46d088068107663e1923e120ef822ee63e1c41ded077a201a1225ef403660efa46d08806823e008f818f8688f8268b251343f41de9077b0f01a252c40721b5ea64b810db3c63601d7cc09bafb18def3b38318df318d833b3474ac0521b50a8cdca2d8e516c2f2a7145b1e62cf6436a08fedbe1b5a2560290da822d8045b028b63a45b0516c4516c1fe2cf61179a1f28c0791a17b16c05bf3cb0bb5180bc05828a21991b905f593d4918529f5a4b25ac4b198d741c91a9019193d03d1f5a3d24d10fd75ab0901a211b4077c8005b8343a800a08c034180267875068d7021d4143a82235d10ef4f98e0af741398ea9bd8798e110ea721d4329e20013085487877a30ea04e6381cc715ee84731c9cc709cc7e23acfba235803435840209006410602185e16a8d82160844955847e62209c82145345d46a86c2112404916088492248449e17ac7804a264084170461331f824620431108123f0c8041e1109024e0cebf6219a835ef8fcd1abd7c7b62b4fa753aa7080a1b2c5eb53783c7de3530f5df26da7b7a582ca9e5128df0fde8f1e2ad6ed79e0f59a357af18ad9a9d5384050d962f569dc1e3f716987be783cb69ede960b2a7944b3512fee8f1e29d6fa845e09af9f1e81e395ecf8fdb095e9f0328d3bad1c120d04cccaa855f4114fe7ad9823d65e7ddb3f5542a968f342684ecdc5b2e3355f1784d7cf13d2078e57ae81c4ae7a9467dd68e021a09d339432fa1159e7d33089577e789ebd5fb94652d1ed0b4276ee532e3154e15)))) jXZ))))))) h (by decide +kernel)
private def wqI:=tree85 d (rL8 [jyI,FSG,FBQ,VXG,JwGz,jXZ,jTL,VTj,VHs,JzGz,J0Gz,Foz,jTx,VTx,XkX,FOW,VHg,VS9,Fqi,VPg,J4Gz,Xns,J5Gz] jyI).get (rL8 [(uTH),(uGL),((fun t=>jU (t%268435456) (t >>> 28))),(uSq),(uHC),(uC1),(uB5),(uHD),(uQA),(uM1),(s 5 10 15),(uI),(uA),(s 4 20 24),(uS9),(uIy),(uGU),(uPI),(uD7),(uMh),(uD0),(uQz),(uC2),(uFD),(uBR),(uCo),(uXT),(uPG),(s 6 7 5),(uA7),(uQ1),(uKb),(uCr),(uBM),(uYI),(uRu),(uRw),(uCl),(uYj),(uOv),(s 4 10 24),(uEY),(uGj),(uHY),(uMq),(uFE),(s 4 16 28),(s 4 15 28),(uXJ),(s 4 15 29),(uIR),(uM4),(uRp),(s 4 15 26),(uFw),(s 4 9 12),(uFG),(uRP),(uPO),(uKA),(s 4 11 25),(uNM),(uXG),(uLI),(uPA),(uZm),(uV5),(uWY),(uXg),(s 4 10 23),(uXn),(uBD),(uXO),(uLk),(uUX),(uTE),(s 4 15 32),(s 4 14 32),(uIP),(uHs),(s 4 14 29),(s 5 7 13),(uBC),(uPN),(uGO),(uYR),(uTf),(s 5 15 21),(uCM)] (uTH)).get (uTH) 8 5 7
private theorem uCo6 {c:Context} (h:known c (follow uAjq.get 25 true)) : False :=
 Gap74.udq (d 119 jyI (d 19 (d 114 (wqI 0x3a7a0d868551c2c602f3758242c05f823e821d93d74b2a6a442aea6a931f81b49e9af44274420274042b5e9b0f7a6aba5bd10a10aa7c3406c545f05da84698e4100f01442548862ce1f892424d9f8941b548849ae614b20b778dcde37148148ac82ede90aec82d3167778dd5227c3906a5c6705c67036d24078034f69b2724c49e934400fca89243a674c90551326ae4849001c7a89249a68827c2006a685405c53c4e265d031f58cbaa7044b338ae0f93d5c2f84b6ead715c9738ae24892127cb93c24e4a584b05d75b7016d0371144df1a664096a3713942250c3f4c2cf9426124451e1a82e22920a242ea581705882c14b97081061022c316237e1588e8e6a0b2ee99e1cd6e8d0deee6f43786f6b728771f31f1818a8736f583fc1c5379faee21cdbe47d627c4b0fc6478bfcb61e9be3720dec4d415f523cbaa3bb85d39dda7b70fee3b8dcc8c9a47b37eab2ac2a3db93c2ce4a5c5805c5849690b1b36443d9e403b9c8e4d9605ba65d30268136b02723561fd86c3f7aa4b181381c74d09b3e2786e7178d5cce1eb063f2702b62c20cbaa3a5d81dfa2eb06fbbdf47fe9fa6e7164d475b0759164181efa9e167252e2c82ed44745c13364af3bf269cd39235da886cf37c4e3f470896e60c588f0d42fc7a3f8f36787035747991cce57b61eb11ae66ede29ceac78bd38f3838b88f0f4271a38470b1a8560caca7cdbd1f2e43e73dfb8404533b0b29f407eeddca27e1883e305a4c3b583e2d8bd72dc18c0d92db5917533f84dae6b8fd753ae5b93e133784c5d74e16815282682e9f1cccfec849d71487793a4e4ea8d9fc57d73faa469db8f093ca9e10425261e82ed45d091ae125f4fa7828d1dae53eda06b49fcbb963475db99e83406b331984d13edebbe71080f8581bb70f6f200c0ef747f234e9a3673d93dd13ef5f32313536f3db0dc070a2b) (wqI 0x239803a1c055d0b068362af0e1be5b7d637c826d490c18ac8f5ffef0d82bffaf78571e7e31cf8c71e300b6aedc7a3868fdc345c351c37b7dc78b86f9e31d2dab9f0e61a981c417543a17eb60816c0939d841273b258338682404dce90b642d8465a855da45a38680682c13152153e63a3f9cec3ea18d1d219146746947cb9b3f16cdf0616e6470c532a401af22f4c5e982c9c059c45c220444586cc1183986cbb96e61dc0608ba2f5055ecabe161a65d2cba07ed8c26bbf08ffecb80328663c4da004fb4ecec3d832064c1d0e0408fa9e87f62c9839838c8a4c4305da1fe3f250684c0a06b01609e83383992420e8830120c1cc9206a1821820c9041924958221f046041944927c3d26c5c5e05d5c1cc2816ca56c0c95e2b6aa642057353d935595183e83edc9ff08fc8d4e28d1f67c4433d68d586cd0661fb0c289e7438e875632743a3a1858aa9095f6e8fe68fe17c163557dc3d5f69d0ee8feac64f8624d8b0b80ba51b0b06854182ea536b6ba20d1bd20d1e46d896596643671b0b389049597a4920929d966496744b122911e4c2618e3a661c39d555d590a4783e9e9fc34b5e08efaff2c0a035241802f3711a262691dde1a67f5aaa0aae84c33a1f3ce8ac33cfc50140a8e83a25d86744e7ad13e2417e0c522c75d33671fd7aac2b4786fb9ee383961ce175e1e4bc335e775c67760d8b74d5f2019d47cbd65865db4bb5b89b57b1b8ac8553721c97c46ec72f2e2ad6754e104af163505e19916a3eccd5c7d742769e7eee204524460fe0c51f677fceea27c3729d748770919181814a63478330891cd0deac3018533233183c060e6af36ab2c4fc3c27d85c8e1ea26031f41768a7d13c2da1f79f9d75c0bfd2bcf1449f2894a242173e82e9e89c7fd3f44ebce13c2ce4a5c5c05de036160d0a8e8d58cd1f27800e283ee46f23711be8dd7c06593ecfc3819c0cfca7db3fc3f25cfb3f046ef035f27c4f25ec58e663ee198fc7dca804c9a4bf097c12fe64f6646fe9cb98fa1f52ff47e91c7dd3f58cfd025f72e6bea7c5623c43c4d0327940793c403058690c21921387d494866af90ab0c7595e18c3486a149f0c618c30bdc32e42a7c5521c18a458ba2fe4ead6394d1d8f4be0c79d4e54e2814589446e25bb71b818d7ecebebf8a754672de1147f756b1ca6a72c72703931863474fa734e241258944702bf7038029f9d7ede53a933afe11477b118117a840b78001622011568f6ee2c46741f87bda52107e4107e17bad2162312bef51623116234588c531eb9588c1107e1107e0bda54107ea2bef61e06f5f4c393600c33bd074ba163f12fff81c02d44d83c88c8f3ec9e678318306c06c51721733990812fd0f43c193627c3d06a4c4a05efff990182f30c0013ec11d562955010413d0741554143c16d09527c30c6c4c3e05d2cc20b8360102f8b174866105c1b00817d91e2ff16c3d37c37206df37f4d0af1f5471f0370ba73c72ab70fb716e373232737e3ea0d405479b93c2d04a5c5905ceae848e994a0088251a185300c8416a742060180d64742515c6cd45dc11344d1f49e67b633cc282d2b1cfec1ae67f4ca9a9602c0b46c0d80b093ccf139b0df1204f6570143682313c6ba4f33885edd0085a8239f9045a2ccfceee8eef5702e0ba2411241104b1d3caf0472411df0c39a9717c173259)) (d 121 jTx (d 32 (d 29 (wqI 0x70f6643911c2c603f178fff87bb4be639b2ca6725e6472789278b278e39b93dd91c69fa0ff1eec321320f31221c48730f310faf98883e233c4491d07f6e18835383702ed447be199f98a3abf93fe47449fc3e44ac9a0499ec6667e527023dc25f4203324e47ca132332afe68f70969ca1caa23d223d0527b71a11f992f84466fc6204e40fe40fe4fa9119893a91204314c41fc73bf11f968389926def245c13f125263a4d03f113f11f83f8a64b85db4a4d0a4d5992199202d07b72011773ed96230c051d2108d0c44b754ea1d5a372c45f0fd69cc49ed518881a108c3188f0c1ed0312982123ad36e2a90e77c8c51e0e67f734babdfe4604098fd5e0bb46073451f98000011f8fc363fb83be8d8ce4ce15f6e27a1ed4187b35c0e661bffc815ffc9f481d9aefd470a8b4841a404819a91026502de7e6c3e7c0704689a7f13d071e1fb357c28e678781bcc1f223d1e23a3c3eca473f5f3c4f42a42237e8a373e19046348888e1e18cf40554e23c5e1fa23808ebe18f868a412907f1d4ff7e351e88e16080778788c06532f8cdebc4e4f1a7bbb82010eef925f1bb8489d6ee48290a381c808604305d0421ffb5f935402e7251fafc80a5f5f917d17e2f51a18ffd60960259af81ea04a18fb1c0740c8725fa0d88be07a03d31284941eb225912d0e1c935403b02ef5c0bf250c0b1ee72fc82016b45f95e42fcd4377ac1c0283dc23868b8dd25f9bd677a0708e07ac94128c6c612604382f02e202fff0458398ce6972077b798fc2bc00003f0bfc111980aeb7101dc2bd0080870b29a951181723ff0258337374f100031b7d1f83180001f841e3176023be870634040870b21a94108177e4d70397ff2041865ae8ff93e9f9b5d749474d2be77693f1fbebd1342d2b48f100f71a8e160807ffb8c6f3fc40001075e8035b828c1c071fece8381f93e2d1c146c0a3270ba173830a08584905d051ffe128f4d798daf31b89c696bafc9479270e7e947c4ac12b18e7704a3c095f26d7c095fb0f896f7c47adae305a128f4f4a3ea5629590e1ca35343a82ebffdc2c66275f1010181a5e8a13fa80b00583b2080858c00270132f917c4a04b005807d4dea22c116300061a804342e82e201e3ff6d02e71c49b6f11c1296e054cfc1618220447e0f8f2318e64480f1dde244ee0b0d11222870e39a961541725bff95f00ecd6710cd90f108d7ed38ff6b03b002c52fc73b62cc567696d50f3797e25f86d64161058871051a9616c171fffdac0399f1fbf202104de7c8fac87a028e0208a53ca17e8fcbe3c8788f5148f0d39a9412417ffa3434c0c5ff0201170912b0806817966656660205f6444906c64e81277b50a33) (d 28 (wqI 0x1e8341b155d23818201640848ff48fd91d00a8672909919dfa4d892c974968179c979c25812cc48b448b9f2d4f908f1d5e5a65e74962968a59dc31268646405e00a2f9e469e6e55e64aefd5d8ad99c497d5481a3934709c09ca4bf82d02c6a53ebc7ec945e12f9170a9334749c5522b47e16c31b2e7cc0f999e7102a80146040c5339f461f48f38c9229c400e201c51e701244480e900591401010f88f3889205d8079c871083890e210e3c36b1eecb20f323813195f9b4ca7fb2c9faec421c7d965aec221c134e232011026a9e134e3130472bf14144ecb3874e196b910e110e046ca10ec843884388ea9e277c110261cc353e4582ea48145163f17829943fdf8a67ae611ddb55b2e60c221497e1cd0600c2097e9360a04c499215ae3309483006c01485e3439a8c1186f044187343c3382e21ffdf8aecf5f98477edbc1e746dc8c32cdc82f5c86ea1cde09602590337c06e84fb36e04f893e487ad7e333a36e0db886e0169f439bd12c44b379b641ea343e4002ed99fe58521021b307e058c97910e04409fb0a4fd98d6155bf08a6086668641bf0b7e2392f140c9614e1f0026e73661fd0c89720866622b35343902e7be811d1ce7f31479f3df4f3375e33df466e7c034e5603aed6034e415d1fe21cf0f7dc5b840f3e1f021780f75e1111029e8eb21d763530f2458fc1026ffefc16ce5f20a8214fececb347309bec5f60da06d298508423b5210c74809bf4be253491848c4c2cfb26d13693ebe12324890824d0e8dc0ba47fefc1ece7f3679fedd9b68a7109892d69e0e0070229c096867127994c4ce26720247d3f89bcca6004771e7125b53c9c04e04f028b8023ba7990824d100f80b8beeff289a417605f7304a0007861c533d50fccb2c32c4a2688fc07efdf6a26aa3a07e8e8147411c38a250a4a269e2ec289a8fdf5b8934d4b8e20b908cf495d41f811d48000e680c32142cfc4fb7d3ed44233d3c9eb7c8467a27add109727e425c9212e51d0183a2e44233dc233e108cf84f5bdb88b4d4b0f20b9da8151312b6c0bf399c00646908c88b7358db5822a272825b2a26beb9fd70fae84848ed055133a89c1513df86a914a8be0ba3818c66340a288058d4350d4f46dd3e4f37c2723d5b3ec7b0380e56d3919d270e45ff4f42ddb19fcec8e2459d9e76083019d14417a9005000308144274ee514e001ca84546d905b200d901b2a8a912a09ae435c09506da381421f0e8a876e236421b24d80543b9ae61a17f53e20c270b8002572ec749052480248453e323756d3653e023716d324b61199419904b6164fa221453e22370a7c0d0046d351991199719961c177800b10527e7fd2c9e322bda3f3eff94bcfdc712091aae1ff2b2590becf7672bc94e9272ffb8dc1d1c7522913c5fc2aaded4cfcf157ef44dcfbc974bcd667b37d97d820083b47b6150147bd292679a4291ec4347da20884f148131456727faf2157ef44de75daf15998cdd17d820083b42f08d854055ef2a493e5662918c4347da20884f148130831a1e16817d07891a427f6d2b9a037f8d588314246c9cd5668899230574ab388d11afd712469a0924689c85ae13d9222441a188e444c89fa361a15f63085cf570dc13c6da68f8c8774e31503aab8b33e33f3cd5d5cc50f49f44e04f1ddec8e48e20215df11e7d3c11e51f7cd9de51f08ea0a13fd84b53f1f8d24a4fd67c016832d899586df9ba4eee9037488c7e39eada54aad363f185568ab6952381cd56d2ab608e0728e078e5b11e76a31f8df94dc62f9caab4555a103150556f4aad35569fd56d841a68809f05e05160bd16081a8ead539a8107f8e4e6b618d1d7474e69c5028ba4a0abba0d054e9d9f42e729d50a89f0228a0e5343a2802e49074e8aed34ae83337f32fa97f0997893440b88f98a382288228c48220610d4a08d914490d4a21dfdcfd248812a6f9147445144519ec750451a185343e3d82e2291423d0aa029081c83201204aa0810a06a085a2320d21124580512028a1e28ea31040a16b0986493bfca7f81fe8a3182cac9328c00b0b2448d0a30a8d0a3502608588a3102c14606888c97a30c2da7e8e2522804e54acd4b20598d163efa254f50d5750809a0acf7e10545241c82e367823858c05e110934205cc0220500050083a3a6c9364a21736515ba885a726254cd9c884272f744293929b2e6cdb8580d4b0b00bb508b0ce045de888c52c98ed4b41c918ec2a5df7b09d84fddf7fcdcc33bea237b0db848cd4a88e0ba0382282090260a312091f048a6f14dc29ba401a9bbc50a8b9808c26984d3f51767808c052026f5173010cc9c26db85a4d4c8c80b901f08b84162613c28f241c8f059ba031b3143159452580ea03884dcfa8bea9beae03980e2701cdd14960393144c5084ded86ac94c0d40bae8c2155074a0046104822f9f0e20211306c22ff8c1048a542e05c5a8794020e2141173b9c4e409631c4bf9cc234dd1c2c102f13c3704ce7d105ece4f2f2ecd1c74c2048bc523d12e709369e1fcbd50a1813ba69124389097af13c2f04ce7db36727979767893a610245e391cb95e48934f0f928bd70a042bba6912438909789fb090f1f580d280e8fdc92078105ace90b27ec1de1df9d7255c830ef27ec1de32e95eb91ae4e43472593f6e7ee2b913bc4ef061ddb8d893f05602502b850c0c2859ae39712eb1484855bcb9830514985e0b951a5f) FSG)) (d 26 (wqI 0x2022208823e40a0e0c3118104344306dbf4735059b00041640080409889200420108019b055202a4001c003852104421d042211420128205041c10352041044048041c208630b5e2930caff6299202203673fb4f49fb5a823f7dffa88bc726fe345e9a2f4fdaa66d17a8bcf8be4731c3ff91244cc8b9e2f36e2c6b6c00105100301026224801080420066c15480a90007000e14841108741088450804a0814107040d4810411012010708218c2d7af14be5afe27d07d45c0d1f1b7fbdd487e42d14be5acefe97e3a83a914be0c1e8c1efdd5f19fe85ccd1efdd5e489ef6fee97eba8ba99ceaec31068747505cef8b3781daff7c80e2bcf86eb0b20d9f7c5b7ec6c66dc1680b49df09794bcfd6be2d7eef9fad797b9de7b9b745a22d33dacc6469cc27025c8079fef093a05341f7a9ebb2276e2bb1e76ebf18bef27de7fbcdf787ef1befce76e4bb097662edcc3148a585e05da8d8011680404084041280440881749ed84808c6881280280700c4624604791861fb3e85c3723e67c40830303d87a1fd3bfd3772359f6be69833026626e612645221e82e11) (d 27 (d 122 VTj (d 93 (wqI 0x47350402c0643d2e01a86a79b68e9f279be1391e8ee8763d81c0733ce7393a09a9e7e8729f29f6e9f647162311fce5398ab0f97eae0351abcf68f3e5e7f04f4f47983b9770e0733a7b4f53679faf94f29ee66ee9c53121fa7a9989f0bcd0631948e4630b18da00787eedaa9cb9a849431248ac2a4181a27ba34941a468eef4e2946469f4c1f41e998b11eb7cc97a8975b79be655c1b75dd3d5b950e28050573a26fd9b72744eadf4968ddcb777ea1d502a09e6fd1bb62f40f69b8f96289181467f2cc0824fd10429f375537026e27cbcfcb1c167eceba3047f2c0c10edf49f06b499e7ea2d367e5a7031304260819d76608cc11fcf827ca61ab34404302e2c1d40a2c16fb534abf2fa0337bf2fa17cc582aa53bf7b89094558929316f2fc28c111065e7ba9294f1203131ff27d8e51426054f94c19284434d3eda3551051272e7953d95ee526571e42009ad9e85b952c5195ff792f33155f7162f39698323d4ebf9e8017e7a67279e21d2ff7e1f84e09c9a1f1d0d3b1d078a8f714f9e7ef0c39874dcd387f13a274e2a90c78c8f78aac90ee05f3db4c134b5c46d5b9d81538fdace44252a46b9e8f0ba42e3fb5d155185c6172aac4a912a41ace8422108ce8598628d4d0d60bc97a2c2423001142290339140481a00504425e0bc01e03f1419e920e498a23c21e43e6301e5115e7908c004508c408e4505500a145c3c116ef118196c208499223c21642e6301650fddf160318cc67e290403ffefc3afbf34a104fcba131166a4b59f829e0f01e4a6a2c49a130163200e0bf47e4dddc14f4789e09d3f26c1a734382f82ec63ffbe3af9c2e3c33d795a65e941def8a78783c985392a94bc53269879054a7939c2e777629f1e8f4e99b0b3121c16c173ffefc75ffd00cf2093d5d1312ccf2035e819e414f0f03c8f87e5f8d629a26158d65fa7e5bbb829e9e2793d360d31a1d180179377fee842ec6540a400bbe120a32169478129fd9aac82ca5da78177ebb3f2e38c672d4501bb455402effe5c4ba61e834343082e2043785f20b5f5f3470531437a59f60c2cd17db840ec7ec0f80f917cfefcebcb851d7c94d0b7c90fa070e13fb23e2e11a23fbf2b731a1d77229205147505f8ddcbbff7eb39bd7e47b52c9c776addabd929ebf86d3c2be32abbfd4fc43410d272bf4db1b25219036c4db21dd0b271dd89f9ecaf02bd3f53f50d14349f6490ae61aa34424402e57fec14b05c708070ae5491df8863a4fe0a592e304fc133c5c0911231602c85b3bf62e410fe04cff8b22e61a734342e82f25054445e8cb8a4d3185d97622f5cb471f75619586380e0c9f94ae66384aec532671765d9d17c586b82e13c5213ec5773de8824f0bc5b813536abceda3cff50f09fc5ed241372fb87c0f9179fa5ed3f524059faf549ca7e779c937dd3e2aa258fd2f53cc24e68806905c463781eaaaca00912f1e07a6e840e467e83965c64192467e7cb4064ad2802d1a7b2eb22c93db305c944c5471c41357c2213eda8e4584995be388985f3ec8d35c947efa6f98c0a3f7ef2560e7c9583529929299732992b95be3d9ca1299724a65d1299792560eca6412992f894cb624e34304202e2213eda8e4584995be388985f3ec8d35cb7cc7a6f98c0a3f7ef2560e7c9583529929299732992b95be3d9ca1299724a65d1299792560eca6412992f894cb624e34304202eb67129140272a566a5902cf47df42d1940a9ff50d8350d445bbfa8610545261f02e47) (d 71 FBQ (d 16 (wqI 0x63198cc60940058e41d35c0cdb3407efa54bceb5f1ad66ce3da7ee0c18018263c27e3cc80d90cbcd40f7b1c31d27cc1e60d1811831fc9fc00d08d8480d100d20bd9d7c339ac783f6f3cfbc2ce0860e51cfd83c57857a183841b363e106c9e790701e34503cf481fbf043053cfe307aaf2af6ff1ff00761aa9f31f475bc3cce7f998a4e4a79f19cfe4f4c129d4c5e706129d10edb7053ab9ff18fdb7960b024f6c36236e50f3f16a97dc947e1b020a2d1df1c1c4420412b0b07c171639075028b00ffd1dafe19f43fd7ec7e527f787670d183e59b1837dc1f8a802a0460f8837c49f907cee7149fa51fe77fc3070c1ca0de43f4c1faa80aa04f07c98330c51a1f1f81740b8d56a44c8113143510a405e8fb235f819f358fc0ff6fd3eae1d8e1a60f13367ec1f841842a04c1e0837a54e3a7c40f98e71d3e5c7dbd8383074d3fcd8f1b1e0c1fa5404a813d0f89ff030661ab343e4182e2baa02cb804db00e18ea695cd46e5efc7810dcb91e02372c88dc14b16dcb8372d5c7535fdcbe4780ce6e5a6e5cae501b9761c0352c3502e2c150208310022601081eb152862511501531ea0015405545414841280ca8121048484004e049c05207a8085521565c814a0138319a871999fc9e59eb978474ee0fd3ca49c7726a548cfd37274ed39fa7b1613d3afe658f10a7f6b39075028b0458a46fb534ae2fb0337bf2fa17cc582aa53bf7b89094558929316f2fc28c111065e7ba9294f120312dff92415812f2996189a08c731f2a8d057fc11912f1980f5dfbc3a26625e3d09d7c9a7259cc7f097a5c320c7d0fa078764cc99fcd2966344ee2c412000a40b600101b10c8018106402910280110022212002a40ad8f48009202498380a400c838800c8f1622d88804c202643d20424909388418e137a0005202d800201b1064006040c80294814004400452120015202af1e900099013260e014800c81c400321e2c22d8440130804c83d202132426711618f133efa478e67f62782fa6f97a0273f5790a7738706d3fe9c7e2fdc7937cc180af40819d988b2f8b1c8fc5220870effcfece6f5f93db253f5febf86d3c57c65575bb4d4fc086a043565938e57ceecdb62593b578b6c5b647754a7c9f9ed5e0af3ddaea7e8435421aa7964e8ae63f4ae37f9fa8ce2bd91d972120e2524fce68984cc368446745a02086d63120909aa2bc89963019a79a7354ca64f0da8262e49e3ffbe3c78cfc7fd7c7368d19f82ef0cbbe53e240907cf05de9b46c0933cb892240523cbff3bdd94fc91244f3d271e2ec8f24a7feef41fc4dc02c29c91c4350344655799c18a3c66d3e9da6cfc441988d8fc350654342350b529dfd585102b4c39068706205d054461f0c1e3afc0cf9ac7e07fb7b0f570ec70d307899b3f60fc2a00540749c307820de6c7f0837b03e6b17c70eef83d30fa307e95012a04f03e566cc35668747c05c250b5b0199fe52020942cf9dcfd4e0a2e1c951a68435ff8b5162b2439a0d014edc6e4c94c8a62518e4568701ccff94a04194567cef3f53c162e8e654b4e848affe3993d23348d20a7b74dd4cc89130032628c7ef4583a1c056340a2b19f8c61fffbf0fb3bfcf3e2cf5b3b2cd29e32b3f0a7e0f807c4a7825c92e2cf14f9a9c59e4137c9fd5fe2df353829d3c29fa3e11f13d3e45330e49a1e1cc1725fff7e17d9d7f9cdf10477edd765d68fbc5599ffdf04f409e91f781c7238e29bc4ef99f714de29bca5faaff153e67dc0fba7fdf24f449e93cef90fb31159a1e200172a5ffe5cf00fb0a973f03b305f212302bf3f2ab61554ad7011e47a97111e4ad7515f2485256b115f5705f556b056b3b175a97211e227e015f5f73b31261a1c1f81782f5c8fc520bffe5603cc33f1ffafd7656433f017741877e29f0b81720bbc9b23602467a891124bd7f8d97714fa5c4b93e7b0b51bc7ffd16012ce9e7027edec6e6081d2e9fe88200202b19319989c0a378c7aa7a7e8b6892012027d9840a8720d0c8b40bbffcc20651401007c50109d60cc0441033907d076226233080674e48040eab687983061c10a8960b8d004654202081b04308ca3d00280aea20c65210e84d0d410a42ca00528751784954a9ee204368e05f64df20aa0b2af7d6ac5654d6ad6b0b2a92f937e1548ab28ab292a966b559e03a4aa4e03ac3406a546005c7555c8d5819da9e03f4f0042e32f4fa0211f03204253d29e7030a7929d1970a7a7a7f606808458029ea9f573614035302d02ed5819ce9e03f278042e2af0411d81c820a9e54f1b4714f153932d14eb753f8c0e8104b0053ad3d6e662944e5b) (wqI 0x1fc0c1f5fe63c32002b6d1876a452eb15823041230e09817720e8701458c2541e996550640564aa731b7371cc71cc4734798f434bb60d1e5a3c3441a2b0d66a1ddb770f2434bb66d1e9da21b0ed8bb4fda8705a4d0e8d80bd52034b48102fe4fe391a87b6f909bc1d9b27d9cbc327d327d0e5f3949c949c11c411c6b8e8c1a8e8a47f327cef8ddbb949d11c5238c91c5fc1b0620d0d8dc0bb0a3a7a7a2605ffb6c76011fb042b7f63bb7d8a363bc6c760fb146c7608e9a68da88e9ae19a48e9c6c761a369e19b1a3682c308d8ea23a7dd1d38363a0d8ea68da88e9be19a88e9a23a73da36a474ec3c06888a305d7522276cd62540d410b1c59991b003331d6cc44ccccba9020252644ce1da390ca5d652444c24f0c0c304301f82ef604f4002c1bd80020e7c57d810f607b0f7600403320235464e40f823d84f6065d84bb05d8f270c27d7e2c63f18f0fc50f03cd0700cfe588b4fbecbc98f3bc519fb7e1702e4de507c7ae71d98f32d318170ae9edfa5c51c4c2bab3182b7f5f47af2f380563f5800e77babef5e47a07acebaef8f0cd7845069b73d78bdc9eb41e827a02ebbfd3660b4a296168175403074b97e995f0a69d45c5ce986751508c1fabc582cafe2378267f9547f0e5e801e635e655e472bf1cabbf55d8acafa4cff27e8f311ca67fc5ab05ab2267fdf532f588ecb2be8abd08dc54cbc98b9e239ccffab562c4710f057299761ec34404b02ec2420038406c00b60d49884da0db40da11b4036876831b54da281046d78111d3636a435c368e0421b48da11b5dd3616d3fe98ba388cbf4c5c89e44ea27913c75e24aed09049fddb07109299253cbfd31993ae12776a49253c71533152a75a1f))))) jXZ)))))) h (by decide +kernel)
theorem uCkx {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46:ℤ}
 (r0:xso x9 x28 x11)
 (r1:wed x9 x28 x11)
 (r2:weu x28 x12)
 (r3:wdV x28 x12)
 (r4:0<=x32)
 (r5:wpb x32 x28 x42)
 (r6:wk6 x32 x28 x42)
 (r7:wdf x33 x12)
 (r8:wuj x33 x42 x28)
 (r9:wqZ x33 x12 x42 x28)
 (r10:0<=x34)
 (r11:wiO x34 x42 x12 x9)
 (r12:bZx x34 x42 x12 x9)
 (r13:weu x34 x22)
 (r14:zfW x35 x28)
 (r15:wvy x35 x28 x9 x25)
 (r16:zbD x35 x28 x9 x25)
 (r17:wdH x36 x9)
 (r18:wdH x36 x35)
 (r19:wqK x36 x9 x35)
 (r20:0<=x37+x46+x3)
 (r21:0<=x37+x24+x4)
 (r22:woR x37 x46 x3 x24 x4)
 (r23:zsu x38 x40 x46)
 (r24:0<=x38+x0+4*x4)
 (r25:zbz x38 x40 x46 x0 x4)
 (r26:wpJ x23 x29)
 (r27:wqA x23 x29)
 (r28:wpJ x24 x30)
 (r29:wqA x24 x30)
 (r30:0<=x31)
 (r31:zJ3 x31 x42 x12 x9)
 (r32:zuX x31 x42 x12 x9)
 (r33:weu x31 x13)
 (r34:we7 x39 x14)
 (r35:web x39 x14)
 (r36:we7 x9 x15)
 (r37:web x9 x15)
 (r38:weQ x24 x46 x16)
 (r39:wwQ x6 x5 x17)
 (r40:web x6 x18)
 (r41:weQ x23 x45 x19)
 (r42:whw x23 x45 x19)
 (r43:we7 x7 x20)
 (r44:web x7 x20)
 (r45:qUV x3 x4 x21)
 (r46:jzM x28 x9 x11)
 (r47:0<=x9)
 (r48:0<=x25)
 (r49:wnY x9 x25 x39 x44)
 (r50:wik x9 x25 x39 x44)
 (r51:weQ x42 x39 x23)
 (r52:wed x42 x39 x23)
 (r53:0<=x28)
 (r54:wdV x28 x42)
 (r55:wgw x12 x26)
 (r56:wdf x27 x32)
 (r57:0<=x44)
 (r58:wgY x44)
 (r59:0<=x0)
 (r60:0<=1+(-1)*x0)
 (r61:0<=x46)
 (r62:who x39 x10 x0)
 (r63:wiS x39 x10 x0)
 (r64:wed x2 x10 x24)
 (r65:ww0 x42 x28 x12 x9 x3)
 (r66:wed x33 x9 x3)
 (r67:whN x39 x23 x9 x3 x22 x2)
 (r68:wdH x40 x36)
 (r69:wdf x40 x36)
 (r70:wiF x40 x4)
 (r71:wkO x41 x37)
 (r72:0<=x23)
 (r73:0<=x24)
 (r74:wdH x44 x29)
 (r75:wdf x44 x29)
 (r76:wdH x0 x30)
 (r77:wdf x0 x30)
 (r78:0<=x41)
 (r79:0<=x4+x26)
 (r80:0<=x40+4*x3)
 (r81:whN x39 x23 x9 x3 x13 x2)
 (r82:zHm x23 x28 x9 x2)
 (r83:0<=x45)
 (r84:wh8 x23 x45)
 (r85:wnn x6 x26 x9 x3)
 (r86:wqo x6 x26 x9 x3)
 (r87:wlJ x7 x39 x23 x27 x9 x3)
 (r88:wmP x7 x39 x23 x27 x9 x3)
 (r89:wki x5 x39 x23 x4 x9 x3)
 (r90:wk9 x5 x39 x23 x4 x9 x3)
 (r91:wj1 x8 x39 x23 x45 x9 x3)
 (r92:zbh x8 x39 x23 x45 x9 x3)
 (r93:wjW x6 x7)
 (r94:wjW x7 x6)
 (r95:wh8 x6 x7)
 (r96:wfS x5 x8 x7)
 (r97:wfS x8 x5 x7)
 (r98:wfS x7 x5 x8)
 (r99:xNu x39 x14 x28 x9 x25)
 (r100:wh8 x24 x46)
 (r101:wdf x10 x1)
 (r102:0<=x1+x10)
 (r103:qee x26 x27 x41 x10 x39 x15 x1)
 (r104:wed x24 x46 x16)
 (r105:zhS x6 x5 x17 x43)
 (r106:zru x6 x18 x7 x43 x8 x23 x45 x19)
 (r107:Fsu x7 x20 x6 x43 x8 x23 x45 x19)
 (r108:xki x26 x27 x41 x10 x39 x1 x3 x43)
 (r109:joj x26 x27 x41 x10 x39 x15 x1 x3 x43)
 (r110:qyP x26 x27 x41 x39 x15 x1 x43)
 (r111:qYx x26 x27 x41 x10 x15 x1 x3 x43)
 (r112:xAv x26 x27 x41 x39 x15 x1 x3 x43)
 (r113:jOA x26 x27 x41 x39 x15 x1 x3 x43)
 (r114:znE x1 x10 x23 x46 x24 x45)
 (r115:zsc x23 x46 x1 x10 x24 x45)
 (r116:zsc x24 x45 x1 x10 x23 x46)
 (r117:0<=(-1)*x3+x4+64*x21)
 (r118:0<=-1+(-15)*x26+5*x27+21*x41+(-7)*x10+(-3)*x39+(-14)*x15+(-13)*x1+8*x3+(-8)*x43)
 (r119:bZV x15)
 (r120:zhZ x7 x20)
 (r121:woo x31 x13)
 (r122:bZV x14)
 (r123:bZa x16)
 (r124:zMg x11)
 (r125:qfJ x22 x11)
 (r126:bZa x21)
 (r127:bZa x19)
 (r128:bZa x14)
 (r129:zeo x10 x14)
 : False := by
 have r:present (jYX x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46) uAjq:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r65,r66⟩,⟨r67,r68⟩⟩,⟨⟨r69,r70⟩,⟨r71,r72⟩⟩⟩,⟨⟨⟨r73,r74⟩,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨⟨r81,r82⟩,⟨r83,r84⟩⟩,⟨⟨r85,r86⟩,⟨r87,r88⟩⟩⟩,⟨⟨⟨r89,r90⟩,⟨r91,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,r96⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r97,r98⟩,⟨r99,r100⟩⟩,⟨⟨r101,r102⟩,⟨r103,r104⟩⟩⟩,⟨⟨⟨r105,r106⟩,⟨r107,r108⟩⟩,⟨⟨r109,r110⟩,⟨r111,r112⟩⟩⟩⟩,⟨⟨⟨⟨r113,r114⟩,⟨r115,r116⟩⟩,⟨⟨r117,r118⟩,⟨r119,r120⟩⟩⟩,⟨⟨⟨r121,r122⟩,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩⟩⟩⟩⟩
 exact (VYL 25 uCo5 uCo6) (load r)
private def wyz:=tree85 d (rL8 [FfD,FcS,XnK,J9Gz,jj2,jpl,jHs,jKd,jlC,xbT,xyG,jjL,jdJ,jry,jrd,xEr,jKD,jct,xKa,jjc,xBj,xib,jCE,jnD,jBM,jer,jpZ,xus,jsa,jCm,xKY] FfD).get (rL8 [(uBz),(uDr),(uZI),(uSP),(s 4 11 19),(uC2),((fun t=>jU (t%268435456) (t >>> 28))),(uNx),(s 4 10 19),(uN8),(uRE),(s 4 15 16),(uM4),(s 4 15 19),(uJb),(uFk),(uJc),(s 4 14 20),(uC3),(s 3 12 26),(uHn),(uHt),(uBv),(uAe),(uO5),(uCq),(uDO),(uD1),(uDT),(uNV),(uMa),(uC9),(uH2),(uWJ),(uAD),(uDQ),(uOh),(uTh),(uNX),(uTQ),(ubE),(uOa),(uNW),(uMp),(uAP),(uXO),(uKQ),(uL),(uD6),(s 6 7 4),(uHw),(uCJ),(uGo),(uOt),(uNR),(uB7),(s 4 10 17),(uGA),(uEK),(uOF),(uFg),(uOf),(uDW),(uIy),(uF8),(uE9),(uPY),(uNM),(uDS),(uAf),(s 3 16 30),(uRJ),(uKA),(uH5),(uFX),(uIP),(s 4 15 25),(uFl)] (uBz)).get (uBz) 7 5 7
theorem uCky {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:wdV x23 x11)
 (r1:0<=x27)
 (r2:wpb x27 x23 x35)
 (r3:wk6 x27 x23 x35)
 (r4:bZx x28 x35 x11 x9)
 (r5:weu x28 x17)
 (r6:zfW x29 x23)
 (r7:wvy x29 x23 x9 x20)
 (r8:zbD x29 x23 x9 x20)
 (r9:wdH x30 x9)
 (r10:wdH x30 x29)
 (r11:wqK x30 x9 x29)
 (r12:0<=x31+x39+x3)
 (r13:0<=x31+x19+x4)
 (r14:woR x31 x39 x3 x19 x4)
 (r15:wqA x18 x24)
 (r16:wpJ x19 x25)
 (r17:wqA x19 x25)
 (r18:wdf x26 x18)
 (r19:wdf x26 x19)
 (r20:wfS x26 x18 x19)
 (r21:we7 x9 x12)
 (r22:web x9 x12)
 (r23:wwQ x6 x5 x13)
 (r24:we7 x6 x14)
 (r25:web x6 x14)
 (r26:weQ x18 x38 x15)
 (r27:whw x18 x38 x15)
 (r28:qUV x3 x4 x16)
 (r29:0<=x9)
 (r30:0<=x20)
 (r31:wnY x9 x20 x32 x37)
 (r32:wik x9 x20 x32 x37)
 (r33:weQ x35 x32 x18)
 (r34:wed x35 x32 x18)
 (r35:0<=x23)
 (r36:wdV x23 x35)
 (r37:wgw x11 x21)
 (r38:wdf x22 x27)
 (r39:0<=x37)
 (r40:wgY x37)
 (r41:0<=x0)
 (r42:0<=1+(-1)*x0)
 (r43:0<=x39)
 (r44:who x32 x10 x0)
 (r45:wiS x32 x10 x0)
 (r46:wed x2 x10 x19)
 (r47:ww0 x35 x23 x11 x9 x3)
 (r48:whN x32 x18 x9 x3 x17 x2)
 (r49:wdf x33 x30)
 (r50:wiF x33 x4)
 (r51:wkO x34 x31)
 (r52:0<=x18)
 (r53:0<=x19)
 (r54:wdf x37 x24)
 (r55:wdH x0 x25)
 (r56:wdf x0 x25)
 (r57:0<=x34)
 (r58:0<=x4+x21)
 (r59:0<=x33+4*x3)
 (r60:zHm x18 x23 x9 x2)
 (r61:0<=x38)
 (r62:wh8 x18 x38)
 (r63:qbX x6 x21 x9 x3)
 (r64:qvm x6 x21 x9 x3)
 (r65:wlJ x7 x32 x18 x22 x9 x3)
 (r66:wmP x7 x32 x18 x22 x9 x3)
 (r67:wki x5 x32 x18 x4 x9 x3)
 (r68:wk9 x5 x32 x18 x4 x9 x3)
 (r69:wj1 x8 x32 x18 x38 x9 x3)
 (r70:wjW x6 x7)
 (r71:wjW x7 x6)
 (r72:wh8 x6 x7)
 (r73:wfS x5 x8 x7)
 (r74:wfS x7 x5 x8)
 (r75:wh8 x19 x39)
 (r76:wdf x10 x1)
 (r77:0<=x1+x10)
 (r78:zlb x10 x26 x1)
 (r79:qee x21 x22 x34 x10 x32 x12 x1)
 (r80:zhS x6 x5 x13 x36)
 (r81:zru x6 x14 x7 x36 x8 x18 x38 x15)
 (r82:qDn x21 x22 x34 x10 x12 x1 x3 x4 x36)
 (r83:XhD x21 x22 x34 x10 x32 x12 x1 x3 x36)
 (r84:qyP x21 x22 x34 x32 x12 x1 x36)
 (r85:qYx x21 x22 x34 x10 x12 x1 x3 x36)
 (r86:FVx x21 x22 x34 x32 x12 x1 x3 x36)
 (r87:0<=(-1)*x3+x4+64*x16)
 (r88:0<=-7+(-15)*x21+5*x22+21*x34+(-7)*x10+(-3)*x32+(-14)*x12+(-13)*x1+8*x3+(-8)*x36)
 (r89:bZV x12)
 (r90:bZV x10)
 (r91:zhZ x6 x14)
 (r92:(0<=(-1)*x27+x22+(-1)*x32+x10+x7+(-1)*x18+x9+2*x3\/0<=-1+x27+(-1)*x22+x32+(-1)*x10+(-1)*x7+x18+(-1)*x9+(-2)*x3))
 (r93:wgM x17)
 (r94:bZa x16)
 (r95:wgM x15)
 : False := by
 exact Gap74.uci (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39)
  (efAi VfD zfE (l (q (jVX~wk7~wgN))) (l (o zrk (q (jVm~wmX~whJ)))) (l (o zpl (q (jVz~wgN~jVJ~jVC)))) (l (q (qsa~wjq))) (l (q (qzK~zEm))) (l (q (jVd~wk7~jVC~jVS))) (l (o (q (xMT~qfs)) (q (a (a (jVw~wmX) (v 9)) jVl)))) (l jVjC) (l jVjD) (l jVs3) (l (q (a (jVt~wgW) (v 3)))) (l (q (a (jVt~jVh) (v 4)))) (l (o (q (jV1~wjc~jVP)) (q (jV1~jVi~jVY)))) (l (o xHt zgh)) (l (o zts qyO)) jVjL (l (q (jVs~jVZ))) (l (q (jVs~jVh))) (l (o (q (jVV~jVn)) (q (jVV~jVi)))) (l jVjE) (l (q (zHO~wgF))) jPB Viz jbk (l (q (jVZ~wip~wiq))) (l (q (zXQ~wgH~whX))) (l (q (a zs6 (m (-64) jVc)))) zpv ww3 (l (q (a (a (a (v 9) jVS) zQ5) whr))) (l (q (jLw~zuN~wfR))) (l jVtO) (l (q (jUt~wkZ))) wv8 (l (q VMz)) jPS (l (q (jVb~jVX))) zD1 FB3 wmc ws5 qyN (l (q (jV3~wfP~jVj))) (l (q (a XnE (v 0)))) xVr (l (o jVtP (q (wgN~jVR~jVC~whD)))) (l (q (a (a (a (a (jV5~jVn) (v 9)) (v 3)) jVT) (v 2)))) (l (q VxN)) (l (q (zTL~wtN))) (l (o zRt (q jco))) wtP wss (l (q (whr~jVf))) jUB xGf zMw (l (q (a (v 4) jVW))) (l (q (jV0~wmg))) (l jVjM) qg9 (l (o ziC xpK)) (l (q (jVtQ~wmg))) (l (q (a (a (a (a (k 4) wkC) jVW) wgb) wmY))) (l (q (wi5~jV5~wjS~jVO~jV6~wmg))) (l (q (wiD~jV3~wkZ~jVb~wgb~wmY))) (l (q (a (a (a (a (a (v 5) jV5) wjS) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~jV3~wkZ) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) jV5) jVn) wip) (v 9)) (v 3)))) qVQ qSc qsB qHC qpe (l (o zts xh9)) qDv qgC (l jVtR) (l (q (a (a (a (a (a (a (m 6 jVW) zGC) zsQ) zNB) qAi) wgF) wng))) (l (q (jLt~wgG))) (l (o (q (Vip~wgG)) (q (xcr~jVZ~wip~wiq~wgG)))) (l (q (a (a (a (a (a (a (a (a (m 12 jVW) zGC) (m (-10) wf0)) zye) wgF) wrt) whD) (v 4)) zy6))) (l (q (a (a (a (a (a (a (a (a (a (k 21) (m 38 jVW)) (m (-21) jVO)) (m (-43) wf0)) qVF) (m 24 jV3)) (m 34 jVI)) zOS) xio) (m 32 wgG)))) (l (q (jwF~wlj~qJn~jV3~wgF~wph~zy6))) (l (q (a (a (a (a (a (a (a (m 7 jVW) qvD) VT9) qtk) wgF) wng) whD) zy6))) (l (q (a (a (a (a (a (a (a (a (k 2) jwF) qvD) VT9) VtU) zUO) zzg) wmY) (m 4 wgG)))) (l (q (zBT~Vbp))) (l (q (a (a (a (a (a (a (a (a (a zeH (m (-15) jVW)) qET) (m 21 wf0)) xCd) xrA) (m (-14) jVI)) jIg) zyW) (m (-8) wgG)))) zre zSG (l (o (q (zPA~jVq)) (q (jVQ~jVK)))) (l (o (q (a (a (a (a (jVm~jVO~jV5~jVB) (v 7)) jVn) (v 9)) wj3)) (q (xtW~jVb~jV3~jVD~jVF~jVZ~jVC~whD)))) xr7 zC6 qhH)
  (d 14 (wyz 0x228eb21e6616108e0ce4ecdfc3913b3e55c91bb35ec89978a518b6aecf85744443f900dca7907c00e32432836e304602507a68138104096107b6819651e438138034528568138096207a07f1e01389f59813662cedcfb038e02c314a94f5b6431ca9dba6713ca784ba77654a78db418831f9980801a19138372383393b37f0e44ecf957246ecd7b2325e3e18b6aecf8574457900d4978c7c00544050820353141a5035e301298b8858c1de7179c8a612980c05081630129b9e701188f7be053c997cd4bcc865587f17c94b5c3ec5f7ef34bcd452c94b05fefd62f9297dde680a29a1513037661610fcc3c98f2f3b14387ebb0bd7844dd071b2e23f5e943e4c0b887903de037647b27d33e2cdd8d79e573cb2ba721de38bb13fdc2575c5ce3b8092019610437b3813b31b3ba9787334713c3fdb9c410db9103233c31363bc7dbac2c3f3380f47f7e61e4c7979d8a1c3f5d85ebc22693820d9711faf4564c0b8772a16ca4198ac3164006087e13c844d409a9c9ab0ee4e98a3b87a62c3f187f63f013520ee2e99b0fc0471bc800ca62c2a8195e485acd3326533475243aea184b1958d182635e261ba8758c0742bce0082011201421211051a1013102dfd3a12d480705b80e5203210a1021654807e33b31dc00d8639000211182638837a037dca07940a6dc4dbd91801bcf2834db80782fca55c2a8195e485acd3326533475243aea184b1958d1826018b7aba8758c0742b90011572a4862de2a165ccdcc65374990d6e87996b18c17d32ade5ba661e666cac60930a16118370a411d2964cc44685b26623982410da5ab163c18ff1538fab1f27ee537abf9f01489e164198c8543898440107214d124ee6242e54852b38105246ed4802f11eca5069409a2360c7a02f627a2504fb3a74e4f97d46113f4efef80509a170c0371b03618920fa5c2545fa6a4a4663b9e39273f1809c3f0a5164ccff0b4993dcafd7951a4be0ebf660e766f5d1e95e6f0497dd5febfd07dfa0106242c2186f283302409a2b5ea6932693e3d42909e25a56ae1e0e5d2b6adc3ad01a05e242b30c411140920608981221224aa397a3f45c638ed4026148bd3718068138f5951360c7a02f627a2504fb0953acf97d46113f4e1777c0540fb6037281d1814848bf4d2452331d67d139f8c04a0b85a26fa65b27a881e9e95d3937a7d7ee7875e4f1cd3bfb7c0b00fd862ce2e12a5fa6a69339466358e0ebc7034e71fef180b0070257) (d 72 (d 71 (d 74 (d 89 FcS (d 51 (wyz 0x5110371367cf672927d413827e50b3e9b62cfd395cd9c64fd62ff720665f9146191e601114437742244612fda1a21110114b1ea0090b78121867cde066a0e4685f2b697c42532a690508d50cbcfbba980ccaf029bc1f4063041e941ea590939612c8224b6f9dbe01300d827045eade01012735262086e0b) (d 17 (wyz 0x58828840b71db3fbd9f3a727f5c13e327f9ef0bdf4f306262f7fbfe4a71fe729d3c17b4fb10cdc6c4843ca1e2dc1cdfe99e78e873f91c4e833f8ccbddba78603133c6d36693f49a57e4c939fa9f53e31188c4b41dbc19bfa33b673f53433f0af4feda9c2020f27c4f563e649eacac2cfcdb3ebbca788888c473fdbc66cfe57397e4fe27993f9fdba72083cfe3f78f2753de78e4fdbafa9ea7a288c413dde0a2d2daf043ff4e2066e61652321e666e6265f243bcb1e29c60620ceadbb09d4cac48cc7ac8a798988c28a48744f0dc7ff8782e479b9e17919f3e79b9e27a0685dd1e7938f29f1705c8bbd4e3c19f064191ea395e37933f3d3929f9725c8c2ce487c650dca7fa62010310c02029530038601981008600c10c4ae438f430e538e000210341d5038741dc4a3bd09d101bc1b78789383fa5f09d5a47ea704046e4ebea127e3e49ea9d53a2251260ecdf6f06de1e2ae1d4be13ab48fd4e0808cfd1fdb12f9e7e3e55ea9d53a222470f0df101bc1b78791983385f09d593f98fd4e0808f4b488946c8864fc7d69d53a222470fce76f06de1e4e0af0be13ab2af31fa9c10119fa3fb625f3cfc7d69d53a222470f0df032518bc316a7d375cb872e1c7f3f7718327c29fbdd7758be159af45f237a7f1e2182dd7571f17470b5f4bbb74f9e1e1e75c75be3fe3e5f4f4fd4fde5e2119e2aa9faa82b90ae4c949d02d463302d40b08c4bb3336f24194985261ec84e6426ca43f290ca42615d02927920ec9075265e1cb24303486eaa0657910b598667993299916308dec7b03140c56e93a261f982635e02ae47b51ed0c5be2418e23) (wyz 0x16d6978400459e2e842307bfee03e3a200644420890804273e0250a8150a9e0260be09b4fa98e064c04a25556556c30c46704f0de8820f7cf8dc066df1f9a7f9eef1f2ff133da7cfa9d539a0d09b69b36f73d2a605f66a7b4495550f71ee7fa05357e0c58cdffae567c57e791dddb5b632d6d8db40e884e94ddb39b908211213d5b4b604cf8991326e4c57e099d74b3a737a11422318157a2be2ddb31b37a6b57a3de0def41153a6589f582dc94989a9fa9491e3fe3e4926615eb2c969a9a312cff927c08b80673950c30ec15c57c47539a471257873523243821d84ed8c71cd93b818dfb04ce5a91c2660c63212e6c72841421874e980a01a1d19c372f98f7e0de0cdfc799cf47cef3e11f59c3bdf268f94ea9c1010f47d772773f4e8f94f09095c5c63e581494f9fa7bd8363e8cc6b929e4f8d7085d5305e26c51fd4c0300626e3bcb7b7ef436a6c6990620ccf791394783b80cdbe4f35f947af8fca6a310f1f4999d29d53af39f4bbe917d3ce94f2452091f4b822a7e8fea40e09e06e0e1160e0a06edffae566f2c498f23bbb683c7ed8db40e884e94ddb39b908211213d5b4b604cf8991326eb2cc98133ae9674e6f422844630a6f251837fe084d30a7d78f9ab310a281717313a45179c6fea109a21364290131f4c5316e4d78525c656fd7618724322c06f442170f5cdc03355433b108e440cd989b6b6d2db1b05b6ab082dab68ccd2db2b6eb337ff4fda9cd99a5b68e2703a5435f014d2f62205ffd71cb8e2f2608f471f3a1c0e531e08343360af20102083a8a44047c2319bd5eaf2e15f415f40a04618624382d06fdff9272633379f262a3a6f1e0746f1032031e223a307b6443888088127256faaf4af03f3e3f23f27759f56b2e69ba443c88488461a9243a3786e7fcf1fa04ffa0ce09c11cf11cf324c4783b4e48a779f3ab441f8304c9f863e29f62124f25443401b7278bca35c794505c4350ca52a95e4fa552bee9e529dd281a23e47fe06628086d3938093962939308ca081b90b15a0e82ec5fa508d253ec56876187242c2386eb6307bfd36801f3a622220022c4042e574341515262425ec007b4ce8e8aabc30a4858410de4ae2881883c8561f7011e47dba6ef3295947c5e695b24a947e10aaf3379d216078ab170780f223f3c85579a1e40f283c01e283d562028068786a0dd4933ffa33a8d6133a72e22b9c1e42b80ae2839fcbe4089f2089f0d4035072fa3967ee58b96009ed13394ce535a4be4089f4d42f8828d0d0da1bd16b9e561e49c2a729a4a998314a513e2609a6db3688fa291279589cfae8728be4ae7a8d72482c82c9cb4a5bf258e7a5be581712c73accacc0a220a229b0cf30ce258fa58a58982d794facd0a233e4ae86a490c8ce1b94effd08e2235403985314be150c971854305c641040b89543424a4a4c549813a027464950bd1f97a12f434ed003883f324a4a4c89d2f88acd0e0e81babfe8002bdc806541c10e042a80520085825904bc8923f861f825bb858cd4a07c1ba54247)))) (wyz 0xb806b266bc92789ff5c19f3e8c034447cce16a11f339268b111f0a23a64d490a8284ca90f661314c49933e0d9fa6ad996629015d773fce01c0683f390708a88054377827fd30a019f3e89040538ce16a11f339268b111f0a23a64d49752a90f661495249933e0c1fa6ad99662901556f5a57fe6e01856cf94e0598a13a264b24e80a720a7ae2954210a60288acfa3829eba629854018634322786fb03e7ccc7d27c4c27a7a4d8b0a53eb684c45cf9e20f80a125301986e16d2c99af05a30407bffa0dcf92301e29cfb8272262ec93bd31a614829183206245c88816f207be1f036f4ca91014b349838e066c590dde0a0d7fd7153f5e4231410ed8f1f1b69b487adb1fe42736c39b0fc1fa0ffd23446114fa29452d64ebc4c9118d70e6e3f47e8c3504874680dccbff917009ba7c6066c735b831c8c625b263818c59e8131d182681344c7031918de068530cba27c8103ee8c93449a481840c83d206786c0dfcffa11d39c01626dc189181364c401672b9340e80580b0d89317b29683ca27044fa09612c4b2164834e0670570dc40bfff4d4e0167cbe3d367be3ece3be876566bbe7df65f613c13c3cee8ee58a3c1a56658a6c804c2fe4cbe8df693c93c4d2e12e83d248786d0de8ffa6de01cf9f8f6720cdd5b20a5c066f1397740cddfa734e148290f4f49e668bd299a3340f851933f474e9492913a514a839048786a0dffd3d007dd482324e521395c4c528a41028ccf99302049ba314c2bc3659c7fe44a4001c84cca0be0c89838df323e15c4c2886a3c2c0dfa16e2c81056d24ee89f5384fa4f3f6ec558abf6b6c5020a4a40330dc29d6693e71e2a10243ec1c5a9fb176e69ce2d3a636bf97e7a3fe9f47d153f3a10625261f86e27)) (d 89 FcS (d 17 (wyz 0x105a4b5e140b463c08335543ff6ec01805112a1c489fc7546a0da08200409e14fc283b1021f03923246a80a08a060e39a17134376606a25ffda702e03cfff8867dfd7556617721874bcc53e1702e217795eb3d3d7a7f0c6233f6bc453e9712e49e618734342e06e5dffdd9c09e077163aa7c6ce7fc75719acc408ef8149e05802c2b383bc9decf13002efc4f90167e38b08588e209342e2f86f9e0c0a203b1ef0cc21002ffd0b0d00a32067c001722d4d21270849d509367795c179805e60d2072481c45a93f16a474db102005e033e042fa3cae4f2b92f3057988af30c2ae34323e86e0d450bfec760e700bbafc66ece50059f8f40b39c6508e7f706003008119c91d6d86f4585a2fc066209bec8e3f726013010130c3d083d206746d0dc97fe12070b0a9958b785eaba812f8149ae93a67bc009789afc34c6a40390df3c181440763e31984bff9e8e01c059132e1e48cfcf974f67061b0360f1742eccc8012fa61e91d65a834d8bc3d048544e0de5ff710080848a3141f809f66ce02089048ca4567a0012f065128ac97c34a6850400dd9897ff80e016226a1e446b3e13ea9ecf060d80d862e42ece64004bf03d60ca0c9b17c3d068504a0dc97fd20810621618a417393969b3009090e28a2b2a004ba435d25c34c28483c0dd985840cffa714043e9cc02e0c312661012730de804c131ec53144d2733d1321433269d068c9e4c2d089a268c30e4870590dc7fe116043f9c481ad8628c11a858e34408021e258aa633a2a01a4e481a3451a2842111c4761c5ffcd804fde2907acd127fd6053080418c86cea0ba3ca640a6814d217c2ca6854410dd7fe6800fdc501d65107f6c0a6890a1092c85a394a7c802886a4c340de69e68808bf9d022d) (wyz 0xb495c03333c1001a2aec2e5ec1094be8621895e3ea724c15e1e34f3ecf213c24b93ae0912497c53138ea7ed7aeb900701a1e14c37b6bcdff41e42acda0826476a6d26c85840c884c94de39b884e4b48b402461121002442446c99450426552cc9cdd784316db797f9c70cf20c0255674a82ea01b03c2ea28614128a35a4110c11585a40e2104bc700e10e3f5a45a011a9110d7c7210480c41a1d19c374344e004e810a0a954160685522c551a8550d4aa3e86d190a82a8555342806801f35ed803fe4cca09c848bf4e448e33c61b5e9f8302301434ecd1978f050206ffecf1e1cfbf34c13375c9a70ac7d332c8f260a78c83240a783ddbb3bc9bf0dc829f0f40a7cc93b2214f1e1a724382f06f7ff33e45601eefe39eeae89e056776386266829f05c05c42ef066812e1221225e8fe0b2233f466429f45c45c93e6188033a3186e23ffb6748b0093e4f21826850346f3035350372e5d31726d12f177e6f08f264f5030d13174d157671e1c924302c86e47ff228043f4e70081034dc41035000d98206572681d0ac4989d9476e11d13a3e857b261a7342c2706effe512640203c0153c9a2f90d108a590e4a2abcf514b22ba2616635241c86e75ec3d22daa8cae092082cc12be1082d0dcd22a41320da46fc748a9055faf612135282286e559a524de463c140867ff29cc19f9f11a2957b99317666d1e98480904dc4390701629d458811f2067e1f03626d699482020e5d3071cd0e0ba1bdffd9f45603cfbf9cf3eae3d3c958fbb3866c53e1702e42ef5ad3580933e5c248492f26fe1648cfd714fc5c8b918b6ab88ffcd99228021f938a024091b8c088c08da972340b4313913959a39b823a13940ab43b86a0d0b09c1ba3ff6cd228043e4e3d0140a373024608d8f8125c4da0b41b2744eacd19b847264e8da1d86a090b09c1bcffa57f53014faf1f35091a840b3a2469d3655fd3f4df35cc26257eba62984804c9af47f5d859c90c0a21b927fb9c787124781366cb1354311ec4654a89b92744d156351c2710d234f953f459e7070069c90c09e1bdd66bc7820022119648017fe858680519033e000b916a690938424ea849ba40e4f2b8bcae0bcc02f306903a0b52e2d48e9b620400bc067c085f4481c9e5725e60af3115e61855c0668800de53fd703ee9c219272909c873c6c520815e552803e04089370c5e88a61428c3b67dfeb81f74e10c891f2909c873c6c520815e552803e04089370c5e88a61428c3d65d688bfea0e08b1098c5c476003192a04884c05a1d906c9402701080985c0467b27072010988e1b9566bc8c12fff1b402c44d43c88da7d53c7e2e5063060d80d862e87025f81e26462e5064d85f0f41a9412c3712fff1b402c44d43c88d67c27d53c7e2e5063060d80d862e87025f81e26462e5064d85f0f41a9513837dbffd14c36f304c81f352cd9d4733901718bcb871e1d62f4294aaa1aa88a5129581f03dd22f2e1dbeaa01051a1716c372a43)))) (d 89 FcS (d 17 (wyz 0x2096bcb48c166610aa0cf124511dbff7b7153881cc56298f2f4fc4ff93f56cb979faef9defc4482245b2f3df59fa4fd06e898f08973e9f7df1bdfa89144927e618903383586fffd9711effc467f4f08e69c8190bb91e749cca7c1a03445de5398314e89c0188311e9fc37899fb4e253e8d11a44e6167033e3206f1c115bff4cb85e209c9a9c79dacdf1c9233d32d47bb8745a8f91bedce47e07200720723cf23c467d467cfb91c9b4fc0adc9df1d2467d7391fc1c841c84e470e471e723020d243a4506f87fc63c12515b4cd617246fd43574dbc46aea79dbce475c88f221061418de30a392059097ef4e478ee4039081aa342e2f86e23ff228043f4e301138d904a29c4c1194c8da158931674a08d139040d682d0ee187342a2386e567fae3922c2f1b4cf113414367aca7c050d814373d413d050d8ec460ece9f64bd58e4002349f90156356359271b0e13e0ecf5e41023481e9243a3a86f45fff98f8076a09836e95da83e0db91b6207936e072f9a0d884703900e4703940eae58f2e80f807e0dba7908e884743910e48e1aa34363586ebc10adffa4b85e413866a71ced65f1c924679ca61ed46f92919f89c8fcd1a1a34723c2d47b91e467c58cf9e771f4b4fc15b8b7c754e47e568d0ad1a15c8e391c7391820d14384406e30ffe63f092e36dcdad8727417ef6599fbcfa17efc7391f1ab835700e47835770391e0419d0833bf3577a61cb9392cb3f391f5ab8b5717230e4681eb34363e06e47ff22c02592c00ce053c95420732ada20400402ce2c64c66166b689608e496206ba25a244044081646601a834362e06f3ff94e0167ebe4ee046624722cf922166cff60900908e2239a7222222220aa04e8bebf65f649049082bf122418834362f86e97fe0901c2614992c65ea5d65b02934e91d33af09684d7e1a7351e1b06ecde6ffc7bc053404c81f252dbe757cd9f870b202c8338c8e36747800f3780faf0e5c39590be22a34262806fe6ffc7bc053404c81f252dbe757cd9f8707981e6338c8e36780000f3780fafbccbe22a34222506f70cc2d440c5124f0d70180aa085648b929d6128849584a283539b4e25ccea9224b5a4a3174bb138b4eba46233de8f0b70eb205747f8736570734c6570c78e87a6466c3a229c57cff587487aec61f8fffff8f2016cbe736613b87d11300cdc04ee8600248337a467f6c466cc2a81526a80cc2cc27e0be82c9f60463f6aea855201a8343c3406e20ee640cdfc806c50ffd3c9fd35d11f4618189c499934ed187fc9b4b7d4644d1c64646223cefc13f02d41857245e3d725695c907cd3824048e3947596297eaed2f82e2bba69d122248e12734302786e218f8780b79b37fe4a9e4ed59d3040496dea5e8a94c58d3444a244661b3bfb3c1b01b9b3971cd114b923a90813bd6e9f4aa5224938a417bae2107fd3dd0265c344190a28419cbc1974166080c5d0ba8cccf999ef306a0d0193040702039755d95d361c824302c06e0cf124512ffeb8e23998ae05dfd261fa2c9ee2aa8abca8a75219be7f16505945157cc8666d8e2a98a81b626d892e45dfd149f330fdc862f9fd594565262a61ca033c3e06e106bff8adbc287120e6aec0aa7a3f1f0d67c359e8afb7a73f045008a0139f24e7c65f2cbea77c48a7cb7e035c8aa7c7e3f539fa2284450a7384e734e601cb343a3f86f1ffc46bc35ca0e47301e3d183f0a4f8527a57b79bfe0d406a01bfc8dfe38e5c75d588d5f08e04721e3e307f4dff46a23516fc37e81a934383806f72ff5c852491778c7eb6829c65a657f014e3029c74520bf414e31e2460f174fc50cfa67ceb070e008753f0e1ac1d60dca4de30ae9f078bd7872043a820a243c3f86f241023ff4d1af0d7483a1cc78e4cc1f8a4f4ca4f8af26c1fc66ff83501a86fe77f0e3a71cb9967572703811d78eacdff86a43526fc37e3cdf01aa243a3a86f1ffa68d78d750747303c7a660fc527a6527caf26c1fc66ff86a06a037fa37f9c75c72fab2357a64704743c7d66ffc6a46a5bf1bf261a924383886eb67ff29c02d90c06ca6d859f2442cd1c8cfec12012108d734e4510c09c90c46d7ec08c7ec920921057e2448310686c5c0de887868189a79b73ff274f29e9cfb84044743fa22770e3dd217c3173cafffa53115991c2be7a303bad7d55ece0c2e210108471d9f8ec4761e60af957caa680c2e8185d4217c3d26858590de8b81a00881338d7738874394d3918d65c5773a8df5c02a71ccffc043828484cc461043ecd595cd828ba1284bf986659b3c30c6a40380dc5954a92b55c840d6fcecd3cd10117f024f) (d 16 (d 92 (wyz 0x19af05842309fff25660e20aa4e44e036b6662a2b2af063060e00e08e1a256a1a3de204ff09c07cfe0c9c0b845c183d06864590de8a513ffe6fcc0d87d0cc409fdbb8015fad313b202bfea62a60c80c886e46e0e2a762e23fe204fe07d06dd4c990a344a0cec20c43d006786a0de39e7fe838f07367e3d2c0d9035e63bc1f90304e5dd1f9fa734e29052231d20e5c748167a079e1f93373f4ea910149b486c3d04874670ddc8bfc930a029823a9814ae0a90543068c9913fe0c2952a7e0aa65c5b048cd0c87c1bc64ffd2bfd4e02cfaf8f9b1e247459e7e69b357f67ec2404827ceb9c26922d9f22534a689104e4d7d1fda484905e450b8abd1475ffa37f3700cd9f26cc98b1dc1f524bb47cfd334c1a0689c751c2122a67b5284a10b41707d9d34691a2ed50acbbbc4a1ebffb39c78333667c9aa320f1faedce17010bfd7acb0b410bf888d1c430bf02fc511ca8f4a3c46f2f39cc6f31bcfaf067c996b2f12cc434bf12fc2f39d08ac90f9041bb13fd1bc0dbe86790f3f293a439f843ca9e29ca9f5cae6577ea1fb3a9d28540a67f82b8115ff4ffd2bfd4e02cda181b1f365c59e7e69b357f67ec2404827ceb9c26922d9f22534a689104e90c8da3fb490920bc8a175378c5fff32cc388d50e64d719a5162af4c698440888e2451a891120a000bfc0e8f4ca227a710e39a1713837a2cf6e5c7102e0ce53b98e49bbc393fe0e7838e00e04282280853f8518523945a3fe0eb813f3d90a41a1714c377fd1dcf597868f19389718fe90ab23d23c9092341f41411a1a29f23e9271dd0f9f73ffa69408f005078a92625c19f9f7e20158813febc0110b212140d037ba1f) (d 11 (wyz 0x16d18cd79e6ffd14d013207cd4b5f9d5f33f8bcb871e1c2c80b20e2f4294fca512942bc003cde03e07ba45e5c39590be22a342e2f06e6dffd67642986de609903e6a5b399c80b8c5e5c38f0eb17a14a5550d54452894aace803e07ba45e5c3b7d54020a34302f86e66d19af28a48188277131da82cccbe6010d09413d97c209e97b6cbe8b23504f304fab238e822b1b413874217d3d646a09eba21d127403a0904e8ac606a85d4919feb8ac910992c8708740a1465464594465198231594ff0cf0c1c01c119b4f9b49b4c6412c9808ff0d1c1787a490d0be1b907fd7132e1a20c851420ce5e0cba0ab040682031742ea3333e664cc660835069c8f82039757872090b0a61bc09febba430020488540c47f5c8372e8981dd59a205bfa0b7f2f34535d83f85d89cd102dfdd88249498a41bd1612c5ef814f263f352fbeac1f9c79c3e9c73f79a5e6dc9e47e71e1de680a29a910fc374acc3dcb1489afd0b95792e9691a841b06618791e68a26cf2e46a10765e1aa2e3fa71b176d0132fd61ea62569fcbf8e0e32b8c7ec2c87efcac9787f5cbe1dc1e3120862b222ce07f520da3f4a52d2645ad43a5013c0e1b) (d 90 xbT (d 8 (d 73 (wyz 0x3c0ccc216224708131566aafc28abf17e8e5dfc6a2942fcdfd6ac281b59b04a2958540346a2942feb9b26d0100343a2c06fc59a334c0c6a849ec80688090cb90bec83ec85fe03ec83ec8b9c40ff0bec9397c557a3ec87ec9797dd2dd157a4c0d8091797c557a3ec9496e096ef4c092dc0788df4c0c6a849ec80688090cb90bec81ee85fe03ec83ec8b9c40ff0bec9397c557a3ec87ec9797dd2dd157a4c0d8091797c557a3ec9496e096ef4c092dc0788de3368cf4ecbf26c33e7d2a3ae7df3f32543ec79f48f860c08f6193e0671783334a13b0e22c41587b2c228260242ad1308b5d6c5e530662af44149ec9c20941c1e01a2f298ae4e93c0400d0e0aa1b93b0e22c41587b2c2282b4242ad1308b5d6c5e530662af44149ec9c20941c1e01a2f298ae4e93c0400d0e0aa1bc64b0c2889de4479a96783d8b1a5b256d79fa5df2524a12c05d13e9668c2e7ba614f82e7efd26f3df78fbd56e3ef1f7d37cad4fbd3c14fbd7debe093485724d211df97c14fbe09212148240fb9f5c818e1fb9ee9853e0b9fbf49bcf7de4d956e3ef1f7d37cad4fbd3c14fbd7debe093485724d211df97c14fbe09212148240fb9f5c818a1fca19) (wyz 0x1e66bc78a28ce7feb904b85478c986035ce63c69e2472bc602c3a14dcf4ba12362c02c10b0f50e90e8d2e52e5ce3c64f6e5c6818970246e58258230e4921d1c437068ecff91730d66f4b528711916f08720a36f0a11d13252125c14390920923845002512513306f46151618250125d75030c41a1d19037af8140b6d7d39bbed6357cfb9cd3157c793d5528bed3f3155fe53ebc284a25f4d413553ac283eebafb94080121e16c3715f8de0cdfc798c0a53ca73e14f4dc29df269b5014ea9d74dbf1268513f4e9b5014eba0207d7e8813e6f061bff5950c038c055b2839fc292d92ab6491f98b82e24b73c9725c270048922d907190ab02c755ec1207e6ae2b93830b31a1e190378cffe6730cfdf3cd5744c0b3cc6f60a706018419e0721dbcf47c1b50f7214e8c2312730b31a1812c37ffe6730d9701cf355d1302cf31bd829c1806106781c876f3c9711c1b50f7214e8c2312730b31a1a13c37a223801702360c46014844304e20ca40388224065202bc1a782920324000f801f34f101f047c314894f0524080f901f817a675e0823ff4cf8165818ae4c5a6565845e383374c24090cf17ccf5f1c94f11c557472c3d31490524159c671ccc0d40a1a16c37a7ff1fc03d44c15d1fc95d15cfffd1e1c0c00c001378c3004de52c92db0d69c95c86d41e798723023029b09b40e41a1b1803747fe9d480c2e0a144048f904e505c2435e8b4ad43a8098131672d2ad9c9a88474a2424bb4ad444c898f9980d4121b174378ffc0c0508c0711d8302489024c92251d71102d1b5573f2504775c440b5440118900c31a1912837e3740c10f144cc6614988d3a2053e7383e481ce08929120a34644c02839026780e2394e912021552d18ec8321491c0106343c2b86e8764608492d0a7592a5814c7598a7488ee109078dabd3d74308610ca185d01ec1ecd786ffd2adb420991da13f827e8c21099293c736878a2396a4d4048886cfc0244489b2da30404cea79939b8e1c038086a06030cbf8ff00df1b95201062cb9cc4601866150931a49f2026c247f61f86abaa400b93f23ee1b86e4091018634362a86e37782322098f9e28f722f87c47e75863da2ac0feb9b06c1d2742b01b4ae6c9e022ff0630219be3033ea4555c6b63d871c75cb587b290e57dff99759702023dffadeac6623dff99782829e1e3038e05193c50080620484084a0341240287709215c52844ae20dc28510a0149402808045004091e0b375f20cbd78cddff02a70acc39fbf3ceae55bbb053c1a03402a701cf02a730ca183312261532cc598bb47e0dd47fe429e8d11a47a6187343a3206f7fe6c4c784fbd3c255a4ddcd829db00866cb9115349090605c9bc34b837e7345016524322406ecd75ff92e262b42eb80b61210620493ca31364848e770aeb8dd732e2277106211714188231184080dc43b82c4c2ebab97122e2022b34343606ea8ae2208ea21148bb2d042546c890ecb84a22902bdb22203201947eccf179451d9ff22e61acde96a50e2322de10e4146de1423a2c24b828721241204a2708a004a24a2660de8c2a2c3224baea0618834383086ed51ff16c0198f6fe819f9ef5429e43bf853e100200b623572cc9981311a844098931465fcb7a903c8a7d20240844c30e6874620dffbfe63531343fb01994d3262d19367911d652fec7fb37c45654218a8e310c0864734c085459461b0fed4860218e352e1c0414686c690dcd93c045fe33cd888f029f272fc94bf66acb3f0fe789e379b679b3ff1cd5e6ef9e693cd0f3602cc684c470df4b346127cf08a86b84b86d3d448a25516a89a6c8515f643289544aec85ff7e83d90ca263260c9c9fbc051090c0a81bf5ca4d)) (wyz 0xcd7919668a507fff41b1f30a0b47f9f70027e898bb2027f109531a60d01a1a147c6745d8be102667f81f436884a99342b4295838e0678610de4a38f7fd031cd003101783a07100105c474015068140a18106e3102d903d83a1900542a1014cd1830a0678520ddefbffa0d8f9a301e3fc00f7aee008bc771262ec8117c0654c6983406860d26bcd102de40f783e86d019532685a45a3071c0cf0c81bc5effe7301a1dc919a72da80d80b1d404ac82578290540000000aba70067e095f70d39a1411c378c78421137223951d4835545293ad7d554505d2806101950b437a2c2a0bd810671e67ce06e20c3f2cdd0ae69667eb795bef3e3f2ce1d6f012335261f06e13))))) FfD)))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨r30,⟨r31,r32⟩⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩,⟨⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩,⟨⟨r42,⟨r43,r44⟩⟩,⟨r45,⟨r46,r47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩,⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩,⟨⟨r66,⟨r67,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩,⟨⟨⟨⟨r72,⟨r73,r74⟩⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩⟩,⟨⟨⟨r84,⟨r85,r86⟩⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,⟨r91,r92⟩⟩,⟨r93,⟨r94,r95⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def VZ6 : RArray Formula := (efBC (l (q (a (a (v 9) jVs) wf1))) (l (q (qa0~wgT))) (l (q (jVs~wgF))) znY (l (q (jVd~wuu~wh6))) (l (o zsT (q (jVw~wtZ~wkY)))) (l (q (jV5~jVI))) (l (q (jV5~wh6~jVs))) (l (o (q (jV3~jVN)) (q (jV3~wkY~jVV)))) zgQ (l (q (a (jV0~wkY~jVI) (v 9)))) (l (o zuZ (q (jV4~wh6~jVN~jVC)))) (l (q (zTL~wlS))) (l (q (XhO~qeO))) (l (q (XdB~wuu~jVC~jVU))) (l (o (q (VxV~qpt)) (q (a (a (VII~wtZ) (v 9)) jVR)))) (l (q (Xbj~jVC))) (l jsK) (l jVsk) (l (q (a (wgG~woz) (v 3)))) (l (q (a (wgG~jVO) (v 4)))) (l (o (q (whF~wpz~jVP)) (q (whF~jVb~jVY)))) (l (o xw7 zrk)) jVjN (l XeQ) jPl xT6 (l (q (jVO~wpz~wiI))) VPl VvZ Xin (l (q (jVW~wpe~wjq))) (l (q (qSG~wlm~wkN))) (l (q VeA)) (l jVio) (l (q (a (jVy~jVO) (v 4)))) (l (q (jVt~jVa))) (l (q (a zs6 (m (-64) jVh)))) (l (o zl9 (o (q (a (v 9) jVs)) (q (jVC~jVV~wgh))))) zpv (l (q zMz)) (l (q (a (a (a (v 9) jVU) zQu) wjH))) (l (q (jVC~jVR~zhT~whZ))) (l (q (wh6~whr~wlH))) (l (q (VqT~wrk))) zfM (l (q (jVs~qtR))) (l (q (a (a (k 2) wgT) jVf))) (l (q (Fnf~jVd))) qCw VAT wmc ws5 qo9 (l (q jViu)) (l jViv) (l (q (jTg~wlj))) (l (q (qUs~woi))) (l (o (q (wh6~jVs~jVN)) (q (FgW~jVs~jVC~whD)))) (l (q (a (a jrk (v 9)) wj3))) (l (q (a (a (a (a (whr~jVx) (v 9)) (v 3)) jVS) (v 2)))) (l (q VWi)) (l (q (jHS~wtN))) (l (o xh9 (q FM6))) zfR zcZ (l (q (wjH~jVX))) Xmq (l jVjO) (l (q (xWg~jVf))) (l (q (wgH~wmg))) (l (o zpZ (q (Vpt~jV7)))) xr2 (l jVtS) (l jVtT) (l (q (wi5~whr~wlH~jVv~jV6~wmg))) (l (q (wiD~wfR~wrk~jV9~wgb~wmY))) (l (q (a (a (a (a (a (v 5) whr) wlH) jVY) (v 9)) wj3))) (l (q (a (a (a (jVE~wfR~wrk) (v 4)) jVC) whD))) (l (q (a (a (a (a (a (v 8) whr) jVx) wpe) (v 9)) (v 3)))) (l (q (jVA~wfR~jVW~wlm~jVC~jVP))) qVQ qSc qsB qHC (l VL2) qpe (l (o zrf qT5)) qDv qgC (l (q (jVb~woz~wiA))) (l (q (XbH~wia))) (l (o (q (a (a VSX (v 7)) wia)) (q (jVtU~wia)))) (l (o (q (a (a VeA (v 6)) wia)) (q (jVtU~wia)))) (l (q (jVtV~xqK~jVD~zhT~wng~whD~zrw))) (l (q (a (a (a (a (a (a (a (a (a (k 49) (m 12 jVf)) qAY) (m (-10) wgW)) zye) whA) wrt) whD) (v 4)) zrw))) (l (q (a (a (a (a (a (jVtW~VXf~qVF) (m 24 wfR)) jYq) zOS) xio) (m 32 wia)))) (l (q (jVtX~xN0~wfR~whA~wph~zrw))) (l (q (jVtY~xqK~jp9~zJp~zzg~wmY~ViE))) (l (q (a (a (a (a (a (a jVtZ (m (-22) wgW)) VfI) xqx) qe2) xqu) (m 13 wia)))) (l (o (q (qD9~wlH~qfh)) (q (qD9~wlj~xWO)))) (l (o (q (wrk~que~jVe~jVB)) (q (jVW~woz~jVb~wpe)))) (l (o (q (a (wpz~jVP~jVO) (v 4))) (q (wgW~jV1)))) (l (q (a zBT (m 64 jVh)))) (l (q (a (a (a (a (a (a (a (a (a (k (-54)) (m (-15) jVf)) jM8) (m 21 wgW)) xCd) (m (-3) wfR)) VTX) jIg) zyW) (m (-8) wia)))) zh8 (l (o (q (zPA~jVr)) (q (jVQ~jVc)))) (l (o (q (jVb~jVK)) (q (qf4~jVq)))) (l (o (q (qgz~jVZ)) (q (jVc~jVn)))) (l (o (q (qyA~jVk~whr)) (q (zHO~jVL~wfR)))) zSG qSO (l (o (q (qgz~jVW~jVB~jVC~jVP~jVH)) (q (a (a (a (jVc~jVx~jVD) (v 9)) (v 3)) (v 2))))) qCf (l FfG) qGX (l (o (q (zII~wgF)) (q (jVV~wgT)))) (l (o (q (zEw~jVo~wkY)) (q (jVE~jVM~wh6)))) (l (o (q (jqB~jVr)) (q (a (k 63) jVc)))) (l (o (q (wh9~jVp)) (q qgE))) xrZ (l (o (q (wh7~jVN~jVY~jVp)) (q (a (a (a (k 2) jVI) (v 4)) jVf)))) xll (l jVta) (l (o zGM (q qUS))) zh3)
private theorem uCo7 {c:Context} (h:known c (follow VZ6.get 63 false)) : False :=
 Gap74.udq (d 81 (jU 6431503 0xe5d1991cedd741aaeeecc99a38181c0d53ee2) (jU 10691214 0x8747c41999bba2621513df316642ea25d54a9e12fbf9752)) h (by decide +kernel)
private def zlO:=tree85 d (rL8 [qxu,qlI,xjN,xIJ,xed,xw9,xHI,xHP,jrT,jE1,jnC,xKh,xvl,xDI,jby] qxu).get (rL8 [(s 4 14 23),((fun t=>jU (t%268435456) (t >>> 28))),(uH1),(s 4 15 22),(uOo),(s 4 18 19),(uEe),(uC3),(uD6),(uVA),(s 4 17 23),(uA),(uE3),(uKA),(uH0),(uG8),(uW),(uGB),(uEV),(uHu),(uA9),(uFl),(uBR),(uQh),(uNR),(uJG),(uAD),(uWV),(uG9),(uIi),(uHA),(uHz),(uAV),(uA7),(uMM),(uAg),(uKp),(uXA),(uDA),(uaQ),(uFf),(uMp),(uOj),(uSt),(s 5 10 19),(uC9),(uId),(uOH),(uDT),(uV4),(uRx),(s 4 10 22),(uGR),(uYh),(uHw),(uKH),(s 4 12 23),(s 4 10 24),(uCE),(uEU),(s 4 11 27),(s 4 10 26),(uLE),(uLm)] (s 4 14 23)).get (s 4 14 23) 7 4 6
private theorem uCo8 {c:Context} (h:known c (follow (follow VZ6.get 63 true) 81 false)) : False :=
 Gap74.udq (d 24 (d 5 (zlO 0x5c54483d7159723df9673021c97b788258a1053841cff546f57a8a4f24481913f4aa086619122fcabb4054868d8645014293689b6e1d0742786720c32a19541509e458a104823eae4f369f5384eaf1c4042f97888f9a72287308ea3a82a0123c709e06e3fb89d7d523d24e7f5891e8d15448f50bde9c6218a906883289940502a288a23f23ebe3d3ae9d62971346eab0817410020617c14c10e17c302f887a22db3003ca80f2b8114410f7017c19a3036cc15b3043cae0450a2a8bc43299ac1d3e9ec77d975f28ca7078f073d633c1a06701d2028fb6301c00d33d6707b07cd6397f2a90a84f13b208ae885e116ca038736b8e850e801d18949d7c33a484a416148e9e01c27488948d7cc3a443a4074a0a41f2cca7a9fa2028da456efcfd74f89f67ebcea7e7a1cf25123d5b42a733af48b667ece27f9a1e56d0a1302f0699ab0da007c2867569fe6bacd4335cb4de6b68762d3ae7510e8728650ea5a6735b3a1d4e7510e4160352c2b83d5102020219d478e151c0472acc3548c641b30064123851822a488e123b4c438e02ccc54891822a4850038215) (zlO 0xb8aa9b5abb4b6b22a39ae238a30e90823ccdff28721d64fc5911f0e713b5d4d73b512132e41283267fd5a9fee5c4353d5a3601e2aff2aa12ab527c52079d8768eae52ff5c7b3c8bdfd594fecb874d78e67fd20a134d9ac850c2a30407537b97dc4742cd70bce5c748f0eb1ede7a1e2de52f2a196820ba875843c1ac7ff7950b49a1b1901ee82c8ffe7848e024d98fd3cc68e0d60c864b34020732aba259e2c619e4064064966fec8ec9e8967a28ece0cea9646641a834383103e1ffcf7c805cd7e81d2419fcd566a4582bf85fcfd9652514a049483441a22c08704eac8764198311968e9204929614392686c6407a2ffbf1c3660a01437e000591a21c35070d50758390f0bf21f91882e3118e4c72639a54c6288d145b2351f18fe9523190724d0d8ce0f7443cc5b428e118142e08b522d444c373226089a36487d065242fe8951350144d41b6572e460c90ff5054485567d47172730b0aff2826fd8c104fbc5999cd89d693aa1a53b5abfe8bfd17f99e13bf13c65e71e88822a64131cd97fe3df85fa9792f90bec764c7dfe28fd8233b93ef010b0c7d29bf3019451f004677b785147c9bc00a3cae08cecfe42c4784242ce828251c2b346e411e742808cedfe828a51c84986a687c07a8f0a7f68fc95f807f637edeaa3e867d181d1bb5810a366c7547df99fa33f68188e90ea53f051f28fff428594d0c8b80fb848d59d808fc81298aad9a4c26b32a2aabfa8c82a66168d112d35755fe650ed7ee8abf5a7c9be07329dffe2a784d2f5bc8753bea9f312ecbb3bc541ad1f47cff4753ffde4c108e473c3472c03988c2aa31814ba418f9a0c20d3c9069eaa33fd168402d0d9b400204ba8dfda5b21296e88a69351a571ad5d911c43d21831e677fe50f21ef93f8f97879d2675d4eb9dd4a499198380a789191ff9751353ff3474262bc5dba007e1f72bb2ece4dc397430edc2e52fca92050087344080036eaca7f44284053d594b023f204a62ab669309acca8aaafea320a8904c2d1a090480469abaaff328809f349d4c88ed6ae74da914f0fe1a033673ff8cca6552d95490210cf0a65ec84e9e3c29d05788c43bc8234effc511d2e8ed6e700f1924e3c0404d99ff8c9495ad889e7182eed38214c8909ba2a1f129bfb90107c8f9e4523434c45242c4651250590ff1929e7c740c7b3bff3353554b55402119e29af6bd3af4eb5347d09d19bd1d3ff42e221fd13492784b8299ee0c89effabd121241ee1ee4cf556fcae8aed0311d24d1e6ba34abfe8510ceee940380086d1d038e51c224851c65a8810940e805062c4909d4210316a154f16a1f9bc7c3704d9bf3effaf164ce1da7092739c2774489373a3f5a6a9ffa4083833cb3a2f00c5f15a25c432159ba249bafce64ffa5d7e3afe7f80625d7f1ba5e0f6fceaa752eb96c06c23db00eb975dbb8260f741eff6c16c28314486c6a07e508217ea34e9f535c9864a2e77ede5d6e16e68d3c7469cf4ec67944b8a25a51a64ec67a7630a34a51a4c52b0c92c1ed1a7a8d3e69d8d74ec7072490d0ea0fed6a40dd06fa0bf9bf5d9f4ae35e5702570640de390373d16ecf90da90d990318aa089d0f8aa09031903014e339b999037a40df345bba2a89154e0f6921a1f01e2029246ac5800d284676d7a43734de5224306689e0b55a3577a11ca2486669b3e512792d54148352a2783d4425eb18038002088041ce739bb946ee0377670a1deb0cf7c8e14542f8337cd0bfc80413df138506f5987be242f942f88612b8257)) (d 23 (d 8 (d 105 qlI (zlO 0x2ae6b8241edadce8ac1fffd5263401af9f2665fd3b8813f44c5d8813fd4c69834068c2c858125762486797f43eaf4c9a13c10e8ec1da1d20e39a1f1901fd9df5dffe9d406be7c9280d10ec7c4381317627cc09531a61482928157066051501df87cbb90c10254ca91014533d0180340241c734423583fcbb3363c00bfc93084b71210fb5269040a1c1e1ff2bd2896188000fc36bbe654774fd85cf72634ea291f21f15129114c08291fc513104f09ebf1d93df49779e28a27c4fcd3f0936f141e2284e004131d0411082c088270189a48a8300cb350a20c2cea90346b8ff808528113c413497204d4850e8151215180545be2151e806033fc8517c3f101c70d103451e04b9441a635363083e19f9cc40d4d7c9bcff273f6ee7b8e0e6f9e6538ffd593bae2e7f0cebfaa3592ffe7bec026be9f26380ec427fc095e431fa318cac431fed18e8c11c08e179a3b956562e5172925d13ea0d4d1923891cc10fc4ad21e41c9343c3983ea36b33bb7a385bea03ddef5c301af7d5c0427fa677af93fc4cf65f0a1f29cd0683e94da6cd9ef7be5d92653da2d11ee1ef1fa501059aba626539f412f8fb333b0f9c04d8f84327754c619c3a1b4379529a3f4655d953596c82810388d4e8940f3deb23dd01af7c7e65fe9bbd7cbfc4cf65f149f539a0d07a9e05026deebb5d77d1a9d53da2d13dc7bc7ea1569e21e9b815ff33328f0fcf8a3891f1f0433aaa63c3ce1d696b21dc5f47bb2a6bcbc90c21c721425d1f1a63a917fec2acb68097cf364e81d80913c281244413c985a482ad055a58960087e10844ba1e4710334abc2cc6a6c5607f0795bc7ef93e9daf5f9f373d8ebde5f8c74ee7afe2f8ef4fee1021fef5def93eb5ebf9ef15d779e77ef1223762cf8b33fb7c0b7ae9f8b5f5fb9b959ac97e560774505f87b98bdfb8f078fde864332df75fd2baf39fbaf179fc4d9bf9747a17fa9cacdf932e5e5fc7a6f7b89c725fdee3b94657f88bd50e5df79284a0f8bf2749d8dba99ebefa5294664d0b12fc8f8f6fa5c60b267ad6fa6797df40087e7e5f0823ea580964e9898b4c95a36f87aac167e8fcbf65db9c7f22fc4e3d93e25d969c328fbd5dcb257e5569b3b9fb24fbb3f21ca3842bc7c604c8cf2d6fc98f5be40021f1f2df5821198248bc1d9a9f830130f12cd13e17a7abc47d9ff1fa3c8d2bbc11b2a8ea55254d73754f90f6defaa53ed2db10e0f874f75ff35f872f9fd33d39b91fcb813d181fc7ab3cd3c60618fd13d13e5cfeaf4f5858d87a474273fc4398121b674735f0335b3ff9151e372f83c66580f821d6734f5e76f4ff1c91e9ebc437bfade0fe02bfd384688f15e444a01e30fd32850f670201ef7bf47269d4a9f878efb6996144c3ff9d06026bd3ea06813fd09af812bd0aef012bd3199590aef6f4674606806874e4c768762ba7eba6bab0e4d3e5c924f468688686f4e5da683d2487c7907d63fff4edc032f3e938167f89f7204fe265d9027e6e98ee298681a15cb1f966582c7f899f2ba69a25871c94c8ac0f2ceeeedea6065ff9278589dbe27099fd5e14e0e14e2c164bbc5e3ffa98de14eac970fdcf992c2370197beb34ff26ef5f2ff133d97c6d4ea9cd068365a2c22cfa2d45880dbe4fef14f68962437c907857ff3ce811460a054aba850126d5cd95a3b9372108212b043e086292b9b571e504ee521285284dc3504860560785476ffd6aaf0db020e23bbf626426949ae7364e27239427ad56824ec4f604925366c36d08344ce4b34e6e9d4e6c75b20d059890f8ca0f23ff9f16012be9e702be4e81039953d11d102002010336326330935944b14764f47d122022066706310923320d41a1b17c1f3ff9f4e016be860363367e2cfb221668ff63f6090090c4644659a72288624ec86236df64904909e2bf122818834342e83caffe7bc02280500a855c51e757315a2e43720420211824412b140ab995d1722424bc3508a504b07ec3fe9e2cc06986c3529e007d9b18fd1ba91b0236a74cb618ec33402674c8e2340c7011b47a0113a65b0cce805480108acd4b8ca0f59834da9e01f66c73f46fb1b08daf4d361da01be98ec3e4686382368f4033d32d8767403b0020b49a9514c1e5f)) (zlO 0x1569126d546e73665647ff5bd01d9cfc59c82b73de436215b8ef12710d10adf538d39b4a0b90b80f1349b480f08f0120a3a39fb53b3b4ab4906a0d0e8cc0f8ea427fd0a8213c09432dc70448fb82299340f852c2f409a3440881fe85128f0c5d91e525873e847133ff75e0bd2881d30939b8311300e09e488300f8c6bfafc409026d9bf4c2965e8ff8f8bec20fbfd05f242bed0457ba26b98e4ae131713017c22955afb62d10886e34587314c97d674528b846fba67c7044304c844205482346c0b8480302510a69028952c82a3a3d0124450a80f0d5d13083efc84cfa902c0e8c10808c93104106a8571100542288ba1429c2a9ca3b53255114509425584875292012bce974cf0ea608d3717a3c8f917891e270970965a6bed974e4e674bac68f42fb5e1ff7e62fcf251b0061e1e10d42b21c284446c256054c4825fb8d28955c89494a6748f38180687049078872f40199dc8e7ca35c0f984447063029415378d16752b657eac692967632f07fd7ee74c7d2fff762cda132574776686b9f2b20919a8e0981e41d3441e46c00a8f1b24a43688f0521244b00f3521a48af334469eb51eaa59075ac410604302583f9f27e984a803a60e7480662602013c93061bf1fe15254e138d23562bfc8c6360f39f034108fc012236e488128cc4304cc47e018a52611053656c36037452037c56256656422f1c6ffd09a0555cca24928e9a6c6ee69b136922061234d5e6aa13a1690b4d0870950d919549228f24b33cd67848c2582d2686c6307f75c5217fe7da01a3884a9be740a44a850aa80ab499423099869a3982620a25a2a7e9942ce62388fbf256fa00bdc3f03fca39c794501c43504a52a93f2b6e3f294d706212950e41e3d5ffcf3e02d181a574ce08d79593673063f4ce9828050bc1d0190740e11d2b9b5747a68a1279266e1a824322b03dd05852bff4ebb702cf130db87804c6e61e86130fd2938bd1dc19901990683ccc3c683c98bd18bc7c201793303952b9bfe9cd1dd19911991341c341c8cd06849a4a688007deffeb85e8e1d920e6bf9a0ea83b5fe7ecb81a406900293cf1600a4f4d19346d85b5eec839a264116f2cb91a4469152618980fe8e1f88828d0e0e60f23ff3c50117a71f00894624182610365062b41d0090244086698ab624d29466d39762b4224891b025cca0c3921c16c1fcc2683fa7ff824801a0d7700a6025f96e42256e4c8010b4240962412c5a91d08fd48d490ea434240962cea4aa441e835302f83f5489fc3cf99b37a7339cccc99c60ccce905fa8ed1cf4a9e5f4c524c0491048bf2fd47cd2aba4e1336e8967c17cf09d4f013e3848048be1c831afa874410e5ef5e3771f13660f89d47111c3df4f2efa7df4c6e17f5118af1daf1c31c0c7209aa17f5ff4c2234785fd4462bc7a4a860c91181c426821a30d5929c1ec1f482d14bca3024cfc0c915f0cbc6e246ab6e28a6e4269d2974a0060018464088e909afa23974269d2a0189f9aea23416035303103f9ae3c841f34ffa9e16bcbf9374e73fa2fc9cf69f05faeb87dd7dd369cf8d467f30ba58d97f3ae1f7980c25c004e0f8c59d3e657f500624b9881a44441444a808a7e1f2109ac481347813c689a67906f9f855c8ebff4e0b783c8c9aaea785e1f5c5eb97970087a0878701c47ae0ba906b8dd71f2e010f9f0428b812275c8c34e4a6c6007b923fcfe9e1278541f18409b4940e4f9af327287035003224e0056e42b727141915f720711e0c8938015ba720708e2b9238c597412d5c38f846f6269f0ca789f0404a7a80a65ca451b46a0803ee5f109203fb948a3a210902f12313b1e3574733f753035b24728e20216d0ed79b783b277dcc2c7bc23a33042c863796f96221e1c5ace00cbcff558197532b42f472d40b1647a13a5959d0d420befe4d)) qxu)) h (by decide +kernel)
private def zac:=tree85 d (rL8 [qlI,qxu,JAqGz,JArGz,JAsGz,xjN,xvl,xIJ,JAtGz,JAuGz,JAvGz,JAwGz,xed,xHP,xKh,JAxGz,JAyGz,xw9,xHI,xDI] qlI).get (rL8 [(s 5 15 17),(uaG),(uJq),(uIu),((fun t=>jU (t%268435456) (t >>> 28))),(uAd),(uCR),(uBs),(s 4 17 25),(s 4 17 26),(uBD),(s 4 13 25),(s 4 16 27),(s 4 16 25),(uIR),(uRS),(s 4 14 28),(uLC),(s 5 16 16),(uPL),(uA0),(uI2),(uKN),(uUL),(uS2),(uRl),(uEZ),(uOU),(uUe),(uFw),(uX8),(uMR),(uPW),(uKF),(uNZ),(uRi),(uEy),(uH2),(uJn),(uJ6),(uZv),(uaF),(uLv),(uGf),(s 4 18 28),(uRp),(uTD),(uBE),(uBT),(uGR),(uOu),(uWV),(uD5),(uJM),(s 4 16 30),(s 4 14 23),(s 4 16 26),(uGr),(uWX),(uIy),(uA),(uW),(uUQ),(uCc),(uUH),(uIK),(uT9),(s 4 11 25),(s 4 11 24),(uE3),(uA5),(uVA),(uKR),(uPH),(s 4 15 27),(uC6),(uET),(uUC),(s 5 15 21),(uF4),(uMT),(uCr),(uL),(uIt),(uRV),(uLt),(uGc),(uXn),(uXy),(uRT),(uIP),(s 6 8 11),(s 4 15 20),(uJ3),(uIO),(uNP),(uIS),(uX6),(uRG),(uI),(s 4 17 22),(s 4 12 25),(s 4 15 26),(s 4 14 27),(uPK),(s 4 19 27),(uJx),(uRc),(uDD),(s 4 14 31),(uJ5),(uGM)] (s 5 15 17)).get (s 5 15 17) 7 5 7
private theorem uCo9 {c:Context} (h:known c (follow (follow VZ6.get 63 true) 81 true)) : False :=
 Gap74.udq (d 105 qlI (d 85 (d 71 (zac 0x2aeaa816ac2420031a4089100f9064c2e7b02f78d03060a8940c082a08770e8181fea176c2fcb09f2c4f96b3e583e5bc64cdf2c83e583e584f96c7cb21bc4fd8241e3fafd227eeb74d1c924d266e2061928c08027e0f2a430fd8800f9c0e10614ca3408492340883836504e3041522c00440110458916141688b401f90528b0811204488b022e04421808710d6c835e331eb1c3eef59e63f59063ec7963dd65d838a82a063e31ea07903afe4aaf4c7bbaef30795254b18c68d8a1607fa6e4aee6aff9ec6082accce65de7b42412f684510efc9dad5ff02e02e05fe8bfccf14f1fdfa2208aa3b9b2ffa172172bf0bf475f218477445e1ffca71b02b77ec088021f463a94c5688f35a2bd578bada292bc541613c8595931615bc523050c6574278b9420f4129c190273a2419f4797e49b3f1ece64797833f228754797e97a524b4a963a7aa21f109065952d351e5f7e786665fa332fef9e0f9e2171ab8906791e5fcfe788e22c34303e84e332b69071cd6014a3a403026455e0520c42a0ded82d683878ded84cc896b04549d4837ac62ac6466472c2a55e6520ebe1ab452e3384e5599bd9b00299c0510ac095d94cd146692bb1e90803dc03dc4748d590959101708f71058a8ac0e908a90883dc83dd96b80f71c641bc61dbbf71f782db7260abf80e1e7db4ee3dc05eb52fc38f0ce02f80b6e8c5b9da779fd1f3cd1f39a3e6b1e5663ca9316af468f92608e78fa3e74668f90d1f2bc4404a608609c9e1f1dcf37afc19f263fd3963f81f9313e3c1f803e4e193a48e9dcf060fc560158007eb07b307eed739f307f4f8291c4f8407c03f207cda7c7839648707a09dc7df3e6de9558f2b367c7be70de4eede049d73ca71f8e7cf8a71f85d470ba6a5b8f5d1917519171c7c1c7c1c7dffce3ef4ce7cf4d36e3cd07f8d19179c7c9c7c8e3ef0e3ef8c71f7845a48749809f7860fd6bf867d0ff27c1bc5ce21fa70e61f803e2e192e7cb36b83f15805600c1f4c1f5fc1c183f0d647e0fd560ac1f0c1f47c1c83146a686d09c40c4ea3b5e203543ebc81ad64db14554c2047a125cec08f0011c64b922aa6cea56b03138ce74339d040c4d20626bfaec81aecf6f0313ace758d76726bb3ed764845c6a688809eb10944004e103024c381528d4c88a9894c8406085786a504f996460923092304c708c71848c091901815588958a24620918091a048c86c19f78c85773a1815cfddd36ec2095e7e0d3257facf77dd3bdd34ee979ef56529dd34ee927de0ee93652c475210c25828f3851b292ee9bf91d68680d4c0d613eb642c2a100346a6005089140ccb655b116ca9814c75b11604b00581411208c8a23213bf818ea44b6f22a8a22ff2087367fd92ef26d5b467c23c9548cdf74df6b7c654b37154bba25d9c2812ecf68bb46c236130cd1cf22d744bbff6128624d0c8c21396bfc4bb040721a01e16a500218c960080c8013d2cc948047e080de61bc13c19404404a89aa3cd10101b3e611414410720d4d8ca13ffea7c9be07329d1ff053c2687a93e8707d0afaa7b2fdf65d9de32096b753d3df07c4e3088de54109e2b957723679d73f941ff05ef3ae790afc029eaae7f5296ee9c4a52c255d3f66ab93fa3678f11c0d9e28b5e916bdbcd8444a315c7f55db393fff79b287b4d0d0f813951aceef585392009d1c0f8842026be1fac093f45eb027ac013f4b5f0feb027ac0dd001eb02a14250a1c5c0cba1e42012af27ac3e2e04ba021bc4f16208afac96d5d033715a005c830415cb9c89d5325487513a06fa42db92d3254c959c57dbe4baf0b01a951542767477ed848d1f905475e292742023775e8f43a775e8eeb8f42501455cbdce8e99d1a67468e819e7dd78951b99d1dfd033d0e59a961a42710754c0f330b70005c83b816112617930bc14b430ea8e17830bcb4b41a5a19d80c2f4417a42c28076c4755e00e13b0252d30ec0a58521a847303cbf70a0fc88714a839b863843458c5c22025e2102b86786cc6d029f807a3cc6502b86ce63b821343f41404505b8bc5c2f570b9d5f79bd43838be9f67d520a8372a3d98700b680dd0489bdf44a8d0a1baa31546ea2521f302a20d145519ea951b2a3979f320a2229514027241e30225d948603aaec9d2e5fb1f07a1f2388e003cceb935ac5f2e435c46ba119e40c134361f84fee4a936cc80269058ddadfadec5b9549c40e496f7527303b25be54836aad48cf058fb2496f3527503954824e2bdaa418a34323284e1698c0fbe3b6daf02db1c8f467f3fcfa698497790d79d3292ee61afa5cb8678e7d1e33f925dd435eb4c5a633972e83526a585e09f28860bb3a132b9169ae3dfd672bbf9f3564d6e45ce7b3ae857e8320bc405873e2f2c27b849e700ccd79ba9e5efe5af4879955d58b53ce694d21c86208c401898c5883548a485209c6ea18092eca6156125b6f0bd19f794c964c014e29ce4487b68e463843a211db041dbaf0ec1face81a993fcc7c9e279f4f262ec09efc3e9d60dfc2b97999a1fcb17cd3cc3f9a0f8173a06a64ff31f27a34f262ec09efc3e9d60dfc2b97999a1fcb17cd3cc3f9a0f00f0ac40098004420402010cce38c41a8a68a02a294340c5000d1821a1884450251642000e5b) (d 21 (zac 0x4991d43c58603d7ee14339910e2956f4795c8666314040a60f0c98ea04f26b1d3ccc7bcc6502b9204263463cec74281af2ebd51c831eafe1f9492e9677c7cb93975c6894ce7b3838d139d0aece1757b615c57b7e5c939a9cffd7fa4e642bd3889cd9c6e3319e4e199b82254ab7c6f4df68f53f0c198b92b2fe0ac8abf1523f7cab787f07e59410de2218e605530be64234b801a90aa84788474847d60253d8823360a53d306ba37502112423ff0a653d506b0847360560ce37542e97e44bc1fe6fb9456003a54e2aff7f7a7de5f79fde6b5ef01f007caf18d7bc3c6a7d8beeff539fde55ef41f107cfe18a34303084e41f5f5301338300b1011f819a0f682083f310a0b41849ac18a18c9821a4405202df38a7741fa4d2f1042996e603c452eb170f167b6e08bd2d9d58c57f2e4125dc1c90c97107710bab119e31d492e60e9813c22124aee908457a64114c4a4122482512b02853885977510119441cdcbdedc737a823c700a72c855f11b8eaf242948afc90418d4a08413a9c4c3cbb0b208fd29700da4ec02e5fb4f85fb72944ee25dc75dc49e815c4d2b95049894b09213d3655f7abf63ea5f7083c223b42ee417dc4931e766bd1da3b2ae95fe3b177cf3e45f117b5e3f5e6bcbdc86df3eb8ae4f9160110110508640966000537632a0a390538631f494063053fd20a10630f49a8804b8d0a54c04976e562793e8199fcb3c9e279f4f262ec09efd2794eb06fe29cbcccd0fe58be69e61fcd08247a1839353898996411f87cb806e4ec02e8764e21d814a65501812e4f407f2a0831294108270a2b) (d 18 (zac 0x30f6ee52686d0b62400a87050810054c383460349c400e417101e20e72682019c82e22a1f80e9c23d53629e3f27a1fc54be7e67619a3cdc1c7d70fcf0fc680340a71fd73f99c7d70fd6812e18935262904e2a6c53c7e4f43f8a97cfccec33479bde1f8d006814e3e8e3f7e7f19c0f0fd70fd6812e18935242684e07) (d 117 (jU 14981782 0x2097af9247010fe4ac44200b6376e7ebd2412f07c695ea9aa717b0412f6f64f326207c6854765109bba097c825e5cc98a) (d 92 (d 86 (d 100 (zac 0x3c6151e57849b9ecbb9e6792b7e7a53e19d529f294e0665fa8fba777a7722411217ea3dcbbdb4cccce3faf6fa39ea3ee9de89175e58a6e1aa24343784e596f5e947c0e2e7a30718e9164d6e6e197a70cbc837e796cc32f47e28e70bf3d2196438f61c7a3f1575f9ec60f5cebfd6f2432d432ffafcf486590e3e1f8b10cb504acebfc1c924404784ed7c671eb1e1fb30f21e85c87a0721643c309cb09b717fac1e4708e1f86536db1f89b5f26d511ff4db6c7c60fa397615d6e3119f5c28131c8087aa064ccb2a2354150db7e5f7920882a683a7544c9b0779b79a0a41d826e127252e2704f51a860e8bfc89e0af3d159e997cb923c97ae4be12e8bf492d7c8b75e771b9a0d119313316d8af1993ecbfa716ec6f68b47e2da1e227e57c3d15e3c9e4fe2e270f25fc2744bfa5e02684e54ae45bebcfb8df2702708c9e13cc5bd8afa3327cf8b7d8dfa70a70679343420e3f0dc26adf9f78e83de04d638c3b4c4118f27cd707e8f27e6eecd53514fe1e1fe21cc2c23ff9d5cf0d71e60fa639841cf8e7ca4f5ca4f8af5e6ff83501a86feb7f3eb960fcf5cb9967572703911cdf8e8cdff86a43526fc37e8cdf41aa243a3b84f1ffceae786b8f307d31cc20e7c73e527ae527c57af37fc1a80d437f5bf9f5cb07e7ae5dab3ab9311c88e6fc7466ffc3521a937e1bf5e361ee726ff1c0b21ec7262e26c0082661cbbd43b518ed01d8902478e0e381f0d179de09548766e81498728b89e38670d0b9de422b24303404e2cf853c163d99fbe9b85e4ba32e1d92cf2f2eec9f722088597b7c8f39c0f3e3dbb8f8cfbd114436d3c1e4cd3c2c9de614c28d793fe3ceafcf1ef31fe9e457c46bf3e457c915f88d7e915f23353711c95dec8afae466eb711aeaff6e22d5f0ab66adcee23f21475b88e915f5f7106e22fd5f41ec243a4484e5fe5f5cfe1f799f1f63bd0bfb383f066bdb83f0d4fe5ab0707e05889f7f0cc6d4f2f352fe963166365f1fad5c46add2ff1d5c8f6636aa5fa05620ac36d06ae2f9ab74429ce47839fca6b71fa3fc7f0ff5fc0c66b5e0000338dc5fc5c5a7ed168255ee71eabd0080fe239be1b) (d 58 (zac 0x383b87bc87b8dbdf28f19fd899771a7e0e4ce93ce96a3a9fb323290c6f7cc5a90e30daf99534feeca4550dc4e53d2eb9bb49e201148604f0f00513311e5e9784a12d3254e11146c997c4b12b34b84051f6a98c1a6e2f8793163d337ef8f0263a5e5e387662999ebe3b937dc701c24bc8bdeead2fed5a967ba7de709c33968564ff5ab87f214eb010f667fcca9169c5ec49739c42acbd31c3a46537970fa38ee274e74e67081884a784b09ce953069b8be1e4c58f4cdfbe3c092e97972e1d95a667bb8ee4df71304cb388bdeeaf3bb56a59ee9f79324ccd9a1553fe2d6ae787fa4a7ba0c7b3be7e93c4e797b64e99cf24b7af4e3065629d3b8edfb56e6fc9d3cc999aa129373a559f3f448f34063f33ef976fa6af3dbe267b2cf093ea7301827b8a75d4e9f7bcecf7cf29a53d82c19fa8524bd8a73d3b36017d8314c21a474c4169eb80429bccfd6f4d785a938f6a0d5f976afc264c8a079ab221d0349c0a1ab31eda78d59cd5f8022234765a2da8f99854574266426647dac7cb43e5a058bcb457626662f358c9b86a494e0f4138a8f586fe05cc02ccd18cc07d067d071c231d231caa3c038c572c951c1735122b996304fc0aca53a5e34f589e467c4845258cab2892f19826378730d4d8f413ea6d733ffd26427e0580f319f7f3c17a4f48e73c27903033f02ee479e94f85c0b8cbbd1b236de3d1d78df429f4b8973f8b48fd4fd0ffa8245e82418680b81f4293e80380f8050981489f50f26c13eaa8a800a23c82a082fed855d8fd56900aadabb2297252e0a5ccd569093094d8ec13b1105ba72fd6f4963c956781c9d7d154e9d1e9c34c9a1d4ab866f7d38e688688b53d4c7caf4af0233e232234f05f6be7164d38f689688db53d7353c38a2e27) (zac 0x61b45c16a3b879cf97c10547051020253181a603501808c0b881e200dc03716305149c52059ac2038c0b8823709b8137345465fcb785b53833f09f4edf0f07af3fcf67d7d1be09f4b26e389fa74f910891de67ea7f5a7fdc1f19ea7e7bed3f44a25389d1a685a63fa041058c21c82904120c86a240a181961fe3d3986ffd727436f4ad7ed883447776c9e58fdb1b681c909d29bae737210420f427cb696db9ba383223f92ce9cde84508fc310486c6509de98f353e087e0ebb55faabe06bc033b2a71f2bbc4e859ece032147259f5f5c9838f078fec754f573075e2f11c63f0594d4d8c413e4696347cd73055c2a3f0d2f135c3239a6679832999064b9990c50141e621b5ef30ca4354150d91d37d0a6bf8f7d363ea403a548f81e1f00853487c180ac0226d787c0220141415849fb419a80d403ec269defb2d4d3ab2ad1b683b505a81f862894d0da139f726ef7d24c78ca73c071e9f897c9e6e8f3711d91dee994f0653be565ce007001cc7d4b7e3d7f1ebf6cf5fee81bd97cf06bb6ba565ee017008f5f87afe31ebf072890f90e1399280fcf11ef4c87e9b598f321f9e1ce436c8b73d70e7461ce2f9c7b21fe360a39cbc3978447bd397b911efbbfd77f8f1407c72f7dc5b9e7b39a4d0bac147b97972f3f106121c22c27733adeaf01f6cdb16c52e1ca874608a8d1c19d49cd1e85c99d3ea9ccea8f5e1e2efbc2c3ca5faf7e053da97b04f80ff697dacb8a5f54be8b2d12a95030cd2bc9cf0f84de09bcd2acb34d12a8a5e84a830ddf07f6cd2b87d26f274624ce14bc297c7297418034424284fdde5d1e9cc35ff58a675d0475da76a1e76a6c439da3f909cae1cd0f83e3c3ff11444223e88a24d51d733108c50e6c7d1f7e187243a3004ef680c5d90489515b980f8d5060e40b88a804872e49704b98484cf2a98aa5a83954459eaf2c5f50161736792a5c79604b17c615be30c640a0cff000ab1c028441804860051b05428150a1142822850d42803961f164031640c5900e80a0509889081d0f41810f3c1c5908c592316481d000742c7e59dc9a0fbbdfc14fbf3c9ff2a5f7cfbed8fbd3c5b81c9f0fce038070fce1f43ab387a79d5ff1e1d70fee0b82387870f8c70f061c90d0ce13997f58832eef29cee4c9d0fc6f00905bc1a7317830e06d6469ad38d83039c3ea20d4419303577f47888981ae1faf1695f63ad5c3c25879179e1e66209d8dcc5607304b0e92c3815a0fcc5602b10f8904f42ede953713a09d28cef433bc84137e104c88ff9e2b139b153753a209d6674de1c9343c3f84fb5cc67fd4144d366b22862a24123a908263904820979ae179cb8edac7178178779e8f08f1bc658824f509accac7578578fe2faaed589d2a3b))) (zac 0xdaa8c8de3016e61e12ffd56814e023af2182ed0f8bb23a23c417b0fc64afd03e07cff903206ae7ca5a3af1269f48f91f7f0d39a1b1642735ffa8b40a9c611d5e40416da07c5b646d10788c361fe3395e680fc07e7ff211908dbcd68eaf129a73487e43f7f0d49a1a1882736fe3f22f503006d9a1e02bd8087ed64805d618a040a36564b07d26c329ec40514791923b20c2929b14427323db339851b8c297133acb649866f441b211b0daf4ba86fdb5fb9d754856cb6ce6f420bbe20225a0051f828b8a1544cb7e44c37c98713502c85ee6711c9b9ee662bae721521cfbaee423baefb2e13428e7c9149f2744deb054bbb4c410a2ae3e2b9f6fd53514ca841cb9f878c9d93c81d363c23f5019b458313c694bab65878d4538aead861e3424208a62ec9e923bed569a61e34c3c7ceb06356a955a75e1ec352e3784e61e74007dbaa3b00640e06a7b3d71ec75a374f60794d26f3d74f4cd1eb3f1ea79a5d75e10035302604e5b83e3dd63f00cd88d06f593833ae33a0e072fe67ed5eb2d5203e4090040efcef3ae100252e2584fbc602d903c43a7ee87e05b79a1d3c0a064067a0096b0e9f68d6f10e9f50e9f51ad9505a52de922bfcaf73c731a1cc69a82dccb7aaa0b221d3d282c1d01af809672de92f73d731a49c352a46021d3c21d3e3c3a6420e34425284fdde5e85c1798d7fae8a4c299aba8e2da4c3cb6a3620e5b43f99c2fcc07c0f8fff422845b9aa3572528462f321f43efc31048685a09dee7c01cf498529f0005418c2981420200889a1b921b901b948e412030b881185118508e4382511855b3e182018e413884185018558d0e3b9212d7c005470510201531cfc61f9388000938827109c4100a471038901aa080c022e220e2038a0712145bf71c5660014836d000642028402c6684468406845684251405c64b9825cc25cc15c61da021a1433a067411a111a10249a02c35c62b9886740674833a21e1b7323d26669e10d82c01d083ca2ba24fc49ea4cc93d28fd8170bc0bca7bd2f9079291817502e978af4578de28b5f4c682c4e814e7f34f8a974d04b410d04e47418682d83a0d3cdbc3cfce3a38ecf92bfcf87ae1f5e145352c2984e5dad5d9031dc7d2c0e3ccf8ff0c7cc784fc38f27e9d0623f2b27baea785028795ec6a3677abfcda9f148a7e27b4e46746c2040f288e70d1352a5312a83c3d1e2a5843847ca5430f68a30ced32b9c4c32d1ae2433e74a8511ad64ac5f334d8c640abd29ac4d0ca18f04bfc51ad6a09c526d611ad645fc504c526d691ad7635ae91ad691ad7cf4d6226eb91ad7af1061a971cc276237)) (d 15 (d 109 xed (d 112 (zac 0x7a6405735bfe9597342a611cbf057d8065a20afaae22c45d30117909ee87361d03a3101d3b2764550aadb4057c953be81cda744e93caa869cd0f0d813bde616fff5a3306c04f3081f7f3fab96e33f927e22d88a9f8eac4229e868f83a80ea30eaf4459116427abade93faa9e81a3e8ea23a93c4f50f51a1b1cc277a3cfcefcda9f0b8f44eb8b253f329f5343c51f08ba91d76be2208879af6b989e573b4fed3b4013e9fc3e8dafc89227e2f1de59b99061bdddd02da9f1007c29e378af00e00232ea044751e11c41c8789e1487485240b21660ba5524e80c2144e14893c17800e002635c45381104108e0b812a6bc4ac2e25c4040b1a7a55457d38a602c422c3e2114712c71c7d38f07be14cfc4d07c498c0cb7e9fb20feab1f970f1c21c2666dfc6ee3ece1eb84b85a28d36d86db82dc2e6dbc3cd6f3df0a63f1341f1263032c32c184325c64c7e5c3c708709998f1b5c7cf8c9c3d70970b6dbd6db42b2be20b60f9d3037d398e11f131f88f0c7be3f946fa3c927843d7133de7a3d1c844a95b6e562a6f28ea775ee47bef57a85482a644ab96786783cca0c3eafd7dc186c13b81c9e6706986966253808ae575cb07a22253904a643238fe3650eda4f65c4f6413d91aeb9cc3b67ebf5fef2b58a0c2222b8d5ce30ed94f65d4f6453d93f8838d0f1281389c56f5cf80fb9fbb4be26f719da6b262ce352f055751ef352fa19f2557d7be6557552f4644c8193f8a303c08171a458551f01cff8b13e9e589e4809e56380759c58980788268a6195c01c530c89849614fb5c8610bb5d8b13dbc610461032818d75cd89acc8b91840ed75787b0d4c8ea13ea4dfecdfc187c2dcd37e0de80733a8bcfc94e537e4eced51e551e0c806450b8cdfc05ccf0a47aa3d4dc5a41373f8b4fba48f4c0e0b8e02a6d246018e6693679924861e260937013b05cb69c32a130111024d733923ef177e98b09e3a84d09350937f8614d0d8d613c1c830eee8f2d4444e0d878361b444ea226097f0095b1cb5b2248856ecc6228c856e815b421b9228d264ead93d9c761d9b229add3cb3f4c8f675d9767f0d31a9d1cc27a60a85964723504242242c9825059ef103140e2d239fe0bcf059aa72d45df4520e2a3cbd987eb0f41e870da3391d5adb13bc567ac53d0a7a4fce2b490b48a191802796745e019e7722efb3d5ddb2082798e9879bf945020dc0e2fe47e4542b2527a7bf1ee1ee706ca79fcf5ee9dcae9ff0a797bf5ee5eefe148343a3304eecb77995f098ccb8b80ee418d043aae2f661ec2e2f4b8bd61e22e2e62a389168b8bc2e205c46b8bcc8b7f162ae21ce458ae2f0b8bd2e225c4fe1cb34363d04e2367e7a367a22cf8062ec6fcd9f1ea21dcf5c788773a077342346658980bd30af04809222cf819eb433d79d16ff2adb92367be7ae8c2bd12224fe1e734363e04ee2e859ec89e32cd32e17c82d81c7e6a3fc713639313d6778d80d8333b920399978203d78e2cfd82e19deb60b60fe18835303184e37) (zac 0x2b5b22b8518748411e66ff94390dff4e3e1ce276ba9840879da890991203cc99ff56a71224e25c4697cc3bba3c9d3785a1f0a7ae381d7fe3c67933dffd3e443bfacc264ca78e0700ef7b0c3d4cd8e3cc3dffa21f6653453e713888f847d71d08f86183ccd1174ca22cf231665eaca3a61126fb99ee247c67a3bc9c9eef91f1c23e284123e38e07dc0c37030dcb32f5682cb37784976125d89c7acddde47c7089f81f7830de0c379c9cb87a090f924138b78fdf27d30bdebf3e6e79df5fc5f4f6afe198ef4fee1082150f3debbdb0b9ef7bd7f3de2baefbef10a214e17857048090f0c813b96b279e9d0c8cfc21ce07cd4a38644f410c607c903c4084607c110ba6eb4ac6e2b182b18e21796eb607b06b2600f5be07d647c5bacab1baac62ac64f07b50e61a1d208271aa4420229863e00151c0a2020229806a140d182021868ea01182388553028c1e19009612d9c5311181388226424c80996432219a573a874dc4799be3ea1d63f079e3e24ed753210fc91a4611b148da66c601b1fad4e949d2e0e2243c2604fdc60e9bc2c21f053cf99f4703affc7867c7fa7c843bfacc264c53c703803bdec187a994cf4c71e30f7fe843d4cf3329a14f9c4e211f047d71d047c16624463984e64b1f6df4a5dd5fa99f264cfa2976cc9b184ce7cee4dc3cda3686df4dbc6df7b96af8cdbff3e1abca27ba70fb6adafc5d93f785843e14f3eefa1c075efc7e746fd1f30cbf4cc4f2653c380e27610fb3caef4c38f21f7bf443d5de3333d14f8e238a98a65c3a8e828e48886d09ccac7db7d297757e533e264c7d14bb6746df413f30ee4dc3ca41481b7d36f1b7d772d5f19b7fe3e1abc512ee9c3ea4548cf6d0c7239545b23f0789cd8cf53d1f427c2140b0f2051230e09c27c8de16304cbfe17adf2e93cfef780f6f35287d80ef3bafeae01dc6ebf92ebf199f63a79faede608d3fc8defc293a05274732ff9469ff0abf34cbfefdd7f24cbfe234fea37bf4a4e8949d15eb70bd6eb161c1d638af5b21179a212b0271eb34c079f9e919e7ac517d33690826790830f5f3d68caa524a792340e23f326dee6a09e11083e6ff4c759a8701ee274cdf9d5f2a1c8a18f5712a0e937fdbbee36f06de06dee9b7be736f77d4398f71f12977dd6de2dbc9e6dec1b7b81cb343a4084e603af25e2134941e409ff4c43429f839ea7189c681a19d65cf325c766fbf48e7a89d19a7103367b3619b829c6e39a704e9f9f49e79f5ccfa77698408fcbc2753b1f7f4d5348927f0a81c45e2f))) (zac 0x1b9e4245eb26faedf3e2720b3e74a977c267ce9e64127ce6ed7edafcda0da2f109245ae21068f7fce5cdde9dafeda2369bb46e18924343404fdd6fb18a3062e249c7906159a23e54834048a20d710fe2788b62da9db1f061eacc513e2adab666b7c12725342b04e71e2683071e84fe14ce4c87c252ee64c30953e6e1e2e1fbc4fc587c35c8e1e5c43c41c5838e4167042c2984f8df861f0b7437a01d137e7e3760d9544686aa8f1000801951ca7ed27ec9394fc9ca4f2f2ea8f5002ac095cde2c3ee07))))))) (d 24 (d 5 (zac 0xd62eae24c82a1e3fb285830d7008fc810fe8394bfb616406f2396b3a160595cb1a14b1e57c81ccea58ad158fe851368f8e1dcab04d9c73e1da777b31ce0f96769860cdf964c6093b062f9f2929a64d3c9d102875dcec027947782ed2ee9d862670f1ca94c0c06b3298a05267140a020aef629a190d3e2074124d7b1f5ae0661f6301f2358fa866c627631358ab191e0c7eceace4b056a0d64d68b04b00b08f833f5aa35a0b49298168271e2aa64d819c78520c9537650c98d48416944bfd7c7c854a4b14fc4d0d27fdadc645098805a39461465c9f1d412ecf82a1990280c94ce201384f86a1191040664a13221161ff78f676c19a1f27d8f2f61b073617f8e0e3f9830d6ded2f83ab05ec510fc196b20939a95120276254387f27bf8a798d06c9e87f070fc7b44f37a67619a1e6f5c3f1a00d029b468da37e341c33ab9fd9c3f5a02d0278d06068381a934323484f4dc803410404d905c502d8158a01b0ac20e040708001036486c5449f2610231426280c54e3806288274ef1a8a03f521817a8169e40b450e57d1c50257e1e82afcba90959a14195f5563561564f3d255f4264de54f329611047fa0f2164bcd763439286f21c1d91613fa882f29ccf0a1b4cfb9589f120333fc59d27e4f5334f362f9d39b37c29ebb97787f8d8be34eac7f7741e83e84b1c9b5e33133e4f63cbb03783b605d6b70716b6c106359d6ac1b09783d60cc1ad6824e4a544a09ce852a23) (zac 0xbb5abb68b373b8a87893d1aa10d370fc5e8e70508410625421a8b622a16331820a1089004817d860604300b0c3bcbee7116d62842a4042a29c09f981465c3c4c4b18adfd119f59e7c9327ff84467074bd44675e49369227f5c223382232088cdee087ac9bd65c167ff913b74d119e11430142e09758fbd65c3d4486c7a09c93239aa239d04ffc8353b354b20a62a466f2f52e131cacb97538870c40c45ae131e9d575cae2647337262e9d4621d3113113f5d45cc1c7ff5c98f16078f19f8ffa78e6d1933f05dd1975ca7c481229e0bbe368da9eac7a3fe6f9329f922489e7a4e857bfdd058f3ff9e1b0408fba809eac8e7e175606f3a8697f242501280133ef060267d46d2363c091e17869a365e77fe4a4a1250a671339702526683d448707409c459ffcea4b80ddc7b26e00d71e16d8f2c3cd835e5c1af406bac9bc64de7d9af04d1026884c1e61af1307ab136cd6ce6d167465879117c9b35e89a244d124c1c260ebc4dc48708c09c79ffe7c370206827d5f79b237623641bcf23fd7c9829805305c1cb83970730267bcd11b8bcf67f265e4c94c12984f0264e0c841668646c09e399ff548952087011d380a2145052084151870dc600853d0bbc82a980126814ca3a711a414743fa010e024855bdffbd0480582192c1c22c1c1509d9ff015d0999c808325623a9c026504c90a050040ae88be45cede2bc2ca6c4c3e09dd29bc39858a7fe7577c3ec794628b43dda55e9fdacfb6abcecf1ee0f70ecc9b3a7664a2354630a237d1514d88229a3af4d9d9f3dc9ee4ec876519d886e3dc5ffe72e391e3c6e2c10fd658a7c9eef89eef3b39f03e00ecd3e383b3494a9b8c252be7c76cbd1e297126767be17c2ec1d8bc310486c6b09ef496ffdc16f90582dc4f221029e82dcc567155db9d9827606619781780be18f20b28f42844b77979439008605809c51b3d1e4af079ee61aa8eb331c7e1a95f5470902444919e8cfac0f680a3d474912467a0848bbf87e4f7e29cc8aec9d0fc1c3e1ac4adec7df3fecd38f5c3e22822888ae8fce8fcefc8af0cd5cfd9c3ea28a29fc31068606009c70fe4f7f14f322bd93d0fe0e1f86b895bf4cec3343cdeb87e3401a0222bd1f9e8fcf7e457c33ab9fd9c3f5a02d03388ae835268646909dc3f92a6c53c7e4f43f8387e0a5f2e1fd33b0cd0f37ae1f8d00681471f438fdf9fc6708e1fad025c3526a505609e9891438051a8c43001120481740a9f9c9fd3800efd3df904081023103c12053f277ef102440884bb9e0a40ee5138c20c009a17a1828a9fa49fc0ee0f1f3e3d03b80ee30efc5e853f278ff0ee43b884bb9e22a90a251a0d4d4505020816b7e0950f122e57557441107d0300b9583cccae574bac2e423ceae5638c1c65c316197c71bbe181197e2e56b8c438d9e33786a4d0b8be13b39d3a6a1c023f69859969d1b053aad3120928c864733aaa3d9e1a68861c351249f99c99d8921f9254645278734719ffa10781376cd72a4d591eff104c904d904ee6bc2f3cb8ecf93ac78e81d0ef3ebca904e104eb3473df9359af2358f5d0ba27904e861cd0e8e2139c2b0094b89497fcfc15f3040384b20a4594885706635c45a0b40a5f963f084110225c8b4b57869cd4a89413a27af0a316e494054e14c0d0bc116d22da6f11936f22a2217562a486fe8ca8cd11110e7d5cbd890ffa214490af0bf873470fff4998b01e633f1ffb4f19e11ca7a03033f02ee479c9b329f018031977a36b3d27a8f47fe37c8d894fa0c4193e7a8bd6bbcff9f0f26c341004c4e47e43bc1e45b73c108d5b720449921bcd900bf907f82b82668d2f33ff22b872494b0ae13c9274ffbe10fadc0314d19467c021e192087acd2d2cc9822593d33e350d1e58521e59d9f374df964b5069c90d0b2138a7e777dde038fce8df85df2ef4d383e4c9a060cfdecb94f050145e7a9e599264c9866598a6adf9b29f0a42939354d0bd67ba710872730b0fff25cf7f1f02f9dcc50661b25bb5cd6e68e48fa83f0200100107d107cc3c4b9e21e7f07435887cee68b7641fa101080a0e107474190d963c95cffe141b0388e53a80a50b9e450487b000f42821c4416e8c8d23941314057e226f2cce311c643ca07953e51d38899de5a9e521159a991b427a3e14ff68fe4afe3f98dfd9f551fa19fa2dfd197a3e214766c7aa3f02004299fd19fea318e83d4a7f051f947e841087f182bf5bed1f257c1f3c661d5478163fcb5aeb20ea57ea8f028050d7330e8c3e706b6d7d47a14429abaab2142b78a28fc95f87e631ec7aa8f82e23fe8f90723e43c01a15bd51f1102210b7a30f461e7e2df03a3d47d4428867b642c55f4c46da3ea107c7c38ba8f37951f25709da2ca5712bd3805295e362ea3cfdf57c8331811b1f180320d2d47bf8c88dc2dd4f1de33eb00d9fc278cea7d4e647d394e9b0538a1f61f4ebd558bcc489ea7dfc9558d3fea6d448c25d3e70ac0252f591c9a170c49f87e8227c2b230540cab23b23b2468638eab23123848eab092c229c0ce2938827029c2f889fa271c2b235c0027069c1fce2a1ca34383b84e20b1ac3c409fc909747858ef3ef4dac6b23137a608c62c6b58d77796c6c5e9b3ac6d58d416635262684e28b39023018fcd0d1d7893df6a30486fc210f4d45dcd2090a31becea2944978a34100352c2484ec4e950a5f)) (d 21 (zac 0x12646a6049b1ea897886302cf5c3d707ae4328f598ba7e864c5dae2ea7432a2ecbb90510d4988e138f45053329762683ea7d4145f8e1e751517ce1fd3e714a1de052ef50be3e3a828be9c3d6a16a19cf9d0a0d7a51207) (d 84 (zac 0x11ddc4991b5e4145c179b3feb08cd3a803e093822097821b9805f417de82a0a0a130048f400a1288ca34e512ec743f404381285193c7ac06fe9ec64044840621c4445c0083168338a871507131f42bb830587e7d07e01d6e7d0a0b2bc4566a4c5509f9879bffdde81cf3a3bf4faecac419f17465a829e19032305dd0d21a2c813b320065bd1dfb029e991361067e9d434e686c5d09d7ffa4cd580f30cfc7fe9f5d9588cfc05dc861e8a7c2e05c62ef46c8d94f575e8ffc67a0a7d2e25c9f3d430e68645b09dd13c43fa7b8a01f86204a8981882fad46951a2a2ce4902da4e203f7259804f8be6e496207f60144146a505509c789fd85675e4c2a7128da5e6c69b0c4e0862a09822789e5d8bb9ebcd92258a82a7a9ecd3f848c5dcb11e2bb7ed44c7a547893c08fab5b716ee4d6fc5bba2db4b7e3e0b7d881dc40e4b109622f05bd951f0b78f67339ce45bca1f7df86cc16fb103d2c4be2cb14370e6121d20827d766e5ebc9e61ea21ef9e05f959a6f1d9793417e3b2fb4da417e105f9707df0cd10715d05741e82fd5c1ed10f36aecd774720beae0fa883cae92ba3f0e5929c1fc2753a0b7bdf029cfe69f14c632d966164787838eb1f9e1f433938e9f943fcce3ae1f5e14535282484e5a0e6cf0036a064c9d1380ea3280e90472f1f0fb9edcbcae0c025281b84e1b) (d 119 (jU 10658449 0x341d7be029de64f854bbe4cc270f038e5c3c787b9c77fe55f19c72e1f5f) (zac 0x24e2ba8edef2f41e1e6d0e7dc7e1dd05f8f0b0176c26d826ae132a97cd4be1b203645c2681749e6a05d1e4e5f17e373c709954be9b216c916c86f0d59a991b027c82e0bb5d1cc73ffb2f420a38547c68180f1cc7c64f111c8f8c02c390a6f448d85802c0c587a43921dbdce9e358f90d032246d2c0960fe1c934343484f4003afe9f580e1d11847800c98004ca32861804e10294f8a08b8e7005c2f15e186352e2304e6d8f3c343727b04c25881e082290298128c1124102048632b0911a7d496c38b6016c0e4472fa8fdb63ef0456938bea2b61d5b02b60fe1ab34363984ec7bf0eb7039ade861b9bf726cebe2315b89d23e0c030d1e671b7a64cf17c591648ffa1233947d18461fc52dff205ab097ca29e297ae078f4c3c19b20a49a28599228a0602974e9a951ebaae94eae8af4bdf4e9478e88a2bc51ddf607aaa51e5420030326cc0c603491e04d8cbc04d891e103005e5440ab617b0098026003620d8510a2a8d30f4409ec226093012600aa02aac6cdbfa3829f2b46af977aedf878f67db3fdb7cd9febe09f6b377863a979d93a7ca8543eef7b56bbdf27c57a7daa7ea9549771778c8f863d9e15ee1509d39ca90736211acf41cdc51ff2f88f1e159e4f57cf4621c9fcf021cba3406413d043737d1dbe7341cd02047e41cdc2fe385fc6d9023ef4a8da0cd1a3b7ee68b9a220478408fbc41648849c09cc5bf5e313d364bf5dc07c3ab8f8ab8f0afa75f93cef9077933a0975f907783eb91d02cefaade93be2f300230021a46a071dade9f6c8dbf82be017dfadeabe2fb002b002bf823f82bc3da48809809d9dbf0f15f9b2ffe402f932e3cb95e7907aabf4668df8d196d5f8346fa94e42c8bfd89370c7ccd7799aeefd89f47c466bb4c41cb997fc722fa65ff5fec53863e3335d866bbbc41848749209cc8f2bf7e2e7f020be6a7d8baf9da9d90bb4df5ebcfaf11c11cb37cd3fb5e12a295de9305b630cdf5ebd471690a1b78b5af8b70cf9fcd27aec3e0dc7ab3ae0b1a76fa74f31fa70d332f10f2713e1581581fd227b0f359f1ad3a7bf2e3f1a73f0f513f1591592d38b4f1a1d05a49100f013991e1bf6abd8a9c94d9bcf9a6c62683014835066e372e0bbdd7b66920a41dbadd9b7e0831217120277391b5166c81a83e3c40c0ef1e7be3db5f91a54d09fc254a5940c1fcb3a0e693a47a40e9034736ba2c9f8bc44736a47ae16625343104ec5fb2fdb8d0456fd20707a00720c8129fbbfb47ed199fb4fd4fd3193fb9f7ea3c657eebc2406a584d09c79e7eb0ce8e91ec77e01ce7e457eee8d6e8c8edce25bd1d2fa53af2a75e1e301e314e97ec3e969b89a6fa87d3f4336cc713a5f4a75e9e30a1f443c1bc3d8686c7e09f7858614a65974de06aff433b627c18333f843c9144914e1008029a29992ba3e196d03e7f2253a412091e11f1c8e858d5ccac0afbe05dd42dd8802580e0d404b002b3e03e638bcc7094e81e7c02b2989dd4000868010d077504eea06ca640434110d147df18e160d94c2eea0404348086f8ffa7856d6e790b471705dee0153e091f06fb05e801aa969239dcab72903c0e4a162bcb91a5e964f4bf92fe4771d98aead9c8e49794ade79747eec3bb53b89dd20d51a1c1bc27d4e6dff3b66265d622aaeda2824476e6d66c85840c484c94dd39ba84e8b48b4a1121146cfdd410463c92cc9cdff84516957de3e1ff4b11589ac44521c3604a03c54afe583f9b8f0c9ee4452311188ce64227f0789ed3868e7b03da9604b00b120f49a1b19027d3411a75ba129f00c995e9551f38979c52701a14cd9f9c5353e90bdd5aead3443db06e82f4af259afa5b38a3d4c6a65da24d4a0c5121c1b4271967d90d8277e07900183e02a1c9fc0fea46aba8a915e566db413d04f12bc4aede5ab2119f38536d9f2ce5a71634737491d8800f9c0e10614ca35195462168d94138c10548b091624585056088c69401d4928414a2c822c08b508884421773fde3390400f2f75c994f81c3d994f6df20088f59173d45ce96e0001653e931381e672487a7bae9eeb91e66fd447454f400707a21c1c8f335243e7d1428aae1c934383e84e2075f82b5162200e034e060a04804d885b104815a1325a825a84b506130ce0403a004001d0857a2fcc55861315a8f03aa30e6e39a2f59165390978a406136140c84f358c7640f22f0819218230a1a4193024212009aaa1760d2014814aaa3103a96960aa152114929094b902897979705e67ffac6cfe819dbb9b5a067417d70a718183c33e5a5a9ab7a3f9da0f7429e626279970b2921712c27e9d3fd3db004292308e78986ca328630c4087348fc66593e798c549fd650c31a9410827149ea094760a00958d664007e20301012a2c34b61a2574000955f4c561a1b0d3be986cc88ac6804a73e98ac35eac6517b27149ea094760a0095900fc4060202522cc8ec34b61a257400094acc84fa62b0d0d869df4ccac6804a73e98ac35eac6517b27a49e6f62019e79e406e620231f525f))))))) h (by decide +kernel)
theorem uCkz {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44:ℤ}
 (r0:weQ x9 x26 x11)
 (r1:weu x26 x12)
 (r2:wdV x26 x12)
 (r3:0<=x29)
 (r4:wpb x29 x26 x40)
 (r5:wk6 x29 x26 x40)
 (r6:wdf x32 x12)
 (r7:wuj x32 x40 x26)
 (r8:wqZ x32 x12 x40 x26)
 (r9:0<=x33)
 (r10:wiO x33 x40 x12 x9)
 (r11:bZx x33 x40 x12 x9)
 (r12:weu x33 x20)
 (r13:wzr x34 x26)
 (r14:ze5 x34 x26 x9 x23)
 (r15:wyq x34 x26 x9 x23)
 (r16:zkP x35 x9)
 (r17:wdH x35 x34)
 (r18:wye x35 x9 x34)
 (r19:0<=x36+x44+x3)
 (r20:0<=x36+x22+x4)
 (r21:woR x36 x44 x3 x22 x4)
 (r22:wqA x21 x27)
 (r23:wpJ x22 x28)
 (r24:wqA x22 x28)
 (r25:we7 x9 x13)
 (r26:web x9 x13)
 (r27:weQ x22 x44 x14)
 (r28:wwQ x6 x5 x15)
 (r29:we7 x6 x16)
 (r30:web x6 x16)
 (r31:weQ x21 x43 x17)
 (r32:whw x21 x43 x17)
 (r33:we7 x7 x18)
 (r34:web x7 x18)
 (r35:0<=(-1)*x30+x22+x4)
 (r36:0<=x31+x30)
 (r37:qUV x3 x4 x19)
 (r38:xcN x26 x9 x11)
 (r39:0<=x9)
 (r40:0<=1+x23)
 (r41:wnY x9 x23 x37 x42)
 (r42:wik x9 x23 x37 x42)
 (r43:weQ x40 x37 x21)
 (r44:wed x40 x37 x21)
 (r45:0<=x26)
 (r46:wdV x26 x40)
 (r47:wwq x12 x24)
 (r48:wyB x25 x29)
 (r49:0<=x42)
 (r50:wgY x42)
 (r51:0<=x0)
 (r52:0<=1+(-1)*x0)
 (r53:0<=x44)
 (r54:who x37 x10 x0)
 (r55:wiS x37 x10 x0)
 (r56:weQ x2 x10 x22)
 (r57:wed x2 x10 x22)
 (r58:zkw x40 x26 x12 x9 x3)
 (r59:whw x32 x9 x3)
 (r60:whN x37 x21 x9 x3 x20 x2)
 (r61:wdf x38 x35)
 (r62:wiF x38 x4)
 (r63:wkO x39 x36)
 (r64:0<=x21)
 (r65:0<=x22)
 (r66:wdf x42 x27)
 (r67:wdH x0 x28)
 (r68:wdf x0 x28)
 (r69:0<=3+x4+x24)
 (r70:0<=x38+4*x3)
 (r71:zeS x21 x26 x9 x2)
 (r72:0<=x43)
 (r73:wnn x6 x24 x9 x3)
 (r74:wqo x6 x24 x9 x3)
 (r75:wlJ x7 x37 x21 x25 x9 x3)
 (r76:wmP x7 x37 x21 x25 x9 x3)
 (r77:wki x5 x37 x21 x4 x9 x3)
 (r78:wk9 x5 x37 x21 x4 x9 x3)
 (r79:wj1 x8 x37 x21 x43 x9 x3)
 (r80:zbh x8 x37 x21 x43 x9 x3)
 (r81:wjW x6 x7)
 (r82:wjW x7 x6)
 (r83:wh8 x6 x7)
 (r84:wfS x5 x8 x7)
 (r85:wfS x8 x5 x7)
 (r86:wfS x7 x5 x8)
 (r87:wh8 x22 x44)
 (r88:wdf x10 x1)
 (r89:0<=x1+x10)
 (r90:wed x22 x44 x14)
 (r91:zhS x6 x5 x15 x41)
 (r92:zru x6 x16 x7 x41 x8 x21 x43 x17)
 (r93:Fsu x7 x18 x6 x41 x8 x21 x43 x17)
 (r94:xpU x24 x25 x39 x10 x37 x1 x3 x41)
 (r95:0<=49+12*x24+(-4)*x25+(-10)*x39+4*x10+2*x13+4*x1+(-2)*x3+x4+2*x41)
 (r96:Vc2 x24 x25 x39 x10 x37 x13 x1 x3 x41)
 (r97:0<=18+5*x24+(-2)*x25+(-4)*x39+x37+2*x13+2*x1+2*x41)
 (r98:0<=20+5*x24+(-3)*x25+(-6)*x39+3*x37+8*x13+6*x1+(-4)*x3+4*x41)
 (r99:0<=70+21*x24+(-8)*x25+(-22)*x39+5*x37+16*x13+10*x1+(-12)*x3+13*x41)
 (r100:znE x1 x10 x21 x44 x22 x43)
 (r101:zsc x21 x44 x1 x10 x22 x43)
 (r102:(0<=(-1)*x44+(-1)*x3+x22+x4\/0<=x39+(-1)*x31))
 (r103:0<=(-1)*x3+x4+64*x19)
 (r104:0<=-54+(-15)*x24+5*x25+21*x39+(-7)*x10+(-3)*x37+(-14)*x13+(-13)*x1+8*x3+(-8)*x41)
 (r105:bZV x13)
 (r106:zhZ x6 x16)
 (r107:zeo x22 x14)
 (r108:woo x16 x18)
 (r109:jMj x9 x13 x37)
 (r110:bZV x10)
 (r111:bZa x20)
 (r112:(0<=-1+(-1)*x16+x21+x10+(-1)*x9+(-1)*x3+(-1)*x2\/0<=x16+(-1)*x21+(-1)*x10+x9+x3+x2))
 (r113:bZV x18)
 (r114:wj2 x15)
 (r115:bZa x19)
 (r116:zdd x26 x12)
 (r117:zvb x5 x15 x40)
 (r118:(0<=-64+(-1)*x16\/0<=63+x16))
 (r119:wwj x24)
 (r120:wj2 x12)
 (r121:(0<=-3+(-1)*x12+(-1)*x4+(-1)*x24\/0<=2+x12+x4+x24))
 (r122:bZa x17)
 (r123:wn7 x9 x13)
 (r124:bZa x32)
 (r125:bZV x11)
 : False := by
 have r:present (jYN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44) VZ6:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨r15,r16⟩,⟨r17,r18⟩⟩,⟨⟨r19,r20⟩,⟨r21,r22⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,r30⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r31,r32⟩,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩,⟨⟨⟨r39,r40⟩,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨⟨r47,r48⟩,⟨r49,r50⟩⟩,⟨⟨r51,r52⟩,⟨r53,r54⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,r58⟩⟩,⟨⟨r59,r60⟩,⟨r61,r62⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r63,⟨r64,r65⟩⟩,⟨⟨r66,r67⟩,⟨r68,r69⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩⟩,⟨⟨⟨⟨r78,r79⟩,⟨r80,r81⟩⟩,⟨⟨r82,r83⟩,⟨r84,r85⟩⟩⟩,⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r94,r95⟩,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,r101⟩⟩⟩,⟨⟨⟨r102,r103⟩,⟨r104,r105⟩⟩,⟨⟨r106,r107⟩,⟨r108,r109⟩⟩⟩⟩,⟨⟨⟨⟨r110,r111⟩,⟨r112,r113⟩⟩,⟨⟨r114,r115⟩,⟨r116,r117⟩⟩⟩,⟨⟨⟨r118,r119⟩,⟨r120,r121⟩⟩,⟨⟨r122,r123⟩,⟨r124,r125⟩⟩⟩⟩⟩⟩⟩
 exact (VYL 63 uCo7 (VYL 81 uCo8 uCo9)) (load r)
private def qjL:=tree85 d (rL8 [FiZ,JA0Gz,JA1Gz,JA2Gz,JA3Gz,FHW,JA5Gz,JA6Gz,JA7Gz,JA8Gz,JA9Gz,JBAGz] FiZ).get (rL8 [((fun t=>jU (t%268435456) (t >>> 28))),(uNo),(s 4 12 17),(s 4 12 18),(uHG),(uWU),(uOG),(uan),(uR),(uPK),(uGo),(uOr),(uA4),(uXx),(uJz),(uNW),(s 3 13 28),(uB),(uE),(uMR),(uPU),(uBX),(uWW),(uH2),(uJ5),(uOg),(uTQ),(s 3 10 29),(uWp),(uRc),(uXD),(uKF),(s 3 11 27),(uCk),(s 3 12 30),(uGR),(s 3 12 28),(uQy),(uXf),(s 3 11 29),(uBq),(uIK),(uWY),(uH1),(uPc),(uLJ),(s 3 10 28),(uJF),(uFv),(uRG),(uCI),(uWz),(uCs),(uO2)] ((fun t=>jU (t%268435456) (t >>> 28)))).get ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem uCk0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40:ℤ}
 (r0:weQ x9 x24 x11)
 (r1:whw x9 x24 x11)
 (r2:weu x24 x12)
 (r3:wdV x24 x12)
 (r4:0<=x27)
 (r5:wpb x27 x24 x36)
 (r6:wk6 x27 x24 x36)
 (r7:wqZ x28 x12 x36 x24)
 (r8:wiO x29 x36 x12 x9)
 (r9:bZx x29 x36 x12 x9)
 (r10:weu x29 x18)
 (r11:wdV x29 x18)
 (r12:wzr x30 x24)
 (r13:ze5 x30 x24 x9 x21)
 (r14:wyq x30 x24 x9 x21)
 (r15:wye x31 x9 x30)
 (r16:woR x32 x40 x3 x20 x4)
 (r17:wqA x20 x25)
 (r18:wdf x26 x20)
 (r19:wfS x26 x19 x20)
 (r20:we7 x9 x13)
 (r21:web x9 x13)
 (r22:wwQ x6 x5 x14)
 (r23:we7 x6 x15)
 (r24:web x6 x15)
 (r25:whw x19 x39 x16)
 (r26:qUV x3 x4 x17)
 (r27:0<=x9)
 (r28:0<=1+x21)
 (r29:wnY x9 x21 x33 x38)
 (r30:wik x9 x21 x33 x38)
 (r31:weQ x36 x33 x19)
 (r32:wed x36 x33 x19)
 (r33:0<=x24)
 (r34:wdV x24 x36)
 (r35:wwq x12 x22)
 (r36:wyB x23 x27)
 (r37:0<=x38)
 (r38:wgY x38)
 (r39:0<=x0)
 (r40:0<=1+(-1)*x0)
 (r41:0<=x40)
 (r42:who x33 x10 x0)
 (r43:wiS x33 x10 x0)
 (r44:wed x2 x10 x20)
 (r45:zkw x36 x24 x12 x9 x3)
 (r46:whw x28 x9 x3)
 (r47:whN x33 x19 x9 x3 x18 x2)
 (r48:wdf x34 x31)
 (r49:wiF x34 x4)
 (r50:wkO x35 x32)
 (r51:0<=x19)
 (r52:0<=x20)
 (r53:wdf x0 x25)
 (r54:0<=3+x4+x22)
 (r55:zeS x19 x24 x9 x2)
 (r56:0<=x39)
 (r57:wnn x6 x22 x9 x3)
 (r58:wqo x6 x22 x9 x3)
 (r59:wlJ x7 x33 x19 x23 x9 x3)
 (r60:wmP x7 x33 x19 x23 x9 x3)
 (r61:wj1 x8 x33 x19 x39 x9 x3)
 (r62:wjW x6 x7)
 (r63:wdf x10 x1)
 (r64:0<=x1+x10)
 (r65:zlb x10 x26 x1)
 (r66:Fe3 x22 x23 x35 x10 x33 x13 x1)
 (r67:zhS x6 x5 x14 x37)
 (r68:zru x6 x15 x7 x37 x8 x19 x39 x16)
 (r69:xpU x22 x23 x35 x10 x33 x1 x3 x37)
 (r70:FVq x22 x23 x35 x10 x33 x13 x1 x3 x37)
 (r71:0<=14+5*x22+(-2)*x23+(-4)*x35+x33+2*x13+2*x1+2*x37)
 (r72:VfC x22 x23 x35 x33 x13 x1 x3 x37)
 (r73:0<=57+21*x22+(-8)*x23+(-22)*x35+5*x33+16*x13+10*x1+(-12)*x3+13*x37)
 (r74:0<=(-1)*x3+x4+64*x17)
 (r75:0<=-54+(-15)*x22+5*x23+21*x35+(-7)*x10+(-3)*x33+(-14)*x13+(-13)*x1+8*x3+(-8)*x37)
 (r76:wmN x18)
 (r77:zvb x19 x39 x16)
 (r78:FlC x15)
 (r79:bZa x17)
 (r80:(0<=-1+x9+(-1)*x24+x11+(-1)*x33+(-1)*x38+(-1)*x10+(-1)*x1\/0<=(-1)*x9+x24+(-1)*x11+x33+x38+x10+x1))
 (r81:wn7 x9 x13)
 (r82:bZa x12)
 (r83:bZa x9)
 (r84:wwj x22)
 (r85:bZa x16)
 (r86:bZV x13)
 (r87:bZV x33)
 (r88:(0<=(-1)*x33+(-1)*x20+(-1)*x36+x24+x12\/0<=-1+x33+x20+x36+(-1)*x24+(-1)*x12))
 (r89:bZa x1)
 (r90:bZa x13)
 (r91:wgM x12)
 (r92:wgM x19)
 : False := by
 exact Gap74.uci (jYO x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40)
  (efAf (l (q (a (a (v 9) jVp) wf1))) (l (q (zHO~jVf~wgh))) xQx (l (q (jVp~wgF))) zfE (l (q (jVX~woK~wgG))) (l (o zrk (q (jVm~wpd~whF)))) (l (o (q (jVu~jVN)) jVtb)) (l (q (a (jVd~whF~jVI) (v 9)))) (l (o zsT (q (jVw~wgG~jVN~jVC)))) (l (q (qzK~wjS))) (l (q (jVw~wkZ))) (l jVtc) (l (q (Xeg~woK~jVC~jVW))) (l (o (q (FWf~zTK)) (q (a (a (Xjo~wpd) (v 9)) jVx)))) (l (o (q (a jTM (v 9))) jVjP)) (l (o (q (jV5~wkY~jVP)) (q (jV5~jVl~jVY)))) (l (o xF2 zf5)) (l (q (jVs~jVS))) (l (o (q (jVV~jVi)) (q VTo))) jPl xT6 (l jVjF) (l (q (a (v 6) wiq))) (l (q (qd9~whX))) (l jVs4) (l jVs5) zpv VGB (l jVs6) (l jVs7) VXI VY6 wyf (l jVjG) (l (q (a (a (k 2) wgT) jVO))) (l (q (qOq~jVX))) qg9 (l (q Xlp)) wmc ws5 qTK (l jVjH) (l jVjI) jX4 (l (o (q (VHC~jVN)) (q (jXC~jVp~jVC~whD)))) (l (q (a (a zUP (v 9)) wj3))) (l (q (a jVs8 (v 2)))) (l (q jco)) (l (q (qoN~wtN))) (l jVjQ) wss ww3 xGf (l jVjR) (l Vkl) qyN Fwj Vh6 (l jVs9) (l jVtA) (l jVtB) qVQ qDv qgC (l jVtR) (l (q (zG4~jcC~zEm~zHS~zNB~qkn~whA~wng))) (l jVtD) (l (o (q jVtE) (q jVtF))) (l (q (jVtd~VCf~jVD~znR~wng~whD~zhT))) (l (q (a (a (a (a (a (a (a (a (a (k 122) FLy) Fjg) (m (-43) wgN)) qVF) (m 24 jV0)) jYq) zOS) xio) (m 32 wfR)))) (l (q (zpe~qET~wk7~xqF~jV0~whA~wph~zhT))) (l (q (a (a (a (a (a (a (a (a (k 19) qET) qe4) VCf) xNR) zJp) zzg) wmY) (m 4 wfR)))) (l (q (a (a (a (a (a (a (a (a (k 57) Fzh) xmb) (m (-22) wgN)) (m 5 jV0)) xqx) qe2) xqu) (m 13 wfR)))) jVtG (l (q (a (a (a (a (a (a (a (a (a (k (-54)) (m (-15) jVO)) (m 5 jVU)) (m 21 wgN)) xCd) jBn) VTX) jIg) zyW) (m (-8) wfR)))) (l VQa) (l (o jVtH jVtI)) (l (o (q (zr0~jVo)) (q (a (k 9) jVM)))) xll (l (o (q (zHg~jVp~jVG~jV4~wip~jVD~jVe)) (q (a (jVC~jVf~jVJ~jV0~wgH~jVB) (v 1))))) (l jVta) zh9 qlC (l Xbo) zC6 zh8 (l (o (q qin) (q jV0))) (l (o (q (jV4~jVl~whF~jVf~jVI)) (q (xJx~jVS~wgG~jVp~jVN)))) xvM zjV qMF (l jTa))
  (d 50 (d 68 (d 62 (jU 8493712 0x13924c69abcd343fcbe2da2dc66966d3daa46f8f66b) (jU 10689166 0x4397c83566e513207f13f6659a17525d6953a4be3cbab)) (uNo 0x20f36ac13d7abe14ccd020639c8f9b)) (d 16 (d 7 (s 4 12 17 0x1c10c1163182c8dec34e3020ec10233a161a1804e4ec84e3613) (s 4 12 18 0x1c10c1163182c8dec34e3020ec10233a027013a1804e4ec84e33a3)) (d 15 (qjL 0xf86627d800d82479873ba3819c0c48090a762ba9303120fe127351e1a81dba72275f6989c1b25cde35cca747dd18216d7e1dde1dc3874387577bd3de4dd10e88e8d1a264bf54f8770e1dfc35448585d03cf44114d541a5b6c7d254323f1c811523638633f3dd9ee4f09e2e5e8bc9988310c6ae789cf7279f852090a89807a64b32ac5d5c8d8bac82b22e454bdf0acf08f75f8610c10dabab570a412900ec0f456844b545541b6b06281898098c6a69e02813fe30e1495e45a8935711754902b11d379e0ac7743ccfe56456908108084e44b7c2906a443e03a79ea6e9e9471813c7b5e53ce09e65113c9543dee88c3b18723011813f749aa07d502a825439e6f8ff74461c8c1f862890c8c607e6a7c791fa404e052bf08fd1f15e48fd46b3ec0cd21a49d1c7ab85715e51ca3a23f3e287d819606693f14c9e4fff9e27373f23f5471af4370d74b1260b1e4044047d8cb85384128786c3340dc9289282b84fccfd35c982c79017e1e924363201ca2dff2516866e28b6039e3c22e80ca667a4d1e868e42b44e8b60d1e28b6bc346830c430c834643463d28a8f424e8b6cc30c3c4da485c6c03c4110e53544338998a4e2829e63b130b87e63c8fe62472e5f1e5f65996da4090489be63e59397d96f852050b09c07256e4488818108b884b0122386504d5439733c92431e669d040e60ca2254f34f14852be10a406044af4a53c528e1307a3fa615f85f54a578a6a4385c4538bc2e27f845e6624bbfcd253e04e3ae85bcdfd210931a151180f44b61c5d54ad44dbad0d3c624319c7a48ec0c1a7790c70e168ddda83daf905c5e465e182f292185a49492927ef29e61e03c0f303d5d261c2006a504203822cd505153543bc891a9fe8e6ff1e83173f87c9a6a9ed3ca4529cd23950d2af7274f2946393188822f2f8999a9fe9cd9fcf419727f3e4e629ed3da7ded2734253acde9d3e7393310f44f346f2d62dcb18ede5d9b1ce4cc71e3ac5899a2d1a6dd998eb3e0e5142a1d01fee79fc68cb7e27e789c6b793f18b2d924cb9c773ae1709268d52a8aba53d9932e75c7c24e285c4d038a098d3f8f23f4509d4bbe08fc1f2de48fc23f136cfa1329853377f0fe3fcd91f9f4c3e84ca13299f85a090b8aa07458a7a278958b77926f4e6136b10e621c1108221b865868720720e68cc49e449f221c110ff0b41a161440e35) (d 17 (qjL 0x220996ab071aeb3367e80f0831f9e3cfd6b3e8c60c9fcff93b049fae7ef194630d2ccc3b57b7573af8ccb2c543d6ff287271721d0eab90e22e08e48662e17be16fcf91398c18c44317bf12a92a56aeb90cad5d5abd172fd57a44e630631d8d2a7a5d587e407219a4bd50e3d2f04b8f4bc31fc84c7f7e06a03520dcc46a232eb99c7c986e52f2ea1f633e77e06a0353b0c5121a1940ea8e22f958dd5ceb2357d6cf27f36030583c3f1e1f4b079771e6079231235cd2583c583afda2583a63f3eb07b10f860792312356e61e1a924303101d56e0ca4a6ae14b0fd63e99b3e07b3e0c876e9882241981a86b55cfb36739a6298823f4830f53f06d88e82b80525e8ab10240b440747ab546fd149bf73db3fe67e9c1fe56532ef8bb8dbbe9f1c0e1f77ada6c116c69c608b48b8f5f3fa9f1c0e3f1b6126233c2e01cfe6525db58dbf2b3bfc7a53df3d39830b327eca319b2bc65194aff79e7b29cc18f1b41ca26744c03dbf6d0d358f6f2560dc1796be3799f1ae5bcbd672b0562d7366e5f5c9b93706e5bcbb79c8e5672b0562b76e7852090e0be071210f4c582081270dd80582a505d88b16ec05d82ee0ac85620b1411aec41620b00588b1eec17602ec177e7a0bb516d0e366f7c938f3483cdf22620cef8b1e178f7ee390725aeae1cbcf4e6cef8f9b2f3df8e3f71c8392b6b1e14824342c81c7115a6e9828795e59c89a0f496f3c3c038f0f00e058e7a97cf21e40a1e8c5c29786ef8ddeb91bd5fba6ee43c78bdd96fca5f3c8793b188fe2432bd5e367189943ca96f70f01ce1e0382c7752fbc8f20a1e631714bc6ef5377fafde539e61e717b9cb7d54bef23c8e8df237ec8dee188133c3881cd27084531a20c064f78d0631e3431a0b62e6a41f80fc40814c149837e42fbb32838d3c58e4f99a913520fc07e770b49a1a1840f68b1f7a9c56af0b8fbcbbcfb3870394e675392cbce4b258bcde3e329f6ce59c381cad31e241dc31ba78707ffec3d9fc40c4c42448fd14435cc14783b03b3a351f63f01f1ae02a07f17f26b4051e0ec2385494fc4fd0390066c5d03930ffdeba0c0e85b821d43f3b533de2577b7f26131ef7d6d360b36a7682c964722dd10e11f61fcdfc984cfdad85188cf0bc075a127ffb2f919c0a66b71e3abfccd07e124092020f9e38107c4aca567e59f96b00f9adc156271f483f0920491c1c20ea83317cde47ff66bc91b80e335ae3b5d5c9c3b4a3e12b02560251e79d8128f12bca57aa1f12def4479ad7041626d7d251f095812b1ca309469e1cb34343881d17fd85040288d27e211962078c020810498e2c72639844d6a9100458a349043f91c60630082041708918cc39206685d03fff621e466e5c047e41260675444848441991c24f400ce78b0590d0a870071c79391a78f6b8b47271f0ce7c7cb0b133a3aeaf93fdd26f4573e3e47cb0e93330fcceb530bf5c35872463a3ef8fc439d7f78f05f8c6f17e35ca6bac871aff31827a57f78f3a125142e2481c4a0044242c2ddf808e00606104c101495e51f020b200606d8194cc342f9a3687a61e802b037c0e9ef89a7f484c134ceb3ccefb3a6a507c847f49d21304d5999e10024302581e7871f33ffb8379f2b31f73bb7d32412162ca2ca4de048c04033ee7c367a653240048ce42c9b438e265c4d038fff61b3e220c82f99e669824c2c0b2be4fabda0403e2f92c609300930b05a2b338618d0b892077c6e2617ff63dff8867d5735641770187629f0b81718bbc9b23602467a89112054179ff0de233f429f0b8173cf60c3819b1700fa7ff640889efbc939e673984a7e483780de27065c198127bca5ba1a7a21a20de73e487920de0378fc186f2a20a03302f01f4ffec81113d3f79073cce7206f38094fc906f01bc4e0cb833024f794b7434f4434fc90f241bc06f0ff830de5441468606003cffdc2da860d966c62cf5912cdff624090b232919734f2299709c68631b14cff67d890243c57e91586204cd0ae071ffb0072133284f43c3f0202047443043c0c4f060a21a110bc0e57) (d 6 (qjL 0x1b871f09c5710d9e70d81e63990e1f093cc9e380e11f434fcd13ff14edf093c700719e19c4273ce43e9b9943ed8233737ab97d72c6534495538ee5ee65e1978f4964b8a2e24490afe7dcb42485cb4c879e0e9e5ee65e1979f5a5cb96b86ac8ce0e207a6a8ae9e88a022242da4099056c101160d940ea1a80a82b462188fb369a004903392a02a1b1435d036cd1125bf35eace149357f4b36bf3e2e4657e5e7feefdcf87cbcb1f794ca95b53a7f73e1f1fec5e4c902435cb59b2ef90d9f34382c1de1f1ac3b197b53953850144f187f58877297b6d14e14050fff53404a67a14f7ff62ea4e0de97e0de66e48202e10a410785705738308543e3f3e1cd16f16f2a73850083c2b84709b3386a0d0d8bc0714a4a8ff89ac85b0a8c037300d18b038d49a33bc2a31a8d8ef41c47e3888e269a91866778546871051a951540f06d88e82b80525c96a5f5ea9a2e4d7953ea629ab217882acf2689a3d67209758909a696040ae08b3c9a269f1e07971358f593c4cf95b5ffd8f7fe219f55cd5905dc061d8a7c2e05c62ef26c8d80919ea24448af3fe164467e853e1702e79ec18703362d81e226a2f15b8d25c02d9d3a33d8b6339e24635c6d768d12334c39afa31aed1a3cf235ac20a28604803d72e0371f8c83e3f6ce7bc1f9570ee6c414ca70520a5a99414829fd9f6b165329c148297f7c0fa8400d0d8a607a19e4e9e9b1e78f9ce3c3cadc63ab329274f29148f53a2a145255e7fc6934a59c74f29149f969f171417ef6dbfff783db3fa67aa3a31851a5d8259f4f0600603eee436836012566798c8248249fc9fd0c4e7d53c180181f8b831ae1c9233c3401df0436dd3ffb902313deca0de41cf39ce7094e0cbe48de0de278368127de52e79a7b41bcef24e0cf246f06f1fc19bcac41426686403c44d0fbe33f8d196fc4fca3482c6b793f18b2d9284b9c773ae170942aae79361a12e75c2e1eb99735849c50c8a807ffab553ceaea60e4a1250f47706b8ef1c1c98d731afd2323487cc614f0ef06b0ef1c1cff4757092919e14c0fedb3ffb896cf187349679d39de8ac060cc183341a255b489f4a6793c73d20d39ab0183341a3fd9a561a713362c01e4b51ff64214601026067055a09e3f4f04b304fe04c04ce7c41c81d0e7009e809fc098099dc3906a585103ab35593cf83936d26ff61e80247e5062028f746403475f23f21a21a2aed004a7a24d00d00180049b67ebf21a21a27fee1a2a20834342f81e1b374ffe7204313d3de473c739c506f38253833c90fc91bc1bc278334091f7925cf34f47833c91bc1bc3f833792c414286463038e4454148d9f5fc96cbf6ef118afc5e88f5f73f71f07cbe589a2a77f37c9f71f07c7e871ba888b7de7de7135d03391be0c5585f3c9fe47c0c066efe8f0621a910c40e6b6dffe78cdfc8081047a79305b806b4146828c7072b7249ea7108f9f9f0518e0e3e9092e18524342801e207df19fc68cb7e27e782c345bc9f8c596c5361a12e71dceb85c250aab9f50973ae170f5ccb9ac24e28645303eb6bffce337e18031005b2bc905b80d6e80a31828ce1c4f55e93f3e1fcde80a33871fd3a5861450d0a0071367ff610790cce4f009f8c12391cb784400000a79d729e160b29a130e00ea823d) (d 86 FHW (d 19 (qjL 0x279f070cffec1b9f1665dcdda270a634c2404844ec4c518b33024e40cfb3e06c738a70a61200093994a4d838e06685603ad430ddbe7ff7206313ef6523792237391b38ff38397c98a605305e0e3e0ed0267de6946e3cf686f3de4ce0e79314c0a61e04cae0ce20b13363701e21687359b67fe70734fc30118473f07c73f0dac41168c6719c5b30d04b1826cc5181702400b3c7e58167a8c4128c671d430d643d0287867038d76eff9e39bfc822f389fc3e3ff235c10714710082148838fd240d314163f2e81c28e0830a388041d8a4ffa81ce5e3274363f3d3b9e739e19c7e7a4ef53f29c53a7d29ddb0b3545c79f4eb3c7d39e3e53f13b94fca714e7c2d1f0f171ee2cf2f9e39590f9ef93e8fe8ef8379ef92af56dc5b05b13ef2abf059bd7dbebebc5b70abc5b716c16c7e165f662cbbe51c314dd7ff3c54dd79060ba2a88595120a3ebc7837f1bc37ab6f2d21d4f5a6f55e6bd17909ee037f41bf8de1bd5b48f0e4121c1900eb50c15a2ffb0a080511a4fc4232c4018e18c1c601040824c7163b044d6a88d0458a353f22c70c60104082e11231987240cd8c007259ffb007213312054f4010c1c616011124f325110c4f060a21a150d80e17) (d 45 (qjL 0x1ba79f070cfff783be7e41caf8ef3ddd1692154e24448a270b608531c24eb8e1026740cfde7e0dc8792114e2440116b08b93a133c3d04678670396dbffbc7bffc8cfd1cf4685dc197794f8902453c177a6d1b024cf5c4912479ffc69267f14f890247e7a4e7859c8ce8bc071ca6a888a4f982640d202050020d02082a1a80a82a82109081081e4205e240ce3082a02a1612f42611aef0b391da5c6676b7220670312026744197397065065402498a03827f46764b64197065065aec9626dbec37ffd8767e224a483f33e4240d8eb1049c2d05a64d4f9f9f1ec2fc5f92d4049c2d0ac2a19c4bb3caf4d17d753a3c9ae57f5e2f5499553ca452910a7252ea238de940a2b9453ca452ac81e22d7e22ba69899c5f8d34fa598cf87a41d92a58e9a2149912b51c7d41d2a9a23d1449c184286c4203cc550cff327c16bd391bc39d9cea4c5335310216e39a7230873c4c8f2d69e6298810a9ea9e61683944cf8a007a4b4b6cfd7fc7d781dbf4679fc1f58c13e29e69e20080a4e53f3311c14e9f1cc7327fbdcd3e29e200809ae9ae47615aaf702198ff4dc9fe8d01819b7c9e60778f9ac769429214e28141f4848992b7f2660425692bbf3e9014e28144406202fe8be9e30d3d275be9abeb7b672e90574d265c15c49593458d75ae686935d45be4b9aedabdf458d73434ec4aa39611a14051964002620868480086280a85500a8154b84a30203c421901a43280a80540aa484904130a13fa44aaac2c99e21685e9c466e3ea06a1bc8f9c5843766e1f6406979c5e05e26873ee0066d1fcf41f6e0e3df6503d0185e71781787d1fe44f3c679bf5c6bdfa70cdbe9bed7c778f9ac767f1896bca7140a0f638d74d53f8facaa5536d9dfad714e28143ffad478ad2fb692c2c9380284681808d18198c16d00c05081688751f807e07eb200e8420820980dc9980c751f807e07fd8093cc549395bc1357ea6d763f02db5f4d4f1678be60c59a3c79fd83e07c7bc7a1e83d5f9fc6ddf9ea6753efb07c0f8f31f0c7ebf506785a08cf8d407b693692a875c6fc6fe73cd9ff33f4e0ff2b29977c5dc6dcfa7c70383eef5b4d85dd8c9c61775778f2f9fd4f8e070fc66c588fd903804015a3043201341a001022f0191d400ec0ed1405e08710702f0840231100af0af1402e815400ec0ef8430b5178a9936dae7d9e9868887c4a39044c2311332bb26532fb4847208af0f0e21f5b7fef3b611cd919f38a62ec1def29e34350c1775a9a086a9c410909c84776034a67e29e3435faa09e145233e2c81e2cffec20f2199ca0003f00246a3940804424120b79c00994f0900c2ca68583d03cd4f3e0e376e7ff706f3e766773bb2819f34e531d324120bec69d664267ce5322e0a0067dcfa5394c90487932bd3871c4ce8b60786e6f9ffce40c313e9ef311b8e46c50de787f9c1cf261f9314c0a605e0e1f0734098fbcc946e3cf47839e4c5302983c098ae0c71058a1a1b80f103950a8da6c0219981ba0282c00c2281041f87f01f83f4c84130635867f8fd820fc07e0ff8623262541c55d964dd64d17b02a4b2517bc549c21ef7cb350dcf61b04c24c4a403703bef8d3fa465cfc4fa4b18e6dc4f90b0b6a5caf882eae71702e2f72beafdd9cb95f0b9c5c0b8adec7852090d0ae071c1736dfff9e3cdff2487b068f720cbb407bc824221a094cb22caeecfb8fb2128fe7f9303df02532c8b2add8f0e3921b1780e415a2ffb0a080511a4fc42327e42200c700e1a718041020931c58ec1135aa23411628d4fc8b1c318041020b8448c661c903383281c9b3ffb083c866727804fc6091c8e5028e1100853ceb94f0900c2ca68503a038247) (qjL 0x2d1b870a7ed325904dc21973b3c93b27241221cb3d3c94a4f22dbad9e49c9074552e391c4a3c20c48644c03db594f1ff9eba0c0e3c9fa87e73de2573dbf930990b71efada6c1645bae592c8e3c9f847d87f37f26131f16ed8a7af47259fd37ffe71e7f1538ebd75603058a057c28143d70592245464890c496bc4238b00af85029d0e38a1a1540e83ae830e429080884e4251029c440e69d178d774330fc7b8a9a2e0d611630d8308a114573c11a287c188c184508a7b8351171c2482a644c038e32fb38f98fb9239b468f263e27eabc8082f9fa309239f02f72e08f7e15e4041d880671221fd38f31ee19fe6ff4c27a1e357a040278cce2789f1286a79dc3f8ff193caf4080f3265a470828a1c1480e2ffa38e98eb87fa6ff264e43c6af20204e1e64e4e89e1a9e6b8658ff1ce2bc8080e989a610614362781db8708ddce57219b87e725c0c49ec9e6c364790dd9d6d99678624f36075bf173c9e4c24c48584703d74f0afadff9eba4c98df4bfce5fc40e7aff20102ec2ff4b45aed38e3c6f841d5ff2ff20101fecd8979f18fc6dfff1e38fd261eb91c6e46184c815e815e00000f1d5d70193d015e00003b0d312961200e25c2fd6e4cbd93fce6708e3a4f942938678e4caeb972ba575ed3fd709f2851f7362165c709bb4e4b9066d632e9fcbc9630893d93c6c1b21e70976cae965e6c7ee8fc224f1b06cec46c7890a7d69c9720cb83285df87e4b063e49e360d812f6d825e18f8ec956e98f3e1c98f1278d8361f2c4b2e9478ab8717ab4e4b9065c1942efc3f25831f24f1b06c097b6c12f0c7c7fcab7add90e4c7893c6c1b0f9625a7142fe1d)))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,⟨r70,r71⟩⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩,⟨⟨r87,⟨r88,r89⟩⟩,⟨r90,⟨r91,r92⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcO {zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:zmo za zh zo zy)
 (r8:wsP zth zo zg)
 (r9:(zm>=0))
 (r10:zoz zm zth)
 (r11:zor zm zi zk)
 (r12:zvc zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r16:(zF<=1))
 (r17:(zzd>=0))
 (r18:zmx zo zd zF)
 (r19:wsP zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:zFV zm zth zi za zR)
 (r22:zrv zo zg za zR zth zm zQ)
 (r23:zlZ zpi za zi zm ze zh)
 (r24:wlq zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs>=0))
 (r37:zHk zT zk zi)
 (r38:qbi zpi ze zR)
 (r40:zTW zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r42:(zyy>=0))
 (r43:wkM zg zyy)
 (r44:zA8 zX zk zH za zR)
 (r45:zBK zY zo zg zl za zR)
 (r46:ztz zU zo zg zT za zR)
 (r47:zuJ zZz zo zg zyy za zR)
 (r48:zr4 zX zY)
 (r49:zqB zU zZz zY)
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (r54:wkM zg1 zzd)
 (r55:(zd<=zP))
 (r56:((zP+zd)>=0))
 (r59:qDH zd zg zg1 zP)
 (r60:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))
 (r64:(((zg1-zzd)%2)=0))
 (r66:(((zR-zT)%2)=0))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r70:((((-(zY%2))-zX)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r73:jCX zk zl zs zd zo zi zP zR zH zw)
 (r74:(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-(za%2))+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0))
 (r75:((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*(za%2)))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0))
 (r76:(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-(za%2))+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0))
 (r78:((((((((((((7*zk)-(3*zl))-(6*zs))+(1*za))+(3*zd))-(1*(za%2)))+(25*zi))-(1*zb))+(3*zP))-(2*zR))+(2*zw))>=0))
 (r80:(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*(za%2)))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0))
 (r82:(((((((((((((21*zk)-(8*zl))-(22*zs))+(8*za))+(5*zo))-(8*(za%2)))+(70*zi))-(13*zb))+(10*zP))-(12*zR))+(33*zH))+(13*zw))>=0))
 (r83:qen zP zd zg zzd zg1 zyy)
 (r84:qWP zzd zR zg1 zT zs)
 (r86:(((zR-zT)%64)=0))
 :0<=((((((((((((0+(15*zk))+((-5)*zl))+((-21)*zs))+(7*za))+(7*zd))+(3*zo))+((-7)*(za%2)))+(53*zi))+(13*zP))+((-8)*zR))+(6*zH))+(8*zw)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx15:ℤ:=(min (zg) (zg1))
  let zdq16:ℤ:=((za)/2)
  let zdq18:ℤ:=((zR-zT)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq25:ℤ:=((zR-zT)/64)
  exact uCkw (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq16) (x13:=zdq18) (x14:=zdq19) (x15:=zdq20) (x16:=zdq21) (x17:=zdq25) (x18:=zdq5) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zl) (x24:=zm) (x25:=zmx15) (x26:=zmx2) (x27:=zmx3) (x28:=zmx4) (x29:=zmx6) (x30:=zmx7) (x31:=zmx8) (x32:=zmx9) (x33:=zo) (x34:=zpi) (x35:=zs) (x36:=zth) (x37:=zw) (x38:=zy) (x39:=zyy) (x40:=zzd)
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wjO
   wjP
   zas
   zjt
   zaL
   zAh
   zkI
   zaD
   zbl
   woX
   wug
   wuf
   zdj
   zaI
   wtt
   om2
   om0
   wyp
   zex
   om0
   wlI
   zIu
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zCm r23)
   (wz1 r23)
   (wjo r24)
   (woW r25)
   (zgC r25)
   r28
   r29
   r32
   (wyN r37)
   (zEO r38)
   (zsV r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wrE r55)
   (zkQ r56)
   (wuo r59)
   (zqv r60)
   (zfZ r66)
   (ziM r67)
   (wtx r69)
   (by clear*-r73;omega)
   (zFE r74)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zPh r86)
   (by clear*-no;omega)
   qxC
   om6
   zg4
   om6
   jBz
   zof
   zOC
   (by clear * -;omega)
   zFQ
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   wui
   wwu
   (by clear * -;omega)
   xcH
   zlm
   zRj
   zta
   xd2
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx12:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq13:ℤ:=((1+zmx12)/2)
  let zdq14:ℤ:=((zo)/2)
  let zdq16:ℤ:=((za)/2)
  let zdq17:ℤ:=((zg1-zzd)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq22:ℤ:=((zY)/2)
  let zdq25:ℤ:=((zR-zT)/64)
  exact uCkx (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq1) (x13:=zdq13) (x14:=zdq14) (x15:=zdq16) (x16:=zdq17) (x17:=zdq19) (x18:=zdq20) (x19:=zdq21) (x20:=zdq22) (x21:=zdq25) (x22:=zdq5) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx10) (x30:=zmx11) (x31:=zmx12) (x32:=zmx2) (x33:=zmx3) (x34:=zmx4) (x35:=zmx6) (x36:=zmx7) (x37:=zmx8) (x38:=zmx9) (x39:=zo) (x40:=zpi) (x41:=zs) (x42:=zth) (x43:=zw) (x44:=zy) (x45:=zyy) (x46:=zzd)
   qcq
   qRG
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wug
   wuf
   zdj
   wrx
   wqM
   wrx
   wqM
   zkA
   zzX
   zjD
   ziP
   om2
   om0
   om2
   om0
   wyp
   zex
   om0
   wyp
   wlI
   om2
   om0
   zIu
   (qKP r4)
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (zkD r21)
   (wjR r22)
   (zLe r23)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wuc r30)
   (wrY r30)
   (zdl r30)
   (wrj r30)
   r32
   (wyN r37)
   (wzt r38)
   (zjg r40)
   (zbB r41)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (qqZ r51)
   (wpK r54)
   (wrE r55)
   (zkQ r56)
   (zqv r60)
   (zfZ r64)
   (ziM r67)
   (wtx r69)
   (xLq r70)
   (by clear*-r73;omega)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (wrO r83)
   (zkJ r83)
   (zKi r83)
   (zPh r86)
   (by clear*-no;omega)
   om6
   qvT
   qFn
   om6
   zof
   (by clear * -;omega)
   (by clear * -;omega)
   zFQ
   zof
   zdw
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx15:ℤ:=(min (zg) (zg1))
  let zdq16:ℤ:=((za)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq25:ℤ:=((zR-zT)/64)
  exact uCky (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq1) (x12:=zdq16) (x13:=zdq19) (x14:=zdq20) (x15:=zdq21) (x16:=zdq25) (x17:=zdq5) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx10) (x25:=zmx11) (x26:=zmx15) (x27:=zmx2) (x28:=zmx4) (x29:=zmx6) (x30:=zmx7) (x31:=zmx8) (x32:=zo) (x33:=zpi) (x34:=zs) (x35:=zth) (x36:=zw) (x37:=zy) (x38:=zyy) (x39:=zzd)
   om5
   wqp
   wri
   wlh
   wjO
   wjP
   zha
   zki
   zdr
   wrT
   wqV
   zde
   wst
   zbl
   woX
   wqM
   wrx
   wqM
   wvp
   zaI
   wtt
   om2
   om0
   zex
   om2
   om0
   wyp
   wlI
   zIu
   r5
   (wnt r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (woA r11)
   (ws1 r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wxU r20)
   (wjR r22)
   (zd7 r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   (zdl r30)
   (wrj r30)
   r32
   (wyN r37)
   (wzt r38)
   (zbB r41)
   r42
   (wpK r43)
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (wnT r49)
   (wpK r54)
   (wrE r55)
   (zkQ r56)
   (wuo r59)
   (zqv r60)
   (ziM r67)
   (wtx r69)
   (zFE r74)
   (by clear*-r75;omega)
   (zBZ r76)
   (zQh r78)
   (by clear*-r80;omega)
   (zPh r86)
   (by clear*-no;omega)
   om6
   om8
   qvT
   (by clear * -;omega)
   qRE
   zFQ
   zqu
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq16:ℤ:=((za)/2)
  let zdq17:ℤ:=((zg1-zzd)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq22:ℤ:=((zY)/2)
  let zmx23:ℤ:=(min (zzd+zR) (zg1+zT))
  let zmx24:ℤ:=(max (0) (-zmx23))
  let zdq25:ℤ:=((zR-zT)/64)
  exact uCkz (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq1) (x13:=zdq16) (x14:=zdq17) (x15:=zdq19) (x16:=zdq20) (x17:=zdq21) (x18:=zdq22) (x19:=zdq25) (x20:=zdq5) (x21:=zg) (x22:=zg1) (x23:=zh) (x24:=zk) (x25:=zl) (x26:=zm) (x27:=zmx10) (x28:=zmx11) (x29:=zmx2) (x30:=zmx23) (x31:=zmx24) (x32:=zmx3) (x33:=zmx4) (x34:=zmx6) (x35:=zmx7) (x36:=zmx8) (x37:=zo) (x38:=zpi) (x39:=zs) (x40:=zth) (x41:=zw) (x42:=zy) (x43:=zyy) (x44:=zzd)
   zNI
   wn2
   om5
   wqp
   wri
   wlh
   wvW
   wuv
   wrq
   wog
   wnx
   wjO
   wjP
   zbn
   zfj
   wyF
   zlV
   zj4
   wyR
   wst
   zbl
   woX
   wqM
   wrx
   wqM
   om2
   om0
   wyp
   zex
   om2
   om0
   wyp
   wlI
   om2
   om0
   qHw
   qMu
   zIu
   (xn9 r4)
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om4 r19)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrY r30)
   (zdl r30)
   (wrj r30)
   (wsT r37)
   (wzt r38)
   (wws r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wkB r46)
   (wll r46)
   (wj8 r47)
   (zca r47)
   (wvG r48)
   (wwh r48)
   (wsB r48)
   (wsd r49)
   (zkS r49)
   (wnT r49)
   (wpK r54)
   (wrE r55)
   (zkQ r56)
   (zfZ r64)
   (ziM r67)
   (wtx r69)
   (xLq r70)
   (by clear*-r73;omega)
   (by clear*-r74;omega)
   (by clear*-r75;omega)
   (xDc r76)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (wrO r83)
   (zkJ r83)
   (xZC r84)
   (zPh r86)
   (by clear*-no;omega)
   om6
   qvT
   xDF
   (by clear * -;omega)
   xic
   om8
   wxS
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   zFQ
   wwu
   (by clear * -;omega)
   (by clear * -;omega)
   zNY
   zKd
   (by clear * -;omega)
   zof
   zcE
   (by clear * -;omega)
   xBA
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx15:ℤ:=(min (zg) (zg1))
  let zdq16:ℤ:=((za)/2)
  let zdq19:ℤ:=((zX+zU)/2)
  let zdq20:ℤ:=((zX)/2)
  let zdq21:ℤ:=((zg-zyy)/2)
  let zdq25:ℤ:=((zR-zT)/64)
  exact uCk0 (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq1) (x13:=zdq16) (x14:=zdq19) (x15:=zdq20) (x16:=zdq21) (x17:=zdq25) (x18:=zdq5) (x19:=zg) (x20:=zg1) (x21:=zh) (x22:=zk) (x23:=zl) (x24:=zm) (x25:=zmx11) (x26:=zmx15) (x27:=zmx2) (x28:=zmx3) (x29:=zmx4) (x30:=zmx6) (x31:=zmx7) (x32:=zmx8) (x33:=zo) (x34:=zpi) (x35:=zs) (x36:=zth) (x37:=zw) (x38:=zy) (x39:=zyy) (x40:=zzd)
   zNI
   qcg
   wn2
   om5
   wqp
   wri
   wlh
   wrq
   wnx
   wjO
   wjP
   zgi
   zbn
   zfj
   wyF
   wyR
   woX
   wqM
   zaI
   wtt
   om2
   om0
   zex
   om2
   om0
   wlI
   zIu
   r5
   (wtJ r6)
   (wn3 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (wiM r10)
   (wxN r11)
   (zke r12)
   r13
   (om3 r14)
   r15
   (wjE r16)
   r17
   (om9 r18)
   (wku r18)
   (om1 r19)
   (wrn r20)
   (wum r21)
   (wjR r22)
   (wzG r23)
   (wjo r24)
   (woW r25)
   r28
   r29
   (wrj r30)
   (wsT r37)
   (wws r41)
   r42
   (by clear*-r44;omega)
   (by clear*-r44;omega)
   (wlL r45)
   (wmV r45)
   (wj8 r47)
   (wvG r48)
   (wrE r55)
   (zkQ r56)
   (wuo r59)
   (xzr r60)
   (ziM r67)
   (wtx r69)
   (by clear*-r73;omega)
   (by clear*-r75;omega)
   (xDH r76)
   (by clear*-r80;omega)
   (by clear*-r82;omega)
   (zPh r86)
   (by clear*-no;omega)
   zlm
   qxC
   (by clear * -;omega)
   zFQ
   (by clear * -;omega)
   zcE
   wui
   wjV
   zNY
   zof
   om6
   om8
   (by clear * -;omega)
   wjV
   zdw
   zOC
   zl3
end ProximityPrize.SubmissionBinaryLower.uhf
end
