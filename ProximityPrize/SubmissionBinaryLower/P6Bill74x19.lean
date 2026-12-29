import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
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
private abbrev s := Gap74.Tree.s
private abbrev d := Gap74.Tree.d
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
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD].getD i JA) (fun i=>[(uP),((fun t=>jU (t%268435456) (t >>> 28))),(uS4),(s 4 7 5),(uEs),(uIZ),(uCD),(uD),(uAa),(uA),(uAI),(uPl),(s 3 8 24),(uNk),(uS5),(uCw)].getD i (uP)) (uP) 6 2 4
theorem uClL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x22 x10)
 (r1:bZAg x23 x22 x30)
 (r2:0<=x24)
 (r3:bZGJ x24 x30 x10 x8)
 (r4:bZx x24 x30 x10 x8)
 (r5:bZBg x24 x12)
 (r6:bZGw x25 x22)
 (r7:bZEd x25 x22 x8 x19)
 (r8:bZBf x26 x8)
 (r9:bZCX x26 x8 x25)
 (r10:bZFC x2 x3 x13)
 (r11:bZAf x18 x14)
 (r12:bZFJ x5 x4 x15)
 (r13:bZAf x5 x16)
 (r14:bZC3 x17 x33 x11)
 (r15:0<=x8)
 (r16:0<=x19)
 (r17:bZCB x8 x19 x27 x32)
 (r18:bZAy x30 x27 x17)
 (r19:bZBM x30 x27 x17)
 (r20:0<=x22)
 (r21:bZAz x22 x30)
 (r22:bZE8 x10 x20)
 (r23:bZAt x21 x23)
 (r24:bZDk x32)
 (r25:0<=x0)
 (r26:bZCa x27 x9 x0)
 (r27:bZBM x1 x9 x18)
 (r28:bZCr x27 x17 x8 x2 x12 x1)
 (r29:bZBf x28 x26)
 (r30:bZAt x28 x26)
 (r31:bZHR x28 x3)
 (r32:0<=x18)
 (r33:0<=x33)
 (r34:bZES x5 x20 x8 x2)
 (r35:bZDu x5 x20 x8 x2)
 (r36:bZCR x6 x27 x17 x21 x8 x2)
 (r37:bZBb x6 x27 x17 x21 x8 x2)
 (r38:bZBn x4 x27 x17 x3 x8 x2)
 (r39:bZB3 x4 x27 x17 x3 x8 x2)
 (r40:bZB9 x7 x27 x17 x33 x8 x2)
 (r41:bZAE x6 x4 x7)
 (r42:bZHW x2 x3 x13)
 (r43:bZE8 x14 x29)
 (r44:bZM7 x5 x4 x15 x31)
 (r45:bZDi x5 x16 x6 x31 x7 x17 x33 x11)
 (r46:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r47:(0<=-1+(-1)*x28+(-3)*x3\/0<=x28+3*x3))
 (r48:bZFM x14)
 (r49:bZV x27)
 (r50:bZIb x5 x16 x20 x2)
 (r51:(0<=x10+(-1)*x5+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-1+(-1)*x10+x5+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 (r52:bZBP x24 x12)
 (r53:bZa x13)
 (r54:bZCu x33 x11)
 (r55:bZCu x3 x22)
 (r56:(0<=-1+(-1)*x2+2*x13+(-1)*x16+(-1)*x8\/0<=x2+(-2)*x13+x16+x8))
 (r57:(0<=-1+(-1)*x24+x10+x12+2*x13+(-1)*x14+x17+x9+x29+(-1)*x22\/0<=x24+(-1)*x10+(-1)*x12+(-2)*x13+x14+(-1)*x17+(-1)*x9+(-1)*x29+x22))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (ef6 jVPV (l jVc0) jVB5 jVVv (l jVVw) jVNT (l jViz) (l (o jVi3 (q jVjt))) (l jVju) (l jVR1) jVNZ jVVx jVVy jVVz jVV0 jVBJ jVBe jVV1 jVV2 jVV4 jVCH jVV5 jVKQ (l jVPW) jVKO jVA9 jVJV jVIN jVV6 (l (q jVaY)) jVV7 jVNa jVBo jVCZ jVI7 jVNb jVV8 jVV9 jVNc jVNd jVWA jVCu jVNe jVWB jVWC (l jVWD) (l jVjw) (l (o (q (a jVHL jVCo)) (q (a jVu jVCi)))) (l (o (q jVK) (q jVHq))) jVOO (l (o (q (a (a (a jVEJ jVr) jVl) (v 2))) (q (a (a (a jVE jVc) jVS) jVH)))) (l (o (q (a (a (a (a (a (a jVB jVE) (v 6)) jVY) jVCr) jVM) jVd)) (q (a (a (a (a (a (a jVEX (v 5)) jVQ) (v 4)) jVDU) jVo) jVw)))) (l jVc3) jVCn (l (o (q (a jVGo jVJ)) (q (a jV0 jVG)))) (l jVu2) (l (o (q (a (a (a jVE9 jVAT) jVr) jVA)) (q (a (a (a (v 2) jVAf) jVc) (v 8))))) (l (o (q (a (a (a (a (a (a (a (a jVFl jVB) jVI) jVAT) jVq) jVT) (v 9)) jVd) jVb)) (q (a (a (a (a (a (a (a jVc4 jVN) jVAf) jVK) jVg) jVC) jVw) jVO)))))
  (bKA 0x162c9804f68ac067f9a9650fa941ee308f0e9d0011e54688039ff55ad8e4e1ec49ea1b843c8610081251a0d8f1d6f1c8672c50e79880093e440408a1008078edc73bee8d2de7ea608bca400c98ca91a754892652700afb92d1bb8721031a7ee119801012378cf02a3c217ef4058116f2011c063417071e5390e6060303138681a0c61c0156238680c33c8a98a28b918022827a9aa09a88810090a8443fc9b7b1275caac0e792d5d460701abf2e4068424e0557ae424201a7ff27cf318fb5603533a5879707a603084c88463cbe8f97a9417102e4815f1802362eb860208ea2b0990205e0487c9804f68ac067f9a90fd7d6585e970b9d10c978d0aba41048bbd1d1c04edf15a25b071f343ee327b8ce35c02e1ca80b611bc02888ca04c3de9e1f7193dc67197007f6610de01b5fb7b65a60b808456c2308d85c319003623803c9f53d89d2c60093e3893c79bf7c5830beda306b9026ed09e40098b2e0892f61c05a5e492f1cdfb62cafb6b99e409bb7dcb8b360892f62c03908c985c3e56132040bc090ea23d)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO].getD i JE) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uL7),(uad),(uBO),(uNg),(uAa),(uZP),(uA),(uBo),(uOx),(uCX),(uGt),(uQs),(uEf),(s 3 10 26),(s 3 13 27),(uLc),(s 3 13 25),(uA4),(uSh),(uTH),(uBq),(uCi),(uAG),(uQu),(uGV),(s 3 12 24),(s 4 11 17),(ua5),(uCw),(uac),(uWk),(uGx),(uDx),(s 4 10 11),(uCT),(uP1),(uNi),(uAV)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem uClM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZAg x23 x22 x30)
 (r3:0<=x24)
 (r4:bZGJ x24 x30 x10 x8)
 (r5:bZx x24 x30 x10 x8)
 (r6:bZBg x24 x12)
 (r7:bZJ0 x25 x22)
 (r8:bZBt x25 x22 x8 x19)
 (r9:bZBf x26 x25)
 (r10:bZCX x26 x8 x25)
 (r11:bZFC x2 x3 x13)
 (r12:bZAf x18 x14)
 (r13:bZFJ x5 x4 x15)
 (r14:bZDj x5 x16)
 (r15:bZAf x5 x16)
 (r16:bZC3 x17 x33 x11)
 (r17:0<=x8)
 (r18:0<=x19)
 (r19:bZCB x8 x19 x27 x32)
 (r20:bZAy x30 x27 x17)
 (r21:bZBM x30 x27 x17)
 (r22:0<=x22)
 (r23:bZAz x22 x30)
 (r24:bZE8 x10 x20)
 (r25:bZAt x21 x23)
 (r26:bZDk x32)
 (r27:0<=x0)
 (r28:bZCa x27 x9 x0)
 (r29:bZBM x1 x9 x18)
 (r30:bZBO x30 x22 x10 x8 x2)
 (r31:bZCr x27 x17 x8 x2 x12 x1)
 (r32:bZAt x28 x26)
 (r33:bZHR x28 x3)
 (r34:0<=x18)
 (r35:0<=x33)
 (r36:bZES x5 x20 x8 x2)
 (r37:bZDu x5 x20 x8 x2)
 (r38:bZCR x6 x27 x17 x21 x8 x2)
 (r39:bZBb x6 x27 x17 x21 x8 x2)
 (r40:bZBn x4 x27 x17 x3 x8 x2)
 (r41:bZB3 x4 x27 x17 x3 x8 x2)
 (r42:bZB9 x7 x27 x17 x33 x8 x2)
 (r43:bZBs x5 x6)
 (r44:bZAE x6 x4 x7)
 (r45:bZHW x2 x3 x13)
 (r46:bZE8 x14 x29)
 (r47:bZM7 x5 x4 x15 x31)
 (r48:bZDi x5 x16 x6 x31 x7 x17 x33 x11)
 (r49:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r50:(0<=(-1)*x5+x20+(-1)*x8+(-2)*x2+(-1)*x6+(-1)*x21+x15+x29\/0<=-1+x5+(-1)*x20+x8+2*x2+x6+x21+(-1)*x15+(-1)*x29))
 (r51:bZNs x22 x24 x13 x20)
 (r52:bZV x27)
 (r53:bZV x14)
 (r54:bZBP x11 x14)
 (r55:(0<=(-1)*x5+(-1)*x30+(-1)*x27+(-1)*x17+x20+(-1)*x8+(-2)*x2+(-1)*x6+x14+x29+x16\/0<=-1+x5+x30+x27+x17+(-1)*x20+x8+2*x2+x6+(-1)*x14+(-1)*x29+(-1)*x16))
 (r56:(0<=x8+2*x2+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-1+(-1)*x8+(-2)*x2+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 (r57:bZBP x24 x12)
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
  (b 36 (b 18 (b 9 (b 4 jVu3 (b 6 (b 5 jVVv (l jVVw)) (b 7 jVNT (b 8 jVc6 (l jVc7))))) (b 13 (b 11 (b 10 jVR2 (l jVR1)) (b 12 jVNZ jVVx)) (b 15 (b 14 jVVy jVc8) (b 16 jVVz (b 17 jVV0 jVBJ))))) (b 27 (b 22 (b 20 (b 19 jVBe jVV1) (b 21 jVV2 jVV4)) (b 24 (b 23 jVCH jVV5) (b 25 jVKQ (b 26 (l jVPW) jVKO)))) (b 31 (b 29 (b 28 jVA9 jVJV) (b 30 jVIN (l (o (q (a jVRP jVD)) (q (a (a jVRP jVA) jV8)))))) (b 33 (b 32 jVV6 jVV7) (b 34 jVNa (b 35 jVBo jVCZ)))))) (b 54 (b 45 (b 40 (b 38 (b 37 jVI7 jVNb) (b 39 jVV8 jVV9)) (b 42 (b 41 jVNc jVNd) (b 43 jVWA (b 44 jVEr jVCu)))) (b 49 (b 47 (b 46 jVNe jVWB) (b 48 jVWC (l jVWD))) (b 51 (b 50 (l jVjw) (l (o (q (a (a (a (a (a (a (a jVE jVS) jVA) jV8) jVQ) jVx) jVM) jVd)) (q (a (a (a (a (a (a (a jVEJ jVl) (v 8)) jV7) (v 6)) jVW) jVo) jVw))))) (b 52 (l (o (q (a (a (a jVO jVp) jVL) jVl)) (q (a (a (a jVDx jVf) jVk) jVS)))) (b 53 jVOO jVCw))))) (b 63 (b 58 (b 56 (b 55 (l (o (q (a jVDn jVK)) (q (a jVG jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVE jVy) jVm) jVg) jVS) jVA) jV8) jVQ) jVK) jVd) jVc)) (q (a (a (a (a (a (a (a (a (a (a jVEJ jVa) jVX) jVT) jVl) (v 8)) jV7) (v 6)) jVq) jVw) jVr))))) (b 57 (l (o (q (a (a (a (a (a (a (v 8) jV7) (v 6)) jVY) jVCr) jVM) jVd)) (q (a (a (a (a (a (a jVCp jV8) jVQ) (v 4)) jVDU) jVo) jVw)))) (l jVc3))) (b 60 (b 59 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVAc jVBI) jVD) jVa) jVA) jVs) jVP) jVk) (v 5)) (v 4)) jVo) jVAn) jVS)) (q (a (a (a (a (a (a (a (a (a (a (a (a (k 1) jVA4) jVB) jVy) (v 8)) jVV) (v 3)) jVL) jVE) jVY) jVM) jVAj) jVl)))) (l (o (q (a (a (a (a jVAA jVo) jVA) jVS) jVd)) (q (a (a (a (a (a jV2 jVAG) jVM) (v 8)) jVl) jVw))))) (b 61 (l (o (q (a (a (a (a (a (a (a (a (a (a jVDx jVAA) (v 2)) jVP) (v 5)) (v 4)) jVo) jVr) jVS) jVK) jVd)) (q (a (a (a (a (a (a (a (a (a (a jVO jVAG) jVH) (v 3)) jVE) jVY) jVM) jVc) jVl) jVq) jVw)))) (b 62 (l (o (q (a (a (a (a (a (a (a (a (a (a jVOv jVp) jVa) (v 8)) jVx) (v 5)) jVC6) jVQ) jVK) jVd) jVM)) (q (a (a (a (a (a (a (a (a (a (a jVNC jVf) jVy) jVA) jVW) jVE) jVDp) (v 6)) jVq) jVw) jVo)))) (l (o (q (a (a (a (a (a (a (a jVE jVy) jVX) jVAz) jVQ) jVk) jV1) jVAj)) (q (a (a (a (a (a (a (a jVEJ jVa) jVm) jVAo) (v 6)) jVL) jVt) jVAn)))))))) (b 67 (b 65 (b 64 (l (o (q (a (a (a (a (a (a (a jVFG jVD) jVp) (v 2)) jVE) jVd) jVI) jVc)) (q (a (a (a (a (a (a (a (a jVAc jVb) jVB) jVf) jVH) (v 5)) jVw) jVN) jVr)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVBN) (v 2)) jVL) jVK) jVE) jVc) jVa) jVD) jVS) jVI) jVBu) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVBE jVBS) jVH) jVk) jVq) (v 5)) jVr) jVy) jVB) jVl) jVN) jVCI) jVO))))) (b 66 (l (o (q (a (a (a (a (a (a jVJL jVE) jVa) jVb) jVS) (v 6)) jVd)) (q (a (a (a (a (a (a jVOI (v 5)) jVy) jVO) jVl) jVQ) jVw)))) (l (o (q (a (a (a (a jVGV (v 5)) jVo) jVy) jVl)) (q (a (a (a (a jVb jVE) jVM) jVa) jVS)))))) (b 69 (b 68 (l (o (q (a (a (a (a (a (a (a jVah (m (-5) jVL)) jVBu) jVE) jVM) jVS) jVA4) jVa)) (q (a (a (a (a (a (a (a jVai (m 5 jVL)) jVCI) (v 5)) jVo) jVl) jVBI) jVy)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVc9 jVB) jVP) jVn) jVa) jVm) jVg) jVW) (v 9)) jVN) jVE) (v 6)) jVCI) jVM) jV1) jVr) jVf)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBI jVD) (v 3)) jVZ) jVy) jVX) jVT) jVx) jVC) jVI) (v 5)) jVQ) jVBu) jVo) jVt) jVc) jVp))))) (b 70 (l (o (q (a (a (a (a (a (a jVH6 jVH) jVS) jVE) jVK) jVd) jVc)) (q (a (a (a (a (a (a jVJ6 (v 2)) jVl) (v 5)) jVq) jVw) jVr)))) (b 71 (l (o (q (a (a (a (a (a (a (a (a jVAA jVp) jVa) jVA) (v 2)) jVL) (v 5)) jVr) jVAg)) (q (a (a (a (a (a (a (a (a (a jV2 jVAG) jVf) jVy) (v 8)) jVH) jVk) jVE) jVc) jVAi)))) (l (o (q (a (a (a (a (a jVp jVI) jVl) jVW) (v 8)) jV7)) (q (a (a (a (a (a jVIG jVN) jVS) jVx) jVA) jV8)))))))))))
  (d 50 (bKB 0xc0d4d008d8aa2d8ace06923972a24f444c4e9e049f200b09e020d01060d08b481004140923485001e0f822b4352c023772ff08b2720eec4c53084c53b07c79d0c8ce55bc087c05817358e6108d6b84073a0114f9ad2003012130880ee0f3c173b314214e0247346200b83c97c70e441d9f2f1139bb0040920d06c0e2821d) (d 56 JG (d 2 (bKB 0xd420ac68a307f0f3193efce05a9c805c02c268f809d6822e2d2605237abe3c015e214159e06cb0d497909280972d3405091970b00ec0eb2287d1ecfb8629803605951f2045c4b00a234201201d81d567d7e3e7af958cc3d09b2e194cc65dc27cba640945ec8a13) (d 52 JE (d 53 JF (d 54 (bKB 0x3c728458273ab1f008352a524cae2044cb15a3980816ef8f4f01514cd1d1948d8a0c720a58ca2fcfc52d80f4391392fb3b0d0d241347f3dfa936378e3691484ce086af83953f50563594fc1189093f072257bc81842a73b5741813a8194380dd4e2f8c3c8cf4e9f661faf42d746151184422c4f8a9e25274725ea6481b27da3587a3d26df1eab3d9af845da8fe82edf27f3f0f0f26f0b723633f882ff46f6c0424bc4420b78d300043843d1c45618a14e19c40b4207d42025c10866d030d2bd4ac58c009abc40d226d13680a28f8e2b67b9eb9a5047c66f40534495db4f98448d4cb34b32c1611852891b84770b3812e59c32093119a13c0f1828fc2024d322f790f9067c98935bcef21f99bd934f2566a1a034d95d856722a7b443ef6b0345ec301834576917816823342e01e0a18e0732a28d0652c088c403f50141405028860a48d29500aaa20c9403643f03055a1d0d0105055080b57088ad103c1f19148c2540452180e0868a29131a081c40680341404a00280140a1816c44a55a1280034006903514090c28c0160fe8b420e886561ee6f4830fa8307519858330580b02ca01712ba152c00eb8480d50209dc5b4d137f07535b383375a25a074647483c624a315fd4310c651fcc3c08c08c48c5d4bd462402d06860520389d0fbedf93879bf87747afbe927b1b9e78a67d1a26be2ac2f88f11e4ddc043f5534377beaeaa65b9a6ef05a08cd0b8071410109efceb3f7aafec21fa72d9a9bf42d2a0a9bc20faea84a3d4a36bf0a8aa5f0945c09391981280e15186f7c799edbfef41de616f059e9c8746d060183f12c3f07c1f3ec4f6d59e9b9fc862189f08fdecf70127233a2b81e742d89b93110c91162072c15264b110245a153002837e783163ae7a8df5d51a57e6ad4d70964645cdc2c2cbe678551702d0c2f8c19395b4f96be0906710cf5e4f9f4d46f8978bd257599e8c535ce038df318db445f9c657838ff3241c0a3919611c0eb9898544f3aa0bd289462f809d87c25cf26f184981497d83d397a8e539e4611aeeb9232c8292ea4c84b483d423c66d190b60342b91e14c4c4c09848a1115052ec2a0903a4f1410be79f4ff1fac78134085a70561392e90034e78214bc5580b88f2974ff4fedfc98d3c8508089c9bc6454ac7907ecbc08fbce4039490a06e07b242430187ec08c239) (bKB 0x33302a14f8b026dc86019c36969624402e7c26f1e6a97d67012afe2a00c99fd66e7f9f18e1831e604c176759c330cdd0ab1b9e9e91be33d79127697f03f9bbc1e464752bd13ee8d94c223a08da9b4d9475762da3640a214241501e20b1ec10840da22e20243694b33c85202097c8f67d4cbb009a802512e11c031271410d1f67acf6453006413440871c81151580411a1409c0ef4b3b6b85795bd7a380f8278dba681ae9c6ec470473711802b719bcfb01a43847247259ab5b11b31814024322b01f8609bccf5541f4d1252f82a43e145241b661e0268f887e0c84098630e2420200882c600391717b7a8e7ba5f86344f6e129332604095a7b0f46a9d0e5c47a5ab80d61fae3f323ce70478726e1899732604098023f2ca844872e22d41701a41d60efc741fe3e0cf0d0598ef878ecf64f1a11cf69ca565432349a4d37cff8a583d7fabe9fd3f84b321fe1c1cf38b3f33309092516288a2496e413ee90938a3074f7846054f1d051634f8a4a0f73849834e8809f2a34c01c77880c9f4c9635f6fc8261e0bea44bc83dd44020b89e4314427139cdc1c2e2f919c07ee776787c8ad7fe9d3f4f5e3353c01dc3f1dc3b0eee18ecf2f5aeef01c113b63f7c07092170fc0ee504148ef6f88d49ed3f52e7dcdb1e22daf23ca44a27f272e65c2584b29c51728f634be0a979749c50b014824322a81c53df84530e7b9e9f7c0d7c60d5512724da7b9dc361b29d1b481bee9be12bee93ab6020c46684b03aa11000c4aa181ce148108411061324729a98b73821a1a905edfb242430187fc75f1a9b067b19501d94c1ec7145532c75768aa61a80e414261901c51640031cc05980a80f012116045480883e03f9451b49085c85d041803e43ecc05445b00486bdedf62e969eeae2ef960b2f0000ee9a2270b39e30b07eea2ce030090b072078bf9e507bd78a30f0797ae79a40b2bb299ca116f89bfc90e320924a672be809311961100ebb05e5e1823d1c4793906032443c28cd8c168a0552aa809e50019b3c6a794d61cdc0e170b8b0e5c882b5da1241adc92e311bb5c4924de03663881e0fa7f8fce5c5ab4e0c0a2007c792049c58030c0c9052076056114958157e7d3e7a127ae5a087a137074642c3574a6a13f1740a97e45)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[JP,JQ,JE,JR,JS,JT,JU,JV,JW].getD i JP) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uAa),(uIY),(uCA),(uR),(uA),(uPp),(uJU),(uC8),(uAA),(uGC),(uML),(uBO),(uHg),(uIZ),(uI),(uB0),(uEH),(uBW),(uUx)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 6 4 5
theorem uClN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZAg x23 x22 x30)
 (r3:bZGJ x24 x30 x10 x8)
 (r4:bZx x24 x30 x10 x8)
 (r5:bZBg x24 x12)
 (r6:bZJ0 x25 x22)
 (r7:bZGG x25 x22 x8 x19)
 (r8:bZBt x25 x22 x8 x19)
 (r9:bZBf x26 x25)
 (r10:bZCX x26 x8 x25)
 (r11:bZFC x2 x3 x13)
 (r12:bZAf x18 x14)
 (r13:0<=x5+x4+(-2)*x15)
 (r14:bZFJ x5 x4 x15)
 (r15:bZAf x5 x16)
 (r16:bZC3 x17 x33 x11)
 (r17:0<=x8)
 (r18:0<=x19)
 (r19:bZCB x8 x19 x27 x32)
 (r20:bZAy x30 x27 x17)
 (r21:bZBM x30 x27 x17)
 (r22:0<=x22)
 (r23:bZAz x22 x30)
 (r24:bZE8 x10 x20)
 (r25:bZAt x21 x23)
 (r26:bZDk x32)
 (r27:0<=x0)
 (r28:bZCa x27 x9 x0)
 (r29:bZBM x1 x9 x18)
 (r30:bZCr x27 x17 x8 x2 x12 x1)
 (r31:bZAt x28 x26)
 (r32:bZHR x28 x3)
 (r33:0<=x18)
 (r34:0<=x33)
 (r35:bZJv x5 x20 x8 x2)
 (r36:bZKA x5 x20 x8 x2)
 (r37:bZCR x6 x27 x17 x21 x8 x2)
 (r38:bZBb x6 x27 x17 x21 x8 x2)
 (r39:bZBn x4 x27 x17 x3 x8 x2)
 (r40:bZB3 x4 x27 x17 x3 x8 x2)
 (r41:bZB9 x7 x27 x17 x33 x8 x2)
 (r42:bZAE x6 x4 x7)
 (r43:bZHW x2 x3 x13)
 (r44:bZE8 x14 x29)
 (r45:bZM7 x5 x4 x15 x31)
 (r46:bZDi x5 x16 x6 x31 x7 x17 x33 x11)
 (r47:0<=-1+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r48:bZa x13)
 (r49:bZV x14)
 (r50:bZMl x22 x17 x11 x27 x30)
 (r51:(0<=1+(-1)*x5+(-1)*x27+(-2)*x17+x20+x8+x2+x6+x14+x29+x16\/0<=-2+x5+x27+2*x17+(-1)*x20+(-1)*x8+(-1)*x2+(-1)*x6+(-1)*x14+(-1)*x29+(-1)*x16))
 (r52:bZV x27)
 (r53:(0<=-2+x5+(-1)*x16+(-1)*x20+x2\/0<=1+(-1)*x5+x16+x20+(-1)*x2))
 (r54:(0<=1+x2+4*x13+(-1)*x5+x8+x6+(-1)*x27+(-2)*x17+x15+x29\/0<=-2+(-1)*x2+(-4)*x13+x5+(-1)*x8+(-1)*x6+x27+2*x17+(-1)*x15+(-1)*x29))
 (r55:bZB4 x12)
 (r56:(0<=(-1)*x15+(-1)*x30+x27+2*x17+(-1)*x8+(-2)*x2\/0<=-1+x15+x30+(-1)*x27+(-2)*x17+x8+2*x2))
 (r57:(0<=-1+x15+(-1)*x16+x8+(-2)*x27+(-3)*x17+(-2)*x22+x21+x9+(-2)*x3+x6+3*x2\/0<=(-1)*x15+x16+(-1)*x8+2*x27+3*x17+2*x22+(-1)*x21+(-1)*x9+2*x3+(-1)*x6+(-3)*x2))
 (r58:(0<=(-1)*x22+x2+2*x13+(-1)*x16+x21+x6+x14\/0<=-1+x22+(-1)*x2+(-2)*x13+x16+(-1)*x21+(-1)*x6+(-1)*x14))
 (r59:(0<=(-1)*x10+4*x13+2*x14\/0<=-1+x10+(-4)*x13+(-2)*x14))
 (r60:(0<=(-1)*x27+(-2)*x17+x14\/0<=-1+x27+2*x17+(-1)*x14))
 (r61:bZGm x27 x17)
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (efAA jVPV jVBy (l jVc0) jVVv (l jVVw) jVNT jVc6 (l (q jVjx)) (l jVc7) jVR2 (l jVR1) jVNZ jVVx (l (q (a jVPX jVAe))) jVVy jVVz jVV0 jVBJ jVBe jVV1 jVV2 jVV4 jVCH jVV5 jVKQ (l jVPW) jVKO jVA9 jVJV jVIN jVV6 jVV7 jVNa jVBo jVCZ (l (q (a (a (a jVMz jVl) jVAE) jVBB))) (l (q (a (a (a jVTI jVS) jVAJ) jVBi))) jVV8 jVV9 jVNc jVNd jVWA jVCu jVNe jVWB jVWC (l jVWD) (l jVjw) jVCn jVCw (l (o (q (a (a (a (a jVGV jVg) jVJ) jVm) jVy)) (q (a (a (a (a jVb jVT) jVG) jVX) jVa)))) (l (o (q (a (a (a (a (a (a (a (a (a jVG4 jVm) jVAo) jVS) (v 8)) (v 2)) (v 6)) jVK) jVd) jVc)) (q (a (a (a (a (a (a (a (a (a jVWE jVX) jVAz) jVl) jVA) jVH) jVQ) jVq) jVw) jVr)))) jVOO (l (o (q (a (a (a jVWE jVr) jVl) (v 2))) (q (a (a (a jVG4 jVc) jVS) jVH)))) (l (o (q (a (a (a (a (a (a (a (a jVLt jVDU) jVE) (v 8)) (v 6)) jVm) jVAo) jVM) jVd)) (q (a (a (a (a (a (a (a (a jVM0 jVCr) (v 5)) jVA) jVQ) jVX) jVAz) jVo) jVw)))) jVHi (l (o (q (a (a (a (a (a jVo jVy) jVX) jVAz) jVA) jV8)) (q (a (a (a (a (a jVIb jVa) jVm) jVAo) (v 8)) jV7)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVIb jVr) (v 8)) jVB3) jVGh) jVA4) jVW) (v 9)) jVAV) (v 6)) jVC6)) (q (a (a (a (a (a (a (a (a (a (a jVo jVc) jVA) jVBt) jVFb) jVBI) jVx) jVC) jVAr) jVQ) jVDp)))) (l (o (q (a (a (a (a (a (a jVb (v 2)) jVAT) jVr) jVW) (v 6)) jVK)) (q (a (a (a (a (a (a jVGV jVH) jVAf) jVc) jVx) jVQ) jVq)))) (l (o (q (a (a jVD jVDU) jVAg)) (q (a (a jVDV jVCr) jVAi)))) (l (o (q (a (a jVm jVAo) jVK)) (q (a (a jVKs jVAz) jVq)))) (l (o (q (a jVm jVg)) (q (a jVKs jVT)))))
  (d 46 (bKC 0x60d18846a2010a325ef6f9bf06e0dd37df52a60cbe893f4c2f3c6e318307e990104232a1b83eca889473dbcdf3469377568d4298336ebca93f431924bb807211940c01dd34214e9daa133a64e4c0e8e0f478e7c4000d0807c8ed80984ade2ce380380281f200a145857681206114281103d0252020c389880b1b1091a0088bc003cce3f5f0c4fa9ac8015307b4d2e5778022a64f0122fab50a1a3e3f3381e8f07d8f1e8037a7d6021fc0421f51f8fe73c0fa3e0fdcf1f482983cd413eb82400df0152b9417cfc5dc62f3e5e75a12d85f78f8cac434b632e06189950b81dd902b6164414e600393f50428419ddc390c0c7cbfc3f89e27b3ebc480bfc7c3434c4268443452973f8747129a0708e3e1e71784b19ce70fce75185f40d1f8f873b900d091e9d843f802a6f6280880317aa63dfa3cc60faea138b04b949a34e840b701107c815b01033252021200244e09353104cc33bb9c2ee3261cf8306824001146bf268108f8ba36226920e2cc107671f260f22a40ac50908a62bc54901e1732dc7e6705cc6b42bc0d46a6946bf2340803c20a3c6f1bd98f5acaa688109bae868082142011038249) (bKC 0x268c590c989ec8929e9483ed1a091e43ddbb01120188484029079c3d4274a19811989edc2805a7c127462c9b2a1ecaf5095cc60b7204971c8d3af90391e53c7a20d7bf78e4fac72c51fc8009804735004f2e082e4f014cbb5efb8c9ee338c7e401bcfe5c21fc03b1f008e84e2043fc3e3d0d7bf78e4fac72c51fc800980473d000f2e0f93c0510f008e84e2043fc26993c7dc64fb4b3460d205a67ee9c038ee0921f))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨r15,r16⟩,⟨r17,r18⟩⟩,⟨⟨r19,r20⟩,⟨r21,r22⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,r30⟩⟩⟩⟩⟩,⟨⟨⟨⟨r31,⟨r32,r33⟩⟩,⟨⟨r34,r35⟩,⟨r36,r37⟩⟩⟩,⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨⟨r46,r47⟩,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,r61⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo].getD i JX) (fun i=>[(uP),((fun t=>jU (t%268435456) (t >>> 28))),(uIf),(uGt),(uKm),(uSr),(uCw),(uCx),(uB0),(uOA),(uAd),(uGV),(uAC),(uBg),(uZ7),(uBV),(uJZ),(uA9),(uQ9),(uaH),(uCP),(uQc),(s 3 9 27),(uL7),(uDl),(uDK),(uD),(uJW),(uCQ),(uMf),(uMi),(uFA),(uF3),(uMH),(uLd),(uZb),(uIV),(uP5),(uCX),(uID),(uIB),(uEh),(uHR),(uSZ),(uC8),(uHF),(uAx),(uAB),(uLg),(uAw),(uDs),(uF),(uCT),(uYa),(uEx),(uE2),(uBX),(uP7),(uS5)].getD i (uP)) (uP) 7 5 6
theorem uClO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZIh x23 x22 x30)
 (r3:bZAg x23 x22 x30)
 (r4:0<=x24)
 (r5:bZGJ x24 x30 x10 x8)
 (r6:bZx x24 x30 x10 x8)
 (r7:bZBg x24 x12)
 (r8:bZH7 x25 x22)
 (r9:bZGF x25 x22 x8 x19)
 (r10:bZBa x25 x22 x8 x19)
 (r11:bZBf x26 x25)
 (r12:bZDH x26 x8 x25)
 (r13:bZFC x2 x3 x13)
 (r14:bZAf x18 x14)
 (r15:bZFJ x5 x4 x15)
 (r16:bZAf x5 x16)
 (r17:bZC3 x17 x33 x11)
 (r18:0<=x8)
 (r19:0<=1+x19)
 (r20:bZCB x8 x19 x27 x32)
 (r21:bZAy x30 x27 x17)
 (r22:bZBM x30 x27 x17)
 (r23:0<=x22)
 (r24:bZAz x22 x30)
 (r25:bZIQ x10 x20)
 (r26:bZIx x21 x23)
 (r27:bZDk x32)
 (r28:0<=x0)
 (r29:bZCa x27 x9 x0)
 (r30:bZBM x1 x9 x18)
 (r31:bZCr x27 x17 x8 x2 x12 x1)
 (r32:bZAt x28 x26)
 (r33:bZHR x28 x3)
 (r34:0<=x18)
 (r35:0<=x33)
 (r36:bZES x5 x20 x8 x2)
 (r37:bZDu x5 x20 x8 x2)
 (r38:bZCR x6 x27 x17 x21 x8 x2)
 (r39:bZBb x6 x27 x17 x21 x8 x2)
 (r40:bZBn x4 x27 x17 x3 x8 x2)
 (r41:bZB3 x4 x27 x17 x3 x8 x2)
 (r42:bZB9 x7 x27 x17 x33 x8 x2)
 (r43:bZBs x5 x6)
 (r44:bZBs x6 x5)
 (r45:bZAE x6 x4 x7)
 (r46:bZHW x2 x3 x13)
 (r47:bZE8 x14 x29)
 (r48:bZM7 x5 x4 x15 x31)
 (r49:bZDi x5 x16 x6 x31 x7 x17 x33 x11)
 (r50:0<=-4+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r51:bZV x14)
 (r52:bZV x27)
 (r53:bZFM x9)
 (r54:bZBP x24 x12)
 (r55:(0<=-2+(-1)*x10+(-1)*x24+(-1)*x27+x17\/0<=1+x10+x24+x27+(-1)*x17))
 (r56:(0<=-1+(-1)*x30+x10+x2+x29+(-1)*x31\/0<=x30+(-1)*x10+(-1)*x2+(-1)*x29+x31))
 (r57:(0<=1+(-2)*x30+2*x10+x6+x8+2*x2+2*x29\/0<=-2+2*x30+(-2)*x10+(-1)*x6+(-1)*x8+(-2)*x2+(-2)*x29))
 (r58:bZV x16)
 (r59:(0<=-3+x5+(-2)*x16+2*x10+(-1)*x20+(-1)*x18\/0<=2+(-1)*x5+2*x16+(-2)*x10+x20+x18))
 (r60:bZGS x5 x31 x16)
 (r61:bZDZ x13 x14)
 (r62:bZHS x33 x11 x27)
 (r63:(0<=-2+x22+(-1)*x3+4*x13+(-1)*x15+(-1)*x30+x6+x29\/0<=1+(-1)*x22+x3+(-4)*x13+x15+x30+(-1)*x6+(-1)*x29))
 (r64:(0<=-2+(-1)*x24+x30+(-1)*x8+x12+(-1)*x16+(-1)*x27+(-1)*x17+x9+(-1)*x2\/0<=1+x24+(-1)*x30+x8+(-1)*x12+x16+x27+x17+(-1)*x9+x2))
 (r65:(0<=-1+4*x13+(-1)*x14+x29+(-1)*x22+x10\/0<=(-4)*x13+x14+(-1)*x29+x22+(-1)*x10))
 (r66:(0<=1+x5+(-1)*x4+x15+(-1)*x30+x8+2*x2+(-4)*x13+x14+x29\/0<=-2+(-1)*x5+x4+(-1)*x15+x30+(-1)*x8+(-2)*x2+4*x13+(-1)*x14+(-1)*x29))
 (r67:(0<=x8+(-1)*x27+x10+2*x2+x6+(-1)*x17+x29\/0<=-1+(-1)*x8+x27+(-1)*x10+(-2)*x2+(-1)*x6+x17+(-1)*x29))
 (r68:(0<=-3+(-1)*x15+x10+x21+(-1)*x8+(-1)*x2+x27+x17+(-4)*x13+x14\/0<=2+x15+(-1)*x10+(-1)*x21+x8+x2+(-1)*x27+(-1)*x17+4*x13+(-1)*x14))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 34 (b 17 (b 8 (b 4 (b 2 jVc5 (b 3 (l (q (a jVdA jVa))) (l jVc0))) (b 6 (b 5 jVB5 jVVv) (b 7 (l jVVw) jVNT))) (b 12 (b 10 (b 9 (l (q (a jVdB jVEb))) (l (q (a jVu4 jVh)))) (b 11 (l jVu5) jVR2)) (b 14 (b 13 (l jVu6) jVNZ) (b 15 jVVx (b 16 jVVy jVVz))))) (b 25 (b 21 (b 19 (b 18 jVV0 jVBJ) (b 20 jVK6 jVV1)) (b 23 (b 22 jVV2 jVV4) (b 24 jVCH jVV5))) (b 29 (b 27 (b 26 jVPY jVVg) (b 28 jVKO jVA9)) (b 31 (b 30 jVJV jVIN) (b 32 jVV6 (b 33 jVV7 jVNa)))))) (b 51 (b 42 (b 38 (b 36 (b 35 jVBo jVCZ) (b 37 jVI7 jVNb)) (b 40 (b 39 jVV8 jVV9) (b 41 jVNc jVNd))) (b 46 (b 44 (b 43 jVWA jVEr) (b 45 jVDI jVCu)) (b 48 (b 47 jVNe jVWB) (b 49 jVWC (b 50 (l jVWD) (l jVu7)))))) (b 60 (b 55 (b 53 (b 52 jVCw jVOO) (b 54 (l jVdC) (l jVc3))) (b 57 (b 56 (l (o (q (a (a (a jVZc jVp) jVm) jVT)) (q (a (a (a jVLy jVf) jVX) jVg)))) (l (o (q (a (a (a (a jVJN jVB) (v 2)) jVd) jV1)) (q (a (a (a jVWG jVH) jVw) jVt))))) (b 58 (l (o (q (a (a (a (a (a (a (k 1) jVCE) jVAG) (v 6)) (v 8)) jV7) jVBu)) (q (a (a (a (a (a (a jVAc jVBf) jVAA) jVQ) jVA) jV8) jVCI)))) (b 59 jVFa (l (o (q (a (a (a (a jVdD jVAn) jVAG) jVl) jVn)) (q (a (a (a (a jVR3 jVAj) jVAA) jVS) jVZ)))))))) (b 64 (b 62 (b 61 (l jVu8) (l (o (q (a jVk jVK)) (q (a jVEt jVq))))) (b 63 (l (o (q (a (a jVGo jVJ) jVm)) (q (a (a jV0 jVG) jVX)))) (l (o (q (a (a (a (a (a (a jVJ6 jVP) jVDU) jVo) jVy) (v 6)) jVd)) (q (a (a (a (a (a (a jVH6 (v 3)) jVCr) jVM) jVa) jVQ) jVw)))))) (b 66 (b 65 (l (o (q (a (a (a (a (a (a (a (a (a jVAc jVp) jVa) jVA) jVI) jVr) jVm) jVg) (v 9)) jVH)) (q (a (a (a (a (a (a (a (a jVGl jVy) (v 8)) jVN) jVc) jVX) jVT) jVC) (v 2))))) (l (o (q (a (a (a (a (a jV2 jVDU) jVq) jVd) jVb) jVB)) (q (a (a (a (a jVCr jVK) jVw) jVO) jVD))))) (b 67 (l (o (q (a (a (a (a (a (a (a (a (a (k 1) (v 5)) jVY) jVM) jVy) (v 8)) jV7) jVCr) jVK) jVd)) (q (a (a (a (a (a (a (a (a (a jVAc jVE) (v 4)) jVo) jVa) jVA) jV8) jVDU) jVq) jVw)))) (b 68 (l (o (q (a (a (a (a (a (a (v 8) jVm) jVB) jV7) (v 6)) jVg) jVd)) (q (a (a (a (a (a (a jVCp jVX) jVD) jV8) jVQ) jVT) jVw)))) (l (o (q (a (a (a (a (a (a (a (a (a jVAa jVo) jVB) jVW) jVA) jVH) jVX) jVT) jVCr) jVK)) (q (a (a (a (a (a (a (a (a (a (k 2) jVM) jVD) jVx) (v 8)) (v 2)) jVm) jVg) jVDU) jVq)))))))))))
  (d 49 (d 43 (bKD 0xb4d8dcf018e908e4cc0cd50c59c80660835a8f28f00f821b09f2a380fb3e6da53785b84a94b429f8a5384136fc1e6391f9bcce1775a07e5d0986837af91603c3780bdc9059e54e2acf0479179e00697e058578bc3621031bd0643060bc95033301806032cc02043628130180c63a8603d5b830cf58a8267b0ac22d86620c8299840a6a8278982604812a0027241fbb1684eff8b8e20502040090d8a00f17eb1934751cb8b85a59b82947568fa914c8f93968e4d8b3a9140d15f1a6353916d2ba53463485ce042abae96fa2a3c013a9daa119819c8eebb5249283cb152b8e8661a0d0d4b01a4f5d7e4506874d30528649f5fa23c39c7e0474779b898e2e17212c586e8e498617562171bb6422249b0ed2e0418ff5889129cd7319c3f11e474fc2357d473e44a909e488d52d9123ccc277ed27d004247afdcfdf1a9eaf1f8bcd657899ee7e34896c9248cd4205a3d1ffd4b786e876606842eba6dc67de56570df635182ca28c11ae8844b2383cb4c91192db24125959808311991141fb3cdc5ab1e2359426397427104a9bd7ea0111fe107af6db9bf2d27ae51c70eb44175cc1933094aea1cbb6a1499bc333bbf3a5ab0e1ca9382b65c052ac5876ebd278446f02948123b5e0481e6d8c85018180b1010c801433996678747a18140ab10018ec0d0455f747c34f5401544b3c300464c104683c20078fc63b5f190f7a2198028b69e980230f0903080c98520f1090287e0140a2a12a140a2130c0608044630c564100c86c8a600d0be3f9cf98c8fb2797000783cc6b4793e6022c65f01395c8bc29537bc92613b2247c89428811bb36a8c882249ec0564f5f41f6f108873484470b0494162be00609a120941ee030fc345144506df8463e9f4d084523e086f087a8980408627c02b239ccbf4db97fe6384be4707bd33ee7f4052e0b8d903129f66e5a5c5727276051c90a0860f7e1a246053eb9e2e2f64f07ae00d9e166720555c5e08ac241fbeb9e2e2f64f07ae00d9e16274bab8bc1158463717c5eaf5baecd762f0599d3ce334b9e582cd9b1a8d4667989dc5b307012150f41ef43028147a737bc91253b24e44a14408dd9b53a841124f602817bf3de448ec9c4b80dcc98d417c034271814fe2eff1c9f18e4f8e92001b2a913c004d9e084e540a43efe2eff1c9f18e4f8e92001b2ae2649b3c109ca81385dfd67dc39f061c9b87448001ba344c0e8f05f4018848482d07a52048ed781207025f) (bKD 0x199b1d1f8316a181a10542ddc7c797841b555052681546f181e52f5254f121047020a484c3607aa477967b6b652222b2aa334aa796160a0ab6004aaed922ef973722030090c87c0f885a386c29184734860346c483ed7b8006025241183d48d5a6e8606788480a5c51c38e541eb0a01133108dc58f22602091b0005d780be6e6f7eb19b9978d8fcfad87b4af9f8c21188c24f57dc63d70f7f51c481bcbc4d9e3b910716d510518159173de4701e93bc4235a35b3826582fa5dc98267095a25a85126b0030cd090580f4d711b38f5a34484299e91bd78f12dd180bcf0959e5a9b7cc60b0f7d427412e52e5c684ab0100ddf8f48f3c4c41e654a4d0a7e28a7081b1f1a6c2553a51af030280c5431b7e11583fb001278017e3089c3e100185a7d601547cc4c5bb960d583660519b160c5b4082c0208b83413d40062d127cf3e24c228f0f478e7c4000d0807c0ed80b920510f2ab1fb7d1f1867a64d97000e3861a68d93e30081fcbb01491c7f3ef8c311eb4c9200616f4cb0043c34c0228391705a68b2ff8da49692c3f891b5b2513421b21012f10511c8caf0484dc51440ddff0c194778e5ffbb4a067370b10a84867c20884fb45a160b1f002162b36185bfed5e26a810623342483d4778e5ffbb4ce67370b10a84867c20884fb45a160b0b4780116958da2d3c30b7fdabc4a7020c46745007946784fc74784bb0b00f020d4d200c298b4fdca9a771709ab845d8406ef7332fa6d97fcc612f230e937c20804f70204489c6e55f7227409312120e01fc8ad1f4eba88d6388608b8037495e04b11e359e5791cefc1e18bbdfbde30d3d50054334b1cb00464c1046840220795431b7cc48eda0883d04bb15b8a14114da6534028c8cb05c0f12283034bb9b7c2c3c4c3db4174909b450e50a5d4254e8814b9d08309a4dbe31471cfa4538147a4575e8914028c90884e0f18144b36f84982c3f6090802e82dea91a80236a2c09dbe844e74c0066b99024d)) (d 55 Jg (d 51 JX (d 65 (bKD 0xc30f4190cf90452f4fd5df3d7c769d1d962684b9b1224488b58018848442c07ac08adbe7ec429190e202826284ce026183faf7a75ec7be71cf27d71fcf83d120010756d1243012e9e19f20ac0a525315f3e19ed5464a09593491e2e234a26490404f9f7f3bf3191f6758fc8018c2101c98000d0f3011212f80af2ef5ad0f01818591898da580408091a9144020c79e3bfd664c3b9331523ccf209261060a408109b6915603945098660f7213b8f738d1e79c17bc822e58325e963190a474e84607189950c41ef913360cd8b1c9c1020c3a20ae1da1ac344a2269590a118918217f0c82dd4365202221824141050ced6c46180c0c2c8c4c6d2c04268d4c42222115de12215860513e47eeff09e93c38fd998fb8f40413497935c9121c5326f1050ac35b793e47eeff09e93c38fd998fb8f40413497923c90904ba64de20a1586d6f9a6fde9ce8984818f6898494959993031349896f921220263d2c3330decf98e5ddf68a389673b28465b34353dc7c24371c714723ce00e4142c1b03c31f158e8779c72f8d11cb0d01c8d71160991cb2f5e8026afb98631115836418890623808c404a10880c47008aaeacc02bd80e070c81846070b018430746822c6070b2f4615d3c6b47020414682141231c8b24240830949822a3ab4c8ddc793132ae1d144c9c25104d1f460ac847ccad19414f52c066f77c72e0d0d4c2f465e697a78c0005bf5ec3c1444a34200788028f00e0f0b0c41e270847d2d0582c0c9ea5304f3f623f) (bKD 0x42362d3839352b43034834625e3c70e50d15205012128e050f01ee448a7844605bd7885b154c42baa1776c04a11cfc0942c18189ea3f921a8a2823d33e039050b0680f060c862ce4033005a947947807c10994f951c07d9e66c375c1049a512e024fa304d041297e08025241383ce8a8ae0224201042c109120454434cae18411788dd9eee16610ba784a4397c6894d5f1eb33408c7e0c4f1bc618af320f5411832136f88b00ef3e29f8db88d3ae238dbd71ca38b9cf92ed2aab0820ae7b32a05c470c6043c060c164c263c96020502340ca453008aeec08780c182c984c792c080a049948a201063c1a18a186df39452cd2aa090a8e022781f495f11b0250bb4182fde3cf0a242d922d2991e8829f424b194081029b765e063c730bf72e90e45f4964c8a29266606019b6b98a620720a120b81e6419a9b1e91cf9e6cc34d38a8f9e0980e001b68a48144284c2707ad064fbe8aa387c4e3f13952b5385576ab3e8ab06251455ae18607e2efd4c622079bf13efa2a8e1f138fc4e54ad4e155daacfa2ac18945756b86001f8bbf531a80f37e726fd698c50b9414cd08d2cf818309b080000c95f930166dcc9b3cdc59843c47e5098e5d09c412a4f6fa80467f6233)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8].getD i Jp) (fun i=>[(uMS),(uPw),(uWo),(uSr),(uPx),(uJ),(uJg),((fun t=>jU (t%268435456) (t >>> 28))),(uS5),(uaz),(uEB),(uMf),(uBb),(uFA),(uAC),(uF2),(uF1),(s 3 11 25),(uBP),(uQu),(uOP),(s 4 10 15),(s 3 10 22),(uZ6),(uBW),(uQv),(uIB),(uGy),(s 4 6 13),(uCx),(uJf),(uR8),(uHd),(uBg),(uDQ),(uCG),(uD),(uHS),(uYs),(uCP),(uDx),(uHF),(uEf),(uAo),(uNH),(uAX),(uKu),(s 4 11 20),(uS8),(uDK),(uCD),(s 3 12 24),(s 3 10 23),(uK3),(uVQ),(uCB),(uVM),(ua5),(uU6),(uKy),(uAG)].getD i (uMS)) (uMS) 7 5 6
theorem uClP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZAg x23 x22 x30)
 (r3:0<=x24)
 (r4:bZGJ x24 x30 x10 x8)
 (r5:bZx x24 x30 x10 x8)
 (r6:bZBg x24 x12)
 (r7:bZH7 x25 x22)
 (r8:bZGF x25 x22 x8 x19)
 (r9:bZBa x25 x22 x8 x19)
 (r10:bZJk x26 x8)
 (r11:bZBf x26 x25)
 (r12:bZDH x26 x8 x25)
 (r13:bZFC x2 x3 x13)
 (r14:bZAf x18 x14)
 (r15:bZFJ x5 x4 x15)
 (r16:bZDj x5 x16)
 (r17:bZAf x5 x16)
 (r18:bZAy x17 x33 x11)
 (r19:bZC3 x17 x33 x11)
 (r20:0<=x8)
 (r21:0<=1+x19)
 (r22:bZCB x8 x19 x27 x32)
 (r23:bZAy x30 x27 x17)
 (r24:bZBM x30 x27 x17)
 (r25:0<=x22)
 (r26:bZAz x22 x30)
 (r27:bZIQ x10 x20)
 (r28:bZIx x21 x23)
 (r29:bZDk x32)
 (r30:0<=x0)
 (r31:bZCa x27 x9 x0)
 (r32:bZBM x1 x9 x18)
 (r33:bZCJ x30 x22 x10 x8 x2)
 (r34:bZCr x27 x17 x8 x2 x12 x1)
 (r35:bZAt x28 x26)
 (r36:bZHR x28 x3)
 (r37:0<=x18)
 (r38:0<=x33)
 (r39:bZES x5 x20 x8 x2)
 (r40:bZDu x5 x20 x8 x2)
 (r41:bZCR x6 x27 x17 x21 x8 x2)
 (r42:bZBb x6 x27 x17 x21 x8 x2)
 (r43:bZBn x4 x27 x17 x3 x8 x2)
 (r44:bZB3 x4 x27 x17 x3 x8 x2)
 (r45:bZB9 x7 x27 x17 x33 x8 x2)
 (r46:bZBs x5 x6)
 (r47:bZAE x6 x4 x7)
 (r48:bZHW x2 x3 x13)
 (r49:bZE8 x14 x29)
 (r50:bZM7 x5 x4 x15 x31)
 (r51:bZDi x5 x16 x6 x31 x7 x17 x33 x11)
 (r52:0<=-4+(-1)*x20+x21+x2+(-1)*x31+(-2)*x29)
 (r53:bZV x14)
 (r54:bZBP x27 x9)
 (r55:bZBP x24 x12)
 (r56:bZHS x27 x30 x17)
 (r57:bZIb x5 x15 x8 x14)
 (r58:bZV x16)
 (r59:(0<=2*x5+(-1)*x20+2*x8+4*x2+(-1)*x13\/0<=-1+(-2)*x5+x20+(-2)*x8+(-4)*x2+x13))
 (r60:bZGS x5 x31 x16)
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
 (r71:bZHy x23 x2 x14)
 (r72:(0<=3+(-1)*x26+(-1)*x8+(-1)*x3+(-2)*x2+(-1)*x6+x27+2*x17+(-1)*x21+(-1)*x4+x15+x29\/0<=-4+x26+x8+x3+2*x2+x6+(-1)*x27+(-2)*x17+x21+x4+(-1)*x15+(-1)*x29))
 (r73:(0<=1+x8+2*x2+x6+(-1)*x4+(-4)*x13+x15+x29\/0<=-2+(-1)*x8+(-2)*x2+(-1)*x6+x4+4*x13+(-1)*x15+(-1)*x29))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 37 (b 18 (b 9 (b 4 jVu3 (b 6 (b 5 jVVv (l jVVw)) (b 7 jVNT (b 8 (l (q (a jVdB jVEb))) (l (q (a jVu4 jVh))))))) (b 13 (b 11 (b 10 (l jVu5) (l (q (a jVMK jVA)))) (b 12 jVR2 (l jVu6))) (b 15 (b 14 jVNZ jVVx) (b 16 jVVy (b 17 jVc8 jVVz))))) (b 27 (b 22 (b 20 (b 19 (l (q (a (a jVT jV4) jVAD))) jVV0) (b 21 jVBJ jVK6)) (b 24 (b 23 jVV1 jVV2) (b 25 jVV4 (b 26 jVCH jVV5)))) (b 32 (b 29 (b 28 jVPY jVVg) (b 30 jVKO (b 31 jVA9 jVJV))) (b 34 (b 33 jVIN (l (o (q (a jVRP jVD)) (q (a (a (a jVIf jVb) jVA) jV8))))) (b 35 jVV6 (b 36 jVV7 jVNa)))))) (b 55 (b 46 (b 41 (b 39 (b 38 jVBo jVCZ) (b 40 jVI7 jVNb)) (b 43 (b 42 jVV8 jVV9) (b 44 jVNc (b 45 jVNd jVWA)))) (b 50 (b 48 (b 47 jVEr jVCu) (b 49 jVNe jVWB)) (b 52 (b 51 jVWC (l jVWD)) (b 53 (l jVu7) (b 54 jVCw (l (o (q (a jVGC (v 9))) (q (a jVX jVC))))))))) (b 64 (b 59 (b 57 (b 56 (l jVc3) (l (o (q (a (a jVGC jVy) jVg)) (q (a (a jVX jVa) jVT))))) (b 58 (l (o (q (a (a (a jVEJ jVo) jVA) jVK)) (q (a (a (a jVE jVM) (v 8)) jVq)))) jVFa)) (b 61 (b 60 (l (o (q (a jVu1 jVk)) (q (a (a (a (a (a jV2 jVAv) jVS) jVAJ) jVBi) jVL)))) (l jVu8)) (b 62 (l (o (q (a (a jVAT jVg) jVG)) (q (a (a jVdE jVT) jVJ)))) (b 63 (l (o (q (a (a (a (v 3) jVDU) jVB) jVd)) (q (a (a (a jVHV jVCr) jVD) jVw)))) (l (o (q (a (a (a (a (a (a (a jVDx jVB) jVP) jVE) jVAf) jVK) jVd) jVc)) (q (a (a (a (a (a (a (a jVO jVD) (v 3)) (v 5)) jVAT) jVq) jVw) jVr)))))))) (b 69 (b 66 (b 65 (l (o (q (a (a (a (a (a jV2 jVAA) jVp) jVa) jVB3) jVAo)) (q (a (a (a (a jVAG jVf) jVy) jVBt) jVAz)))) (l (o (q (a (a (a jVAc jVm) jVg) jVP)) (q (a (a jVEw jVT) (v 3)))))) (b 67 (l (o (q (a (a (a jVG7 jV4) jVJ) jVCE)) (q (a (a (a jVg jV0) jVG) jVBf)))) (b 68 (l (o (q (a (a (a (a jVCp jVm) jVg) jVn) jV1)) (q (a (a (a (a (v 8) jVX) jVT) jVZ) jVt)))) (l (o (q (a (a (a (a (a (a (v 5) jVr) jV4) (v 2)) jVK) jVy) jVL)) (q (a (a (a (a (a (a jVFc jVc) jV0) jVH) jVq) jVa) jVk))))))) (b 71 (b 70 (l (o (q (a (a (a (a (a (a (a (a jVHq jVA8) jVo) jVr) jVm) jVg) (v 2)) jVCr) jVd)) (q (a (a (a (a (a (a (a (a jVK jVAv) jVM) jVc) jVX) jVT) jVH) jVDU) jVw)))) (l (o (q (a (a (a (a (a jVAa jVq) jVm) jVg) jVb) jVW)) (q (a (a (a (a (a (k 2) jVK) jVX) jVT) jVO) jVx))))) (b 72 (l (o (q (a (a jVR (v 2)) jVK)) (q (a (a jVGA jVH) jVq)))) (b 73 (l (o (q (a (a (a (a (a (a (a (a (a (a jVMD jVA) jVP) jV8) jVQ) jVX) jVAz) jVx) jVY) jVM) jVd)) (q (a (a (a (a (a (a (a (a (a (a jVUQ (v 8)) (v 3)) jV7) (v 6)) jVm) jVAo) jVW) (v 4)) jVo) jVw)))) (l (o (q (a (a (a (a (a (a jVJZ jV7) (v 6)) jVY) jVCr) jVM) jVd)) (q (a (a (a (a (a (a jVWH jV8) jVQ) (v 4)) jVDU) jVo) jVw)))))))))))
  (d 46 (d 47 (d 53 Jp (d 51 (bKE 0x6e187874127204166c18fc70bdb0be893028bcb425290172f25dcb932d4940bcbe4504818340204810181f010283381e14342484d204724889c2f2bb93f3b0517e8be9ccfe12e0be6c25e99ef27c25e35eb0b03938181a2be3b62fa30f0b16563ce996e0904f3ee73b8987889d5de989d0d08670852a056cf8f1128fd354051119c0dc7fe3cfd71fde79f0be9f9e6e79433c811fd0a6cdb9b448919581891c7a511d1648311a759654588f7f616470104284c271fbb213e053f1d32a7df5410aec3e089f882280284128014dc4b80144fa9d00a323361a8fcac8f021b9f62527539f0c94aa0415f1af3e1c674888508ec05e371fde3cbce781f381f3c9ce60cf411fa29173f93179248e80bc5eec24fae79123b1f14fc03f2e051f044700e89de1c9cf24494ec8f91291c408fd9b55a3c41224760290f891ae4e808f0371dc273f3c1be7706fcce698262898802316e0bb16abc64781465216e4bb01f05c6bc111aecfae79123b1f14fc03f32651f05f00e03c49fa7c30c1f4b9edce78fc3232613139ee6653d99850070a31) (bKE 0x78701884047a17a4c58f11ac511ca28761a90ca10119d041040bceacc06460c57e246b6dbc6808b7624024bf81404204a6a7ea2a983400c43426180fd0a461f40340d168cd21ad81060190d068340311ac361801a07869340365b9a91f4bc12c2297690211c3b8490394188d08fb92495c0408d088683f6529b4034031689500cc9036d6330c52179620955e961011d6d9fc78189f92f2625e3448d4158430603595153c47002e53bd76d1f047071479379389bc7c4c6d06b0c383c0fb351a9e31e00689f4a85c02a08553e3ca9c81953551b195521859cc8a4d99ab65a202a4bc20c0978144aece80746593a52232d0e91d378428055398c84e4219bc4aec29053282508500888ff01498da10108e7284a9473a2124276082805a771909d83b3b098d82a056504a10a01111e6e8fd3f832c300998108f98892000a3351a118feb5d73f1b821b5a4c6e249c734593f1aaba6a402643824240413105f5ca1455b0145180c48c13987462708665c031094985c3f1218274d9b7c639e3fa680e6085f18214dc177a23e288e00acff38404a444040824050580a1dc6623ee6e5e12c3da973cf779141de328302b9f005477966ca0aa28c7203a378c2e09e52d8d80c1821b110610320d5b027d6b00c098a5e963a89a26936040090a8843f4b0108a529c74d30ec181603418102b002e674231))) (bKE 0x211b1a9b9e0122a51b9b9b08580aee9d085910d46024139f200013006515c9270328fb84005462c493357ac4aa51b8834e940c50ea303a4c00094857ce64ec063171fdc4dcd07c7cd4354a96225cf1d35007e1f0d18b1a9f7c90504c309529822653181481468001e65e1f7480a024301a8fc7f7137341f1f350d56a589b3c74d81d83890fc000380a88c6439848622cfa838ff569c37e5caca34689d2a578287c97060fa2aeb5e48a2ac0b9ee85c21a2868f37b85a87dc1e61488e9cf232f559ec0227790b49a6a24da6b228369028e70a2dbcd4141427891504ead14255454fc882cd3a7154f52f1200c5be334360c184022c141562cc9b3a485cb2241135d0c0330548f6edbf1c477d2723ce48c78cca1330663daae4b83109090603f04426313bb4bc12c12c5c12ec96a445023c5a480aee06474b0ba7c4a43900e19e628abcbc4a128a5dca491c685a24129a071b7a2490b2010634221a0fd48d36e33e9b601c09c20c810ad89f34deb118d8a195ab1bd340bd8e140ad1fb9d10569a1c001e70408a8a0647e2d)) (d 56 Jx (d 54 J0 (d 53 Jp (d 55 Jq (d 58 (uD 0x12de31) (d 66 Jy (d 71 (uHS 0x1c5021410a2ab4f116c1) (d 72 (uYs 0xf9fe1c68b0e0870238108d94c80) (d 61 (bKE 0x48617a2a21d93fb87c658e78e3a6a6e73045cb6405eec89c8826c7c2064654321fb3027fdfb9c67cd8cbad3a73005809c4418c05ec050d23e030c4cc0643fffbf738cf9b1975a74e600b01384e3180bd80a1a47c06189980c87e0979b3a6940293d5a17b1a02222f77a1e8aa1e455140537a01a50a13e852e8888aac0a429bd04d2814723362a8fc41b59a10113e0998285019ed86c4d9e91440236b8d8d810422b1505302211b5cec020c466c4a1f8a562f9e4e984d265755aac2e978496eb3a01755b3e6caa33a065c7cfbefe12ace5094ae8047841f002789ca04270977efc9d1dfa799f23cc7840f4a3cf2672dc928f1e03c7da4289a34be3d7cd192f08c97c8c1bc90168242e280fe21f1d87f73e6703d1e6879a77427d09d6be712c8da025dbb30232a687f9708c2351ec11c2284ed42d8884204a2329a83c52d88a4206daf6c914cedfe1b9fc7f27fe363fa7e4313468d035b7e3c1b81fa1a98d4dc0d435b7e7c00a391991307e084f39c4bfe79adbecbce8913cc65765e77e679b501d1f6440c2ccbccfcd7125f32f9b501cd1e4168132e298fc94c6035210901902c2302819364195340d62c2a18acd52c8d2358b15e03ad3ed3a4f1b5e713c46b2ff9753c6236a71e88223f243f3fd5d2ffcc90f95d278f849c90b08c3f3838c4264664520381380821a838c07012518c120820f13070154266554108058a6610df1233ecc0905e823c3e14f4a289e708b43310f0410bc99c457920078264d2a057975e597264ce1d895ab8a8de7029253e574aeb208f1ebe7e3f47f09e4e1f1b9dc162f5fd85c262b3b21c6e08041a13641a61d8c42f139b34f0b2707cf20c8be0f3ba4e950506055d16059b6e080a4044e5f4abe578169db920209367786aafca4e7310244d87a342b4129339729d24811bbf1c89448a00c89907080c418991912705202445e44c4e08900d270836bfb3020c7ff7c2e1757c82f0b429d00b80585412e40086be04362d2a0617782303687a1befe371f87e27fbfc9f337c8c0333e1f8c60fabb60310cdd8fe0126342a208fdebc2f0c027577f7f3e5e6f0cf57eafc0ce68117f48041b0c621937975fd99bc20903619c4041890c88e3f1ab8f7e7c2348c4f51d470927808f5046c825045235d1e2748ccb1b24940eedf10084ff627e0d3acd3b5f0a1dde143d9e67a4e4c9e10046c8dc2532894ebcf5bc930cc2e3d72646e929816723342b8fc7e6cff9348d2767c28ed50a3dfe7fa7e4312fe8d034de304e52723f2ffd552dc0d4f8c93904ab39e3cfeda7df78595827a4f49e1cecacc7d0002329853263dc49e7cccec41987b5f7c187e0a763ae5da38685010230499024f10a020484092c8a017486028abb9320935f73727cf0bedc39de8f98c132f2a851385c8c875c0c78c99552881bd3da950462bc30341e9d4e2adbb7910a427453b49a40c704c053d7da3a480156a80e20038d9e7b01062432240fc55b718a44f798342f1bba7401e4a1ba000fa552b7a98ac097a5034a38c0d59edce630787b8fc69400f96a9cf841bc9604b3fd5e91271c70e347971ee1d121027e8d27d429ccd00a5ee5d) (bKE 0x6692045e9baf3dfbcc65753a109d10241010841e7ace24812f9e4c5787e5e92049b262c9023b21055778fb472c6b21cee7b8b2bcca39623a244a02f4ef2d46b23d36c48a7e03944cc8823f39efde5ea684e93c809dccb9c1728a60609cdb342f2be5e8780cbbe3b3ece2303cce0236d0021ca31ab84701075df6facf38e3961db800c8d90601422838201f9be7bd1e93f68f2b279544aaf502808000537a6c7eaf51680414d0986e3f8b240830257ecafcff3ed3742f62f6a6e3e7de6e458dd8edb4748b4a917af6bdebb5db6b4a76821f3c7ebae173c1ad264813507dd264d1126a3c014668482a1f9053afef802513ba4220b5d3409a68a051b84690fc81f40840a4f8162038090b0803f9314118c9498a29)))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨r46,r47⟩,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩⟩,⟨⟨⟨⟨r55,r56⟩,⟨r57,r58⟩⟩,⟨⟨r59,r60⟩,⟨r61,⟨r62,r63⟩⟩⟩⟩,⟨⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩,⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcT {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zsec zth zw zy zyy:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r29:(zg1>=0))
 (r42:(zyy>=0))
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r62:(((zR-zT)%8)=0))
 (r65:((zg1-(zg1%2))<=zsec))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 :0<=((((((0+(1*zk))+((-1)*zl))+(3*zi))+((-1)*zR))+(1*zw))+(2*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let zdq0:ℤ:=((1+zm)/2)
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
   om22
   om33
   om28
   om15
   om16
   om137
   om138
   om205
   om139
   om39
   om0
   om79
   om0
   om24
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (om17 r22)
   (om206 r23)
   (om141 r23)
   (om12 r24)
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om29 r49)
   (om48 r62)
   (om155 r65)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
   om716
   om580
   om8
   om689
   (by clear * -;omega)
   om135
   om109
   om265
   om154
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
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
   om41
   om22
   om33
   om28
   om15
   om16
   om85
   om75
   om100
   om76
   om39
   om0
   om79
   om2
   om0
   om24
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om48 r62)
   (om155 r65)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om135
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
 .let zdq0:ℤ:=((1+zm)/2)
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
   om41
   om22
   om28
   om15
   om16
   om85
   om88
   om75
   om100
   om76
   om39
   om0
   om285
   om79
   om0
   om24
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om29 r49)
   (om48 r62)
   (om155 r65)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
   om109
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om480
 .let zdq0:ℤ:=((1+zm)/2)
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
   om41
   om43
   om22
   om33
   om28
   om15
   om16
   om70
   om80
   om62
   om89
   om63
   om39
   om0
   om79
   om0
   om24
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om55 r48)
   (om29 r49)
   (om48 r62)
   (om155 r65)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
   om6
   om8
   om267
   om135
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   om570
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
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
   om41
   om22
   om33
   om28
   om15
   om16
   om70
   om80
   om62
   om97
   om89
   om63
   om39
   om0
   om79
   om2
   om0
   om60
   om24
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   (om3 r14)
   r15
   (om9 r18)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om29 r49)
   (om48 r62)
   (om155 r65)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
   om6
   om404
   om135
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   om570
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
