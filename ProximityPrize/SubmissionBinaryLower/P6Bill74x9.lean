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
private abbrev JA:=(s 4 6 7 0x239d85d7410)
private abbrev JB:=(uOw 0x301364d183078c9895)
private abbrev JC:=(s 3 6 12 0x91150f20b20828d251)
private abbrev JD:=(uKB 0x4422510922469897)
private abbrev JE:=(uB6 0x1110a3464512260e12b1)
private abbrev JF:=(s 3 7 15 0x1861416266040204d42e4300a29)
private abbrev JG:=(jU 4262412 0x1e9c5c9ccc015c5c00b)
private abbrev JH:=(jU 4262287 0x7bbdb65cd376007de9660d)
private abbrev JI:=(uD 0x179030)
private abbrev JJ:=(uEg 0x814e40101546424040121542)
private abbrev JK:=(s 3 7 19 0x10a0c040451934480408491912040286a2)
private abbrev JL:=(uDl 0x7cf4d19347e1e6001d5e319c082fa)
private abbrev JM:=(uBb 0x206c0601990444338d042e0)
private abbrev JN:=(uAC 0x8380804544234760f362)
private abbrev JO:=(uEg 0xb3309036422434321a3911a0)
private abbrev JP:=(uFI 0x6641815484ca124164ca2)
private abbrev JQ:=(uBb 0x206c060184c882260d042e0)
private abbrev JR:=(uDf 0x3e82b)
private abbrev JS:=(uDf 0x3d86b)
private abbrev JT:=(uOw 0x21ad4e888902059610)
private abbrev JU:=(uFI 0x970e0a04a88b26204e713)
private abbrev JV:=(jU 3185291 0x3d394739ceb384af0)
private abbrev JW:=(uBH 0x3049a4814b2)
private abbrev JX:=(uAQ 0x895220292a67)
private abbrev JY:=(uCc 0xa33d52040a1520)
private abbrev JZ:=(uBa 0x23d)
private abbrev Ja:=(uP 0x407e9d5af)
private abbrev Jb:=(uBa 0x23c)
private abbrev Jc:=(d 12 Jb (d 40 (uNf 0xf3f01063100a6ae3f1c667) (uA6 0x9f0d01042450a120491b34e4d0ac)))
private abbrev Jd:=(uA6 0x990a22042549a2410d120470d523)
private abbrev Je:=(uA6 0x8f0e42042549a2410d120470d523)
private abbrev Jf:=(uA6 0x8b026a042549a2410d120470d523)
private abbrev Jg:=(uA6 0x87027a042549a2410d120470d523)
private abbrev Jh:=(uL6 0x70e1e9e1128e5077284ddcaf3)
private abbrev Ji:=(uNf 0x74f4f6909d389ba0162eae3)
private abbrev Jj:=(uAC 0x50444a22872020282a20)
private abbrev Jk:=(uBa 0x25c)
private abbrev Jl:=(uW 0x924d412544202024432a20)
private abbrev Jm:=(uR 0x814080264226273520)
private abbrev Jn:=(d 40 (d 15 (d 65 (d 13 JZ (d 53 JT JU)) (jU 3185292 0x7a70cc739ceb094bf0)) Jk) Jm)
private abbrev Jo:=(d 10 (d 12 (d 68 (d 15 Jk (d 11 JR Jl)) (d 14 Jb (d 71 (d 40 Ji Jm) (d 15 Jk (uNf 0x1ebdd4414152549ba94bf0))))) Jn) (d 12 (d 68 (d 15 Jk (d 11 JR Jl)) (d 14 Jb (d 71 (d 40 Ji Jm) (d 15 Jk (uYK 0xf6dd9089944ea475533))))) Jn))
private abbrev Jp:=(uL 0x2469)
private abbrev Jq:=(jU 4266636 0x3c687c00134cb4c020b3)
private abbrev Jr:=(jU 3185546 0x1ed789492a4ad1877)
private abbrev Js:=(jU 4266897 0x7d9ef38a1a25a60001847cb4c020b3)
private abbrev Jt:=(d 138 Jr Js)
private abbrev Ju:=(d 138 (d 45 (uL 0x3e6d) Jr) Js)
private abbrev Jv:=(d 138 (d 45 (s 6 8 13 0x754341898f44418a424447834e) Jr) Js)
private abbrev Jw:=(uMD 0x787ffbd239a7a6000191f1c34c020b3)
private abbrev Jx:=(uYQ 0x783e20a20e2922a2e)
private abbrev Jy:=(d 15 Jq Js)
private abbrev Jz:=(uAA 0x58802135332121)
private abbrev J0:=(d 45 Jz (d 138 Jr Jy))
private abbrev J1:=(d 45 (uBH 0x2bc042d5232) Jr)
private abbrev J2:=(s 3 6 11 0x20954364868af79ab)
private abbrev J3:=(uDa 0x19828d5a04c91ba02449120)
private abbrev J4:=(s 2 6 11 0x1114441044c8841d0)
private abbrev J5:=(s 3 4 2 0x8e)
private abbrev J6:=(s 2 5 13 0x18810842c255210f0)
private abbrev J7:=(s 2 5 13 0x18810842c254290f0)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH].getD i JA) (fun i=>[(uD),(s 3 6 9),(uB6),(s 4 7 8),(s 3 6 8),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 7 17),(s 2 8 22),(s 4 7 5),(s 3 7 14),(s 3 6 15),(s 2 8 23),(s 3 7 11),(s 3 6 14),(s 3 6 13),(s 3 7 13),(s 3 8 14),(s 3 6 18),(s 3 5 13),(s 3 8 16),(s 2 6 17),(s 3 5 12)].getD i (uD)) (uD) 6 3 5
theorem uCnM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:ℤ}
 (r0:bZAy x4 x14 x5)
 (r1:bZAz x14 x6)
 (r2:bZIh x15 x14 x22)
 (r3:bZAg x15 x14 x22)
 (r4:bZGw x16 x14)
 (r5:bZEd x16 x14 x4 x11)
 (r6:bZCX x17 x4 x16)
 (r7:bZAV x18 x24 x0 x10 x1)
 (r8:bZDj x3 x8)
 (r9:bZAf x4 x7)
 (r10:bZHi x14 x4 x5)
 (r11:0≤x4)
 (r12:0≤x11)
 (r13:bZCB x4 x11 x19 x23)
 (r14:bZAy x22 x19 x9)
 (r15:bZBM x22 x19 x9)
 (r16:0≤x14)
 (r17:bZE8 x6 x12)
 (r18:bZAt x13 x15)
 (r19:bZDk x23)
 (r20:0≤x24)
 (r21:bZAt x20 x17)
 (r22:bZHR x20 x1)
 (r23:bZBI x21 x18)
 (r24:0≤x9)
 (r25:bZES x2 x12 x4 x0)
 (r26:bZDu x2 x12 x4 x0)
 (r27:bZCR x3 x19 x9 x13 x4 x0)
 (r28:bZBs x2 x3)
 (r29:bZA2 x2 x3)
 (r30:bZAt x9 x10)
 (r31:bZHQ x13 x21 x19)
 (r32:bZAz x3 x8)
 (r33:0≤-1+(-1)*x12+x21+x4+(-4)*x7)
 (r34:bZV x7)
 (r35:(0≤x0+2*x7∨0≤-1+(-1)*x0+(-2)*x7))
 (r36:(0≤x8+x0+2*x7∨0≤-1+(-1)*x8+(-1)*x0+(-2)*x7))
 (r37:(0≤-1+(-1)*x16+x14+(-3)*x1∨0≤x16+(-1)*x14+3*x1))
 (r38:(0≤-1+x4+x14+x5+(-2)*x7+(-1)*x12+x2+2*x0∨0≤(-1)*x4+(-1)*x14+(-1)*x5+2*x7+x12+(-1)*x2+(-2)*x0))
 (r39:(0≤-1+(-1)*x6+(-1)*x7+x9+(-1)*x0+(-1)*x8∨0≤x6+x7+(-1)*x9+x0+x8))
 (r40:bZJr x4 x7 x0)
 : False := by
 exact Gap74.uci (jYA x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24)
  (efp (l (q (a (a (v 4) jVq) jVAv))) (l (q (a jVq jVAx))) (l (q (a (a jVM jVAi) jVO))) (l (o jVED (q (a (a jVo jVAg) jVb)))) (l (q (a jVc jVFk))) (l (o (q (a jVr jVEC)) (q (a (a (a jVr jVAg) (v 4)) jVJ)))) (l jV3S) (l (o (q (a (a jVn jVp) jVj)) (q (a (a jVn jVD) jVe)))) (l (q (a (v 3) jVAJ))) (l jVj6) (l (o jVFV (o (q (a (v 4) jVq)) (q (a (a jVY jVK) jVA8))))) (l jVOL) jVEc (l (q jV3T)) (l jV3U) (l jV3V) jVCJ (l jVj7) (l (q (a jVk jVM))) jVJp jVB5 (l jVPr) (l (q (a jVI0 jVBY))) (l jVnI) jVDD (l (q (a (a (a jV7 jVN) jVAu) jVDi))) (l (q (a (a (a jV8 jVI) jVAl) jVCt))) (l (q (a (a (a (a (a jVAr jVi) jVAF) jVL) jVAu) jVDi))) (l (o (q jVEQ) jVPG)) (l (o (q jVH) (q jVP))) (l jVj8) (l (q (a (a jVk jVBX) jVi))) (l (q (a jVP jVAE))) (l (q (a (a (a jVFU jVW) (v 4)) jVI8))) jVJs (l (o (q (a (v 0) jVAk)) (q (a jVPo jVAh)))) (l (o (q (a (a (v 8) (v 0)) jVAk)) (q (a (a jVCp jVj) jVAh)))) (l (o (q (a (a jVGc jVK) jVDP)) (q (a jVcN jVBF)))) (l (o (q (a (a (a (a (a (a jVIq jVK) (v 5)) jVAh) jVN) (v 2)) jVAI)) (q (a (a (a (a (a (a jVY jVq) jVE) jVAk) jVI) jVH) jVAN)))) (l (o (q (a (a (a (a jVJS jVF) (v 9)) jVj) jVA)) (q (a (a (a (a (v 6) (v 7)) jVC) (v 0)) (v 8))))) (l (o (q (a (a jVIq jVF) (v 0))) (q (a (a jVY (v 7)) jVj)))))
  (d 34 (uD 0x1590a9) (d 23 (bKA 0x4674e5c32511e2e044e06124160b17c122679072e48184ee20a442492903c440e1f9020e1404c9204654812320a0b9128894a907ac481c1e09) (bKA 0x8ce834e2838a0c9828665c5b2e2747b003a906909802c1042650222fc87a3051eef4d9734dd801f48346b300582084c90425ef779ecb9a6ec00fb71ecc01608213220f97f66882d90529e843c0faf20d112a420b20825034b051dd220544249208282051d260a33c122679072e48184ee070a1863142c9b040416a0e5230105aa0d53d461429332181626141216060181b46204160181b410827c7bace538c003d6d58007a4104463c1d2facea0e842719b212941e8aa411978b433f4a07e208822e2284e4e82040890385f41d611d2c248a6d30420c54418da348371f16c80c3a74c283250a6110619032359035341a4931180c0721ca14c44316068ec83a78c313234177f4e60f98940251d0a0f04497020102d3a94038177f21c542a420b20825034b051dc298104502ca41240d20a257055bc41a290924105040a3a4c14670c3860ab2727160043180701c1d0404420404223058701c1d05410b97e54c2850b1134ca24b0eac4208325a20b2bc313262c4cb06a78cb0624cc8309e14e60f98940251f49c9c640512701c070745050a850505841a1c07854a42c3fc356cd6222f1b344234842a086bd390411194094bc70c1524a4a34058a300a0282a185c2a18442090a0282a802c161ffdacbc467180094b78c0038502088c903e5feb971bc98dec0060a403e6054e082132410979029594102980a9410484090820ad183c6e5f)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨r38,⟨r39,r40⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JI,JJ,JK,JL,JM,JN,JO,JP,JQ].getD i JI) (fun i=>[(s 4 6 8),(uEg),(uAB),(s 3 8 18),(s 3 6 18),(uZO),(uCc),(uBO),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 6 14),(s 3 7 17),(uL7),(uAk),(uBk),(s 3 8 17),(uFI),(uAw),(uBb),(uKC),(uCb),(uIC),(s 3 7 16),(uDl),(uIA),(uPi),(uAC)].getD i (s 4 6 8)) (s 4 6 8) 6 4 5
theorem uCnN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:bZPl x5 x16 x7)
 (r1:bZBM x5 x16 x7)
 (r2:bZAz x16 x8)
 (r3:0≤x17)
 (r4:bZIh x17 x16 x25)
 (r5:bZAg x17 x16 x25)
 (r6:bZJ0 x18 x16)
 (r7:bZGG x18 x16 x5 x13)
 (r8:bZBt x18 x16 x5 x13)
 (r9:bZBf x19 x5)
 (r10:bZBf x19 x18)
 (r11:bZCX x19 x5 x18)
 (r12:bZAV x20 x27 x1 x12 x2)
 (r13:bZQV x12 x21)
 (r14:bZDW x12 x21)
 (r15:bZDj x4 x10)
 (r16:bZAf x5 x9)
 (r17:0≤x5)
 (r18:0≤x13)
 (r19:bZCB x5 x13 x22 x26)
 (r20:bZAy x25 x22 x11)
 (r21:bZBM x25 x22 x11)
 (r22:0≤x16)
 (r23:bZE8 x8 x14)
 (r24:bZAt x15 x17)
 (r25:bZDk x26)
 (r26:0≤x27)
 (r27:bZCa x22 x6 x0)
 (r28:bZEv x22 x6 x0)
 (r29:bZAt x23 x19)
 (r30:bZHR x23 x2)
 (r31:bZBI x24 x20)
 (r32:0≤x11)
 (r33:bZBf x0 x21)
 (r34:bZAt x0 x21)
 (r35:bZES x3 x14 x5 x1)
 (r36:bZDu x3 x14 x5 x1)
 (r37:bZCR x4 x22 x11 x15 x5 x1)
 (r38:bZBb x4 x22 x11 x15 x5 x1)
 (r39:bZBs x3 x4)
 (r40:bZA2 x3 x4)
 (r41:bZBf x11 x12)
 (r42:bZAt x11 x12)
 (r43:bZHQ x15 x24 x22)
 (r44:bZHI x24 x15 x22)
 (r45:bZAz x4 x10)
 (r46:0≤-1+(-1)*x14+x24+x5+(-4)*x9)
 (r47:bZD9 x5 x7 x9)
 (r48:bZV x9)
 (r49:(0≤x5+2*x16+(-1)*x7+(-1)*x8+(-1)*x18+(-1)*x13∨0≤-1+(-1)*x5+(-2)*x16+x7+x8+x18+x13))
 (r50:(0≤-1+x16+x7+x10+x9+(-1)*x22+x6+(-1)*x11+x21+x1∨0≤(-1)*x16+(-1)*x7+(-1)*x10+(-1)*x9+x22+(-1)*x6+x11+(-1)*x21+(-1)*x1))
 (r51:(0≤x8+(-1)*x6+(-1)*x21+x4+x1+(-1)*x10+2*x9∨0≤-1+(-1)*x8+x6+x21+(-1)*x4+(-1)*x1+x10+(-2)*x9))
 (r52:(0≤-1+x16+x7+x1∨0≤(-1)*x16+(-1)*x7+(-1)*x1))
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (ef1 (l jV5q) (l jV5r) jVQw jVB2 (l (q (a jVaC jVv))) jVj9 (l (q (a jVGr jVCs))) (l (q (a (a (a jVZ jVAn) jVE) jVL))) (l (o (q (a jVHo jVCM)) (q (a (a (a jVn jVAj) (v 5)) jVk)))) (l (q (a jVh jVE))) jVaF (l (o (q (a jVi (v 5))) jVaG)) (l (o (q (a (a jVl jVm) jVe)) (q (a (a jVl jVN) jVH)))) (l (o jVLk (q jVW))) (l (o jVLk jVDB)) (l (q (a (v 4) jVAA))) (l jVj3) jVLv jVCA (l (q (a (a (a jVE jVk) jVBI) jVV))) (l jVvI) (l jVkC) jVCP (l jVom) (l jVj4) jVL6 jVCR (l jV5s) (l jV5t) (l (q (a jVR jVh))) jVTn (l (o jVCW (q (a jVp jVS)))) jVEc (l (q (a (v 0) jVx))) (l (q (a jVj jVW))) (l (q (a (a (a jVAr jVq) jVA8) jVBY))) (l (q (a (a (a jVAV jVK) jVAv) jVCO))) (l jV5u) (l jV5v) (l (o (q jVDc) (q (v 3)))) (l (o (q jVP) (q jVY))) (l jVPb) jVdJ (l jV5w) (l jV5x) (l (q (a jVY jVAG))) (l (q jV5y)) (l (o (q (a (a jVEJ jVF) jVC)) (q (a (a jVE (v 7)) (v 9))))) jVDy (l (o (q (a (a (a (a (a (v 5) jVAj) jVF) jVA) jVn) jVk)) (q (a (a (a (a (a jVFc jVAn) (v 7)) (v 8)) jVZ) jVL)))) (l (o (q (a (a (a (a (a (a (a (a jVGg (v 7)) jVB) (v 9)) jVb) (v 6)) jVJ) jVW) (v 1))) (q (a (a (a (a (a (a (a jVfk jVD) jVC) jVO) jVQ) jVG) jVx) jVe)))) (l (o (q (a (a (a (a (a (a (v 8) jVQ) jVx) (v 4)) (v 1)) jVD) jV6)) (q (a (a (a (a (a (a jVCp (v 6)) jVW) jVY) jVe) jVB) jVAF)))) (l (o (q (a (a jVGg (v 7)) (v 1))) (q (a jVfk jVe)))))
  (d 47 (bKB 0x18c581f102de3e16769f6160404b6862fdd81127206640c4342014a3b0c021a4a020080aa361a00932880883c7e58d66386c0a720080aa320a0a0090aa10301f60981010b44d35021038dc57ec7d3cc00bcd5e7cc8787c3e3068be081e5d6b50440c070506708520808c81841017c0fa862208c09149188490129904e71aa4120d939038102915291628525014a99404bdd192a10483f810138554046c142080ba050229209a2212b59a4a8288301f040f2eb5a82206038221) (d 5 (bKB 0x306638f8c162109a10484d04040204a42625420428050d4411df9af2ad29928f8f6001e4e5a59878238a082142412a3d0ca428a4d881361125d81865629a06c9c7d9352921c631f8d012bacc674e981db7e9e147084e95842bf20309a0d0651e768a07d78d2bc09d0002d1a3f2082241a0e23be3058851b05022aa15a0080ab47589a0a0090ab5044ef0e0404a909a01035857428050d640e57a73972772c9a60fc212cca0bf87c28992830c5078508eeaaf8c1621c721e0cce478c0303a5836c2c0343a53d0113bc0f01806320888c0180d510c1600c86a81a00494f86c1408cc46880202a3082803023600f1fb28d8a141228181404a106410113188650719ed9a75d8ab09301178e5c0c248381b477d38c1a2d8ac10426301011464d1201021240262552040286a20967c921a280e71c91514f2e5c506a7281326881845090448f8483004246c876a1fa8a640b4bc270180a15a2ac824022a84c00bc789ab26e3f4f9c212f889c97c23f2592828c50804c8fa280bc5f385e272d276d7b49c4082d014e67248004ec271179125d03108cc8748f39cb93b8fc326982f3842599419f0a264a0c3142014a3e1b05021a13119a020080a8d200c08d80410e5881867402056023234a04024561032de2e19d0081581169408062102affa280ac0a0b229020058239a0110184d0803c8eeb26ac4128b0201a2110a2a104182184048d239a844ee4282c103444452a2228c8145a0cb7d8a141228181404a106410113287650719ed9a75d8ab09301277e5c0c248381b47353b4501c3cf0e249397a4d4291b009d5960717d545e75497a1a5a863c04edc0c248381b479da2821e080b10222ab441051a840c4e49503caeaa38a90c2828a90a104953aa0aa7825f) (bKB 0x30643560ebc39106ca67cf889b77ea810246441e47e6f1d25a2d73887336f16504089900751ec5c7894947f08413200814e2fa11894e028090804c8fc0c0a2a51e42a48040490e8280a2600f1f9cb0771292149da10afc60061341a0ca3ced14075cf10f9b874e44080a2bc80c248401e478380804143442b60f3620533e11d88993a2874e443c0a2bc540631ec5c7894947f08413200813e31a11894e028090804c8fc0c0a2a51e42a4804047108280a2600f1f8217)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,r45⟩⟩⟩,⟨⟨r46,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jo,Jp,Jq,Jt,Jr,Js,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,Jk,Jl,Jb,J3].getD i JR) (fun i=>[(uD),(uAA),(uKB),(s 3 6 16),(uA6),(uB6),(uR),(s 3 6 18),(uDa),(uBk),(uDb),((fun t=>jU (t%268435456) (t >>> 28))),(uAZ),(uBb),(uU1),(uW),(uAk),(uEg),(uLg),(s 4 6 12),(uKe),(uVB),(uNh),(uSU),(uMJ),(uR5),(uY5),(uKp),(uFz),(uJT),(uL),(uYO),(uSG),(uBm),(uNj),(uF5),(uOD),(uZf),(uFL),(uEm),(uPk),(uEC),(uII),(uFs),(s 7 9 7),(uNn),(uDM),(uK),(uCS),(uMC),(uSY),(uYR),(uE),(uIG),(s 5 6 6),(uHT),(uKq),(s 4 7 22),(uHf),(uMO),(uKf),(uYN),(uBH),(uGj),(s 4 6 13),(uNf),(uHS),(uL6),(s 3 6 14),(uEA),(uKk),(uAw),(uUp),(uBV),(uBP),(uEH)].getD i (uD)) (uD) 8 6 7
theorem uCnO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ℤ}
 (r0:bZPl x5 x16 x7)
 (r1:bZBM x5 x16 x7)
 (r2:bZBg x16 x8)
 (r3:bZAz x16 x8)
 (r4:bZJ0 x17 x16)
 (r5:bZGG x17 x16 x5 x13)
 (r6:bZBt x17 x16 x5 x13)
 (r7:bZBf x18 x5)
 (r8:bZBf x18 x17)
 (r9:bZCX x18 x5 x17)
 (r10:bZAV x19 x26 x1 x12 x2)
 (r11:bZDW x11 x20)
 (r12:bZDS x12 x21)
 (r13:(0≤(-1)*x12∨0≤1+(-1)*x21))
 (r14:bZQV x12 x21)
 (r15:bZDW x12 x21)
 (r16:bZDj x4 x10)
 (r17:bZAf x4 x10)
 (r18:bZAf x5 x9)
 (r19:0≤x5)
 (r20:0≤x13)
 (r21:bZCB x5 x13 x22 x25)
 (r22:0≤x16)
 (r23:bZE8 x8 x14)
 (r24:bZDk x25)
 (r25:0≤x26)
 (r26:bZCa x22 x6 x0)
 (r27:bZEv x22 x6 x0)
 (r28:bZAt x23 x18)
 (r29:bZHR x23 x2)
 (r30:bZBI x24 x19)
 (r31:0≤x11)
 (r32:bZBf x25 x20)
 (r33:bZAt x25 x20)
 (r34:bZBf x0 x21)
 (r35:bZAt x0 x21)
 (r36:bZJv x3 x14 x5 x1)
 (r37:bZKA x3 x14 x5 x1)
 (r38:bZCR x4 x22 x11 x15 x5 x1)
 (r39:bZBb x4 x22 x11 x15 x5 x1)
 (r40:bZBs x3 x4)
 (r41:bZA2 x3 x4)
 (r42:bZBf x11 x12)
 (r43:bZAt x11 x12)
 (r44:bZHQ x15 x24 x22)
 (r45:bZHI x24 x15 x22)
 (r46:bZAz x4 x10)
 (r47:0≤-1+(-1)*x14+x24+x5+(-4)*x9)
 (r48:bZV x9)
 (r49:bZa x7)
 (r50:bZa x3)
 (r51:bZa x1)
 (r52:bZDy x10)
 (r53:bZV x6)
 (r54:bZFc x19)
 (r55:bZBK x1)
 (r56:bZFc x10)
 (r57:bZHX x19)
 (r58:(0≤x2+(-1)*x5+x9+x18∨0≤-1+(-1)*x2+x5+(-1)*x9+(-1)*x18))
 (r59:(0≤2*x2+(-1)*x5+2*x9+x18∨0≤-1+(-2)*x2+x5+(-2)*x9+(-1)*x18))
 (r60:bZCi x1)
 (r61:bZHX x10)
 (r62:bZDg x1)
 (r63:bZJO x10)
 (r64:bZDA x1)
 (r65:(0≤-1+x1+x4+x5+(-1)*x6+(-1)*x7+(-1)*x10∨0≤(-1)*x1+(-1)*x4+(-1)*x5+x6+x7+x10))
 (r66:bZV x15)
 (r67:bZa x22)
 (r68:bZa x6)
 (r69:bZKU x10)
 (r70:bZFr x1)
 (r71:(0≤x1+x6+2*x9+x10+(-1)*x11+(-1)*x22∨0≤-1+(-1)*x1+(-1)*x6+(-2)*x9+(-1)*x10+x11+x22))
 (r72:bZa x8)
 (r73:bZV x7)
 (r74:bZDy x1)
 (r75:bZEq x3)
 (r76:bZKU x2)
 (r77:bZAN x6)
 (r78:bZFc x1)
 (r79:bZFc x7)
 (r80:(0≤-1+x1+x5+(-1)*x6+(-1)*x8+(-2)*x9+x24∨0≤(-1)*x1+(-1)*x5+x6+x8+2*x9+(-1)*x24))
 (r81:bZV x10)
 (r82:bZDg x8)
 (r83:bZHO x3)
 (r84:bZFQ x14)
 (r85:bZAN x13)
 (r86:bZa x13)
 (r87:bZDy x20)
 (r88:bZFc x20)
 (r89:bZHX x1)
 (r90:bZG4 x3)
 (r91:(0≤52+(-1)*x17∨0≤-53+x17))
 (r92:bZHt x3)
 (r93:(0≤60+(-1)*x18∨0≤-61+x18))
 (r94:bZGs x3)
 (r95:(0≤68+(-1)*x23∨0≤-69+x23))
 (r96:bZMk x7)
 (r97:bZJO x1)
 (r98:bZG6 x3)
 (r99:bZG6 x16)
 (r100:bZFQ x8)
 (r101:bZLM x10)
 (r102:bZIt x3)
 (r103:bZIT x19)
 (r104:bZMj x10)
 (r105:bZG8 x3)
 (r106:bZOx x24)
 (r107:bZMk x10)
 (r108:bZIT x3)
 (r109:(0≤116+(-1)*x17∨0≤-117+x17))
 (r110:(0≤-30+(-1)*x2∨0≤29+x2))
 (r111:bZKU x1)
 (r112:bZPE x7)
 (r113:bZPM x10)
 (r114:bZJo x3)
 (r115:(0≤132+(-1)*x18∨0≤-133+x18))
 (r116:bZMt x14)
 (r117:bZLM x1)
 (r118:bZKW x3)
 (r119:(0≤140+(-1)*x23∨0≤-141+x23))
 (r120:bZL0 x16)
 (r121:bZMj x1)
 (r122:bZL0 x3)
 (r123:bZMr x19)
 (r124:bZPA x10)
 (r125:bZQL x7)
 (r126:bZMk x1)
 (r127:bZNq x3)
 (r128:bZKN x24)
 (r129:bZMs x10)
 (r130:bZO9 x3)
 (r131:bZP4 x15)
 (r132:(0≤-43+(-1)*x6+x24∨0≤42+x6+(-1)*x24))
 (r133:(0≤-64+x1+x4+x9+(-1)*x10+x15∨0≤63+(-1)*x1+(-1)*x4+(-1)*x9+x10+(-1)*x15))
 (r134:bZPM x1)
 (r135:bZNt x3)
 (r136:(0≤88+(-1)*x15∨0≤-89+x15))
 (r137:(0≤-45+(-1)*x6+x24∨0≤44+x6+(-1)*x24))
 (r138:(0≤x1+x6+x8+2*x9+x10+(-1)*x11+(-1)*x22∨0≤-1+(-1)*x1+(-1)*x6+(-1)*x8+(-2)*x9+(-1)*x10+x11+x22))
 : False := by
 exact Gap74.uci (jYK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)
  (efBP (l jV5q) (l jV5r) (l (q (a jVNW jVAJ))) jVQw (l (q (a jVIM jVCs))) (l (q (a (a jVaC jVE) jVL))) (l (o (q (a jVFq jVCM)) (q (a (a jVaD (v 5)) jVk)))) (l (q (a jVZ jVE))) (l (q (a jVZ jVg))) (l (o (q (a jVn (v 5))) (q jVSy))) (l (o (q (a (a jVi jVs) jVe)) (q (a (a jVi jVN) jVH)))) (l (o (q jVHO) jVDa)) (l (o (q jVN) jVLd)) (l (o (q jVN) (q jVJK))) (l (o jVLk (q jVW))) (l (o jVLk jVDB)) (l (q (a (v 4) jVAA))) jVTs (l jVj3) jVLv jVCA (l (q (a (a (a jVE jVk) jVBI) jVv))) jVCP (l jVom) jVK1 jVCT (l jV5s) (l jV5t) (l (q (a jVR jVZ))) jVTn (l (o jVCW (q (a jVp jVh)))) jVEc (l (q (a jVv jVl))) (l jViE) (l (q (a (v 0) jVx))) (l (q (a jVj jVW))) (l (q (a (a (a (a jVBE jVAr) jVq) jVA8) jVBY))) (l (q (a (a (a (a (k 4) jVAV) jVK) jVAv) jVCO))) (l jV5u) (l jV5v) (l (o (q jVDc) (q (v 3)))) (l (o (q jVP) (q jVY))) (l jVPb) jVdJ (l jV5w) (l jV5x) (l (q (a jVY jVAG))) (l (q jV5y)) jVDy (l jVj5) jVHG jVMU (l jVZd) (l (o (q jVJS) (q (v 6)))) (l jVYv) (l jVaL) (l jVoZ) (l jV5D) (l (o (q (a (a (a (v 2) jVE) (v 9)) jVZ)) (q (a (a (a jVE9 (v 5)) jVC) jVn)))) (l (o (q (a (a (a jV7 jVE) jV6) jVZ)) (q (a (a (a jVP8 (v 5)) jVAF) jVn)))) (l jVak) (l jVqj) (l jVdG) (l (o (q (a jVBU jVD)) (q (a (k 4) jVB)))) (l jVZe) (l (o (q (a (a (a (a (a jVQv (v 4)) (v 5)) jVQ) jVF) jVD)) (q (a (a (a (a (a jVe jVY) jVE) (v 6)) (v 7)) jVB)))) jVEY jVLe (l jVQ8) (l (o (q (a jVBm jVD)) (q (a (k 5) jVB)))) (l jVwR) (l (o (q (a (a (a (a jVfI jV6) jVB) jVJ) jVb)) (q (a (a (a (a (a jVKA jVQ) jVAF) jVD) jVG) jVO)))) jVHj jVJs (l (o (q jVTv) (q jVTu))) jVjr (l (o (q (a jVBm jVH)) (q (a (k 5) (v 2))))) (l (o jVP1 (q jVQu))) (l jVck) (l (o (q (a jVAa jVF)) (q (a (k 2) (v 7))))) (l (o (q (a (a (a (a (a jVQv (v 5)) jVQ) jVA) jVAF) jVf)) (q (a (a (a (a (a jVe jVE) (v 6)) (v 8)) jV6) jVp)))) jVFT (l jVTZ) (l (o (q (a jVEU jVP)) (q (a jVE7 (v 3))))) jVhv jVG5 jVCn (l jV5E) (l (o (q jVRd) (q jVRc))) (l jVuz) (l (o (q (a jVDv jVP)) (q (a jVFR (v 3))))) (l (o (q (a (k 52) jVg)) (q (a (k (-53)) jVT)))) (l jVwb) (l (o (q (a (k 60) jVn)) (q (a (k (-61)) jVZ)))) (l (o (q (a (k 17) jVP)) (q (a jVF7 (v 3))))) (l (o (q (a (k 68) jVR)) (q (a (k (-69)) jVU)))) (l (o (q (a jVCS jVF)) (q (a (k 8) (v 7))))) (l (o (q (a jVBU jVe)) (q (a (k 4) (v 1))))) (l (o (q (a (k 21) jVP)) (q (a jVJM (v 3))))) jVhL (l (o (q (a jVEN jVA)) (q (a jVET (v 8))))) (l (o (q (a jVCN jVD)) (q (a (k 6) jVB)))) (l (o (q (a (k 23) jVP)) (q (a jVGY (v 3))))) (l (o (q (a (k 25) jVi)) (q (a jVHu jVh)))) (l (o (q (a jVBc jVD)) (q (a (k 7) jVB)))) (l (o (q (a jVEW jVP)) (q (a jVF8 (v 3))))) (l (o (q (a (k 27) jVp)) (q (a jVMw jVf)))) (l (o (q (a jVCS jVD)) (q (a (k 8) jVB)))) (l (o (q (a (k 25) jVP)) (q (a jVHu (v 3))))) (l (o (q (a (k 116) jVg)) (q (a (k (-117)) jVT)))) (l (o (q (a jVIe jVH)) (q (a (k 29) (v 2))))) (l jVuL) (l (o (q (a jVD2 jVF)) (q (a jVC3 (v 7))))) (l jVqt) (l (o (q (a (k 29) jVP)) (q (a jVIe (v 3))))) (l (o (q (a (k 132) jVn)) (q (a (k (-133)) jVZ)))) (l (o (q (a (k 33) jVq)) (q (a jVOg jVK)))) (l (o (q (a jVCN jVe)) (q (a (k 6) (v 1))))) (l (o (q (a (k 32) jVP)) (q (a jVH3 (v 3))))) (l (o (q (a (k 140) jVR)) (q (a (k (-141)) jVU)))) (l (o (q (a (k 35) jVr)) (q (a jVKy jVc)))) (l (o (q (a jVBc jVe)) (q (a (k 7) (v 1))))) (l (o (q (a (k 35) jVP)) (q (a jVKy (v 3))))) (l (o (q (a (k 37) jVi)) (q (a jVL0 jVh)))) (l (o (q (a jVD4 jVD)) (q (a jVD3 jVB)))) (l (o (q (a jVE8 jVF)) (q (a jVEF (v 7))))) (l (o (q (a jVCS jVe)) (q (a (k 8) (v 1))))) (l (o (q (a (k 39) jVP)) (q (a (k (-40)) (v 3))))) (l (o (q (a (k 41) jVp)) (q (a jVJY jVf)))) (l jVTh) (l (o (q (a (k 40) jVP)) (q (a jVOc (v 3))))) (l (o (q (a (k 84) jVo)) (q (a (k (-85)) jVM)))) (l (o (q (a (a jVOd jVQ) jVf)) (q (a (a (k 42) (v 6)) jVp)))) (l (o (q (a (a (a (a (a jVPQ (v 1)) (v 4)) (v 9)) jVD) jVM)) (q (a (a (a (a (a (k 63) jVe) jVY) jVC) jVB) jVo)))) (l (o (q (a jVDK jVe)) (q (a (k 9) (v 1))))) (l (o (q (a (k 43) jVP)) (q (a jVOb (v 3))))) (l (o (q (a (k 88) jVo)) (q (a (k (-89)) jVM)))) (l (o (q (a (a (k (-45)) jVQ) jVf)) (q (a (a (k 44) (v 6)) jVp)))) (l (o (q (a (a (a (a (a jVfI (v 8)) jV6) jVB) jVJ) jVb)) (q (a (a (a (a (a (a jVKA jVQ) jVA) jVAF) jVD) jVG) jVO)))))
  (d 48 (uD 0x171032) (d 30 (d 49 (uAA 0x40803026332121) (d 50 (d 51 (uKB 0x4044a8aa660ce733) (d 52 (d 11 (bKC 0x30143a0ca0844346a2825c0850504544593102738982e238684829a8d904122089a5a71a10a09ca8213260d87e6e381421502009908989cd480120dc408a820164458b955e40140bce50452a089a5a71a10a09ca8213260d87e74193b0a9e0f4508a40802642262735200483710252080591162e557900502f3e1f8a11881004c844c4e6a400906e204c4100b222c5caaf200a05e802847c0132113151981c07a0844360498a81095268e1a2408e2a04e8c1c09e09e541134b4e34904e54174c1807e38a541134b4e34904e54174c1807e182441134b4e34904e54174c1807c34120a0233) (bKC 0x74193b0a849088a8606220386e2842a040132113148d08880a90030479c1e1f4e1e2c756a78cf8202c010268381e17cf07a808a408026422629134611101520070873e1fa02310200990898a44d18444054801c21d008a848e408026422629134611101520070874623a0a4f0081050d05009aadc8161fd04f4e4d4c4b4a43c4a6e410e01ed8723079160602e01845468362f868a031d28b16141961216889c447a0c89e62ffef386b923a659a40be660801260f0ee435dd3c84e63fb482eaa100a606134220f0be504e06632320824021189400b8de3a844543220386e2842e093211313b1a8b00241b9c0408b84b222c5d9a15ec0140bcf07a1025612c88b1766857b00502f3e1f8409984b222c5d9a15ec0140bd008a1127612c88b1766857b00502f4623a0a4b0481050d05009a9d8f45801a19d04f4e4d4c4b4a43c4a6e411c03db0e3f17276018454502c2f940a9ca73bd23c338c4dbb7c10228341c17c350cf82812a22291123204e229260d0ae430350a220468cba6408e12b460c09e3a59)) (bKC 0x3a0c9d85424929207))) (bKC 0x1d064ec2a164222a1910520e78f304540550a3e3e0f9d82a53a0fc302904482cda770244fa687894a5420c04486042409b5a29e0a92e9a3a184108868a47ef0720a4c34148400d2de061341e0e8be9a0a021d))) (d 58 (d 59 (d 49 (d 72 (bKC 0x1409030bb698f987e5f8c0013d04f8108d4941e31cfb678f987e5f8c0013ccf0211ee41c2fd5a99f61f2f98009cce02c90c90c1442a382217ca456d63ca2a0dc1c99c090139cd952a0e96f5bae1f1aa82e9892cfb164b20c15e09) (d 10 (d 41 (uBb 0x2ae80429104a8440a918e8a) (uR5 0x3df8a2a0dc3937024054fbab)) (d 11 (d 9 (jU 4262540 0xfbd6c3e6700138949b9813) (d 6 (jU 4266509 0x78cf67c00134db0c020b3) (jU 3152527 0x77f436d9d800468199860208b))) (d 9 (uB6 0x130d2046ad026489d019) (d 67 (d 6 (uY5 0x7cb7cc3f27ce30004f38c8f1810b0f) (uKp 0x1a272ef8cf279270c0013124168e48c02093)) (d 6 (d 68 (d 15 Jq Ja) (d 14 (jU 4266636 0x3c687c00134cf3c020b3) (d 73 (d 74 (d 75 (d 41 (uFz 0x1f07e7e789f34c300043e1e7f80411e71) (uJT 0x38bd3d3ad01e6418ca61e21193e5dcde2527b)) (d 41 (uL 0x30e9) (d 76 (d 77 (d 78 (d 79 (d 80 (d 15 Jq (d 81 (d 82 (uYO 0x70e9d3de9e1103c1cac380065477370213b) (d 52 (d 83 (uSG 0x1e5e79ff9e2c440f818ca61e21193e5dcde2527b) (d 84 (uBm 0xb376ffdebe519342b4f3000eb478fc0858f) (d 85 (d 86 (d 87 (d 88 (d 89 (d 90 (uNj 0x717a73bf9e2c440f818ca61e21193e5dcde2527b) (d 91 (jU 5343893 0x8eadf7df1f8ce0d8b92c617859cb9081f1ec3f0eb913) (d 56 (d 92 (uF5 0x7ebe37f3e8d39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 93 (jU 5311123 0x20f1f7ef9efb0f0f172730f839cba21b9935d5) (d 61 (d 94 (uF5 0xf93be36b3edd39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 95 (jU 5311122 0x20f2f6afb2fb0f0f172730f839cba1f9935d5) (d 63 (d 96 (d 97 (d 98 (uF5 0xf97d1b633efd39cb0dc9b3d331c6e6184dbac333cfb732c9b8f) (d 99 (jU 5311125 0x171e9ec5f75f61e1e2e4e61f073974437326ba0b0d) (d 69 (d 100 (uOD 0x6f5c3f476977eb985ed86e4ec187d9ce371830dd8b2e3edc64c9b8f) (d 101 (d 102 (jU 6396695 0x3e0fbbe476a3a71c58378c79318e1b8c191b960c678fdb8c589bb) (d 103 (jU 3181327 0xa8e649ee1030580380e291029) (d 104 (bKC 0x1a4d46b30b61b4dcc079de33c5fc36d30ff30b30411b0c0785f6f45174b4b26f7bc638fe009a6238416608236160e8bee0f87dbe976a3ae38b09e3463b89c4088b960c6f1fce21425d700519b170e45f7130b91cce87530bb1dcf07945174b4b263c0102954223906082cef47b3e228ba5a598dde31c4389a611c20b30411b8a06c5f7d178fbd0fc56fbbb1cb0b89b0cf3cce2e20870bf1cf5c26b8920bae028c98d07a2fbf185fd008145174b4b3a55a0229f048342080359128745a380e55e147abab27e2784c4e4e0254e8608126160f8bf0c2d2a8ff5b680cafc3a2112200db44a1d168e039572d2ae956808a7968b1e2dfa227a6c3c86e60e019e4c0038941442c3c2817c8716fa24f5a1d0d907019c98018941022c3c2417cf8bf0fd1da8e9c7160de31e4c6386e30646e58319e3f6e31626ec1866c5c3c17cb563cfd113d361e43730700cf26001c4a0a2161e130bf0e7d127ad0e86c8380ce4c00c4a081161e110be3e1fafcbb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e294f1e4fb8120b801e31380a60ca8e3e5f4fc7b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e5445d893dc2060b00701c522052061161e110bef97c7cfb1b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5e4006d1244110c06a7f07897d8e9efb0f078b89cc1f039cba0fcc4d72a0a21624170be7c5f67d8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0bf001b7069044140607a6e41e7d8e9efb0f078b89cc1f039cba20dcc4d72a0a21626170be3e1f6fadb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e41e7d2e9efb0f078b89cc1f039cba20dcc4d74260a21628178bef87c9ef91b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5ea8e7c9ee1030580380e26052061161c0f8be7c1fd7c8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0be5b) (d 45 (uNn 0x18bbd1a3efffa7b8fe539003174257627810b0f) (d 111 Jt (uDM 0xfc78d9e7f3be314734f5000cf6c34c020b3)))))) (d 45 (uK 0xb38041554452) (d 111 Jt (uCS 0x3d3cf07db9fcf783ca39a7a6000199f31c34c020b3))))) (d 45 (uAZ 0x419d438f404080252647448e43) (d 111 Jt (uCS 0x7afeaf3cfcfa7bc1e51cd3d30000ccf98e1a601047b)))))) (d 138 (d 45 (uMC 0xafafcdeff860f0aad909a3d1c20b3) Jr) Js)) (uSY 0xbde5fab7f77ff6396174d8679e6717104397e39eb935c49175c)) (d 138 (d 45 (uYR 0x7afe51af7c7051570a005d2284016e) Jr) Js)))) (d 138 (d 45 (uYR 0x7b7e31ff777051570a005d2284016e) Jr) Js)))) (d 45 (uE 0x6380415a52) Jt)))) (d 138 (d 45 (uIG 0x7543418a4e44418d4c92) Jr) Js)) Jv) Jv) Jv) Jv))) (d 138 (d 45 (s 5 6 6 0x861a76eb2) Jr) Js))) (d 45 (uHT 0x40602878b43c4029840884483) Jw))) Jx) (uKq 0xe393f53e885d6887b4f8b8822d7137c7b0f5c492e98)) (bKC 0x1441e2d1d1c1c5bf7072198e9000267918520211d844779370040a3c402442220442241832dfa8a7b178cb6d4e82206802492c600028ff34f0085c02675cd114712d2c8fc77cf5d4ee4c991dd5830000ba78edd980408d8200d8a05e2fa90e01e2d0f6783e9cf3fbc1e51cd3d30000ccf98e1a601059852c3d0c020aaa229018bfa8c51c4b4b2fff7ae5f723b9326477560c0002e9e3b7660102360803628180be478b3e22042422134582010228924347009128613b9e1b)) (bKC 0x9ebd7dedebcc4ef4c35d6e4e410f5c4ef1fc3e7228ba5c0b1df5036a883c5a6940a00818e43c4029840884483065bf5152451c4b4b3430082aa88a4062fe70edd3ebc2207839587000ca8ee6e04276111fe11)) (uKf 0x51679f8080a64014a42b8fc73557)))) (bKC 0x9a29281b5445a0f34a8babca114114712d2c8ff9cf9b8f4b5ee723d1f657c9cc002be6e367d5e1f810b07830898b0702fbc941e4b45a8fb11244058fc83b8420abdeea5a0f283aeb8ec6fc2e3d97b0c0004cbb36020b9641864a442917d44d2aaa2ea21)) (bKC 0x1446650451c5f4b41e69512bc042d523202df70f45175f54628e2fa13)))) (uGj 0xfbf8c3f2fc60009e92b3f812413))))))) (bKC 0x59101443048386628033e963e63f47d97c60017089f020bc01d97cfa78f987e8fb17c60023e040be01b2fc188e69a3c9d3530921b8920176c6db46c617db32c91a00a65735a393a567ae50b53167e93452a71eb2524c00964f9106148e357cd36602d180f1b4b3c6995d3c4fb165a6102791d78e38543209a8251de0492ac1807e4418aa0508d090c38701122860a92e9ee687b515ce0214a006135180c8be1c33141ef19cb478a72cb93ebc23010228381d17d1d0510b4404082814482804b4156cf40b21047f968eafe7924164f19e50468a39e0ac60fc6e52484743621081221322a083226063832380456309a2f5e38e150c826a2bde056b05627aa0508d021c387012c304e171d43070a47a790a43941dc1cc26ee6fa60c43f0218293d3c83090e6ee0e6137718be9832f3c0c68e87a2430860a04818aa0508d090c28901122860a92e9ee687b515520214a006135180c8bf540a11a04385120258609c2e52a7e418483f78e6137547d305a0f811d850c050240c1a823b268919a08124a30520719828d62648d9020244912005c476a08ec9a08e68205630489f291aa548a48b4e34214139504264c1807c34120b02024d)) JW) JX)))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r69,r70⟩,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r104,r105⟩,⟨r106,r107⟩⟩,⟨⟨r108,r109⟩,⟨r110,r111⟩⟩⟩,⟨⟨⟨r112,r113⟩,⟨r114,r115⟩⟩,⟨⟨r116,r117⟩,⟨r118,⟨r119,r120⟩⟩⟩⟩⟩,⟨⟨⟨⟨r121,r122⟩,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩,⟨⟨⟨r130,r131⟩,⟨r132,r133⟩⟩,⟨⟨r134,r135⟩,⟨r136,⟨r137,r138⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:bZAz x12 x5)
 (r1:bZH7 x13 x12)
 (r2:bZGF x13 x12 x4 x9)
 (r3:bZBa x13 x12 x4 x9)
 (r4:bZJk x14 x4)
 (r5:bZDH x14 x4 x13)
 (r6:bZAV x15 x20 x0 x8 x1)
 (r7:bZAf x4 x6)
 (r8:0≤x4)
 (r9:0≤1+x9)
 (r10:bZCB x4 x9 x16 x19)
 (r11:0≤x12)
 (r12:bZIQ x5 x10)
 (r13:bZDk x19)
 (r14:0≤x20)
 (r15:bZAt x17 x14)
 (r16:bZHR x17 x1)
 (r17:bZBI x18 x15)
 (r18:0≤x7)
 (r19:bZES x2 x10 x4 x0)
 (r20:bZDu x2 x10 x4 x0)
 (r21:bZCR x3 x16 x7 x11 x4 x0)
 (r22:bZA2 x2 x3)
 (r23:bZAt x7 x8)
 (r24:bZHQ x11 x18 x16)
 (r25:0≤-5+(-1)*x10+x18+x4+(-4)*x6)
 (r26:bZV x6)
 : False := by
 exact Gap74.uci (jYG x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)
  (efb (l (q (a jVN jVA8))) (l (q (a (a jVAa jVL) jVEq))) (l (q (a (a (a jVJO jVAP) jVY) (v 9)))) (l (o (q (a jVZk jVDu)) (q (a (a (a (a (k 2) jVk) jVAL) (v 4)) jVC)))) (l (q (a (a jVAa jVK) jVY))) (l (o (q (a (a (k 3) jVq) (v 4))) (q (a jVq jVL)))) (l (o (q (a (a jVo jVl) jVj)) (q (a (a jVo jVA) jVe)))) (l (q (a jVJa jVAx))) (l jVOL) (l (q jVGO)) (l (q (a (a (a jVY jVC) jVAj) jVh))) jVEl (l (q (a (a (k 2) jVAv) jVB))) jVeF jVB1 jVd8 (l (q (a jVIM jVBY))) (l (o jVCh jVnU)) jVLh (l (q (a (a (a jV7 jVD) jVAu) jVDi))) (l (q (a (a (a jV8 jVB) jVAl) jVCt))) (l (q (a (a (a (a (a jVAr jVr) jVAh) jVG) jVAu) jVDi))) (l (o (q jVH) (q jVP))) (l (q (a jVF (v 8)))) (l (q (a (a jVJ jVA0) jVr))) (l (q (a (a (a (a jVBU jVD) jVZ) (v 4)) jVGs))) (l (o (q jVJS) (q (v 6)))))
  (d 17 (s 3 5 7 0x3d88522c8) (d 6 (d 22 (s 3 7 11 0x88909448542a21012a8) (d 26 (uD 0x145027) (jU 3180944 0x481c163ab8480353dc))) (d 26 (uD 0x145027) (d 5 (s 3 6 13 0x3086482020a823a20320) (d 3 (jU 4262285 0x7b1e9cc00ba730185c) (s 3 6 15 0x3086482020a8112688092a0))))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCnQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:ℤ}
 (r0:bZAz x8 x3)
 (r1:bZH7 x9 x8)
 (r2:bZBa x9 x8 x2 x6)
 (r3:bZBf x10 x9)
 (r4:bZDH x10 x2 x9)
 (r5:bZBz x11 x13 x15 x0 x1)
 (r6:bZDS x5 x12)
 (r7:bZQV x5 x12)
 (r8:bZAf x2 x4)
 (r9:0≤x2)
 (r10:0≤1+x6)
 (r11:0≤x8)
 (r12:bZIQ x3 x7)
 (r13:0≤x15)
 (r14:bZAt x13 x10)
 (r15:bZHR x13 x1)
 (r16:bZEY x14 x11)
 (r17:bZBf x0 x12)
 (r18:0≤-5+(-1)*x7+x14+x2+(-4)*x4)
 (r19:bZV x4)
 : False := by
 exact Gap74.uci (jYr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)
  (efU (l (q (a jVA jVAr))) (l (q (a (a jVAa (v 9)) jVIj))) (l (o (q (a (a (k 3) jVC) jVOa)) (q (a (a (a (a (k 2) jVC) jVAE) (v 2)) jVQ)))) (l (q (a jVB jVC))) (l (o (q (a jVXP (v 2))) (q (a jVD (v 9))))) (l (o (q (a (a jVJ jVL) jVDj)) (q (a (a jVJ jVj) jVCO)))) (l (o (q jVE) jVLk)) (l (o (q jVEJ) (q jVI))) (l (q (a jVQd jVAu))) jVCD (l (q (a (k 1) (v 6)))) jVBJ (l (q (a (a (k 2) jVAV) (v 7)))) jVCY (l (q (a jVk jVB))) (l (q (a jVJL jVBY))) (l (o jVFV (q (a jVFk jVG)))) (l (q (a (v 0) jVN))) (l (q (a (a (a (a jVBU jVF) jVK) (v 2)) jVBq))) jVL9)
  (d 16 (s 3 5 7 0x25684a2e8) (d 5 (d 2 (d 4 J4 (s 2 6 11 0x11144412422105150)) (d 4 J4 (uOp 0x11144410204322105150))) (d 19 (uAE 0x29418) (d 2 (d 4 (d 7 (d 6 J5 J6) J7) (d 7 (d 6 J5 (uOp 0x20404104153444105150)) (uOp 0x20404104153405105150))) (d 7 (d 6 J5 (d 4 J6 (s 1 4 15 0xc82223843b22338))) (d 4 J7 (s 1 4 15 0xc82223843a32338)))))))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcg {zF zH zR zT zX zY za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)∧(((za+ze)-zi)<zm))→(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)→((zs≤(max ((-zzd)-zR) ((-zg1)-zT)))∧((4*zs)≤(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r48:bZBu zX zY)
 (r55:(zg=zg1))
 (r57:(zl≤((2*zs)-zo)))
 (r59:((zs>0)→(zl=((2*zs)-zo))))
 (r68:((zY%2)=0))
 :0≤(((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*(za%2)))+(4*zi)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((za+0-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnM (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=zdq0) (x6:=zdq1) (x7:=zdq10) (x8:=zdq9) (x9:=zg) (x10:=zg1) (x11:=zh) (x12:=zk) (x13:=zl) (x14:=zm) (x15:=zmx2) (x16:=zmx3) (x17:=zmx4) (x18:=zmx5) (x19:=zo) (x20:=zpi) (x21:=zs) (x22:=zth) (x23:=zy) (x24:=zzd)
   om548
   om5
   om43
   om22
   om137
   om138
   om139
   om35
   om2
   om0
   (om551 r4)
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om141 r23)
   (om12 r24)
   (om36 r25)
   r28
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om53 r48)
   (om47 r48)
   (om13 r55)
   (om92 r57)
   (om57 r68)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnN (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq1) (x9:=zdq10) (x10:=zdq9) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx2) (x18:=zmx3) (x19:=zmx4) (x20:=zmx5) (x21:=zmx8) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zth) (x26:=zy) (x27:=zzd)
   om278
   om381
   om5
   om41
   om43
   om22
   om85
   om88
   om75
   om103
   om100
   om76
   om35
   om325
   om42
   om2
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r28
   (om77 r30)
   (om102 r30)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om53 r48)
   (om47 r48)
   (om11 r55)
   (om13 r55)
   (om92 r57)
   (om149 r59)
   (om57 r68)
   (by clear * - no;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(if 0<zg then 1 else 0)
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq9:ℤ:=((zY)/2)
  let zdq10:ℤ:=((za)/2)
  exact uCnO (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=zdq0) (x8:=zdq1) (x9:=zdq10) (x10:=zdq9) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx3) (x18:=zmx4) (x19:=zmx5) (x20:=zmx7) (x21:=zmx8) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zy) (x26:=zzd)
   om278
   om381
   om30
   om5
   om85
   om88
   om75
   om103
   om100
   om76
   om35
   om42
   om45
   (by clear * -;omega)
   om325
   om42
   om2
   om0
   om0
   r5
   (om27 r6)
   (om7 r7)
   r9
   (om34 r11)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r28
   (om118 r30)
   (om104 r30)
   (om77 r30)
   (om102 r30)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om53 r48)
   (om47 r48)
   (om11 r55)
   (om13 r55)
   (om92 r57)
   (om149 r59)
   (om57 r68)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   om18
   om18
   om853
   om8
   (by clear * -;omega)
   om119
   om688
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om134
   om753
   om174
   (by clear * -;omega)
   om233
   (by clear * -;omega)
   om8
   om18
   om18
   (by clear * -;omega)
   om236
   (by clear * -;omega)
   om117
   (by clear * -;omega)
   om248
   om175
   om479
   om98
   om261
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   om251
   om343
   om280
   om98
   om18
   (by clear * -;omega)
   (by clear * -;omega)
   om402
   om464
   (by clear * -;omega)
   om386
   (by clear * -;omega)
   om452
   (by clear * -;omega)
   (by clear * -;omega)
   om561
   om462
   om462
   om752
   (by clear * -;omega)
   om756
   (by clear * -;omega)
   (by clear * -;omega)
   om306
   (by clear * -;omega)
   (by clear * -;omega)
   om454
   (by clear * -;omega)
   (by clear * -;omega)
   om479
   (by clear * -;omega)
   (by clear * -;omega)
   om657
   (by clear * -;omega)
   om558
   om379
   om453
   (by clear * -;omega)
   om555
   om749
   om555
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om747
   (by clear * -;omega)
   om491
   (by clear * -;omega)
   om556
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om492
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zmx5:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq10:ℤ:=((za)/2)
  exact uCnP (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=zdq1) (x6:=zdq10) (x7:=zg) (x8:=zg1) (x9:=zh) (x10:=zk) (x11:=zl) (x12:=zm) (x13:=zmx3) (x14:=zmx4) (x15:=zmx5) (x16:=zo) (x17:=zpi) (x18:=zs) (x19:=zy) (x20:=zzd)
   om5
   om70
   om80
   om62
   om97
   om63
   om35
   om0
   r5
   (om50 r6)
   (om7 r7)
   r9
   (om59 r11)
   (om3 r14)
   r17
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r28
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om47 r48)
   (om13 r55)
   (om92 r57)
   (by clear * - no;omega)
   om6
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zmx6:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx8:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  exact uCnQ (x0:=zF) (x1:=zT) (x2:=za) (x3:=zdq1) (x4:=zdq10) (x5:=zg1) (x6:=zh) (x7:=zk) (x8:=zm) (x9:=zmx3) (x10:=zmx4) (x11:=zmx6) (x12:=zmx8) (x13:=zpi) (x14:=zs) (x15:=zzd)
   om5
   om70
   om62
   om89
   om63
   om73
   om45
   om325
   om0
   r5
   (om50 r6)
   r9
   (om59 r11)
   r17
   (om65 r23)
   (om12 r24)
   (om83 r25)
   (om77 r30)
   (by clear * - no;omega)
   om6

end ProximityPrize.SubmissionBinaryLower.uhf
