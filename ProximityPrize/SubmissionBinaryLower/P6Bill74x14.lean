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
private abbrev JA:=(jU 7442834 0x1b97e305fb2983f8e99648041209e7f5c1)
private abbrev JB:=(d 38 (d 36 JA (jU 7440787 0x335f985f2464e53ce56363230008423e7ef)) (d 36 JA (jU 7442836 0x2f2fc60be6cb2cf6b0c99651000210479f9f)))
private abbrev JC:=(uAB 0x9320264446214024)
private abbrev JD:=(uA 0xa4404b)
private abbrev JE:=(uDh 0x4152420190804881)
private abbrev JF:=(jU 9509385 0x7fc24fbacf55067195f)
private abbrev JG:=(uAF 0x485028122100804c)
private abbrev JH:=(jU 7408392 0x10e41530f2f005855)
private abbrev JI:=(jU 7405970 0x1cf05fcf8130efb4444cc1093d586c278460911)
private abbrev JJ:=(jU 9572754 0x7819cbfcf05fedd333f062f3e8d313d0fdf804f6919)
private abbrev JK:=(jU 12716436 0x13ff011c17f3805f013ec05f367000ae371996732f9c040cf63)
private abbrev JL:=(uDh 0x4052420190804881)
private abbrev JM:=(uD 0x17d820)
private abbrev JN:=(jU 10586641 0x21083ff002f8805dd38890c860780006d7)
private abbrev JO:=(uIf 0xc00060be105d33e9f4f991f6c9260f02085af)
private abbrev JP:=(jU 7440787 0x1d99bafcc2fd2907e72b1b1901c8267cfce91f3)
private abbrev JQ:=(jU 11667984 0x123ffac0bf1805ef2e4943cc330c441c410dd7)
private abbrev JR:=(uA 0xa6404b)
private abbrev JS:=(uAN 0x9af10a8)
private abbrev JT:=(d 52 (jU 8454546 0x9e02edfe53e0260efb4442660844f560d9460911) (d 53 (d 39 (uM 0x11a0a67) JS) (d 40 (uM 0x11a0868) (uI 0x804a4068))))
private abbrev JU:=(jU 6324627 0x107e45d7e0385e4f83ee810a4011f4c258081)
private abbrev JV:=(uFK 0x913129)
private abbrev JW:=(uAB 0x805741416460612a)
private abbrev JX:=(uA 0x874169)
private abbrev JY:=(jU 8454546 0x13c0b84f87f93bed1109982113d583609e02e618d0)
private abbrev JZ:=(uEg 0x458924174141201112202e10)
private abbrev Ja:=(jU 8426125 0x1c7f8f07a5f202e52e642e003b)
private abbrev Jb:=(jU 7377543 0xfedc8080a62f)
private abbrev Jc:=(jU 8454546 0x1fec2e53e0260efb4442660844f570d8278462950)
private abbrev Jd:=(jU 8423947 0x7f9c16038be817f83e0e193)
private abbrev Je:=(uAQ 0x974143202052)
private abbrev Jf:=(jU 7412239 0x781317e302fca021e400fc112311c1)
private abbrev Jg:=(jU 8489363 0x9c2f77c131dee9c74a365066600f6de7050b63)
private abbrev Jh:=(jU 8454545 0xf8118bf80782fed110f941752106b4a10d1)
private abbrev Ji:=(uK6 0x9cef203b85e0800801540028a092783df082428411)
private abbrev Jj:=(uA 0xae4142)
private abbrev Jk:=(jU 7408145 0xcc135fb0bca1f900cc949443870dc7)
private abbrev Jl:=(uFa 0xa1b2fcc17c1f98018c23d4042120f0ba121)
private abbrev Jm:=(uDy 0xa45f982f8bebc80181752e1223c34f0ba121)
private abbrev Jn:=(uFa 0x148bf305f17d7900302ea5e090869e212121)
private abbrev Jo:=(jU 7375499 0x3f8701c145e0162503111f)
private abbrev Jp:=(jU 8425997 0x7fd1e0b0be405ff029a3292b)
private abbrev Jq:=(jU 7377543 0xfefc80809e33)
private abbrev Jr:=(jU 8454546 0x1ff82e13e0260efb4442660844f560d8278462951)
private abbrev Js:=(jU 8425999 0x7fd1e0b0be405ff0299f8f92917)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JB,JC,JD,JE,JF,JG,JH,JI,JJ].getD i JB) (fun i=>[(uFK),((fun t=>jU (t%268435456) (t >>> 28))),(uBS),(uB6),(uad),(uGI),(uCq),(uQk),(uAN),(uAP),(uab)].getD i (uFK)) (uFK) 6 4 4
theorem uCk1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:bZBg x20 x10)
 (r1:bZAz x20 x10)
 (r2:bZx x21 x27 x10 x8)
 (r3:bZBg x21 x11)
 (r4:bZGw x22 x20)
 (r5:bZGG x22 x20 x8 x18)
 (r6:bZEd x22 x20 x8 x18)
 (r7:bZCX x23 x8 x22)
 (r8:bZAy x17 x30 x12)
 (r9:bZPK x2 x3 x13)
 (r10:bZJd x17 x14)
 (r11:bZAf x8 x15)
 (r12:0≤x8)
 (r13:0≤x18)
 (r14:bZCB x8 x18 x24 x28)
 (r15:bZBM x27 x24 x16)
 (r16:0≤x20)
 (r17:bZAz x20 x27)
 (r18:bZE8 x10 x19)
 (r19:bZDk x28)
 (r20:0≤x0)
 (r21:0≤1+(-1)*x0)
 (r22:bZCa x24 x9 x0)
 (r23:bZEv x24 x9 x0)
 (r24:bZBM x1 x9 x17)
 (r25:bZCr x24 x16 x8 x2 x11 x1)
 (r26:bZAt x25 x23)
 (r27:bZHR x25 x3)
 (r28:0≤x17)
 (r29:bZEn x16 x20 x8 x1)
 (r30:0≤x29)
 (r31:bZES x5 x19 x8 x2)
 (r32:bZBn x4 x24 x16 x3 x8 x2)
 (r33:bZB3 x4 x24 x16 x3 x8 x2)
 (r34:bZB9 x7 x24 x16 x29 x8 x2)
 (r35:bZBs x6 x5)
 (r36:bZA2 x5 x6)
 (r37:bZAE x4 x7 x6)
 (r38:bZAE x6 x4 x7)
 (r39:bZMH x17 x30)
 (r40:bZA2 x17 x30)
 (r41:bZBM x17 x30 x12)
 (r42:0≤(-1)*x2+x3+64*x13)
 (r43:bZPh x14 x26)
 (r44:0≤-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r45:bZV x14)
 (r46:bZV x3)
 (r47:(0≤-1+(-1)*x22+2*x20+x8+(-1)*x24+(-1)*x3∨0≤x22+(-2)*x20+(-1)*x8+x24+x3))
 (r48:bZKx x8 x24 x9 x16 x2)
 (r49:bZV x15)
 (r50:(0≤(-1)*x20+(-1)*x10+x8+(-1)*x15+(-1)*x24∨0≤-1+x20+x10+(-1)*x8+x15+x24))
 (r51:(0≤-1+x8+(-1)*x15+(-2)*x9+(-1)*x16+x2∨0≤(-1)*x8+x15+2*x9+x16+(-1)*x2))
 (r52:bZa x10)
 (r53:bZGm x15 x13)
 (r54:bZV x2)
 (r55:bZGj x22)
 (r56:(0≤-20+(-1)*x20+x10+x22∨0≤19+x20+(-1)*x10+(-1)*x22))
 (r57:bZV x9)
 (r58:bZa x13)
 (r59:bZEW x12 x14)
 (r60:bZFM x13)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 30 (b 15 (b 7 (b 3 jVss (b 5 (b 4 jVUx (l (q (a jVO jVE1)))) (b 6 (l (q (a jVi4 jVZ))) (l (o (q (a jVb jVE2)) jVst))))) (b 11 (b 9 (b 8 (l jVUy) jVUz) (b 10 jVU0 jVU1)) (b 13 (b 12 jVRY jVBJ) (b 14 jVBo jVU3)))) (b 22 (b 18 (b 16 jVU4 (b 17 jVB1 jVRZ)) (b 20 (b 19 jVPB jVKJ) (b 21 jVA9 jVBh))) (b 26 (b 24 (b 23 jVPC jVPD) (b 25 jVRa jVU5)) (b 28 (b 27 (l jVPE) jVRb) (b 29 jVB2 jVsu))))) (b 45 (b 37 (b 33 (b 31 jVCz (b 32 jVi5 jVbX)) (b 35 (b 34 jVU6 jVU7) (b 36 jVDI jVDl))) (b 41 (b 39 (b 38 jVDe jVCu) (b 40 (l jVU8) (l jVU9))) (b 43 (b 42 jVVA jVVB) (b 44 jVVC (l (q jVi6)))))) (b 53 (b 49 (b 47 (b 46 jVCw jVNA) (b 48 (l (o (q (a (a (a (a jVDx jVBO) (v 8)) jVp) jVP)) (q (a (a jVi4 jVf) (v 3))))) (l (o (q (a (a (a (a jVCy jVp) jVC) jVr) (v 2))) (q (a (a (a (a jVA jVf) (v 9)) jVc) jVH)))))) (b 51 (b 50 jVEY (l (o (q (a (a (a (a jVl jVD) (v 8)) jVo) jVp)) (q (a (a (a (a jVH8 jVB) jVA) jVM) jVf))))) (b 52 (l (o (q (a (a (a (a jVCy jVo) jVAF) jVr) (v 2))) (q (a (a (a (a jVA jVM) jV6) jVc) jVH)))) jVE6))) (b 57 (b 55 (b 54 (l (o (q (a jVo jVk)) (q (a jVIb jVL)))) jVPH) (b 56 jVhR (l (o (q (a (a (a jVJz jVl) jVB) jVO)) (q (a (a (a (k 19) jVS) jVD) jVb)))))) (b 59 (b 58 jVDy jVCn) (b 60 (l jVi7) (l jVbY)))))))
  (d 45 (uFK 0x90312a) (d 46 (d 7 JB (d 37 (bKA 0x2f60199a64871fc345fc705f4c4a1012a2b090ae0008c499f363c079b0b97c3238f7068bf8705f4e42a246a04aa80008c2465e563c01e6c2e4f0f4f84662fe0e2f5d54a8552a8000294ca7824331178f0044d84188ca0703e666c5ca46afe8fdf970f1bf3c7f02fcd3ef0730ef1162c732162eb5091e93d85085098e90320f1b0d492141307fff6fa644008df9f8f8f9fab9098b81010d20b0590d0805a3dd68d5b3a3ac9c85e3df8605fba33000fdb7300118838cd0704a3d134f4e65fe3c2feef271de5e34cbcfc62023d36ae71011298c24c264c361ea92314150890224d06410760a1f91a3557fff7e7e3fb05f9f3e06051bce06451bc666851be07801e27f65fd991647993ce245891653b905641e0078d87ac8cb8be3ffe25dfb3f1efd9f78fdbf78f9df7d67da141f61f69ff5802444844361e39308f840c157c27206125160c0fc591d68d5b3772e8e907c7880f9f97f0e017c3aba1b39b3a02188510d070543d5e1cba1e30162836fa7cc0bf70a12b30632970840890804e3d956007c0454000a2ed0e3fdfcbfc87832ff6227ce26791011143cc3ca1c44cf438439cf901922022271321a92328258f44d79091bce3c9038d725417d254255b82542657898ab9bea77909292120e07f859585eb900122e1c8204d450323c947762fc18b97faf8faf9ba9a9d9000008d8d93af07292120bc78a43) (bKA 0x32f489848545fc382fcea0c1c6a0caa80008e4e7848cccbcf009b617d7cc3cce1b0bfc3c0bf8f179bd180c47189c7e373607c5481253424198f1e3d71d8bfc3c17ff980c4f97c786473799c7982f251309312110d07c22e2d1ab9740919d76a1be3fe3b1fe241dd3786fae49020e06e9932663f4892048c181219cfff8c2e7f7c098778df584d8401e0ddce4f1e1b530963090b9fcea6f10a801e3ffc6173fbe04c3b9e6f9c26c200f06ee7278f0da984b18485efcadf223fc5fa60efb98e6399c279881017c17cc631a6e7182fcb188116e5c58c28a2660461eea40e7917f9f099df733a31338864f6b46c9e47125183884c985e3dd15be623fecfc981df79999994909e88081c1c3cbd250cf18785910121818590a2919a1147c6efd3fa3b847d7d9d9d97000023c23d59585919385859f847c39000211c11e0f5bba173982fe2f01a14ef33220d6200e08d99361508e0158a88108091990dc7c9f30bfe97980a77e79e5906d000208a6a6d90c42004000c848c8cc86e3e44c18f8277f7bbe907729fc7e3f3f9400698cc6e1863b3800d09209950d87943c0177cfc8f8a011c0137c79f40011d8f3e6003050cd088603ccbc13b85feef8130eeabe967007b6f380258c24626402c1eac8983fe29f3b1f8fce71fab085000cac01222420120f7fc49f75301dc67770ceae00909a0c0787a269231))) (bKA 0xe58bc041fea82c70f902e50e6240a080030079a88030810a920ac7bfd54387c81728731203004001c03cd44284085490523ffc87f482f00170e09c1c44c20191e4aa09)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩,⟨⟨⟨⟨r30,⟨r31,r32⟩⟩,⟨⟨r33,r34⟩,⟨r35,r36⟩⟩⟩,⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,r52⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,r60⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JB,JK,JL,JM,JN,JO,JP,JQ,JR,JT,JS,JU].getD i JB) (fun i=>[(uFK),((fun t=>jU (t%268435456) (t >>> 28))),(uZ0),(uGC),(uFs),(uNA),(uWy),(uQk),(uTR),(uar),(uAF)].getD i (uFK)) (uFK) 6 4 4
theorem uCk2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:bZBg x20 x10)
 (r1:bZAz x20 x10)
 (r2:bZx x21 x27 x10 x8)
 (r3:bZBg x21 x11)
 (r4:bZJ0 x22 x20)
 (r5:bZGG x22 x20 x8 x18)
 (r6:bZBt x22 x20 x8 x18)
 (r7:bZCX x23 x8 x22)
 (r8:bZAy x17 x30 x12)
 (r9:bZPK x2 x3 x13)
 (r10:bZJd x17 x14)
 (r11:bZAf x8 x15)
 (r12:0≤x8)
 (r13:0≤x18)
 (r14:bZCB x8 x18 x24 x28)
 (r15:bZBM x27 x24 x16)
 (r16:0≤x20)
 (r17:bZAz x20 x27)
 (r18:bZE8 x10 x19)
 (r19:bZDk x28)
 (r20:0≤x0)
 (r21:0≤1+(-1)*x0)
 (r22:bZCa x24 x9 x0)
 (r23:bZEv x24 x9 x0)
 (r24:bZBM x1 x9 x17)
 (r25:bZCr x24 x16 x8 x2 x11 x1)
 (r26:bZAt x25 x23)
 (r27:bZHR x25 x3)
 (r28:0≤x17)
 (r29:bZGb x16 x20 x8 x1)
 (r30:0≤x29)
 (r31:bZES x5 x19 x8 x2)
 (r32:bZBn x4 x24 x16 x3 x8 x2)
 (r33:bZB3 x4 x24 x16 x3 x8 x2)
 (r34:bZB9 x7 x24 x16 x29 x8 x2)
 (r35:bZBs x6 x5)
 (r36:bZA2 x5 x6)
 (r37:bZAE x4 x7 x6)
 (r38:bZAE x6 x4 x7)
 (r39:bZMH x17 x30)
 (r40:bZA2 x17 x30)
 (r41:bZBM x17 x30 x12)
 (r42:0≤(-1)*x2+x3+64*x13)
 (r43:bZPh x14 x26)
 (r44:0≤-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r45:bZV x14)
 (r46:bZV x3)
 (r47:bZa x13)
 (r48:bZa x10)
 (r49:bZD2 x10 x27)
 (r50:bZa x4)
 (r51:bZV x15)
 (r52:bZIU x17 x14)
 (r53:bZEW x12 x14)
 (r54:bZKT x1)
 (r55:(0≤-1+(-1)*x24+x9+(-2)*x3+(-1)*x16+x2+(-1)*x20+(-1)*x1∨0≤x24+(-1)*x9+2*x3+x16+(-1)*x2+x20+x1))
 (r56:bZV x9)
 (r57:bZV x13)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 29 (b 14 (b 7 (b 3 jVss (b 5 (b 4 jVUx (l (q (a jVFG jVE1)))) (b 6 (l (q (a jVi4 jVZ))) (l jVsv)))) (b 10 (b 8 (l jVUy) (b 9 jVUz jVU0)) (b 12 (b 11 jVU1 jVRY) (b 13 jVBJ jVBo)))) (b 21 (b 17 (b 15 jVU3 (b 16 jVU4 jVB1)) (b 19 (b 18 jVRZ jVPB) (b 20 jVKJ jVA9))) (b 25 (b 23 (b 22 jVBh jVPC) (b 24 jVPD jVRa)) (b 27 (b 26 jVU5 (l jVPE)) (b 28 jVRb jVB2))))) (b 43 (b 36 (b 32 (b 30 jVi8 (b 31 jVCz jVi5)) (b 34 (b 33 jVbX jVU6) (b 35 jVU7 jVDI))) (b 39 (b 37 jVDl (b 38 jVDe jVCu)) (b 41 (b 40 (l jVU8) (l jVU9)) (b 42 jVVA jVVB)))) (b 50 (b 46 (b 44 jVVC (b 45 (l (q jVi6)) jVCw)) (b 48 (b 47 jVNA jVCn) (b 49 jVE6 (l (o (q (a jVDV jVm)) (q (a jVD jVX))))))) (b 54 (b 52 (b 51 (l jVi9) jVEY) (b 53 (l jVba) (l jVi7))) (b 56 (b 55 (l (o (q (a (k 26) jVe)) (q (a jVHP (v 1))))) (l (o (q (a (a (a (a (a (a jVFl (v 9)) jVAV) jVr) (v 2)) jVl) jVe)) (q (a (a (a (a (a (a jVf jVC) jVAr) jVc) jVH) jVS) (v 1)))))) (b 57 jVDy jVCf))))))
  (d 45 (uFK 0x90312a) (d 46 (d 7 JB (d 47 (bKB 0x33062c93242aec812e0e40193ba89b32419a5e5f8c17cd9659ed61932ca2090809bcfc326328547d990ed332fc60be6493ca7c74cb248241026f3f8e98ea149766648c18b22a89a48b23062420ffc00be201771e07078890c860780006d70a18a120b079a48a25) (bKB 0x187fa5f1017fc024a426084329024261022422120f959a35075ab66e093242c0bea8f7fe3017a17817be1c39f0ebcbd9122089902284d38633ed9038a23e88f61711ea3c47acb3da8785c23a494e9e1dfd1422103232a1b8fb4e51f68f7fe05c23d23c23eba3c1f047492012580010a565f8e8338e3e3f1c73c608f1ccf04c08235160d8fc07d77fa1f101741e03ebc803b3ca401b08112100a07cea420b9eff7be04c3b9e6f9c26c200f06ee7278f0da984b18485cfc7fd2fcc05e787ee738fc8000780fb9d181ee402c682444854311e123df7fd17e4c0efbccccccf09e880805f02fa3234ee78c0bf164404ae2e1643d6e73dffce02fdecd9b3fc80000bc05e993465cfb017c7200158b4144232e1d0f74105cf7fbdf0261de37d613610078377393c786d4c258c242d7e3fe97e602f83fb39c7e40003c07dce8c0f7201634122242a180f0823df7fd77e4c0ef85fd333333c27a202017c0be8c8d3b9e32b220257170b21eb717f45e01505e65963c8fa2924a3251741208192110a47c8754354fa177bfd4f8130ee93c27bf19e909b0889eeb61b53093484088ca86c3e752bbdfef7c09877793ec67a426c2227bad86d4c24d21022326180f5deff7be04c3bc4f7e33d21361113dd6c36a6126908111930c0791efbfebbf26077de6062e6656427a20253334b6c65644049ac866bdd4a47beffaefc981df7981899995909e88094ccd2db195910126b219af85d4c91ff30fcc0be58c63e32f18c007d252421380f98c01a123132e188fcd2c323fe61f9817cb38c7c65e31800fa4a4842701f318034246265c311f9a587fa720202789c1c24a1c131e3f))) (bKB 0x66e1c8fe4270942f005c304c1c42c20191e107f960b2c3e40b9439890282000c01e6a200c2042a482b1eff2d161f205ca1cc480c01000700f3510a1021524148f481028122100804c042bc209)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[JV,JW,JX,JY].getD i JV) (fun i=>[(uA),(uAQ),((fun t=>jU (t%268435456) (t >>> 28))),(uR),(uP0),(uNA),(uWy),(uBL),(uM),(uAN)].getD i (uA)) (uA) 6 2 4
theorem uCk3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:bZAz x20 x10)
 (r1:bZx x21 x27 x10 x8)
 (r2:bZBg x21 x11)
 (r3:bZJ0 x22 x20)
 (r4:bZBt x22 x20 x8 x18)
 (r5:bZBf x23 x8)
 (r6:bZCX x23 x8 x22)
 (r7:bZAy x17 x30 x12)
 (r8:bZPK x2 x3 x13)
 (r9:bZJd x17 x14)
 (r10:bZAf x8 x15)
 (r11:0≤x8)
 (r12:0≤x18)
 (r13:bZCB x8 x18 x24 x28)
 (r14:bZBM x27 x24 x16)
 (r15:0≤x20)
 (r16:bZAz x20 x27)
 (r17:bZE8 x10 x19)
 (r18:bZDk x28)
 (r19:0≤x0)
 (r20:0≤1+(-1)*x0)
 (r21:bZCa x24 x9 x0)
 (r22:bZEv x24 x9 x0)
 (r23:bZBM x1 x9 x17)
 (r24:bZCr x24 x16 x8 x2 x11 x1)
 (r25:bZAt x25 x23)
 (r26:bZHR x25 x3)
 (r27:0≤x17)
 (r28:bZGb x16 x20 x8 x1)
 (r29:0≤x29)
 (r30:bZJv x5 x19 x8 x2)
 (r31:bZBn x4 x24 x16 x3 x8 x2)
 (r32:bZB3 x4 x24 x16 x3 x8 x2)
 (r33:bZB9 x7 x24 x16 x29 x8 x2)
 (r34:bZBs x6 x5)
 (r35:bZA2 x5 x6)
 (r36:bZAE x4 x7 x6)
 (r37:bZAE x6 x4 x7)
 (r38:bZMH x17 x30)
 (r39:bZA2 x17 x30)
 (r40:bZBM x17 x30 x12)
 (r41:0≤(-1)*x2+x3+64*x13)
 (r42:bZPh x14 x26)
 (r43:0≤-1+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r44:bZa x13)
 (r45:bZV x14)
 (r46:bZV x15)
 (r47:(0≤-2+x8+(-1)*x15+(-1)*x24+(-1)*x9∨0≤1+(-1)*x8+x15+x24+x9))
 (r48:bZCu x16 x9)
 (r49:bZJV x23 x8 x15 x3)
 (r50:(0≤x16+x3+(-16)*x13+2*x14+4*x26+x9+2*x15∨0≤-1+(-1)*x16+(-1)*x3+16*x13+(-2)*x14+(-4)*x26+(-1)*x9+(-2)*x15))
 (r51:(0≤x2+(-32)*x13+x9+2*x15+3*x26∨0≤-1+(-1)*x2+32*x13+(-1)*x9+(-2)*x15+(-3)*x26))
 (r52:bZIU x17 x14)
 (r53:bZHP x17 x14 x12)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (ef2 jVI1 (l jVbV) jVUx (l (q (a jVFG jVE1))) (l jVsv) (l (q (a jVU jVA))) (l jVUy) jVUz jVU0 jVU1 jVRY jVBJ jVBo jVU3 jVU4 jVB1 jVRZ jVPB jVKJ jVA9 jVBh jVPC jVPD jVRa jVU5 (l jVPE) jVRb jVB2 jVi8 jVCz (l (q jVsw)) jVbX jVU6 jVU7 jVDI jVDl jVDe jVCu (l jVU8) (l jVU9) jVVA jVVB jVVC (l (q jVi6)) jVCn jVCw jVEY (l (o (q (a (a (a jVIn jVo) jVp) jVC)) (q (a (a (a jVEe jVM) jVf) (v 9))))) jVjA (l (o (q (a (a (a jVH1 (v 8)) jVo) jVP)) (q (a (a (a jVU jVA) jVM) (v 3))))) (l (o (q (a (a (a (a (a (a jVc (v 3)) jVI2) jVAg) jVHB) (v 9)) jVAX)) (q (a (a (a (a (a (a jVGc jVP) jVLI) jVAi) jVGL) jVC) jVAe)))) (l (o (q (a (a (a (a (v 2) (m (-32) jVL)) (v 9)) jVAX) jVLK)) (q (a (a (a (a jVE9 (m 32 jVL)) jVC) jVAe) jVIz)))) (l jVba) (l (o jVsx jVsy)))
  (bKC 0x1606081fe202fd85c00929098210c05c48500f081121209cbdccd22238056b46a99016be4e03cf11a0c6601e3ce9881ea901e788d053380f1c6f04e9d8f0ff4efbc92041c0dd3264cc7e9b24489830202e7e25f99cbff48fdc646467dc98185c08f5656864e785708f9f26262b0b2145232e1f97049f311edff477de66666784f2e040402f817d191a773c60779f222237170b01eb77a6e5ffa17ef66cd9fe400005e02f4c9a32e7d80be790206c590a211970e8bda8ce04f21727cff33bee674613388627b5a1b13c173871d0204264c322e4f988f1df97fd1df79818b9995909e88094ccd2db19f91111eb01a2f71a4f988f1df97fd1df7981899995909e88094ccd2db19f91111eb01a2f1712a379b7fe85f4cc1832e0d38b240882f4c9a3f017cf24489851090a0685ed68c6f36ffd0be9987065c1a716481105e99347e02f9e489130a212140d0bdad1fe7c80809e23070928704cbcd1202500c1dfe40bf42e00543430900cc0b90c342042840242f6ae4ac58235e1998409e7160231df2ff4774fcf9f1fe8002312640a1320409849090a0685df4b131b0bfcbfe8bf4f676763f680008c64e3ce4640404c28a484c362f3988800085e8b8108ca7098144f2ab0be3fc80b92f263f32022024e01012422111799414320204e0307c129901712328183ef608d8866410e3c6811f13fc83f1cd8b3680023916206181081433424169716362e035e25fc82f8f37173740004731737301040b21a110c0bc12021302011a0a1af8247c66205a3cfe82301d068758e341c42a34202f04a6405c48ca060f301f23ebfd411d4ba4a3d86c541a24a680918a0f0a0bcca0a19010270183d6890128060e257)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JZ,Ja,Jb,Jc,Jd].getD i JZ) (fun i=>[(uFK),(uAA),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uWB),(uDb),(s 3 9 16),(s 3 8 16),(uFh),(uNA),(uWy),(uBL),(uM),(uAN),(uQk),(uI),(uOJ),(uWC)].getD i (uFK)) (uFK) 6 3 5
theorem uCk4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:bZAz x20 x10)
 (r1:0≤x21)
 (r2:bZGJ x21 x27 x10 x8)
 (r3:bZx x21 x27 x10 x8)
 (r4:bZBg x21 x11)
 (r5:bZH7 x22 x20)
 (r6:bZBa x22 x20 x8 x18)
 (r7:bZJk x23 x8)
 (r8:bZBf x23 x22)
 (r9:bZDH x23 x8 x22)
 (r10:bZAy x17 x30 x12)
 (r11:bZPK x2 x3 x13)
 (r12:bZJd x17 x14)
 (r13:bZAf x8 x15)
 (r14:0≤x8)
 (r15:0≤1+x18)
 (r16:bZCB x8 x18 x24 x28)
 (r17:bZAy x27 x24 x16)
 (r18:bZBM x27 x24 x16)
 (r19:0≤x20)
 (r20:bZAz x20 x27)
 (r21:bZIQ x10 x19)
 (r22:bZDk x28)
 (r23:0≤x0)
 (r24:0≤1+(-1)*x0)
 (r25:bZCa x24 x9 x0)
 (r26:bZEv x24 x9 x0)
 (r27:bZBM x1 x9 x17)
 (r28:bZCr x24 x16 x8 x2 x11 x1)
 (r29:bZAt x25 x23)
 (r30:bZHR x25 x3)
 (r31:0≤x17)
 (r32:bZEn x16 x20 x8 x1)
 (r33:0≤x29)
 (r34:bZES x5 x19 x8 x2)
 (r35:bZBn x4 x24 x16 x3 x8 x2)
 (r36:bZB3 x4 x24 x16 x3 x8 x2)
 (r37:bZB9 x7 x24 x16 x29 x8 x2)
 (r38:bZBs x6 x5)
 (r39:bZA2 x5 x6)
 (r40:bZAE x4 x7 x6)
 (r41:bZAE x6 x4 x7)
 (r42:bZMH x17 x30)
 (r43:bZA2 x17 x30)
 (r44:bZBM x17 x30 x12)
 (r45:0≤(-1)*x2+x3+64*x13)
 (r46:bZPh x14 x26)
 (r47:0≤-3+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r48:bZV x14)
 (r49:bZV x9)
 (r50:bZV x15)
 (r51:bZBP x21 x11)
 (r52:(0≤2+x20+x8+(-1)*x23+(-1)*x24+(-1)*x27+(-1)*x16∨0≤-3+(-1)*x20+(-1)*x8+x23+x24+x27+x16))
 (r53:(0≤2+x20+(-1)*x23+x8+(-1)*x27+(-1)*x9∨0≤-3+(-1)*x20+x23+(-1)*x8+x27+x9))
 (r54:bZa x13)
 (r55:bZV x2)
 (r56:bZIU x17 x14)
 (r57:bZEW x12 x14)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 29 (efd jVI1 jVCU (l (q (a (a (a jVW jVm) jVB) (v 8)))) (l jVbV) jVUx (l (q (a jVKn jVE1))) (l jVsz) (l jVjB) jVMO (l jVbb) jVUz jVU0 jVU1 jVRY jVBJ (l (q jVGr)) jVU3 (l (q (a (a jVX jVp) jVAn))) jVU4 jVB1 jVRZ (l (q (a jVIl jVh))) jVKJ jVA9 jVBh jVPC jVPD jVRa jVU5) (b 43 (b 36 (b 32 (b 30 (l jVPE) (b 31 jVRb jVB2)) jVs0) (b 39 (b 37 jVU6 (b 38 jVU7 jVDI)) (b 41 (b 40 jVDl jVDe) (b 42 jVCu (l jVU8))))) (b 50 (b 46 (b 44 (l jVU9) (b 45 jVVA jVVB)) (b 48 (b 47 jVVC (l jVs1)) (b 49 jVCw jVDy))) (b 54 (b 52 (b 51 jVEY (l jVs2)) (b 53 (l (o (q (a (a (a (a (a jVRc (v 8)) jVR) jVp) jVm) jVr)) (q (a (a (a (a (a jVRd jVA) jVU) jVf) jVX) jVc)))) (l (o (q (a (a (a (a jVRc jVR) (v 8)) jVm) jVC)) (q (a (a (a (a jVRd jVU) jVA) jVX) (v 9))))))) (b 56 (b 55 jVCn jVPH) (b 57 (l jVba) (l jVi7)))))))
  (d 48 (uFK 0x90322c) (d 49 (bKD 0x2064d1ab612183fcfe02e07c202fb92002c534a2e835c1210361323cea45fef13c28d04c1de79ce7e01d7190ec11d11d0950a42502587700b75b61222330208fbfef17c31d05c23e6cb3da08d82111c15d15d0ad2590ac0ae23c6628d848c8cb8803ebfde2784da903bec2980b88c0cf4086886c001380821dc291a1ae00125232c1f0fbfcf07a5f202ff814c8b807c9384049070423e4b7146529c42272e4242464c82825622508a24301a101f8fafcfd13f3c9e70530268200a80288d070443f3882fe030cb8e18e47059059841860d42182046844281f0d29c7105cfce271399d93299348647268368281c121b867306fe01862f1e1c791c1720b9a2870d0aa083048cd088583e1a5b8b3a127dd0a146998b144408a04a641a2f0ce5fc5601e0bc002c87a51ea3ce5484a12ea708c9f71425c3f3d65648700300a4a08135160d8fffbe574f71885c0ea0b82889450343f46809a030bc842a0a190102901c1e2f) (bKD 0x19b2529c4864c1797f382fcf9e79fd104f65a25a442af2900b84f1f40704797f8f05fcc4f163644f1684f80007cccd0c9d3d9e0406c24a4650391f1c11e5fe3c17f3d858d913c5a13e0001f33343274f678101b09291940e07c581717e302f98e39e40068a4000a04b13c2287d83093fcfc60be202ff806e94a4480b84089070423f12501b43fb302020298bc1c24a20141f4c47f9f30be40b92d24640c2d6402042834201f9c4866c07c5fc702fc62cda2048e4594108b4500a840cd088563fb03509903872ad009680d6043fff9e177be04c3bc6fac26c200f06ee727930da99471a405aef5273d42a8076f11e0a6a01d9c6f5fe7d9f120efbc92041c0dd3264cc9e9124889834202d5f5ff788f45f9303bef333333c27a202017c0be8c8d3ba6302fc591211b8ba580f95e00ff70b9a7c131df733a3099c4313daf0d89e47165a04084c98623e2ffbc47aefc981df79818b9995909e88094ccd2df19591212eb01a279fd30b0bc005a68c270acfa54e91783889078483f3283ff8479f57047efb3b3b5c000047823d59585919395859f823e1c810108f785148cc8883e3fbc61e01772c96994960300e340e0e11326120fd0ff205e0017631899c7388fe120709a0f0807c7fbe32f902f788998c36a34681d111a35e894204265c2c1f27fbe005c11f140238026f8f3e80023b1e9cc1060a19a110bc7e307d7f70be961b1d92848908c9c3a4c206283c261f2432307d7f03c5fdd29d17ab860d74b02502042640261fddb265080d17fde23d77e4c0efbcc5c4cccac84f4404a66696f8cac89097580d13e0353420345ff788f5df9303bef30313332b213d1012999a5be32b22425d60344f80d491fc3e217802c2d838858402c3e5ef97e617ef4b3803dbf9c142d80e3131c110f8983d7ec2f6a4838078185c388803885070443f46809a030bd7212080c2e51)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js].getD i Je) (fun i=>[(uFK),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uWC),(uWD),(uCV),(uFh),(uTF),(uE4),(uar),(uGG),(uTS),(uF),(uJ),(uP),(uNA),(uOJ),(uWy),(uAN),(uAI),(uQk),(uM),(uAP),(uL),(uFs),(uZt)].getD i (uFK)) (uFK) 6 4 5
theorem uCk5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:bZBg x20 x10)
 (r1:bZAz x20 x10)
 (r2:0≤x21)
 (r3:bZx x21 x27 x10 x8)
 (r4:bZBg x21 x11)
 (r5:bZH7 x22 x20)
 (r6:bZGF x22 x20 x8 x18)
 (r7:bZBa x22 x20 x8 x18)
 (r8:bZJk x23 x8)
 (r9:bZBf x23 x22)
 (r10:bZDH x23 x8 x22)
 (r11:bZAy x17 x30 x12)
 (r12:bZPK x2 x3 x13)
 (r13:bZJd x17 x14)
 (r14:bZAf x8 x15)
 (r15:0≤x8)
 (r16:0≤1+x18)
 (r17:bZCB x8 x18 x24 x28)
 (r18:bZBM x27 x24 x16)
 (r19:0≤x20)
 (r20:bZAz x20 x27)
 (r21:bZIQ x10 x19)
 (r22:bZDk x28)
 (r23:0≤x0)
 (r24:0≤1+(-1)*x0)
 (r25:bZCa x24 x9 x0)
 (r26:bZEv x24 x9 x0)
 (r27:bZBM x1 x9 x17)
 (r28:bZCr x24 x16 x8 x2 x11 x1)
 (r29:bZAt x25 x23)
 (r30:bZHR x25 x3)
 (r31:0≤x17)
 (r32:bZEn x16 x20 x8 x1)
 (r33:0≤x29)
 (r34:bZES x5 x19 x8 x2)
 (r35:bZBn x4 x24 x16 x3 x8 x2)
 (r36:bZB3 x4 x24 x16 x3 x8 x2)
 (r37:bZB9 x7 x24 x16 x29 x8 x2)
 (r38:bZBs x6 x5)
 (r39:bZA2 x5 x6)
 (r40:bZAE x4 x7 x6)
 (r41:bZAE x6 x4 x7)
 (r42:bZMH x17 x30)
 (r43:bZA2 x17 x30)
 (r44:bZBM x17 x30 x12)
 (r45:0≤(-1)*x2+x3+64*x13)
 (r46:bZPh x14 x26)
 (r47:0≤-3+(-2)*x9+(-4)*x15+(-1)*x2+(-1)*x3+(-6)*x26)
 (r48:bZV x14)
 (r49:bZV x15)
 (r50:bZCu x16 x9)
 (r51:bZBP x21 x11)
 (r52:bZa x0)
 (r53:bZLh x8 x15 x24)
 (r54:bZV x2)
 (r55:bZV x9)
 (r56:bZa x13)
 (r57:bZAN x12)
 (r58:bZF9 x20 x10 x15 x1)
 (r59:bZFb x17)
 (r60:(0≤x17+(-1)*x14+(-2)*x12∨0≤-1+(-1)*x17+x14+2*x12))
 (r61:(0≤-5+x17+(-3)*x14∨0≤4+(-1)*x17+3*x14))
 (r62:bZIU x17 x14)
 (r63:bZHP x17 x14 x12)
 : False := by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (b 32 (efg jVPA jVI1 jVCU (l jVbV) jVUx (l (q (a jVKn jVE1))) (l (q (a (a (a jVJ6 jVA7) jVA) jVZ))) (l jVsz) (l jVjB) jVMO (l jVbb) jVUz jVU0 jVU1 jVRY jVBJ (l (q jVGr)) jVU3 jVU4 jVB1 jVRZ (l (q (a jVIl jVh))) jVKJ jVA9 jVBh jVPC jVPD jVRa jVU5 (l jVPE) jVRb jVB2) (b 48 (b 40 (b 36 jVs0 (b 38 (b 37 jVU6 jVU7) (b 39 jVDI jVDl))) (b 44 (b 42 (b 41 jVDe jVCu) (b 43 (l jVU8) (l jVU9))) (b 46 (b 45 jVVA jVVB) (b 47 jVVC (l jVs1))))) (b 56 (b 52 (b 50 (b 49 jVCw jVEY) (b 51 jVjA (l jVs2))) (b 54 (b 53 jVEs (l (o (q (a (a jVIn jVo) jVp)) (q (a (a jVEe jVM) jVf))))) (b 55 jVPH jVDy))) (b 60 (b 58 (b 57 jVCn jVIa) (b 59 (l (o (q (a (a jVbc jVo) jVe)) (q (a (a jVbd jVM) (v 1))))) (l jVag))) (b 62 (b 61 (l (o (q (a (a jVT jVq) jVAP)) (q (a (a jVFq jVK) jVAL)))) (l (o (q (a (a jVBU jVT) jVIh)) (q (a (a (k 4) jVg) jVG3))))) (b 63 (l jVba) (l (o jVsx jVsy))))))))
  (d 48 (uFK 0x90312d) (d 43 (d 49 (uA 0xa1404e) (d 32 (bKE 0x14b24e283bc0b2fcc17a79ce3f02e80469c8424f107c2247a02c388f8a08e9c810e640a902b4002332e3dc78203e151fdce23e50474f8239098504c15a0046cf1fc7840f8506e394bf30bd2c361b1d82e300448463c1c2a0e31422148b941c6d01385eef8263bcd29c74a365066600f6de7050b6308189940bc5c91419d903141c30365f982f83eb0f400c68f21078848c2121197cca07f2ff1e0bf85f8646467fc88085c5c0c8cf09bbe2424b1307092125232e1d8ba3407f2ff3c17f07f193264487e9021e3c397420484ff2449c78712424846643b174460dafd85e50fa878c0333d31c1c2d3110c1c4284c29171c50f1a2fe382fa664c79af2409189328607924225c20848482e171f08d7f70be961b1d8a1f1a1224231f0e950818a100a85ca4ca02388f9411e13c4924f0ba00013027b679fcf082821e103232a190bb1c47ca08f07e2882880da001c76d9e7f3c209867840c8cb0602f40d82f3be04c3bc17a8239a5913a001455db7cf082411642d27270bddf04c77ba7394a365066600f6de7050b6308189940b85cbe07b23f80bc23f3b367da09ec086c499702810be10816c288464c361706614c838da1c0bcbf9c17eec70cb2c87d00265a6db3c20bb2130f920e4141a190a0ebc14cbfc07c2feec70cb3487ea0932d54d1055e925e909191950cc5de0bcbf80f0bf7c6339c87d00b3adbcf10be420446502b17141c8383afa175c8721882ea0c4d9060c11420108b8245) (bKE 0x52cc1b4141d2d62fcc17c5f5e400c0ba97023c2cf1090908465f08e28d0ccbf9c17e0fe6411c70c7b1ec318a1e522030c92152bba50d97f382fc4fae9208e04e92401ec000844f28a619242b572a85fc8ff017c23f833eb09585805f019ca8fb0fb8b1b983970b1b8b9590b292161085e81cd17e305f0fac34c34c9f1c9a20004208c57c784edfcd17e305f0fcd30d327c72688001082315f1e12b3ab3b2660c507721997f80f85fc3facb3da05d820e03f99547046212be287f2c848c8cc0742ee42f2ff01f0bf89f5967b40fb041c09eb2d3e784ef8a1fcb2123232c1c0b9c8665fe782fe1fd32679ab2810380fe62bc381024257a36e4c84908cb8742e50758301191f9608f84facc902160274cc8930618f0f2443ec7860be39a2fe705f89f5d2411c09d248049600043279447f1e162bb2a8398a680c3a51d0465fe782fe2febf260c7817d736e3c2d3d08044e1c9909212140d85c70c5a8fcb047c3fd724810b01fa6809060a00190bcf2443ec78629fc79117f9e0bf8bfafc9831e05f5c99971e1e9e84020ff1e12424281b0b8e542b2fe705fb9ed3249209629e813d0861e515c908191950bc5c506cbf80f0bf0bde079c82d890b93c2780845f55e420246543117c81b442eb20aa39))) (d 49 (uA 0xa1404e) (d 51 Jj (d 50 Je (d 53 (uP 0x5e48810ae) (d 41 (bKE 0x4ee0526061dcd081cba76fd51def0c5ff82e4260eecef3c1e60801e06e71d330b940ee228b0cc204685c3b17286a012fe9207ab40797f153d7cfd019be5603cbc0a03e00c1edef932ff6ecc83b9fe9dc9020e06e9932663ec88f04891831e195ba026d6680f5e4ebfdb0b9df0261dcf37df0803c1bb9c9e3f2994b1a0781753c126303e968153f658ac4203cb9be3fdb0b9df0261dd3786fac26c200f06ee7278f0da994b194840890b8742ebffb11e0bf26077de66666784f440402f817d191a773c605f8b224257172b21f479fd070178002e21823825b02088006338410e38ff6c1617c80bfe053226005464a45c20248442517a03ff988f7e6e08fdf67676b800008f047ab2b0b23270b0b3f047c390201e23de1452332230b9fe4601e001765095214200200704798384d0984c2f0071feda03e202fba401d58600f1220f84089078482e3ff42e4f8263bee674613388627b5a1b13c8e2cb461021326188b8eff5f182f880bef900cd29489217081120f0885e80bffb11e3bf26077de6062e6656427a20253334b6c6564484bac868ff8db7f9517105f202e02cf878fba008eba122141e128bec29c077303599405ffd88f1df9303bef31713332b213d1012999a5b632b22425d64347fc680bffb11e3bf26077de606266656427a20253334b6c6564484bac868ff8d3c2da77141de027b7f0e05fda8c6202ec24423e6242ac21040320150b9c05edf8605fba33001db7304158838c0c70462fe027b7f0e05fda8c62027ec2c9e628ec2104341c140bbc3f7263e74ec08c5d882049060342e49) (bKE 0x13b8503fd0f017800b4f084e159b088c4330773cff43c05e002d342138566c22310cc1dcf7faa20bc00b00f9983e87070930c0705f714e039fe65f05f1017fc0334a522485c2044838211781ad0feec080809e3307092880505f11fecbc2f902e4b4919030959030810a0d0845fe898bf1817e503003f0448c47041c46838221781c0a0e3fca50f803e1017dc900161147c2e09081f08192120a85d7f82bb03ec52077d85301711819e8818203e3b8523435c0424a46503717b76527f28a18997805005d8991f65a24a3920e3251e130b88947000d8e1d))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcP {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zsec zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r14:(zy≤1))
 (r15:(zF≥0))
 (r16:(zF≤1))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r29:(zg1≥0))
 (r41:((zg>0)→(((zm+zi)-ze)≤(za+(2*zQ)))))
 (r42:(zyy≥0))
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r54:bZE9 zg1 zzd)
 (r64:(((zg1-zzd)%2)=0))
 (r86:(((zR-zT)%64)=0))
 (r89:((zg1-(zg1%4))≤zsec))
 :0≤(((((((0+(2*za))+(2*zd))+((-2)*(za%2)))+(2*zi))+(1*zR))+(1*zT))+(6*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk1 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om30
   om5
   om15
   om16
   om137
   om160
   om138
   om139
   om60
   om238
   om111
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r15
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om141 r23)
   (om12 r24)
   r29
   (om190 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om82 r64)
   (om266 r86)
   (om152 r89)
   (by clear * - no;omega)
   om146
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   om117
   (by clear * -;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om222
   om474
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk2 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om30
   om5
   om15
   om16
   om85
   om88
   om75
   om76
   om60
   om238
   om111
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r15
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   r29
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om82 r64)
   (om266 r86)
   (om152 r89)
   (by clear * - no;omega)
   om146
   om8
   om222
   om117
   (by clear * -;omega)
   om18
   om6
   om253
   om474
   om455
   (by clear * -;omega)
   om8
   om467
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx4:ℤ:=(max (za+3*0) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk3 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om5
   om15
   om16
   om85
   om75
   om103
   om76
   om60
   om238
   om111
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r15
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   r29
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om82 r64)
   (om266 r86)
   (om152 r89)
   (by clear * - no;omega)
   om222
   om146
   om6
   (by clear * -;omega)
   om154
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om253
   om475
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk4 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om5
   om33
   om28
   om15
   om16
   om70
   om62
   om97
   om89
   om63
   om60
   om238
   om111
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   r15
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r29
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om82 r64)
   (om266 r86)
   (om152 r89)
   (by clear * - no;omega)
   om146
   om8
   om6
   om135
   (by clear * -;omega)
   (by clear * -;omega)
   om222
   om8
   om253
   om474
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (zth-zdq0-za))
  let zdq2:ℤ:=((1+zmx1)/2)
  let zmx3:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx4:ℤ:=(max (za+3*1) (zmx3))
  let zdq5:ℤ:=((zg1-zzd)/2)
  let zdq6:ℤ:=((zR-zT)/64)
  let zdq7:ℤ:=((zg1)/4)
  let zdq8:ℤ:=((za)/2)
  exact uCk5 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq2) (x12:=zdq5) (x13:=zdq6) (x14:=zdq7) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx4) (x24:=zo) (x25:=zpi) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy) (x30:=zzd)
   om30
   om5
   om33
   om15
   om16
   om70
   om80
   om62
   om97
   om89
   om63
   om60
   om238
   om111
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   r15
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r29
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om82 r64)
   (om266 r86)
   (om152 r89)
   (by clear * - no;omega)
   om146
   om6
   om154
   om135
   om18
   om473
   om8
   om8
   om222
   om186
   om476
   om281
   (by clear * -;omega)
   (by clear * -;omega)
   om253
   om475

end ProximityPrize.SubmissionBinaryLower.uhf
