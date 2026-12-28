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
private abbrev JA:=(uCd 0xb540528498608581)
private abbrev JB:=(uBl 0x28840907)
private abbrev JC:=(uAO 0x1da8040604b4)
private abbrev JD:=(uCd 0x9470495840445951)
private abbrev JE:=(uI 0x9b58786d)
private abbrev JF:=(uIG 0xb4415843434662574441)
private abbrev JG:=(jU 3187470 0x217eb609e49af9ac06e7e0901)
private abbrev JH:=(uAO 0x1da80c0a02b3)
private abbrev JI:=(jU 3187477 0x1ca48e68208222602c47e72e2894958f80ba2f)
private abbrev JJ:=(jU 3187346 0x8e685c2228b23e1921536fc81cb9e9)
private abbrev JK:=(jU 4268698 0x31eacd8703f83fd321468d2204213181528c5bf02251ab506)
private abbrev JL:=(uIG 0x8390635484a441528581)
private abbrev JM:=(uCd 0x8390585f84b98581)
private abbrev JN:=(uHW 0x838d42585f84b98581)
private abbrev JO:=(uXZ 0xc3ca11c209fd93f093db9279862606b0d0c93cdf0fdf43e4fbea842a1a1538a704d50aa37cf8dab19ef8fd0a541b)
private abbrev JP:=(jU 3187349 0x3dc2e0b80284ea96064a94764363c218caa6)
private abbrev JQ:=(s 7 9 9 0x147422090a8b412511aa5)
private abbrev JR:=(uBx 0x9b41616d50415a)
private abbrev JS:=(s 5 8 21 0x85818d5c4e236424228280218c2c4e338641412421)
private abbrev JT:=(jU 3187477 0x92585c221040c01c43c00c90893c91cb1e9)
private abbrev JU:=(uCd 0x9142704959445951)
private abbrev JV:=(uM 0x4a0d26a)
private abbrev JW:=(uO 0x837)
private abbrev JX:=(uB 0x5112ca3)
private abbrev JY:=(jU 9605909 0x42d8bd22c5c5f88b805e381fb916639193e4a413181838ec5f2378e03e88b)
private abbrev JZ:=(jU 11801367 0x229bb9e9b989f78ef46e70316f1341f20f4856372964f841de610263606c1b8efbc46de2681e048b)
private abbrev Ja:=(uLT 0xdb62f48b262f82fc45c02f1c1fb9166391918beac2c7e4a426303073b17d1bc703d086b47)
private abbrev Jb:=(uO 0x835)
private abbrev Jc:=(uB 0x589009a)
private abbrev Jd:=(uBx 0x8e41434b744769)
private abbrev Je:=(uHV 0x22e418401391f4404213500)
private abbrev Jf:=(uB 0x4698caa)
private abbrev Jg:=(uUQ 0x2d5993f924f96f96fc37e449f4070c393dd68753c3a3e0e50706308d558c2c62befc7f8741219c9cf2e353)
private abbrev Jh:=(uDp 0x7afb899e1f61fa5e7133d005e8fa50139e7f47c4c47)
private abbrev Ji:=(jU 6431384 0x160730a4468c05cfc3c9e073a348040dc0e2143c4f26520b11938a050e)
private abbrev Jj:=(s 4 9 30 0x1870b1198060c18030184633190f94ca10c8a02914a18030382597c4021118964861)
private abbrev Jk:=(uTW 0xb362f48b262f82fc45c02f1c1fb9166391918beac2c7e4a4263270fa958be8de38808eb552933)
private abbrev Jl:=(uBa 0x21e)
private abbrev Jm:=(uBe 0x25225091)
private abbrev Jn:=(uLd 0x202022890982f309a62c44a9b5878f11)
private abbrev Jo:=(uM 0x4a4d066)
private abbrev Jp:=(uB 0x505309f)
private abbrev Jq:=(jU 4262669 0xc7b109c0d1153502121d5503)
private abbrev Jr:=(uT8 0x8a66e7a6e6b79ef1de4dccb8307b789a1f20f08563729646de377803cde2ff791b789a0f027b)
private abbrev Js:=(jU 7512722 0xf81fc5e3f83e17a9e7381e418a64f8440127e45fd2f53c4d)
private abbrev Jt:=(uP6 0x3c7c3cc3cf0f723d2f133d0052b0e867fb084e1)
private abbrev Ju:=(jU 7508628 0x7c3f9f0f0ff8f9791bc9ce2e35313f910113958cbd0fef62222f)
private abbrev Jv:=(uSX 0x2c1f03c319e078e8d2fc87880188718c3f047c08b)
private abbrev Jw:=(uAi 0x31f127e493c1b83a8ef86f8927d032c31ff589f98f9299df21b81b89c95f13dc10540dccdc0dc86cb7c7f869fbe0211371376360363)
private abbrev Jx:=(uB 0x5950094)
private abbrev Jy:=(jU 3187470 0x728293e2570215957bc88235e51)
private abbrev Jz:=(uB 0x56100a5)
private abbrev J0:=(uB 0x535209e)
private abbrev J1:=(uB 0x5890098)
private abbrev J2:=(uB 0x4418ea6)
private abbrev J3:=(uDg 0x89414d4b4824276226227b416e2e21)
private abbrev J4:=(jU 6429344 0x7aa8b31e1252d271253c4f29c78fd3ab431f9a0a3030890b390ac9c84acf3f4e9d0e24c2c5f)
private abbrev J5:=(uAp 0x1f2fac66e11ee5e8fe3e4ff0ff27f08f3f3fa3a5caf36c060763329a2c96bf3f87d5fe7e7fb7c0e0de0f6)
private abbrev J6:=(jU 11801123 0x49f7c28923878a4c0526f0de64c24fc80e80a613f14e8f8f0f493e123d844d00201f8048ee12b2ad4c2878500a2ede7d847c984a7784900a02f)
private abbrev J7:=(uUm 0xe1dba9b87308d6cf00e30a53ee7f5b845f)
private abbrev J8:=(ua2 0x10b117922e0be48ba0378707f701651c467f9149060303a1c5f477870e8f7)
private abbrev J9:=(uHs 0x3b1fdf0a8fc3f7cafc7dc7899a2726e48109aa52b22a567e9fd0239122f)
private abbrev JAA:=(uSV 0xf1f0f30f3c3dc8f4bd04f3000cc00484333f98437)
private abbrev JAB:=(d 11 (uaG 0x5c3faf0ff8f9795bc7ce1e2635313f910133dcdcacfc9de868e2222759) (uHs 0x1d8fef879f87ef95f8fb8f13344e4cfd2049643766ca93f4fe811c8913a9))
private abbrev JAC:=(uB 0x5052e9a)
private abbrev JAD:=(uBe 0x25324090)
private abbrev JAE:=(uPL 0x190e15586437c8f944c0c86ca40a6682f89e51b52be1e5e4a8cd09915ab22bd7f2373417c3d54ac8ad9a37)
private abbrev JAF:=(uM 0x4acce61)
private abbrev JAG:=(jU 4229775 0x1e3a1ce3c7d1d6c05509cda39783)
private abbrev JAH:=(uB 0x58d0091)
private abbrev JAI:=(uMT 0x3f06c70227c1f4439ff6e9c59b2e9ecf9016a040942a7f7409fd9d891)
private abbrev JAJ:=(uAO 0x1ca4040104a8)
private abbrev JAK:=(uAC 0x9948432453624d564051)
private abbrev JAL:=(uB 0x54d1c99)
private abbrev JAM:=(uB 0x5511c9a)
private abbrev JAN:=(uB 0x45990a1)
private abbrev JAO:=(uEm 0x2005009d604a0)
private abbrev JAP:=(uAc 0x20490779618c60)
private abbrev JAQ:=(d 130 JAO (d 132 JAP (jU 6298272 0xbd9e4f1bb2d3d1119bc5e8b089fa3919492017454f75b7088d48d16cb229beb6174b82c2f6e43)))
private abbrev JAR:=(uAC 0x9e462f49247840574023)
private abbrev JAS:=(uIS 0x93f0fe049e20477c37c4c0124093e818e1ab086f8029ef8b927ed0ad094848c829204afbed8690eb7523)
private abbrev JAT:=(uA 0xaa544c)
private abbrev JAU:=(uA 0x8c7052)
private abbrev JAV:=(uI 0xa7574151)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU].getD i JA) (fun i=>[(uM),(uB),(uPI),(uD7),(uFN),(uAl),(uFu),(uLs),(uHZ),(uFP),(uAq),(uGQ),(uGP),(uXb),(uB5),(uPL),((fun t=>jU (t%268435456) (t >>> 28))),(uKV),(uBC),(uGf),(uRr),(uLu),(uMu),(uA1),(uPM),(uAF),(uFO),(uAn),(uUe),(uAC),(uFL),(s 5 9 22),(s 5 9 28),(uK),(uQN),(uSW),(s 5 9 23),(uHS),(uGX),(uMF),(s 5 10 20),(s 4 8 29),(s 4 9 33),(uKl),(uFQ),(uIG),(uXI),(uJ4),(uUt),(uUo),(uX3),(uUP),(uZL),(uRn),(uHA),(uEI),(uV7),(uCK),(uHQ),(uBE),(uAz),(uAs),(uaB),(uNL),(uNy),(uPX),(uZJ),(s 5 7 21),(uAM),(uBu),(uSI),(s 5 7 22),(uE),(uFq),(uYm),(uIQ),(uZr),(uXE),(uLi),(s 5 8 21),(s 4 8 28),(uTA),(uXa),(uPa),(uZo),(uTr),(uY9),(uQj),(s 6 8 11),(uCd),(uBG),(uPY),(uJS),(uKK),(uFR),(uYk),(uLo),(s 5 8 20),(uYv),(uPb),(uUb),(uNb),(uGz),(uEa),(uGB),(uAO),(uSa),(uEF),(uZq),(uY8),(s 5 7 14),(uG),(uCE),(uUE)].getD i (uM)) (uM) 8 5 7
theorem uCnH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59:ℤ}
 (r0:bZBg x35 x11)
 (r1:bZAz x35 x11)
 (r2:bZIh x39 x35 x55)
 (r3:bZAg x39 x35 x55)
 (r4:bZAt x40 x11)
 (r5:bZF8 x40 x55 x35)
 (r6:bZCW x40 x11 x55 x35)
 (r7:0≤x45)
 (r8:bZGJ x45 x55 x11 x9)
 (r9:bZx x45 x55 x11 x9)
 (r10:bZBg x45 x29)
 (r11:bZAz x45 x29)
 (r12:bZGw x47 x35)
 (r13:bZGG x47 x35 x9 x32)
 (r14:bZEd x47 x35 x9 x32)
 (r15:bZBf x48 x47)
 (r16:bZCX x48 x9 x47)
 (r17:bZAV x49 x59 x3 x31 x4)
 (r18:0≤x36)
 (r19:bZGJ x36 x55 x11 x9)
 (r20:bZx x36 x55 x11 x9)
 (r21:bZBg x36 x12)
 (r22:0≤x1+x10+(-2)*x13)
 (r23:0≤x37)
 (r24:bZx x37 x55 x11 x32)
 (r25:bZBg x37 x14)
 (r26:bZAt x38 x30)
 (r27:bZAt x38 x31)
 (r28:bZAE x38 x30 x31)
 (r29:bZDj x9 x15)
 (r30:bZAf x9 x15)
 (r31:bZGk x3 x4 x16)
 (r32:bZFC x3 x4 x17)
 (r33:bZAy x3 x4 x18)
 (r34:0≤x6+x5+(-2)*x19)
 (r35:bZDj x6 x20)
 (r36:bZAf x6 x20)
 (r37:bZDj x7 x21)
 (r38:bZAf x7 x21)
 (r39:bZAy x30 x58 x22)
 (r40:bZC3 x30 x58 x22)
 (r41:bZDj x31 x23)
 (r42:bZGw x31 x24)
 (r43:bZJd x31 x24)
 (r44:bZGk x31 x59 x25)
 (r45:bZOE x31 x59 x25)
 (r46:bZOU x41 x25 x59)
 (r47:0≤x42+x51)
 (r48:bZFA x42 x51)
 (r49:0≤x51+(-1)*x4+(-1)*x59+(-2)*x26)
 (r50:0≤3+(-1)*x51+x4+x59+4*x27)
 (r51:bZBg x9 x28)
 (r52:bZAz x9 x28)
 (r53:bZAt x43 x28)
 (r54:bZAt x43 x11)
 (r55:bZAE x43 x28 x11)
 (r56:0≤x44)
 (r57:bZLB x44 x9 x43)
 (r58:bZKD x44 x9 x43)
 (r59:(0≤x46+(-1)*x44∨0≤x46+(-1)*x50+(-2)*x58))
 (r60:0≤x9)
 (r61:0≤x32)
 (r62:bZE2 x9 x32 x50 x57)
 (r63:bZCB x9 x32 x50 x57)
 (r64:bZAy x55 x50 x30)
 (r65:bZBM x55 x50 x30)
 (r66:0≤x35)
 (r67:bZAz x35 x55)
 (r68:bZE8 x11 x33)
 (r69:bZAt x34 x39)
 (r70:0≤x57)
 (r71:bZDk x57)
 (r72:0≤x0)
 (r73:0≤1+(-1)*x0)
 (r74:0≤x59)
 (r75:bZCa x50 x10 x0)
 (r76:bZEv x50 x10 x0)
 (r77:bZAy x2 x10 x31)
 (r78:bZBM x2 x10 x31)
 (r79:bZBO x55 x35 x11 x9 x3)
 (r80:bZBM x40 x9 x3)
 (r81:bZCr x50 x30 x9 x3 x29 x2)
 (r82:bZAt x52 x48)
 (r83:bZHR x52 x4)
 (r84:bZBI x53 x49)
 (r85:0≤x30)
 (r86:0≤x31)
 (r87:0≤x4+x33)
 (r88:bZCr x50 x30 x9 x3 x12 x2)
 (r89:bZEn x30 x35 x9 x2)
 (r90:0≤x58)
 (r91:bZA2 x30 x58)
 (r92:bZES x6 x33 x9 x3)
 (r93:bZDu x6 x33 x9 x3)
 (r94:bZCR x7 x50 x30 x34 x9 x3)
 (r95:bZBb x7 x50 x30 x34 x9 x3)
 (r96:bZBn x5 x50 x30 x4 x9 x3)
 (r97:bZB3 x5 x50 x30 x4 x9 x3)
 (r98:bZB9 x8 x50 x30 x58 x9 x3)
 (r99:bZFU x8 x50 x30 x58 x9 x3)
 (r100:bZA2 x6 x7)
 (r101:bZAE x5 x8 x7)
 (r102:bZA2 x31 x59)
 (r103:0≤x1+x10)
 (r104:0≤x1+x10+(-2)*x13)
 (r105:0≤(-1)*x1+(-1)*x10+2*x13)
 (r106:bZPb x30 x3 x14 x1)
 (r107:bZIX x10 x38 x1)
 (r108:bZHa x33 x34 x53 x10 x50 x15 x1)
 (r109:bZGk x3 x4 x16)
 (r110:bZJz x3 x4 x16)
 (r111:bZFC x3 x4 x17)
 (r112:bZHW x3 x4 x17)
 (r113:bZAy x3 x4 x18)
 (r114:bZBM x3 x4 x18)
 (r115:0≤x6+x5+(-2)*x19)
 (r116:0≤(-1)*x6+(-1)*x5+2*x19)
 (r117:bZNz x30 x58 x8 x6 x20 x56)
 (r118:bZNz x30 x58 x8 x6 x21 x56)
 (r119:bZE8 x22 x56)
 (r120:0≤4*x33+(-1)*x34+(-5)*x53+x10+2*x50+2*x15+x1+(-1)*x3+2*x56+4*x58)
 (r121:0≤21*x33+(-4)*x34+(-24)*x53+11*x10+8*x15+8*x58+3*x1+(-2)*x3+4*x56)
 (r122:0≤74*x33+(-8)*x34+(-92)*x53+38*x10+6*x50+48*x15+50*x58+(-3)*x3+25*x56)
 (r123:0≤38*x33+(-6)*x34+(-44)*x53+22*x10+(-4)*x50+20*x15+8*x58+6*x1+(-1)*x3+4*x56)
 (r124:bZD5 x30 x59 x1 x10 x31 x58)
 (r125:bZD5 x31 x58 x1 x10 x30 x59)
 (r126:bZDj x31 x23)
 (r127:bZAz x31 x23)
 (r128:bZPh x24 x54)
 (r129:bZK7 x9 x32 x50 x58 x30)
 (r130:(0≤(-1)*x50+2*x10+4*x59∨0≤(-1)*x31+x59))
 (r131:bZBf x54 x41)
 (r132:bZBf x53 x42)
 (r133:bZAt x53 x42)
 (r134:bZFV x51 x59 x3 x31 x4)
 (r135:bZFH x34 x50 x31 x3 x1 x10 x30 x51)
 (r136:0≤x51+(-1)*x4+(-1)*x59+(-2)*x26)
 (r137:0≤(-1)*x51+x4+x59+2*x26)
 (r138:bZOU x54 x27 x59)
 (r139:0≤x10+2*x59)
 (r140:0≤x50+2*x58)
 (r141:bZH2 x35 x10 x31 x58 x9 x46)
 (r142:0≤-1+(-1)*x33+2*x53+(-1)*x50+(-2)*x15+(-2)*x58+(-1)*x56+(-1)*x54)
 (r143:bZV x24)
 (r144:(0≤-1+x35+(-2)*x11+(-1)*x45+x55+(-1)*x30+(-1)*x58+(-1)*x22+(-1)*x50+(-1)*x57∨0≤(-1)*x35+2*x11+x45+(-1)*x55+x30+x58+x22+x50+x57))
 (r145:bZV x21)
 (r146:bZV x15)
 (r147:bZBP x45 x29)
 (r148:bZKx x30 x58 x22 x31 x23)
 (r149:bZB4 x9)
 (r150:bZV x25)
 (r151:(0≤(-1)*x11+x21+3*x50+(-1)*x30+x3+(-2)*x4+(-7)*x33+4*x34+3*x53+(-11)*x10+(-3)*x15+(-3)*x1+(-7)*x17+x22+(-1)*x56+(-1)*x58∨0≤-1+x11+(-1)*x21+(-3)*x50+x30+(-1)*x3+2*x4+7*x33+(-4)*x34+(-3)*x53+11*x10+3*x15+3*x1+7*x17+(-1)*x22+x56+x58))
 (r152:(0≤-1+(-1)*x20+x21+x51+x34+(-1)*x31∨0≤x20+(-1)*x21+(-1)*x51+(-1)*x34+x31))
 (r153:(0≤x45+(-1)*x55+x11+x9+(-1)*x29+x30+2*x10+(-1)*x2+x31+3*x3+(-1)*x4+(-1)*x16+(-1)*x23+x7∨0≤-1+(-1)*x45+x55+(-1)*x11+(-1)*x9+x29+(-1)*x30+(-2)*x10+x2+(-1)*x31+(-3)*x3+x4+x16+x23+(-1)*x7))
 (r154:(0≤-2+x31+(-2)*x24+x4+x26+x53∨0≤1+(-1)*x31+2*x24+(-1)*x4+(-1)*x26+(-1)*x53))
 (r155:bZHP x31 x25 x23)
 (r156:(0≤x3+6*x17+x21+(-2)*x50+(-1)*x30+(-6)*x10+x9+(-14)*x33+x22+(-5)*x56+2*x34+17*x53+(-8)*x15+(-9)*x58+(-1)*x23+3*x24+x51∨0≤-1+(-1)*x3+(-6)*x17+(-1)*x21+2*x50+x30+6*x10+(-1)*x9+14*x33+(-1)*x22+5*x56+(-2)*x34+(-17)*x53+8*x15+9*x58+x23+(-3)*x24+(-1)*x51))
 (r157:(0≤(-1)*x30+(-1)*x4+(-1)*x18+x22+x31+(-1)*x23+2*x24+(-1)*x53+x15+x58∨0≤-1+x30+x4+x18+(-1)*x22+(-1)*x31+x23+(-2)*x24+x53+(-1)*x15+(-1)*x58))
 (r158:(0≤-1+(-1)*x11+(-3)*x3+x16+(-1)*x7+x21+x23+x51+(-2)*x59+(-1)*x27+x55+(-1)*x30+(-1)*x9+(-1)*x10∨0≤x11+3*x3+(-1)*x16+x7+(-1)*x21+(-1)*x23+(-1)*x51+2*x59+x27+(-1)*x55+x30+x9+x10))
 (r159:(0≤(-1)*x45+x55+(-1)*x11+(-1)*x9+(-1)*x31+(-1)*x3∨0≤-1+x45+(-1)*x55+x11+x9+x31+x3))
 (r160:(0≤-1+(-1)*x11+(-1)*x15+x55+(-1)*x30+(-1)*x0+(-1)*x3+(-1)*x13+x38∨0≤x11+x15+(-1)*x55+x30+x0+x3+x13+(-1)*x38))
 (r161:bZB4 x28)
 (r162:(0≤x35+(-1)*x11+x51+x30+(-1)*x4+(-2)*x16+x22+(-1)*x56+(-1)*x33+x53+(-1)*x15+(-1)*x58+(-1)*x31∨0≤-1+(-1)*x35+x11+(-1)*x51+(-1)*x30+x4+2*x16+(-1)*x22+x56+x33+(-1)*x53+x15+x58+x31))
 (r163:(0≤1+(-1)*x9+(-1)*x7+x51+x50+(-1)*x31+(-2)*x3+x30+(-1)*x17+x24+x38+(-1)*x59∨0≤-2+x9+x7+(-1)*x51+(-1)*x50+x31+2*x3+(-1)*x30+x17+(-1)*x24+(-1)*x38+x59))
 (r164:(0≤x55+(-1)*x11+(-1)*x9+(-1)*x7+x21+(-1)*x59+x51+(-2)*x3+x31∨0≤-1+(-1)*x55+x11+x9+x7+(-1)*x21+x59+(-1)*x51+2*x3+(-1)*x31))
 (r165:(0≤1+(-1)*x9+x16+4*x17+x23+x50+x30+(-1)*x29+(-1)*x2+x5+(-1)*x19+(-3)*x59∨0≤-2+x9+(-1)*x16+(-4)*x17+(-1)*x23+(-1)*x50+(-1)*x30+x29+x2+(-1)*x5+x19+3*x59))
 (r166:(0≤x13+2*x25+x59+x6+x9+2*x3+x22+(-1)*x53+x15+(-1)*x31∨0≤-1+(-1)*x13+(-2)*x25+(-1)*x59+(-1)*x6+(-1)*x9+(-2)*x3+(-1)*x22+x53+(-1)*x15+x31))
 (r167:(0≤(-1)*x5+x19+x10+x30+(-1)*x53∨0≤-1+x5+(-1)*x19+(-1)*x10+(-1)*x30+x53))
 (r168:(0≤1+(-1)*x7+2*x30+(-2)*x31+x50+(-1)*x9+(-2)*x3+(-1)*x17+x24+(-1)*x53+x38∨0≤-2+x7+(-2)*x30+2*x31+(-1)*x50+x9+2*x3+x17+(-1)*x24+x53+(-1)*x38))
 (r169:(0≤-1+(-1)*x9+2*x15+(-2)*x58+(-1)*x50+2*x17+x42+x51+(-1)*x26+(-1)*x24∨0≤x9+(-2)*x15+2*x58+x50+(-2)*x17+(-1)*x42+(-1)*x51+x26+x24))
 (r170:(0≤-1+(-1)*x11+(-1)*x3+x18+x21+x30+(-1)*x58+(-1)*x22+(-1)*x31∨0≤x11+x3+(-1)*x18+(-1)*x21+(-1)*x30+x58+x22+x31))
 (r171:(0≤-1+(-1)*x11+(-1)*x9+(-1)*x25+(-1)*x59+x55+(-3)*x3+(-1)*x7+x4+x16+x23+(-1)*x58+(-1)*x10∨0≤x11+x9+x25+x59+(-1)*x55+3*x3+x7+(-1)*x4+(-1)*x16+(-1)*x23+x58+x10))
 (r172:(0≤x50+2*x30+(-1)*x9+(-2)*x3+(-1)*x5+x4+x10+(-1)*x13+(-1)*x24+x38∨0≤-1+(-1)*x50+(-2)*x30+x9+2*x3+x5+(-1)*x4+(-1)*x10+x13+x24+(-1)*x38))
 (r173:(0≤-1+x21+x28+x10+(-1)*x33+x6+x3+(-1)*x5+x30∨0≤(-1)*x21+(-1)*x28+(-1)*x10+x33+(-1)*x6+(-1)*x3+x5+(-1)*x30))
 : False := by
 exact Gap74.uci (jYs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59)
  (efBy (l jVhb) (l (q jVZA)) (l (q (a (a jVAQ jVEo) jVBa))) (l (o jVKF (q (a (a jVAm jVDs) jVBx)))) (l (q (a jVA1 jVG))) (l (q (a (a jVA1 jVBa) jVAW))) (l (o (q (a jVAZ jVJ)) (q (a (a jVAZ jVBx) jVAO)))) jVLH (l (q jV3Y)) (l (o jVPM (q jV3Z))) (l (q (a jVax jVCI))) (l (q (a jVBK jVBu))) (l (q (a jVBZ jVLL))) (l (q (a (a (a jVBZ jVEo) jVC) jV3))) (l (o (q (a jVBg (m 4 jVAO))) (q (a (a (a jVBg jVDs) (v 9)) jV5)))) (l (q (a jVAw jVBg))) (l jV3a) (l (o (q (a (a jVDC jVGQ) jVP)) (q (a (a jVDC jV1) jVY)))) jVFA (l (q (a (a (a jVAK jVBx) jVG) (v 9)))) (l (o jVHx (q (a (a (a jVAU jVBa) jVJ) jVC)))) (l (q (a jVJb jVAP))) (l jV3b) jVEK (l (o jVFW (q (a (a (a jVAS jVBa) jVJ) jV5)))) jVdV (l (q (a jVAd jVa))) (l (q (a jVAd jVt))) (l (o (q (a jVAM jVy)) (q (a jVAM jV1)))) jVVP jVVQ (l jVoq) (l jVor) (l (q (a jVDc jVAq))) (l (q (a jVMQ jVAs))) (l (q (a (v 6) jVA7))) (l (q (a jVGJ jVBO))) (l (q (a (v 7) jVA6))) (l (q (a jVD5 jVBX))) (l (q (a (a jVa jVIW) jVA4))) (l (q (a (a jVPU jVCq) jVBI))) (l (q (a jVt jVA2))) (l (q (a jVt jVGF))) (l (q (a jVRo jVFY))) (l (q (a (a jVt jVGQ) jVH0))) (l (q (a (a jVRo jVDE) jVIk))) (l (q (a (a jVAb jVH0) jVTB))) (l (q (a jVAY jVBW))) (l jV3c) (l (q jV3d)) (l (q (a jV3e jVHZ))) (l (q (a jVGO jVBn))) (l (q (a jVC jVBd))) (l (q (a jVBQ jVu))) (l (q (a jVBQ jVG))) (l (o (q (a jVA3 jVz)) (q (a jVA3 jVJ)))) jVG0 (l jV3f) (l (o jVJI (q (a (a jVUg (v 9)) jVA3)))) (l (o (q (a jVBV jVBT)) (q (a (a jVBV jVCC) jVQF)))) jVDD jVDO (l (q (a (a (a (v 9) jV3) jVPh) jVEB))) (l (q (a (a (a jVC jV5) jVKd) jVC9))) (l (q (a (a jVBa jVCC) jVCE))) (l (q (a (a jVBx jVBb) jVBf))) jVD7 (l (q (a jVAW jVIC))) (l (q (a jVAD jV0))) (l (q (a jVAR jVAQ))) (l (q jVC9)) (l (q (a (k 1) jVEB))) jVA9 jVBh (l (q jVDE)) (l jV3g) (l jV3h) (l (q (a jVRn jVCe))) (l (q (a jVJj jVCL))) (l (o (q (a (a jVBa jVAW) jVJ)) (q (a (a (a jVBa jVAW) jVC) jVAV)))) (l jV3i) (l (q (a (a jV3j jVd) (v 2)))) (l (q jVUa)) (l jV3k) (l (o (q jVB6) (q (a jVB6 jVCB)))) jVC2 jVCl (l (q (a (v 4) jV0))) (l (q (a (a jV3j jVI) (v 2)))) (l (o jVEz (q (a (a jVAW (v 9)) jV7)))) (l (q jVCq)) (l (o jVEz (q jVIW))) (l (q (a (a (a jVAx jV4) jV6) jVBA))) (l (q (a (a (a jVAy jV0) jVAF) jVBC))) (l (q (a (a (a (a (a jVAk jVCC) jVCE) jVAC) jV6) jVBA))) (l (q (a (a (a (a (a jVAh jVBb) jVBf) jVAR) jVAF) jVBC))) (l (q (a (a (a (a (a (v 5) jVCC) jVCE) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a jVE jVBb) jVBf) (v 4)) jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVCC) jVy) jVIW) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVBb) jVa) jVCq) jVC) jVP))) jVHf jVI5 (l (o jVDA (q jVGQ))) jVGp (l jV3b) (l (q (a (a jVe jVD) jVAT))) (l (q (a (a (a jVy (v 3)) jVK) (v 1)))) (l (q (a (a jVD jVF3) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jV0) jVI6) jVMY) jVFN) jVWU) jVAX) jVBF))) (l jVoq) (l (q (a jVD9 jVCM))) (l jVor) (l (q (a jVD9 jVMJ))) (l (q (a jVDc jVAq))) (l (q (a jVD9 jVA0))) (l (q (a jVMQ jVAs))) (l (q (a (a jVQ jVE) jVAt))) (l (q (a (a (a (a jVgT (v 8)) (v 6)) jVA7) jVBz))) (l (q (a (a (a (a jVgT (v 8)) (v 6)) jVA6) jVBz))) (l (q (a jVA4 jVBz))) (l (q (a (a (a (a (a (a (a (a (a jVKG jVAR) (m (-5) jVBG)) jVB) jVKd) jVAX) (v 1)) jVP) jVHb) (m 4 jVCq)))) (l (q (a (a (a (a (a (a (a (a (m 21 jV0) jVI6) (m (-24) jVBG)) jVFN) jVFx) (m 8 jVCq)) jVBF) jVAV) jVWy))) (l (q (a (a (a (a (a (a (a (a (m 74 jV0) jVXl) (m (-92) jVBG)) (m 38 jVB)) (m 6 jVBb)) (m 48 jVM)) (m 50 jVCq)) jVCo) (m 25 jVBz)))) (l (q (a (a (a (a (a (a (a (a (a (m 38 jV0) jVbr) (m (-44) jVBG)) (m 22 jVB)) jVWU) (m 20 jVM)) (m 8 jVCq)) jVDz) jVP) jVWy))) (l (o (q (a (a (a jVBf jVYD) jVe) jVB)) (q (a (a (a jVa jVDE) jV1) jVIW)))) (l (o (q (a (a (a jVCL jVJo) jVe) jVB)) (q (a (a (a jVt jVCq) jVy) jVGQ)))) (l (q (a jVt jVA2))) (l (q (a jV1 jVBD))) (l (q (a jVGF jVC8))) (l (o (q (a (a (a jVC jV5) jVKd) (m 4 jVCq))) (q jVgT))) (l (o (q (a (a jVCC jVAG) (m 4 jVDE))) (q (a jV1 jVDE)))) (l (q (a jVC8 jVBH))) (l (q (a jVBG jVAp))) (l (q (a jVB6 jVAY))) (l (o jV3l (q (a jVWT jVY)))) (l (o (q (a (a (a (a (a jVAR jVCC) jVCL) jVAV) jVe) jVB)) (q (a (a (a (a jVAR jVCC) jVCL) jVCE) jVRH)))) (l (q jV3d)) (l (q (a (a (a jVB4 (v 4)) jVDE) jVBl))) (l (q (a (a jVC8 jVIu) jVTB))) (l (q (a jVB jVYD))) (l (q (a jVBb jVJo))) (l (o jVFD (q (a (a (a (a (a jVAG jVJm) jVJo) (v 9)) jVAW) jVBj)))) (l (q (a (a (a (a (a (a jVGo jVFL) jVCC) jVAe) jVQF) jVCx) jVE0))) (l jVQK) (l (o (q (a (a (a (a (a (a (a (a jVIx jVAD) jVBK) jVBa) jVy) jVIW) jVb) jVCC) jVEB)) (q (a (a (a (a (a (a (a jVZA jVA5) jVBx) jVa) jVCq) jVO) jVBb) jVC9)))) jVKk jVEY (l (o (q (a jVUX jVd)) (q (a jVA5 jVw)))) (l (o (q (a (a (a (a jVIf jVIW) jVb) jV1) jVU)) (q (a (a (a jVgT jVO) jVt) jVR)))) (l jVSZ) (l jVdd) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVJ jVW) (m 3 jVBb)) jVy) (v 3)) jVAl) jVgU) jVNk) (m 3 jVBG)) (m (-11) jVB)) jVD8) jVDP) (m (-7) jVT)) jVO) jVCx) jVIW)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVHO jVx) (m (-3) jVBb)) jVa) jVP) jVAu) (m 7 jV0)) jVI6) (m (-3) jVBG)) jVFN) jVEi) jVBF) (m 7 jVT)) jVb) jVBz) jVCq)))) (l (o (q (a (a (a (a jVGU jVW) jVBW) jVAC) jV1)) (q (a (a (a (a jVS jVx) jVB4) jVAR) jVt)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jV3Y jVw) jVa) jVAG) jVH) jVt) jVCi) jVY) jVr) jVR) (v 7))) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVUX jVBa) jVJ) jVC) jVd) jVy) jVAA) (v 2)) jV1) jVCo) (v 4)) jVc) jVU) jVF)))) (l (o (q (a (a (a (a jVYE jVBN) (v 4)) jVV) jVBG)) (q (a (a (a (a jVLw jVBS) jVY) jVs) jVB6)))) (l (o (q (a (a jVYE jVB8) jVR)) (q (a (a jVLw jVCG) jVU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (v 3) (m 6 jVT)) jVW) jVPh) jVy) jVeu) (v 9)) (m (-14) jV0)) jVO) (m (-5) jVBz)) jVDZ) (m 17 jVBG)) jVLP) (m (-9) jVCq)) jVR) jVKR) jVBW)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVHV (m (-6) jVT)) jVx) jVKd) jVa) jVMf) jVC) (m 14 jV0)) jVb) (m 5 jVBz)) jVDY) (m (-17) jVBG)) jVFx) (m 9 jVCq)) jVU) jVLR) jVB4)))) (l (o (q (a (a (a (a (a (a (a (a (a jVy jVY) jVn) jVO) jVt) jVR) jVBS) jVB6) jVM) jVCq)) (q (a (a (a (a (a (a (a (a (a jVIf (v 4)) jVZ) jVb) jV1) jVU) jVBN) jVBG) jVo) jVIW)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVDn jVCo) jVc) jVF) jVW) jVU) jVBW) jVTB) jVm) jVBa) jVy) jVC) jVD)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVG jVCi) jVr) (v 7)) jVx) jVR) jVB4) jVYD) jVX) jVBx) jVa) (v 9)) jVB)))) (l (o (q (a (a jV3Z jV1) jVP)) (q (a (a (a (a (a jVcR jVBx) jVG) (v 9)) jVt) (v 3))))) (l (o (q (a (a (a (a (a (a (a jVDn jVo) jVBa) jVy) jVj) jVP) jVk) jVAM)) (q (a (a (a (a (a (a (a jVG jVM) jVBx) jVa) (v 0)) (v 3)) jVL) jVAd)))) (l (o jVNK jVC5)) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVAO jVJ) jVBW) jVa) jVY) jVAn) jVO) jVCx) jV4) jVBG) jVo) jVIW) jV1)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVKt jVG) jVB4) jVy) (v 4)) jVAj) jVb) jVBz) jV0) jVB6) jVM) jVCq) jVt)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVEj jVF) jVBW) jVBb) jV1) jVAV) jVa) jVg) jVf) jVAM) jVGQ)) (q (a (a (a (a (a (a (a (a (a (a jVIK (v 7)) jVB4) jVCC) jVt) jVAr) jVy) jVT) jVp) jVAd) jVDE)))) (l (o (q (a (a (a (a (a (a (a (a jVBa jVJ) jVC) jVF) jVW) jVGQ) jVBW) jVAV) jVt)) (q (a (a (a (a (a (a (a (a (a jV2 jVBx) jVG) (v 9)) (v 7)) jVx) jVDE) jVB4) jVAr) jV1)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVEj jVc) jVCm) jVU) jVBb) jVa) jVw) jVH) (v 5)) jVi) (m (-3) jVDE))) (q (a (a (a (a (a (a (a (a (a (a jVIK jVr) jVCa) jVR) jVCC) jVy) jVd) (v 2)) jVE) jVh) (m 3 jVDE))))) (l (o (q (a (a (a (a (a (a (a (a (a jVL jVCG) jVDE) (v 6)) (v 9)) jVAr) jVO) jVB6) jVM) jV1)) (q (a (a (a (a (a (a (a (a (a jVFo jVB8) jVGQ) jVQ) jVC) jVAV) jVb) jVBG) jVo) jVt)))) (l (o (q (a (a (a (a jVE jVh) jVB) jVa) jVB6)) (q (a (a (a (a jVEJ jVi) jVD) jVy) jVBG)))) (l (o (q (a (a (a (a (a (a (a (a (a jVD5 jVBf) jVCe) jVBb) jVC) jVAV) jVg) jVf) jVB6) jVAM)) (q (a (a (a (a (a (a (a (a (a jVQ9 jVCE) jVCL) jVCC) (v 9)) jVAr) jVT) jVp) jVBG) jVAd)))) (l (o (q (a (a (a (a (a (a (a (a jVDq jVAX) jVQF) jVCC) jVAz) jVAY) jVBW) jVs) jVp)) (q (a (a (a (a (a (a (a (a (v 9) jVAe) jVJo) jVBb) jVAo) jVAp) jVB4) jVV) jVf)))) (l (o (q (a (a (a (a (a (a (a jVDn jVP) jVZ) jVW) jVa) jVIW) jVb) jV1)) (q (a (a (a (a (a (a (a jVG (v 3)) jVn) jVx) jVy) jVCq) jVO) jVt)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVDn jVC) jV9) jVGQ) jVBa) jVCo) jVF) (v 4)) jVc) jVU) jVIW) jVD)) (q (a (a (a (a (a (a (a (a (a (a (a jVG (v 9)) jVv) jVDE) jVBx) jVCi) (v 7)) jVY) jVr) jVR) jVCq) jVB)))) (l (o (q (a (a (a (a (a (a (a (a (a jVBb jVBf) jVC) jVAV) jVE) (v 4)) jVB) jVk) jVp) jVAM)) (q (a (a (a (a (a (a (a (a (a (a jV2 jVCC) jVCE) (v 9)) jVAr) (v 5)) jVY) jVD) jVL) jVf) jVAd)))) (l (o (q (a (a (a (a (a (a (a jVF6 jVu) jVB) jV4) (v 6)) (v 3)) jVE) jVa)) (q (a (a (a (a (a (a (a jVx jVz) jVD) jV0) jVQ) jVP) (v 5)) jVy)))))
  (d 143 (uM 0x4e0d46b) (d 6 (bKA 0x24860860803873aa3c14650a47823e1474051078591e26c381d88f51088d12452681c4ce479fc45e364fc4623f12c40e422b0af022b7af5f07ae4c29af835f630e0f5e8521eb17d2f7d1782f635f5ac358b84e25c58866262f9af9f8f59beafd63ac7e51608658a291a04f65468ec606a5fc12f8ed877c0efbc8097e86432f1ff9fe4fb0e7485222a087a10fc116f21ecae3be7e32e9e71be91a47e12e022dca23208f45a97f04be3b61df03bed4025fa190cbc7fe7f93ec39d21488a821e843f045b507b2ec7e3be7e32e9f61be91a47e12e022dca23307e63d49f049c381528df037d84049e82430e3df37c8f1f8df498262124a52b406119c6f9f8c3bf4c531fc6101a222d06ee7d51f828f226a47e08fdab8147d032a303f43f195187190f80fb11fa0e00e19744b24b50f4573391f9fd189fabc384387f2e89623485ee7aa3e0a394548f823f0a3d04a307c2d4789b8781ec47d46118d29294a8804a10a1c8f9fc62f8da9f8c9f4a2822d04f86a8f051a3d08f047c28e80678508fe10701c7e7a1071a09c5a5811e47a79e34290bf20e4022583ee7d51f828f34588fe147d06428e1fa5dfa1f03e674a92ca5a380961c50c97c8fcfc51cbf7fa542422802eaaa753c0381e13) (d 146 (uB 0x5553a9e) (d 48 (uGQ 0x73aa3c14654c47c28e80aa0f0923c45870399e49229248648f2f91e7f5178c9df26) (d 84 (uGP 0x39d51e0a32a2f9474055078491e22c381c8e47b9248a4921923d3f5178c9df26) (d 100 (bKA 0x13c2210070d5d537829b264be5374213309e1310e25e04e627146a33e467c33066504ef15e6827194ecc678cc4b8cf8663184919c5f2bd64ca237d2ff097ea99792fcb83a197c77f12e9fd1f94b3de1dcada1df880101458ef421f843e6e2d8c65e9e0ccc77e201403b184a74775378536d39794d97044fe13c001fe78972fc33d1392317cf39e46bc979fdfca7900174633cf470b4129815c87b5f457c22bb722b97075c61fd1c5be3f899f9773c638ca98177a2ef1202421238f9752e3624726669fc65fd4c5de241483b18ca76aea9bc14db794dd0434f08043cb868213891ae78e78198199139af12f293813a162bd3c6012f9e066871509f80eb53c1a9b79a9d0636f08a439278fa43715b1fe7a1b9c20678c229b81ba052bdbc6292f9e8f1346f1108038b7517822dbc8ba0378710f701661c46a2f917c2c1647391498e71012bde3c4b8be16311295c622692f029075a4f0693671678349d0a21678af01e43bb86722b80db14fc94fc5385390dfde816830dfe2b27c59e6bc4792e53f14e34e67df11a48f65468ed81f4bfe12fe7797e5825fcb87a197e3ff8175fe9fc858995a1dfca4148822f1e21fc21f9b08bc7e59ef4b197d39d998efe521a4338b21a8253a3990ea2fa5ff097f3bcbd4c12fe5c3d0cbf1ffc0baff4fe42c4cad0efe520a441178f10fe10fcd845e3d4cf7aef3f197d3d9998efe521a4338b21a8253c3b10f89f493e124e390544ac2e09272e0f4303c77f80ba7fa3f9058b8d9e8d9e2642654043e5ea5e37010f0ba98c0f6c6cf132532668021a925383810e6af53785368c95a3029b2e089fc278003fcf12e5f867a272462f9e73c8d792f15a329bf94f200979e8e298ff6ea2f045b7917406f0e21ee02cc388d45f22f8582da4524180c0e8857bc789717c2d0e230ef11d6e783736f373a0c6de1348720f042b0dc52c7fde47840ef18441b01b03740257b78cd25fbd1e278de1b) (d 17 (uGQ 0x3ba93c126401b2b927405d1921de12439ed46f7641050832c3663f4e4b3338deaf66) (d 145 (bKA 0x10072c61f8c9f049dbc93d029851f85078ff78ef03606c49a2524a844479b85b9f1c2a28cfbc0d8b8138a4d85335c0c9e4c89c89219694443040cf5940a41c778e93c1a4d9c59e0d27428859e0dc2591f9c8ae036c53f253f14e14e437f7a05a0c37f8ac9f1679af1964b94fc538d399f7c46923d9428b02ccbf84becc5012f97035968fce1fce9d83ddc1d9075de26961dd43a874ac26148514f2c828f9619f79bab12522f18e2a60d7993e093b390024f40a613fef21a1bc9a9ab02a45c77a230564ec9d9254024416fac70a8e33ef37a512222d17e5318ef3a4f0d26dcd265c14ace06e12c8ece132b80dab38b3a29fa53f14e14eb7e1ed04d01bdfb1d9cabca586cac5e53f14e54e66df2189253c3990fb737985e10b6e42cb8013d88fb04cd8f95f4af8ac2b1b24892261da3626d15db9d89657c56558ff73dc14f093c14725383090e31cf993c24d4179265c0a27c8fe1338f8de8de3434804e4a42680710638979f258de349c0362596e0f) (d 16 (jU 11770653 0xc5e187cfaf83d7379ebd06661e8f7e061f0f80c3e4cf14c133c099813328472594b028640e848145bd33c0e789a2501c2a11e) (d 125 (d 101 (uAn 0x124fe3c50bfe46860a227fb07190b231f98d982191a00831d4c558cf65706) (d 129 (d 144 (d 141 (uUe 0x75f08f7e3d781eb0fb8673d6a00ccc3a1d33898714ce407c061923df699c5339c794096412c5f63c627e63d8c7b53a3df489d8c599d3391f6283a3311e5207c9) (d 135 (uAn 0x345c1fc7b2b78fcc1cfe2360e565276b6475251447121253d93d0cf64f7571) (d 79 (jU 13998751 0x422161f848fc5c3e2e19bee1a80b392e87e6e325c79b905f0496523cf9b8f3736b6c2d1ac7190e31ff6c48c491a9e479677673467e6e47df008981adb8b469) (d 89 JA (d 55 (d 28 (bKA 0xcc8209aed5b389615a06716082897c9825289b4f92cea693ca05105148a72f292361d68d0bd54689824c015eb21faee388e8229d50a2bfba6091d77f408a7c8eb028cd5089843a18cd25c2e8835a342953405080221d5767529531c8011e93ec475cd60519b1a0f8875290616a5138bd211e5220f521e104c4d26249303b3a3c7a3d9a5e4794947d4aa58d262447d8ba2568844a5cf8aa91b08312a1198877c155ac7816993b07680f121a90f0a318a98e31eca1746ab9fb8c54c4be54e4f5da5e3d8f36788f19df90f3d8f2e63b70b4daf6848894f8d843955ac7816993b07680f121a90f0a318b18eca1746ab9fb8c54c4be54e4f5da5e3d8f36788f19df90f3d8f2e63b70b4daf6848894f0d243956028545a0d010ea1223414666839369861a71a1871b2090288e10d1271a648dcb82025a02d818879d2512a3b349b4f9f030db2f169752bc29e0fc99f34c16cbce5c8d24e3456ef2397a44162dfb71e00f11f2dda4745708e0f8679ac4ecf4988633a3b91ec401a7eb8f00409a1d0dc87a04f07071135030be4864bc0074e904e982e6be364c300c5454686ac3f80219931b75e2001468a7c4b21e30e0e48e88234fd411d4603161210f2c59d99ece511e809273788a8c219a7a248ec258fdca584c45cad0274f8130c58d068c131c5f490a104012027121d31cf99f972e49e4750e4111f9944ec4e3f64f0519aa2138879862c68346098e2fa48508200b1121d31cf99f972e49e4750e4111f9944ec4e3f64f0519aa112c87325488d9563714b405b0310f944aa69369d4f27c98e27a6078bc2e493263409d2aac0b35e67fa085a1fa573fcf388008245341e90f204428081002030846254219c50276028d58c28140984c311941123363b01d01fa0e602854420506808750911b70726d31034e3430e06a13c51182191fe38ca043044b41413aa58192a51cb3434bc827f54c06145301810e4468985500244c242d1c03cf70b246248bf093096a90b020a1de49) (bKA 0x2992e9a4a28074664da547608d56c7635d350327b0af37de33d10db3536402d057e47caf95d60b55fd74d60c9ed2badfc33d107ecd4d935c451483be4779c8f95d60411a9b0e4875a458ce96d0426b7b1ba471472aa5e620421b415f391832b8c1859892a97601c5f11e310c153e3e863e86257919ad04d6e40753fdca1a453d02294a37515f3c482b2e30616623f39223a72f313e47ff76434246fb50e090e61aa52a4876649a6d3ca404a9c306acd8702f96a8428b0434a40c709e5800ec1bf91a9ec811040208245381e10e5c1e2b87b3c305c278b87adf0e379a400f6458b160438c1a87ae53a07d27d2082453c2290ec723ed82c61767d8e8a6f6f886cf4b00ad041a014a82290993f23e5779fad0c08235422310e2838330c0a8dc1b03088644411498e48211c4e6231228286e2a1850d2144da29514aa50502225aae4380444a542288e06636266d024a85d4e84e42e67470c6d1c3863ee8a21d29e442883c248e1b90b1172cf2a1bd4081b05004ecee094fca41f4907483ae84eb8bf548fc2ca2e8a7b841e104df37a91d7230e1072f40849c9508de43adc398d601876119a618c818cc13046118840104420dd8164cc60c9472ab6a049999368244bd7e430eacedf13ac65be65b2f468c28a32da89680aa86a7712ca3464cf0f99e857a7c252d09ccf4eaca900861ca1ec618ceb174b48a2a7b2109cdcdbc8d12f5733c8c9f9186ac951926439daa8a4dad58b953b357103ae215ac20ac52b38b81ca1271ea1d2b18aaeaae781006a744021e555452ea7aff3b4023a99081faafe539aeb2206136201310e6ba6b064f695d6fe19e886d9a9b26b88a29057c32c8f95f2bac19a7e47e797e8f84c31c7e18bc2e3f171cce1a82e393e720264f4d0e8df88be717c84fa19148be530c58587e724abd1871a08c4a84caa7d47825ee98f91fe7abe748be472d6c64443566a889021c295b840436c40680310f1b47af9cf680582147a91f0362606de09d881401843c1097ba3d72e6693ae14aee14ab28243a048eb6f12e818fc85d5f1b020971825cdec0dbc276929a651e7d8e67d8f1e4f483e160b6f18ebd9220e353e5090e5754952b96289cb76c0926e41)) (uFQ 0x27f84e7893f824fb7927e81cb0e8fdf9efc87e67f706f4df9d2c5be5072838a106178cb1858ca4c324c33302b9fdd4fdb1e67df91d52087b14b45c39)))))) (d 147 JB (d 160 JF (d 141 (jU 11834011 0x5ff14adfb73ec29c67f645e40025e0bd06143db1309db2330180dbe0ed83f582671471132ea782faf53a13f6c57ac1b) (d 166 (uIG 0x974a45454e4a5142596e) (d 148 (bKA 0x1c2c8ddc35e65f5020cfeccfc267e65004cf9c280eade05eddc2bde45e7de87e02e3dc24fde3dc2786896f25cf952e2817e19e1970a7cb8307d6f36843c357ef56e1363fb3f46964106bda43cad327ebdca51ca2e13f730f70ed13d0f15ad976900d001490c1f8426d00be86e2b6e2b4418ebc5c92379df242e4b569b2d26ccd8743d65106bda4fde89c5c96aede757e4989165d98b69b551484a84f0fdfc7340428c410eb75c51cd7aa420fb1e761cd7c5617cf4f4be1ca4afa14d77e1bb6f2c37e5ed1c5face99702191fd13dc2c9bb345eaebcfdc91e149176dc81c79a6d2b8e76dc21b29b51abe88a2984f62a6cc6aed5d60301a9d0e88733a7f5cae38ae29dfabd0a3e7d1077a97083c8051068d5340a7e872e6490d2bd1fb6a2800519aa313c8723593ee5e8eee73ce80282824c32b0cb3f2384a91e5795cc1730e8da7cbf27c6e4a72d835e5671213df391013707e19b43311e61476a3a2c48d44ac4fd92a52b5f81b75f34561df5a411b46bea452b574fd5c95c39affe2b769ef1ca9723a10bcbc70f0ce000f0a0248cbe34234695da5741e2f02de160895dd80ac3576cba6b65003ff89d282cb485f2a0f8aba57af60c3aaeea5e5a5fd69f9705235f452355614f90ab0e82723e5a14b06bdffc88da88ebd84850d04af28220c435442990f728084d880d00621f0b12260a0085a38079ee1b) (d 9 (bKA 0x74951d1c4ea90cc5b4d8e6743e38599b3c8af08d6d720fcb4b4b50acce86f93cf82f274759fad3c1026a784221c88a942170a705b83e433dc125a9203020008c0aa8b8c1c6081c53c6e11538a9c4cc26645ef862a0cf06791c27a74852118d8c443e85860c0b1b80d001c2aa810e4825962c48945f1862df4820918c06a43ad9b8160c180f0518c9050b7f3d65ca8f0e019ab461d0fc5981448a603621ce65e1b0206c3877008e4000705aafe35110309100708181143faba307229d808591841468a804c21d6da5bcbe9f86e1bc2999de05306e224c00cf46e67ae75c81942f8f9e541acf81694f16e0115e0c67b10156274c321f1fb72cac323ae35a395cbc323770936f49830c0118668cfc3e11c8bb827b49149363b6fb19c25d25d47095f6c2639f48662da6c3031e651b327d9fb44bd004c176bc20de5d1ca4126c60037f27b603c28a0a09578f0519a9f120879e529f0fc7a3a3fcbc2b3bc39ddc4c542bafb899a3165dc3769e583fcfd28232ad3b584968bb1dba73b17280867e7eed23c0c4354e3190f50372b3b12ca4e7f67121b86e80dc14c612525824c5ba245224fc5332b04d8649f704316b35b99644cffba26261b39100d100d930ea02dd7725824d46e4e72599a9846e527093b744fc91684cab600c49a2d28887571ae045c2547aed4c08b9346178954f4a4bc0a843236f0ab50144683c2b2ca611a2131008bf51316245d13b44ed9e3c22bddd2a7d528a704eb8107041f513f2ee85aa300a39a2c23c873d34965223c575fb243aaa903c9046a29dd5f3b7a4667b55cbf321bc538e6338f91d9c797c848c75f49c1b6aef532e4d0728a2519c872af2ad438bb1c0f8cae878347c9e4fcdb375fe36b81d3ccddc18b0f5f269199fd99cdbf3e8ee0619a2214c87228a1d1ccf818478893e2430891e2878830b61af32135a470c14751289b01050119de2cf2f344ced67e9e98c2b38ee56d47e058c0f091d3c123a8f4d57f27aaa8058e6f4afa7d1fe5a8019b7e228f4711018478891e2630891e2df79c4a27158b205a4337c47ef28a7e23f19450822236e6ec3c0d063e13fb27e127b724f30c4c0d61a3ef87efa1f27df41a27886a524a426a84286ce41c9932b24b0de7d3f7c7c354f09a4919daf9d4a96d3e261b1ec2f0bb87c4cf0832348b25e87a2df9bcf91052e1f6353f1e8d12a0618a99108871163e5564441dbd0cc5e0f0bbcdd2c95c58a9ec64f8f9c4b1b040929a0e487177614c1b07c7700d0805abe3e5c0c56c9324ca0a0c0cadf4185d3f6dd70280f9a7125ea8230a05c11d4429d14ac44d1942a35e28a828a948084883919fd3d12ec1eb4e33) (bKA 0x27438594b209b4ae58f14c1970a3995c24eaf2812b32030a012c28fe27c48793f995305234ca794f65289cdf288f44c09ff98fe9929452231c5eb66653a7c46950604e44cd0a2c08d220868abae4ea25479213c7fc2582a89fa22add08dd208e2b27272bbe3d155b5406145301810fc1dfce62f0713bc49f8ce4705d5ea5a38d0e1fca903cbcac1846e2bd91c3ad5ee56dc2a414cc7f478e06217c4e2620af18140043bce86bc5d60bb1dd887635e057b2544c292a4152353343b93bf8c1c8d9e5e223e143f5492a50a8216936484490ea4695c55098cf53c1cdd37dd1242604a485c08bea83ea90bae024e275a954291a5516a2c6c09bde88d30a9851d68faaa52132a2148253e3710fb4ae58f14c1970a3995c24eaf28a40614025854097f89f121e4fe654c148d329e53d94a2737ca04acfe8a7f98fe9929452231c5e91cc71481960a332b824dbc9318200582805fe0f821d0959c9520a0d25394eca226b7a08e4a92551f91fd24a22822e44f0ea853a086979c2dc25600811f527707a4982727d80e6625801f93de6d0a04c2082253a1f10ecc144da693e448b0604248911a04ec10235289bac52cd3c90961f7c100a00630570a39ae01c81c012ac44be40c004b04018518c860439da08e689c8a005102b5c23740dc22b572b9e451281045714018514e870438d222f3fc5f0c3812f91247254dfc39b712127d7063d9923ad7ec49e984cbe7eba6c2042eb1f3fd248f6120d88f97137b887a098113d10d51221c47a1c61391963c3dfd4f05334f5065061b29b7c804cb08480b1eacf7e6d4e14e8a6265323a41ecc9b4c84e12e4f5d1b919759709a61518c70e305c2bae08493d711e7082444aa3c54e78e32e77257a42e65e2127f5c4d70272a824b02e0040251a80272bd38ff1cb1d82906a9c8621e7c968948424e1e8756724c7d9d7c5df15b30e121f0b34ea859a4b7c3c7c3d9cbefc31d7d5e3dede4e49daa167025264ea0e4c4121a44e572f56c736106254a3a10e381f4ac8b2b1a0e7616cca6b856130a22260654ef8b818b94b5b7e5e103e97b3be20a3453c2510e47e17972c9631dc46f821fc87c446d770fdf09b10b45c04416e916537d5d357183f81d9936962da9d041a7388b852771d96d6fc77debcea5f26bd425a3c287dd5a48c896a96917f1f29c8ced1c45f8894e51c4a5478293a56fee46a4ae533744514944d2909392a51f4872ef155c2efacd123c29e60b966e277aba5f4066e873308724955b5c841c943547e2ab47456685ded06aa2e9c78ae2e3d3327d76fa77577647a2f8e3838eaba571205fff0271e7f3f362ce0cc6818232149682028fd1851c5cd908504823d836a087889b1e8e9de49f852989fd2d6159f7ee5742473962981d3051cc37049f0220a649c614025858723c917763e54c148d329e53d94a27338527d1320ddc8e7c7f4c94a2911a1ef424fcd869025e72224731c5208d828ccae0936f24c608016087254707c10e4fe4a90506929ca7651bf41806997f91fd24a22822b3be68c389ee1bf0a8d10743b2f48ab23e082461c1290e6a782041826c04f1160313091a850f87969f0a04c082462c1810e3f)))))))) (bKA 0x4a0253aa4499994e6a785af1334246a4ee0f49304e4fb01ccc63549ef368502610c657b9543d8381317c1a68981a1a1f41c6469044c4c5c5c60646594cc44550f2769051a29d11887a0c70a408d814632b8127a4986040058140512a1c0f810e9e4548140d229c539946fe83a6be4f489422811564f0a66d4f0c370118e0080ab9e8e2e50421f99042ce2d5448208245301a90e3eb061782f102c33ad362352b2c7b20ec7a253fce850640208245301b90f3a93327c616dc0ce01188f07c4e25dad297b44a0f5066b3f93820894c06a43857b24d4d880d00548e13))) (d 14 (d 148 (uE 0x9540726168) (d 101 (jU 11801373 0x61ef7a93f093d3b1792798646d01ac323c983f32624d0f89f7c0901221e134b03652c26b669d169e33df0244483e1e1b) (d 55 (d 141 (uIQ 0x30f4c7c25f64fc24f158cc93cc313035868fae1fae87c7c6c0b8df002004ce89a5a4b00a1e9c1e0a4157e5d3f7c009011f9d1b) (d 144 (d 160 JF (d 161 (d 28 (bKA 0x199046b0e983e275269b55a693ca71da2509958a88410cd0cc405c4934c14e5090cacd3d112ce54c88f2e91838a1c515af4f4f8f4e96a948c611fca6f981b6159c096c276723e4f348f092d5c810409aa010487822f9cf4ea6a13a443091e497be612eb0ad612b6e2bdf48c644a7a751ca0ab75ec08134462390e9ead52024abd45ae0aac20b095209824001fc78df1860be9259653878293c207e082363c1f90f3ec182858287445d40434c444b22504943424c47c8600aa7f729239a082088980b0ed9cb8a252563e02ef030a3150ac8713ca76fd3f53d59782fbbccf09d37641626785611d278ddfa38fec5c97a31b43d95b3f0feef7132a782fcb8631741c789c78838287c09bf49bc35c8062d318f842d67e31f10f803d1ae02a0150acc6d626b08392ed3860c349fae02a095181ce16846403a10e2e3ecfc2f4ff4c5e33b8d90c262f1b8c0852294ae3e40927a51f15709b3515749016fccd54e79ef1cccefc28c5e37191dc2f4a104057f99a28623a53e345e88ab093c9938aefedcced64de08c45c484b5cc060ccc04803269d1441008a704121c8859b49a045f0f44b465ee179a905e30dc533362c8b525e8a661d0c97a8423712644abd2f42251e44b2f19978d325eb096112f440e963a75f0be365a4ea8375cbfa6363e52f567cdf965ef6cb25678c4d04d4ca18d7c405031959c8f2ae5538dfb4450d1456f0d90d0ed04d4763397fb61528f8f624322421940104022661926674018635c11532d401a241c6a54410e2870a466d3a4f49a9134090a0d1b302348d100a50c3d823520991224d819c486143528dcc818114e07443cfb060a160a1d114929010d31112c89412519311f21802a9fc8e08e681c6c898061087c0e6f8e4e4e4a418743e022894477a40c28a743a21e144086d420421590041119444199dc64f0b58acb59047c409640ef0de3d23af0699f2c42573516aea3c1046a6c3c21c2b8b139dee1e4ce468cce662f763983854e101534ee70e2b2e47dca0f364eb849c68f4e69c69101e3a8e4448a996f328d39d7c29e34f8d737a2719a2725a0018221152905c23a628e4980a9e4515553018514e06a43917b1e52549e529228ec8647e9581d2faa6040a3100a0878256fc7c0a050670c32110380f3e39029c30782436099991248a280d244028792254ce5404612e676241) (bKA 0x1048d44768498608581042cf5b4da05071c82c6a9094882a50b020b58f5a4f5621d569d49a6948090ebef9eb8841d52910c2376af790bd28066723e870d9b478fe4408184d4f87843d3bd3f25d58799a1248c00650b3ba5c6211c554f4ff789e969430c47a9fbd3c1046a784321e7d62e4eae4ef24d5fe396692b0a87d31c50c344f70a006145301890eaa5058d4464424c01a8c6f5b6c29494e3d0e18c8e1f89e040353e1a90e35737769750cbeaa0cc4c524d40911cfb2314e36c4b0e6d478bb1866a3f35d746aac498a08025462790e342be6fcb2f7b6592b3c626826a650c7005031959c8f2ae5538be57da2285b28ade1b21a1da09a8ec670fc7e9fdb0b35fbefebec974b1293081e335eac7252ed26daecf8aef37a6145d97704572ba3b6aebc3c88b5b8fad8f8a15c5366407ba8fe0c4b969da88a25c60c5c1afe0571c7934aeab8828914e888438c0502f541c9cdc498ae0d4c148fab610119231a03edd1c842064240dcd051c2b8005042f47c1468a885021e4d341c3d5ce0f0e2ab113881c508084829b33c2473b8271546123cadc147a4c400c58f0409aa5124871a14e4bcafb354e9831c8aa2c38585b9610a99302bf259f4e50f2707ca986c1b5c43c42106a8998f4fd4755f3e6654c364d8dd517a6468abe0c55a27)) (bKA 0x16ccc5949aa5369d412a87d491b6729c21b3e45389ee2497f914910826008c05d50afc84607c620727e154ea9d3326634e274e665476f89fc27f4e42904a786b21c602efe7ba3d8d99639347a2d7ab54095d9b57ed9736aadf465d3d3aa341a3b67e1d7abb4620c334442790f329a43a7812a25229c47976787d6e28e2fd5d1e89e0e4f0195e2775f707108528748e2e28e9e232a1d3c1c8ebf56252fc3e8844aec2c57e2392384e0655e1608e0ecac8244e1221009ec68f579a8e1062b1589792f321aa1e9c250a75599ed2284ce26259e0c281754c6306c8b3005a1600b06d469f1ecc65a2258f2c0426faf516c0a2453c2390e43dc108649a565e1c816d60988418822a28990d4b568709c27088577408710210921c48c6b9c8b910a1c850e685529584213321cdfc9e1ee2186463c3c10f44a4164f5cd81e18364a560ad43d04ce7932793cb163400b5e45828d3f9bbe00020914e88643cccce1e60fb3330b5301e8e6f3f3ce908d9e23ae7e3f3839b0631bc41f24e5b0541b0bc843114145dd6835dd084e1c749525494250d636ecf4064d9fbaee80ec88830114f0a64390580a1516834043a8488d43341c9b4c40d30826861c0d7544608689391361dce8eb820c30e0af13861e7efb3c927d087643a7c9ec3a640c120d10440ce9a19c83bd66619f9e07b30e8e68989a08c56bd19a278253c9f4da453a4a1ad266b0ba62d1729820461a44c935cfe11db9d823131c532461033c34c923d73ce518a90519aa0138871b866783307e5330c171c5a197c5a1668fe7c9ed4f8270857247a23849f878b23a7664a57f2271190619aa315c871fb6817a331d0782c2c46230d80c5d90a7603f37f8c25636110ad25a36161eafc8c974fd8a01621a806222a11608758fd0cc7c0e0903f7fa35d66335507c000012a248ac571a7fe0008164ce1062229910c871a8dc668608968282754b03254a396686c14827f54c06145321810e45fb7a03d1523d0f63f74e3cc8021e6851020825e7a65cf0d9f4981448a603b21c281636880a70930c10b020859e35))) (d 28 (d 151 (jU 12589722 0x643a74d34da2714b2181906f190074d004c88e09ead5ecf0a35d43ba8408198591d33b0a674c642f8c06edec9a7ce995ec2a3219) (d 58 (bKA 0x934e21d2a9954a58b2663e0b9fc9ecc68ee26131295c960e28994d6f0ac527bfcfdc64f0712974f626fd363a1ca7662314aa4dfd699ed857cfe693a094953a1ce3188511e27c1c92989d13994b148535c1abc01362686e7a02110be6171cd258539d3a9634f6484737a03f4b4bf0948400d118d843e6998b3304e178661f856c4c77e019999f0ac1c57e5311147e2c1f9e091bf07e8d3b0899bb948043044a8206a0aea9580192a41d90d1f249f953018514c864438d118ad636680aae16b0167c0b8e30970fba4463fb811a7a198349301820c683111c8491a4c1af1903c7fea8386e68f88d35f2969baf5103d16a11cf2f7c09ce517b850609f387b60a278549cb24e3c195e2f1324050a48bd903253e51e804d0090cf345ec22f72d7910b0d8237ccaf134760a5e2f11ea4a93937daf62167b05139891193b74bc142dc45124b30995c5a34c5c4cae0f0c6310f69826239456e4b7573a5ccb8b4349b09924a35be2abb986c8380d508c24389ccb6de14117b4144e15266d0e3c133c14f03b40a7c2030a7c47a0068010ce4ff208850d806f92bc4c3b01dcf023c076d34e427c2a9149c37f90c429ec089c89018ffdbd0644964cdb54a34c9718c0221f912a7882053a830598b84a7948664fa69346d3a1e250d71388d90908a0a008630ecce190504908428c3e68f5a69ae1861928884f6821fa78ceb0b69008bf964b4b63befe08236341c90e34672b612407dc08d8c27020720c640c2a1000aa18124848641e410f4e71490240c914314332447c1a621d1af39e48921120463c1d9936817fd29c864f71c7633f830da849a93e099138fc9bc10a847f4fd26da923fdaa9a8023ab2ac727d623f7cbe7fabaa8a88bd13ada7c944961c60380c2c0411f0c209e61472d763c72ea9828bfd07f492e4364f8bb824384f859fc1a6da489b6a9f02ba88b8fcb0782829223928d928d44c89fef8a497f7394bc82b46f2c9924fabc9febfa3fbf97d2fe7e9f29ca264485bdc8e2692cee1a19d4eef0ddb7376129260912546007cdc9b83f722e4e53c1c070f6bbaf0bc0df76f743ee8bca78388e13f63eec8c977a09f187f2ab1743a61f861d9e2195d187014500125551fd1849a5d193e4c79b5164c3f06e8f22c1ba3fa2cef048cae57413d20464947e1e387951694588f573c08e36060204c1f19c23102029e20a1f37f1324c8891244e0d3bfa174fd375c0a03f69d6d486629db3c30d8c7049ea6091943a131e9977cda775d34c3c80b967749da7a67d7470028c94f0904388461e21e2668403ea1830fc5de6f488a8407a05158f4fc7f50d820894f07643ad4e430e82c1206e0c8b1c8180a7640a1c6e59ec2381384c16131b0f832125daad3f1298745050003111510ac43dbdd50b60e41fb19f8221fb8fc67221f81133ffc475a47c3de1f63b3f69e30445c93529a97f8dfb2455f1c99f9f7ecfe4b08448b0d11789146e549e316391f0647cc86323828dc029146efb214adecade9f0d67241fbcba1c48e29971cbb22c11628b222bbb151f22ae83faf9761b2df12b3f9293589ea6ea3cae3744a20e14a23c28c2851e7ecbc838b64b6883283c5105125142872ba029348e0cf41e0901a9c188870a3f) (bKA 0x49a053a090a17176f299d148ea3d0fa4f52f508d4921b436494482baaa7ae7ea4268877ab8d38302c6e0320080aae1c904b2c58912f7a0851862df4820914c06a43bda10f320504805a019a7d6860122b6f9c2ec2b82b0ae07489d88a8339d8fa935a80984ecd5c1b2c3363d4651819d4c3b0765c1caedd592b6061a2a2170879f2d9379c40e067808e47ceafd317c6530afec58563f3a2802c61d257f1305604238837c038fe11f474ae6c48da97c40d041d7f4ccb212a8cfec95841d1c857904101c0d208f8648519fa2a8d21e0f2825a4e074841028a683521e90cc09410504be8a668163d46dc504cd39342f9e19a081098054090e7803e1f6140f2a01fd880980987a81417a99b309c06006be2833d880990989bd50a04cf042d24a887f21e69edd9d5c2081ca49210609e87da3a4f1400d847e87993c420206145381c10e36b13e7c4da78230e22ec7c186397192f051d3f4142b3578bc9898a8a8f8208fc3f82a0db762f7571000c3453c2690e71e846c479f1209c523b204ac42e6bc9aa1b9d3f127c9d43ecc8b2b336408fc5cc294f13e3a1d2360e425442b90e447cb5c213439087b8477919110012ebe605d649dc85800c28a643321e9ddeb71b081c0d202b94e5040ac9c2176883b5eac65bb94c06145341a90f3454920545508621048c01c87c09b8145124e3ec0cc1c9020229c0cc87a3369f0f748b99ec79462786941af660c699ac4e101628f0423e1e8341ed8cf04099375e20028915009643d507294271537681c74a90241a4342749e49c9cd628f813fec97240c28a703a21cf4f4e0e3040e068138b5a9ac8513838b94504d6bd58c9e274840c28a743a21c88489d17d08cd6194616593a78b9c437e2160130156043ea03e0fbd41e5383e86c1302628d51a284501ba3138180349a1b04c8984e8c3e9e42904c807421dcc3a092e47daa5ccc89d3073a4dcf85ce6c18efa2e74b9c8930a80d10fd79744c52c7e5c3fc4cde8f8a1ef8fc2a9f1b5133972bf113762344beb6091647e8fd9f93f3c783f3c6c8c970a3c3871ff57b44543f8f94563fd1fcae54970e3f29e567fd78d83909508ac43d0c45d404c380f83431007034347c8d9001fb31e5a01160f6b5530633f162a0030d14f08c43991f4cecb9cbf38d83513c8fabb4091c755131fccd9e8747faa364cc9abe26c830c94e88c43a86cd1c3072286cd3c307257e1ce9a6050d99cf1dc19e3b99fb10c1d0cf1d057e1c02408acbb67438d3a9e05e80916f155518d0d83f4770dc6bea183b46be3333a1c3073f854c3d80210e20438b23b86af1afb08b8d5095a43c10a3d))) (bKA 0x15a5b4982504187942112c27f64fc24f5e49e927986493e035868fbe1fbe87d1279bdf542150d0a9c5382606551be7c7d28127a49e8f7c7e852a09a810b412a01d0878161e50844b09fd93f093d9927849e618981ac347df0fdf43e893cdefaa10a86854e29c13032a8df3e3e94093d24f47be3f429504d408d4d78a2992ca74db06acd8702f926850851c34a40796084f303b06fe43c722044fa08041048a743e21e2be0fbf9f3c5f83e39bd07169fe3cf91d85f57e8891b3e3d0ec7fcba703f2fcbb081c388c1848a6736819bfd62690e9f124b0b84420818008a23e18a18449e48e00240f4818518c05e43d3a85244daa71e9c052a948c6119d912eb8513533a004ace47d0f1999c008e7e22041026a8c4421f9f5af898381b2a81191e3602f4f13458a9e7733b3cc6c1024a683421d3e5f93194772aa0ffe093ca6a27aaa81278981032032c323f7ccbfd3791f7c421df35544b00314b13d55075509f54f1551550df0fd5495582d06c847721c6916b4054962b684c504172ced033bb902c1e303c267c123a8fcf57f648429041a649d8f8fc23e18e3f2d4a0073b7c08c3ca11c209fd93f093d9927849e618981ac347df0fdf43e893cdefaa10a86854e29c13542a8df3e36ac493d24f47be3f429506c6797e7d541a91eaf0b02f05668150a41648e4bcdacff5020938d8055f10c9943219459ddc21010f671abd8315c505c233d04047e9497f9f5bf52618591226809226b1fb233d1fa6b2800519a9f1248725f840e207033c04723e757e9423210c71b1e9f8fe560b2370a12c0e98fc27f80b127f093edc93e6044c0eb0e8fbf0fdfa1fa2499bdfaa18549a1a9ca9c80587948a75be7e4649349268f7e36a10ad4a9132511c60f30f3c204fe64fc127b79278c34032c347ef9ef90f9127edf2a10541a129c29c4541546fcfb2b0927924f47df650050254618b5f822b)))) (uUE 0x1878f0809fc64fc093f493c30c8062c347f7c7be21f38d877c74a44b12591502069a10d08541b3e65666faa948a01)))) (jU 12917403 0x994187e7d7e3d737faea039e1e8f1fc30f40fc18764cf94cf84cc1331423c25c89748c443f3d81eef219d33e1331d8062c5423e))))))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,r72⟩⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r87,r88⟩,⟨r89,⟨r90,r91⟩⟩⟩,⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,r98⟩,⟨r99,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨r105,⟨r106,r107⟩⟩⟩⟩⟩,⟨⟨⟨⟨r108,r109⟩,⟨r110,⟨r111,r112⟩⟩⟩,⟨⟨r113,⟨r114,r115⟩⟩,⟨r116,⟨r117,r118⟩⟩⟩⟩,⟨⟨⟨r119,r120⟩,⟨r121,⟨r122,r123⟩⟩⟩,⟨⟨r124,⟨r125,r126⟩⟩,⟨r127,⟨r128,r129⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r130,r131⟩,⟨r132,⟨r133,r134⟩⟩⟩,⟨⟨r135,⟨r136,r137⟩⟩,⟨r138,⟨r139,r140⟩⟩⟩⟩,⟨⟨⟨r141,r142⟩,⟨r143,⟨r144,r145⟩⟩⟩,⟨⟨r146,⟨r147,r148⟩⟩,⟨r149,⟨r150,r151⟩⟩⟩⟩⟩,⟨⟨⟨⟨r152,r153⟩,⟨r154,⟨r155,r156⟩⟩⟩,⟨⟨r157,⟨r158,r159⟩⟩,⟨r160,⟨r161,r162⟩⟩⟩⟩,⟨⟨⟨r163,r164⟩,⟨r165,⟨r166,r167⟩⟩⟩,⟨⟨r168,⟨r169,r170⟩⟩,⟨r171,⟨r172,r173⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk].getD i JV) (fun i=>[(uB),(uEC),(uXL),(uPP),(uMN),(uCN),((fun t=>jU (t%268435456) (t >>> 28))),(uE2),(uKQ),(uJL),(uGd),(uPV),(uOi),(uI5),(uED),(uLU),(uNa),(uIK),(uBC),(uBf),(uHa),(uAH),(uNJ),(uCe),(uD2),(uYp),(uIG),(uAK),(uRl),(uQi),(uTs),(uY9),(uEQ),(uLf),(uOF),(uQJ),(uAZ),(uSo),(uNK),(uQN),(uGe),(uIb),(uPN),(uPO),(uHY),(uE),(uEj),(uBl),(uCK),(uAi),(uXz),(uAO),(uKW),(uXy),(s 4 10 34),(uaB),(uYv),(s 4 17 34),(uEp),(s 6 8 11),(uUb),(uZJ),(uMF),(uPU),(uUJ),(uCg),(uBM),(uKb),(uIS),(uXZ),(uPX),(uMs),(uIQ),(uXu),(uC1),(uNY),(uKR),(uIc),(uPW),(uT2),(uEI),(uPL),(uLw),(uEG),(uLW),(uEd),(uRn),(uBx),(uXA),(uUK)].getD i (uB)) (uB) 8 4 7
theorem uCnI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59:ℤ}
 (r0:bZPl x9 x33 x11)
 (r1:bZAz x33 x12)
 (r2:bZIh x39 x33 x55)
 (r3:bZAg x39 x33 x55)
 (r4:bZAt x40 x12)
 (r5:bZF8 x40 x55 x33)
 (r6:bZCW x40 x12 x55 x33)
 (r7:0≤x45)
 (r8:bZGJ x45 x55 x12 x9)
 (r9:bZx x45 x55 x12 x9)
 (r10:bZBg x45 x27)
 (r11:bZAz x45 x27)
 (r12:bZJ0 x47 x33)
 (r13:bZGG x47 x33 x9 x30)
 (r14:bZBt x47 x33 x9 x30)
 (r15:bZBf x48 x9)
 (r16:bZBf x48 x47)
 (r17:bZCX x48 x9 x47)
 (r18:bZMF x49 x52 x59)
 (r19:0≤x49+x0+4*x4)
 (r20:bZBz x49 x52 x59 x0 x4)
 (r21:bZDS x28 x34)
 (r22:bZDW x28 x34)
 (r23:bZDS x29 x35)
 (r24:bZDW x29 x35)
 (r25:0≤x36)
 (r26:bZEE x36 x55 x12 x9)
 (r27:bZBg x36 x13)
 (r28:0≤x37)
 (r29:bZx x37 x55 x12 x30)
 (r30:bZBg x37 x14)
 (r31:bZAt x38 x28)
 (r32:bZAt x38 x29)
 (r33:bZAE x38 x28 x29)
 (r34:bZDj x9 x15)
 (r35:bZAf x9 x15)
 (r36:bZGk x3 x4 x16)
 (r37:bZFC x3 x4 x17)
 (r38:bZAf x6 x18)
 (r39:bZAf x7 x19)
 (r40:bZC3 x28 x58 x20)
 (r41:bZDj x29 x21)
 (r42:bZJd x29 x22)
 (r43:bZOE x29 x59 x23)
 (r44:0≤3+x53+x4+x59+4*x24)
 (r45:bZOU x41 x23 x59)
 (r46:bZOU x41 x24 x59)
 (r47:0≤x42+x51)
 (r48:bZFA x42 x51)
 (r49:0≤3+(-1)*x51+x4+x59+4*x25)
 (r50:0≤4+x9+(-2)*x26)
 (r51:bZQa x9 x26)
 (r52:bZAt x43 x26)
 (r53:bZLe x43 x26 x12)
 (r54:bZLB x44 x9 x43)
 (r55:bZC3 x46 x50 x58)
 (r56:bZGn x46 x44 x50 x58)
 (r57:bZI1 x33 x9 x11)
 (r58:0≤x9)
 (r59:0≤x30)
 (r60:bZE2 x9 x30 x50 x57)
 (r61:bZCB x9 x30 x50 x57)
 (r62:bZAy x55 x50 x28)
 (r63:bZBM x55 x50 x28)
 (r64:0≤x33)
 (r65:bZAz x33 x55)
 (r66:bZE8 x12 x31)
 (r67:bZAt x32 x39)
 (r68:0≤x57)
 (r69:bZDk x57)
 (r70:0≤x0)
 (r71:0≤1+(-1)*x0)
 (r72:0≤x59)
 (r73:bZCa x50 x10 x0)
 (r74:bZEv x50 x10 x0)
 (r75:bZAy x2 x10 x29)
 (r76:bZBM x2 x10 x29)
 (r77:bZBO x55 x33 x12 x9 x3)
 (r78:bZBM x40 x9 x3)
 (r79:bZCr x50 x28 x9 x3 x27 x2)
 (r80:bZBf x52 x48)
 (r81:bZAt x52 x48)
 (r82:bZHR x52 x4)
 (r83:0≤x28)
 (r84:0≤x29)
 (r85:bZBf x57 x34)
 (r86:bZAt x57 x34)
 (r87:bZBf x0 x35)
 (r88:0≤x53)
 (r89:0≤x4+x31)
 (r90:bZCr x50 x28 x9 x3 x13 x2)
 (r91:0≤x58)
 (r92:bZA2 x28 x58)
 (r93:bZES x6 x31 x9 x3)
 (r94:bZDu x6 x31 x9 x3)
 (r95:bZCR x7 x50 x28 x32 x9 x3)
 (r96:bZB3 x5 x50 x28 x4 x9 x3)
 (r97:bZB9 x8 x50 x28 x58 x9 x3)
 (r98:bZFU x8 x50 x28 x58 x9 x3)
 (r99:bZBs x7 x6)
 (r100:bZA2 x6 x7)
 (r101:bZAE x5 x8 x7)
 (r102:bZA2 x29 x59)
 (r103:0≤x1+x10)
 (r104:bZPb x28 x3 x14 x1)
 (r105:bZHa x31 x32 x53 x10 x50 x15 x1)
 (r106:bZJz x3 x4 x16)
 (r107:bZHW x3 x4 x17)
 (r108:bZNz x28 x58 x8 x6 x18 x56)
 (r109:bZNz x28 x58 x8 x6 x19 x56)
 (r110:bZE8 x20 x56)
 (r111:0≤74*x31+(-8)*x32+(-92)*x53+38*x10+6*x50+48*x15+50*x58+(-3)*x3+25*x56)
 (r112:bZD5 x28 x59 x1 x10 x29 x58)
 (r113:bZAz x29 x21)
 (r114:bZPh x22 x54)
 (r115:bZBf x54 x41)
 (r116:bZBf x53 x42)
 (r117:bZAt x53 x42)
 (r118:bZFV x51 x59 x3 x29 x4)
 (r119:bZFH x32 x50 x29 x3 x1 x10 x28 x51)
 (r120:bZOU x54 x25 x59)
 (r121:0≤x10+2*x59)
 (r122:bZJN x33 x10 x29 x58 x9 x46)
 (r123:0≤-1+(-1)*x31+2*x53+(-1)*x50+(-2)*x15+(-2)*x58+(-1)*x56+(-1)*x54)
 (r124:bZAN x26)
 (r125:bZV x22)
 (r126:bZB4 x13)
 (r127:bZV x15)
 (r128:(0≤x33+(-1)*x12+(-1)*x28+(-1)*x10+(-1)*x29∨0≤-1+(-1)*x33+x12+x28+x10+x29))
 (r129:bZMc x40 x55 x33 x17 x22)
 (r130:(0≤-2+(-1)*x4+(-1)*x53+x15+x3∨0≤1+x4+x53+(-1)*x15+(-1)*x3))
 (r131:(0≤-1+4*x17+x21+x12+(-1)*x31∨0≤(-4)*x17+(-1)*x21+(-1)*x12+x31))
 (r132:(0≤-2+x9+x3+(-1)*x53+x33∨0≤1+(-1)*x9+(-1)*x3+x53+(-1)*x33))
 (r133:(0≤-1+(-1)*x19+x55+(-1)*x9+(-2)*x3+(-1)*x33∨0≤x19+(-1)*x55+x9+2*x3+x33))
 (r134:(0≤-2+x13+(-1)*x4+2*x17+(-2)*x22+(-1)*x53+(-1)*x59+(-1)*x24+(-1)*x50+(-1)*x28+x10+x9∨0≤1+(-1)*x13+x4+(-2)*x17+2*x22+x53+x59+x24+x50+x28+(-1)*x10+(-1)*x9))
 (r135:(0≤-2+x21+x59+2*x22+(-1)*x54∨0≤1+(-1)*x21+(-1)*x59+(-2)*x22+x54))
 (r136:bZJw x9 x11 x15 x12 x31 x4)
 (r137:(0≤-1+(-1)*x12+4*x17+x29+(-1)*x21∨0≤x12+(-4)*x17+(-1)*x29+x21))
 (r138:(0≤-1+(-2)*x58+(-1)*x50+x55+(-1)*x10+(-1)*x29+(-1)*x3+(-1)*x56+(-1)*x31+x53+(-1)*x15+(-1)*x59∨0≤2*x58+x50+(-1)*x55+x10+x29+x3+x56+x31+(-1)*x53+x15+x59))
 (r139:(0≤-1+3*x33+(-1)*x49+(-4)*x59+x0+(-1)*x9+(-2)*x3+2*x28+(-1)*x42+x51+x50+x55+x10+(-1)*x2+x32+(-1)*x16+3*x22∨0≤(-3)*x33+x49+4*x59+(-1)*x0+x9+2*x3+(-2)*x28+x42+(-1)*x51+(-1)*x50+(-1)*x55+(-1)*x10+x2+(-1)*x32+x16+(-3)*x22))
 (r140:bZHP x29 x22 x21)
 (r141:bZB4 x27)
 (r142:(0≤1+(-1)*x9+x15+x28+2*x58+x24+x59+2*x50+(-1)*x3+(-2)*x17+x56+x31+(-1)*x53+2*x22+(-1)*x33∨0≤-2+x9+(-1)*x15+(-1)*x28+(-2)*x58+(-1)*x24+(-1)*x59+(-2)*x50+x3+2*x17+(-1)*x56+(-1)*x31+x53+(-2)*x22+x33))
 (r143:(0≤-1+4*x33+(-1)*x49+(-5)*x59+(-1)*x20+2*x22∨0≤(-4)*x33+x49+5*x59+x20+(-2)*x22))
 : False := by
 exact Gap74.uci (jYs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59)
  (efBU (l (q (a (a jVGO jV4) jVAD))) (l (q (a jV4 jVAL))) (l (q (a (a jVAQ jVDR) jVBa))) (l (o jVKF (q (a (a jVAm jVC0) jVBx)))) (l jVkH) (l (q (a (a jVA1 jVBa) jV4))) (l (o jVkI (q (a (a jVAZ jVBx) jV0)))) jVLH (l (q (a (a (a jVA5 jVBx) jVI) (v 9)))) (l (o jVPM (q (a (a (a jVBK jVBa) jVN) jVC)))) (l (q (a jVax jVB3))) (l (q (a jVBK jVBt))) (l (q (a (a (k 1) jVBZ) jVGn))) (l (q (a (a (a jVBZ jVDR) jVC) jVa))) (l (o (q (a (a jV2 jVBg) jVKG)) (q (a (a (a jVBg jVC0) (v 9)) jVy)))) (l (q (a jVAw jVC))) (l (q (a jVAw jVBg))) (l jV3a) (l (q (a (a jVCB jVC7) (m 4 jVDE)))) (l (q (a (a jVCB (v 0)) jVBk))) (l (o (q (a (a jVDC jVBw) (m (-4) jVDE))) (q (a (a jVDC jVj) jVBq)))) (l jVY9) jVif (l jVay) (l jVUY) jVFA (l (o jVHx (q (a (a (a jVLE jVBa) jVN) jVC)))) (l (q (a jVJb jVAf))) jVEK (l (o jVFW (q (a (a (a jVAS jVBa) jVN) jVy)))) jVdV (l (q (a jVAd jVu))) (l jVhU) (l (o (q jVUZ) jVhT)) jVVP jVVQ (l jVoq) (l jVor) jVbn (l (q (a jVD5 jVAt))) (l (q (a (a jVFd jVCq) jVBO))) (l (q (a jVd jVA6))) (l jVkW) (l (q (a (a jVdg jVDE) jVGI))) (l (q (a (a (a (a (k 3) jVBG) (v 4)) jVDE) jVFY))) (l (q (a (a jVAb jVEL) jVTB))) (l (q (a (a jVAb jVGF) jVTB))) (l (q (a jVAY jVBW))) (l jV3c) (l (q (a jV3e jVIk))) (l (q (a jVVj jVBp))) (l (q (a jVRt jVBl))) (l (q (a jVBQ jVV))) (l (o (q (a jVA3 jVs)) (q (a (a jVAc jVA3) jVN)))) (l jV3f) (l (q (a (a (a (k 1) jVBj) jVBb) jVJo))) (l (o (q (a jVBV jVBT)) (q (a (a (a jV2 jVBV) jVCC) jVQF)))) (l (o jVDd (o (q (a jVGO jV4)) (q (a (a jVDq jV0) jVAH))))) jVDD jVC2 (l (q (a (a (a (v 9) jVa) jVPh) jVEB))) (l (q (a (a (a jVC jVy) jVKd) jVC9))) (l (q (a (a jVBa jVCC) jVBn))) (l (q (a (a jVBx jVBb) jVBd))) jVCZ (l (q (a jV4 jVIC))) (l jVkV) (l (q jVa3)) (l (q jVC9)) (l (q (a (k 1) jVEB))) jVA9 jVBh (l (q jVDE)) (l jV3g) (l jV3h) (l (q (a jVRn jVCI))) (l (q (a jVJj jVBu))) (l (o (q (a (a jVBa jV4) jVN)) (q (a (a (a jVBa jV4) jVC) jVAV)))) (l jV3i) (l (q (a (a jV3m jVX) (v 2)))) (l (q jVa2)) (l (q jVUa)) (l jV3k) jVC4 jVCz (l (q jVdZ)) (l (q (a jVEB jVAC))) jVa5 jVdS (l (q (a (v 4) jVt))) (l (q (a (a jV3m jVL) (v 2)))) (l (q jVCq)) (l (o jVC5 (q jVIW))) (l (q jV3n)) (l (q jV3o)) (l (q (a (a (a (a (a jVAk jVCC) jVBn) jV3) jV6) jVBA))) (l (q (a (a (a (a (a jVE jVBb) jVBd) (v 4)) jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVCC) jVz) jVIW) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVBb) jVu) jVCq) jVC) jVP))) jVI3 jVHf jVI5 (l (o jVDX (q jVGQ))) jVGp (l (q (a (a (a jVz (v 3)) jVK) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jVt) jVHy) jVMY) jVFN) jVWU) jVAX) jVBF))) (l (q (a jVD9 jVCM))) (l (q (a jVD9 jVMJ))) (l (q (a (a jV3p jVAq) jVBz))) (l (q (a (a jV3p jVAs) jVBz))) (l (q (a jVA7 jVBz))) (l (q (a (a (a (a (a (a (a (a (m 74 jVt) jVa8) (m (-92) jVBG)) (m 38 jVB)) (m 6 jVBb)) (m 48 jVM)) (m 50 jVCq)) jVCo) (m 25 jVBz)))) (l (o (q (a (a (a jVBd jVYD) jVe) jVB)) (q (a (a (a jVu jVDE) jVw) jVIW)))) (l (q (a jVw jVBX))) (l (q (a jVEb jVC8))) (l (q (a jVC8 jVBH))) (l (q (a jVBG jVAp))) (l (q (a jVB6 jVAY))) (l (o jV3l (q (a (a jVBW jVw) jVY)))) (l (o (q (a (a (a (a (a jV5 jVCC) jVBu) jVAV) jVe) jVB)) (q (a (a (a (a jV5 jVCC) jVBu) jVBn) jVRH)))) (l (q (a (a jVC8 jVH0) jVTB))) (l (q (a jVB jVYD))) (l (o jVDd (q (a (a (a (a (a jVRu jVIF) jVJo) (v 9)) jV4) jVBj)))) (l (q (a (a (a (a (a (a jVI4 jVFL) jVCC) jVAe) jVQF) jVCx) jVE0))) (l jVal) (l jVTr) jVKX jVEY (l (o (q (a (a (a jVbF jVz) jVD) jVw)) (q (a (a (a (a jVGo jVI) jVu) jVB) jVd)))) (l (o (q (a (a (a (a jVMN jVBx) jV0) jVg) jVO)) (q (a (a (a (a (a jVAc jVA1) jVBa) jV4) jVT) jVb)))) (l (o (q (a (a (a (a jVAc jVY) jVB6) jVM) (v 3))) (q (a (a (a (a (k 1) (v 4)) jVBG) jVo) jVP)))) (l (o (q (a (a (a (a jV2 jVCm) jVW) jVI) jV1)) (q (a (a (a jVCa jVx) jVN) jVt)))) (l (o (q (a (a (a jVIK (v 3)) jVB6) jV0)) (q (a (a (a jVEj jVP) jVBG) jV4)))) (l (o (q (a (a (a (a jVF5 jVBa) jVC) jVAV) jV4)) (q (a (a (a (a jVh jVBx) (v 9)) jVAr) jV0)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVJO jVY) jVAz) jVA4) jVB6) jVGQ) jVp) jVCC) jVz) jVB) (v 9))) (q (a (a (a (a (a (a (a (a (a (a jVDk (v 4)) jVAo) jVBI) jVBG) jVDE) jVf) jVBb) jVu) jVD) jVC)))) (l (o (q (a (a (a jVYk jVDE) jVBI) jVE0)) (q (a (a (a jVJK jVGQ) jVA4) jVC8)))) (l (o (q (a (a (a (a (a jVDq jVG) jVM) jVI) jV1) jVY)) (q (a (a (a (a (a (v 9) jVJ) jVo) jVN) jVt) (v 4))))) (l (o (q (a (a (a jVFU jVCm) jVd) jVx)) (q (a (a (a jVI jVCa) jVw) jVW)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jV2 jVQF) jVCC) jVBa) jVD) jVw) jVP) jVCx) jV1) jVBG) jVo) jVGQ)) (q (a (a (a (a (a (a (a (a (a (a jVJo jVBb) jVBx) jVB) jVd) (v 3)) jVBz) jVt) jVB6) jVM) jVDE)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVNQ) jVDC) (m (-4) jVDE)) (v 0)) jVC) jVAV) jVBd) jVAp) jVBW) jVBb) jVBa) jVB) jVH) jV3) jVr) jVHh)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVPK jVCB) (m 4 jVDE)) jVj) (v 9)) jVAr) jVBn) jVAY) jVB4) jVCC) jVBx) jVD) (v 2)) jV5) jVc) jVHg)))) (l (o jV3q jV3r)) (l (o jVLq jVDN)) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVEj jVM) jVu) jVJo) jVf) jVDE) jVKd) jVP) jVAo) jVBz) jVt) jVB6) jVBI) jV4)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVIK jVo) jVz) jVQF) jVp) jVGQ) jVPh) (v 3)) jVAz) jVCx) jV1) jVBG) jVA4) jV0)))) (l (o (q (a (a (a (a (a jV2 jVKG) jVDC) (m (-5) jVDE)) jVl) jVBI)) (q (a (a (a (a jVGn jVCB) (m 5 jVDE)) jVS) jVA4)))))
  (d 53 (d 56 (d 124 (uB 0x5050cb3) (d 125 JV (d 6 (bKB 0x180b85160a997f320c0ec110718f64fa49d31be0df893c089cf27df3ca3c7ce4c1237d6c367e5529328e6412eab1befce797e087c7b69b3ee87479c45e23d20ee93d3499329f853f8d2702859c0dc2587cee59c8ae036ace3653f54e14e3ed04d01bdf899589ca7e7ece06e12c87670f53a538fefc6fc3dbe47521f1d93c4824c98de0df127004cf07de788e5637ad0d1f92909a020444d05212121226379f99e29b51c501ff1f327e308127c1bf037e893d0301874f7e87c8e4ca7a35496037e65a2c08e164498932c21843086141bf3f1878f267f6a8684651dc87b27a49971be24e0099e0fbcf11c3e62643392909a020449090ac6f3f33c0f897916c461bcc0ec11070cb62f48b4c5f05f88b805e387ee4598e468c5f56167e4a4464de860eac5f8de383c8cde3d6967de1e3ce45519d4c6e93d349a653f0a7f1a4e050b385780f1f3b96722b80dab39b29faa70a73ed04d037bf7653f7ece15e03c3caccece3d4e94e7f7e37e3dbe47217d544d24c0fe760883839fb47f28c147c991fc23fc51f81c0a3c7f2b7f47e0fc9c8fec788f496272ea5c388fb8917e87868c518a31462647f3e28f1fd0c71e4e3d08657c174b1325218825484286ef424f387c38030e1c199f067d1874043881f573e43c07a1f6560ac8925e2bcd21060b81700e10cfbfe207dfc9aab2567f6c241ad119c571cfb47e51051e10c8f23f08fe28f8181471f95bf47c1f2723f6388e9289cb52c381f705c0149688a2288a22647e7c51c7e8638e4e3a8e3e944c910b392a41f03773ed1f9441479323f08fe28f8181471f95bf47c1f2723f6388e9289cb52c3813249c1702e1a2288a2288991f9f1471fa18e3938e56944c910b392a31dc376c6d1f8a20a3d8f447e11fc51f018a307eacfd0f81f7f6a4e4d4981426b48508a2510a2144289323f7e8c1f8f0e67c6fed49ad119c4f268fca20a3d723f8a3e06051c7eadfa3e0fbf4a4e5a961c13249c1700c65a2288a2289323f7c51c7e3c73f31c7fd2932446011d982e303b0441c7ef29e4e27b8fe7e7d7cf0c134d047c9a689b4894e9dfe4fab4e135d247d863c91043f7a1f018028f0fb1f9fd5a7293007d4e93c840133dfc9eaf097107d08f0828890f87e1b903804720a403045e0c422702e17be384f23c0f2c79dfac3871e0001f7493df26a3c3288f85a13947e68e38728f847ca8e40305180fdbde63f20f807c94670f371a2d521e472d29c49f1f1fa8c07e6e72fc3d0eb542d08be0f8a3f251e4c3d91fa28f4180a38fd987dfe4f83e428ec87d8e3c95087d1d252034f23f3f1471f98e7af90fc3ca8908b80b8b9b300201e37) (d 48 (d 127 JX (uBC 0x39cd1e14051d23d1468015078489e22a381cff24914924324d0a8140a05211e7f507849ff26)) (d 127 JX (d 118 (jU 13931166 0xcb362ff48bf2646f846fc45fc0b02738bf2b5fa2f82f9f8aa64dc608df5c61e870221b991b9c89c89c89c94e2237cf89ce2fc3c24e62a993439) (d 17 (jU 9605793 0xe768f380a32647847c51c0150f12271163839391ec445484e4a4272321b505050524123cfd43c494e25721b) (d 101 (jU 11836192 0x147cddf8d705dd11bc237abb900424a01f0fd1bda17846f00f00789e8df65c8252129b4c0b447834f8eb835c1ae0d722378fe4a01f41e5c8d31) (d 77 (d 14 (d 122 (uBf 0x63cc9f1801270e18df037d1274080c3477d1f03cae37ca609904119ca52b40968e0180601820df3f1876e99263f09111) (uBf 0x33e65f8c8097874c7781de897a04065a3be8f81ea1b280a104129887421f44888e40a0641920ef3f1976ea1283f09121)) (uHa 0x31f327e308127c1bf037e893d030187477e8fc0f95c6fca704e414189cb296828609a7066384308610c2837e7e30f6e9c938fc2a181)) (d 14 (bKB 0x7a3f05c2a163310391c970ee66422290c894006163e2a6e11c1958d95b16c9839d92a3f57b04ead0808cc13ab279aa91ed93410b43da9111dc4c4fe2c2817c6b823123f59812702c918a3265e0d794688ca7a41f05fe17f17cd1813745ee5a0b4648c1f72055d8a91474de51a2b04665c49ab97b57cad15a771dd37b9e1453de08c12a34b787e6003a4462b0be2f05dd0568bd2ed38879fa2048f5cc4614d339745d1745f3a10619a2617037701c2234c5d844e9161e191940e5b26810ff55b62e9f07b48ab06f08132ae06383f19828c94f8941b9b82edb3f1c97b4e1388e402d344ba0180923572e0ba7b329d1f2bcd23b37f10a5e9c8332cdb3a9f0a097c226a021af101b24a52991162083493b82305f5793757b2689337f3cd868c09fab902134575da9f140f83e79b2a45dd6f576143f6c2323f4c585118b0761533f4605ddf8f4f07432472020e42c853c5de595059d1a72828770e917a630c0430948f2017c12008421290209350308522e5319058a2412493c1b21f49e7c8fdfdb29bb79a94cd3764dd2ddb3cc092d1b88d82361333fc33da2cd4ee402303450508898dd06e83741ba46e74da23db7688f2b8ff02c7867c37e1ded30500d1310c1b89352c32171549222609d0018238f83c07490ae45e00001212b9174f4f9505415055099fb0872f402007e870380d500bc1bc3a0d126408bad0e7ee24050354e97503f93ddc1d1df46111162f1d7eaf08184d4e8741bc84c11645f861c11d0a5c1172ac582a27b344f6cc00306947fd317d2bd087683b99026e8101a856eab720063048e60808b4321bca219d48184d4f06a1b9e0f6fbbd6078cdf0fe3e9d73a001e781f72d70c70d1fb8607a3dbf5083b8787fc231e05127ca409393c3f78de893c04611f36e1f133e07a8e42af0264c13130abc21d401054150805bc7f0a1f811c4c9a2676319ee8b800c1090cc1a404411c86194000123f21c03f902061353a1886f8b2c0201f8f02893e0a049c301fbc6f449e0230919f133e0789855044c98262615410f223e44912d83005c300c0925bc7f0a1c111c4c9a267614725463806eabd2947d4051c80e47c47ca51ca0828cfaaf8a7878f28a24d31919328a24cf29f2872863f540b94141247de28cf93baa24c4bd318b1ba146144a3a06f2b81c22847af527a7be37c988f526200c61a33f267e07c7fa8a15384c9c138f4a142a70faa1f477be8c498ac326acbe70fa8f2744eec29048846f0dd982e170df3b45f0beb62b1da0cae1f4f83cf617018a7c1008d61724f9eb775f7fb45afa79d98884ee279dee114224fd24f4f7c6fa24f80c619f6307e4cfc0f8fc3142a709938271e942854e1f543e8ef7cfe193565f3870c793a2776311ce63c1f093e0501270c0f786f224e80861239f43e03d0f8fc981331807cb31664222c1980b0060248b78ff0a1c93d2644cee311be34030b999008241a1d1284431c8fae5c238e340b8a73c4f2c399745e75fe55102223cab332b468549e5a97b55eaa247e581866890500dde9f2bbc747f25e4116392e17239e97c4f18deb85d2f6283fd81446c5c390dc4b5034416c16826934a7d2786834718920909525c4beafc0c06a6c360dcf6c5a3063cf780107eac9f8219841048c34230de1804248405b5651464365050d78143a20723961a64f48609e19a5add40034d0c8eaa08a0a6a8e875420ce8862679783f73e6c6dacec7e5eaf62e2a88087a6ac64aba87b2337aaa120fd3cba07863899e1fbf268f9bc7cfac8feb2018e1caf87261830d89691808c1d9cc96aa3361a910f1f871fd90bbeae4b58c14607efdfa51986a4d4d8d81bcb0bc3e5327800b00658645b2d287d7c4b32001c727cc080267e5d95e508477e8288d100881bc05468c202048447621790098608365f9d309c24f860049c303de1bc893a02184fc9383e87c07a1f2cc84c0998c03e5993d83301600c1379fe1520c8c1196652644d9c888d05be3c9c49f30049cc078df06fc49e040c38df26f83c9be7d3098f303e866c335bc09a070380c098df7c61e7188d1275d349b34485189110d81bb1f0f449f8c2093c371fbe37d127c0630d1e193c30c2cc18032052706a0d20a3422c20a43086127be7f0d98f01e460c818f8f11808240885a09118ea1bbb8f327c30024e201ef0de449d010c2473e87c0795f789302640912925422281168b00600c01826f1fe15b932263f04c2f15e5f) (uGe 0x38b327e308127c1bf037e893d030187477e8fc0f95c6fca704e4152594b446304e01610c218430a0df9f8c3d34874e5004c2856))))))))))) (d 125 JV (d 48 (d 127 JX (d 100 (jU 13898521 0x6a7b34fa4d38b8f9f134f078121cff11cb9ff4fe0cd090e8e12fc12f9200fd01a00343640c80f8138f9e3e2439fe9f) (jU 13931289 0x148f7b1f4ec717313e3b1e0b8211c7388d2e5ce97e0e6884747e3ae388403ed02d005a36106102b027313c7c8471ce9f))) (d 22 (d 127 JX (d 118 (d 100 (jU 13963929 0x789b90fa643af9af9c7ce8c8781713585fc8ed72bfa2fc95666b47b055821181f460a3057f38fcd617f0f0f8cfeb5b) (d 3 Jg (uIb 0xb5f73a3c3ec3f27c4d0fd1d488a30f4462b3cfe2619af2d39))) (d 17 Jh (d 122 (d 14 (uMN 0x7c5f1c0799e07963d2fc390f1002d3ac3df2ebc80a02d) (uMN 0x98be38119e07963d2fc390f1002d3a1947be5179010e)) (d 14 (d 57 (jU 5317273 0x1717c70233c0f2c7a5f873000e890274658273df2abc80a02d) (d 6 (jU 11768482 0x261bafe9af9ec3cf7c3df8d7e06085c7e56fd1f07d10bb9c6f08c292898c7c31e421714b61184bd8f9ef9f2171f879e47c2b08f8cb82963f29) (d 101 (uPV 0x2a9b11f488e2d4796bc2d7c4478062fe07e7cb5e794bc2d781f01f48afcf224e02a023309b63f2233073096a7cb5efdfc0fc79b99905ffc8936d9) (d 23 (uPN 0xe1193f249e294f7c37c893d01861a39fa1f80f9e1a393813902a7897882a30282a0aa1529fef9fe1a2b2f9b788f4272273f056) (d 57 (uPO 0x1c2327e493c1b9ef86f9127a030c3473f43f01f3c338342702720548335460505415416d0373fdf3fc34565f8308f4272273f056) (d 24 (d 102 (uEC 0xcd98) (d 21 Jb (d 119 (uEQ 0x28bf3c0071406c1b5cfa023e0dc3631f32e8e90be26940fcd9ff4657605e1d211) (d 33 (bKB 0x211144d4423c288c45b5e698c45980861488e402f824010e9549a0104202789d4c64162492011492783643f9a618e03d3563c08f062c2fa7e38cd247a92a7cfa1f0c0345a6dc0b9c71be58f89fec76ce24f9c73970573629e9c4ccfe1f8f3b03f4af185851183f4ae0c8eaae123fe72eb0f0eaf1bcb0b615771189bf707a6ac7811e0c585f3ab1e402d247a92a7cfa1f91e2d36e020914c06a1b8d3db45cf023783cb1eb7a402d640f8ca813bddfb830a478b4db5841048a683b0ddf90e91c8021820209201cd80608a010091490336118031de688813802880587760c23908213ade30822188e2c155b785d963574d39e6f939b9a59161c161d1cdd02c092efcaee17e8bf02f9925de6d1000803ab9e6d3e66ee5877e497cdb06d9ff0c336a8024033aac4706be189e77df1fd91ece0e807e1a3b783b793b83bc82a086b4774bbf8afa57c15e686b1df2401a39724f7c90069e41dce81f9dbc9dd50d73a23470a391d0070e5c9c3f34f1a1a0b92011a8244018cfbf2389a8c45851aae07b531c613fdf47c0f74d0044cf03ca87ce9b1696264792248f028514b8781b8e927f81eb5723779683943f8f78157d1bbd02c092ee4e787fae497157486a236ca50d1a3ca68df8c86e250d67f7b125e12bec3421ad0d1188236ca36da36ea50e21848365dc11e125c1bba55fc4229f0008be53fc55810bcf7005024b756795aaed0eaec629f6957ca0a9a41b35311b31b3280239a3a6e66e14d43b18b19b1aa7de1d58f217c6f4b9df82430bee8b5c16ba3bf2c6e0381879fba38fe9fc1f9a8bb5f9cfd29c9b37a7b962433f2d766cdcfd1b12af5f5f96e81fa4bf4b7e9671d947173f5efda7da79400465666b81ef0f7e93f400e8116367bc03e8383191bf5c8b1b26e7bdf8a5c2f7e28bce7d626280beb9cc8b1a5ce2a0455d82bb1382070549b9cf7e3efcfdfaa5c60e59a2426437a6d2c5f1c388f03cb1e73eb0e148001c352b8f7c828f04a081020c0414408703d0dcc35c92df0cb5a053d71bd0de9a20a3a02184a8a9f43e03cf0840699a2a054526980d3304067816f6f4d15c2894df66aa8951fc9b824e6888700ddd090a7abbdda2de001b6be1f50844cffe1f4f83ce26cedd5f27aa0e00ffe3f89ed78d7d7a9c29d37628c8a2c394120084810bfa6a1c85109244a49a888a84a842888280bc82102ef29177680d2052decd1199dde4ddce61cc8dda0419c5532f2542bc0b9e7370840081cf3709f3ddf99fe7154420738673f160e148110674e2302ce3f) (bKB 0x9a8041a1d081966f0f782195c5da58ff2be6f9044a3f66aa3fbd4743bec50fd60d5f78c1a3220c9a3020ca85324c8a3a6750007b0f2f5da3baa087018114d06c1bd30c3b37b7bc10c9e1fb3fd5f179d000d3db2593f7d410cb6fd421dc1046870390de18645053eaf8a7428269b0d920d8a76bfcaa0007439543d1fb6499df2f9fd5040cfc43f7bd73ce0fabdb462e0830185b5b1c3638907041e406432e91074a4dc19f433e033cf2e841f2a7647304307ca9db1632898c8307fb1c483ae5d471e5fa76873048d4448279c698a80a54c8cac828880af020b3befc8e47a2c288c2bc17eb9a3879b7c7939b9fdfc2fe2fc17db8b8b6e1a41a59ac17d698aa8888979f9ff15c39d83afb6d17d1a51a73888410d120cc1bd30e8c4f85f7d9a701f7be07f747bf97e17df1e2f72034b6b0be86c722b448921f7eff91c73171d7ded2fa694d39c8838cd120be1bd309e56255e82be6c113450afc720a14d170207943e0a1f96dade563049c952b239aa2f28525ac2ca1154c9858c2cbd6432546d2a2be91a88d4cc9524a8f254bac8d384486289119181b987c31f97bf025064ea4c24cafc81c187a3bfa3f81f8fd82ec2abb4d87849fa3c60de251fc99b19e1f4c638e2062063f60ac1030a9c2af0ab38e4ebc58511487461d961d3833e69c28f7223bb22f4d7967e3a7c387a32d5ab12ea7d09e0a87802065cb9f8f5ae5cec1884888550de9855d583f4fb14e97893ee239a0c3b2a49617c5e2cec138b1573c3c9397e451f23fbe696cc811afab565e5e3f4f1441886a98620de30e2ff08fafd03e05ee9e05e4806df22b1f91f08f7c78ad6604fb4b847a13cf6c2f7ebf250fe3988c05efad5244014fa4fe762103344a3586f495e02ac422ca1f72058303aa402fe018f022ae0ac110020031042ae02b17062020d0e26d18e20f1608a402e60143fc1b43922002ae50c42320068b03458b0ab850c4638871c45e2c3122e7ba2c5f1c00311e07963ce7d61c31000347253073df20ac11410c020a204361d86e31))))) JW)))))) (d 100 (uPU 0x329b34f49a69fcc7cd134e0389083fa32593fa1f80ca909bf993e03e1f4ba4b8581f581d52bf99f9083f8f0a33d0933e27c93e33) (uUJ 0x1346f63d3b1a66270c4f1d8e0b04231cd1a59734be0e5108db313b88310ff1ae302717c4e29616b313be4231cc794332d1a7888626e233))))))) (bKB 0x1fd1e093b044c8650718fcc9fc927e0dfc0dfd127d0380c3d1dcc02cdcc0fcc61f18446fe5481487f2e52e86231e2c23c6571bf9f8c3e3d85148a044b88ac4ad45447197de82a645cf2f9c133c1eb3d2f8e2a000fd1f83b23f3cff43a3984222a821950e63f327f249f0a13df86fc893e80e187239cc01667301f9e1c8e520290fe725394290d4d9423fdf8ff0e87638e1cca44524568ab54ac23641e63f64fe927ce387efc6fd127e038c3919cc02c3ce607e1f8713309df9290290fa5d25c4c8e51e4c296e4fbf1fc3a39844ca49680c26e189253c3986f8fd93fa49f27bf1bf449f80e30e47bf07f5bf1bf03f0f347936890789b5d35d40d40c4c0808e11e5a25a257bf1fc3a3b44bcd610a4322e4223890e2a643913dd1f4d1c991f847f1a3c14df02b67c47d21b9792e4647ec711c7f8ae26baac46feae5e47e8ef815b8657e3e3aae47a62588b98234cfeca630d17b497d292e4f1b8c6e8a4bc09c663239961438496a65827e4a19cc6378dc85a01687d7ba5ee26534ad73bc6e3f98d2f318785a41684c1d90762e074872c94f1021b8d17b497d292e4f1b8c6e8a4bc09c6632399601d8496a65827e4a19cc6378dc85a01687d7ba5ee26534ad73bc6e3f98d2f318785a41684c1d90762e074872c94f1021b98176597a4b2c9ddb176d12cb811874211f8fddb110d39b176c11f240492fb26328ddb2b5569558995e2cac8ca33bb63ee8423f431943288d8ca03283c3690da2e0d8872c9509181bb20427703d303264de137c6070402ce1f0c07d79a09381e859c9ac24decd1347ef2bc2700400206ac2b0ac9bcf8b387c303f5827351c699fc427703d303264de137c6070402ce4f0007d79a09381e859c9ac24decd1347ef2bc2700400206ac2b0ac9bcf8b393c003f5827351c699fd900618fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4cc266971bf29743527204b1392612612bdf8fe1d1cc266892890f1a92211967718fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4cc266971bf29743525709c1392612612bdf8fe1d1cc266892890f1a92211967726dfbbf04e2112f9004f0a87e532a1c941300769088a4130c06071dc4233c2a9b0831317120371532ec11321941c269b27f493e9efc6fd127e038c3a3398058f3981f8fc393019df9290291f4ba4b93529a590192b2bdf9fc3932d33018bb8f292293b1a9ff8d3185ce0143b7e1cfafd49fa7bf8dfc98e3d7263803c61e8e2b295a8ac0fe3fd71f39931500a8687543a9ccfaa66a777bfa31c98eb0f26adaf9ccfae3c5442a3b0c512212003766537a77709ae2f628e130a855495187e20a67eaa93c6b9fc268bd372b87137a876fc3993fd24fd3dfc6fe893f80f1879f63c45652b51581fc7e1e3e73262a0150d0ea875399f54cd4eef7f3f879356d7ce670f1e2a2151d86a890f0f01b943b7e1cc9fe927e9efe37f449fc078c3d1c5652b51581fc7e1e8c5402a1a1d50ea735399354cd4eef7f3f879356d7b1e70f1e2a2151d86a890e8e81b9db76fb7a5f6c9e9b1a6d17db8178e7a47a6c0470f8d69b05fc9f13cf44c2d1d3656e3d38f1316a4b590b483693e9b1fe7a8e1685d11b0b402d1b872c94e8f81b94120084810bfd46c9fa49e9ef8df449f018c347be0fd6f8df03e3cd1d38c20e23c7b5a6b502a051c618c57be7f0c98f338c5e6a0d538bf33873d4d2673f3c9f3841c10747cd030aa0fc8e54cbf23e2d06ab10728010190772ca59862ea82c9e41cfea83f47d53404810680d238c65795fcc0fc903e0c5c0c5d103d0304a8378290fdac7088dc004a55862e588188c492e10a11b34ee3173f9506f05243ca9b113122b02b33308dd2fb20d764f4932637837c49c0133c1f79e2387cc4c846f5a1a3f25213404089212158de7e6781e32f209b51c531fd5060a13f9f31cf43e0fae7d2e44f2e4b675a247fc38f2b9f3fc8fe24dfd83695c441c2d5f9a7dbaba51f4c8fe11fe28fc0714707f567f43f03f5a22779488956aad64d2e31252e7ed62f248bf591fdf7603f8f13b3bc95aa5aa5a9fb59b1da4fa2ff92edd0fa3fb4ca2e145e1fdc0605661fab3f43e07d14fd3bc4a64a2f0b5d34b4963ed45a8fbc378aca2ef8983f1edccef0945e28bc5177c5ae9da90c4122220437124fce7ed69d28f9323f847f8a3f01c51c1fcacfe87e07ead8273546d5492ad626971f52971321a7189a99a9591fcfc881fd0e6a492892576b1b1d08769b47a51a647847c51c07c0a338e33873e6bc9906984a11e84ab8831935647c7e0519199bf20d3105092121c160371532c8763d1342e706e7fc2617d24f1f43f7c6fa24f48bc031864e7e263e1e6fe3e4416119c87e48f939892584b13e8fef8fef89ab17c882c042e9ba78d123d4ff78d9cee0b9afc2fd6e2b8ee83a7e8f9d8238f24ffcd3e3d23fecb8fd7e7e858b97f91b0554f89f1f8dcffc230be493c281ef86f9127a030c3279fa0f9d39bce4e7008bcb222a0f1b280ff7c7fbe8ac5f631a71374f8b513b14fd5fef59d40f8ad0f317862f903f0344ac01c5f47dae70a8de006990365f1bcd87edc1eed788de6c6d5a3e62f3f8e00717d4364162a3b348e51b9b9f98fb0be9279680cd6f8df449f0184f2e63e7e5cd0f87998def95b28af25a26545544ccc9f7c7dacb9a59ba78b71781aa3327e493e6f86f9127a030c327baa1d1e1a2b14b93d2c37c52c8684d4540558558afbe3fc341e33ab25c68c5889c94fe63f9919c927f37f0dfc893f407861e4f75d0eb3bf11b12f2882564bc3a514bc86b112c49716c458b2befe3fc891ed8984a212904a4f1acc7387dd8ca4d33fa5cf7c9ee7c3e47b400b8b19e17160bc0e2b1ab7d9e72098b99e8427fc7f91621ea234f8950b8a67f3e39b3f92f9cff87fc8be681413715732bc0ce2ae157815c46630d6ffb37cda01a313e337d08c4fff8fec22ae43c344a68f3788d7078d3f28fb007481e4e5e25e881f01c0bc1fc23c6dee21e42e5ee07e48e640372f2b4b822944898dc9bcee5e3e3607f08f4390106a7862494f0e01b9bcfd015dcdaf4cf6c9f0f8e1f467b703400370d1e23907fd9cfba234728d6660de36f943a3cbe5098df937f1307c27e1f1f06f0d1e23913c1bd0379f87b094e1001b925f))))) (bKB 0xfa7f089906003429d82c65384c9fa49e4f7c6fa24f80c6191ef8050fdf0e41f86266077cad2d25a522468281813017207081d813be3f8626ac666096a46048cf5baa364fd24f27be37d127c0630c8f7c3aadf1be0e83cd1c9b41df2b4b4968689192c2d05a05c8c119113be3f86263c66d0963444485a09500de1b870c99ff5f7d64d33c4cfbd680670eaf0e8bc1869d33d4c84c9f25a2588c11f13e908c145f5e4bc92f525d4cf8d7a3f16ce31d34ca8b13e231f149742d248847c0ddca7e45e922d3207840f89170317f022d7d888cb63707e9c81ec08813f08a10471be511c638baedc5dba5db481f1860116c33bcc8ee9c0a81665db476b3cf264fa49d6eb78de893c043b2947e694a9307bb4782a08004b15a621004015ef1f7652a4cfe583c4fb1e81116d0d5d8d0c0eafdd81c31d93d24c9ee37449c02c07d938230af7268347d2492103cc0f340c26180c827727c14cd4695a20c00914eafe3da1f4a1c9917845f143c064dc538fba9df4ac06c9c8bd4508a3e9692d1b07ab13e98d32d248bd19b8a7534548a571a15834919ab759d93e9275bade37a24f015847f59c29a97b72782a0a4a460180c9def27c284bfa50f0a392971303731d93d24c5c6f8938026781f79e2383e6479290203d01022484822271bc7e6789b092931812437303b039e9698bd22c9de2f445c013c383eb9b10e4323bc960b1f492426191c9caf0af6b37919e1c4b23968b33ac8a757a2698058ec640c764f4932637837c49c0133c1f79e2387cc4c846f5a1a3f2521340408921201938de7e6787e4136a38a43f8c764f4932637837c49c0130f0c1f79e2387cc4c846f5a1a3f2521340408921201938de7e61e187e4136a38ad53b200cc7e64fe493f37e1bf224fa03861c9eeb43a9e1d1d6444f4f4b86fc52e43511688945d62cc2befc7f8747bad03c01e20f13c6a63353f8fd93fa49f27bf1bf449f80e30e4eeb133a87e1c4dd6889e9d2e37e52e86a42402404a5d65d657bf1fc3a3bad2c6a1e18925343306e447773d37313ef1de8dce062de2683e41e90ac6e52c9f083bcc204c6c0d837098109fbc46de26936168262e2b86eecc5900661664fc92796f2df0df224f4061864f7543a3c347c194183808d20d0380aa95f7c7f86808672df8340344344f1a317297b4403721d3214f57c8f946430289a0be476a57d1792a3348f201f4c80551f552aa57f23f3417d0fe96c51a3d90cf9bd8fa7638b989f1d8f05c108e39c46972e74bf0734423a3f1d71c4201f6816802d1b0830815989e3e4238e709d61161a926323406e44cd9a7d269c5c7cf89a783c090e7f88e5cffa7f066848747097e097c9007e80d001a1b20640563e78f890e7f84fe1161a826323386e48235))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r72,r73⟩,⟨r74,r75⟩⟩,⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩,⟨⟨⟨r81,r82⟩,⟨r83,r84⟩⟩,⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩⟩⟩,⟨⟨⟨⟨r90,r91⟩,⟨r92,r93⟩⟩,⟨⟨r94,r95⟩,⟨r96,⟨r97,r98⟩⟩⟩⟩,⟨⟨⟨r99,r100⟩,⟨r101,r102⟩⟩,⟨⟨r103,r104⟩,⟨r105,⟨r106,r107⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r108,r109⟩,⟨r110,r111⟩⟩,⟨⟨r112,r113⟩,⟨r114,⟨r115,r116⟩⟩⟩⟩,⟨⟨⟨r117,r118⟩,⟨r119,r120⟩⟩,⟨⟨r121,r122⟩,⟨r123,⟨r124,r125⟩⟩⟩⟩⟩,⟨⟨⟨⟨r126,r127⟩,⟨r128,r129⟩⟩,⟨⟨r130,r131⟩,⟨r132,⟨r133,r134⟩⟩⟩⟩,⟨⟨⟨r135,r136⟩,⟨r137,r138⟩⟩,⟨⟨r139,r140⟩,⟨r141,⟨r142,r143⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB].getD i Jl) (fun i=>[(uI),(uO),(uEC),(uNj),(s 4 15 21),((fun t=>jU (t%268435456) (t >>> 28))),(uQA),(s 7 8 5),(uNu),(uSX),(uHs),(uUC),(uMv),(uLw),(uPM),(uYi),(uH5),(uLV),(uBf),(uT7),(s 4 15 33),(uMP),(uF0),(uFf),(uLS),(uJn),(uGq),(uIh),(s 4 9 30),(ual),(uTA),(uQj),(uYp),(uFZ),(uAO),(s 4 10 31),(uFL),(uPg),(uI8),(uN5),(uPV),(uII),(uUB),(uU),(uTt),(uAb),(uaB),(uNK),(uY7),(uW4),(uVt),(uON),(uVu),(uRU),(uJH),(uLW),(uAM),(uW2),(uCN),(uJF),(uQt),(uWN),(uZ1),(uBI),(uGR),(uIK),(uRl),(uW9),(uQM),(uUP),(uVx),(uQX),(uA0),(uXv),(uPK),(uKK),(uIb),(uNh),(uKJ),(uWl),(uDp),(uJK),(uDD),(uOi),(uCq),(uUu),(uJY),(uIc),(uKq),(uE0),(uVS),(uI5),(uXY),(uT9),(uLU),(uJL)].getD i (uI)) (uI) 8 5 7
theorem uCnJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55:ℤ}
 (r0:bZBg x31 x11)
 (r1:bZAz x31 x11)
 (r2:0≤x37)
 (r3:bZIh x37 x31 x51)
 (r4:bZAg x37 x31 x51)
 (r5:bZGJ x42 x51 x11 x9)
 (r6:bZx x42 x51 x11 x9)
 (r7:bZBg x42 x25)
 (r8:bZAz x42 x25)
 (r9:bZJ0 x44 x31)
 (r10:bZGG x44 x31 x9 x28)
 (r11:bZBt x44 x31 x9 x28)
 (r12:bZBf x45 x44)
 (r13:bZCX x45 x9 x44)
 (r14:bZDS x26 x32)
 (r15:bZDW x26 x32)
 (r16:bZDS x27 x33)
 (r17:bZDW x27 x33)
 (r18:0≤x34)
 (r19:bZOO x34 x51 x11 x9)
 (r20:bZEE x34 x51 x11 x9)
 (r21:bZBg x34 x12)
 (r22:bZAz x34 x12)
 (r23:bZGJ x35 x51 x11 x28)
 (r24:bZx x35 x51 x11 x28)
 (r25:bZBg x35 x13)
 (r26:bZAz x35 x13)
 (r27:bZAt x36 x26)
 (r28:bZAt x36 x27)
 (r29:bZAE x36 x26 x27)
 (r30:bZDj x9 x14)
 (r31:bZAf x9 x14)
 (r32:bZGk x3 x4 x15)
 (r33:bZDj x6 x16)
 (r34:bZAf x6 x16)
 (r35:bZAf x7 x17)
 (r36:bZC3 x26 x54 x18)
 (r37:bZDj x27 x19)
 (r38:bZJd x27 x20)
 (r39:bZOE x27 x55 x21)
 (r40:0≤3+x49+x4+x55+4*x22)
 (r41:bZOU x38 x21 x55)
 (r42:bZOU x38 x22 x55)
 (r43:0≤x39)
 (r44:bZFA x39 x47)
 (r45:0≤3+(-1)*x47+x4+x55+4*x23)
 (r46:0≤4+x9+(-2)*x24)
 (r47:bZQa x9 x24)
 (r48:bZAt x40 x24)
 (r49:bZIx x40 x11)
 (r50:bZLe x40 x24 x11)
 (r51:bZLB x41 x9 x40)
 (r52:bZKD x41 x9 x40)
 (r53:bZAt x43 x41)
 (r54:bZC3 x43 x46 x54)
 (r55:bZGn x43 x41 x46 x54)
 (r56:0≤x9)
 (r57:0≤x28)
 (r58:bZE2 x9 x28 x46 x53)
 (r59:bZCB x9 x28 x46 x53)
 (r60:bZAy x51 x46 x26)
 (r61:bZBM x51 x46 x26)
 (r62:0≤x31)
 (r63:bZAz x31 x51)
 (r64:bZE8 x11 x29)
 (r65:bZAt x30 x37)
 (r66:0≤x53)
 (r67:bZDk x53)
 (r68:0≤x0)
 (r69:0≤1+(-1)*x0)
 (r70:0≤x55)
 (r71:bZCa x46 x10 x0)
 (r72:bZEv x46 x10 x0)
 (r73:bZBM x2 x10 x27)
 (r74:bZBO x51 x31 x11 x9 x3)
 (r75:bZCr x46 x26 x9 x3 x25 x2)
 (r76:bZAt x48 x45)
 (r77:bZHR x48 x4)
 (r78:0≤x26)
 (r79:0≤x27)
 (r80:bZBf x53 x32)
 (r81:bZAt x53 x32)
 (r82:bZBf x0 x33)
 (r83:0≤x49)
 (r84:0≤x4+x29)
 (r85:bZCr x46 x26 x9 x3 x12 x2)
 (r86:0≤x54)
 (r87:bZJv x6 x29 x9 x3)
 (r88:bZKA x6 x29 x9 x3)
 (r89:bZCR x7 x46 x26 x30 x9 x3)
 (r90:bZBn x5 x46 x26 x4 x9 x3)
 (r91:bZB9 x8 x46 x26 x54 x9 x3)
 (r92:bZFU x8 x46 x26 x54 x9 x3)
 (r93:bZA2 x6 x7)
 (r94:bZAE x7 x5 x8)
 (r95:bZA2 x27 x55)
 (r96:bZPb x26 x3 x13 x1)
 (r97:bZIX x10 x36 x1)
 (r98:bZHa x29 x30 x49 x10 x46 x14 x1)
 (r99:bZGk x3 x4 x15)
 (r100:bZJz x3 x4 x15)
 (r101:bZNz x26 x54 x8 x6 x16 x52)
 (r102:bZNz x26 x54 x8 x6 x17 x52)
 (r103:bZE8 x18 x52)
 (r104:0≤4*x29+(-1)*x30+(-5)*x49+x10+2*x46+2*x14+x1+(-1)*x3+2*x52+4*x54)
 (r105:0≤21*x29+(-4)*x30+(-24)*x49+11*x10+8*x14+8*x54+3*x1+(-2)*x3+4*x52)
 (r106:0≤74*x29+(-8)*x30+(-92)*x49+38*x10+6*x46+48*x14+50*x54+(-3)*x3+25*x52)
 (r107:0≤38*x29+(-6)*x30+(-44)*x49+22*x10+(-4)*x46+20*x14+8*x54+6*x1+(-1)*x3+4*x52)
 (r108:bZD5 x26 x55 x1 x10 x27 x54)
 (r109:bZD5 x27 x54 x1 x10 x26 x55)
 (r110:bZDj x27 x19)
 (r111:bZAz x27 x19)
 (r112:bZPh x20 x50)
 (r113:bZBf x50 x38)
 (r114:bZAt x49 x39)
 (r115:bZFV x47 x55 x3 x27 x4)
 (r116:bZOU x50 x23 x55)
 (r117:0≤x10+2*x55)
 (r118:bZJN x31 x10 x27 x54 x9 x43)
 (r119:0≤-1+(-1)*x29+2*x49+(-1)*x46+(-2)*x14+(-2)*x54+(-1)*x52+(-1)*x50)
 (r120:bZD9 x26 x54 x18)
 (r121:bZV x20)
 (r122:bZV x14)
 (r123:bZB4 x12)
 (r124:bZB4 x13)
 (r125:(0≤1+x14+(-1)*x24∨0≤-2+(-1)*x14+x24))
 (r126:(0≤1+x31+(-1)*x11+(-1)*x46+(-1)*x26+x10+(-1)*x27∨0≤-2+(-1)*x31+x11+x46+x26+(-1)*x10+x27))
 (r127:bZEW x19 x20)
 (r128:(0≤x26+(-1)*x54+(-1)*x18+(-2)*x55+x36+(-1)*x1+2*x20∨0≤-1+(-1)*x26+x54+x18+2*x55+(-1)*x36+x1+(-2)*x20))
 (r129:(0≤1+(-1)*x9+2*x14+(-1)*x19+2*x20+(-2)*x55∨0≤-2+x9+(-2)*x14+x19+(-2)*x20+2*x55))
 (r130:(0≤-2+(-1)*x55+(-3)*x21+x19+x20∨0≤1+x55+3*x21+(-1)*x19+(-1)*x20))
 (r131:(0≤-2+(-1)*x55+(-3)*x23+x19+x20∨0≤1+x55+3*x23+(-1)*x19+(-1)*x20))
 (r132:(0≤-3+(-3)*x22+x27+(-1)*x20∨0≤2+3*x22+(-1)*x27+x20))
 (r133:(0≤-1+(-1)*x27+(-1)*x26+x51+(-1)*x46+(-1)*x15+2*x19+(-1)*x20+(-1)*x55∨0≤x27+x26+(-1)*x51+x46+x15+(-2)*x19+x20+x55))
 (r134:(0≤x31+x9+(-2)*x14+(-1)*x6+x16+(-1)*x46+(-2)*x26+(-1)*x55∨0≤-1+(-1)*x31+(-1)*x9+2*x14+x6+(-1)*x16+x46+2*x26+x55))
 (r135:(0≤-2+3*x15+x6+(-1)*x16+(-1)*x29+(-1)*x55+(-1)*x20∨0≤1+(-3)*x15+(-1)*x6+x16+x29+x55+x20))
 (r136:(0≤-1+(-1)*x37+(-1)*x34+(-1)*x9+x12+x14+3*x26+(-1)*x54+x46+(-1)*x4+(-1)*x7+(-3)*x3+(-3)*x15+x19+3*x20+(-1)*x49∨0≤x37+x34+x9+(-1)*x12+(-1)*x14+(-3)*x26+x54+(-1)*x46+x4+x7+3*x3+3*x15+(-1)*x19+(-3)*x20+x49))
 (r137:(0≤-1+x13+x9+(-2)*x14+(-1)*x4+x15+x43+(-2)*x46+(-2)*x54+x28+(-1)*x51+(-1)*x26+(-1)*x29+(-2)*x27+x19+(-1)*x55+x31+(-1)*x20∨0≤(-1)*x13+(-1)*x9+2*x14+x4+(-1)*x15+(-1)*x43+2*x46+2*x54+(-1)*x28+x51+x26+x29+2*x27+(-1)*x19+x55+(-1)*x31+x20))
 (r138:(0≤2+(-1)*x26+(-2)*x54+(-1)*x46+(-1)*x51+(-1)*x29+(-2)*x4+2*x3+(-3)*x27+(-1)*x19+2*x20+(-1)*x55+x43+x31∨0≤-3+x26+2*x54+x46+x51+x29+2*x4+(-2)*x3+3*x27+x19+(-2)*x20+x55+(-1)*x43+(-1)*x31))
 (r139:(0≤3+x51+(-1)*x9+(-1)*x25+(-1)*x24+(-1)*x46+(-2)*x26+x10+(-1)*x4+2*x18+(-2)*x27+(-1)*x19+2*x20+(-1)*x49+x14+x43+x55∨0≤-4+(-1)*x51+x9+x25+x24+x46+2*x26+(-1)*x10+x4+(-2)*x18+2*x27+x19+(-2)*x20+x49+(-1)*x14+(-1)*x43+(-1)*x55))
 (r140:(0≤3+(-1)*x26+(-2)*x54+(-1)*x18+(-2)*x9+x51+(-1)*x46+(-5)*x4+(-1)*x6+(-3)*x3+(-1)*x7+(-1)*x15+(-2)*x27+(-1)*x19+x14+(-4)*x31+(-1)*x20∨0≤-4+x26+2*x54+x18+2*x9+(-1)*x51+x46+5*x4+x6+3*x3+x7+x15+2*x27+x19+(-1)*x14+4*x31+x20))
 (r141:(0≤2+x51+x11+(-1)*x9+(-1)*x25+(-2)*x3+x15+x26+(-1)*x24+(-1)*x29+x10+x20+(-1)*x31∨0≤-3+(-1)*x51+(-1)*x11+x9+x25+2*x3+(-1)*x15+(-1)*x26+x24+x29+(-1)*x10+(-1)*x20+x31))
 : False := by
 exact Gap74.uci (jYe x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55)
  (efBS (l (q (a jVHc jVAD))) (l (q (a jV1 jVAH))) jVEK (l (q (a (a jVAB jVCe) jVBW))) (l (o jVFW (q (a (a jVAS jVCL) jVB4)))) (l (q (a (a (a jVAY jVB4) jVG) (v 9)))) (l (o jVMX (q (a (a (a jVAp jVBW) jVJ) jVC)))) (l (q (a (a (k 1) jVAY) jVB8))) (l (q (a jVAp jVCG))) (l (q (a jVUW jVJl))) (l (q (a (a (a jVBM jVCe) jVC) jVu))) (l (o (q (a jVUg jVJm)) (q (a (a (a jVBT jVCL) (v 9)) jVz)))) (l jVkT) (l (o (q (a jVBK (v 9))) jVkU)) (l (o jVCv (q jVJT))) (l (o jVO3 jVEZ)) (l jVha) (l (o jVLq jVDd)) jVEx (l (q (a (a (a jVHD jVB4) jVG) (v 9)))) (l (o jVFK (q (a (a (a jVNI jVBW) jVJ) jVC)))) (l (q (a jVHD jVAP))) (l (q (a jVAR jVAL))) (l (q (a (a (a jVAO jVB4) jVG) jVu))) (l (o jVFD (q (a (a (a jVAW jVBW) jVJ) jVz)))) (l (q (a jVJP jVAf))) (l (q (a jVAW jVAT))) (l (q (a jVAU jVV))) (l (q (a jVAU jVX))) (l (o (q (a jVAK jVs)) (q (a jVAK jVm)))) jVVc jVRq (l (q (a jVDc jVDj))) jVVY jVbv (l jVid) (l (q (a (a jVH7 jVC8) jVA0))) (l (q (a jVX jVAs))) (l (q (a jVM1 jVE2))) (l (q (a (a jVM1 jVBa) jVFs))) (l (q (a (a (a (a (k 3) jVCB) (v 4)) jVBa) jVEn))) (l (q (a (a jVAM jVFI) jVIy))) (l (q (a (a jVAM jVEb) jVIy))) jVIA (l (o jVKF (q (a jVAm jVBg)))) (l (q (a (a (a (a (k 3) jVBg) (v 4)) jVBa) jVGI))) (l (q (a jVVj jVBN))) (l (q (a jVRt jVBS))) (l (q (a jVA1 jVf))) (l (q (a (a (k 2) jVA1) jVG))) (l (o (q (a jVAZ jVp)) (q (a (a jVAc jVAZ) jVJ)))) (l (q (a (a jVRx jVC) jVA1))) (l (o jVMI (q (a (a jVSA (v 9)) jVAZ)))) (l (q (a jVBQ jVAb))) (l (q (a (a jVUk jVBV) jVJD))) (l (o (q (a jVA3 jVBH)) (q (a (a jVde jVBj) jVKU)))) jVDD jVC4 (l (q (a (a (a (v 9) jVu) jVPN) jVB6))) (l (q (a (a (a jVC jVz) jVKN) jVBG))) (l (q (a (a jVBW jVBj) jVBp))) (l (q (a (a jVB4 jVBV) jVBl))) jVCl (l (q (a jV1 jVSB))) (l (q (a jVAD jVd))) (l (q (a jVy jVAB))) jVdS (l (q (a (k 1) jVB6))) jVA9 jVBh jVRF (l (q (a (a jVBV jVAA) jVj))) (l (q (a (a jVBj jVAG) (v 0)))) (l (q (a jVJj jVBt))) (l (o (q (a jVWT jVJ)) (q (a (a jVWT jVC) jVAV)))) (l (q (a (a jV3s jVv) (v 2)))) (l (q (a jVBL jVA5))) (l (q (a (a (k 1) jVAw) jVBk))) jVCT jVCR (l (q (a jVBG jV5))) (l (q (a jVB6 jV3))) (l (q (a (v 0) jV4))) jVcQ (l (q (a (v 4) jVd))) (l (q (a (a jV3s jVI) (v 2)))) jVUb (l (q (a (a (a (a jVBE jVAx) jVw) jV6) jVBA))) (l (q (a (a (a (a (k 4) jVAy) jVd) jVAF) jVBC))) (l (q (a (a (a (a (a jVAk jVBj) jVBp) jVa) jV6) jVBA))) (l (q (a (a (a (a (a (v 5) jVBj) jVBp) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a (v 8) jVBj) jVs) jVE0) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVBV) jVV) jVC8) jVC) jVP))) jVHf jVHE (l (o jVDN (q jVBx))) (l (q (a (a (a jVs (v 3)) jVL) (v 1)))) (l (q (a (a jVD jVGB) (v 1)))) (l (q (a (a (a (a (a (a (m 6 jVd) jVLZ) (m (-2) jVCB)) jVFN) jVVO) jVAg) jVBF))) (l (q (a jVDc jVDj))) (l (q (a jVD9 jVDf))) (l (q (a (a (a (a jVdT (v 8)) (v 6)) jVAn) jVBw))) (l (q (a (a (a (a jVdT (v 8)) (v 6)) jVAo) jVBw))) (l (q (a jVAq jVBw))) (l (q (a (a (a (a (a (a (a (a (a jVIF jVy) (m (-5) jVCB)) jVB) jVKN) jVAg) (v 1)) jVP) jVLF) jVWV))) (l (q (a (a (a (a (a (a (a (a (m 21 jVd) jVLZ) (m (-24) jVCB)) jVFN) jVIp) (m 8 jVC8)) jVBF) jVAV) (m 4 jVBw)))) (l (q (a (a (a (a (a (a (a (a (m 74 jVd) (m (-8) jVa)) (m (-92) jVCB)) (m 38 jVB)) (m 6 jVBV)) (m 48 jVK)) (m 50 jVC8)) jVCo) (m 25 jVBw)))) (l (q (a (a (a (a (a (a (a (a (a (m 38 jVd) jVeC) (m (-44) jVCB)) (m 22 jVB)) jVVO) (m 20 jVK)) (m 8 jVC8)) jVDz) jVP) (m 4 jVBw)))) (l (o (q (a (a (a jVBl jVIC) jVe) jVB)) (q jVvR))) (l (o (q (a (a (a jVBt jVJD) jVe) jVB)) (q jVvS))) (l (q (a jVX jVAs))) (l (q (a jVm jVAt))) (l (q (a jVE1 jVBb))) (l (q (a jVBb jVAd))) (l (q (a jVDC jVAQ))) (l (o (q (a (a jVBZ jVBx) jVP)) (q (a (a jVBZ jVm) jVY)))) (l (q (a (a jVBb jVEL) jVIy))) (l (q (a jVB jVIC))) (l (o jVDA (q (a (a (a (a (a jVRu jVHZ) jVJD) (v 9)) jV1) jVBQ)))) (l (q (a (a (a (a (a (a jVNN jVUf) jVBj) jVAi) jVKU) jVC7) jVCC))) (l (o (q (a (a jVHC jVE0) jVn)) (q (a jVdT jVZ)))) jVHr jVCw jVHi jVKX (l (o (q (a jVL8 jVp)) (q (a jVbk jVf)))) (l (o (q (a (a (a (a (a jVHc jVJ) jVBj) jVs) jVB) jVm)) (q (a (a (a (a (a (a jVAc jV1) jVG) jVBV) jVV) jVD) jVX)))) (l jVsE) (l (o (q (a (a (a (a (a (a jVV jVE0) jVn) jVIy) jVAK) jVe) jVBO)) (q (a (a (a (a (a (a jVEg jVC8) jVZ) jVIC) jVAU) (v 1)) jVA7)))) (l (o (q (a (a (a (a jVEj jVAg) jVi) jVBO) jVIy)) (q (a (a (a (a jVIK jVAi) jVh) jVA7) jVIC)))) (l (o (q (a (a (a (a jVAc jVBx) jVIw) jVh) jVS)) (q (a (a (a (a (k 1) jVBa) jVGG) jVi) jVl)))) (l (o (q (a (a (a (a jVAc jVBx) jVGM) jVh) jVS)) (q (a (a (a (a (k 1) jVBa) jVIo) jVi) jVl)))) (l (o (q (a (a (a jVAa jVHg) jVX) jVl)) (q (a (a (a (k 2) jVHh) jVm) jVS)))) (l (o (q (a (a (a (a (a (a (a jVGC jVs) jVBW) jVBj) jVo) jVAt) jVl) jVBx)) (q (a (a (a (a (a (a (a jVX jVV) jVB4) jVBV) jVM) jVAs) jVS) jVBa)))) (l (o (q (a (a (a (a (a (a (a jVt (v 9)) jVAi) jVQ) jVc) jVBj) jVBp) jVBx)) (q (a (a (a (a (a (a (a jVI4 jVC) jVAg) (v 6)) jVr) jVBV) jVBl) jVBa)))) (l (o (q (a (a (a (a (a (a jVAc jVEi) (v 6)) jVr) jVw) jVBx) jVl)) (q (a (a (a (a (a (a (k 1) jVD8) jVQ) jVc) jVd) jVBa) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVNM jVAR) jVC) jVI) jVK) jVLK) jVE0) jVBV) jVY) jVF) jVCo) jVD8) jVh) jVMb) jVDC)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVAB jVAC) (v 9)) jVN) jVq) jVIz) jVC8) jVBj) (v 4)) (v 7)) jVCi) jVEi) jVi) (m (-3) jVS)) jVCB)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVEt (v 9)) jVAi) jVY) jVM) jVA3) jVPN) jVKU) jVu) jVB4) jVs) jVw) jVB3) jVh) jVBx) jVt) jVl)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVk jVC) jVAg) (v 4)) jVo) jVBQ) jVKN) jVJD) jVz) jVBW) jVV) jVd) jVBt) jVi) jVBa) jV1) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVO4 jVKU) jVBj) jVB4) jVw) jVAl) jVAr) jVKE) jVi) jVBO) jVBx) jVA3) jVt)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVMK jVJD) jVBV) jVBW) jVd) jVAu) jVAV) jVNt) jVh) jVA7) jVBa) jVBQ) jV1)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVBW) jVC) jV9) jVp) jVBj) jVBp) jVB) jVY) jVA0) jVB3) jVi) jVBO) jVDC) jVK) jVA3) jVBa)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBE jVB4) (v 9)) jVv) jVf) jVBV) jVBl) jVD) (v 4)) jVAq) jVBt) jVh) jVA7) jVCB) jVq) jVBQ) jVBx)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVMD jVKU) jVn) jVAF) jVBW) jVBj) (m (-5) (v 4))) jVQ) jVCo) jVF) jVo) jVB3) jVi) jVK) jVJl) jVl)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVUQ jVJD) jVZ) jV6) jVB4) jVBV) jVO0) (v 6)) jVCi) (v 7)) jVM) jVBt) jVh) jVq) jVJm) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVBW) jVG) jVC) jV9) jVAV) jVM) jVV) jVp) jVw) jVB) jVS) jV1)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVB4) jVJ) (v 9)) jVv) jVAr) jVo) jVs) jVf) jVd) jVD) jVl) jVt)))))
  (d 50 (d 55 (d 14 (bKC 0x7807844f2104180060796174e67a0682ca528288d649f861e1278fdf1be493cb81ac3273f0f1f0fa11f3706e6285099c538364d30f7cdd488d40549582c68dc9b93aa117c771c2127e0c3c127bdf0df124fa065864f3f31f3a11f9b81b8c50508ce14e22a0934c3ef99d589ea00a06c646e26e5f1746f438e49e09e1263c6f06f4932e0533c1f78e238f808de0c34344e4a426c0c192020331bd3f12c05a6e278ce441024fc187824f7be1be249f40cb0c9eea6748f4b0df14b21a18c0560fe4512fef99f1dae348248be49fc187c127defc37e249fa072c393dd667547a5c37e29721a8bf81fc1fd45197f7e67c7b5c6a8189352a2a85ef4730682c3f1fdf0f3f0fdf2bf1f71e26689c99fa4089cd197466e7e9fd3fc113204e1e0ae944a84e9922f42a4468817ce67916034167c0f0c6781e3a34bf3001887180967e6d3cc08b09c4f4a2e851f0f30f3c3dc8f47c65130051949cb265af3d9e4e8ca54109d21908ed88c88c4828e0283f29fe151e2b334038403804c29f34940033a8d05928dc6ff35fce0b2ecd1000400500e20b1ecd3d00f1295f403a04c4133f8c53d050414fb324005005f0c51a202002f1fc0fc3c67e07e3e8f4b94c44ec4020ba8c3e4f59fe7b4fcc824b07202150f02f3e078633c0f1d1a5f98001540726b3f369e6044810a437e40cc92230fbab107c004cd722af1bc843703092950a82f1214b0ba7902049f830f049e4adcef86f8927d032c33f3af2ea674df2656fbe54684d45411457f7d9f1ddfe57c6902d0685c570bd2800c4012813fc2380070092850084311d8e08763076c52ccff314b5037014ac7060c8e297606d04f09c2900c5e1e44713cf66b03b00f4adeb0b254fa61bc0438560fbc8485cd910101783000c0f0342e2aa9c0400e49) (d 15 (d 121 Jo (d 122 Jp (d 44 (uYi 0x583c6438d143e97850c40987794eb61) (d 115 (d 93 (jU 12882584 0x893374e9ba5789f18f193749706a0406f8968f906c20dc6f2960084012fc12c12ff8c7c101be25a96e83f) (d 4 (jU 13963931 0x18fe49fe927eb7e77f1bf924fcb81eb0f2775c3ceb53d9dc1ea0f0b411ac5d682b41124092849024a0916fe3f87a9939eac6b13) (jU 12882589 0x31f927f493eb7cefc6fc927cb81d61c9dd61e7549b3b83a8381d11a93595091d11d13a83aa3a83aa1d2df8fe1d4e5e563513))) (d 13 (uQA 0x260f8e33c0f1d1a1f8721e20042742b0f7ca3b08d) (d 93 (bKC 0xb17645e91678be0be916b807bc70fdc0b31c8cf8beac2c9c9480cf8ced98bf1bc70781dbcacdcad389e43bb1283c675e9d64691f11f4eb2e0223c3c083fb8510e535f8da61335ad96c3758bc61f188d2291f3e47878103da434ca65e12625423285e53c7fd1fcba3fc3fd1fd18bebc7ce1e26344393f97071babab8ddc5ee1f7174b47f9f17d787cd0dc5c4eb22b11e8d917a4582fc2f82fa45ae01ef1c3f702cc7233e2fab0b27252033e323662fc6f1c1f876f2b2b5e2790e07) (d 11 (d 118 (uH5 0x4cc93d24c1be1bc1bd24d70299e1f78e23a99b1bd68693929069f696b31bdf99e0fd3b11d696af) (d 74 (uBf 0x51625792562f233e0cf925740217e5c1f9e0e10e825e1e300403b908542176eb79de1792e467cfc5f970e443c03013db1) (d 109 (d 16 (d 20 (jU 15045156 0x17ef231fa463c55ab518d4648c7c0ad01b20ac5b34e85c790b1f0ecf9a806a0bf510ecf0b5c2c1062efd49062418aad1eab42ad45596a33f6cdda1d0874799c720d93504d42f) (jU 13963810 0x10df2fbf4bef125447f847fa5f7c4fa02c93e38b4eff8f3fc7c9e7d1f08f9b1449e7d15e89bfb498601251e92849512488ff7f8b7693849c797df23e51f4e499)) (d 95 (d 20 (uT7 0xd2c93f493c615be37c927ae06b0cf927a7e3c7c79facd266e0dcac83f39a7c8cd097611ec2185182df3f865c2918f81f1f9a8dc9baf) (jU 11801122 0x79649fa49e30adf1be493d7035867c93d3f1e3e3cfd66933706e5641f9cd3e26684bb08f610c28c16f9fc32e548c7c0f8fcd46e4dd3879)) (d 108 (bKC 0x81d3f21cfa813f9ecb898870ca584ae2e56167ebcf8238a45b5200a096e7eb811d25618be1c20ef8804522c0c147a7b2ee79731f78f5f17df1e7fcfba77166d02130e2d593463cc18ff1fe3cbafbe7f39a3260cda141ee1cd83909130ba17b14bf61dda8c6c59847f1fd1e01ca93a4e15b3f7b708c060309a9b0d02f8d0a079f1eae3c30699e3f1d2f8be9f88ef9fc64cfe7f5a4d83151e7539daee3dc3a14beffbb70e3f53164f241c848905b0bd88fffa4da604b87168ed3db7938a700044ee05d052640952e7ecdbfa68082e5c32028cd1009017c2851f318b38b9c7af9bf87f3f06f2f5fabc53d3fe1b11a2814330f88d864343bf9ffcce5f1fbc1e63250a8be2a1fe7d57c37b6f5f37f0fe7e0de5ebf578fd3de0368040560f0994d36737f7f7ff3380c7e7e703b4060be0e534402c05ebf3e770785788f71e93c2fa9f13e53c5c5ea9e8e7f67334e07055d4d91d6d0f3e7ff4d8bccf32e0f0be299ef791d6383ec7a8e0ba5c2ed474bc7afa3410faa9ea8fe38fe3f8e5cbb65c5e99f63dd74e8a5e0c324462905e30804581918143d9c3890655b25860f32e4ba9664fa5bff2f2674f513f10f3137d492e61e6062f2eff478c1539c1c7c5df083949110ba17b13e1f27ec65c5c0e4fece5f0f95cae74babc5e4b64508a5633299bc064b54f69e13efc7ebf6e8a515bc1e2f40729aa21782f6beb83c97317cae173867f9fef9d1890516cf18b3c355df9f0bb047e8c08a6812250511a231282f36b0991a958d21b5cbb22685793f1ad2b91460c9b9b4498559abbe34c484f1027dc883268d19705012251502f89452302ebd567e515779424e186b8c71aa1132e0948ae9f57338f1c165fb3ee2ecdb4842f38f9c4e8a4e37d9e78a9279f6eda2301de405106040385c4a33322884812088d2284123c1e82549bd5c6e076b19182278bd928221cf3f9fc7f7ace218fe66790f2071f987c87d43c53cfa1f1f134fd5c4ebbeff5d87632fcef9b66b7afea187c310c5e1f3e87cf77dfe3b1ec5e12725483b05fbe5b86b1ae2c6541fb1beead6cc0c38d4444034966be6c35ae30c74c2d61d9bf05c9e5dfde254b9392a793d4e79f4f5b332624d8311422faee84bc8f9125e7be9e74cf714c59783109100a217bd7e8e3dafe7cd01ed3e003c5f8cd0cd578f67caf25e1c11940c0d77d401ecfe850fe9b934f3ec79785ed87f9c9d9fbf8dc27964bd360c4dc4f4beb47fcbdf71fe2cb7abf597cc59789e6793f6bc23858a7bb82c27caf85f3747b94d27e7a78b8d9c00005209e6ce7d9d59ac16abf91c5d3aef6680204f888394d110c217c514356327a4b878d40c93878927a6f86fa93ae1461af279ff1ef36c4a7b1b3c4c4cfc2e7a8147a87ac046fbef5b727e6c4db3b4e25a3218ef5ecfa803e204fe854321cd0d094702f64ef4cdc1b9d02b4e9a4e9171e409d6a2020a8139d5737f377f2cecfa4828be2497fe2e55b002cae82f07e8168462499d59f88608126241505f27f307cfd1c70c513ce8968794c6cafa8093b0f99d17c2ebf97c244352de2fce27c3d87f1cb1d71368fc33c4c0058e793b43e6eb9ccfa0417868578c21f4d97c6173ab67f7ad9e720013e9fac0120a2093639f64e15c5ee39fe70042764146488c490be0b2811322c8c4ca009783ba197812f0594280225ec81b82831b9033904ee8d86212f025e2e34986052c871aa4c800191320264b2f1f0f33bcc61844bc497d8f853bd143f1fce0e6e51b838c13d0fa000e2929fbbcd05c096061452a1605ee5ab15a5d) (bKC 0x10f87d3da210aaafeb58ebdbc76499f653d4711db476bcdd9f5794d31024fc5754c27b95abf79da3b6be593234f97029a129c244dd9307212251882f72414e0c00e130680202c0a0cc130ce1bc8a30200d3c0218c8e0384e038a83b0845900c20220b8462723e287e46a1cfe0640a8cd1654023500850311772fd1c7b5f6ebee680f69f001e2fc66866abc7b3ecbc382328181ae3eff49b4c0970e2c8ecdab6f2714e00089dc0ba0a4c812a5c7ed3e9a020b970c80a335402405ed58bd18469f4fe7e03205461d34fcfcf81ed7ab8f5f5f73407b4f800f17e3343359e7d9787046503443fede3e3fd3da67f221eebfc7fa7f11ef9fe393f7f7e5d1d3b4ff1ef3e5f0d5f1f2eff7cfe99fd7f0f27f0e9e8f783a8554ea020a48946b0bc507b0d9d5de4e79e82f075e4eb8830282a2f4335a08126281705e7c2c1cb961e8d767ba7a958b84ca9c5a8b1e585cb14bc5003e56668a0a125341f85ee5e8fcbf2604b87164766d5b7938a700044ee05d04404c8124571fb4fa68082e5c32028cd5009017c15a2f)))) (d 16 (d 6 (jU 13963940 0x1f3e5c7e971e37a02b245f845fa5c7c2ba04d7a64e9f8793e5e8b845c5fe2a117f9267e267c2f85ea125f12f8b7a1ede86f51bc88bf3fe9a7a3be64e51728b87afe17f1b) (jU 15045285 0xaef902fd205e0090a8ce1f187c902faa3a036aad939bf0f1be5e61c18717fc49517fce6f59bc02417f2a4121048404878090025004587c7eada7969f19b930e4c387aff0bfc4cbf9)) (d 124 (bKC 0xc0d1168a021f4fe8c3f2caf09f28f67354c8722be905cf417882f482f23cb905e3ef827fbdf44f6ec336b052b4b32b02b03350a55351352e82f6d2e3763c4e454ef26de5647251c51d9a728f7f173d78bd2e53e5e3362b8dad13b9f5e1378f2ba569259af7f8f2ae0a41eecda2427ef65f1792956a4c7905231c528f9b2f4d4de26f66c3b9f9b3ffed2f262ea9530958cba30a52c25b5954898d148f290525d37bf063c2c6417630c67d84ac6cf208520913104179bf93fd667fa4869c3f8f3069d2e2b3cc4dc31374b8ad3be07fa80ed1139be8f0ab9f8f1df037e8869ecdd3f4020869dcdd1e9845e9fca6114c227fa3cff41fe9731377fde4786f8550779ba2e35f87b091214817b15f0a17f6bab8fdae11f4d995bdce339661875475d9a5e4e475ef9be7f87653763a6146155e3f94dd7be3edfa3aae3eb8ae5f39f49eb8e23a7e1f8f4dd8e1855856efa86424e48b08a0be1eaaebbdac70de988c0d87b48e11d118ef456b88e21a77742e7a4d43a5b90e8de7f0fe8b6a1d7499f5f86f31cf638c75c8efaaeb1b83785a0b4f43a371fcbf9b49c1b424048b08d0bc7fbb8908b9b50bdf67622489e09e6760fe4c0a94a87e4ef65cfe4fe4f0847ea862864acb085c9e3f2487e09602c2243e242245c9e7e4aad161167f0847e2866866c9e88a42d248a4900bdcbd39e7f40be2fff92c5e54312abe0aaf92c5e8457a07c87f7a7bfe67fa00e380a3820e0a602686288d72860a180e2039e6e7839e4739155fc7380fef9fc043a717045c16a6c29b30e51aa42502f850897a693be390be991d3339ab362cd923a62d8749dfc0855974e87c790f27eb491f3761a9dc2771334f11f39dedad860b539e88c2231e88c911366cfd971f2745b92e90bc485ef91f376189dc67727242e872c91395217830a72ae9d7e347aedd39ea9c53a6fa3adfd5db8b1a7c3e6575c6793d1a6404990c8f70a9db838a74e92f188cfdc58c3e5f1f48a49cc420c4894710be1033093a6ef979fdc9c61171ff4f70f7234f1aedfadebc6b69e0f13ae78e75ce6d563eb158f0c9eec64d7f0af4fd2ed86cfbc6b61e2f0f64324cd212624503d85efe2302fe3be3df933c726d65e32fdfdbf94e7b42c0b120d76761164959b06c144d1044c81cbddceb708d1177ec8b12cd10a417519537730a17e2e8fd1d3f2681c1f4a3c51e2d8a70bfd60e5d03cb40eef9774a41485f88317e77c9d73cee35c3e7c4f87cf80f4a3e5b2b690c3d1c518ba9f14f9fdf2ee148a913d390a412a92382f0441050f23f17d26bcd9f1e2c18f2fcbfa5f956b23063c38f2ad3cf984fc787f87fab2751760c1f060ab5819327720c4254e2e85ef68d3faaa5e6794788f5143545153ac6ec682620a80b09fa1aca9c9dc428a7241004a74400bdcfbcdeaef8e384e7b8abcfe1f8ee4cfbba7e9db4dce0d73a7219100414e3a7ad318754b41a5e179de0f75fb2fc0e6f83ea18067fa72181024149d49c34e0418d1610217b117f5d1fda7d7be4ceb93c23f51788bd3aeccf10bae75e8efcebacfd5e940500bf8ec17f59fcf25e5e4f78de3f784e917a73de564c8baebc2f3ecfd5e141509cb90a392282202fcf95cf9f18bf92e3cd72245f822fc971ebd3204cbd3219d93f327dad8222c4fd03f44ed2b60c51520948a222899c8bfccf87a69fb6026113f44fd661018431f52fd1500401022419e03d278235) (bKC 0x7b3e97c680446a2cd885557f7cbaf16163d39c6548bab3bd6479c27494bb1de369889a2728085a186ec3b982431f83bb7695d8b0a4cad5cf204d4c858b3f695095b7224be080352c1985efe8043a140c1d0bccf03c25f83a23e0ef599a5e12f39845e874ccff39fe7a3e231cd200804cf08f9cd5dbf979de17aa5efcbfcff97bebe6500c06b82e8588498d130ec1789cf386704e9fc12f876459c272ce67bc1ef39c0abafe99ca1a59f9e59d147888110b702ce4a3d70689cd382753defe7b7f6728e910a232604d1388ecbf8e6e0e0ebe1625e2c1c9ccbc17970b22f8e4665e1fd3ec89e1010f85893abda39b83a979ffa7c9d109198785a8b2bb97f63c1f85037086ec1413c9782f362efac8bfba1a757e80865d4796959569d35350552f7f69c9a5acebdca48390d118be17e7cfdbef60ff4311a0c0de968341a7cde067230d843c95e1008330d895c57d1e6c718b3ccdc9fdbcae88242f8b0b7b0d455545222e616a95f17d612e01241303184558bc78bd54295324c5c17608526643147050d7cfd54f9985d174e4484009508ca17b99249f8c01181f03da8938605bc378927293ca31025859191f31e67cbc21b0362f80f8f80968ef9581b0060bbd1bbac2801dfc11b136be35acefe8440214d824fe72478795270154df0df327093f901e80d30cfc53d1f8f0fa49f848fb0a4d021027e2091ee155956d30a8f0a80aa0526f9f618f938453bc2a40940af0c492232082f1d0fe9b934f3ec79785ed87f5c393b3f5f3a7964bd360c4dc4f4beb47fcbdf71fe2cbfadf597cc59789e67c321c68684859ba277a6dc371008124e9a4e99e3c8275a88082a09ceab9bfb730b2cecfa4828be0c434402805edf2f1f1cce3e990e463e190c46b3a693464c0dcd1e3c386ea66b6d93140a5594db69d5c386a33edda747676e148a5e0e025463285f24895eed6971cd8b1a14595565cefca8fc871a19aa44b33548132206b460a24a55aa1c1466a8c4b0bcbeafabd71eb216937418962bb364db06179f8385d051ac598bc78bd6e16cf24ce03871c2d5e49f478e7c4c131e2684b367e3e7bcc709c272f42004aa0790be088b603089ef261ba01257dca07ffc13a497440ee5c25c481d4b90194f9903d727672737c529e17017225389743530c2e97540c00c80c00d65cfe7d0c3fba53a2e12e240f481e0d4e0f2ab8ce03d05ab9097a425b0b9d0c686484bac7406ab1cface4df1e378f0f54684cd006813a407a6341e19a0653c443377a19fb1d3866833371a0b9c9a04d0369604b0786a891211417882e2a0100934f01ca78f1c382c9bc7abdf54ada504e209df555b680956d9fcd3a4f8f13c7b82e4f7a6820410a09c705a9ef3de3478a8bcbc6ed04efdb64dad26f1a78cda7bc8fda8214117862891191617bd143f1fd65cb5623d)))))) (uW4 0xc7927d24e3c6f837d24e5c1539e47df1ca3d463637d6c36272a94343ed114a8201408050086f9f9cf29623d6cee5b27)))))))) Jl)) (d 121 Jo (d 122 Jp (d 4 (bKC 0x17458730682d8e24f249bdc37124e80418d83f5c2c22c836dc4d035122480010ccd1004e01cbfb8fc31b14e689ac881a62ab8eecf72af4ab2689f09f4ab2e05f3c1f78e23af958dc0404c4d84d0e2f7272700132b27cffcf14e060377170f155bfc724f4932686f06f4932e0533c1f78e23a98d8deb4344e4a4082f12424112f1bcfccf14da5a371110f1488f63c49f249def0de249e814c23f661848c93f789b036894929091180300ca112fef27e1539b2389413db731e49f4938fde37924e5c089e11fd630a6a569c6d28de5281252920080424491267bc9f0bba513139af63c49f249e6f124f40a611fb30c24651e94929091180300ca2d2fef27e1778940a39a9411c2f2c39834ec0b61572fd2f2d2f8be97a373e3ee3c4cc3937368104ed5811732244d95af9f73e851d0a0d9830f129a70b3f1fdf0a8fc3f7cafc7dc7899a27267e9024b2085e7e9fd4c891786acffe3fbe2d1f87ef95f8fb8f13344e4cfd2049ee5e7e9fd4c8917866cbd307f1f19f81f8fabcee0f21889d0fc4804ff9fcf8d10f26839114906e1799ba19) (d 44 (d 93 J8 (uW2 0x121927d24e4c6fa49cb828322ecfe205dcc20cee55280090512d100806637cf8645d8fb19c813)) (bKC 0x783805e0e60d0594a5174285c7c3cc3cf0f723d1f18d8028ca91b2e19edd2346513084e90c667341f449f861e1279e37e0dfa49eb83430f3bf1e7d631bcfb70dcf11bc883c20e9ed2536bb12c4311ec498237f9888cedc372f8c372dd7859c9108e4178c7927c30e1271fbc6f249cb815849cf878f456c9823bc9b06c9c4952513a44c2a0882358d61587f7b982050c364d978bf2fa5439574a8c93f0c3c24f3f7c6f924f5c0d61a7751e747d5915bb69637ca5a1a26a540ab15667becc79fab2b1a262a4ae807321e135c3218ff98f993219705a9a85f91dac2fd17c9545d568abe6dc63e65c6261e01e03d2ab2ab33f991afd3d567e3149f42e2aa9c0400eec5d069cc16a724f4930d5b8dc926b80932e1f3c388749a3341a4e050034f9a6226abdcfa65c43bf8c9a54232713e070e08128be7c428d0d849fac6d4989c02a5bc37993093f203a02984fc7fa3e3c3d2659f9a4d002016659aacf4539c56de7d847c9855779a900a02f18e178209f43ad28b8185785e028220a754a2ed484fe3a7cae30a14050bc50abe0940b60d9b6268de42a2e6982eef0914252f8418d118ca178f6fa627ef794dde0850a9f853f1dde0947aef2205ca4bb7790da7c97f317e4f6fbf3289181230f062f32ae868cf0035ac2b59d6b156a34fd1277525cded84af77f3249185232f86acd1212a17cac21064a2790480632802923bfaff67e9be7727c232fc3f17c5bf9f2bd9732c9f10c634080248c2feb712c1b27b9dce357fcfdf40d372dda32084262d020c6890660be28c20d027e3d87c4ca05b2c20982c2e1759f96fdf8e5b44282458b6884abaf512e174006289102197c144688c4c0bdfd10141e6e4c186bc43de09e5f17df08eff9f277d1f9234d8313b88e73b5c9eb5f7fc7daff1e4731637e948a11fb1f475f1e5e68e3419cb786f28e3cfd1d5a679d3e26726e4fe383a1fde07205d576f7e8f0de7fa1fa7173f0315a37730ae1f3e6e4d76e9c9c04137c37cc9c339d301a619f97fa3f1e1f4c31e5c3924a80a831b45c5660b7242b4420adbe7d863f863fe5cbb6176df2e1c905415427bb11fe2f7f401b43fb3dfd8383f2bc2f363616b64e89c998a58af80008be89bbaeaebdfda5bbaf4020c282344f10140f62f07aef66f446f4e78aee00f2a55e8cd6820494905617da8ef8fae3972761399cb11c8f5d9feeda3b38d34408a3b1cf6e349eb8efd9346b9832a547e34c1123769483109130ba17bd8748fdfcb829fb37f676e50bca97852f276e2fc4abe9dbad73bf0abf29676a73e076e503caf92002014f8a07db53c925f6f52f7e63f0a5ccb9af82fa91f940f2be0802807ed225e216834524a05e9f870af49f262ce53c279991d665344f293224c7a2947ea90ef52412ce9f91c3d2632e21d4c267fd14a7909220e534463005e28101c9c2316fb16966521f8235e51030a30f08c2f6244aa35a7168c1ea85c953d14c0275401f54672061252c1685ee4672793c41e41e3d067f3eb8f396a2004db3a80195bdfd5a13ed40113841044884410bc49f6e39324e40070d8ae6f249d702b09f4be9f1e3d611e6bd3e8d8364e235f3c047c033013b77379b49e61278cba308cf9af4f8364da72247087e09c224fd24f2956f8df249eb81ac33e6de9f8f1f5863fc499b837272bc47aa17392a8550d2abdf3f864d59df888f26e4dd78c50bb1642f48595a2be15f485ae0213eb87cf0e21d09f7b3f1370386f5f0f4cbde53299ad595f7c4fae229dfc9c2e275c8bb07d224f493375b8dc926b80932e1f3c388749a3341a4c958950d3e6934eeaf73e997138ed4f232693578a30381163ee72787ba3d3e3d5bb52228c7a23333dfc98fd7ad590b9ff5b686f09cc1dbd845004f3a041130c0782f730682d8528dc7f47ce8fc3f47d1f3c7f8e26c724e6d045aeb822ec924f2b3f3fcf451d145e203efbc7fa3f3d1fc3fa3f47e7c7dc78998f24736c18baf5e0c5dc9933e567f3fe7d1a3b16273224bde5f97f4be4d2fc5fa5f565f3f705f26b47726f2808139a9820da41090ccad7e9cbf2e65046929426bce78cc1e9835b9de379306b821ebc463fdc7645ca37f51541e1c7837fbd1af119007edd58320c072273be20e644640104b44e85205040bbae5f)))))) (bKC 0x3cf479020b0e60d2e82c94151927e9279e37e0dfa49eb86861e7fc7be861d3c08dfbb8dcf2825e0974e32206e04345b8cc651237ef8c3a6f3fc0ee774e890b312201b42f18f24fa49c78df06fa49cb82a73c8fbe3947a9c4c9237d6c365d52a944c231924ca36793c8e46f9f9cf296496cb64eb10a312a219c2f4a38449fa49e7ef8df249eb81ac34e7e3c7d6193303be4dc1b93949692c9919812604c0d903a40ec09df3f864d59f9813726e9e048cf7f93649e92678de0de926b814cf0fbc711d4c9908deb434c54948dc49090d8e68e6f08defccf129f90b4b5389684949110be17e95d63927a498f1bc1bd24cb814cf07de388ea6264237ad0d1392909a0204490900cbc6f3f33c4b2169b8a17b9d5d151893f249ef7c37c493e81961a7ba99d161a2b14bb2586f8a590d09a8a80ab0ab33ef9fe1a0f3fab2b8d20ad779a1948e9488fe418a4a44b8227b09e474213d139280f626a2b2c6d787215e23512a267c80786dec27a7a89f8af73aeb1c93d24c98de9265c0a6783ef1c475313213c9484d010224848225e379f99e2590fc44b7c5b88bc91705f245d01bc381fdc05947118ff22920c06074a0be2f91de1c45c24a6c54450bdccf02c0682cbcbe2f0b8f5e2f4ba32f2cbd15e172119a45b116cd7f38c61b421e1b5ae5e2f85e0bb5e1792e8e5e5cbc5e608cf897875fef0cd86617d9f94a9603416387ce187f1cb23687cb44f200432599f1fea648248270b2c730f9c30fe39646d0f9689e40086491be79678ff1327e48209d90cebfe1f3861fc72c8da1f2d13c8010c92017f1fea648370aab72c1e07090e3450f3a10f86204c3b9d4e36108eaf2c2e863c93e9271fbc6f249cb8113c23fac614d47c4a4e36946f295252401008489224cf793e14b1256944c529ddc32e3a5c47fc1f09712e083d787a3fe46d45ca40f3c45a5e36e07c2e08c591667f08d787a962cfc4f6bd7487927a49a637a49ae0533c3ef1c47532644f252268081124246637bf33c1f17647e21d4f746910d2e9e8f22c3982c45927a499e37837a49ae0533c3ef1c47533637ad0d272520d3ed3b3637a37bb237bf33c4e7e23ad2d4fb22ad3ea449e9267ee37249ae024cb87cf0e21d266f7268349a492069f349a6cdf4df773b9f4cb89c7f19349a9f722b52e08119927e927ade77c6f924f5c0d61a7751e74b0ddc1a830e046898d0702e06dacb59353be7f0c99d3f2dfac691a916e8f16ac93fa49f5be77e37e493eb81d61d3bac79d561ddc1d41c3188d4bb18b199efcfe1c9891f939eb1a930c4921716c2f63927a49931bd24cb814cf07de388ea6772520d1f6968d178de7e6789623bf09292961142f1a45e8f22c39b489f8ffdfe4f98e239fe2e043cf85a3f344d43c963f6a0396a1e0882478e467c2d4b3e6e08851c94c0a017db917a459317d22cb803de383f702cc7233f929018f8c8c60bc5f46f1c4b79f849494b08c178d22f2040b6090a3bcc10a026390208d8583417bd0b0e63c7dc3cf0f723d0f3899e802347d280bcf3fa9e4370aa875d63927a49ad9dc6e4932e022cc83f78912e8b3b81400a278b944a33dc7cb3225f65678988d3f9d72f7a5ed66738ce4bd97048185e1f0fef1b91727c033ba4a90003e008033ce3e0c2f0f92d99f89d3b9c7b133b23a1d2ca68405e73f539bc83d37911a57))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩,⟨⟨⟨r44,r45⟩,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,⟨r51,r52⟩⟩⟩⟩⟩,⟨⟨⟨⟨r53,r54⟩,⟨r55,r56⟩⟩,⟨⟨r57,r58⟩,⟨r59,⟨r60,r61⟩⟩⟩⟩,⟨⟨⟨r62,r63⟩,⟨r64,r65⟩⟩,⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r71,r72⟩,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩,⟨⟨⟨r79,r80⟩,⟨r81,r82⟩⟩,⟨⟨r83,r84⟩,⟨r85,⟨r86,r87⟩⟩⟩⟩⟩,⟨⟨⟨⟨r88,r89⟩,⟨r90,r91⟩⟩,⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,r98⟩,⟨r99,r100⟩⟩,⟨⟨r101,r102⟩,⟨r103,⟨r104,r105⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r106,r107⟩,⟨r108,r109⟩⟩,⟨⟨r110,r111⟩,⟨r112,⟨r113,r114⟩⟩⟩⟩,⟨⟨⟨r115,r116⟩,⟨r117,r118⟩⟩,⟨⟨r119,r120⟩,⟨r121,⟨r122,r123⟩⟩⟩⟩⟩,⟨⟨⟨⟨r124,r125⟩,⟨r126,r127⟩⟩,⟨⟨r128,r129⟩,⟨r130,⟨r131,r132⟩⟩⟩⟩,⟨⟨⟨r133,r134⟩,⟨r135,r136⟩⟩,⟨⟨r137,r138⟩,⟨r139,⟨r140,r141⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS].getD i JAC) (fun i=>[(uBa),(s 5 7 19),(uPW),(uMO),(uZG),(uYi),(uXw),(uQA),(uEC),(uEN),(uA9),(uVD),(uAz),(uWm),(uUZ),(uF5),(uAF),((fun t=>jU (t%268435456) (t >>> 28))),(uC6),(uA2),(uG),(uXP),(uIT),(uNu),(uNZ),(uKp),(uUQ),(uJM),(uDY),(uLy),(uM1),(uLw),(uKL),(uCf),(uFw),(uEG),(uFO),(uAl),(uXY),(uHj),(uFT),(uMV),(uAi),(uF9),(uaf),(uF0),(uCk),(uU),(uUl),(uNO),(uYo),(uZd),(uB),(uBe),(uCy),(uMF),(uSI),(uGz),(uDP),(uKT),(uDw),(uJ1),(uHE),(uNy),(uFp),(uCp),(uaB),(uGF),(uVH),(uAO),(uAb),(uAY),(uEI),(uLz),(uJL),(uKW),(uPX),(uGf),(uGg),(uEk),(uPC),(uPM),(uNc),(uFl),(uCh),(uBf),(uEE),(uPN),(uYI),(uKX),(uAs)].getD i (uBa)) (uBa) 8 5 7
theorem uCnK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57:ℤ}
 (r0:bZBg x33 x11)
 (r1:bZAz x33 x11)
 (r2:bZIh x38 x33 x53)
 (r3:bZAg x38 x33 x53)
 (r4:bZF8 x39 x53 x33)
 (r5:bZCW x39 x11 x53 x33)
 (r6:bZGJ x44 x53 x11 x9)
 (r7:bZx x44 x53 x11 x9)
 (r8:bZBg x44 x27)
 (r9:bZH7 x46 x33)
 (r10:bZGF x46 x33 x9 x30)
 (r11:bZBa x46 x33 x9 x30)
 (r12:bZDH x47 x9 x46)
 (r13:bZDS x28 x34)
 (r14:bZDW x28 x34)
 (r15:bZDS x29 x35)
 (r16:bZDW x29 x35)
 (r17:bZx x36 x53 x11 x9)
 (r18:bZBg x36 x12)
 (r19:bZGw x30 x13)
 (r20:bZJd x30 x13)
 (r21:0≤x37)
 (r22:bZOO x37 x53 x11 x30)
 (r23:bZEE x37 x53 x11 x30)
 (r24:bZBg x37 x14)
 (r25:bZDj x9 x15)
 (r26:bZAf x9 x15)
 (r27:bZFC x3 x4 x16)
 (r28:0≤x6+x5+(-2)*x17)
 (r29:bZAf x6 x18)
 (r30:bZAf x7 x19)
 (r31:bZC3 x28 x56 x20)
 (r32:bZDj x29 x21)
 (r33:bZJd x29 x22)
 (r34:bZOE x29 x57 x23)
 (r35:0≤3+x51+x4+x57+4*x24)
 (r36:bZOU x40 x23 x57)
 (r37:bZOU x40 x24 x57)
 (r38:bZFA x41 x49)
 (r39:0≤3+(-1)*x49+x4+x57+4*x25)
 (r40:bZBg x9 x26)
 (r41:bZAz x9 x26)
 (r42:bZAt x42 x26)
 (r43:bZKC x42 x26 x11)
 (r44:0≤x43)
 (r45:bZLB x43 x9 x42)
 (r46:bZKD x43 x9 x42)
 (r47:bZAt x45 x43)
 (r48:bZC3 x45 x48 x56)
 (r49:bZGn x45 x43 x48 x56)
 (r50:0≤x9)
 (r51:0≤1+x30)
 (r52:bZE2 x9 x30 x48 x55)
 (r53:bZCB x9 x30 x48 x55)
 (r54:bZAy x53 x48 x28)
 (r55:bZBM x53 x48 x28)
 (r56:0≤x33)
 (r57:bZAz x33 x53)
 (r58:bZIQ x11 x31)
 (r59:bZIx x32 x38)
 (r60:0≤x55)
 (r61:bZDk x55)
 (r62:0≤x0)
 (r63:0≤1+(-1)*x0)
 (r64:0≤x57)
 (r65:bZCa x48 x10 x0)
 (r66:bZEv x48 x10 x0)
 (r67:bZBM x2 x10 x29)
 (r68:bZCJ x53 x33 x11 x9 x3)
 (r69:bZC3 x39 x9 x3)
 (r70:bZCr x48 x28 x9 x3 x27 x2)
 (r71:bZAt x50 x47)
 (r72:bZHR x50 x4)
 (r73:0≤x29)
 (r74:bZBf x55 x34)
 (r75:bZAt x55 x34)
 (r76:bZBf x0 x35)
 (r77:bZAt x0 x35)
 (r78:0≤3+x4+x31)
 (r79:bZCr x48 x28 x9 x3 x12 x2)
 (r80:bZEn x28 x33 x9 x2)
 (r81:0≤x56)
 (r82:bZA2 x28 x56)
 (r83:bZES x6 x31 x9 x3)
 (r84:bZDu x6 x31 x9 x3)
 (r85:bZCR x7 x48 x28 x32 x9 x3)
 (r86:bZBn x5 x48 x28 x4 x9 x3)
 (r87:bZB3 x5 x48 x28 x4 x9 x3)
 (r88:bZB9 x8 x48 x28 x56 x9 x3)
 (r89:bZFU x8 x48 x28 x56 x9 x3)
 (r90:bZBs x7 x6)
 (r91:bZA2 x6 x7)
 (r92:bZAE x5 x8 x7)
 (r93:0≤x1+x10)
 (r94:0≤1+(-1)*x28+x3+x14+x1)
 (r95:bZHW x3 x4 x16)
 (r96:0≤(-1)*x6+(-1)*x5+2*x17)
 (r97:bZNz x28 x56 x8 x6 x18 x54)
 (r98:bZNz x28 x56 x8 x6 x19 x54)
 (r99:bZE8 x20 x54)
 (r100:0≤74+21*x31+(-4)*x32+(-24)*x51+11*x10+8*x15+8*x56+3*x1+(-2)*x3+4*x54)
 (r101:0≤265+74*x31+(-8)*x32+(-92)*x51+38*x10+6*x48+48*x15+50*x56+(-3)*x3+25*x54)
 (r102:0≤87+25*x31+(-5)*x32+(-28)*x51+12*x10+12*x15+8*x56+4*x1+(-2)*x3+4*x54)
 (r103:0≤131+38*x31+(-6)*x32+(-44)*x51+22*x10+(-4)*x48+20*x15+8*x56+6*x1+(-1)*x3+4*x54)
 (r104:bZD5 x28 x57 x1 x10 x29 x56)
 (r105:bZD5 x29 x56 x1 x10 x28 x57)
 (r106:bZAz x29 x21)
 (r107:bZPh x22 x52)
 (r108:bZKR x48 x10 x57 x29)
 (r109:bZNp x48 x10 x57 x9 x30 x56 x1)
 (r110:bZBf x52 x40)
 (r111:bZAt x51 x41)
 (r112:bZFV x49 x57 x3 x29 x4)
 (r113:bZOU x52 x25 x57)
 (r114:bZH2 x33 x10 x29 x56 x9 x45)
 (r115:0≤-5+(-1)*x31+2*x51+(-1)*x48+(-2)*x15+(-2)*x56+(-1)*x54+(-1)*x52)
 (r116:bZV x15)
 (r117:bZV x22)
 (r118:bZB4 x12)
 (r119:bZBP x30 x13)
 (r120:bZD2 x26 x43)
 (r121:bZBP x37 x14)
 (r122:(0≤-4+x12+x9+(-1)*x26+(-1)*x48+(-2)*x28+2*x11+(-1)*x31+(-1)*x4+x5+(-1)*x17∨0≤3+(-1)*x12+(-1)*x9+x26+x48+2*x28+(-2)*x11+x31+x4+(-1)*x5+x17))
 (r123:(0≤-2+x39+(-1)*x53+(-1)*x5+x17+(-1)*x18+x48+2*x28+(-1)*x9+(-2)*x3∨0≤1+(-1)*x39+x53+x5+(-1)*x17+x18+(-1)*x48+(-2)*x28+x9+2*x3))
 (r124:bZMJ x9 x15 x26)
 (r125:(0≤1+x15+(-1)*x28+(-1)*x29+(-1)*x4+x20+2*x22+(-1)*x51+x56+x57∨0≤-2+(-1)*x15+x28+x29+x4+(-1)*x20+(-2)*x22+x51+(-1)*x56+(-1)*x57))
 (r126:bZD9 x9 x15 x26)
 (r127:(0≤x9+(-1)*x48+x3+(-1)*x4+x20+2*x22+(-1)*x51+x15+(-1)*x29+x57∨0≤-1+(-1)*x9+x48+(-1)*x3+x4+(-1)*x20+(-2)*x22+x51+(-1)*x15+x29+(-1)*x57))
 (r128:(0≤1+(-1)*x30+x13+(-1)*x9+x48+x55+(-1)*x28+x0+(-2)*x4+x7+x3+2*x20+4*x22+(-2)*x51+2*x15+x56+(-2)*x29+x26+x57∨0≤-2+x30+(-1)*x13+x9+(-1)*x48+(-1)*x55+x28+(-1)*x0+2*x4+(-1)*x7+(-1)*x3+(-2)*x20+(-4)*x22+2*x51+(-2)*x15+(-1)*x56+2*x29+(-1)*x26+(-1)*x57))
 (r129:bZHP x29 x22 x21)
 (r130:bZNU x29 x57 x23 x22)
 (r131:(0≤1+(-1)*x11+x17+(-1)*x9+(-1)*x4+x3+x20+2*x22+(-1)*x51+x15+(-1)*x29+x57+x26∨0≤-2+x11+(-1)*x17+x9+x4+(-1)*x3+(-1)*x20+(-2)*x22+x51+(-1)*x15+x29+(-1)*x57+(-1)*x26))
 (r132:bZNU x29 x57 x25 x22)
 (r133:bZNU x29 x57 x24 x22)
 (r134:(0≤x28+(-1)*x56+(-1)*x20+(-1)*x29+x21+x57+(-1)*x9+(-1)*x16+x22+x26∨0≤-1+(-1)*x28+x56+x20+x29+(-1)*x21+(-1)*x57+x9+x16+(-1)*x22+(-1)*x26))
 (r135:(0≤-4+(-1)*x33+(-1)*x11+(-1)*x44+(-1)*x9+x27+(-1)*x5+x17+x48+3*x28+(-1)*x4+(-1)*x31+(-1)*x3+(-1)*x7+x10+2*x57∨0≤3+x33+x11+x44+x9+(-1)*x27+x5+(-1)*x17+(-1)*x48+(-3)*x28+x4+x31+x3+x7+(-1)*x10+(-2)*x57))
 (r136:(0≤-1+3*x3+2*x16+x17+(-1)*x56+(-1)*x53+x9+(-1)*x25+x33+(-1)*x29+(-1)*x10+x43+(-1)*x23+(-1)*x22∨0≤(-3)*x3+(-2)*x16+(-1)*x17+x56+x53+(-1)*x9+x25+(-1)*x33+x29+x10+(-1)*x43+x23+x22))
 (r137:bZa x21)
 (r138:(0≤-3+(-1)*x11+2*x23+2*x57+(-1)*x26+(-1)*x48+(-3)*x3+(-1)*x4+x56+(-1)*x7+(-2)*x16+(-1)*x17+x20+x22+(-1)*x52+2*x25+(-1)*x51+x15∨0≤2+x11+(-2)*x23+(-2)*x57+x26+x48+3*x3+x4+(-1)*x56+x7+2*x16+x17+(-1)*x20+(-1)*x22+x52+(-2)*x25+x51+(-1)*x15))
 (r139:(0≤-3+(-1)*x11+x9+2*x15+x3+(-1)*x4+2*x16+x6+(-1)*x5+x17+(-1)*x40+2*x23+2*x57+x24+(-1)*x53+(-1)*x31+x56+x20+2*x22+(-1)*x52+2*x25+(-1)*x51+x29∨0≤2+x11+(-1)*x9+(-2)*x15+(-1)*x3+x4+(-2)*x16+(-1)*x6+x5+(-1)*x17+x40+(-2)*x23+(-2)*x57+(-1)*x24+x53+x31+(-1)*x56+(-1)*x20+(-2)*x22+x52+(-2)*x25+x51+(-1)*x29))
 (r140:(0≤-6+(-1)*x33+(-1)*x11+(-1)*x37+x9+x15+x6+(-1)*x5+2*x17+2*x57+(-2)*x23+(-1)*x48+2*x28+2*x3+(-1)*x4+(-1)*x31+(-1)*x56+(-1)*x7+(-2)*x16+(-1)*x52+2*x25+(-1)*x24+x43∨0≤5+x33+x11+x37+(-1)*x9+(-1)*x15+(-1)*x6+x5+(-2)*x17+(-2)*x57+2*x23+x48+(-2)*x28+(-2)*x3+x4+x31+x56+x7+2*x16+x52+(-2)*x25+x24+(-1)*x43))
 (r141:(0≤-4+(-1)*x9+x15+(-2)*x56+(-2)*x20+2*x57+(-1)*x48+(-1)*x3+(-1)*x4+(-1)*x6+(-6)*x16+2*x22+(-1)*x52+x51+x43+(-1)*x23∨0≤3+x9+(-1)*x15+2*x56+2*x20+(-2)*x57+x48+x3+x4+x6+6*x16+(-2)*x22+x52+(-1)*x51+(-1)*x43+x23))
 (r142:(0≤x9+(-1)*x15+(-1)*x5+x17+x28+x56+x24+x57+(-1)*x26+x48+(-1)*x51+(-1)*x22∨0≤-1+(-1)*x9+x15+x5+(-1)*x17+(-1)*x28+(-1)*x56+(-1)*x24+(-1)*x57+x26+(-1)*x48+x51+x22))
 (r143:(0≤-4+x9+(-2)*x15+(-3)*x3+2*x16+(-1)*x40+3*x23+x57+x24+(-1)*x43+x48+(-1)*x10+(-1)*x6+x20+x56+(-1)*x22∨0≤3+(-1)*x9+2*x15+3*x3+(-2)*x16+x40+(-3)*x23+(-1)*x57+(-1)*x24+x43+(-1)*x48+x10+x6+(-1)*x20+(-1)*x56+x22))
 (r144:(0≤-3+x33+x11+x17+x24+x57+(-2)*x26+2*x9+x55+(-1)*x53+(-2)*x29+x3+(-1)*x31+(-1)*x7+(-2)*x16+(-1)*x20+(-1)*x52+x51+(-2)*x15+(-1)*x56∨0≤2+(-1)*x33+(-1)*x11+(-1)*x17+(-1)*x24+(-1)*x57+2*x26+(-2)*x9+(-1)*x55+x53+2*x29+(-1)*x3+x31+x7+2*x16+x20+x52+(-1)*x51+2*x15+x56))
 (r145:bZNV x26 x48)
 : False := by
 exact Gap74.uci (eb6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57)
  (efBW (l (q (a jVFe jVAD))) (l (q (a jV4 jVAH))) (l (q (a (a jVAM jVDR) jVBG))) (l (o jVKo (q (a (a jVAd jVC0) jVB6)))) (l (q (a (a jVAm jVBG) jV4))) (l (o (q (a jVAQ jVJ)) (q (a (a jVAQ jVB6) jV0)))) (l (q (a (a (a jVBM jVB6) jVG) (v 9)))) (l (o jVJI (q (a (a (a jVBT jVBG) jVJ) jVC)))) (l (q (a jVUW jVB3))) (l (q (a (a jVAa jVBV) jVGn))) (l (q (a (a (a (a jVAc jVBV) jVDR) jVC) jVa))) (l (o (q (a (a (k 3) jVBj) jVKG)) (q (a (a (a (a (k 2) jVBj) jVC0) (v 9)) jVy)))) (l (o (q (a (a (k 3) jVBg) (v 9))) (q (a jVBg jVBV)))) (l jVY9) jVif (l jVay) (l jVUY) (l (o jVHx (q (a (a (a jVAU jVBG) jVJ) jVC)))) (l (q (a jVJb jVAP))) (l (q (a jVa jVCr))) (l (q (a jVVb jVDU))) jVEK (l (q (a (a (a jVJR jVB6) jVG) jVa))) (l (o jVFW (q (a (a (a jVNM jVBG) jVJ) jVy)))) jVdV jVVP jVVQ (l (q (a jVDc jVPa))) (l (q jVbp)) jVbn (l (q (a jVD5 jVAt))) (l (q (a (a jVFd jVBz) jVBO))) (l (q (a jVd jVA6))) (l jVkW) (l (q (a (a jVdg jVC9) jVGI))) (l (q (a (a (a (a (k 3) jVBW) (v 4)) jVC9) jVFY))) (l (q (a (a jVAZ jVEL) jVOD))) (l (q (a (a jVAZ jVGF) jVOD))) (l (o jVMI (q (a jVBH jVDC)))) (l (q (a (a (a (a (k 3) jVDC) (v 4)) jVC9) jVIk))) (l (q (a jVGO jVBp))) (l (q (a jVC jVBl))) (l (q (a jVAp jVV))) (l (o (q (a jVAY jVs)) (q (a (a jV2 jVAY) jVJ)))) jVK7 (l (q (a (a jVQR jVC) jVAp))) (l (o (q jVBQ) (q (a (a (a jV2 jVBQ) (v 9)) jVAY)))) (l (q (a jVBK jVA3))) (l (q (a (a (a (k 1) jVBK) jVAw) jVHb))) (l (o (q (a jVA5 jVBQ)) (q (a (a jVcR jVBL) jVJd)))) jVDD (l (q jVGS)) (l (q (a (a (a (v 9) jVa) jVHA) jVBx))) (l (q (a (a (a jVC jVy) jVHa) jVBa))) (l (q (a (a jVBG jVBL) jVBn))) (l (q (a (a jVB6 jVAw) jVBd))) jVCZ (l (q (a jV4 jVFL))) (l (q (a jVMM jVt))) (l (q (a jVXf jVAM))) jVRF (l (q (a (k 1) jVBx))) jVA9 jVBh (l (q jVC9)) (l jVwX) (l jVwY) (l (q (a jVJj jVBu))) (l (o (q (a (a jVBG jV4) jVJ)) (q (a (a (a (a jV2 jVBG) jV4) jVC) jVAV)))) (l (q (a (a jVRh (v 9)) jVAr))) (l (q (a (a jV3t jVX) (v 2)))) (l (q (a jVCC jVBZ))) (l (q (a jVa4 jVBk))) jVCz (l (q (a jVBa jVAR))) (l (q (a jVBx jVAC))) jVa5 jVa6 (l (q (a jVNS jVt))) (l (q (a (a jV3t jVI) (v 2)))) (l (o jVC5 (q (a (a jV4 (v 9)) jV7)))) jVUc (l (o jVC5 (q jVCx))) (l (q jV3n)) (l (q jV3o)) (l (q (a (a (a (a (a jVAk jVBL) jVBn) jV3) jV6) jVBA))) (l (q (a (a (a (a (a (v 5) jVBL) jVBn) jVY) (v 9)) jVAr))) (l (q (a (a (a (a (a jVE jVAw) jVBd) (v 4)) jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVBL) jVz) jVCx) (v 9)) (v 3)))) (l (q (a (a (a (a (a jVA jVAw) jVu) jVBz) jVC) jVP))) jVI3 jVHf jVI5 jVGp (l (q (a (a (a jVFd (v 3)) jVK) (v 1)))) (l (q (a jVD9 jVJ3))) (l (q (a (a jVQ jVE) jVAz))) (l (q (a (a jV3u jVAq) jVC8))) (l (q (a (a jV3u jVAs) jVC8))) (l (q (a jVA7 jVC8))) (l (q (a (a (a (a (a (a (a (a (a (k 74) (m 21 jVt)) jVHy) (m (-24) jVBW)) jVFN) jVFx) (m 8 jVBz)) jVBF) jVAV) jVWV))) (l (q (a (a (a (a (a (a (a (a (a (k 265) (m 74 jVt)) jVa8) (m (-92) jVBW)) (m 38 jVB)) (m 6 jVAw)) (m 48 jVM)) (m 50 jVBz)) jVCo) (m 25 jVC8)))) (l (q (a (a (a (a (a (a (a (a (a (k 87) (m 25 jVt)) (m (-5) jV3)) (m (-28) jVBW)) (m 12 jVB)) (m 12 jVM)) (m 8 jVBz)) jVBY) jVAV) jVWV))) (l (q (a (a (a (a (a (a (a (a (a (a (k 131) (m 38 jVt)) jVe9) (m (-44) jVBW)) (m 22 jVB)) jVLo) (m 20 jVM)) (m 8 jVBz)) jVDz) jVP) jVWV))) (l (o (q (a (a (a jVBd jVPk) jVe) jVB)) (q (a (a (a jVu jVC9) jVw) jVCx)))) (l (o (q (a (a (a jVBu jVHb) jVe) jVB)) (q (a (a (a jVd jVBz) jVz) jVEB)))) (l (q (a jVw jVBX))) (l (q (a jVEb jVBw))) (l (o (q (a (a (a jV2 jVAw) jVAA) (m (-4) jVC9))) (q (a (a jVAw jVAA) jVJe)))) (l (o (q (a (a (a (a (a (m 3 jVAw) jVAA) (m (-4) jVC9)) jVC) jVy) jVWy)) (q (a (a jVAw jVBs) jVWy)))) (l (q (a jVBw jVA1))) (l (q (a jVB4 jVAb))) (l (o (q (a (a jVCB jVEB) jVP)) (q (a (a jVCB jVw) jVY)))) (l (q (a (a jVBw jVH0) jVOD))) (l (o jVDd (q (a (a (a (a (a jVAG jVIF) jVHb) (v 9)) jV4) jVBK)))) (l (q (a (a (a (a (a (a (a jVBU jV1) jVSB) jVBL) jVAe) jVJd) jVE0) jVC7))) jVEY (l jVTr) jVHi jVir (l (o (q (a jVHC jVBQ)) (q (a jVs jVA3)))) (l (o (q (a jVNM jVK)) (q (a jVAB jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVBE jVI) (v 9)) jVs) jVBL) jVBn) jVAH) jV1) jVY) (v 5)) jVg)) (q (a (a (a (a (a (a (a (a (a (a (k 3) jVN) jVC) jVV) jVAw) jVBd) jVAD) jVt) (v 4)) jVE) jVT)))) (l (o (q (a (a (a (a (a (a (a (a (a jVAc jVAQ) jVB6) jVE) jVT) jVn) jVAw) jVBd) jVC) jVAV)) (q (a (a (a (a (a (a (a (a jVRh jVBG) (v 5)) jVg) jVZ) jVBL) jVBn) (v 9)) jVAr)))) (l (o (q (a (a jVDq jVM) jVV)) (q (a (a (v 9) jVo) jVs)))) (l (o (q (a (a (a (a (a (a (a (a jVOu jVz) jVw) jVY) jVS) jVBI) jVB4) jVBz) jVC9)) (q (a (a (a (a (a (a (a (a jVQ1 jVu) jVd) (v 4)) jVl) jVA4) jVBW) jVCx) jVEB)))) (l (o (q (a (a jVER jVo) jVs)) (q (a (a jVC jVM) jVV)))) (l (o (q (a (a (a (a (a (a (a (a (a (v 9) jVBL) (v 3)) jVY) jVS) jVBI) jVB4) jVM) jVw) jVC9)) (q (a (a (a (a (a (a (a (a (a jVDq jVAw) jVP) (v 4)) jVl) jVA4) jVBW) jVo) jVd) jVEB)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVPU jVL) jVC) jVAw) jVBa) jVz) (v 0)) jVAl) (v 7)) (v 3)) jVBO) jVEn) jVRH) jVAX) jVBz) jVCI) jVV) jVC9)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVb0 jVk) (v 9)) jVBL) jVBx) jVu) jVj) jVAu) jVF) jVP) jVA7) jVEb) jVSB) jVAe) jVCx) jVBu) jVs) jVEB)))) (l (o jV3q jV3r)) (l (o (q (a (a (a jVR9 jVEB) jVGM) jVb)) (q (a (a (a jVWP jVC9) jVIo) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVHs jVT) jVC) jVY) (v 3)) jVS) jVBI) jVB4) jVM) jVw) jVC9) jVV)) (q (a (a (a (a (a (a (a (a (a (a (a jVLa jVg) (v 9)) (v 4)) jVP) jVl) jVA4) jVBW) jVo) jVd) jVEB) jVs)))) (l (o (q (a (a (a jVR9 jVEB) jVMT) jVb)) (q (a (a (a jVWP jVC9) jVNU) jVO)))) (l (o (q (a (a (a jVR9 jVEB) jVLR) jVb)) (q (a (a (a jVWP jVC9) jVKR) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a jVu jVCx) jVl) jVw) jVW) jVC9) jVC) jVr) jVO) jVV)) (q (a (a (a (a (a (a (a (a (a jVHL jVBz) jVS) jVd) jVx) jVEB) (v 9)) jVc) jVb) jVs)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBE jV4) jVJ) jVBT) jVC) jVX) jVE) jVT) jVAw) jVWh) jVY) jV1) jVP) jVF) jVB) jVPk)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jV0) jVG) jVBM) (v 9)) jVm) (v 5)) jVg) jVBL) jVJi) (v 4)) jVt) (v 3)) (v 7)) jVD) jVOD)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVCi) jVAj) jVT) jVCx) jVB6) (v 9)) jV9) jV0) jVw) jVD) jVA3) jVR) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVCo jVAn) jVg) jVBz) jVBG) jVC) jVv) jV4) jVd) jVB) jVBQ) jVU) jVO)))) jVIc (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVSb jVBD) jVPk) jVs) jVBL) jVCo) jVY) jVBz) jVF) jVAn) jVg) jVS) jVO) jVC7) jVCG) jVB4) jVM)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVSc jVA2) jVOD) jVV) jVAw) jVCi) (v 4)) jVCx) (v 7)) jVAj) jVT) jVl) jVb) jVBw) jVB8) jVBW) jVo)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVSb (v 9)) jVAX) (v 3)) jVY) jVAj) (v 6)) jVE) jVT) jVA1) jVBD) jVPk) jVf) jVB6) jV1) jVBz) jVS) jVBI) jVC7) jVCG) jVB4) jVd)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVSc jVC) jVAe) jVP) (v 4)) jVAn) jVQ) (v 5)) jVg) jVAZ) jVA2) jVOD) jVp) jVBG) jVt) jVCx) jVl) jVA4) jVBw) jVB8) jVBW) jVw)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBm jV4) jVJ) jVAS) (v 9)) jVM) (v 6)) jVE) jVAz) jVPk) jVA2) jVBL) jVBd) jVAr) jVY) jV1) jVCx) jVF) jVAn) jVC7) jVCG) jVp) jVA3)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 5) jV0) jVG) jVAB) jVC) jVo) jVQ) (v 5)) jVAo) jVOD) jVBD) jVAw) jVBn) jVAV) (v 4)) jVt) jVBz) (v 7)) jVAj) jVBw) jVB8) jVf) jVBQ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBE jVC) jVM) jVJd) jVA7) jVPk) jVBL) jVP) jVY) jVQ) (m (-6) jVc)) jVBI) jVC7) jVBW) jVA3) jVR)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) (v 9)) jVo) jVHb) jVBO) jVOD) jVAw) (v 3)) (v 4)) (v 6)) jVTV) jVA4) jVBw) jVB4) jVBQ) jVU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (v 9) jVo) jVE) jVT) jVu) jVBz) jVf) jVC9) jVs) jVAw) jVB4) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a jVDq jVM) (v 5)) jVg) jVz) jVCx) jVp) jVEB) jVV) jVBL) jVBW) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVBE (v 9)) jVAe) jVCo) jVAj) jVA1) jVIo) jVC9) jVf) jVBQ) jVAw) jVD) jVQ) jVS) jVBz) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVC) jVAX) jVCi) jVAn) jVAZ) jVGM) jVEB) jVp) jVA3) jVBL) jVB) (v 6)) jVl) jVCx) jVO)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVWx jVG) jVT) jVf) jVC9) jVBp) jV6) jVBa) jVB6) jVCI) (v 3)) jV1) jVF) jVAn) jVl) jVC7) jVBW) jVAe) jVCx)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jV4) jVJ) jVg) jVp) jVEB) jVBl) jVAF) jVBx) jVBG) jVBu) jVP) jVt) (v 7)) jVAj) jVS) jVBw) jVB4) jVAX) jVBz)))) (l (o (q (a jVNB jVBL)) (q (a jVH7 jVAw)))))
  (d 91 (d 16 (bKD 0x79a0d834908dd1002467743a898e05c28030161f078c8f07a032d3479eb500408147e8e673f6775d80884f0c09f5a7f0dcf47e1fc63cff9b70e1d38f33e0c93ae0007baf427c48b33f6fc98a7f1e00178864b8fe1b9e8fc3f8c79ff36e5d38f33e0c93ae0007baf427c48b33f6fc98a7f1e00178842b9fc3e078be0f8de9794e17946499440129e45fd0f67c626039514906c478871680434846e8802043bf0f9d1f0f8fe3f4913a1a6287925e270d0fa2802f3e6e92667e186a3f990f88078643df38f9d0000c87beb40b99ac2fe6ed72bf8f2fc9564caf4dc656e30f654fb2a59501eaff9cdcd617f6ff58719f8cc3bb8f1670e31e87c9038e25e00f60f060b9e5c0f1c3d0f9f0a9ccea1308b8bd0f37d83c18664bbb9c89e378502d834908dd10024670d0708740301dd44c703a030a00b0f81e188f03cf3e8fe2ca004a743b0f6dc78e1008448562fa207f0dcf47e1fc63cff9f73e67c19275c81270ebd0977224599fb7e4c53f8f204bc4115cfc36747c3f11c7fa3f04f1720a61ae80bb208333e6f89827e1e4127243913f06380411cf81e188f03cf3e8fe2ca004a7428059edb8f1c230290fc08c879321af987cccc8741633505fb5ac57e65f12a8cd51c6aee30f99328fd942ca0220dff9b4d417e6403aee30fabb8bc1bbc6339cf47e9f850c40805b3b495d9083e1785263a170ea702d2f172a5c5e02a22745c86186987935720ac35ae6e9dae034dc3109cbc5ca971780a889d172196987935720ac35ae6e9dae034dc3007c48575380c8785570c877cc7cd328190ecaa0599a85f89e547cc5ad4cc7cc97c954994c9eb8af5cd7f31b9a85f87aac9fe635c4ca6dc6305c48502e81011c0428d22556c32a163050a25c895a10880f0243e0180e41) (bKD 0x361d0ea0d1303843a0180ea0700602c269e4d4134ef98f9a3e0269ae0732107f364b27f1e3f0195210f93e7c07c1ff33145140333e332b067f3372107f1f0e5fa127c07c5e3598ee43109a793504d33e67e63e6aec09a6b81cc841fcd92c9fc78fc06548519f01f0bc514502c0fac0ac0fcd5fccdc841fc7c397e849f01f178d6639584d3e12be134e2427e71f3a09c134eb81e64307f9b25c9fe3c7f019af3e41f25e295148340f9a04d02908f484962e11a6c687e7372183fc79f6bf4327c83e53d8a4354488c8923cf859849e1f231fd2d38b800fca93343d2911e6f130bf200bc312fc4d3c3dc09a61223f30f9939009a740e32103fb12c4fe63f00c94842c23f3e01f0cb0e6285145ffcda4207f39697f4227c03e17c672df9ef09fb839ed176e0bb7673dd05c76505fd8e315fccbf0134b65033da9b05d8176367c6972a5c1aa433c9aa16a99cbb7db282fefe4e595d99c35468787923e5970c0b096585db05db83c09655c227a023e6c44363e3d1e5007a003ccc7a6aa05db6aa2404c3ca40640cc5db6fa023efc5e1ec35248706e23f06380411df1c19f364f6a45a863c18a4bfc8edbf041466a3c2823dc04c5c2d0fcf139cfca8988987fe45c0e63242e27130ab09301731323f2553191f898fa5d25c4c4404408a87131b8c90b9fc64dc2d24a6c6623cfcf139cfca8988987fe45c0e63242e271301709301731323f2553191f898fa5d25c4c4404408a87131b8c90b9fc64dc2d24a6c6623cfcf139cfca8988987fe45c0e40a0fe156271312b21731323f2553191f898fa5d25c4c4404408a87131b0283f8559fc64dc2d24a706923c8930fcf139c3f3889c22784bc3f32e1c851fc0ab97257495c7bf354851f4bf4644e6d104422a19139b0a3f81577e14dc5c2bc88d02bc4a20cbca00594e25)) (d 38 (d 116 JAC (d 117 JAF (uKp 0x7c26333de3fd1fa7c2c00242208673f6a2ff1))) (d 117 JAF (d 116 JAC (d 12 (bKD 0x6d3817049fc130c127d6fc37e261124fd038e1d58607300599cc47e5fdf81480a4af927ca11c08e08f43efdb0e85e37948ce18935343211e24fc6c8127adf0df14d124fa06386b360e607e4e60e623e5fdf01a01a59929942302304743efb61a2d1bc68ce2c9fe0631f0dc319570ae25071a032a6a6457a974fa40ae290818a20341050f5da9a2f5b833110f731f0dc319570ae25071a032a6a6457a974fa40ae290818a00401050f5da9a2f5b833110f7702e049fc18fc127d0dfc0dfce1124fd0e230fdcc059f317e5f1bf8a41495a80c3cb548e11c023ef08022f8dff0c3e5e919c5f3bd2785d849db8dca44935c0379009b60f4d06c8ebf703018d92ed9008088f499ee6ef20209b8ccc4d39c0c93f0416093d6f86f8980927d031c31fbaa9d27c680d1c8d10d0ad81284e19819f7db0d1116e346271be49fc105c127d6fc37e261124fd038e1c7eeb53aa7c6a068f23521a8a7013813933099f7ed87444adc6a62a1ae0f) (d 3 (bKD 0x1c0166c0703443a0180eb893f831f824fadf86fcc93f40e3876df802cf7e2e53c3a82c77e3f4b925c94a24a025025441620b33efdb0e8705855c9ea5318d1f24f863c24f6f1bc79275c08fc24f78d6868de5a8fde5c49de7d2a4a929200804244912cf7a3c2ec488e9d28f161173d7e317cf5d267c4cfc4b8f5cb80eb0f36c99c3c7ca218756e5f133099a74a0c228794941f359a67dfc3dfa51d4cc5485702f088f0c5121c1c08f37784ae0dda29e0a7ae00ddd087b115b6f115ad73ec7e53c5214b1c74718e3a89c3c0165f29fbb115b0f48523f9425217d0f0d368a02f0750e0a02d11eb823d72cf04a02d841103a233ce18da4ed13b62c6cd3d818d2b91eb88f411e97c31786611eb84fcbe47af8679c31b47c7a08f43f11eb023d683d66a788a23d41d8fc291f0763d189f0627cc222763e85e2423c39ec978b9e6bf81ce716aa2c1cb8626189988b73d58108f3d5b0b4748b00ce67313f8847873d0e8b06261d30124c2d1c0b4741ca35464911e58af8416f058ae893bc12779634258af42388c6b856ec71c55b9a3f02b6631af58d01277893a127551e00c6b94788e7c4755d31a6f24efc31ae15ba0ef5f634127424e9ff6b0ed641eb34444b91f62bc20b7058ad1277049dd962ba1188c6b0adb1c62ad9a3e05690c6b3f24ee24e09396ab2aad1cf11d570e49df0c6b0ada0ee5f18d624e09387fda876a41ca353c4111e49f059c1275bc379927a04f0aeb1c26d53e94378a524a2680d03543ef23e1212b74a622a0e13) (d 112 (uFO 0x93e095824eb786f324f408bb14ab34529a63767f4a1bc5280e12c2b46208e11c67decec529185b963) (d 109 (d 92 (d 7 (uAl 0x24fc151824f5be1be2ba249f40c70db7c18cb7c37c4c4cac7f2e44644645de82844448c4d44285a0cfbed8683c8f110113113) (jU 11801248 0x93f0bac24fb7c6f95d249e5c0ce18def8635be37c9887958fcba234468bbe0a2224689a90a2d067be378626188e220443c44841)) (d 114 (uXY 0x49f863e12790277c6f930249e5c0ce18def8050fdf2e45fbe3e3430c8d2522468291802a2fdf1bc36f520f) (d 108 (d 16 (d 118 (bKD 0x44625a3c1f8fa883f3d1c9d3ca3396178bc67a3eb86b826b915932fbef4c89e55724ae5d7ac997cd86dc8a4890cfc0a0cdd8f8dc3f36694598f23eb0a3eab43ccdd5654b1743d784a8c0f30244d95c7974711c9959f1026ea1e0e425442c91e5cf577cc15431fec866b3024f4a1d192045149ede72fec78710c1978211fc6305f0ff30746339ee1f434079c27c9001f47efad023024a1d3013a79f7421c347e1d05d0740983e4709f57f04f2c10471ed5fa708dac7b15a7cea05047f6a44d4b8c803de1378420f30ea54d13239048281431a0125fdf87ce093e1f88e7f9ba5aa4127a27bf4482601249567dbeefb303c365dd105660f83c64783de3fdb4c53cb4382a820fcb05984fd99d040f674710d56f782905c1a7a3ea203fd7f5727f6e57e7cbc2fc5f8f3f47f530f46309e7949654878f88f1a7dfa6593ec86ae697ebc997df1919f1a72cb922face5c81395b087fb7fcf5c5f15c5fe3f0678fc1fe1fea747fd947216680944f304c354fb7fca115243267add0327fb7cbf24b87cc310cfc34fa05910831a261c48f81355a3f5c78af3c0f8ebc0f9f9fcae23254113ee9b3b956099753b262c5970e6c9e549b221abe8453624fc1f7824f06e3be1be506049f40c70db7c014f7c5c8d4d0e83ecd0148e208d08dd0dd77db0d4cc4d04d0a98298c93d3d485b446b55de80a7c3e9f85c81440fc3d1105e17654600209c27088947cb04b6454168e264f898a1471a729e04f3c494c1846a844b23dcad814121110edca81794cd8600082709c1184764c0936225291e24f84c2844a9c93604f3e0931054f2ede4edeb050e050b0b42472e2c89102bfb91c5171c907ebc54b05bf130501a991048f6ac56a94e38f34ca613d0133f4f3f173c0a26af0133fe69aec8350a6fe2a90d9474bf078c8f07bc7fb698a79687055082f9fb1f8029eaf0408821827e8483c2c48e0e811fda911423093c123c1d0e7d53426f0841026a703423ce992a49) (d 121 (uB 0x5810495) (d 119 (uBe 0x24367c93) (d 133 (d 129 JAN (uU 0x81a4180ee2cb098460)) (d 68 (d 49 JAI (uCy 0xf879809e1f033f9bc9e51fad3a3f414b8422b3dbddecd21)) (d 43 (d 123 JAR (d 5 (jU 7475746 0x72761fc3b3d1f87f28f3f64c18fb467ca8fb363d3b8b45f1151f2489333f6ec9827756e5499) (d 131 (bKD 0x3c0b9eaef396c863fd945901279c123a3aa22408a8f6f397f5ba20e219b7f1484442091ade8793e279cafb9b662784dede378360286e464dcdad13b24709a979b62691ad36d38f26384ce20a365c5f79363eac4f3ad3d691c5590a392a41cc8f5f4e9e3c9d3df95b1e7074962faf47b226b6b0b4c3bf0d2708f8aaa981611a1081809d79f38ded4d42d7619907292a317c8f2fa9e4a78ffd394f1ed1ca64ba765791d30f2e9489cd2501151d412323e4d07c44942153804491138e46ed2cf2e8d1a39e47d286990a392a21c48fbfc4f9f85cad72fbb1f9da2fc2fcecba47d8dea26a1ad0d541ebee0a4ee98fbcba20d683ce241a41936bcf97e76af57a35cbc97f5da25909312a61d48f1e1fc2f565ed98f2d2fb6548ec6d44c8d20a8bdb0a46a6d17ca484e0295132f36bed91da479ea48d907212a21608f1e4c6bd9a588f4f2920c3ef1e3964d6b47bd48f4e213167ad50997af6e20ead15dabd05012a01308f3a0f) (d 137 (uB 0x479b290) (d 126 JAM (d 13 (uSI 0x20f1091c1d023fb52238c24f048f021a1cfa833c9e3) (d 104 (bKD 0x17189e05c8e409f4a4711232aeac0bd3c8205ac359205021f915991cb18153bc1d1c80862182bb5d2b05f396f0625c3f0c7a401d4749bc08e88e8a0b640a0c20d1adacfd62b15a5c6e25158951cba02811ce9e5cdc34128a15d074e114112c90ce4fb8ac420a689c6923e2910137d23f4ce28aeb0c4a3e308e19f684b02383b7876f08e3260ba4c29da490611c184555e1a19f3124184a69e60586138e9847cc390af8984a7841c48bc917c76f28e84fe7ec29ff330b41aab2608f8b3e2091e8434a3125f8c97e692ff787f808e64e67b0a6e2e679a132c316838db8636e6ed28bf47c1b18616306e924a4c88a6e346685df26bb67258d8b9588e693aaa9451402110b309669feb4054fb93168525f9c97e38768e36ece599b71e0e59953ee9e693af80c2220e34546591fd31479c7c9964bf1477698e736147147768eeba61d3359736fe28e88ef28e314727ecd4819299b03293dea19b170806c2b23891a923105620054d79ebc53dcf4c9f030119add3f52147f216935564e11ea48c4804ebebb471efeb265d40e701cad661acc8b20644113080c81ea148abbb27e368e71d8c55077e79acd0a3808d09ea56f388626159f0b8eb369e269d4002a8816428df8231ade24ac435668909623c95c1702e28c7e5cda7307bde0ed969dbd0b825c0b85f1860e5976ebd38e0eded2264240c1eb787927b0a378b4eddb26409123aa23570c588b42e11d4592772239f3238c424e6ab48f23e40371b413dd3150856d35209ef2de029277930405ff0bfe96614f3f779dc9624a746e5b8c410973c8a429e653614827893c6dc7104c31de4136826573caffebf9965104c96d8a69edc66ce216934544e11e3ec1188f5f2332f6ac4099760e080b586b06a59c669eda0ed1c7693794e5342b9b3556afd82accb8bf5b6535ad2b744088d91b6b0228f16cd45bcfa6989210035564191e6bf1bf1f456fe11f847f18fe225ce444ee745112e7643ce8adfc15bf8d7e4dccba2a10f3a6be3d144825e13ab96d6343c193fc10cfa1e87758556613a21ba06dacca7b50ed5a75a2eb41d69bad32b7fa939f083809f0a1dab3e3cfeb0a7b6b181421eb345c6511ed53c13a7531b13f47e7f6521a2fe1dd88fe489dea15961432e36066af64ff18248174d3ca7b30770a066fd1c12edd8c5d85d8a52be15f8af98e8e3c299232664af857d4306654d19a53154c1b3fa22814343c598313a6cccabf829330d35f762af857ed7249c573a69f4d3c509510939a271f08f16fc9adca9d6fc5f8e25677e1eb6edbd7e4b10251d2b135b79be16e25662dc9eccabda6f3173c71832740338e5686145a6d57b1e6f38d2ae6dd122de672b4f57b5bcd0b492a62308f2ec9ed3c3c93d5c222be17c44720527a5ca62f1ca2d960a46e4a69e73a7451607c94251a8c4aebe22b74193d3ec30729aa518c8f5b95bf4dbefd993aac8388adf0b7d4e02c913a2c96d82d8138a678ae3322da2de67c111621611b1990c724f11b14317123c98adfae5c44f96e44e9f9930a41aa62048f5abe8fed1e2a282f0a6bcc1aa2f8a36b60a16b64f2374532351466c2ced17b715e9796a953ea2420c435442a11f0239775be8f2eb1328598f23c2859395743d4c9acd0b8c7b3e87efd134145a312bed3b1e539f8f0a27b08e7e2628f40f07292a41948f5a75491c7d5f4778dd6ed7328afc2fd44be477d429970c448e6e0527dc2e52f481702c902814094ca25240afe1c6edf718af07bd10f6d74838e552703a99a1275ca24f39183e28e507078b0e907982a021077e83bd8b00207f0dcbf1fdddf4e53f04f41c9fa46381fe327d3d3c7e79c544c8382ecb72a4701b44a8012c168b259563f27c4f0c3b7fc5fc73fdaf1526c2f8b35f3c6a8bf144be978b02f31ecbd91d23f4b38223567636abefc57d2f92223367e473ec6041c868946323cfff3783891c1d0254a469112c4a65238e40339e9c4fe9e4f084102687c3a23df502f33fb47e239538b25f85f8b111a3db08e08cc197c91c293c4608ea5eac6014c82ceebf1683f05f8a56169783161f75afe82442347c7e76286ce24866cc2daf87c1a3938a2dc88d52a2a07a218e93ea086bde28d44f28640a9f0281c8f738a7d460e535463011f1ce9eb394d893bb5d12d3c7226f4662320e9e1d3c0c8170104bc7433237703218e26570d6ce50ee993787332e525b04deb25e6504e9651173338b390b8ba79194e93fc74f2e4fca30b41a2b2548f78478b953133808d5d5f677c2bd24e5df0cca3bc1de1982ca809115f19963782bcadf03b25b84c624e0674f5bc24eac585bb2dd1d776bbb3bc089667499c2be7cb76140354a4211f7e17e7f393e478c11e631fea2a114946474788c6f65c5738c1727de11858561ae6b91e9f14ef555fabd234fae62d3de36467f3d789554957170d216989892585222f75194f28aa7c13127dcde5c544d1c62e933e260a035442911f7e17e7f393e478c2ce631fea2a114946474788c6f65c5738c1727de11858561ae6b93d4e54f7555fabd234fae62d3de5c8440238efea47c93f81b710be38bcb719d2d2f3a440448081dff077fd180b74b5080932f1a5a2b853988c88132e38bc7ce82993316a518c79d0c5e34f9e4883910328d88f991f126e277ff3bf308e74b48c5b18b4f91061cb34565711e3beafa9703e47dc783b6b2b4556a2f05e2b4b2b5995b164b8c2927014e688594fd11a28ee1c338475f6becbc56d8f54e05c5fa599f386100354c3a11ebe81c0f91f3de2fea9ae351f014a20894a723e2998f0beefd0ba8f3c61dd3d7c719263904ed1eceafb5f34e8151cbc0bb536773e10035483791e383fc5dd2a54979a34ea54a3528a5a149f4291788d1fd79a6fa9f461bbcf37d3389078cf2771677662e97fd6e94d8a6898288f23179ba862e4d1e2579d10592ef15ff578270bfe1d09d0f4420cb448e9bf20c66c5348f66136662f3fa263fbbee4fe1774a954a34ea54a3528a5a149f4291788d23e92f57a9f461a3af9c7ae5e5ed61e4e9e422e2fe3b3e202fcf8093df8f5667c38e419af8a3e18672fe621b9e55) (bKD 0x4723cf87d09f47f3717f878b9de1a8f91f067a4634671e53268b687255e9dc89394c3bdcfaa6816a86a6a57331f062ff6fa0784149510c647c8339158e52566d2e2153aa744ea1006afe7535bed92e5089ab210d6d368b0214971099d9192335d14cee436320133a6cf4220c4200688c6c23de0fe3137d1e353c4ec12aaf756b0b590c0b501936e7fa8004da1564f1685cb2bd8709f182f6a5387802479065f8056bd137cf318a3f805f477a6c262307afd53e13e520435fb9ad08e662b178fc164f278f86c74f26731d8c0ae114fe795cc87998ab1b972202d02cba464df397313b1af36b98b7cf4a240dd8dd8244b19f7a662c12ed8c9bc69fa98a8f6ade3769ce316f54906702957f4fd0ff8fd4e91a91936ed12099afbcfd1e14025504611f147a41211161734a3139e3f2f1aaf9955fdf1fcec720d47f9dc72b1c9ad92cfd3e566d80ec19228ed7cac478e23f3a2c144a9f71caeb1931dc7144082c94c36dc4de4267b864b79378612ce6caaf9d57c4a9e28e0f922198364c0386555f4fcf7071be220d354e5e11f2283711671e0b64ce43e57e264e2e3c2b9a4fa327700f16c1440d8233cf0bd80768656df29bca9f8237893e0abd3de3c24f96a1251297654fe9eb7b9fb9bd01ec7a5d4fc9db90b41aa72448f15343a0514a80322f7d811847af88cb26b4c268b242310e51ac1ac0d49383fcab28e591c2b0a1e38c9701865815e1a2c0592052a424b8cb0947446c464584d60228e9f6080a39f2e15390901aaa2288f128318c4506054be282e7ebeae3a5300aacaeaf385c80423294c06cd10b38abe1c84432e9b0601a9e1448f50e14a73abf816fd91520a2718f382685a788f3db128f39a77193efa35d818eccfd3b8f4e87c697b3cb30438f4e85e7b6257dfb076c4576a263115b653cb34c6206508728494a73a53a035d54a659670081aff9663ff810f69aa72d48f1c61c61705a858a63ae72ef579071f5964161de12aa749f36ce88b0473a405035448b13257aaa06e5df36115a54584bbc5853bcaa826200fbec1efb4f9b4ac875516590c493272348f23a337546faa88c4748e516ad2388e59823b561e8e4d4de2a51d3b57c0ed513759e1752a57051cb54fef8f107212a51788f5f1e85e97c4fa6fde0de3f6f566f724cb0a8bf96f0f64fb06f3628e57cb01781181ded27630721b1c1448f5e3781e5b6be5b17d7726d2126c713fee8d826becc256102739be3ca79f17c9f2ecf12b09d2b8952561765c856260bdf584d90701aa71b08f1e5b230caaf10e12ece2767843847cfa6c3680178fbe8b7034a79333de4da1e47ab41c23d88c04a77905ddc91d9e4dd39b33155f90f09312a41c88f3a9d2a3486778e6043a8a1380152d038367f080040a3150b88f4bfc4f23be4b89c71f45e6699f19f1990a46cd330f7227549c364b728b881a742117a0f869380582e5a11a468bff3fc4d9f298be467c735b381e127254c3c91f7a3f6bcfd72b85e2e69af17d56820a8b8a4fa0ba688d23d76c574b9ab7461e44e27)))))))) (uEI 0x1f1864783de3fdb4c53cb4382886083f2c16613f6893cf67461))))))) (uG 0x5e251065e50)) (bKD 0xc527e384093c408ef86f8980248127d031c36df0053df1724fa90618a91290919051180c095f7db0d1596ea462b9fef62b127f0c7e127c379df8df905124f97039c38defc02c3f7e5ca9efc02b2fc4a524741540a2ad03d4ad32707923c3bf1bc3b7a94a4c8d13382968ec42d356171f06ab05c70b1122f822fa7d8171e8246c62850429ea4612085122f927aeacbfab1a495250b22b35589ac4562258222feb1a1214f0b51d25f11771bbe25786ee49129f0a7e6e06eeb82924b6ca7def453e97975f4f9057ce2ac53eb84e4879f85207e47d14fb64979b586b5f903cd48d72b9529d7e9e140e0fa63ec49be09be97c0fa743847de5e814cc86e75c1e849be6845ad1e37143714528529f671a0da11a28c44dfc3ef24cbfa712931ce4f26d777e12be0dde3a44a7e0a7e9040ddf42c474e5dc134c9469dc4a7e44a33e317431759061cbd26fe0d20fe27e453fc3a7252bfd703b0c816b11d24f7a0f)))) (bKD 0x3c970e487189b104b88817129cbf24bc1f1fe1fc62069025ec1990f8d41d87f4fe2fd0e60da7c4e678d68e518a114e28a21fec43e6f10e0b53e9c4b08c56bb767bbf3bb814e34f853e2b304281bba816325a376088853e94f8a9e8732ce14f0ef11ac4b3593c5a7069cda7134c69f692d25726ed3e7798e167dc9f92e4f08ce2467e08cfcbc2011d082e4f600e20963f36bdb20467e01d4c8cfcc8521d6cce3a1e33d206325d18b9d839d9b9d89ce8919fef9b4fb75bb3d096c8905638804e4e4390280570204395b77e257c3778a7253f0a7e8289bbcb82c925cb85414fc088794fdac27e596593e09ad0804e1e0cea1e7761564aa4a7e6c92fbdf05ba43124a787223d68f07e3602cc2ac2527e080c1278611df0df229024fa06386d3e00a73e2a4ce1e01eb0650646424622861e2c2afbed8682ade1e01e7e6463257e0e3ff47aa6b54cba3f83f4e0e8f8aa6275fc1d7f4e8c0e8fd04e2553d1ff3c8600ecc843927e23fd5c4f009e07fe4ffc65387ff194e849c727ad53573aff8aa7c076de27804f1bff3f0e59a2325c8f7fe8e6597996afbf992c17df26593cfe1e7f97d82fbeb81724cbe3fe3ead80463fad917e47fab1f007c07fe9ff972e3ff972e3cff862e71797996acf3fb64cbd3846dc7c01f03dff9f0e592242648f1728149fa4b07e52fe095c12f87e23fe07fcff019304bec3990fcd618c07fcb121ff3988b7e3d93ddb06c690ad93f2b8ffe21f8a44785b4fb615a237d6eace5f8276097a1fe07f98404b825ec3321f2b11fe5321fe7524c5f33fe497da80e88a2c9280b19c7fe21f202ad3ee8aa230d5e6f42981bca4fe085e093e0de3bf0df88a420e049fa071c3a14c77e21d2df8b4134e7f41fb3482404f82d223491bcafbf6c3a12c8d221547a4046823b54e0e9b778f7f87f3e8fe1fd3828f9ffa497921ad4573c8cfebe8febc16499d79fdbf9f7bb28c97991329f814f1fab9c1f82f704bebfc3fc50c284097d83990fc571ff1712ff1463bc99499287c1612d14443ffa93810fc212573ba482498b18ce97ad5275f4f857bc1f4e3e8955e0aaf217993e9dbb3371e862e0aaf074044f455790d34844e9e35f9f8f5e87af4f91f27d3ce054338b322abf1b8fbef8c73a5d105693f1fc127dbe37c98124f2e0670c5d846f8050fdf2e45fbe3ef89f1291234145640e103b0277c6f0c4e1d6d48c091728f6c18a0bb103893f0fe049eb7c37c4c0124093e818e1ab086fa6f8b7a903abbd81039b42b424f12317343efb61a43add3cc593fc45e84bf06fc12f0ac7f87f116068097b06643f7f4fe2fd4eab8c03a32ca5927324aacc4821012210bfb10fceb416b7a712c23150e551a47b1082e022b2510e47ca4d028270904229fcc44bf060c12f0307f87f14224bd83321f5587f0027fc6017e5a2d29c5389418451857fec43e0e5ba812c229a4f2fe0c1c12f8191ff0ff136125f60e643f4f43fc00cffc604bf2e8b65205204a2612a32832bfec43f0756ea225a22dcef27e0c1c1278811df0df130124fa06386ac21be00a7be2e45fdf1fbe13e1290919051ff7db0d0156ea4629cde333f8e46333d5478a8f2a24733c4c11c00999bb17905151e16b55478a8f25ac5f51e3ef5c9eb9067119d24d88751e3737626b5ab619c1e1cc25343a91eb02092a03b4e39)))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r73,r74⟩,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,⟨r80,r81⟩⟩⟩⟩,⟨⟨⟨r82,r83⟩,⟨r84,r85⟩⟩,⟨⟨r86,r87⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩,⟨⟨⟨⟨r91,r92⟩,⟨r93,r94⟩⟩,⟨⟨r95,r96⟩,⟨r97,⟨r98,r99⟩⟩⟩⟩,⟨⟨⟨r100,r101⟩,⟨r102,r103⟩⟩,⟨⟨r104,r105⟩,⟨r106,⟨r107,r108⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r109,r110⟩,⟨r111,r112⟩⟩,⟨⟨r113,r114⟩,⟨r115,⟨r116,r117⟩⟩⟩⟩,⟨⟨⟨r118,r119⟩,⟨r120,r121⟩⟩,⟨⟨r122,r123⟩,⟨r124,⟨r125,r126⟩⟩⟩⟩⟩,⟨⟨⟨⟨r127,r128⟩,⟨r129,r130⟩⟩,⟨⟨r131,r132⟩,⟨r133,⟨r134,r135⟩⟩⟩⟩,⟨⟨⟨r136,r137⟩,⟨r138,⟨r139,r140⟩⟩⟩,⟨⟨r141,r142⟩,⟨r143,⟨r144,r145⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAT,JAU,JAV].getD i JAT) (fun i=>[(uM),((fun t=>jU (t%268435456) (t >>> 28))),(uT8),(uWl),(uHO),(uMu),(uX5),(uKR),(uPU),(uNZ),(uGf),(uRo),(uTW),(uLT),(uMv),(uRm),(uB),(uE),(uJv),(uA9),(uUK),(uGx),(uRT),(uJK),(uXf),(s 3 16 34),(uDQ),(uAt)].getD i (uM)) (uM) 7 2 5
theorem uCnL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48:ℤ}
 (r0:bZAz x27 x9)
 (r1:bZCW x29 x9 x44 x27)
 (r2:bZGJ x34 x44 x9 x7)
 (r3:bZx x34 x44 x9 x7)
 (r4:bZBg x34 x21)
 (r5:bZAz x34 x21)
 (r6:bZH7 x36 x27)
 (r7:bZBa x36 x27 x7 x24)
 (r8:bZDH x37 x7 x36)
 (r9:bZAV x38 x48 x2 x23 x3)
 (r10:bZDS x23 x28)
 (r11:bZDj x7 x10)
 (r12:bZAf x7 x10)
 (r13:bZFC x2 x3 x11)
 (r14:bZAf x4 x12)
 (r15:bZAf x5 x13)
 (r16:bZC3 x22 x47 x14)
 (r17:bZDj x23 x15)
 (r18:bZJd x23 x16)
 (r19:bZOE x23 x48 x17)
 (r20:0≤3+x42+x3+x48+4*x18)
 (r21:bZOU x30 x17 x48)
 (r22:bZOU x30 x18 x48)
 (r23:0≤x31+x40)
 (r24:0≤3+(-1)*x40+x3+x48+4*x19)
 (r25:bZBg x7 x20)
 (r26:bZAz x7 x20)
 (r27:bZAt x32 x20)
 (r28:bZKC x32 x20 x9)
 (r29:0≤x33)
 (r30:bZLB x33 x7 x32)
 (r31:bZC3 x35 x39 x47)
 (r32:bZGn x35 x33 x39 x47)
 (r33:0≤x7)
 (r34:0≤1+x24)
 (r35:bZCB x7 x24 x39 x46)
 (r36:bZBM x44 x39 x22)
 (r37:0≤x27)
 (r38:bZAz x27 x44)
 (r39:bZIQ x9 x25)
 (r40:bZDk x46)
 (r41:0≤x0)
 (r42:0≤1+(-1)*x0)
 (r43:0≤x48)
 (r44:bZCa x39 x8 x0)
 (r45:bZEv x39 x8 x0)
 (r46:bZBM x1 x8 x23)
 (r47:bZCJ x44 x27 x9 x7 x2)
 (r48:bZC3 x29 x7 x2)
 (r49:bZCr x39 x22 x7 x2 x21 x1)
 (r50:bZAt x41 x37)
 (r51:bZHR x41 x3)
 (r52:bZBI x42 x38)
 (r53:0≤x23)
 (r54:bZBf x0 x28)
 (r55:0≤3+x3+x25)
 (r56:0≤x47)
 (r57:bZES x4 x25 x7 x2)
 (r58:bZDu x4 x25 x7 x2)
 (r59:bZCR x5 x39 x22 x26 x7 x2)
 (r60:bZFU x6 x39 x22 x47 x7 x2)
 (r61:bZA2 x4 x5)
 (r62:bZHW x2 x3 x11)
 (r63:bZNz x22 x47 x6 x4 x12 x45)
 (r64:bZNz x22 x47 x6 x4 x13 x45)
 (r65:bZE8 x14 x45)
 (r66:0≤209+74*x25+(-8)*x26+(-92)*x42+38*x8+6*x39+48*x10+50*x47+(-3)*x2+25*x45)
 (r67:bZAz x23 x15)
 (r68:bZPh x16 x43)
 (r69:bZBf x43 x30)
 (r70:bZBf x42 x31)
 (r71:bZOU x43 x19 x48)
 (r72:0≤1+x39+2*x47)
 (r73:bZH2 x27 x8 x23 x47 x7 x35)
 (r74:0≤-5+(-1)*x25+2*x42+(-1)*x39+(-2)*x10+(-2)*x47+(-1)*x45+(-1)*x43)
 (r75:bZV x16)
 (r76:bZV x10)
 (r77:bZB4 x21)
 (r78:bZD2 x7 x33)
 (r79:(0≤-3+(-1)*x3+(-1)*x23+x48+(-1)*x44+(-1)*x25+x42∨0≤2+x3+x23+(-1)*x48+x44+x25+(-1)*x42))
 (r80:bZHP x23 x16 x15)
 (r81:bZFM x8)
 (r82:(0≤-9+(-1)*x3+(-2)*x47+x48+(-1)*x17+(-1)*x39+2*x9+(-3)*x25+(-1)*x45+3*x42+(-1)*x10+x16+(-1)*x27∨0≤8+x3+2*x47+(-1)*x48+x17+x39+(-2)*x9+3*x25+x45+(-3)*x42+x10+(-1)*x16+x27))
 (r83:(0≤-2+x15+(-1)*x48+(-2)*x17∨0≤1+(-1)*x15+x48+2*x17))
 (r84:(0≤-9+(-1)*x3+(-1)*x7+(-2)*x47+3*x42+2*x48+(-1)*x18+2*x17+(-1)*x39+(-1)*x45+(-2)*x25+(-1)*x16+(-1)*x43+x23+(-1)*x27∨0≤8+x3+x7+2*x47+(-3)*x42+(-2)*x48+x18+(-2)*x17+x39+x45+2*x25+x16+x43+(-1)*x23+x27))
 (r85:(0≤-9+(-1)*x27+(-1)*x3+(-2)*x47+2*x17+2*x48+(-1)*x19+(-1)*x39+(-1)*x45+(-2)*x25+3*x42+(-1)*x10+(-1)*x16+(-1)*x43+x23∨0≤8+x27+x3+2*x47+(-2)*x17+(-2)*x48+x19+x39+x45+2*x25+(-3)*x42+x10+x16+x43+(-1)*x23))
 (r86:(0≤-4+2*x17+2*x48+(-1)*x39+x14+(-1)*x45+2*x16+(-2)*x43+2*x19+(-1)*x10+2*x42+(-1)*x23+(-2)*x47+(-1)*x25∨0≤3+(-2)*x17+(-2)*x48+x39+(-1)*x14+x45+(-2)*x16+2*x43+(-2)*x19+x10+(-2)*x42+x23+2*x47+x25))
 (r87:(0≤-2+x7+(-2)*x10+2*x11+(-1)*x22+(-1)*x8+x23+(-1)*x15+(-1)*x16+(-1)*x48∨0≤1+(-1)*x7+2*x10+(-2)*x11+x22+x8+(-1)*x23+x15+x16+x48))
 : False := by
 exact Gap74.uci (jYP x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48)
  (efAa (l (q (a jVm jV6))) (l (o (q (a jVd jVC)) (q (a (a jVd jVBT) jVX)))) (l (q (a (a (a jVAC jVBT) (v 9)) (v 7)))) (l (o jVFK (q (a (a (a jVAR jVBM) jVC) jVF)))) (l (q (a jVHD jVA6))) (l (q (a jVAR jVBX))) (l (q (a jVUt jVIu))) (l (o (q (a jVbO jVHZ)) (q (a (a (a jVUu jVBt) (v 7)) jVp)))) (l (o (q (a jVbQ (v 7))) (q jVbR))) (l (o (q (a (a jVAd jVBL) jVH)) (q (a (a jVAd jVR) jVP)))) (l (o jVCj jVNK)) (l (q (a (v 7) jVAA))) (l (q (a jVD5 jVAG))) (l (q (a jVEQ jVKS))) (l (q (a jVJa jVAL))) jVWv (l (q (a (a jVH6 jVBZ) jVAg))) (l (q (a jVU jVAe))) (l (q (a jVJy jVCM))) (l (q (a (a jVJy jVAw) jVCm))) (l (q (a (a (a (a (k 3) jVAY) (v 3)) jVAw) jVEH))) (l (q (a (a jVa jVCa) jVHA))) (l (q (a (a jVa jVEv) jVHA))) (l (q (a jVt jVAZ))) (l (q (a (a (a (a (k 3) jVA1) (v 3)) jVAw) jVGj))) (l (q (a (a (k 1) (v 7)) jVA7))) (l (q (a jVF jVBO))) (l (q (a jV5 jVS))) (l (o (q (a jV3 jVl)) (q (a jVJT jVC)))) jVCZ (l (q (a (a jVFe jVF) jV5))) (l (q (a (a jVcP jVAQ) jVJn))) (l (o (q (a jVAO jV4)) (q (a (a jVIx jVAm) jVPg)))) jVLh (l (q jVGl)) (l (q (a (a (a jVF jVp) jVFO) jVBV))) (l (q (a (a jVBT jVAQ) jVBI))) jVCR (l (q (a jVm jVHR))) (l (q (a (a (k 2) jVAF) jVv))) (l (q (a (k 1) jVBj))) jVA9 jVBh jVZB (l (q (a (a jVAQ jVAJ) jVj))) (l (q (a (a jVAm jVAE) (v 0)))) (l (q (a (a jVe (v 8)) jVBD))) (l (o (q (a (a jVBM jVm) jVC)) (q (a (a (a (a jV2 jVBM) jVm) jVF) jV8)))) (l (q (a (a jVK4 (v 7)) jV7))) (l (q (a (a (a (a (a jVAm jVb) (v 7)) (v 2)) jVW) (v 1)))) (l (q jVRN)) (l (q (a jVRx jVBA))) (l jV3v) jVBy jVbw (l (q (a jVJC jVv))) jVZC (l (q (a (a (a jVAu jV9) jVAk) jVBB))) (l (q (a (a (a jVAl jVv) jVAh) jVBi))) (l (q (a (a (a (a (a jVA8 jVAm) jVA4) jVV) jVAk) jVBB))) (l (q (a (a (a (a (a jVQ jVAQ) jVO) jVBZ) jVF) jVH))) jVK2 (l (q (a jVE5 jVI9))) (l (q (a (a jV3w jVAP) jVA5))) (l (q (a (a jV3w jVAf) jVA5))) (l (q (a jVAi jVA5))) (l (q (a (a (a (a (a (a (a (a (a (k 209) (m 74 jVv)) jVNH) (m (-92) jVAY)) (m 38 (v 8))) (m 6 jVAQ)) (m 48 jVB)) (m 50 jVBZ)) jVDp) (m 25 jVA5)))) (l (q (a jVR jVAX))) (l (q (a jVCs jVA3))) (l (q (a jVA3 jVy))) (l (q (a jVAY jV1))) (l (q (a (a jVA3 jVGH) jVHA))) (l (q (a jVMr jVJn))) (l (o jVDN (q (a (a (a (a (a jVAE jVGI) jVJn) (v 7)) jVm) jVAW)))) (l (q (a (a (a (a (a (a (a jVBU jV9) jVDh) jVAm) jVAA) jVPg) jVBK) jVBQ))) jVFa jVFT (l (o jVLd jVDB)) (l (o (q (a jVFB jV4)) (q (a jVF jV0)))) (l (o (q (a (a (a (a (a (a jVAa jVP) jVR) jVAw) jVBT) jV9) jVAY)) (q (a (a (a (a (a (a (k 2) (v 3)) jVU) jVBL) jVBM) jVv) jVAp)))) (l (o (q (a (a jVLf jVAn) jVo)) (q (a (a jVGW jVAj) jVM)))) (l (o (q (v 8)) (q jVCp))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVCS jVP) jVPg) jVAw) jVg) jVAm) jV6) jVMT) jVBK) (m 3 jVAY)) jVD) jVc) jVm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (k 8) (v 3)) jVJn) jVBL) jVT) jVAQ) jVAF) jVNU) jVA5) jVTL) jVB) jVr) jVX)))) (l (o (q (a (a jVOe jVBL) jVAo)) (q (a (a jVEG jVAw) jVAz)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVCS jVP) jVF) jVPg) (m 3 jVAY)) jVHa) jVn) jVAz) jVAm) jVBK) jVB8) jVr) jVBQ) jVU) jVm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 8) (v 3)) (v 7)) jVJn) jVTL) jVHA) jVZ) jVAo) jVAQ) jVA5) jVCG) jVc) jVA3) jVR) jVX)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVCS jVm) jVP) jVPg) jVAz) jVHa) jVi) jVAm) jVBK) jVB8) (m 3 jVAY)) jVD) jVr) jVBQ) jVU)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 8) jVX) (v 3)) jVJn) jVAo) jVHA) jVh) jVAQ) jVA5) jVCG) jVTL) jVB) jVc) jVA3) jVR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVBE jVAz) jVHa) jVAm) jVK) jVBK) jVAj) jVNJ) jVAt) jVD) jVDh) jVR) jVPg) jV9)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVAo) jVHA) jVAQ) jVq) jVA5) jVAn) jVG9) jVAs) jVB) jVJ2) jVU) jVJn) jVv)))) (l (o (q (a (a (a (a (a (a (a (a jVQ9 jVAA) jVAH) jVb) jVA) jVU) jVo) jVr) jVBL)) (q (a (a (a (a (a (a (a (a jVD5 jVAG) jVAD) jVO) (v 8)) jVR) jVM) jVc) jVAw)))))
  (d 61 (bKE 0x4b340908490708bc22cb91680bc70dc0b21c8c3c5f05f16162f25243273502cc778e116e17c58a848d88c5e8130bc4c39aff0d7e3dc99afd03821787f59707f03f28b042f3368f7e24024152d63d63c2147d2c214214bddf90bc3fa1ea3df8900903e3427a61e6bfe1afe7bc99afe83c10be3fd25c3fc1fc0cc90be7ad1efe5d05d10a5f0c7f0c7e42c78a5e42c42cfbdf90be3fd1ed1efe5d05d0dd2c06a49100f01e2bc29aff0d7e3dc04c79afd03821787f59707f03f28b39b18f27bf120120a96b1e7e96bb61ee9eecc85e1fd14fdc783df8900903e3223cc33f30fc30f1c49987a0638c1fab707e07c9d99b467e20040522af55e93911ee29c59f183f4ae49c19f880100f8b27e228d7fc35fc7bc04e3cd7f40f042f87fa25c1fe07f019a7ac63e4f7f1740ba2a5d63e7e975db87bd3decc85f0ff453fb8f83dfc5d02e86d4b01aa243e3b07cc19fe61fe187e71c9987e83c0e3e3fd25c3fc1fc0cd52d19fe530531091f0bdf0bde9891e7f1d71d98e3e3fd57ca7c19fe530530dc8c0d66e21c22f08b262645a02f1c3702c87230f17c17c5858bc9490c9cac0db1de3845b85f16163e2317a2f08b2b1322d009e1c2b8b00e430fbc5e0b058ba4924191d10b1cf0e1b55e0b058f8884e8bc22cb916804f0e15c58072187de2f0582c5d24920c06075b239e1c36abc1646208fee786e65cdcd062de268907842a1b94b13ef1f841de6110d81b06e88a63b789a244777938902e24f093521e49a0130f0c2f1c071b1bcfc9492020450fb0e61e1846366125252c2007a2a622900e0e1f) (bKE 0x4c4b34090849072c649f0939724e82273c97c720f53a1be0df1b0d8bcaa504944c6091c23ce792521be362e090d851894e8a81e80bc29414d595545c727d3e31efd5e44553d1b1e4db44d88c28d10430f904d976c9ce1aeff1e57b63c7c367944dc19f47650be7d08bd34323e9fa73e8a13d386baf3d5f0100025f05df009085e123be000364ef860640c2c66402320413427a23de00578057845aa47a2604d6eb2004d004d2036eef80ef8ac001724607f27a21de005780578e4467d10c3cc5b5b8c598563ee26505840000083184f7e4fb6df8dc374e490440d6350a0656158d07f08c24026c3edbf1b86ef849c8d10cc1f5c3f07fc7fb0843dec7b139a2fca641061c787c9ea128baaf8b85d28917baa4817e8ffe3f5e30a1dd1715f170bbe12623423087d6cf8e0712c3ef3fcb67c73cfae86f1f9c70b40e29ac87cc528c7fcfcbe7d367c820cbc178831220c4c9caf020cbc35cc8dbdf9c719c72b40e9ee9d56cc4ee3a0830f05e20c488312f87b49109321f448fa7c6979cde318a510c8f1a3d27184619fe1bc5659dbed9b1786aacfc156558d4b5479d2ec9adf6cd9e105143c2d87bfc9a69931ebf8c5909fc9fc2e3a091e91e9f24f49a6b57a8be22c22d241357ae393041f64567f1e98e5a47dccb5788be22c22cf8d18f2bc224fc24f2049927a0630c79f91f5863f7c1b837472b356683024660418030302ff0c7ab124f37c1b8373e2b5f8c3791dfc23be049f4c8efa1702d7c73a4b87385f839916be62d127f3d83d88397c20be105e5ac7872f2d62d6424ffe2d7c73a49a24fe7b07b0df2c07249100fc1ebc7025737786ec524cdda0810f4515e0502e6ca78a429495625891a36c7c3064433e435269190f451329e290a4dbc02d5b8a4d504e565352545737fc457a66f1e3e99d8208c657ba2f29288ae33418411c01c25fedf83f91f9376aae479046e70208d76aae50247d3e929a44c8ae115c66976ebaeed51c8f386249111081f3de6df9614c76c093b56cec0004254b714be8f506ddc5a312ac0003e1b57a97cdcef892ecfd4ac5e5603e01626bf25f1b2987d07d09f9f989f88995c72261ff72e5f6e9629de2987d07d0f85a494d0c21e25ec3eabedde81134666a1e0152c671f3d5a838f95c57134a6134a82e98f41e04fcb12ce710d2ee26e9ba22818f95c5736af812724463607d14f14df29be29be348eb42e13723f964edea9befa6d14de04218ab7c3e50f6e62f3771bb8c14ede3051442a20e901b4f94173481a4126e426e774d8a6db778f73179bb8ddc99bf19bf06a88d312c1ec3cc3b5b8c7984a8663ee267e1204831847bf27cdb7e370dc286a2a28610440d6350b4a561593e1184b810c3b6df8dc373e12724443507d4571bfe22bd3378f1f4a4e7b52c569ba2f3c8ae6686108e01c25fe1bf8fe4fd149d8b4ae479a9697346a5b1695d409c46f22b8457334bb75cf7631691c8f38f54ea33e0abaf2b0dd3c92f0fd68b5d1578f0ab4c03c0c313b63f0fcb0fa92f204e7f8c6a20d4405ae519f85ae409c9b74f1f2cc26fbc2ac0559ba8754662647a04e3f8c6a20d443e1cc24464a07d4fb0f86e1ac406e1dee09b3b5333ea70ec010084010c27c1e5074c41525b08f1cd0e68f70f983dc2a4b5d4a2cc5bea7153976010e3db62ba92c8478e68734f862891190c1f34debd37ac223c1bdcbcaa9baa6e537b10dd6791fa23e9c48afde0fd83f7104d12298d0fc9ec22553a9b9ea6e0d99ec31223f783f60fda747416524423c07f7c02040ad0151ea0d39414d595471e4bef2a2441a9e2937067d5d1f525049a05edf0f57e4e9a0a1e4e44a401e4fcf573cf3f3347af5bc82748031efe99f17d20aeb7762302dcc7e631f93fe9f5fc57715dd4b52a7fdf74cbc87badceb7b5b7ade72603febafe2bb8aeeb8cc6562061c4d190a1e61ac358e184d888d6b133d84809030c23cfc8f939c3be0dc1b8a1314284ce1fd25ec2184b808c326a42706f83706eaa454a54014824443687a3f25e4baa94d68c29547adb1b68430cff979378adf3636b89e2ff07aa40a76da791e02f11be6c6cf8a32f2bdf008102b40547a90804180f0e0c95e6ef86ee092a66ee8504967df2bcd94f94c5317c88697c934c4d31d23ca7892b9c2a19cb34e496b9bb853e5314d2f0bd17016724403607895e6ef86ee49133774141259ebe4bcd94f8a614c2f9860be49a62698d4f90f9230e028439434e496b9bb853e2985345e0bc78cafe9e791dfc23be49e4c8efa0b816be1ce89707382fc0e650f0c5a24fe3d81ec5cba105f082f0431fcb810c08664f527b316be1ce9bb449fc7b03d86dcb01ca244240078731c93c24c90387926804cf0bc701d0d0de0de34345e4a4005062001c8f33c131bc6868f88eef8e49e1260ba243c934026785e380e2e378378d0d179292418a621ccf04c6f1a1a3e21b7b1c93c24d387926804cf0bc701d0d0de0de34345e4a40050102200008f33c131bc69188ace0505893f049f493c8186199f88f9619ef99a9a586f8a58180ad81284081801823f0cd10b7c7e6a226afc1624fc127d24f20618667e23e5867be66a6961be2960602800b61020600608fc33442df1f9a80d00a0aec724f0932e49a0133c2f1c07530f1bcfc94810a020441010450e67876125252e2007a2a622900e0e25b))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩,⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r44,r45⟩,⟨r46,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩,⟨⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,⟨r80,r81⟩⟩⟩,⟨⟨r82,⟨r83,r84⟩⟩,⟨r85,⟨r86,r87⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcf {zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zsec zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)∧(((za+ze)-zi)<zm))→(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy≥0))
 (r14:(zy≤1))
 (r15:(zF≥0))
 (r16:(zF≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)→((zs≤(max ((-zzd)-zR) ((-zg1)-zT)))∧((4*zs)≤(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg≥0))
 (r29:(zg1≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs≥0))
 (r37:bZMG zT zk zi)
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)→(((zm+zi)-ze)≤(za+(2*zQ)))))
 (r42:(zyy≥0))
 (r43:bZE9 zg zyy)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r54:bZE9 zg1 zzd)
 (r56:((zP+zd)≥0))
 (r57:(((zP+zd)%2)=0))
 (r58:bZGv zg zi zR zth zm zh zP)
 (r59:bZOf zd zg zg1 zP)
 (r60:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))≥0))
 (r61:(((zR-zT)%4)=0))
 (r62:(((zR-zT)%8)=0))
 (r64:(((zR-zT)%2)=0))
 (r65:(((zX+zU)%2)=0))
 (r66:((((zg-zyy)-zZz)-(zX%2))≤zv))
 (r67:((((((zg-zyy)-zZz)+zY)-zX)-(zY%2))≤zv))
 (r68:(((zg-zyy)-((zg-zyy)%2))≤zv))
 (r69:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))≥0))
 (r72:(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*(za%2)))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))≥0))
 (r74:(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*(za%2)))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))≥0))
 (r76:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*(za%2)))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))≥0))
 (r78:((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*(za%2)))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))≥0))
 (r79:bZBU zP zd zg zzd zg1 zyy)
 (r81:((zg1%2)=0))
 (r83:((zg1-(zg1%4))≤zsec))
 (r84:bZBe ze za zh zo zyy zg)
 (r85:bZCb ze zo zd zzd zg1)
 (r86:bZCs za zh zo zyy zd zzd zP)
 (r87:(zsec≥(max (((zg1-zzd)-((zg1-zzd)%4))+(2*zzd)) (((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%4))+(2*zzd)))))
 (r88:(zs=(max 0 (-zoPhi2))))
 (r89:bZCU zzd zR zg1 zT zoPhi2)
 (r91:bZAe zl zo zg1 zzd zg zyy zR zP zd zoPhi2)
 (r92:((((zoPhi2-zT)-zzd)%2)=0))
 (r93:(zsec≥((((zoPhi2-zT)-zzd)-(((zoPhi2-zT)-zzd)%4))+(2*zzd))))
 (r94:((zd+(2*zzd))≥(-zi)))
 (r95:(((ze+zo)+(2*zyy))≥0))
 (r96:((zm>0)→(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)≥(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))
 :0≤(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(4*zi))+(2*zyy))+(1*zv))+(1*zsec)):=by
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
   om30
   om5
   om43
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om137
   om160
   om138
   om170
   om139
   om35
   om549
   om550
   om335
   om336
   om285
   om151
   om131
   om132
   om123
   om142
   om113
   om2
   om0
   om66
   om39
   om60
   om285
   om2
   om0
   om2
   om0
   om60
   om24
   om2
   om31
   om111
   om66
   om185
   om531
   om239
   om182
   (by clear * -;omega)
   om532
   om700
   om701
   om702
   om703
   om704
   om705
   om706
   (by clear * -;omega)
   om707
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om141 r23)
   (om12 r24)
   (om36 r25)
   r28
   r29
   (om61 r37)
   (om378 r40)
   (om190 r41)
   r42
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om47 r48)
   (om46 r49)
   (om38 r54)
   (om94 r56)
   (by clear * - r57;omega)
   (om835 r57)
   (om133 r58)
   (om120 r59)
   (om187 r60)
   (om587 r61)
   (om84 r61)
   (om567 r62)
   (om48 r62)
   (om712 r64)
   (om82 r64)
   (by clear * - r65;omega)
   (om835 r65)
   (om272 r66)
   (om533 r67)
   (om52 r68)
   (by clear * - r69;omega)
   (by clear * - r72;omega)
   (om836 r74)
   (by clear * - r78;omega)
   (om178 r79)
   (om240 r79)
   (om722 r81)
   (om57 r81)
   (om152 r83)
   (om344 r84)
   (om708 r85)
   (om534 r87)
   (om212 r88)
   (om177 r88)
   (om192 r89)
   (om347 r91)
   (by clear * - r92;omega)
   (by clear * - r92;omega)
   (om535 r93)
   (om288 r94)
   (by clear * - r95;omega)
   (om711 r96)
   (by clear * - no;omega)
   om146
   (by clear * -;omega)
   om6
   om6
   om135
   (by clear * -;omega)
   (by clear * -;omega)
   om231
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
   om278
   om5
   om43
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om85
   om88
   om75
   om103
   om100
   om76
   om115
   om116
   om73
   om45
   om42
   om45
   om42
   om172
   om162
   om163
   om151
   om131
   om132
   om123
   om142
   om113
   om2
   om0
   om66
   om39
   om0
   om0
   om24
   om2
   om111
   om185
   om634
   om531
   om635
   om239
   om182
   om532
   om309
   om310
   om311
   om312
   om313
   om314
   om315
   (om382 r4)
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   r28
   r29
   (om118 r30)
   (om104 r30)
   (om77 r30)
   r32
   (om61 r37)
   (om164 r40)
   r42
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om38 r54)
   (om94 r56)
   (om133 r58)
   (om187 r60)
   (om84 r61)
   (om48 r62)
   (om272 r66)
   (om533 r67)
   (om52 r68)
   (om836 r74)
   (om178 r79)
   (om57 r81)
   (om152 r83)
   (om534 r87)
   (om212 r88)
   (om177 r88)
   (om192 r89)
   (om347 r91)
   (om535 r93)
   (om288 r94)
   (om348 r96)
   (by clear * - no;omega)
   om349
   om146
   om249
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
   om837
   om93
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
   om30
   om5
   om41
   om43
   om22
   om28
   om15
   om16
   om81
   om85
   om88
   om75
   om100
   om76
   om45
   om42
   om45
   om42
   om172
   om209
   om162
   om163
   om334
   om144
   om131
   om132
   om201
   om123
   om142
   om113
   om2
   om0
   om66
   om2
   om0
   om0
   om24
   om2
   om111
   om185
   om634
   om531
   om635
   om284
   om182
   om532
   om309
   om310
   om311
   om399
   om312
   om313
   om585
   om586
   om314
   om315
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   r28
   r29
   (om118 r30)
   (om104 r30)
   (om77 r30)
   r32
   (om61 r37)
   (om164 r40)
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om19 r47)
   (om68 r47)
   (om47 r48)
   (om29 r49)
   (om38 r54)
   (om133 r58)
   (om120 r59)
   (om187 r60)
   (om587 r61)
   (om84 r61)
   (om272 r66)
   (om533 r67)
   (om52 r68)
   (by clear * - r69;omega)
   (by clear * - r72;omega)
   (om836 r74)
   (by clear * - r78;omega)
   (om178 r79)
   (om240 r79)
   (om722 r81)
   (om57 r81)
   (om152 r83)
   (om534 r87)
   (om177 r88)
   (om192 r89)
   (om535 r93)
   (om288 r94)
   (om348 r96)
   (by clear * - no;omega)
   om345
   om146
   om6
   om249
   om286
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
   om30
   om5
   om43
   om22
   om51
   om44
   om28
   om15
   om16
   om70
   om80
   om62
   om63
   om45
   om42
   om45
   om42
   om316
   om289
   om31
   om111
   om388
   om389
   om282
   om260
   om2
   om0
   om39
   om285
   om0
   om0
   om24
   om2
   om111
   om185
   om634
   om531
   om635
   om182
   om532
   om317
   om318
   om319
   om320
   om321
   om322
   om581
   om714
   om350
   om323
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   r13
   (om3 r14)
   r15
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r29
   (om118 r30)
   (om104 r30)
   (om77 r30)
   (om102 r30)
   (om112 r37)
   (om324 r40)
   (om129 r41)
   r42
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om94 r56)
   (om283 r58)
   (om48 r62)
   (om835 r65)
   (om272 r66)
   (om533 r67)
   (om52 r68)
   (by clear * - r72;omega)
   (by clear * - r74;omega)
   (by clear * - r76;omega)
   (by clear * - r78;omega)
   (om178 r79)
   (om240 r79)
   (om57 r81)
   (om152 r83)
   (om395 r85)
   (om709 r86)
   (om534 r87)
   (om177 r88)
   (om192 r89)
   (om535 r93)
   (om351 r96)
   (by clear * - no;omega)
   om6
   om146
   om400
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
   om837
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om74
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
   om44
   om28
   om15
   om16
   om81
   om70
   om62
   om63
   om35
   om45
   om2
   om0
   om39
   om0
   om0
   om24
   om2
   om111
   om185
   om634
   om531
   om635
   om239
   om532
   om317
   om318
   om319
   om320
   om321
   om322
   om350
   om323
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
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r29
   (om77 r30)
   (om112 r37)
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om68 r47)
   (om47 r48)
   (om48 r62)
   (om272 r66)
   (om533 r67)
   (om52 r68)
   (by clear * - r74;omega)
   (om57 r81)
   (om152 r83)
   (om534 r87)
   (om212 r88)
   (om535 r93)
   (by clear * - r95;omega)
   (om351 r96)
   (by clear * - no;omega)
   om146
   om6
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   om837
   om267
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)

end ProximityPrize.SubmissionBinaryLower.uhf
