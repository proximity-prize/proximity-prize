import ProximityPrize.SubmissionBinaryLower.ArrayShapes78
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
import ProximityPrize.SubmissionBinaryLower.P6Bill74x17
open ProximityPrize.SubmissionBinaryLower.CutArray78
set_option Elab.async false
set_option linter.all false
private abbrev _2{a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q{a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4{a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8{a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6{a b c d e f g h i j k l m n o p:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(q:i)(r:j)(s:k)(t:l)(v:m)(w:n)(x:o)(y:p):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 q r s t v w x y)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type}:=@RArray.leaf α
private abbrev b{α:Type}:=@RArray.branch α
namespace vc1fe242e1
abbrev q:=Formula.le (.num 0)
abbrev o:=Formula.alt
abbrev k:=Expr.num
abbrev a:=Expr.add
abbrev m:=Expr.mulL
abbrev v:=Expr.var
abbrev s:=Gap74.Tree.s
abbrev d:=Gap74.Tree.d
abbrev JA:=(jU 8486932 0x74204c1988826d3f00000e66)
abbrev JB:=(d 21 (uAE 0x22793) (jU 11731093 0xcc09f4e84f8323071b130b027d193fe20282820b08c1c6c))
abbrev JC:=(uD 0x119d28)
abbrev JD:=(uAI 0x9a202b2022)
abbrev JE:=(uAA 0x80642073634765)
abbrev JF:=(s 5 9 5 0x10111b4cca84)
abbrev JG:=(d 39 (jU 12816917 0xf38e8172111623e088cea40114a314c1c0ea2789e6f175fd793888e8c2f0f) (jU 17076630 0x2f2fe8261c5a8309e5e5f017965ac80539c8238499b58158159d31751fda63c14814817974e4698f))
abbrev JH:=(jU 17107346 0x4b3cb28678ecb1802305473684f85f8ecb389074ffcc2f4ebd0cf5f36817a767a7)
abbrev JI:=(uAN 0xa499730)
abbrev JJ:=(jU 14946712 0xbcff7c8470665b8478014e1d3b98f4cdcc13f4179dba79087f4dc0854393710e0179ef74bfa)
abbrev JK:=(jU 12849556 0x1ffef4b046a5c01af0e59ccba65672fe9981c038b99a71ca1c15933038f99a)
abbrev JL:=(uD 0x10dbac)
abbrev JM:=(uAN 0xaa896a2)
abbrev JN:=(jU 14977305 0x9f8bf5759f5c0182b0ce2ccbf9f5c33993393fe3b81d03ae4a33f1145338b30ee07549464a7)
abbrev JO:=(jU 15010201 0x3ff37f2f5631d5e00c62c71c84c10fe63abce38af8faff9d7075075387a31c46550dc72131d70e818e41d0b)
abbrev JP:=(uD 0x10dfad)
abbrev JQ:=(jU 6359689 0x88d450bf3c1a9fc8)
abbrev JR:=(uA 0xb64144)
abbrev JS:=(uA 0xb0404a)
abbrev JT:=(jU 15012375 0x60e12712efd32424e0671e6185842c264f203a61d24ea4f27839a7c8be9982489358430eaf071ecc1)
abbrev JU:=(jU 8426122 0x44bfc0b92e666af17)
abbrev JV:=(uA 0x854574)
abbrev JW:=(s 0 1 2 0x3)
abbrev JX:=(uD 0x179021)
abbrev JY:=(jU 8423944 0x1fe0e6c0e393643)
abbrev JZ:=(uAE 0x136e9)
abbrev Ja:=(uWx 0x989fd9c283398f1e0c18f379c7f1021b4099c093263cc8647)
abbrev Jb:=(jU 7407891 0x93fb40c03305e334e0100170)
abbrev Jc:=(s 4 9 5 0x108042c221f)
abbrev Jd:=(uD 0x11ddb6)
abbrev Je:=(uE 0xe64081814f)
abbrev Jf:=(uYl 0x1f2d51f1b4c62912e5ad769)
abbrev Jg:=(uDm 0x171edcca4d39d653938ad09a1e06a5ebd7159e9)
abbrev Jh:=(s 4 7 7 0x1052be4c48ca9)
abbrev Ji:=(d 5 (s 2 3 2 0x36) (d 3 (s 2 3 2 0x2f) (d 3 (s 2 3 2 0x2f) (s 1 6 5 0x2083804))))
abbrev Jj:=(d 2 (s 1 6 4 0xc2804) (d 2 Ji Ji))
abbrev Jk:=(s 3 6 10 0xa50619209862416)
abbrev Jl:=(uAE 0x24655)
abbrev Jm:=(jU 8554764 0xafa6f952042e4c27dc9a4baac)
abbrev Jn:=(uK2 0x13e650a17001ce05e53)
abbrev Jo:=(jU 9535500 0xcc636a7c8f0cfb3f22)
abbrev Jp:=(jU 9535500 0xcc5f697c870cfb3f22)
abbrev Jq:=(d 9 (d 0 Jo Jp) (d 0 (d 9 Jo (jU 9535500 0xcc2f6a7c8f0cfb3f22)) (d 9 Jp (jU 9535500 0xcc2b697c870cfb3f22))))
abbrev Jr:=(uBa 0x278)
abbrev Js:=(uBa 0x259)
abbrev Jt:=(jU 9535628 0xbc000c7653e23c19b99f884)
abbrev Ju:=(jU 9535628 0xac000bf64be21c19b99f884)
abbrev Jv:=(d 12 Jr (d 9 Js (d 9 Js Ju)))
abbrev Jw:=(d 8 Jq (d 0 (d 12 (d 8 Jr Jr) (d 9 Js (d 9 Js Jt))) (d 8 Jv Jv)))
abbrev Jx:=(s 4 9 6 0x200230c0882024)
abbrev Jy:=(s 4 7 8 0x84b48114e954a1)
abbrev Jz:=(jU 7442827 0x9f7d2ca088ba4898c5157)
abbrev J0:=(jU 7373195 0x1f8a0390861509d3f311fa5)
abbrev J1:=(uBa 0x29a)
abbrev J2:=(uBa 0x27b)
abbrev J3:=(d 11 J2 (d 1 (jU 10584205 0x50258840e7e07b067021dffb080) (jU 9502860 0x20290007bc1041a811e7f41)))
abbrev J4:=(uAE 0x2c45f)
abbrev J5:=(s 4 8 10 0x81476130344220636148)
abbrev J6:=(s 4 9 7 0x40826e3083d4261f)
abbrev J7:=(s 3 8 8 0xe2826e096e0adf77)
abbrev J8:=(s 4 9 9 0x100603146ab1080d42c2c)
abbrev J9:=(uDE 0x7218)
abbrev JAA:=(s 4 6 5 0x294d2752)
abbrev JAB:=(s 4 10 9 0x20904493590125cd04049b3)
abbrev JAC:=(uQO 0x27fbc243c003f380b14a7)
abbrev JAD:=(s 3 8 11 0xa413080a71711040101155)
abbrev JAE:=(d 23 (jU 6357260 0xbf8b5000e319d215a) (uK2 0x13f243c40059c0bc857))
abbrev JAF:=(uAE 0x246d5)
abbrev JAG:=(uFK 0x608434)
abbrev JAH:=(d 12 Jr (d 9 Js (d 9 Js (d 0 Jt Ju))))
abbrev JAI:=(jU 9539980 0x12fcf906d0dc41271fa27b2d9452db)
abbrev JAJ:=(jU 7442955 0x27e278000f625da1820a3)
abbrev JAK:=(jU 6361483 0xbf3c8009cd714a57d3)
abbrev JAL:=(s 3 6 10 0xad16482a1851416)
abbrev JAM:=(d 27 (jU 6394252 0x705ca1facb4003d9f492d3) (jU 6361483 0x351dd640048b9295b))
abbrev JAN:=(uRK 0x909505884010e212160148924)
abbrev JAO:=(uAN 0x8d09632)
abbrev JAP:=(uEg 0x834349251123306646121011)
abbrev JAQ:=(uBH 0x28a76a81120)
end vc1fe242e1
open vc1fe242e1
private abbrev cH0(zg zyy zd zF zA zaz zT zJ zL zK zv:ℤ):Prop:=((((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))+((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv)
private abbrev cH1(zsec zT zzm zph:ℤ):Prop:=(zsec>=((((((zT+(8*zzm))+(8*zph))-zT)-(8*zzm))-(((((zT+(8*zzm))+(8*zph))-zT)-(8*zzm))%16))+(2*(8*zzm))))
private abbrev cH2(zg zyy zd zF zA zaz zT zJ zK zv:ℤ):Prop:=((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))-((((zK+(2*(0:ℤ)))-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv)
private abbrev cH3(zsec zgg zzm zs zT:ℤ):Prop:=(zsec>=(max (((((8*(0:ℤ))+(16*zgg))-(8*zzm))-((((8*(0:ℤ))+(16*zgg))-(8*zzm))%16))+(2*(8*zzm))) (((((-zs)-zT)-(8*zzm))-((((-zs)-zT)-(8*zzm))%16))+(2*(8*zzm)))))
private abbrev cH4(zd zF zg zM zC zA zaz zT zJ:ℤ):Prop:=((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(0:ℤ))-((2*zA)+zaz))=(2*(zT+(32*zJ)))))
private abbrev cH5(zsec zgg zzm zs zT:ℤ):Prop:=(zsec>=(max (((((8*(1:ℤ))+(16*zgg))-(8*zzm))-((((8*(1:ℤ))+(16*zgg))-(8*zzm))%16))+(2*(8*zzm))) (((((-zs)-zT)-(8*zzm))-((((-zs)-zT)-(8*zzm))%16))+(2*(8*zzm)))))
private abbrev cH6(zs zzm zT zJ zgg zpi zF:ℤ):Prop:=((zs>0)->((zs<=(max ((-(8*zzm))-(zT+(32*zJ))) ((-((8*(0:ℤ))+(16*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(8*zzm))) ((-zF)-(4*zT))))))
private abbrev cH7(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(0:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(1:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((1:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH8(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(0:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(1:ℤ))-(1:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((1:ℤ)-(1:ℤ))))+1)/2) ((((zM+zC)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH9(zs zzm zT zJ zgg zpi zF:ℤ):Prop:=((zs>0)->((zs<=(max ((-(8*zzm))-(zT+(32*zJ))) ((-((8*(1:ℤ))+(16*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(8*zzm))) ((-zF)-(4*zT))))))
private abbrev cH10(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(1:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(1:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((1:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH11(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(1:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(1:ℤ))-(1:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((1:ℤ)-(1:ℤ))))+1)/2) ((((zM+zC)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH12(zd zF zg zM zC zA zaz zT zJ:ℤ):Prop:=((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-(1:ℤ))-((2*zA)+zaz))=(2*(zT+(32*zJ)))))
private abbrev cH13(zg zyy zd zF zA zaz zT zJ zL zK zv:ℤ):Prop:=((((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))+((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((zK+(2*(1:ℤ)))-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv)
private abbrev cH14(zy zg zF zgg:ℤ):Prop:=(((1:ℤ)=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (((8*(0:ℤ))+(16*zgg))>0) then 1 else 0))))
private abbrev cH15(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+0))+0)-(((2*zD)+0)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+0))+0)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+0)<0)
private abbrev cH16(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+1))+0)-(((2*zD)+0)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+0))+0)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+0)<0)
private abbrev cH17(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+1))+0)-(((2*zD)+1)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+1))+0)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+0)<0)
private abbrev cH18(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+1))+0)-(((2*zD)+1)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+1))+0)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+2)<0)
private abbrev cH19(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+0))+0)-(((2*zD)+1)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+1))+0)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+2)<0)
private abbrev cH20(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+0))+2)-(((2*zD)+1)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+1))+8)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+0)<0)
private abbrev cH21(zK zM zD zg zR zL zB zA zP:ℤ):Prop:=(((((((((((((2*(2*zK))-(((2*((2*zM)+1))+2)-(((2*zD)+1)+(2*zg))))-(3*((-(zR-(32*zL)))-((16*zB)+8))))+(2*zA))+(3*zD))+((2*zD)+1))+8)+zP)-zR)+(2*(zg-(zg%2))))+(2*(((16*zB)+8)-8)))+0)<0)
private abbrev cH22(zy zg zF zgg:ℤ):Prop:=(((1:ℤ)=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (((8*(1:ℤ))+(16*zgg))>0) then 1 else 0))))
private abbrev cH23(zR zL zB:ℤ):Prop:=(((-(zR-(32*zL)))-((16*zB)+8))>0)
private abbrev cH24(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(0:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH25(zM zC zd zgg zzm zyy zA zaz zF:ℤ):Prop:=((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*(1:ℤ))+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+(0:ℤ))-(0:ℤ))-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((zM+zC)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*zd)+zF))+(2*zyy)))))
private abbrev cH26(zg zyy zd zF zA zaz zT zJ zK zv:ℤ):Prop:=((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))-((((zK+(2*(1:ℤ)))-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv)
private abbrev cH27(zg zyy zv:ℤ):Prop:=(((zg-zyy)-((zg-zyy)%2))<=zv)
private abbrev cH28(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(1:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(0:ℤ))+(16*zgg))))))))
private abbrev cH29(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(1:ℤ))-(1:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(0:ℤ))+(16*zgg))))))))
private abbrev cH30(zM zD zg:ℤ):Prop:=((3*((2*zM)+1))>(2*(((2*zD)+1)+(2*zg))))
private abbrev cH31(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+0))+((((2*zM)+1)+0)+(zR-(32*zL))))%2)=0)
private abbrev cH32(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(1:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(1:ℤ))+(16*zgg))))))))
private abbrev cH33(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(1:ℤ))-(1:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(1:ℤ))+(16*zgg))))))))
private abbrev cH34(zM zD zg:ℤ):Prop:=((3*((2*zM)+0))>(2*(((2*zD)+1)+(2*zg))))
private abbrev cH35(zy zg zF zgg:ℤ):Prop:=(((0:ℤ)=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (((8*(0:ℤ))+(16*zgg))>0) then 1 else 0))))
private abbrev cH36(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(0:ℤ))+(16*zgg))))))))
private abbrev cH37(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+0))+((((2*zM)+0)+0)+(zR-(32*zL))))%2)=0)
private abbrev cH38(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+1))+((((2*zM)+1)+0)+(zR-(32*zL))))%2)=0)
private abbrev cH39(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+1))+((((2*zM)+0)+0)+(zR-(32*zL))))%2)=0)
private abbrev cH40(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+0))+((((2*zM)+0)+1)+(zR-(32*zL))))%2)=0)
private abbrev cH41(zK zA zM zR zL:ℤ):Prop:=((((zK-((2*zA)+1))+((((2*zM)+1)+1)+(zR-(32*zL))))%2)=0)
private abbrev cH42(zy zg zF zgg:ℤ):Prop:=(((0:ℤ)=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (((8*(1:ℤ))+(16*zgg))>0) then 1 else 0))))
private abbrev cH43(zg zM zC zA zaz zd zgg:ℤ):Prop:=((zg>0)->(((((2*zM)+zC)+(0:ℤ))-(0:ℤ))<=(((2*zA)+zaz)+(2*(zd+(2*((8*(1:ℤ))+(16*zgg))))))))
private abbrev cH44(zM zD zg:ℤ):Prop:=((3*((2*zM)+0))>(2*(((2*zD)+0)+(2*zg))))
private abbrev cH45(zM zD zg:ℤ):Prop:=((3*((2*zM)+1))>(2*(((2*zD)+0)+(2*zg))))
private abbrev cH46(zM zR zL zA:ℤ):Prop:=(((((((2*zM)+1)+0)+zR)-(32*zL))=0)/\(zA>0))
private abbrev cH47(zM zR zL:ℤ):Prop:=((((((2*zM)+1)+0)+zR)-(32*zL))≠0)
private abbrev cH48(zM zR zL zA:ℤ):Prop:=(((((((2*zM)+0)+0)+zR)-(32*zL))=0)/\(zA>0))
private lemma bk{c:Context}{g:Store}(i:Nat)(l:known c (follow g i false)->False)(r:known c (follow g i true)->False)(h:known c g):False :=
 (choose h i).elim l r
lemma uCmE{b x c m e n D p h g y z A t u i j f w r B k:ℤ}(J:bZHK e b h p m y)(K:bZKo g u n b h p m z)(r2:bZC3 u k A)(r3:0<=2*b+h)(r4:bZGl g c B b h)(r5:0<=2*D+x)(r6:bZFD D x g c u)(r7:bZDk B)(r8:0<=c)(r9:0<=1+(-1)*c)(L:0<=u)(M:0<=i)(N:0<=k)(S:0<=t)(U:0<=j)(V:bZFP e n c f b j)(aa:bZEf k g c b h p m e y r)(ab:bZIy k g c p m e b h z r)(ac:bZE8 A r)(ad:bZGh e n c f b g j p m r k)(ae:bZIY i w)(af:0<=1+(-1)*h)(ag:bZD7 e n f b g k j p m r t w)(ah:0<=(-1)*f)(ai:bZV b)(aj:(0<=(-1)*e+f+8*i\/0<=-1+e+(-1)*f+(-8)*i))(ak:(0<=(-1)*g+(-1)*c+(-2)*e+f+t+w\/0<=-1+g+c+2*e+(-1)*f+(-1)*t+(-1)*w))(al:bZV g)(am:(0<=(-1)*j+(-2)*e+n+c+f+(-1)*b+4*i\/0<=-1+j+2*e+(-1)*n+(-1)*c+(-1)*f+b+(-4)*i))
 : False:=by
 exact Gap74.uci (jYC b x c m e n D p h g y z A t u i j f w r B k)
  (efd jVFg jVXR (l jVzK) jVCK (l (q (a (a (a jVJE jVS) jVAN) jVA))) jVGt jVGx jVfU jVCD jVCV jVCJ jVCY jVCU jVCA jVCP (l (q jVzL)) (l jVzM) (l jVzN) (l (q (a jVAP jVh))) (l (q (a (a jVzO jVAt) jVFs))) (l (q (a jVDr jVZ))) jVCQ (l (q (a (a (a (a (a (a (a jVzP jVFI) jVAn) (v 7)) jVB7) jVAs) jVAf) jVAq))) (l jVCk) jVFQ (l (o (q (a (a jVY jVT) jVFx)) (q (a (a jVIq jVg) jVLP)))) (l (o (q (a (a (a (a jVLT jVAl) jVT) jVL) jVZ)) (q (a (a (a (a (a jVER (v 2)) jVAu) jVg) jVk) jVn)))) jVDy (l (o (q (a (a (a (a (a (a jVr jVAl) (v 5)) (v 2)) jVT) jVj) jVDf)) (q (a (a (a (a (a (a jVGg jVAu) jVE) jVH) jVg) (v 0)) jVDj)))))
  (d 24 (uD 0x1098a3) (d 25 (d 26 (s 4 7 6 0x21a25648813) (jU 7408019 0x788d842863670808c6d13e094b8840)) (d 27 (uAI 0x9141222023) (d 28 (s 4 7 6 0x2120605c81e) (jU 8487184 0x1c36c33cb2d70c4fe240058658)))))
  (_6 J (_2 K r2) (_2 r3 r4) (_2 r5 r6) r7 (_2 r8 r9) (_2 L M) (_2 N S) U (_2 V aa) (_2 ab ac) (_2 ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_2 al am)) (by decide +kernel)
lemma uCfL{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aD:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(h:bZDv zA zaz)(k:bZCO zd zF zy zA zaz)(s:bZDv zM zC)(a:bZCI zM zC zd zF zg)(u:bZDO zM zC zK)(v:bZAq zL zF zM zC zd zg)(w:(zy>=0))(b:(zy<=1))(c:(zF>=0))(d:(zF<=1))(x:((8*zzm)>=0))(y:cH4 zd zF zg zM zC zA zaz zT zJ)(z:bZBS zM zC zd zF zg zA zaz zT zJ)(A:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(B:bZAJ zpi zA zaz zM zC zd zF zy)(D:bZD0 zpi zT)(J:cH6 zs zzm zT zJ zgg zpi zF)(e:(zg>=0))(f:bZFk zgg)(K:cH35 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZDl zT zK)(N:bZIv zpi zT zJ)(S:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(U:cH36 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(V:bZE9 zg zyy)(aa:bZF zK zA zaz zT zJ zd zg zL)(ac:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ad:bZEP zgg zzm)(ae:bZFn zd zrp)(j:bZET zrp zd)(af:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(l:bZp zK zL zF zs zA zaz zd zrp)(n:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(o:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(p:cH27 zg zyy zv)(q:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZT zrp zd zg zzm zgg zyy)(ap:bZAU zzm zT zJ zgg zs)(r:bZED zgg zsec)(aq:cH3 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZI zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZFS zd zzm)(az:bZJi zd zF zyy)(t:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2)
 exact @uCmE zA zC zF zJ zK zL zM zT zaz zd aA aB aC zexc zg zgg zrp zs zsec zv zy zyy
  om125
  om242
  om24
  (om40 h)
  (om99 k)
  (om40 s)
  (om71 a)
  (om3 b)
  c
  (om14 d)
  e
  (om214 f)
  g
  i
  (om72 j)
  (om95 l)
  (om126 n)
  (om270 o)
  (om52 p)
  (om197 q)
  (om122 r)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  om8
  (by clear*-;omega)
  (by clear*-;omega)
  om8
  (by clear*-;omega)
lemma uCmF{c f t e j u i k B D w x y n p g z r A h:ℤ}(J:0<=2*j+f+(-2)*B)(K:bZHK e c i u t D)(r2:bZC3 y h w)(r3:0<=2*c+i)(r4:bZGl k f A c i)(r5:bZDk A)(r6:0<=1+(-1)*f)(r7:0<=y)(r8:0<=n)(r9:bZAt j B)(L:0<=h)(M:0<=x)(N:0<=p)(S:bZFP e j f g c p)(U:bZEf h k f c i u t e D r)(V:bZE8 w r)(aa:0<=34*e+(-6)*j+(-2)*f+(-19)*g+8*c+8*k+8*h+2*p+(-1)*u+(-32)*t+4*r)(ab:bZIY n z)(ac:0<=i)(ad:0<=1+(-1)*i)(ae:bZD7 e j g c k h p u t r x z)(af:0<=(-1)*g)(ag:bZV c)(ah:(0<=(-1)*e+4*n+g\/0<=-1+e+(-4)*n+(-1)*g))(ai:bZV k)(aj:bZCu h w)
 : False:=by
 exact Gap74.uci (jYE c f t e j u i k B D w x y n p g z r A h)
  (b 13 (b 6 (axB 2 (ebD (q (a (a jVAu (v 1)) jVAJ)) (q (a (a jVzQ jVSt) jV6)) jVzR) jVWr jVzS) (axF 6 jVNr jVEl jVCA (l (q (a jVY (v 8)))) jVBe jVEc jVCJ)) (b 19 (axE 13 (l (q jVzT)) (l (q (a (a (a (a jVzU jVSu) (v 3)) jVAF) jVT))) (l jVmq) (l (q (a (a (a (a (a (a (a (a (a (a (m 34 (v 3)) jVNi) jVBs) (m (-19) jVM)) (m 8 (v 0))) (m 8 (v 7))) jVLV) jVAg) jVE) jVSY) jVCm))) (l (q (a jVI2 jVc))) jVE3) (b 22 (b 20 (l jVP1) jVzV) (axC 22 jVFQ (l (o (q (a (a jVP jVDU) jVM)) (q (a (a jVLN jVCr) jVo)))) jVJs (l jVtJ)))))
  (d 22 (uAE 0x227d3) (d 23 (s 3 8 12 0xb01060191030091120324611) (d 24 (s 4 7 6 0x20a33680814) (d 25 (s 4 6 4 0xb92512) (jU 7408017 0x33103508d31a20063c8fd44)))))
  (_6 J (_2 K r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 L) (_2 M N) S (_2 U V) aa (_2 ab ac) ad (_2 ae af) (_2 ag ah) (_2 ai aj)) (by decide +kernel)
lemma uCfM{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aC:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(j:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(q:bZCI zM zC zd zF zg)(s:bZDO zM zC zK)(t:bZAq zL zF zM zC zd zg)(u:(zy>=0))(a:(zy<=1))(v:(zF>=0))(b:(zF<=1))(w:((8*zzm)>=0))(x:cH4 zd zF zg zM zC zA zaz zT zJ)(y:bZBS zM zC zd zF zg zA zaz zT zJ)(z:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAJ zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH9 zs zzm zT zJ zgg zpi zF)(c:(zg>=0))(d:bZGT zgg)(J:cH42 zy zg zF zgg)(e:((((2*zL)+zF)%2)=zF))(K:bZDl zT zK)(L:bZIv zpi zT zJ)(M:bZFY zd zF zg zA zaz zT zJ zM zC zgg)(N:cH43 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(S:bZE9 zg zyy)(U:bZF zK zA zaz zT zJ zd zg zL)(V:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(aa:bZE5 zgg zzm)(ac:bZFn zd zrp)(i:bZET zrp zd)(ad:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ae:bZEA zd zg zgg zrp)(k:bZp zK zL zF zs zA zaz zd zrp)(m:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(af:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(n:cH27 zg zyy zv)(ag:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(o:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ak:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZc zrp zd zg zzm zgg zyy)(ao:bZAr zzm zT zJ zgg zs)(p:bZEm zgg zsec)(ap:cH5 zsec zgg zzm zs zT)(aq:bZDR zs zT zzm zph)(ar:bZK zzm zT zJ zgg zph)(au:bZB zL zF zd zzm zyy zT zrp zph)(av:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aw:cH1 zsec zT zzm zph)(ax:bZFS zd zzm)(ay:bZJi zd zF zyy)(r:cH25 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:¬(zs>0)):False:=by
 let az:ℤ:=((2*zL+zF)/2);let aA:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zg-zyy)/2)
 exact @uCmF zA zF zJ zK zL zT zaz zd az aA aB zexc zg zgg zrp zs zsec zv zy zyy
  (by clear*-;omega)
  om125
  om24
  (om40 g)
  (om99 j)
  (om3 a)
  (om14 b)
  c
  (om136 d)
  (by clear*-e;omega)
  f
  h
  (om72 i)
  (om95 k)
  (om126 m)
  (om52 n)
  (by clear*-o;omega)
  (om215 p)
  ab.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  om8
  (by clear*-;omega)
  om8
  om265
lemma uCmG{c e o g r p h i A t u w x j k y n z f:ℤ}(B:bZHK g c h p o A)(D:bZC3 w f t)(r2:0<=2*c+h)(r3:bZGl i e z c h)(r4:bZDk z)(r5:0<=e)(r6:0<=1+(-1)*e)(r7:0<=w)(r8:0<=x)(r9:0<=f)(J:0<=u)(K:0<=j)(L:bZFP g r e k c j)(M:bZEf f i e c h p o g A n)(N:bZE8 t n)(S:bZGh g r e k c i j p o n f)(U:bZIY x y)(V:0<=1+(-1)*h)(aa:bZD7 g r k c i f j p o n u y)(ab:0<=(-1)*k)(ac:bZV i)(ad:bZV t)(ae:bZV c)
 : False:=by
 exact Gap74.uci (jYH c e o g r p h i A t u w x j k y n z f)
  (b 11 (b 5 (efE (l jVzW) (l (q (a (a jVHs jVZ) jV6))) jVWr jVzX) (axE 5 jVBr jVNr jVEc jVEl jVBo jVIt)) (axK 11 jVCA (l (q jVzY)) (l (q (a (a (a (a (a (a (a (a (a jVA0 jVAk) (v 1)) jVCt) jVAy) jVEm) jVSu) (v 3)) jVAJ) jVc))) (l (q (a jVAF jVc))) (l (q (a (a (a (a (a (a (a (a (a (a jVD0 jVAl) (v 1)) (m (-5) jVK)) jVAI) jVEP) jVAT) jVE) jVSY) jVAj) jVEH))) (l (q (a jVLS jVM))) (l jVP1) (l (q (a (a (a (a (a (a (a (a (a (a jVeI jVG3) jVAN) jVI8) jVEv) jVAf) (v 5)) jVSX) jVAn) jVAA) jVAe))) jVN2 jVJs jVDy jVFQ))
  (d 20 (s 4 7 5 0x4d4240812) (d 22 (uAE 0x24792) (d 21 (jU 8489234 0x14e7390c2603184204dcfdcd2b38c) (jU 8489233 0xa739c8613018c21026e4fea566c))))
  (_6 B D r2 (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 J) K (_2 L M) N (_2 S U) V (_2 aa ab) ac (_2 ad ae)) (by decide +kernel)
lemma uCfN{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(j:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(q:bZCI zM zC zd zF zg)(s:bZDO zM zC zK)(t:bZAq zL zF zM zC zd zg)(u:(zy>=0))(a:(zy<=1))(b:(zF>=0))(c:(zF<=1))(v:((8*zzm)>=0))(w:cH4 zd zF zg zM zC zA zaz zT zJ)(x:bZBS zM zC zd zF zg zA zaz zT zJ)(y:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(z:bZAb zpi zA zaz zM zC zd zF zy)(A:bZD0 zpi zT)(B:cH6 zs zzm zT zJ zgg zpi zF)(d:(zg>=0))(e:bZFk zgg)(D:cH14 zy zg zF zgg)(J:((((2*zL)+zF)%2)=zF))(K:bZDl zT zK)(L:bZDE zpi zT zJ)(M:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(N:cH28 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(S:bZE9 zg zyy)(U:bZF zK zA zaz zT zJ zd zg zL)(V:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(aa:bZEP zgg zzm)(ac:bZFn zd zrp)(i:bZET zrp zd)(ad:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ae:bZDI zd zg zgg zrp)(k:bZp zK zL zF zs zA zaz zd zrp)(m:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(af:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(n:cH27 zg zyy zv)(o:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ag:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ai:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ak:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZT zrp zd zg zzm zgg zyy)(ao:bZAU zzm zT zJ zgg zs)(p:bZED zgg zsec)(ap:cH3 zsec zgg zzm zs zT)(aq:bZDR zs zT zzm zph)(ar:bZI zzm zT zJ zgg zph)(au:bZB zL zF zd zzm zyy zT zrp zph)(av:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aw:cH1 zsec zT zzm zph)(ax:bZFS zd zzm)(ay:bZDz zd zF zyy)(r:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:¬(zs>0)):False:=by
 let az:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aA:ℤ:=((zg-zyy)/2)
 exact @uCmG zA zF zJ zK zL zT zaz zd az aA zexc zg zgg zrp zs zsec zv zy zyy
  om125
  om24
  (om40 g)
  (om99 j)
  (om3 a)
  b
  (om14 c)
  d
  (om214 e)
  f
  h
  (om72 i)
  (om95 k)
  (om126 m)
  (om52 n)
  (om197 o)
  (om122 p)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  om8
  om193
  om8
lemma uCmH{c e i j r k f g w B t x u y n p z m A h:ℤ}(D:bZHK j c f k i w)(J:bZKo g u r c f k i B)(r2:bZC3 u h t)(r3:0<=2*c+f)(r4:bZGl g e A c f)(r5:bZDk A)(r6:0<=e)(r7:0<=1+(-1)*e)(r8:0<=u)(r9:0<=y)(K:0<=h)(L:0<=x)(M:0<=n)(N:bZFP j r e p c n)(S:bZEf h g e c f k i j w m)(U:bZIy h g e k i j c f B m)(V:bZE8 t m)(aa:bZGh j r e p c g n k i m h)(ab:bZIY y z)(ac:0<=1+(-1)*f)(ad:bZD7 j r p c g h n k i m x z)(ae:0<=(-1)*p)(af:bZV g)(ag:bZDy w)(ah:bZV c)(ai:bZV t)
 : False:=by
 exact Gap74.uci (jYE c e i j r k f g w B t x u y n p z m A h)
  (b 13 (b 6 (axB 2 (ebD jVzW (q (a (a (a (a (a (a (a jVD5 jVN) (v 4)) jVAI) (v 6)) jVA8) jVSt) jV6)) jVzR) jVWr jVzS) (axF 6 jVBr jVNr jVEl jVCA jVBe jVEc jVCJ)) (b 19 (azE 13 (q jVzT) (q (a (a (a (a jVzU jVSu) (v 3)) jVAJ) jVT)) (q (a (a (a (a (a (a (a (a (a jVAt jVAk) (v 1)) jVEm) jVSu) (v 3)) jVCt) jVAy) jVAF) jVT)) jVmq (q (a (a (a (a (a (a (a (a (a (a jVD0 jVAl) (v 1)) jVcU) jVAI) jVEP) jVAg) jVE) jVSY) jVAz) jVGj)) (q (a jVI2 jVc))) (b 22 (b 20 (l jVP1) jVzV) (axC 22 jVJs (l (o (q jVWH) (q jVJZ))) jVFQ jVFT))))
  (d 22 (s 4 7 5 0x4e4240813) (d 23 (jU 13896081 0x3382e668fe251fe0b8c5cb70e4213fc6fff85d3cc3173ac) (d 24 (uAE 0x247d3) (d 25 (jU 8522002 0x13a0304ec18f4024c4208d3df84ee14c13d) (jU 8522001 0x13a0304ec18f4024c4208d04edfd8537)))))
  (_6 D (_2 J r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 K) (_2 L M) N (_2 S U) V (_2 aa ab) ac (_2 ad ae) (_2 af ag) (_2 ah ai)) (by decide +kernel)
lemma uCfO{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aC:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(j:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(r:bZCI zM zC zd zF zg)(t:bZDO zM zC zK)(u:bZAq zL zF zM zC zd zg)(v:(zy>=0))(a:(zy<=1))(b:(zF>=0))(c:(zF<=1))(w:((8*zzm)>=0))(x:cH4 zd zF zg zM zC zA zaz zT zJ)(y:bZBS zM zC zd zF zg zA zaz zT zJ)(z:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAb zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH9 zs zzm zT zJ zgg zpi zF)(d:(zg>=0))(e:bZGT zgg)(J:cH22 zy zg zF zgg)(K:((((2*zL)+zF)%2)=zF))(L:bZDl zT zK)(M:bZDE zpi zT zJ)(N:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(S:cH32 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(U:bZE9 zg zyy)(V:bZF zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(ac:bZE5 zgg zzm)(ad:bZFn zd zrp)(i:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(k:bZp zK zL zF zs zA zaz zd zrp)(m:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(n:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(o:cH27 zg zyy zv)(p:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ag:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ai:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ak:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZc zrp zd zg zzm zgg zyy)(ao:bZAr zzm zT zJ zgg zs)(q:bZEm zgg zsec)(ap:cH5 zsec zgg zzm zs zT)(aq:bZDR zs zT zzm zph)(ar:bZK zzm zT zJ zgg zph)(au:bZB zL zF zd zzm zyy zT zrp zph)(av:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aw:cH1 zsec zT zzm zph)(ax:bZFS zd zzm)(ay:bZDz zd zF zyy)(s:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:¬(zs>0)):False:=by
 let az:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aA:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zg-zyy)/2)
 exact @uCmH zA zF zJ zK zL zT zaz zd az aA aB zexc zg zgg zrp zs zsec zv zy zyy
  om125
  om242
  om24
  (om40 g)
  (om99 j)
  (om3 a)
  b
  (om14 c)
  d
  (om136 e)
  f
  h
  (om72 i)
  (om95 k)
  (om126 m)
  (om270 n)
  (om52 o)
  (om197 p)
  (om215 q)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  om8
  (by clear*-;omega)
  om8
  om193
lemma uCmI{a m b j d l u k e f n o p q r g h s i t c:ℤ}(v:bZOG d a e k j n)(w:bZC3 q c o)(N:0<=2*a+e)(S:bZGl f b t a e)(U:0<=2*u+m)(V:bZFD u m f b q)(r6:bZDk t)(r7:0<=1+(-1)*b)(r8:0<=r)(r9:0<=c)(x:0<=p)(y:0<=g)(z:bZFP d l b h a g)(A:bZJt c f b a e k j d n i)(B:bZE8 o i)(D:bZGh d l b h a f g k j i c)(J:bZIY r s)(K:0<=1+(-1)*e)(L:bZGW d l h a f c g k j i p s)(M:0<=(-1)*h)
 : False:=by
 exact Gap74.uci (jYG a m b j d l u k e f n o p q r g h s i t c)
  jVzb
  JA
  (_6 v w N (_2 S U) V r6 r7 (_2 r8 r9) x y z (_2 A B) D J K (_2 L M)) (by decide +kernel)
lemma uCfP{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aC:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(f:bZDv zA zaz)(i:bZCO zd zF zy zA zaz)(p:bZDv zM zC)(a:bZCI zM zC zd zF zg)(r:bZDO zM zC zK)(s:bZAq zL zF zM zC zd zg)(t:(zy>=0))(b:(zy<=1))(u:(zF>=0))(c:(zF<=1))(v:((8*zzm)>=0))(w:cH4 zd zF zg zM zC zA zaz zT zJ)(x:bZBS zM zC zd zF zg zA zaz zT zJ)(y:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(z:bZAb zpi zA zaz zM zC zd zF zy)(A:bZD0 zpi zT)(B:cH6 zs zzm zT zJ zgg zpi zF)(D:(zg>=0))(d:bZFk zgg)(J:cH14 zy zg zF zgg)(K:((((2*zL)+zF)%2)=zF))(L:bZDl zT zK)(M:bZDE zpi zT zJ)(N:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(S:cH28 zg zM zC zA zaz zd zgg)(e:(zyy>=0))(U:bZE9 zg zyy)(V:bZ3 zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(g:(zexc>=0))(ac:bZEP zgg zzm)(ad:bZFn zd zrp)(h:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZDI zd zg zgg zrp)(j:bZp zK zL zF zs zA zaz zd zrp)(l:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ag:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(m:cH27 zg zyy zv)(n:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZT zrp zd zg zzm zgg zyy)(ap:bZAU zzm zT zJ zgg zs)(o:bZED zgg zsec)(aq:cH3 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZI zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZFS zd zzm)(az:bZDz zd zF zyy)(q:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(k:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zg-zyy)/2)
 exact @uCmI zA zC zF zJ zK zL zM zT zaz zd aA aB zexc zg zgg zrp zs zsec zv zy zyy
  om326
  om24
  (om40 f)
  (om99 i)
  (om40 p)
  (om71 a)
  (om3 b)
  (om14 c)
  (om214 d)
  e
  g
  (om72 h)
  (om95 j)
  (om327 l)
  (om52 m)
  (om197 n)
  (om122 o)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-k;omega)
lemma uCmJ{a m b j d l u k e f n o p q r g h s i t c:ℤ}(v:bZOG d a e k j n)(w:bZC3 q c o)(N:0<=2*a+e)(S:bZGl f b t a e)(U:0<=2*u+m)(V:bZFD u m f b q)(r6:bZDk t)(r7:0<=1+(-1)*b)(r8:0<=r)(r9:0<=c)(x:0<=p)(y:0<=g)(z:bZFP d l b h a g)(A:bZJt c f b a e k j d n i)(B:bZE8 o i)(D:bZGh d l b h a f g k j i c)(J:bZIY r s)(K:0<=1+(-1)*e)(L:bZGW d l h a f c g k j i p s)(M:0<=(-1)*h)
 : False:=by
 exact Gap74.uci (jYG a m b j d l u k e f n o p q r g h s i t c)
  jVzb
  JA
  (_6 v w N (_2 S U) V r6 r7 (_2 r8 r9) x y z (_2 A B) D J K (_2 L M)) (by decide +kernel)
lemma uCfQ{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aC:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(f:bZDv zA zaz)(i:bZCO zd zF zy zA zaz)(p:bZDv zM zC)(a:bZCI zM zC zd zF zg)(r:bZDO zM zC zK)(s:bZAq zL zF zM zC zd zg)(t:(zy>=0))(b:(zy<=1))(u:(zF>=0))(c:(zF<=1))(v:((8*zzm)>=0))(w:cH4 zd zF zg zM zC zA zaz zT zJ)(x:bZBS zM zC zd zF zg zA zaz zT zJ)(y:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(z:bZAb zpi zA zaz zM zC zd zF zy)(A:bZD0 zpi zT)(B:cH9 zs zzm zT zJ zgg zpi zF)(D:(zg>=0))(d:bZGT zgg)(J:cH22 zy zg zF zgg)(K:((((2*zL)+zF)%2)=zF))(L:bZDl zT zK)(M:bZDE zpi zT zJ)(N:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(S:cH32 zg zM zC zA zaz zd zgg)(e:(zyy>=0))(U:bZE9 zg zyy)(V:bZ3 zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(g:(zexc>=0))(ac:bZE5 zgg zzm)(ad:bZFn zd zrp)(h:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(j:bZp zK zL zF zs zA zaz zd zrp)(l:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ag:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(m:cH27 zg zyy zv)(n:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(o:bZEm zgg zsec)(aq:cH5 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZK zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZFS zd zzm)(az:bZDz zd zF zyy)(q:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(k:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zg-zyy)/2)
 exact @uCmJ zA zC zF zJ zK zL zM zT zaz zd aA aB zexc zg zgg zrp zs zsec zv zy zyy
  om326
  om24
  (om40 f)
  (om99 i)
  (om40 p)
  (om71 a)
  (om3 b)
  (om14 c)
  (om136 d)
  e
  g
  (om72 h)
  (om95 j)
  (om327 l)
  (om52 m)
  (om197 n)
  (om215 o)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-k;omega)
lemma uCmK{e p c x j y k h n f A r B i t D J u w K z L g M:ℤ}(N:bZHK j e n h x A)(S:bZC3 i g r)(r2:0<=D+h+8*M+8*J)(r3:0<=2*e+n)(r4:bZJf f c L e n)(r5:0<=2*k+p)(r6:bZFD k p f c i)(r7:bZOg k p j)(r8:bZDk L)(r9:0<=1+(-1)*c)(U:0<=t)(V:0<=g)(aa:0<=B)(ab:0<=u)(ac:0<=14+6*j+(-4)*y+(-4)*c+(-1)*w+e+3*u)(ad:bZEf g f c e n h x j A z)(ae:bZE8 r z)(af:bZIY t K)(ag:bZBf w D)(ah:(0<=(-1)*y+(-1)*c+16*t+(-1)*h+(-32)*x+(-1)*u\/0<=(-1)*y+(-1)*c+(-1)*f+16*t+(-1)*i+(-1)*h+(-8)*M+(-8)*J))(ai:0<=p)(aj:0<=1+(-1)*n)(ak:bZD8 j y w e f g u h x z B K)(al:0<=(-1)*w)(am:bZV e)(an:(0<=-1+(-3)*i+(-1)*g+(-1)*r+(-4)*f+(-2)*c+2*k\/0<=3*i+g+r+4*f+2*c+(-2)*k))
 : False:=by
 exact Gap74.uci (jYD e p c x j y k h n f A r B i t D J u w K z L g M)
  (b 13 (b 6 (b 3 (efD jVFg (l (q (a (a jVDk jVO) jVAH))) (l (q (a (a (a jVM (v 7)) (m 8 jVU)) jVJ3)))) jVzc) (axF 6 jVNu jVMh jVdq jVCV jVCJ jVCH jVEl)) (axL 13 jVB2 (l (q (a (a (a jVXU jVn) (v 0)) jVFb))) (l (q (a (a (a jVzd (v 4)) jVAA) jVS))) (l jVjc) (l (q (a jVKW jVh))) (l (q (a jVZ jVo))) (l (o (q (a (a (a (a jVWl jVRD) jVF) jVBP) jVg)) (q (a (a (a (a (a jVd4 jVRD) jVk) jVF) jVKM) jVPa)))) jVBr jVCQ (l (q (a (a (a (a jVze jVB7) jVA7) jVAP) jVAs))) (l jVCh) jVFQ (l (o (q (a (a (a (a (a (a jV2 jVFE) jVb) jVJ) jVB9) jV8) jVAx)) (q (a (a (a (a (a jVFX jVO) jVG) jVB0) jV7) jVAy))))))
  (d 19 (d 24 (uD 0x1098a3) (d 25 (jU 7471251 0x6f3141af235c74081c473fe091970428f) (jU 9633939 0x79804c9b521b7737463e372f37f96117c82c2dbd))) (s 1 6 22 0xa08210410408250409202806582490208))
  (_6 N (_2 S r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 U) (_2 V aa) ab (_2 ac ad) ae (_2 af ag) ah (_2 ai aj) (_2 ak al) (_2 am an)) (by decide +kernel)
lemma uCfR{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aD:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(j:bZFT zd zF zy zA zaz)(p:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(t:bZDF zL zF zM zC zd zg)(u:(zy>=0))(c:(zy<=1))(v:(zF>=0))(d:(zF<=1))(w:((8*zzm)>=0))(x:cH12 zd zF zg zM zC zA zaz zT zJ)(y:bZCj zM zC zd zF zg zA zaz zT zJ)(z:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(e:bZFk zgg)(K:cH14 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZGr zT zK)(N:bZDE zpi zT zJ)(S:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(U:cH29 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(V:bZE9 zg zyy)(aa:bZF zK zA zaz zT zJ zd zg zL)(ac:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(ad:bZEP zgg zzm)(ae:bZFn zd zrp)(i:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(k:bZC8 zK zL zF zs zA zaz zd zrp)(m:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ah:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(n:cH27 zg zyy zv)(ai:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(aj:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(o:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(q:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(r:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(s:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zg-zyy)/2);let aC:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmK zA zC zF zJ zK zL zM zT zaz zd aA aB zexc zg zgg aC zph zrp zs zsec zv zy zyy zzm
  om125
  om24
  om494
  (om40 g)
  (om184 j)
  (om40 p)
  (om71 a)
  (om243 b)
  (om3 c)
  (om14 d)
  (om214 e)
  f
  h
  (om72 i)
  (om495 k)
  (om126 m)
  (om52 n)
  (om122 o)
  (om411 q)
  (by clear*-r;omega)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  om8
  (by clear*-;omega)
lemma uCmL{c j e r g s t b h i u v w x y z A B D m n J p K f k:ℤ}(L:bZHK g c h b r u)(M:bZC3 y f v)(r2:0<=(-2)*z+k+2*w)(r3:bZMg A w k)(r4:0<=B+b+8*k+8*D)(r5:0<=2*c+h)(r6:bZJf i e K c h)(r7:0<=2*t+j)(r8:bZFD t j i e y)(r9:bZOg t j g)(N:bZDk K)(S:0<=1+(-1)*e)(U:0<=z)(V:0<=3+b+2*g)(aa:0<=f)(ab:0<=x)(ac:0<=m)(ad:bZEf f i e c h b r g u p)(ae:bZE8 v p)(af:bZBf J A)(ag:bZBf n B)(ah:(0<=(-1)*s+(-1)*e+8*k+(-1)*b+(-1)*m\/0<=(-1)*s+(-1)*e+(-1)*i+(-1)*f+(-1)*b+(-8)*D))(ai:0<=j)(aj:0<=1+(-1)*h)(ak:bZD8 g s n c i f m b r p x J)(al:0<=(-1)*n)(am:bZV c)
 : False:=by
 exact Gap74.uci (jYB c j e r g s t b h i u v w x y z A B D m n J p K f k)
  (efb jVFg jVXV (l jVzf) (l (q (a (a jVc jVLS) jVdK))) (l (q (a (a jVd3 jVID) jVH5))) jVCK (l jVmr) jVGt jVGx jVMh jVJp jVCV jVCY jVN3 jVB5 jVCA jVBe jVXW jVMP (l (q (a jVW jVr))) (l (q (a jVS jVg))) (l (o (q (a (a (a jVWl jVID) jVF) jVi)) (q (a (a (a jVd4 jVp) jVF) jVIB)))) jVBr jVCQ (l (q jVzi)) (l jVDa) jVFQ)
  (d 21 (d 26 (uD 0x1098a5) (jU 8489237 0x702e6bcf8c607dc671fec1800087c3f98c)) (d 26 (uD 0x1098a5) (jU 8487065 0x704e6f39ce319ce05eff3101f00224639c3f98c)))
  (_6 L (_2 M r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 N) (_2 S U) V (_2 aa ab) (_2 ac ad) (_2 ae af) ag (_2 ah ai) (_2 aj ak) (_2 al am)) (by decide +kernel)
lemma uCfS{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aG:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(h:bZDv zA zaz)(k:bZFT zd zF zy zA zaz)(o:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(t:bZDF zL zF zM zC zd zg)(u:(zy>=0))(c:(zy<=1))(v:(zF>=0))(d:(zF<=1))(w:((8*zzm)>=0))(x:cH12 zd zF zg zM zC zA zaz zT zJ)(y:bZCj zM zC zd zF zg zA zaz zT zJ)(z:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH9 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(e:bZGT zgg)(K:cH22 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(f:bZGr zT zK)(M:bZDE zpi zT zJ)(N:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(S:cH33 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(U:bZE9 zg zyy)(V:bZF zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ac:bZE5 zgg zzm)(ad:bZFn zd zrp)(j:bZET zrp zd)(ae:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(ag:bZC8 zK zL zF zs zA zaz zd zrp)(m:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ah:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(n:cH27 zg zyy zv)(ai:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(aj:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZc zrp zd zg zzm zgg zyy)(ar:bZAr zzm zT zJ zgg zs)(au:bZEm zgg zsec)(p:cH5 zsec zgg zzm zs zT)(q:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(r:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(s:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:¬(zs>0)):False:=by
 let aB:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2);let aA:ℤ:=((8*1+16*zgg-8*zzm)/16);let aD:ℤ:=((-zs-zT-8*zzm)/16);let aE:ℤ:=(max (16*aA+16*zzm) (16*aD+16*zzm));let aF:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmL zA zC zF zJ zK zL zM zT zaz zd aB aC aA zexc zg zgg aE aF zph zrp zs zsec zv zy zyy zzm
  om125
  om24
  om292
  om293
  om494
  (om40 h)
  (om184 k)
  (om40 o)
  (om71 a)
  (om243 b)
  (om3 c)
  (om14 d)
  (om136 e)
  (om328 f)
  g
  i
  (om72 j)
  (om126 m)
  (om52 n)
  (om294 p)
  (om411 q)
  (by clear*-r;omega)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  om8
lemma uCmM{a o e g h m w i c d p q r s n t k l u j v f:ℤ}(x:bZHK h a c i g p)(y:bZKo d n m a c i g q)(U:bZC3 n f r)(r3:0<=2*a+c)(r4:bZJf d e v a c)(r5:0<=2*w+o)(r6:bZFD w o d e n)(r7:bZDk v)(r8:0<=t)(r9:0<=f)(z:0<=s)(A:0<=k)(B:bZNZ h m e l a k)(D:bZEf f d e a c i g h p j)(J:bZIy f d e i g h a c q j)(K:bZE8 r j)(L:bZJ1 h m e l a d k i g j f)(M:bZIY t u)(N:0<=1+(-1)*c)(S:bZD8 h m l a d f k i g j s u)(V:0<=(-1)*l)(aa:bZV a)
 : False:=by
 exact Gap74.uci (jYC a o e g h m w i c d p q r s n t k l u j v f)
  (b 11 jVzj jVzn)
  JB
  (_6 x y U (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 z) A B D (_2 J K) L (_2 M N) S (_2 V aa)) (by decide +kernel)
lemma uCfT{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aD:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(e:bZDv zA zaz)(h:bZFT zd zF zy zA zaz)(p:bZDv zM zC)(a:bZCI zM zC zd zF zg)(r:bZGP zM zC zK)(s:bZDF zL zF zM zC zd zg)(t:(zy>=0))(b:(zy<=1))(u:(zF>=0))(v:(zF<=1))(w:((8*zzm)>=0))(x:cH12 zd zF zg zM zC zA zaz zT zJ)(y:bZCj zM zC zd zF zg zA zaz zT zJ)(z:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(c:bZFk zgg)(K:cH14 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZGr zT zK)(N:bZDE zpi zT zJ)(S:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(U:cH29 zg zM zC zA zaz zd zgg)(d:(zyy>=0))(V:bZE9 zg zyy)(aa:bZF zK zA zaz zT zJ zd zg zL)(ac:bZA zd zF zg zT zA zaz zJ zyy zL)(f:(zexc>=0))(ad:bZEP zgg zzm)(ae:bZFn zd zrp)(g:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(i:bZC9 zK zL zF zs zA zaz zd zrp)(k:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(l:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(m:cH27 zg zyy zv)(ah:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(n:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZT zrp zd zg zzm zgg zyy)(ap:bZAU zzm zT zJ zgg zs)(o:bZED zgg zsec)(aq:cH3 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZI zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(q:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(j:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2)
 exact @uCmM zA zC zF zJ zK zL zM zT zaz zd aA aB aC zexc zg zgg zrp zs zsec zv zy zyy
  om125
  om242
  om24
  (om40 e)
  (om184 h)
  (om40 p)
  (om71 a)
  (om3 b)
  (om214 c)
  d
  f
  (om72 g)
  (om362 i)
  (om126 k)
  (om270 l)
  (om52 m)
  (om363 n)
  (om122 o)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-j;omega)
  om8
lemma uCmN{a o e g h m w i c d p q r s n t k l u j v f:ℤ}(x:bZHK h a c i g p)(y:bZKo d n m a c i g q)(U:bZC3 n f r)(r3:0<=2*a+c)(r4:bZJf d e v a c)(r5:0<=2*w+o)(r6:bZFD w o d e n)(r7:bZDk v)(r8:0<=t)(r9:0<=f)(z:0<=s)(A:0<=k)(B:bZNZ h m e l a k)(D:bZEf f d e a c i g h p j)(J:bZIy f d e i g h a c q j)(K:bZE8 r j)(L:bZJ1 h m e l a d k i g j f)(M:bZIY t u)(N:0<=1+(-1)*c)(S:bZD8 h m l a d f k i g j s u)(V:0<=(-1)*l)(aa:bZV a)
 : False:=by
 exact Gap74.uci (jYC a o e g h m w i c d p q r s n t k l u j v f)
  (b 11 jVzj jVzn)
  JB
  (_6 x y U (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 z) A B D (_2 J K) L (_2 M N) S (_2 V aa)) (by decide +kernel)
lemma uCfU{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aD:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(e:bZDv zA zaz)(h:bZFT zd zF zy zA zaz)(p:bZDv zM zC)(a:bZCI zM zC zd zF zg)(r:bZGP zM zC zK)(s:bZDF zL zF zM zC zd zg)(t:(zy>=0))(b:(zy<=1))(u:(zF>=0))(v:(zF<=1))(w:((8*zzm)>=0))(x:cH12 zd zF zg zM zC zA zaz zT zJ)(y:bZCj zM zC zd zF zg zA zaz zT zJ)(z:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH9 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(c:bZGT zgg)(K:cH22 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZGr zT zK)(N:bZDE zpi zT zJ)(S:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(U:cH33 zg zM zC zA zaz zd zgg)(d:(zyy>=0))(V:bZE9 zg zyy)(aa:bZF zK zA zaz zT zJ zd zg zL)(ac:bZA zd zF zg zT zA zaz zJ zyy zL)(f:(zexc>=0))(ad:bZE5 zgg zzm)(ae:bZFn zd zrp)(g:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZEA zd zg zgg zrp)(i:bZC9 zK zL zF zs zA zaz zd zrp)(k:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(l:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(m:cH27 zg zyy zv)(ah:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(n:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(o:bZEm zgg zsec)(aq:cH5 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZK zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(q:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(j:¬(zs>0)):False:=by
 let aA:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aB:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2)
 exact @uCmN zA zC zF zJ zK zL zM zT zaz zd aA aB aC zexc zg zgg zrp zs zsec zv zy zyy
  om125
  om242
  om24
  (om40 e)
  (om184 h)
  (om40 p)
  (om71 a)
  (om3 b)
  (om136 c)
  d
  f
  (om72 g)
  (om362 i)
  (om126 k)
  (om270 l)
  (om52 m)
  (om363 n)
  (om215 o)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-j;omega)
  om8
private def bKA:=tree85 d (fun i=>[JC,JD,JE].getD i JC) (fun i=>[(uO),((fun t=>jU (t%268435456) (t >>> 28))),(uAI),(s 3 17 21),(uab)].getD i (uO)) (uO) 6 2 3
lemma uCmO{d g e f p u h c j b D y J r k w K z A s n L t x i B:ℤ}(M:0<=w+(-8)*h+(-4)*g)(N:0<=w+(-4)*h+(-2)*g+(-4)*d+(-2)*j+4*b+2*e+x)(r2:bZJQ w h g d j b e x)(r3:bZJh K d j w)(r4:0<=z+16*k+c)(r5:bZFh z B c f k)(r6:bZHK p d j c f D)(r7:bZC3 r i y)(r8:0<=2*d+j)(r9:bZGl b e x d j)(S:0<=2*h+g)(U:bZDk x)(V:0<=e)(aa:0<=1+(-1)*e)(ab:0<=B)(ac:bZAt A K)(ad:bZHR A c)(ae:bZBI n z)(af:0<=k)(ag:0<=1+A+4*c+128*f)(ah:bZMR r h g d j b k)(ai:0<=i)(aj:bZHn b r u c e f i)(ak:0<=J)(al:bZAt b s)(am:0<=s)(an:bZFP p u e n d s)(ao:bZEf i b e d j c f p D t)(ap:bZE8 y t)(aq:bZGh p u e n d b s c f t i)(ar:bZFj p u e n d b i c f t)(au:0<=161*p+(-26)*u+(-13)*e+(-94)*n+42*d+34*b+34*i+18*s+(-3)*c+(-96)*f+17*t)(av:bZIY k L)(aw:0<=b+16*B)(ax:0<=2*b+e+2*i)(ay:0<=1+(-1)*j)(az:bZD7 p u n d b i s c f t J L)(aA:0<=-1+n)(aB:bZKX h g b e r)(aC:(0<=-1+(-1)*c+(-32)*f+(-2)*h+(-1)*g\/0<=c+32*f+2*h+g))(aD:bZa k)(aE:bZV y)(aF:bZV d)(aG:(0<=-1+(-1)*c+(-2)*h+(-1)*g\/0<=c+2*h+g))(aH:(0<=(-1)*b+(-1)*r+12*k\/0<=-1+b+r+(-12)*k))
 : False:=by
 exact Gap74.uci (jYB d g e f p u h c j b D y J r k w K z A s n L t x i B)
  (eft (l jVvy) (l jVzo) (l (o jVvz (q (a jVkt jVR)))) (l jVku) (l (q (a (a jVT jVRD) (v 7)))) (l (o (q jVzp) jVzq)) jVFg (l jVzr) jVCK jVPm jVGt jVJp jVCD jVCV jVBv (l (q jVQT)) (l (q (a jVGr jVEP))) jVk1 jVCJ (l (q (a (a jVGr jVEP) jVSv))) (l jVzs) jVB5 (l (o (q jVzt) (q (a jVXZ jVp)))) jVEl jVPq jVBe jVMc jVXW jVMP (l (q jVmu)) jVfW (l (q (a (a (a (a (a (a (a (a (a (a (m 161 (v 4)) (m (-26) (v 5))) (m (-13) (v 2))) (m (-94) jVS)) (m 42 (v 0))) (m 34 (v 9))) (m 34 jVf)) (m 18 jVh)) jVCF) jVDF) (m 17 jVO)))) jVfX jVXa jVfY jVCQ (l (q (a (a jVzu jVAP) jVA6))) jVKc jVeL (l (o (q (a (a (a jVK3 jVBP) jVAy) jVe)) (q (a (a (a (v 7) jVB7) jVAx) (v 1))))) jVEh jVCb jVFQ (l (o jVwB jVwC)) (l (o (q (a (a jVC jVk) (m 12 jVK))) (q (a (a jVER jVL) (m (-12) jVK))))))
  (bKA 0x88506514aa2cad1ecbe214d8533266f742fd5835851370be53c38c8fbb8b8cca3ee1ace109717094d00038280480858421785c4c020f11fdac23e20c16f0b791049fc1d81371e8315bc2de8394465c553d42089ea0acc062d70c3adaf300e689c57e11f1279daf057913d6077f02a2e59c2ce722679bd55f80a8bb59c55b351808ac48c8c67d6b141771bfcd0f9c3eac631d081f7188acf520631ac20626542d3c4233936303d185b02ab69000402e152b636896128808da712150365c2ce48543f3e54423df94f780bcfa378ab4a08df8038c0f8f7c86e1f31198c11bf9e3dfc139ba7313997b947efc86e04e6e7398dca33fc08ac4cc0ca7d6a961624712c3381abe52326c24f40ce1b093c093ce729205c49be2591764813109bea591707809086a008c0a27e43067b616860ed3228a0b2eef2ee003a000c89da6178555630cbb8480c556347eab061e04441da60bc283f568b2fc8a8422b017273df11bafbf300e6cbc78e1cf349e7bf365e57f3d21fc1283a501280c67bdff365e3c7025077280bfe65781158919190fa55ac2c40b0e0824b8a8b70265ba408c93dd1ba2b403a702b182229b78704452eb2647044408a0e40117134f2c4731594985b8132dd2044b032add1ba2b42c809bdce3c383d2d38c2ca0e170d41195118f95586af93624e126066a4e406586a4e64e1ce82e29bf97305c0742474c66026fb7327407441c9232c269f52b585ba79c39a4ea55106f11fc500b2a7437c5bb4f14a347768f96bca01d1e4b7c4ea37c280b0f5099513cf9516eac79c24caf3c006ee2c1b20d900f8f3dc35950bf8227744e25d3807300eae2c089ddcba71158914144f0c1293f7184c164f13a0c3e472389cfe4c13fc10e9811fc699d8874c0c930051808b87e78817c81439108dc156246446f000c80f102c8f9246446f655846ff9ddc9560a87fb6305588817bddc956055907ac08c0be7a8593a822fd1858710a080d8116518bc1c3433408b19a3ee8b85e0e6e5859850a0747d23e5f8d40800c09c072490268d8d74d8041fd707191940b0f1ab7f84c2a0480616624900581f24490e48a3df99cf2298109bb9d709391940f8f93232b202202976acc8c93c33c19c8a424fcc0f1e1e5c5462424fdcf91f86784615ff88a71ce2e8fc3c64539ae82e850d50998160f5872c102e49c19cb278c071b0e793c93c73cd5c169e56093fe128e6ac128fcdba467187189473560560a1ca132e2c9ee58205c93833964f180e361cf279278e78c39eb8ac03ffc251cd58339f9b748ce30e319ce73c560560a1ca13302d1e37563ce12626c8f3c006f8b06c93e479ec25d479ff089dd09753e1fe01c80eb8b044ee84bae1ea0228291f9e2018e49)
  (_6 (_2 M N) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 S) (_2 U V) (_q aa ab ac) (_q ad ae af) (_q ag ah ai) (_2 aj ak) (_q al am an) (_q ao ap aq) (_q ar au av) (_q aw ax ay) (_q az aA aB) (_q aC aD aE) (_q aF aG aH)) (by decide +kernel)
lemma uCfV{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aG:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(q:bZCO zd zF zy zA zaz)(A:bZDv zM zC)(J:bZCI zM zC zd zF zg)(L:bZDO zM zC zK)(M:bZAq zL zF zM zC zd zg)(N:(zy>=0))(a:(zy<=1))(b:(zF>=0))(c:(zF<=1))(d:((8*zzm)>=0))(S:cH4 zd zF zg zM zC zA zaz zT zJ)(U:bZBS zM zC zd zF zg zA zaz zT zJ)(V:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(e:bZAJ zpi zA zaz zM zC zd zF zy)(f:bZD0 zpi zT)(g:cH6 zs zzm zT zJ zgg zpi zF)(aa:(zg>=0))(h:bZFk zgg)(ac:cH35 zy zg zF zgg)(ad:((((2*zL)+zF)%2)=zF))(ae:bZDl zT zK)(i:bZIv zpi zT zJ)(af:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(j:cH36 zg zM zC zA zaz zd zgg)(k:(zyy>=0))(ag:bZE9 zg zyy)(ah:bZF zK zA zaz zT zJ zd zg zL)(l:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ai:bZEP zgg zzm)(o:bZFn zd zrp)(p:bZET zrp zd)(aj:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ak:bZDI zd zg zgg zrp)(r:bZp zK zL zF zs zA zaz zd zrp)(u:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(al:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(w:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(x:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(y:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZT zrp zd zg zzm zgg zyy)(au:bZAU zzm zT zJ zgg zs)(z:bZED zgg zsec)(av:cH3 zsec zgg zzm zs zT)(aw:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(B:bZFS zd zzm)(D:bZJi zd zF zyy)(K:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(s:zs>0)(t:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aB:ℤ:=(max (8*zM+4*zC+4*0-0) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aE:ℤ:=(max (2*zA+zaz+3*0) (aB));let aF:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aC:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2)
 exact @uCmO zA zC zF zJ zK zL zM zT zaz zd aC aD zexc zg zgg aB aE aF zpi zrp zs zsec zv zy zyy zzm
  om482
  om733
  om483
  om484
  om612
  om223
  om125
  om24
  (om40 m)
  (om99 q)
  (om40 A)
  (om3 a)
  b
  (om14 c)
  (om127 d)
  (om488 e)
  (om12 f)
  (om224 g)
  (om214 h)
  (by clear*-i;omega)
  (by clear*-j;omega)
  k
  (om496 l)
  n
  (om110 o)
  (om72 p)
  (om95 r)
  (om126 u)
  (om52 v)
  (om197 w)
  (om202 x)
  (by clear*-y;omega)
  (om122 z)
  (om225 B)
  (om412 D)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  (by clear*-;omega)
  om18
  om193
  om8
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCmP{i r e g n w x h p c D s y J K j m L M z A t B u f k:ℤ}(N:bZDK L x r c e j)(S:0<=z+8*k+h+32*g)(r2:bZG9 z k h g m)(r3:bZHK n i p h g D)(r4:bZC3 j f s)(r5:bZDj g y)(r6:bZAf g y)(r7:0<=(-2)*m+k+2*J)(r8:bZMg M J k)(r9:0<=2*i+p)(U:0<=2*x+r)(V:bZMm w e L)(aa:0<=1+(-1)*e)(ab:0<=k)(ac:bZBI t z)(ad:0<=j)(ae:0<=m)(af:0<=h+2*n)(ag:(0<=(-1)*j\/0<=32+(-2)*x+(-1)*r+2*i+p+2*c+64*m))(ah:0<=f)(ai:bZMN j g f c e h w)(aj:0<=K)(ak:bZAt c A)(al:0<=A)(am:bZEf f c e i p h g n D u)(an:bZE8 s u)(ao:bZFj n w e t i c f h g u)(ap:bZIY m B)(aq:bZBf B M)(ar:0<=c+16*k)(au:0<=2*c+e+2*f)(av:0<=1+(-1)*p)(aw:bZD7 n w t i c f A h g u K B)(ax:0<=-1+t)(ay:bZKX x r c e j)(az:bZCu c f)(aA:(0<=-1+(-2)*f+(-1)*s+(-2)*c+(-1)*e\/0<=2*f+s+2*c+e))(aB:bZV i)(aC:bZa y)
 : False:=by
 exact Gap74.uci (jYB i r e g n w x h p c D s y J K j m L M z A t B u f k)
  (b 19 (b 9 (efJ jVNs (l (q (a (a (a jVh jVID) (v 7)) jVB7))) (l (o (q jVzv) jVzw)) jVFg (l (q (a jVdj jVAH))) (l (q (a (v 3) jVAP))) (l (q (a jVMe jVAL))) (l (q (a (a jVAn jVv) jVAT))) (l (q (a (a jVZ jVI2) jVdK)))) (b 14 (axC 9 jVCK jVGt jVSO jVmv) (axD 14 (l jVkw) jVCY jVCP jVFy (l (o jVED (q (a (a jVmw jV6) jVVX))))))) (b 29 (axI 19 jVB5 (l (o jVzx (q jVSP))) jVCJ jVNn jVB1 (l (q (a jVms jVU))) jVM4 (l (q jVzy)) (l (q (a jVEa jVO))) (l (q (a jVO jVn)))) (axI 29 jVXa jVfY jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVGu jVGG) jVAN) jVB9) jVGF) jVA7) (v 7)) jVB7) jVA2) jVAi) jVA4))) jVPu jVeM (l (o (q (a jVDq jVp)) (q jVRS))) (l (o (q (a (a (a (a jV2 jVBN) jVJ) jVAF) jVH)) (q (a (a (a jVBS jVG) jV6) (v 2))))) jVFQ jVCd)))
  (d 14 (uO 0xcae) (d 2 (d 35 (uD 0x1118ac) (d 0 (d 36 JF (jU 12816790 0x3d0109d124193084114401184849d093ce4fe4210d3926441041fa11865c8)) (d 36 JF (jU 12816791 0x1f8641c8583704c5c0160346020125437686ee7bbf1c0caab14c058beb91ca6b0)))) (d 36 JF (d 0 (d 20 (jU 9535766 0xad8658eb9e78611e27f0005d2196381fe841758) (jU 8456470 0x1134d5133c44f27ec16c23cc1fd4405b8)) (d 20 (jU 11700503 0x7358b1c24badcee771e24ee3ffb04766166b2e0bfdb9827862c) (d 35 (uD 0x1118ac) (d 37 (uD 0x115aa9) (d 38 (jU 10619162 0xbfb4c8536563564334f4318f48bec14b120ccd06f85fb90c052e0) (d 18 (jU 9570586 0x2fe9553479511ce491c12c931f7c13e920dc909f65f84738e0) (jU 10684698 0x1ffb7548db514dd53233dcdc8c4c88dd45395f912d300dc6fecff9323053bb4))))))))))
  (_6 (_2 N S) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 U) (_q V aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_q aj ak al) (_2 am an) (_q ao ap aq) (_2 ar au) (_q av aw ax) (_2 ay az) (_q aA aB aC)) (by decide +kernel)
lemma uCfW{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aI:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(u:bZDv zM zC)(y:bZCI zM zC zd zF zg)(A:bZDO zM zC zK)(a:bZAq zL zF zM zC zd zg)(B:(zy>=0))(D:(zy<=1))(J:(zF>=0))(b:(zF<=1))(c:((8*zzm)>=0))(K:cH4 zd zF zg zM zC zA zaz zT zJ)(L:bZBS zM zC zd zF zg zA zaz zT zJ)(M:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(N:bZAJ zpi zA zaz zM zC zd zF zy)(S:bZD0 zpi zT)(d:cH9 zs zzm zT zJ zgg zpi zF)(e:(zg>=0))(f:bZGT zgg)(U:cH42 zy zg zF zgg)(V:((((2*zL)+zF)%2)=zF))(g:bZDl zT zK)(aa:bZIv zpi zT zJ)(ac:bZFY zd zF zg zA zaz zT zJ zM zC zgg)(h:cH43 zg zM zC zA zaz zd zgg)(i:(zyy>=0))(ad:bZE9 zg zyy)(ae:bZF zK zA zaz zT zJ zd zg zL)(j:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(af:bZE5 zgg zzm)(m:bZFn zd zrp)(n:bZET zrp zd)(ag:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZEA zd zg zgg zrp)(ai:bZp zK zL zF zs zA zaz zd zrp)(q:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(r:cH27 zg zyy zv)(ak:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(s:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZc zrp zd zg zzm zgg zyy)(au:bZAr zzm zT zJ zgg zs)(t:bZEm zgg zsec)(v:cH5 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZK zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(w:bZFS zd zzm)(x:bZJi zd zF zyy)(z:cH25 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(o:zs>0)(p:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aG:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aH:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aB:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2);let aD:ℤ:=((32*zJ)/64);let aA:ℤ:=((8*1+16*zgg-8*zzm)/16);let aE:ℤ:=((-zs-zT-8*zzm)/16);let aF:ℤ:=(max (16*aA+16*zzm) (16*aE+16*zzm))
 exact @uCmP zA zC zF zJ zK zL zM zT zaz zd aB aC aD aA zexc zg zgg aG aF aH zrp zs zsec zv zyy zzm
  om124
  om613
  om329
  om125
  om24
  (by clear*-;omega)
  (by clear*-;omega)
  om292
  om293
  (om40 k)
  (om40 u)
  (om179 a)
  (om14 b)
  (om127 c)
  (om330 d)
  e
  (om136 f)
  (om166 g)
  (by clear*-h;omega)
  i
  (om331 j)
  l
  (om110 m)
  (om72 n)
  (om126 q)
  (om52 r)
  (om202 s)
  (om215 t)
  (om294 v)
  (om225 w)
  (om412 x)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  om154
  (by clear*-;omega)
  om8
  (by clear*-;omega)
private def bKB:=tree85 d (fun _=>JG) (fun i=>[(uDf),((fun t=>jU (t%268435456) (t >>> 28))),(uLG)].getD i (uDf)) (uDf) 6 1 2
lemma uCmQ{b p d f g n s e h c J K z L M t w N y S A B r j D k x i u:ℤ}(U:0<=1+y+(-8)*s+(-4)*p)(V:0<=y+(-4)*s+(-2)*p+(-4)*b+(-2)*h+4*c+2*d+x)(r2:bZIE y s p b h c d x)(r3:bZJh S b h y)(r4:bZHK g b h e f J)(r5:bZKo c t n b h e f K)(r6:bZC3 t i z)(r7:bZFt N e u A)(r8:bZAf A L)(r9:0<=2*b+h)(aa:bZGl c d x b h)(ab:bZKI s p g)(ac:0<=x)(ad:bZDk x)(ae:0<=d)(af:0<=1+(-1)*d)(ag:0<=u)(ah:bZAt B S)(ai:bZHR B e)(aj:0<=t)(ak:0<=w)(al:0<=e+2*g)(am:0<=B+4*e+128*f)(an:bZOb t s p b h c w)(ao:0<=i)(ap:bZHn c t n e d f i)(aq:0<=M)(ar:bZAt c r)(au:0<=r)(av:bZFP g n d j b r)(aw:bZEf i c d b h e f g J k)(ax:bZIy i c d e f g b h K k)(ay:bZE8 z k)(az:bZGh g n d j b c r e f k i)(aA:bZLc g n d j b c i r e f k)(aB:bZFj g n d j b c i e f k)(aC:bZIj g n d j b c i r e f k)(aD:bZIY w D)(aE:bZAt j N)(aF:bZPY A f u w)(aG:bZMg D L u)(aH:0<=c+16*u)(aI:0<=p)(aJ:0<=1+(-1)*h)(aK:bZD7 g n j b c i r e f k M D)(aL:0<=-1+j)(aM:bZKX s p c d t)(aN:bZa f)(aO:bZa d)(aP:bZa w)(aQ:bZa u)(aR:bZV z)(aS:bZa s)
 : False:=by
 exact Gap74.uci (jYJ b p d f g n s e h c J K z L M t w N y S A B r j D k x i u)
  (ef1 (l jVmx) (l (q (a (a (a (a (a (a (a jVZ jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVV))) (l jVmy) (l jVmz) jVFg (l (q (a jVzz jVAH))) (l jVz0) (l (o jVCk (q (a (a jVSS jVbU) jVKe)))) (l (q (a jVIr jVAT))) jVCK (l (q jVz1)) jVFf jVCT jVL6 jVCD jVCV jVC4 (l (q jVd5)) (l jVm0) jVCY jVCP jVFy (l (q (a (a jVW jVEP) jVSv))) (l jVz2) jVCR (l (o (q (a (a (a (a jVC jVo) jVE) jVF) jVH)) (q (a jVXZ jVm)))) jVCJ (l jVm2) jVCH jVfZ (l (q jVz4)) (l (q (a (a (a (a (a (a (a (a (a jVBt jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAD) jVv))) (l jVk4) (l jVz5) (l (q jVz6)) (l (q jVz7)) (l (q (a (a (a (a (a (a (a (a jVXb (m (-44) jVU)) jVN4) jVIO) jVSa) jVVI) jVF) jVBP) jVIk))) (l (q (a jVEa jVf))) (l (q (a jVR jVT))) (l (o (q (a jVS jVBC)) (q (a (a jVu jVS) jVAn)))) (l (q (a (a jVf jVI2) (m (-16) jVu)))) (l (q (a (v 9) (m 16 jVu)))) jVBr jVCQ (l jVz8) (l jVKq) jVeM jVHG jVIL jVEI (l jVcG) jVDM (l jVQ8))
  (bKB 0x732bc1824e123fd24193c25f128049d029e12093a0939cc733d73f5685a51938bc07852ac2168b65680d3919813de5bffd2706724b212fe25c024fa074f0e4127d049f39e39e7a4ffab70b72692605d00e02975870b716f2b701e923322ebe7297f879987c20ec63fc63c043f80dbe7c05eaef210fe63e035ffb9ff4b605b14fcb5e9af173963c73e02f25b02d907a808d0c6fe1fe3336f11cc12fb7c2ffe9f3037cf71f23cdf2bc05ff51d498267375371fc1bfe9f33d4982650e4091a155f3a47fa4832784be250093a053c241274127398e67ae7ead0b4a32711c1a8a55842d3c34e46584a78b7ffa4e0ce496425fc4b8049f40e9e1c824fa093e73c73cf49ff56e16e4d24c08c033052eb0e16e787a48cb8b0f5c1824e2f9bfc26d8e1d8597833fb2f9bf017cdcb2f9007905789b7a27f82ff9b2f99b794a918bf7f92a4c9b6a06e817cdc9b7a4a905ad9104013681191cde7015c98597997e097027e31f4727013df9719ff382bf8aae84b9f4e11220145023221be768277cf3ff86f2e708b13b467fccf8e78019fbf4670673cf3bf0a702e267fe1725780da0dacf8dfa1701720e4919a16df7d317f8590c2e173917e045cbd2bcebc6bc5e5f0f8a063bfaa8287038ef81ca08b979540a0a1a71334293f06b992d885ad86dd837b97b19f63f9ec71b77202f56c744870ddf3b7706571d1f06dd05fc4cbf8f8064fb1c5b1d17f017f108348cc0d2fc424ff1749999308e4ac8afe2b8093c0344633cfaf212795e02ff4993263d512a09c2ae33d1302641a823322abf237ef30e1c2835bf06e7a7e8c19f3e0c22688c097020c8dcf48110697cda23fcbff8de5ce11623e19e73fe67c73c00cfdfa3381f8138e79df845817262e4e76f3e37e85c05c83124664567be7ccfe461c38c4f36fdb1e979de378f05f0c42505797e318f67408284944cc07ef42dcd2a1e017008054e54ff29e2e24089e87dc4dc44848141c4d67e2cc9c5f1d1a78185e38838a0d49198155e42069c8a3f8988e4c2e20813c8a3e0228cb8c8129bd26e3371890c4860131e3945cd7f3944b345014a50228e7a43941ca420a233231bda88b092064ac158f96224c80a6c2608080930e61cc6b850327f94132a24aac5308500a0831046644f790d3a51fe39640b093819ce4a3f4a31278c0394c3a527893c39e3572d385606de7f52b0336eb0ce394618729580ac1441626606178ac580900c2d4b5f9ac49201304e48921c8d43f04064fe404dae30eb0c120081059c8cc08ef9d31bf81c80467c5c41027931be026365c64094de93719b8c4862430738c64b1c7f6324b322b2e098dcf48c640ac056222a233232bea0e3f2e21023fb87f77c3eed718c094bd23170a18b8c90c90c15cab4771fd6ad3840b1f76af49568100100c39426645e7869c12f7ff864cb08cf19f8cc04bc06b843dce425e674f2feb60d8ab4e30c859a0878d84623c061c8cb898f2d67f0d28bde14c81d2c745f3a28a66408a5064769a66699882614194f058f3f93c12864502632ba2850647684f013c2115811a19df7977fc90f71b3b7e6c37ddb131c6314c437db8991256161dab706d898e31616284984cc888f17ff8a195ec1667903f10317b804cf1fcc4ea0717b881c0fe2875fdfd3c81e45df5edb28181fcc4e0f207920e51199179e391fe356253127833d8e0fce0c024fd03d61ec127e824fce7c61e5403047f94028f930d1861933c18c3d280140420a0232313c2104e33d61c520a7e62c462c5f0458b38a640b698b64df601262b200a0c38a6288618b64e5478a7f4a201876db0ed08b16316c9bec30ec30ed08b48cd8f0fd5c4a7127c19f2e0c9c1fce0e024fe81f587d849fd093f9cfc61f22c4c9ffd39e14090fa453214c1231e0e30fa502140a105811a1a1f39b98760987a23f02238ee80c7b781903a5dc7869a6fec40964e111e6f12c3c3904848447af5f12a812c9d3f3a7ff069fe4aa900a00ce01e1340272b12aa184d3aa9955f8c26061046d271a7fcd0023687883090b0c0f26fa7014e43)
  (_6 (_q U V r2) (_q r3 r4 r5) (_q r6 r7 r8) (_4 r9 aa ab ac) (_q ad ae af) (_q ag ah ai) (_q aj ak al) (_4 am an ao ap) (_q aq ar au) (_q av aw ax) (_q ay az aA) (_4 aB aC aD aE) (_q aF aG aH) (_4 aI aJ aK aL) (_q aM aN aO) (_4 aP aQ aR aS)) (by decide +kernel)
lemma uCfX{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aH:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(p:bZDv zA zaz)(t:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(U:bZCI zM zC zd zF zg)(a:bZDO zM zC zK)(aa:bZAq zL zF zM zC zd zg)(b:(zy>=0))(c:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(ac:cH4 zd zF zg zM zC zA zaz zT zJ)(ad:bZBS zM zC zd zF zg zA zaz zT zJ)(ae:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(g:bZAb zpi zA zaz zM zC zd zF zy)(h:bZD0 zpi zT)(af:cH6 zs zzm zT zJ zgg zpi zF)(i:(zg>=0))(j:bZFk zgg)(ag:cH14 zy zg zF zgg)(ah:((((2*zL)+zF)%2)=zF))(k:bZDl zT zK)(l:bZDE zpi zT zJ)(ai:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(m:cH28 zg zM zC zA zaz zd zgg)(n:(zyy>=0))(aj:bZE9 zg zyy)(ak:bZF zK zA zaz zT zJ zd zg zL)(o:bZA zd zF zg zT zA zaz zJ zyy zL)(q:(zexc>=0))(al:bZEP zgg zzm)(r:bZFn zd zrp)(s:bZET zrp zd)(am:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(an:bZDI zd zg zgg zrp)(u:bZp zK zL zF zs zA zaz zd zrp)(x:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(y:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(z:cH27 zg zyy zv)(A:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(B:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(D:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(J:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(K:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(L:bZDR zs zT zzm zph)(M:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(N:cH1 zsec zT zzm zph)(S:bZFS zd zzm)(az:bZDz zd zF zyy)(V:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(v:zs>0)(w:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aA:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aG:ℤ:=(max (2*zA+zaz+3*0) (aA));let aB:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2);let aF:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aE:ℤ:=((8*zph)/16)
 exact @uCmQ zA zC zF zJ zK zL zM zT zaz zd aB aC aD aE zexc zg zgg aF aA aG zph zpi zrp zs zsec zv zy zyy zzm
  om413
  (by clear*-;omega)
  om414
  om415
  om125
  om242
  om24
  om188
  om497
  (om40 p)
  (om99 t)
  (om158 a)
  b
  (om3 c)
  d
  (om14 e)
  (om127 f)
  (om416 g)
  (om12 h)
  i
  (om214 j)
  (om166 k)
  (om417 l)
  (om614 m)
  n
  (om496 o)
  q
  (om110 r)
  (om72 s)
  (om95 u)
  (om126 x)
  (om270 y)
  (om52 z)
  (om197 A)
  (om498 B)
  (om202 D)
  (om364 J)
  (om122 K)
  (om189 L)
  (om761 M)
  (om499 N)
  (om225 S)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-v;omega)
  (by clear*-w;omega)
  om18
  om18
  om18
  om18
  om193
  om18
lemma uCmR{e i c k p w r g h b z A y B D f s J K L M t x N u S j n:ℤ}(U:bZDK J r i b c f)(V:bZHK p e h g k z)(r2:bZKo b f w e h g k A)(r3:bZC3 f j y)(r4:0<=(-2)*s+n+2*B)(r5:bZMg K B n)(r6:bZFt L g n M)(r7:0<=2*e+h)(r8:bZGl b c S e h)(r9:0<=2*r+i)(aa:bZFD r i b c f)(ab:bZKI r i p)(ac:bZMm w c J)(ad:bZDk S)(ae:0<=1+(-1)*c)(af:0<=f)(ag:0<=s)(ah:(0<=(-1)*f\/0<=33+(-2)*r+(-1)*i+2*e+h+2*b+64*s))(ai:0<=j)(aj:0<=D)(ak:bZAt b t)(al:0<=t)(am:bZEf j b c e h g k p z u)(an:bZIy j b c g k p e h A u)(ao:bZE8 y u)(ap:bZFj p w c x e b j g k u)(aq:bZNi t b f n s j)(ar:bZBf N K)(au:bZAt x L)(av:bZIp g n M w c b s f k t)(aw:0<=b+16*n)(ax:0<=i)(ay:0<=1+(-1)*h)(az:bZD7 p w x e b j t g k u D N)(aA:0<=-1+x)(aB:bZKX r i b c f)(aC:bZV y)
 : False:=by
 exact Gap74.uci (jYL e i c k p w r g h b z A y B D f s J K L M t x N u S j n)
  (efl jVNs jVFg (l (q (a jVzz jVAH))) (l (q (a (a jVEG jVV) jVAL))) (l (q (a (a jVAn jVX) jVAT))) (l (q (a (a jVZ jVI2) (m (-16) jVX)))) (l (o jVDW (q (a (a (a jVi jVF) jVMF) jVKe)))) jVCK jVfa jVGt jVMa jVFf jVSO jVK1 jVCV jVCY jVCP (l (o jVED (q (a (a (a jVz9 (v 8)) jV6) jVVX)))) jVCT jVCJ jVXc jVCU (l (q (a jV0A jVf))) (l (q (a (a (a (a (a (a (a (a (a jVBl jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAD) jVf))) (l jVm5) (l (q jV0B)) (l (o (q (a (a (a jVW jVC) jVo) jVMF)) (q (a (a (a (a jVBc jVW) jVC) jVEa) jVs)))) (l (q (a jVU jVn))) (l jVQ0) (l (o (q (a (a (a (a (a (a (a jVSx jVSa) jVIQ) (v 5)) (v 2)) (v 9)) jVEa) jVM)) (q (a (a jV0C (v 9)) jVM)))) jV0D jVBr jVCQ (l (q (a (a (a (a (a (a (a jV0E jVGL) jVA6) (v 7)) jVB7) jVBN) jVAi) jVA2))) (l jVKm) jVeM jVDM)
  (d 6 (uDf 0x25d66) (d 29 (d 0 (jU 15010200 0x1bc4842446908d68d69218c0509d10f1b7e10648613a3fc7e6300e504b4235a486243f13a21e3940) (d 26 (jU 8489242 0x26423114a309932000c273f64e1dd9460fc4c90) (d 17 (jU 9570587 0xccc31c32cb1c73333572c337f6a0127a81058e0fe33324) (jU 10651931 0x533871e1cb971e3cce6757970a3ff65004cfa805171e0ff1cce4c)))) (d 26 (d 0 (d 36 (jU 12847384 0x30cc7449064d244310c933011856444524d64fe0353931e078c644324c49fb0d4e4) (jU 12847385 0x30cc7449064e3c4310c9322c0118552ce4cc3393fd0c0e4c44110302610c93127fce4)) (d 36 (jU 11766040 0xc20d0709018690422124980182c81112564fc054e18f5182124893ec2a70) (jU 13928729 0x61c2203b1260cce3e21c4392722e00c61aa5ce4e61ce4ffa190e661830c84d10e49c49ff9cc))) (d 0 (jU 14977433 0x1d89306634988710e49cd78031869938139ced7f9a443b87318380707715621c93849fcc329cc) (jU 16058778 0xad06c15908101915913e13e2b33f20081d24d6605c59ea6f9ab623422206654686704f8acc2b3f3a45444)))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_2 ab ac) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_q ao ap aq) (_2 ar au) (_q av aw ax) (_2 ay az) (_q aA aB aC)) (by decide +kernel)
lemma uCfY{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(j:bZDv zA zaz)(n:bZCO zd zF zy zA zaz)(v:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(c:bZAq zL zF zM zC zd zg)(B:(zy>=0))(d:(zy<=1))(D:(zF>=0))(e:(zF<=1))(J:((8*zzm)>=0))(K:cH4 zd zF zg zM zC zA zaz zT zJ)(L:bZBS zM zC zd zF zg zA zaz zT zJ)(M:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(N:bZAb zpi zA zaz zM zC zd zF zy)(S:bZD0 zpi zT)(U:cH9 zs zzm zT zJ zgg zpi zF)(f:(zg>=0))(g:bZGT zgg)(V:cH22 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(ac:bZDl zT zK)(ad:bZDE zpi zT zJ)(ae:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(h:cH32 zg zM zC zA zaz zd zgg)(i:(zyy>=0))(af:bZE9 zg zyy)(ag:bZF zK zA zaz zT zJ zd zg zL)(ah:bZA zd zF zg zT zA zaz zJ zyy zL)(k:(zexc>=0))(ai:bZE5 zgg zzm)(l:bZFn zd zrp)(m:bZET zrp zd)(aj:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ak:bZEA zd zg zgg zrp)(al:bZp zK zL zF zs zA zaz zd zrp)(q:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(r:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(s:cH27 zg zyy zv)(am:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(t:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(u:bZc zrp zd zg zzm zgg zyy)(av:bZAr zzm zT zJ zgg zs)(aw:bZEm zgg zsec)(w:cH5 zsec zgg zzm zs zT)(x:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(y:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(z:bZFS zd zzm)(aA:bZDz zd zF zyy)(A:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(o:zs>0)(p:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aI:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aC:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2);let aB:ℤ:=((8*1+16*zgg-8*zzm)/16);let aF:ℤ:=((-zs-zT-8*zzm)/16);let aG:ℤ:=(max (16*aB+16*zzm) (16*aF+16*zzm));let aH:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmR zA zC zF zJ zK zL zM zT zaz zd aC aD aE aB zexc zg zgg aI aG aH zph zrp zs zsec zv zy zyy zzm
  om124
  om125
  om242
  om24
  om292
  om293
  om188
  (om40 j)
  (om99 n)
  (om40 v)
  (om71 a)
  (om158 b)
  (om179 c)
  (om3 d)
  (om14 e)
  f
  (om136 g)
  (by clear*-h;omega)
  i
  k
  (om110 l)
  (om72 m)
  (om126 q)
  (om270 r)
  (om52 s)
  (om202 t)
  (om762 u)
  (om294 w)
  (om189 x)
  (om418 y)
  (om225 z)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  om193
lemma uCmS{b s e g i r u f h c B D J t w x K L z n j M p y k A:ℤ}(N:0<=1+x+(-8)*u+(-4)*s)(S:0<=x+(-4)*u+(-2)*s+(-4)*b+(-2)*h+4*c+2*e+y)(r2:bZIE x u s b h c e y)(r3:bZJh K b h x)(r4:bZFh L A f g w)(r5:bZOG i b h f g B)(r6:bZC3 t k D)(r7:0<=2*b+h)(r8:bZGl c e y b h)(r9:bZDk y)(U:0<=e)(V:0<=1+(-1)*e)(aa:0<=A)(ab:bZAt z K)(ac:bZHR z f)(ad:bZBI j L)(ae:0<=t)(af:0<=w)(ag:0<=z+4*f+128*g)(ah:bZOb t u s b h c w)(ai:0<=k)(aj:bZJF c t r i b h f g)(ak:0<=J)(al:bZAt c n)(am:0<=n)(an:bZFP i r e j b n)(ao:bZJt k c e b h f g i B p)(ap:bZE8 D p)(aq:bZGh i r e j b c n f g p k)(ar:bZLc i r e j b c k n f g p)(au:bZFj i r e j b c k f g p)(av:bZIj i r e j b c k n f g p)(aw:bZIY w M)(ax:0<=c+16*A)(ay:0<=1+(-1)*h)(az:bZGW i r j b c k n f g p J M)(aA:0<=-1+j)(aB:bZKX u s c e t)
 : False:=by
 exact Gap74.uci (jYB b s e g i r u f h c B D J t w x K L z n j M p y k A)
  (efm (l (q (a (a jVOu jVKZ) jVCO))) (l jVzo) (l (o (q (a (a jVFp jVKa) jVBY)) (q (a jVkt jVR)))) (l jVku) (l (o (q jVzp) jVzq)) jVXS (l jVzr) jVCK jVPm jVJp jVCD jVCV jVBv (l (q jVQT)) (l (q (a jVGr jVEP))) jVk1 jVCA jVCJ (l (q (a (a jVZ jVEP) jVSv))) (l (o jVJx (q (a jVm1 (m 64 jVK))))) jVB5 (l (o (q (a (a (a jVIK jVL) jVE) jVY)) (q (a jV0F jVIR)))) jVEl jVPq jVBe jVMc (l (q (a (a jV0G jVAA) jVO))) jVMP (l (q jVmu)) (l (q jV0H)) jVfW (l (q jV0I)) jVfX jVXa jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVXT jVMb) jVAN) jVB9) jVGF) jVAs) (v 7)) jVB7) jVA4) jVAP) jVA6))) jVKc jVeL)
  (d 15 (uO 0xd2f) (d 4 (d 3 (jU 9570710 0x39204092700060411c8c07227e00493920fb01812527) (d 2 (uWx 0x70e4c593027f19f3387309efe6527fb09ecaa5040871f309e2855) (jU 8487190 0x471021c04f03920909bca13f43ea48a3c87c412))) (d 2 (d 19 (d 3 JH (jU 13895960 0x259c08a66103d07004771dc3733f02076ee5b9f9fef8c380e0c85f2c771dce30e0385)) (d 3 (jU 19237145 0x91015cd9bf081cf7e9804306c2d919c063c3be7bf4d6cac5b3f09101bdbb7b1bd9c6d2ad919c00deddbd81b40da3) (d 21 (jU 9636248 0x5a2432dc09432327051d0b0b746462e39fcd705055c4464e2e0a0a5) (jU 10684695 0x2c2cb464c5bf34fccb1b316e3cfc7cdffb10e404149524fcc4390105)))) (d 3 JH (jU 19269913 0x123334c5970cfcecbcc01cc15c48f149c27f0bfcecbcd23d61b3fb05a0e5a01681c48caaf348f149c05a0e5a0262ccfa8)))))
  (_6 (_2 N S) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 U) (_q V aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap) (_2 aq ar) (_q au av aw) (_2 ax ay) (_q az aA aB)) (by decide +kernel)
lemma uCfZ{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aF:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(n:bZDv zA zaz)(r:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(J:bZCI zM zC zd zF zg)(L:bZDO zM zC zK)(M:bZAq zL zF zM zC zd zg)(N:(zy>=0))(a:(zy<=1))(b:(zF>=0))(c:(zF<=1))(d:((8*zzm)>=0))(S:cH4 zd zF zg zM zC zA zaz zT zJ)(U:bZBS zM zC zd zF zg zA zaz zT zJ)(V:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(e:bZAb zpi zA zaz zM zC zd zF zy)(f:bZD0 zpi zT)(g:cH6 zs zzm zT zJ zgg zpi zF)(h:(zg>=0))(i:bZFk zgg)(aa:cH14 zy zg zF zgg)(ac:((((2*zL)+zF)%2)=zF))(ad:bZDl zT zK)(j:bZDE zpi zT zJ)(ae:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(k:cH28 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(af:bZE9 zg zyy)(m:bZ3 zK zA zaz zT zJ zd zg zL)(ag:bZA zd zF zg zT zA zaz zJ zyy zL)(o:(zexc>=0))(ah:bZEP zgg zzm)(p:bZFn zd zrp)(q:bZET zrp zd)(ai:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(aj:bZDI zd zg zgg zrp)(s:bZp zK zL zF zs zA zaz zd zrp)(v:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(w:cH27 zg zyy zv)(x:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(y:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(z:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(A:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZT zrp zd zg zzm zgg zyy)(aq:bZAU zzm zT zJ zgg zs)(B:bZED zgg zsec)(ar:cH3 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(D:bZFS zd zzm)(az:bZDz zd zF zyy)(K:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(t:zs>0)(u:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aA:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aD:ℤ:=(max (2*zA+zaz+3*0) (aA));let aE:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aB:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2)
 exact @uCmS zA zC zF zJ zK zL zM zT zaz zd aB aC zexc zg zgg aA aD aE zpi zrp zs zsec zv zy zyy zzm
  om413
  (by clear*-;omega)
  om414
  om415
  om223
  om326
  om24
  (om40 n)
  (om99 r)
  (om3 a)
  b
  (om14 c)
  (om127 d)
  (om416 e)
  (om12 f)
  (om224 g)
  h
  (om214 i)
  (om417 j)
  (om614 k)
  l
  (om500 m)
  o
  (om110 p)
  (om72 q)
  (om95 s)
  (om327 v)
  (om52 w)
  (om197 x)
  (om498 y)
  (om202 z)
  (om364 A)
  (om122 B)
  (om225 D)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
lemma uCmT{c p g h i x y e j f J K L M s t N z S A B u r U w D k n:ℤ}(V:0<=1+z+(-8)*y+(-4)*p)(r1:bZIE z y p c j f g D)(r2:bZJh S c j z)(r3:0<=A+8*n+e+32*h)(r4:bZG9 A n e h t)(r5:bZOG i c j e h J)(r6:bZC3 s k K)(r7:0<=(-2)*t+n+2*L)(r8:bZMg N L n)(r9:0<=2*c+j)(aa:bZGl f g D c j)(ab:bZKI y p i)(ac:bZDk D)(ad:0<=g)(ae:0<=1+(-1)*g)(af:0<=n)(ag:bZAt B S)(ah:bZHR B e)(ai:bZBI r A)(aj:0<=t)(ak:0<=e+2*i)(al:0<=B+4*e+128*h)(am:(0<=(-1)*s\/0<=33+(-2)*y+(-1)*p+2*c+j+2*f+64*t))(an:0<=k)(ao:bZJF f s x i c j e h)(ap:0<=M)(aq:0<=u)(ar:bZFP i x g r c u)(au:bZJt k f g c j e h i J w)(av:bZE8 K w)(aw:bZFj i x g r c f k e h w)(ax:bZIj i x g r c f k u e h w)(ay:bZNi u f s n t k)(az:bZBf U N)(aA:0<=f+16*n)(aB:0<=p)(aC:0<=1+(-1)*j)(aD:bZGW i x r c f k u e h w M U)(aE:0<=-1+r)(aF:bZKX y p f g s)
 : False:=by
 exact Gap74.uci (jYL c p g h i x y e j f J K L M s t N z S A B u r U w D k n)
  (b 20 (b 10 (b 5 (b 2 jV0J (azB 2 (o jV0K (q jVSy)) (q (a (a (a jVh jVSa) (v 7)) jVB7)) (o jVm6 jV0L))) (axD 5 jVXS (l (q (a jVfb jVAH))) (l (q (a (a jVAe jVX) jVAL))) (l (q (a (a jVc jVLS) (m (-16) jVX)))) jVCK)) (axI 10 jVfa jVFf jVK1 jVCD jVCV jVCR (l (q jVfc)) (l jVm7) jVm8 jVCY)) (b 30 (axI 20 jVFy (l jV0M) (l (o jVFV (q (a (a (a jVz9 (v 8)) jV6) (m 64 jVM))))) jVCT jVm9 jVCA jVCU jVfd (l (q (a (a jV0O jVAA) jVf))) jVVu) (axI 30 (l (q jV0B)) (l (q jV0P)) (l (o (q (a (a (a jVW jVC) jVq) jVMF)) (q (a (a (a (a jVBc jVW) jVC) jVDr) jVs)))) (l (q (a jVU jVr))) jV0D jVBr jVCQ (l (q jVnA)) (l jVKm) jVeH)))
  (d 18 (uO 0xcf2) (d 2 (d 4 (jU 14979476 0xd4e1ec1193dd000b780e41243dcf9293dfe086364a294fa0a4dee07bfade0218d92a) (jU 10619284 0xfc6115d2e08239c0131f829a4a03feb81fcdc0a6745)) (d 4 (d 1 (jU 17172761 0xdec4231efc46f3def3dfd403cdef339f127cf7f3def329c3f7ff8480eca702d1fb7a7746f3dfc7bffb7bcc480eca7029c3) (jU 16089370 0x37a3a587be11b9ac63dfa00e37b939e1278f7e77b95387dffc1c7754e0b33f58480c85809f7e1effcdee471dd53814e1)) (d 1 (d 24 (d 32 (jU 7375254 0xc414062414153e0550f1320f80059) (d 22 (jU 9570711 0x30c6638e530cae39618ecdfd675180c081c1fc61969) (jU 9570714 0x38c313c92b8e08fc702338f47fc158410bfb63c3fce381598823))) (d 32 (jU 12814619 0x6cd7898e197c4eb7cc8804be172faa9377efa140a281031862297c2ffaf9fd328143) (d 22 (jU 20384027 0xb0b35eac2fccd7ab2f5718473014c9c8cc7af3bd5c2d5cfdac418d7461fd09184240424184ba62eb18bac3a445eae17abfa7233848cc84808483) (jU 17139995 0x28e6eac4166eaceae2d700d9ee7321e7d5c38e04dfc52d688fea461480a4290906f18de1b31d5c3abfb739d2332901483)))) (jU 10619288 0x90c2046e970411d6ffc09ca280fdcca1b81fcdc05e314a10)))))
  (_6 (_2 V r1) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_q ah ai aj) (_2 ak al) (_q am an ao) (_2 ap aq) (_q ar au av) (_2 aw ax) (_q ay az aA) (_2 aB aC) (_q aD aE aF)) (by decide +kernel)
lemma uCfa{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aI:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(o:bZDv zA zaz)(r:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(D:bZCI zM zC zd zF zg)(a:bZDO zM zC zK)(K:bZAq zL zF zM zC zd zg)(L:(zy>=0))(b:(zy<=1))(c:(zF>=0))(d:(zF<=1))(e:((8*zzm)>=0))(M:cH4 zd zF zg zM zC zA zaz zT zJ)(N:bZBS zM zC zd zF zg zA zaz zT zJ)(S:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(f:bZAb zpi zA zaz zM zC zd zF zy)(g:bZD0 zpi zT)(h:cH9 zs zzm zT zJ zgg zpi zF)(U:(zg>=0))(i:bZGT zgg)(V:cH22 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(j:bZDl zT zK)(k:bZDE zpi zT zJ)(ac:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(l:cH32 zg zM zC zA zaz zd zgg)(m:(zyy>=0))(ad:bZE9 zg zyy)(n:bZ3 zK zA zaz zT zJ zd zg zL)(ae:bZA zd zF zg zT zA zaz zJ zyy zL)(p:(zexc>=0))(af:bZE5 zgg zzm)(ag:bZFn zd zrp)(q:bZET zrp zd)(ah:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZEA zd zg zgg zrp)(s:bZp zK zL zF zs zA zaz zd zrp)(v:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(w:cH27 zg zyy zv)(ak:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(x:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(y:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(z:bZc zrp zd zg zzm zgg zyy)(aq:bZAr zzm zT zJ zgg zs)(ar:bZEm zgg zsec)(A:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(B:bZFS zd zzm)(az:bZDz zd zF zyy)(J:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(t:zs>0)(u:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aB:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aG:ℤ:=(max (2*zA+zaz+3*0) (aB));let aH:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aC:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2);let aA:ℤ:=((8*1+16*zgg-8*zzm)/16);let aE:ℤ:=((-zs-zT-8*zzm)/16);let aF:ℤ:=(max (16*aA+16*zzm) (16*aE+16*zzm))
 exact @uCmT zA zC zF zJ zK zL zM zT zaz zd aC aD aA zexc zg zgg aF aB aG aH zpi zrp zs zsec zv zy zyy zzm
  om413
  om414
  om415
  om613
  om329
  om326
  om24
  om292
  om293
  (om40 o)
  (om99 r)
  (om158 a)
  (om3 b)
  c
  (om14 d)
  (om127 e)
  (om416 f)
  (om12 g)
  (om330 h)
  (om136 i)
  (om166 j)
  (om417 k)
  (by clear*-l;omega)
  m
  (om500 n)
  p
  (om72 q)
  (om95 s)
  (om327 v)
  (om52 w)
  (om202 x)
  (om364 y)
  (om762 z)
  (om294 A)
  (om225 B)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
private def bKC:=tree85 d (fun i=>[JI,JJ,JK].getD i JI) (fun i=>[(uO),((fun t=>jU (t%268435456) (t >>> 28))),(uJt),(uTS),(s 3 6 8)].getD i (uO)) (uO) 6 2 3
lemma uCmU{c e b g j t i f h d K L B M n w z N D x A S U J u r V s y p aa:ℤ}(r0:0<=z)(r1:bZKj z i e d b n)(r2:bZDK z i e d b n)(r3:0<=(-1)*D+i+e)(r4:bZIc D i e d b n)(r5:0<=-3+x+(-8)*i+(-4)*e)(r6:0<=-2+x+(-4)*i+(-2)*e+(-4)*c+(-2)*h+4*d+2*b+y)(r7:bZIz x i e c h d b y)(r8:0<=-3+A+(-2)*c+(-1)*h)(r9:bZBf A x)(ab:bZOW A c h x)(ac:bZFh S aa f g w)(ad:bZDW n U)(ae:bZDW w N)(af:bZHK j c h f g K)(ag:bZKo d n t c h f g L)(ah:bZC3 n p B)(ai:0<=2*c+h)(aj:bZJf d b y c h)(ak:0<=2*i+e)(al:bZFD i e d b n)(am:bZOg i e j)(an:bZOh t b z)(ao:bZDk y)(ap:0<=b)(aq:0<=1+(-1)*b)(ar:0<=aa)(au:0<=1+(-1)*D+2*c+h+2*f+64*g)(av:bZAt J A)(aw:bZHR J f)(ax:bZBI r S)(ay:0<=n)(az:0<=w)(aA:bZAt y U)(aB:bZAt b N)(aC:0<=3+f+2*j)(aD:0<=J+4*f+128*g)(aE:bZMR n i e c h d w)(aF:0<=p)(aG:0<=M)(aH:bZAt d u)(aI:0<=u)(aJ:0<=14+6*j+(-4)*t+(-4)*b+(-1)*r+c+3*u)(aK:bZEf p d b c h f g j K s)(aL:bZIy p d b f g j c h L s)(aM:bZE8 B s)(aN:0<=16+8*j+(-2)*t+b+(-5)*r+2*c+4*d+2*u+(-1)*f+(-32)*g+2*s+4*p)(aO:0<=265+148*j+(-16)*t+(-2)*b+(-92)*r+48*c+50*d+50*p+(-3)*f+(-96)*g+25*s)(aP:0<=87+50*j+(-10)*t+(-5)*b+(-28)*r+12*c+8*d+8*p+8*u+(-2)*f+(-64)*g+4*s)(aQ:0<=131+76*j+(-12)*t+(-10)*b+(-44)*r+20*c+8*d+8*p+12*u+(-1)*f+(-32)*g+4*s)(aR:bZIY w V)(aS:0<=e)(aT:0<=1+(-1)*e)(aU:0<=1+(-1)*h)(aV:bZD8 j t r c d p u f g s M V)(aW:0<=-1+r)(aX:bZKX i e d b n)(aY:bZCu p B)(aZ:bZa g)
 : False:=by
 exact Gap74.uci (jYY c e b g j t i f h d K L B M n w z N D x A S U J u r V s y p aa)
  (ef7 jVCP jVv3 jVPw (l (q (a (a jVn (v 6)) (v 1)))) (l (o (q (a (a jVZ jVQ) jVe)) (q (a (a (a (a (a jVZ jVAF) jVH) jVAi) jVAx) (v 1))))) (l (q (a (a jVOr jVKZ) jVCO))) (l (q (a (a (a (a (a (a (a jVL7 jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVu))) (l jV0Q) (l (q (a (a jVTq jVAN) jVA))) jVTj (l (o jV0R jVQj)) (l (o (q (a jV0S jVBP)) (q (a (a jVx jVDr) jVF)))) (l (o jVLl jVDJ)) (l (o jVKl jVCk)) jVFg jVXR (l (q (a (a jVD1 jVd) jVAL))) jVCK (l (q (a (a (a jVMg jVu) jVAN) jVA))) jVGt jVGx jVMh jVXe jVKJ jVCD jVCV jVC2 (l (q (a (a (a (a jVFu jVAI) (v 8)) jVAk) jVEd))) jVOp (l (q (a jVEy jVEP))) (l jV0T) jVCJ jVCY (l (q (a jVz jVO))) (l (q (a jVH jVT))) jVN3 (l (q (a (a jVU jVEP) jVSv))) (l jV0U) jVCz jVCA (l (q (a jVC jVf))) jVB5 (l (q (a (a (a jVXU jV9) (v 0)) jVKR))) (l (q (a (a (a (a (a (a (a (a (a jVBu jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA) jVX))) (l (q (a (a (a (a (a (a (a (a (a jVBu jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAD) jVX))) (l (q (a jVAP jVX))) (l (q (a (a (a (a (a (a (a (a (a jVnB (v 2)) (m (-5) jVv)) jVAI) jVB0) jVBS) jVF) jVBP) jVBt) jVIF))) (l (q (a (a (a (a (a (a (a jVnC (m (-92) jVv)) jVHl) jVJF) (m 50 jVd)) jVCF) jVDF) (m 25 jVX)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k 87) (m 50 (v 4))) (m (-10) (v 5))) jVWo) (m (-28) jVv)) (m 12 (v 0))) jVIO) jVWq) jVPZ) jVAh) jVIR) jVHZ))) (l (q (a (a (a (a (a (a (a (a jV0V (m (-44) jVv)) jVN4) jVIO) jVWq) (m 12 jVf)) jVF) jVBP) jVHZ))) (l (q (a jVDr jVV))) jVBr jVNr jVCQ (l (q (a jV0W jVBp))) (l jVHw) jVeH (l (o (q (a jVNN jVN)) (q (a jVd jVI)))) jVHG)
  (bKC 0xf0b72283ba1e3fcf7fc26ebff001801c9f9e0df0779ffcdf8ffbc785702b89eb9126af3d71e15c55c9570b87a890a8a679a082045ff010f88038c2582352e00cf873d9ccba6565affa08be673d0c1990c2869959045fb672668390465c533e2ff8087c0c1c612c1193312e00cf873d9ccba6565affa08be673d0c1990c2869959045fb6726683904660553cc117f010ef01204294007c27b26546128201afe822d31730fa932820011618992623106188cc896788dfee082486bb4cb4c98fd06ee7c0c35d32404e036f450e5a09191990dcf5155ff809b7b75c2cb067d597400c02b136d13f05fcd97481970557d40c9a6d4f3da7047fa0aaf881940d281971159196180f092ba0ffa916c36771ba6998c8a311b84c44d94e2c1648a6c1bef7026634538b25936d04988cd09078aff817e2c3c5c5c7797a6f3de3bc7087ac15e679c90617017ea1b415e3ca9011d7286184cc89679ae8bffc3fc28657b059abdc02678fe6275038bdce0e9ff7f50303801c13be9034edb513a40c0e08704d0341ca23302d1e7cff021f8bb18b09704752f0073e1e7b3ccbc843f0b04ae723fbf32585cce991cf2b9f982c22c266741c923302c9e27d063954419caa3000001d27c540048928454671f6e5704a82550acfc1e94013efecae09544abe1ea232e2b1e6ba2cfeee512a5e580739cc9b96d63e58733a9478efcea21a8352438544e1c3d41cc9b8d4a3a886a29a92113cd5187244cd8c078847e640b001429a7a54c2afa08d9e006f841102040720499091119a0d8f43fcf902b87073b0f4de7bcbd089ca9fd043a2173ce0e3ef9c821c125039b93a0c2919a11cf1970ebd370ebcf8756982f08127222cf1008c70e67fa0bc2449da0a211990f0f3410c743ffeb3209791d04be075c21f419f425f9d7397fb9c390e57ce98443043e5739c46030f18b3a0d39197148f3cff810f86406ce4b08cb2e019e1cece3972b38cac4327ff983cf3675999cd92562180f3ce8061430e6650e4099a170f30d8482ca45003271063a4e8fe659aa070069388023d94f4d2e2990032143fba29353262324c9320064345b4d28006486a08cc0a079b9f4c047cc11c0783d8288d45034798e9317f021cf812081984a00784ec8e54942035fcc116aca4c2982092840045eb2330a1861330249f2ba3ffdf2c23412f01ae10f408ca025eb24acf660e038bb34c8db410f159660e3ecd061c8cb0907af160063b8fc59419eacb400805424654904f82fcd961233e131726213113121090048024148ca92315fe84c5c9895882890c0ba7884e4684087c401c612c11a970067c39ece65d32b32ff445f3388bfc860cc861434cac88bf6ce4cd06208cb89e7c3e060e309608c998970067c39ece65d32b32ff445f3388bfc860cc861434cac88bf6ce4cd06208cc0a27bc19b0a82f3d458fb217867d478be5940a3d050357faa8d5060f89a1063932e8aa8e01a5c4023f29f34f14d006438fd1a3a68d1f7a6264b24d0064068f734c0064859c8cc09a78b6208d153a7d3453d15fa2d8265bec100bd8d480ac16ec26c04866b98e4873e048206612801e13b2395250812fcc45ab245f730a60824a10045eb2330a1461330231e23e4238332dc23c00a70e9dcc7a66e63fe8bcedd179f8843fa6e042a1c9b88702f3dee97f41882330281e920ca093c04c3274849d09390cfa51e25f119201c92008020240864e893fa951b94187242e251fc7c018e51)
  (_6 (_q r0 r1 r2) (_4 r3 r4 r5 r6) (_q r7 r8 r9) (_4 ab ac ad ae) (_q af ag ah) (_4 ai aj ak al) (_4 am an ao ap) (_4 aq ar au av) (_q aw ax ay) (_4 az aA aB aC) (_4 aD aE aF aG) (_4 aH aI aJ aK) (_q aL aM aN) (_4 aO aP aQ aR) (_4 aS aT aU aV) (_4 aW aX aY aZ)) (by decide +kernel)
lemma uCfb{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aL:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(s:bZDv zA zaz)(w:bZFT zd zF zy zA zaz)(S:bZDv zM zC)(b:bZCI zM zC zd zF zg)(c:bZGP zM zC zK)(d:bZDF zL zF zM zC zd zg)(V:(zy>=0))(e:(zy<=1))(f:(zF>=0))(g:(zF<=1))(h:((8*zzm)>=0))(aa:cH12 zd zF zg zM zC zA zaz zT zJ)(i:bZCj zM zC zd zF zg zA zaz zT zJ)(ac:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(j:bZAc zpi zA zaz zM zC zd zF zy)(k:bZD0 zpi zT)(l:cH6 zs zzm zT zJ zgg zpi zF)(m:(zg>=0))(n:bZFk zgg)(a:cH14 zy zg zF zgg)(ad:((((2*zL)+zF)%2)=zF))(o:bZGr zT zK)(p:bZDE zpi zT zJ)(ae:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(q:cH29 zg zM zC zA zaz zd zgg)(r:(zyy>=0))(af:bZE9 zg zyy)(ag:bZF zK zA zaz zT zJ zd zg zL)(ah:bZA zd zF zg zT zA zaz zJ zyy zL)(t:(zexc>=0))(ai:bZEP zgg zzm)(u:bZFn zd zrp)(v:bZET zrp zd)(aj:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ak:bZDI zd zg zgg zrp)(x:bZC8 zK zL zF zs zA zaz zd zrp)(A:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(B:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(D:cH27 zg zyy zv)(J:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(K:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(L:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(M:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZT zrp zd zg zzm zgg zyy)(aq:bZAU zzm zT zJ zgg zs)(N:bZED zgg zsec)(ar:cH3 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(U:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(y:zs>0)(z:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aG:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aH:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC));let aB:ℤ:=(max (8*zM+4*zC+4*1-1) (4*zM+2*zC+4*zA+2*zaz+2*1-4*zd-2*zF-zy));let aI:ℤ:=(max (2*zA+zaz+3*1) (aB));let aJ:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aK:ℤ:=(if 0<zg then 1 else 0);let aF:ℤ:=(if 0<8*0+16*zgg then 1 else 0);let aC:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2)
 exact @uCmU zA zC zF zJ zK zL zM zT zaz zd aC aD aE zexc zg zgg aG aF aH aB aI aJ aK zpi zrp zs zsec zv zy zyy zzm
  om593
  om183
  om124
  om731
  om357
  om615
  (by clear*-;omega)
  om501
  (by clear*-;omega)
  om763
  om502
  om223
  om42
  (by clear*-;omega)
  om125
  om242
  om24
  (om40 s)
  (om184 w)
  (om40 S)
  (om71 b)
  (om243 c)
  (om244 d)
  (om3 e)
  f
  (om14 g)
  (om127 h)
  (om764 i)
  (om503 j)
  (om12 k)
  (om224 l)
  m
  (om214 n)
  (by clear*-a;omega)
  (by clear*-a;omega)
  (om328 o)
  (om417 p)
  (om616 q)
  r
  t
  (om110 u)
  (om72 v)
  (om495 x)
  (om126 A)
  (om270 B)
  (om52 D)
  (om765 J)
  (om766 K)
  (by clear*-L;omega)
  (by clear*-M;omega)
  (om122 N)
  mb.1
  (om56 mb)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-y;omega)
  (by clear*-z;omega)
  om265
  om18
lemma uCmV{e r f h p t u g i c B z D J k w K L M x y N n S j A:ℤ}(U:bZDK K u r c f k)(V:bZHK p e i g h B)(r2:bZKo c k t e i g h z)(r3:bZC3 k j D)(r4:bZFt L g A M)(r5:0<=2*e+i)(r6:bZJf c f S e i)(r7:0<=2*u+r)(r8:bZFD u r c f k)(r9:bZOg u r p)(aa:bZOh t f K)(ab:bZDk S)(ac:0<=1+(-1)*f)(ad:0<=A)(ae:0<=w)(af:(0<=(-1)*k\/0<=32+(-2)*u+(-1)*r+2*e+i+2*c+64*w))(ag:0<=j)(ah:bZLf p e i g h c k t)(ai:0<=J)(aj:0<=x)(ak:bZEf j c f e i g h p B n)(al:bZIy j c f g h p e i z n)(am:bZE8 D n)(an:0<=265+148*p+(-16)*t+(-2)*f+(-92)*y+48*e+50*c+50*j+(-3)*g+(-96)*h+25*n)(ao:0<=131+76*p+(-12)*t+(-10)*f+(-44)*y+20*e+8*c+8*j+12*x+(-1)*g+(-32)*h+4*n)(ap:bZNi x c k A w j)(aq:bZIY w N)(ar:bZAt y L)(au:bZIp g A M t f c w k h x)(av:0<=r)(aw:0<=1+(-1)*i)(ax:bZD8 p t y e c j x g h n J N)(ay:0<=-1+y)(az:bZKX u r c f k)(aA:(0<=-1+2*e+i+g+32*h+(-2)*j+(-2)*c+(-1)*f+(-1)*n+z\/0<=(-2)*e+(-1)*i+(-1)*g+(-32)*h+2*j+2*c+f+n+(-1)*z))
 : False:=by
 exact Gap74.uci (jYB e r f h p t u g i c B z D J k w K L M x y N n S j A)
  (b 17 (b 8 (efI jVPw jVFg jVXR (l jV0X) (l (o jVCk jV0Y)) jVCK (l jVmr) jVGt) (b 12 (axB 9 jVnD jVXe jVJp) (b 14 jVmv (axB 14 jVCY (l (o jVFV (q (a (a jVmw jV6) (m 64 jVM))))) jVB5)))) (b 26 (axH 17 (l jVnE) jVCA jVBe jVXW (l (q (a jV0Z jVO))) jVXQ (l (q (a (a (a (a (a (a (a jVnC (m (-92) jVS)) jVHl) jVJF) (m 50 jVf)) jVCF) jVDF) (m 25 jVO)))) (l (q (a (a (a (a (a (a (a (a jV0V (m (-44) jVS)) jVN4) jVIO) jVPZ) (m 12 jVh)) jVF) jVBP) jVEn))) (l (o (q (a (a jVeG jVq) jVKI)) (q (a (a (a (a jVBc jVh) jVC) jVDr) jVp))))) (axH 26 (l jVnF) (l jVPr) (l (o (q (a (a (a (a (a (a (a jVSx jVID) jVH5) (v 5)) (v 2)) (v 9)) jVDr) jVK)) jV0a)) jVBr jVCQ (l (q jVzi)) jVKc jVeH (l (o (q (a (a (a (a (a (a (a jVNp (v 7)) jVB7) jVBN) jVAF) jVH) jVb) jVG)) (q (a (a (a (a (a (a (a jVIP jVF) jVBP) jVBS) jV6) (v 2)) jVO) jVJ)))))))
  (d 4 (uDf 0x24da4) (d 0 (d 28 (jU 12814614 0x74621d3b65b319813562f3966335677ff684146b714582d8ac5e7ac) (d 25 (d 17 (d 34 (s 4 6 5 0x2c4127d1) (jU 11766163 0x4b18909583462421215735009364ae332d7f9abc006b162426946b0)) (d 34 (jU 7440665 0x3f484e94615e719c6739bf87d929a104e9cd94) (jU 12849556 0x439e309608c88bc11792e2fc01a77e25c33a97f8bffa248a014422f50cc48))) (jU 14975127 0x1260cd2584b24e5cd01887476c9dfdb4dfedb0fc1cd0700e0fc3b8258874761cc))) (d 28 (d 25 (jU 9570585 0xccc31cb2c70d4ccc31ccce7f07e50093d4082c33324) (d 15 (jU 8489240 0x4c846528c6a4c9b3a137ed8087504284c90) (uWx 0x533871e5cb8f1ea7339bcee147fed20899f510c2e1cce4c))) (d 25 (d 17 (d 34 (s 4 6 5 0x2c4127d1) (jU 10684821 0x23093a13090f04a84aa732004e64e3659fe65eab0fa44a9a2358)) (d 34 (jU 7440665 0xf91909d28c2bce338ce737f0fb253464e9cd94) (jU 10684821 0x23173a13090104a84aa732004e64e3659fe65eb201a44a9a2390))) (jU 16058648 0x2b4d590810190d10d12b33853020594c6c3accc275de39fb8204e84440cd53a2290d116531b0444)))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap) (_2 aq ar) (_2 au av) (_2 aw ax) (_q ay az aA)) (by decide +kernel)
lemma uCfc{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aG:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(n:bZFT zd zF zy zA zaz)(x:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(B:(zy>=0))(d:(zy<=1))(D:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(J:cH12 zd zF zg zM zC zA zaz zT zJ)(K:bZCj zM zC zd zF zg zA zaz zT zJ)(L:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(M:bZAc zpi zA zaz zM zC zd zF zy)(N:bZD0 zpi zT)(S:cH9 zs zzm zT zJ zgg zpi zF)(U:(zg>=0))(g:bZGT zgg)(V:cH22 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(ac:bZGr zT zK)(ad:bZDE zpi zT zJ)(ae:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(h:cH33 zg zM zC zA zaz zd zgg)(i:(zyy>=0))(af:bZE9 zg zyy)(j:bZF zK zA zaz zT zJ zd zg zL)(ag:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ah:bZE5 zgg zzm)(ai:bZFn zd zrp)(m:bZET zrp zd)(aj:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ak:bZEA zd zg zgg zrp)(al:bZC8 zK zL zF zs zA zaz zd zrp)(q:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(r:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(s:cH27 zg zyy zv)(am:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(t:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(u:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(v:bZc zrp zd zg zzm zgg zyy)(au:bZAr zzm zT zJ zgg zs)(w:bZEm zgg zsec)(av:cH5 zsec zgg zzm zs zT)(y:bZDR zs zT zzm zph)(aw:bZK zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(z:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(A:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(o:zs>0)(p:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aF:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aB:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2);let aE:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmV zA zC zF zJ zK zL zM zT zaz zd aB aC aD zexc zg zgg aF aE zph zrp zs zsec zv zy zyy zzm
  om124
  om125
  om242
  om24
  om188
  (om40 k)
  (om184 n)
  (om40 x)
  (om71 a)
  (om243 b)
  (om244 c)
  (om3 d)
  (om14 e)
  (om127 f)
  (om136 g)
  (by clear*-h;omega)
  i
  (om617 j)
  l
  (om72 m)
  (om126 q)
  (om270 r)
  (om52 s)
  (om766 t)
  (by clear*-u;omega)
  (om762 v)
  (om215 w)
  (om189 y)
  (om418 z)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-;omega)
private def bKD:=tree85 d (fun i=>[JL,JM,JN,JO].getD i JL) (fun i=>[(uO),((fun t=>jU (t%268435456) (t >>> 28)))].getD i (uO)) (uO) 6 2 1
lemma uCmW{c f b i w p g h e d D J K j x y r z L B A s M t u n N:ℤ}(S:0<=y)(U:bZKj y g f d b j)(r2:bZDK y g f d b j)(r3:0<=-3+r+(-8)*g+(-4)*f)(r4:0<=-2+r+(-4)*g+(-2)*f+(-4)*c+(-2)*e+4*d+2*b+u)(r5:bZIz r g f c e d b u)(r6:0<=-3+z+(-2)*c+(-1)*e)(r7:bZBf z r)(r8:bZOW z c e r)(r9:bZFh L N h i x)(V:bZHK w c e h i D)(aa:bZC3 j n J)(ab:0<=2*c+e)(ac:bZJf d b u c e)(ad:0<=2*g+f)(ae:bZFD g f d b j)(af:bZOh p b y)(ag:0<=u)(ah:bZDk u)(ai:0<=1+(-1)*b)(aj:0<=N)(ak:bZAt B z)(al:bZHR B h)(am:bZBI s L)(an:0<=x)(ao:0<=B+4*h+128*i)(ap:bZMR j g f c e d x)(aq:0<=n)(ar:0<=K)(au:bZAt d A)(av:0<=A)(aw:bZEf n d b c e h i w D t)(ax:bZE8 J t)(ay:bZJ1 w p b s c d A h i t n)(az:bZLn w p b s c d n h i t)(aA:bZIY x M)(aB:0<=1+(-1)*e)(aC:bZD8 w p s c d n A h i t K M)(aD:0<=-1+s)(aE:bZKX g f d b j)(aF:bZV c)(aG:(0<=-2+p+b\/0<=1+(-1)*p+(-1)*b))
 : False:=by
 exact Gap74.uci (jYK c f b i w p g h e d D J K j x y r z L B A s M t u n N)
  (efq jVCY (l (q jV0b)) (l jVWk) (l (q (a (a (a jVAa jVc) jVKZ) jVCO))) (l (q (a (a (a (a (a (a (a jVZi jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVf))) (l (o (q (a (a (a (k 3) jVr) jVKa) jVBY)) (q (a (a (a (a (a (a (a jVZj jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jVp)))) (l (q (a (a jVbZ jVAN) jVA))) (l (q (a jVT jVr))) (l (o (q (a (a jVUw jVAI) (v 8))) (q jVLs))) (l (o (q jV0c) jV0d)) jVFg (l (q (a (a jVDk jVv) jVAH))) jVCK (l jVnG) jVGt jVNu (l jVnH) jVB5 (l (q jVHY)) jVCV jVCT (l (q (a jVi jVT))) (l (q (a jVId jVEP))) (l jVnI) jVCJ (l (q (a (a jVh jVEP) jVSv))) (l jVzs) jVBv jVEl jVNn jVB1 (l jVnJ) jVM4 (l (q (a (a (a (a (a (a (a (a jVXY jVL2) jVAI) jVB0) jVBO) jVF) jVBP) jVBD) jVIk))) (l (q (a (a (a (a (a (a (a jVfe (m (-92) jVW)) jVHl) jVJF) (m 50 jVv)) jVCF) jVDF) (m 25 jVU)))) (l (q (a jVKW jVO))) jVCQ (l (q (a (a (a jV0g jVA2) jVAP) jVA4))) jVPu jVeL jVFQ (l (o (q (a jVWE (v 2))) (q (a jVG4 jVH)))))
  (bKD 0x1712154025220d367e2fc180dd63eb80305619c5997f1f5c33815fce4ff8ee0740e9d2a34c1cce2cc3b89519dc4aac392266455f685070447a12258913008751172a005676244d17192742fd23090121c3c64529ab172a048c242878c3ce1c912322cfc904f3b0c2dc9866049e0333b21c093d849e3b5b9fc960902462c1838c5dbbb267643896092e51db82edd0d4091a167f1de8d5ec98330127806b0c049e849f070b9fc4b0240849a0f1abf7c30963dc6a9faa0d5f8350465850f2149a6bbe47d6c26161c0508226c86811fd858726c107ef77f9660b0163b80dfae9b21a2cc701acc702984309872448d0b5ead246b9c3339814008539780ccecce6538cb3ddf9a60d01a38eca08292daaa72f034c1a28ecc765054312246856fa52a2428526925dab06e3f10c3c58082506f93e029b9878b37c2e8f41f9e60f01e1410b790df27c3cc1e148a02121c913322bf98fddf0de3049b309370243690338203bf9849ba062ec771fe9584a094508afca40ce092b09452e011487a44cc8b5e11a1ca41f00f9b18c251f321580034d7a58c60282f2828c4cc85fe58f19ca99a4ce4e00cc7621ce4e49c1d9633b9fc4b024048c47fbd774383b10e12c0928497aea1a912322a7a8d00949a083b19770c376002419918093986eccc323adf9b8341ab3253c33230dc1ab32332061c4cc093fdf23e5b08c2c380a1044d90d023f9858726c4d8f77f9660b0162cce57009b21a2cc162c6631981c913302a78bc3a339b260cc049e0193b10e024f424f0ed5cfe258120244c53038995733b10e12c6c8c641c2dc195706a08cd0b7ed2941d8c5dc186ec004833230127186eccc321d6fcdc1a0d2c609833c33230dc1a8861c50b88feb493e2f8aea1f58020a8662c97e1f5866198727f8ec0e038b1906434a0cc590ec0e44350285c49f5108d051045c71e143071f80b802c117e09e0e0f4e3f08bf1c7575abafd0ccd861d6219922fc13c5d6dd868354465c58f903a24832024e01384849d09398461327f21a21f88d390e919184c36dca0c3919510bda114e314038f0280411784c383338f1179c4b745baf30c1d808a5b818322f09974db0285a04cb899fd124190127009c2424e849cc230993f90d10fc469c8601813230986db94187232a217ddb806e3f)
  (_6 (_2 S U) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 V aa) (_q ab ac ad) (_q ae af ag) (_q ah ai aj) (_2 ak al) (_q am an ao) (_2 ap aq) (_q ar au av) (_2 aw ax) (_q ay az aA) (_q aB aC aD) (_q aE aF aG)) (by decide +kernel)
lemma uCfd{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aH:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(n:bZDv zA zaz)(r:bZFT zd zF zy zA zaz)(z:bZDv zM zC)(a:bZCI zM zC zd zF zg)(B:bZGP zM zC zK)(b:bZDF zL zF zM zC zd zg)(c:(zy>=0))(d:(zy<=1))(D:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(J:cH12 zd zF zg zM zC zA zaz zT zJ)(K:bZCj zM zC zd zF zg zA zaz zT zJ)(L:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(g:bZAc zpi zA zaz zM zC zd zF zy)(h:bZD0 zpi zT)(i:cH6 zs zzm zT zJ zgg zpi zF)(M:(zg>=0))(j:bZFk zgg)(N:cH14 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(U:bZGr zT zK)(k:bZDE zpi zT zJ)(V:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(l:cH29 zg zM zC zA zaz zd zgg)(m:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(o:(zexc>=0))(ae:bZEP zgg zzm)(p:bZFn zd zrp)(q:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(ah:bZC9 zK zL zF zs zA zaz zd zrp)(u:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(aj:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(w:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(x:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(am:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZT zrp zd zg zzm zgg zyy)(aq:bZAU zzm zT zJ zgg zs)(y:bZED zgg zsec)(ar:cH3 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(A:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(s:zs>0)(t:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aE:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aB:ℤ:=(max (8*zM+4*zC+4*1-1) (4*zM+2*zC+4*zA+2*zaz+2*1-4*zd-2*zF-zy));let aF:ℤ:=(max (2*zA+zaz+3*1) (aB));let aG:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aC:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2)
 exact @uCmW zA zC zF zJ zK zL zM zT zaz zd aC aD zexc zg zgg aE aB aF aG zpi zrp zs zsec zv zy zyy zzm
  om593
  om183
  om124
  om615
  (by clear*-;omega)
  om501
  (by clear*-;omega)
  om763
  om502
  om223
  om125
  om24
  (om40 n)
  (om184 r)
  (om40 z)
  (om71 a)
  (om244 b)
  c
  (om3 d)
  (om14 e)
  (om127 f)
  (om503 g)
  (om12 h)
  (om224 i)
  (om214 j)
  (om417 k)
  (om616 l)
  m
  o
  (om110 p)
  (om72 q)
  (om126 u)
  (om52 v)
  (om363 w)
  (om618 x)
  (om122 y)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om8
  (by clear*-;omega)
private def bKE:=tree85 d (fun _=>JP) (fun i=>[(uDf),((fun t=>jU (t%268435456) (t >>> 28))),(uJt),(ua5),(uAA)].getD i (uDf)) (uDf) 6 1 3
lemma uCmX{c j d b g i r f h e D x L M y N S U n z J K V aa A s t B u ab p w:ℤ}(r0:bZKj J r j e d n)(r1:bZDK J r j e d n)(r2:0<=(-1)*K+r+j)(r3:bZIc K r j e d n)(r4:bZHK g c h f b x)(r5:bZKo e n i c h f b L)(r6:bZC3 n p M)(r7:bZDj b y)(r8:bZAf b y)(r9:0<=(-2)*z+w+2*N)(ac:bZMg V N w)(ad:bZFt aa f w A)(ae:bZAf A S)(af:0<=2*c+h)(ag:bZJf e d ab c h)(ah:0<=2*r+j)(ai:bZOg r j g)(aj:bZOh i d J)(ak:bZDk ab)(al:0<=d)(am:0<=1+(-1)*d)(an:0<=w)(ao:0<=1+(-1)*K+2*c+h+2*f+64*b)(ap:0<=z)(aq:bZBf i D)(ar:bZAt i D)(au:0<=3+f+2*g)(av:(0<=(-1)*n\/0<=32+(-2)*r+(-1)*j+2*c+h+2*e+64*z))(aw:0<=p)(ax:bZHn e n i f d b p)(ay:0<=U)(az:bZAt e s)(aA:0<=s)(aB:bZNZ g i d t c s)(aC:bZEf p e d c h f b g x u)(aD:bZIy p e d f b g c h L u)(aE:bZE8 M u)(aF:bZJ1 g i d t c e s f b u p)(aG:bZLn g i d t c e p f b u)(aH:bZIY z B)(aI:bZBf B V)(aJ:bZAt t aa)(aK:bZIp f w A i d e z n b s)(aL:bZMg B S w)(aM:0<=j)(aN:0<=1+(-1)*h)(aO:bZD8 g i t c e p s f b u U B)(aP:0<=-1+t)(aQ:bZKX r j e d n)(aR:bZV c)(aS:bZEq D)(aT:bZa y)(aU:bZP7 x)(aV:bZAN A)(aW:(0<=(-1)*g+2*c+h+2*f+64*b+2*x\/0<=-1+g+(-2)*c+(-1)*h+(-2)*f+(-64)*b+(-2)*x))(aX:(0<=-9+12*b+y+(-1)*g\/0<=8+(-12)*b+(-1)*y+g))
 : False:=by
 exact Gap74.uci (jYT c j d b g i r f h e D x L M y N S U n z J K V aa A s t B u ab p w)
  (ef4 (l jV0h) (l (o jVDa jV0i)) (l jVvq) (l (o jVvr (q (a (a (a (a jVd9 jVH) jVAq) jVAx) (v 1))))) (l jVnK) (l (q (a jV0j jVAL))) (l (q (a (a jVFu jVa) jVAT))) (l (q (a (v 3) jVAi))) (l (q (a jVMe jVAg))) (l (q (a (a jVAs jVt) jVAX))) (l (q (a (a jVO jVDr) (m (-16) jVt)))) (l (o jVCj (q (a (a (a jVR jVF) (m (-8) jVt)) jVff)))) (l (q (a jVHY jVAj))) jVCK (l (q (a (a (a jVMg jVd) jVAN) jVA))) jVGt jVMh (l (q (a jVXd jVS))) jVK5 jVCD jVCV jVCl (l (q (a (a (a (a jVJK jVAI) (v 8)) jVAk) jVEd))) jVBe (l (q (a (v 5) jVD))) (l (q (a jVE jVB))) jVN3 (l (o jVCh (q (a (a jVmw jV6) (m 64 jVh))))) jVC2 (l (o (q (a (a (a jVfg jVE) jVF) jVH)) (q (a jVXZ jVy)))) jVB2 (l (q (a jVC jVv))) jVBv (l (q (a (a (a jVXX jVs) (v 0)) jVNU))) (l (q (a (a (a (a (a (a (a (a (a jVBf jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAD) jVu))) (l (q (a (a (a (a (a (a (a (a (a jVBf jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAP) jVu))) (l (q (a jVAf jVu))) (l (q (a (a (a (a (a (a (a (a jVXY (m (-5) jVV)) jVAI) jVB0) jVCG) jVF) jVBP) jVBd) jVMq))) (l (q (a (a (a (a (a (a (a jVfe (m (-92) jVV)) jVHl) jVJF) (m 50 jVa)) jVCF) jVDF) (m 25 jVu)))) (l (q (a jVKH jVX))) (l jVls) (l (q jVR4)) (l (o (q (a (a (a (a (a (a (a jVSx (m 8 jVt)) jVPZ) (v 5)) (v 2)) (v 9)) jVKH) jVZ)) (q (a (a (a (a (a (m 8 jVt) jVPZ) jVBP) jV9) (v 9)) jVZ)))) (l (q (a (a jVX jVEa) (m (-16) jVt)))) jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVMi jVLK) jVAN) jVB9) jVLZ) jVB8) (v 7)) jVB7) jVBn) jVAo) jVB3))) (l jVO3) (l (q (a jVSN jVEH))) jVFQ (l (o (q (a (k 7) jVD)) (q (a jVBc jVB)))) jVEh (l (o (q (a jVG2 jVJ)) (q (a (k 20) jVG)))) (l jVkS) (l (o (q (a (a jVkk jVEd) jVAH)) (q (a (a (a (a (a jVIq jVAN) jVA) jVAh) jVIR) jVAD)))) (l (o (q (a (a (a jVCS (m 12 (v 3))) jVK) jVY)) (q (a (a (a (k 8) jVLM) jVq) (v 4))))))
  (bKE 0x2d5033a6f93390d0789777377184358040b01b7193c30c973086b506043bcc35fa9f3a1c7438bbba5b7193c53e70f5099716cf0589e5c1e304670f4c7d928b253e9a006c09d0a1b3c5ff6fa68249143649257a6fc2863ca182332286564a9d0da28628cc44184660663c8a8703af8f9e93079e2fbd2f4fbf1680060e0646be9bd3c0c3c1c04948cc078782c4f2f050608cf0f4d271a364b164b3e9b0037027514373c5ff77d36686e9fa6fe1434f286858b84939286ab25a7437450d2b17222d2330361e64631e1360547de3de431f8070331ef3c4a7a18fdf7a78ffc2a9e7b11b22a07b0c13ef4fde8aa63643924660573c13a50107070f39192f4f3de5e0e2e9d3f8e4a203e4a1a729bd3810a291970e4fc593336d1b376ae55ef3422950c04674fa69a0029c3c2408812f8119d4e108191980d4f23a4fda0f24ac2d06f02393034f2757171d0f13055c6b0b8472609fa97c793ac10a2919b120fa02140784c258703a7469ffbb848b678a7053bba4cc645188dc5e13110dd7455a780453bcff89a7690a31198118f175f8b4be797e17efe871b9ff8fc5207118a53ff368ad78e4bf98e3705a2b50f9f2e1fec0589852a4aec845909a4b001644ec3f1ba4b149644ec5c382e1556dfd2ceb921bf19b2165c3f82761f8df2411160118194fff3861927d14b4cf658a196789fbc802a001a8feb4e90b17587467d8b2e8c9972e1c1971667fa481e010da664d309211960c8f300c2735b6c6db2100f00595f61ef91be2b390807abed3ee3fc57c8be1d050be1c48edb4d7d87be7f41220b232c2d1e4bed6028e25)
  (_6 (_q r0 r1 r2) (_4 r3 r4 r5 r6) (_q r7 r8 r9) (_4 ac ad ae af) (_q ag ah ai) (_4 aj ak al am) (_q an ao ap) (_4 aq ar au av) (_q aw ax ay) (_4 az aA aB aC) (_q aD aE aF) (_4 aG aH aI aJ) (_q aK aL aM) (_4 aN aO aP aQ) (_q aR aS aT) (_4 aU aV aW aX)) (by decide +kernel)
lemma uCfe{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aN:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(n:bZDv zA zaz)(r:bZFT zd zF zy zA zaz)(B:bZDv zM zC)(M:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(S:(zy>=0))(d:(zy<=1))(e:(zF>=0))(f:(zF<=1))(g:((8*zzm)>=0))(U:cH12 zd zF zg zM zC zA zaz zT zJ)(h:bZCj zM zC zd zF zg zA zaz zT zJ)(V:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(aa:bZAc zpi zA zaz zM zC zd zF zy)(ac:bZD0 zpi zT)(ad:cH9 zs zzm zT zJ zgg zpi zF)(ae:(zg>=0))(i:bZGT zgg)(af:cH22 zy zg zF zgg)(a:((((2*zL)+zF)%2)=zF))(j:bZGr zT zK)(ag:bZDE zpi zT zJ)(ah:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(k:cH33 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(ai:bZE9 zg zyy)(aj:bZF zK zA zaz zT zJ zd zg zL)(m:bZA zd zF zg zT zA zaz zJ zyy zL)(o:(zexc>=0))(ak:bZE5 zgg zzm)(p:bZFn zd zrp)(q:bZET zrp zd)(al:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(am:bZEA zd zg zgg zrp)(s:bZC9 zK zL zF zs zA zaz zd zrp)(v:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(w:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(x:cH27 zg zyy zv)(an:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(y:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(z:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZc zrp zd zg zzm zgg zyy)(aw:bZAr zzm zT zJ zgg zs)(A:bZEm zgg zsec)(D:cH5 zsec zgg zzm zs zT)(J:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(K:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(L:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(N:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(t:zs>0)(u:¬(3*(2*zM+zC)>2*(2*zd+zF+2*zg))):False:=by
 let aL:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aM:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC));let aC:ℤ:=((2*zL+zF)/2);let aD:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2);let aG:ℤ:=((32*zJ)/64);let aB:ℤ:=((8*1+16*zgg-8*zzm)/16);let aH:ℤ:=((-zs-zT-8*zzm)/16);let aJ:ℤ:=(max (16*aB+16*zzm) (16*aH+16*zzm));let aK:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aI:ℤ:=((8*zph)/16)
 exact @uCmX zA zC zF zJ zK zL zM zT zaz zd aC aD aE aF aG aB aI zexc zg zgg aL aM aJ aK zph zrp zs zsec zv zy zyy zzm
  om183
  om124
  om731
  om357
  om125
  om242
  om24
  (by clear*-;omega)
  (by clear*-;omega)
  om292
  om293
  om188
  om497
  (om40 n)
  (om184 r)
  (om40 B)
  (om243 b)
  (om244 c)
  (om3 d)
  e
  (om14 f)
  (om127 g)
  (om764 h)
  (om136 i)
  (by clear*-a;omega)
  (by clear*-a;omega)
  (om328 j)
  (by clear*-k;omega)
  l
  (om496 m)
  o
  (om110 p)
  (om72 q)
  (om362 s)
  (om126 v)
  (om270 w)
  (om52 x)
  (om363 y)
  (om618 z)
  (om215 A)
  (om294 D)
  (om189 J)
  (om418 K)
  (om499 L)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
  om8
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om98
  (by clear*-;omega)
  (by clear*-;omega)
private def bKF:=tree85 d (fun i=>[JQ,JR,JS,JT,JU,JV].getD i JQ) (fun i=>[(uD),(uDf),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uAB),(uG),(uE),(uCM),(uBx),(uK),(uBH),(uRX),(uSx),(uRB),(uRh),(uCr),(uNI),(uO5),(uI),(uAz),(uQr),(uaz),(uM1),(uRN)].getD i (uD)) (uD) 7 3 5
lemma uCmY{f g e j u s h p i b y x ac z A K S M c n L ae aa ad U ab D t w N B V r J:ℤ}(r0:bZKj L h g b e c)(r1:bZDK L h g b e c)(r2:0<=(-1)*ad+2*b+e+2*c+(-2)*h+(-1)*g)(r3:bZIc ad h g b e c)(r4:0<=ab)(r5:bZEH ab b e c h g f i)(r6:bZBg ab S)(r7:bZEH ae b e c h g f i)(r8:bZBg ae y)(r9:0<=aa+2*b+e+(-2)*c+h+g+V+(-2)*f+(-1)*i)(af:bZLS aa b e c h g V f i)(ag:bZBg aa x)(ah:bZAz aa x)(ai:bZHK u f i p j ac)(aj:0<=b+c+(-1)*s+(-2)*f+(-1)*i+(-2)*p+(-64)*j+(-2)*z)(ak:bZKo b c s f i p j z)(al:bZC3 c r A)(am:bZFt U p J D)(an:0<=1+2*f+i+(-2)*K)(ao:bZQT f i K)(ap:0<=2*f+i)(aq:bZGl b e V f i)(ar:bZFD h g b e c)(au:bZKI h g u)(av:bZMm s e L)(aw:0<=V)(ax:bZDk V)(ay:0<=e)(az:0<=1+(-1)*e)(aA:bZJA b e c h g f i p j)(aB:0<=(-1)*ad+2*f+i+2*p+64*j)(aC:bZIL b e c f i p j S n)(aD:0<=n)(aE:bZIL b e c f i p j y n)(aF:0<=r)(aG:bZA2 c r)(aH:0<=M)(aI:bZAt b t)(aJ:0<=t)(aK:0<=(-1)*c+p+32*j+x+2*t+(-1)*b)(aL:bZFP u s e w f t)(aM:bZEf r b e f i p j u ac B)(aN:bZE8 A B)(aO:bZGh u s e w f b t p j B r)(aP:bZLc u s e w f b r t p j B)(aQ:bZFj u s e w f b r p j B)(aR:bZIj u s e w f b r t p j B)(aS:bZIY n N)(aT:bZBf w U)(aU:bZAt w U)(aV:bZIM p J D s e b n c j t)(aW:0<=2*b+e+2*r)(aX:0<=g)(aY:0<=1+(-1)*g)(aZ:0<=i)(a0:0<=1+(-1)*i)(a1:bZD7 u s w f b r t p j B M N)(a2:0<=-1+w)(a3:bZFX h g b e c)(a4:0<=(-1)*n)(a5:bZB4 x)(a6:bZBP ab S)(a7:bZB4 y)(a8:bZV f)(a9:(0<=(-2)*g+(-3)*h+2*b+e+2*c\/0<=-1+2*g+3*h+(-2)*b+(-1)*e+(-2)*c))(ba:(0<=-1+(-2)*f+(-1)*i+K\/0<=2*f+i+(-1)*K))(bb:bZa i)(bc:bZAN A)(bd:bZM9 c r A)(be:bZBK S)(bf:bZAN y)(bg:(0<=-1+(-1)*L+2*h+g+(-1)*b+(-1)*c+s+(-1)*z\/0<=L+(-2)*h+(-1)*g+b+c+(-1)*s+z))(bh:bZV z)(bi:bZAN h)(bj:(0<=-3+(-1)*L+2*h+g+(-2)*b+(-2)*c+2*y+2*s+4*j+(-6)*n+(-1)*J+(-1)*D\/0<=2+L+(-2)*h+(-1)*g+2*b+2*c+(-2)*y+(-2)*s+(-4)*j+6*n+J+D))(bk:(0<=(-1)*b+(-1)*c+s+2*f+i+2*p+64*j+2*z\/0<=-1+b+c+(-1)*s+(-2)*f+(-1)*i+(-2)*p+(-64)*j+(-2)*z))(bl:(0<=-1+y+x+(-1)*e+(-2)*u+w+M+N+(-2)*c+h+g\/0<=(-1)*y+(-1)*x+e+2*u+(-1)*w+(-1)*M+(-1)*N+2*c+(-1)*h+(-1)*g))(bm:(0<=-1+(-2)*f+(-1)*i+2*K\/0<=2*f+i+(-2)*K))(bn:bZa K)(bo:bZDZ ac z)(bp:bZAN U)(bq:(0<=e+3*b+3*c+(-16)*n+(-4)*h+(-2)*g\/0<=-1+(-1)*e+(-3)*b+(-3)*c+16*n+4*h+2*g))(br:(0<=2+(-1)*r+(-2)*g+(-2)*h+c\/0<=-3+r+2*g+2*h+(-1)*c))(bs:(0<=1+x+(-2)*b+(-1)*e+(-1)*r+(-1)*c\/0<=-2+(-1)*x+2*b+e+r+c))(bt:bZDZ S x)(bu:(0<=2*b+e+2*c+(-16)*n+(-1)*x+(-1)*t+(-2)*h+(-1)*g\/0<=-1+(-2)*b+(-1)*e+(-2)*c+16*n+x+t+2*h+g))(bv:bZa g)(bw:bZOq A y)(bx:(0<=-3+4*j+(-8)*n+(-1)*J+(-1)*D\/0<=2+(-4)*j+8*n+J+D))(bz:(0<=2+c+(-1)*r+(-1)*A+(-16)*n+(-1)*h\/0<=-3+(-1)*c+r+A+16*n+h))(bA:bZa t)(bB:bZFf U)(bC:bZa z)(bD:bZDA u)(bE:(0<=4+2*b+(-1)*s+2*f+i+3*r+M+t+B+6*n+N+2*u+(-2)*w\/0<=-5+(-2)*b+s+(-2)*f+(-1)*i+(-3)*r+(-1)*M+(-1)*t+(-1)*B+(-6)*n+(-1)*N+(-2)*u+2*w))(bF:(0<=(-1)*b+(-1)*c+p+36*j+(-1)*e+(-6)*n+(-1)*J+(-1)*D+A\/0<=-1+b+c+(-1)*p+(-36)*j+e+6*n+J+D+(-1)*A))
 : False:=by
 exact Gap74.uci (jYR f g e j u s h p i b y x ac z A K S M c n L ae aa ad U ab D t w N B V r J)
  (efAi (l jV0h) (l (o jVDa jV0i)) (l (q (a (a (a jVkj jVA0) jVAy) jVe))) (l (o (q (a (a jVU jVQ) jVe)) (q (a (a (a (a (a jVU jVAF) jVH) jVAq) jVAx) (v 1))))) jVBv (l (o jVCX (q (a (a (a (a (a (a jVca (v 2)) jVA0) jVQ) jVe) jVAN) jVA)))) (l (q (a jVGe jVAn))) (l (o jVDB (q (a (a (a (a (a (a jVWs (v 2)) jVA0) jVQ) jVe) jVAN) jVA)))) jVM8 (l (q (a (a (a (a (a (a (a (a jVO jV6) (v 2)) jVAq) (v 6)) (v 1)) jVt) jVAN) jVA))) (l (o jVDJ (q (a (a (a (a (a (a (a (a jVb jVAF) jVH) jVA0) jVQ) jVe) jV1) jVAI) (v 8))))) (l (q (a jVFG jVAD))) jVcD (l (q (a (a jVWa jVEd) jVAL))) (l (q (a (a (a (a (a (a (a (v 9) jVZ) jVE) jVAN) jVA) jVAh) jVIR) jVAf))) (l (q (a jV0j jVAT))) (l (q (a (a jVFu jV3) jVAg))) (l (o jVCW (q (a (a (a jVp jVF) (m (-8) jV0)) jVNH)))) (l (q (a jVWb jVAe))) (l (q (a jVIP jVAX))) jVCK (l (q jVvs)) (l (q (a jVSJ jVEH))) jVFf (l (q (a jVNq jVS))) jVCl jVKv jVCD jVCV (l (o (q (a (a (a jVGv jVA0) jVJA) jVBs)) (q (a (a (a (a (a (a (a jVGv jVA0) jVAy) jVe) jVAN) jVA) jVAh) jVIR)))) (l (q (a (a (a (a jVR jVAI) (v 8)) jVAk) jVEd))) (l (q (a (a (a (a jV0k (v 7)) jVB7) jVc) (m 32 jVh)))) jVBe (l (q (a (a (a (a jV0k (v 7)) jVB7) jVB) (m 32 jVh)))) jVDO (l (o jVCh jVEZ)) jVB2 (l (q (a jVC jVX))) jVCR (l (q (a (a (a (a (a jVn (v 7)) jVB7) jVG) jVBt) jVC))) (l (q (a (a (a jVJq jVz) (v 0)) jVNt))) (l (q (a (a (a (a (a (a (a (a (a jVDg jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAP) jVa))) (l (q (a jVAi jVa))) (l (q (a (a (a (a (a (a (a (a jVP0 (m (-5) jVu)) jVAI) jVB0) jVBt) jVF) jVBP) jVBf) jVLn))) (l (q (a (a (a (a (a (a (a (a jVm3 (m (-12) jVu)) jVDi) jVB0) jVLn) jVNt) jVF) jVBP) jVBf))) (l (q (a (a (a (a (a (a (a jVSw (m (-92) jVu)) jVHl) jVJF) (m 50 jV3)) jVCF) jVDF) (m 25 jVa)))) (l (q (a (a (a (a (a (a (a (a jVXb (m (-44) jVu)) jVN4) jVIO) (m 8 jV3)) (m 12 jVX)) jVF) jVBP) jVMq))) (l (q (a jVKH jVd))) (l (q (a jVu jVp))) (l (q jVXI)) (l (o (q (a (a (a (a (a (a (a (v 7) (m 8 jV0)) jVJt) (v 5)) (v 2)) (v 9)) jVKH) jVZ)) (q (a (a (a (a (a (m 8 jV0) jVJt) jVBP) jVm) (v 9)) jVZ)))) (l (q (a jVGv jVDg))) jVBr jVNr jVBJ jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVGu jVWh) jVAN) jVB9) jVHy) jVB3) (v 7)) jVB7) jVCE) jVAo) jVCI))) (l jVNK) (l (q (a jVSQ jVEv))) (l jVDW) jVOU (l (o (q (a jVG6 jVc)) (q (a jVv jVr)))) (l jVdx) jVFQ (l (o (q (a jVwD jVA0)) (q (a (a jVwE jVH) jVAq)))) (l (o (q (a jVd6 jVM)) (q (a jVSI jVo)))) jVHj jVGb (l (o (q (a (a jVn jV3) jVAg)) (q (a (a jVOH jV5) jVAi)))) jVJX jVLm (l (o (q (a (a (a (a (a (a jVGU jVAx) (v 1)) jVC) jVn) (v 5)) jVk)) (q (a (a (a (a (a (a jVS jVAy) jVe) (v 9)) jVZ) jVE) jVL)))) jVCf (l (o jVP1 (q jVQu))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVRd jVAx) (v 1)) jVAF) jVAq) jVAG) jVA8) jVBA) jVWf) jV4) jVs)) (q (a (a (a (a (a (a (a (a (a (a jVRc jVAy) jVe) jV6) jVA0) jVAA) jVAv) jVBC) (m 6 jVh)) jV0) jVV)))) (l (o (q (a (a (a (a (a (a jVfg (v 5)) jVAI) (v 8)) jVAk) jVEd) jVAT)) (q (a (a (a (a (a (a (a jVER jVZ) jVE) jVAN) jVA) jVAh) jVIR) jVAf)))) (l (o (q (a (a (a (a (a (a (a (a (a jVDV jVG) jVH) jVAl) jVu) jVT) jVd) jVAq) (v 6)) (v 1))) (q (a (a (a (a (a (a (a (a (a jVD jVJ) (v 2)) jVAu) jVz) jVg) jVw) jVA0) jVQ) jVe)))) (l (o (q (a jVd6 jVAX)) (q (a jVSI jVAe)))) jVEf (l (o (q (a jVN jVL)) (q (a jVEE jVk)))) (l jVkS) (l (o (q (a (a (a (a (a (v 2) jVHF) jVHT) jVKH) jVGs) jVBs)) (q (a (a (a (a (a jVE9 jVFP) jVJU) jVRI) jVFz) jVBR)))) (l (o (q (a (a (a jVXf jVBs) jVAy) jVZ)) (q (a (a (a jVXg jVBR) jVAx) jVn)))) (l (o (q (a (a (a (a jVTw jVAF) jVH) jV5) jVn)) (q (a (a (a (a jVaS jV6) (v 2)) jV3) jVZ)))) (l jV0l) (l (o (q (a (a (a (a (a (a jVGv jVA0) jVKH) jVJ) jVm) jVAy) jVe)) (q (a (a (a (a (a (a (a (a jV2 jVAF) jVH) jVAq) jVRI) jVG) jVX) jVAx) (v 1))))) jVMU (l (o (q (a (a jVAa jVq) jVB)) (q (a (a (k 2) jVK) jVD)))) (l (o (q (a (a (a (a jVAa jVBA) jVN5) jV4) jVs)) (q (a (a (a (a (k 2) jVBC) jVLV) jV0) jVV)))) (l (o (q (a (a (a (a jVfh jV5) jVq) jVKH) jVQ)) (q (a (a (a (a jVWN jV3) jVK) jVRI) (v 6))))) (l jVac) (l (o (q (a (k 8) jVp)) (q (a jVCS jVf)))) jVCn (l jV0m) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 4) jV6) jVE) jVAI) (v 8)) jVVW) jVT) jVX) jVa) (m 6 jVh)) jVd) jVAu) jVBn)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVBU jVAF) (v 5)) jVAN) jVA) jVLG) jVg) jVm) jVy) jVWf) jVw) jVAl) jVBd)))) (l (o (q (a (a (a (a (a (a (a jVfg (v 7)) (m 36 (v 3))) jVH) jVWf) jV4) jVs) jVK)) (q (a (a (a (a (a (a (a (a jVER jVZ) jVF) (m (-36) (v 3))) (v 2)) (m 6 jVh)) jV0) jVV) jVq)))))
  (d 29 (uD 0x95b5d) (d 50 (d 17 (uDf 0x27ff1) (d 7 (bKF 0x851f1e0c1ca4e25dfa64849c0ce3cc30b08584c9e4074c3a49d49eb071f4f917d33049126b0861ddb3043944858541f9e84727f842f074a27073f1e70f475f2f013cfda195ac8f38793a8aa3590a292191087ed5011c06177a0a7c8daa02380c2ef0d494211) (d 61 JR (d 5 (bKF 0x9e1a293c08e4ff085e0e944e0e7e79c3d1d7cbd04f768656b279c3d3a8aa613deb21452334220fa4207) (d 62 (d 1 (uAB 0x83653f4b40458080) (d 35 (jU 12849562 0x2b7bf7e15949032a349282532640530a72624c7a8615b663d34c3fa5128617eb45686d0da7a61) (d 63 (uA 0x876254) (bKF 0x1e202a893abcce2fd093849ffa499b700c204b0258c9c4064c3593a02759bf0bc89326c2225830c9ebb0dc9a6443d26a605b1f386d4fe9c30fa1d718bff2778bbcf879f33be404d3f5abfd53be5fad12e5a472f0fd181f105ea94d3cf87eb0f1fa43f4a5c84b907c0f90f6129b1d07ea290105093968526bd6966b4958c7d43f99d1e6d940420273b006800d53e5f3b34fadbccf24d505396a914e3d0114fa76dc36e3daa21ca2434328f9ecc0247f9fcf0ce4801802838514683c3f168556a6044bc34447484b09a513790e111934d5faa53931186432396013c32992cb4dd38b58c1814c8fd2301875c2e5859c4cd0a23f495168c9f8a9e20e90d67d246281a060183280070aca97998411a246042301fae0b984220c7a29308fe61c0881a00283041450343f4d553968c17b80b4220c002a4bf494c881b03206465801386464a5a454f0c664218c120c018d102231622743d90b4897fb015086f7d2468836060183280070918528367128c681980d8c04b82e8e28888ff58a832010e0547d426e90dbbe924340c03065000e1595021c862b2d627898108cc55856ae1663434270fda66b4c05a0b5eea45a0fd2532206c0c819196004e1acb4a664c8412310a264218bb24608d1c40898ef6d7136962e41151c50887fbf241e28a4180c328003e1492946e5f240b9a3e6084cc8d0693c1e3e2537d75d5e5f0ff84c27502be83506bf2f383f362384e29a264280e299022b21a8806a01af338768200839064a688718d4d8ae3ff7c1371a665e120a1f8d114d8d55c0a2451a120f8b1aa0186aebb43ad035134500b2989e102bb84ace68f047c3ad071e531a6850d474ba41b86245cc892030caa3d0920f5698a31fd01120550e242fd833e046eaeafe75222f935fe929be0a2264658013866041884b00edbbaab92311900d19664b8170846c046df861cd0e0bc3f01380fa0cb5e03be06e605967359f94e2609b40561212424180fe681326590c9c14681ea9f7ba90ad3cfd222c668c460069bd648514460cb9c9c25918ca20fb3d62bd90ca032ab8728d0c8c23e4072c93a17a05abc0169027aea4a0250204f9a81051701660627e034a6a6a08146e2528464238800617fe0e22dafd653a66a3232325c09c875443c64ba33fa3e4e4131e32b2b2020ef0f1e6184984cd8983f145cc9df0445324bf494d909903232c009c323252c199c51826301319014640bbc18030ff87f34c214703362a8fc6516a2abfd929e098c0a30580004042848d1460463f25353825a95b12b7698732f8d6751fe33ea8cd89b271e059e65f4da38f9957a5973e949a7cd865f9a684d24c21309562acfe92168233a338fa5a47a497fbf8a30fd4f8388d450363e25ce10eefb9432f1a821dafdee2b4d1347c6029f2ca9a5e33d57e391bca5d0a4c74d032f9260986f63d8380e1dd061a8133a320fc142a53025a02381c8f1d21244a4051d04ade65b94fe527df2741d34d0730d1d54cc30095adcb42f4104cf9e74433450e038f360dae1a723382c8fca4b4f827d69e7353d22bfe39f51917172f4de8e9e011d690637cca0fd7b87a68083f030b85948ce0983f31353847011b0ac1a989884f4d6c2c5d1cdc5c5c67f6622301e22760e22b212b021240336218fcf1bd34161f0907d5a6b1684dfa6a5c2e1b1053bb1481c414c02f90836c321fed480447f88594d0d89c3f41458816015a45c12ae43c84df7c829204ac8290567d153f4552856e144242c1d8fc123a5bc2190b3998204fb244bf27c7961e7cd64a03f10bfc7c78817c9f3fc9bf1efcff1fc825aa83b538820c3f56a079f21a724362a8fa379584f7308e597165fe34cc58b2e9ba34e9db683c89f61cca1024c19b3d083908cf08a3ea6b17a15a810a04e081ffe1d82e4bcfb43f564f5b7b55d87780030cd4684c3f80d29a9a82051b894a11908e200185f5882a4030bd525f)))) JU))))) (bKF 0x113d034001440a053f5f3deec058b46dfa29c8020f088ad164d25a644a850b898e21343018ca1332887b7eaff5d0f7e813ac70269ac15f08394e89cdaf29d2a8a8a63d44c27977241d5d502a3262235bc3b12a00c2e284cfece1705a20e633379e585d4aaf2ba849e8525a60fcc2e9a4124e13cb21262334228f8549dfd25c383aa931c31d7a6f439cf2f55055703271f5cc71e9f00820d143c949c8835e54dfdd8783a64708efcf387acaf97aa94a19392819e471e9b0313a9e721d53baf981108184848ba3888d8b9bfc912198024b7918410d098603ee32a4020004cfd515c202080897293ff880a1e17)))
  (_6 (_4 r0 (_2 r1 r2) r3 (_2 r4 r5)) (_4 r6 (_2 r7 r8) r9 (_2 af ag)) (_4 ah (_2 ai aj) ak (_2 al am)) (_4 an (_2 ao ap) aq (_2 ar au)) (_4 av (_2 aw ax) ay (_2 az aA)) (_4 aB (_2 aC aD) aE (_2 aF aG)) (_4 aH (_2 aI aJ) aK (_2 aL aM)) (_4 aN (_2 aO aP) aQ (_2 aR aS)) (_4 aT (_2 aU aV) aW (_2 aX aY)) (_4 aZ (_2 a0 a1) a2 (_2 a3 a4)) (_4 a5 (_2 a6 a7) a8 (_2 a9 ba)) (_4 bb (_2 bc bd) be (_2 bf bg)) (_4 bh (_2 bi bj) bk (_2 bl bm)) (_4 bn (_2 bo bp) bq (_2 br bs)) (_4 bt (_2 bu bv) bw (_2 bx bz)) (_4 bA (_2 bB bC) bD (_2 bE bF))) (by decide +kernel)
lemma uCff{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aO:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(p:bZDv zA zaz)(u:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(b:bZCI zM zC zd zF zg)(c:bZDO zM zC zK)(d:bZAq zL zF zM zC zd zg)(e:(zy>=0))(f:(zy<=1))(g:(zF>=0))(h:(zF<=1))(U:((8*zzm)>=0))(i:cH4 zd zF zg zM zC zA zaz zT zJ)(j:bZBS zM zC zd zF zg zA zaz zT zJ)(k:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(V:bZAJ zpi zA zaz zM zC zd zF zy)(aa:bZD0 zpi zT)(ac:cH6 zs zzm zT zJ zgg zpi zF)(ad:(zg>=0))(l:bZFk zgg)(ae:cH35 zy zg zF zgg)(af:((((2*zL)+zF)%2)=zF))(ag:bZDl zT zK)(ah:bZIv zpi zT zJ)(m:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(ai:cH36 zg zM zC zA zaz zd zgg)(n:(zyy>=0))(o:bZE9 zg zyy)(aj:bZF zK zA zaz zT zJ zd zg zL)(ak:bZA zd zF zg zT zA zaz zJ zyy zL)(q:(zexc>=0))(al:bZEP zgg zzm)(r:bZFn zd zrp)(s:bZET zrp zd)(t:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(am:bZDI zd zg zgg zrp)(v:bZp zK zL zF zs zA zaz zd zrp)(z:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(an:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(A:cH27 zg zyy zv)(B:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(D:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(J:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(K:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(L:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(a:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(M:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(N:bZJi zd zF zyy)(S:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(w:zs>0)(x:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(y:¬((8*(2*zgg+(0:ℤ)))>0)):False:=by
 let aM:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aN:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC));let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aL:ℤ:=((1+aD)/2);let aB:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz-0+0));let aE:ℤ:=((1+aB)/2);let aC:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-0));let aF:ℤ:=((1+aC)/2);let aG:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aH:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aI:ℤ:=((zg-zyy)/2);let aK:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aJ:ℤ:=((1+2*zA+zaz+3*0-3*0)/2)
 exact @uCmY zA zC zF zJ zK zL zM zT zaz zd aE aF aG aH aI aJ aL zexc zg zgg aM aB aC aN aK aD zph zrp zs zsec zv zy zyy zzm
  om183
  om124
  om732
  om357
  om358
  om167
  om168
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om597
  om598
  (by clear*-;omega)
  om125
  (by clear*-;omega)
  om242
  om24
  om188
  om405
  om354
  (om40 p)
  (om99 u)
  (om71 b)
  (om158 c)
  (om179 d)
  e
  (om3 f)
  g
  (om14 h)
  (om619 i)
  (by clear*-j;omega)
  (om271 k)
  (om214 l)
  (by clear*-m;omega)
  n
  (om38 o)
  q
  (om110 r)
  (om72 s)
  (by clear*-t;omega)
  (om95 v)
  (om126 z)
  (om52 A)
  (om197 B)
  (om498 D)
  (om202 J)
  (om364 K)
  (om122 L)
  (om411 a)
  (om189 a)
  (om365 M)
  (om412 N)
  mb.1
  (om56 mb)
  ab.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-w;omega)
  (by clear*-x;omega)
  (by clear*-y;omega)
  om742
  om490
  (by clear*-;omega)
  om8
  (by clear*-;omega)
  (by clear*-;omega)
  om18
  om186
  om604
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om98
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  om233
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCmZ{a:ℤ}(b:0<=a)(c:0<=-1+(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVSR
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uCfg{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(D:bZDv zA zaz)(U:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:bZDO zM zC zK)(f:bZAq zL zF zM zC zd zg)(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:cH4 zd zF zg zM zC zA zaz zT zJ)(m:bZBS zM zC zd zF zg zA zaz zT zJ)(n:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(o:bZAJ zpi zA zaz zM zC zd zF zy)(p:bZD0 zpi zT)(q:cH9 zs zzm zT zJ zgg zpi zF)(r:(zg>=0))(a:bZGT zgg)(s:cH42 zy zg zF zgg)(t:((((2*zL)+zF)%2)=zF))(u:bZDl zT zK)(v:bZIv zpi zT zJ)(w:bZFY zd zF zg zA zaz zT zJ zM zC zgg)(x:cH43 zg zM zC zA zaz zd zgg)(y:(zyy>=0))(z:bZE9 zg zyy)(A:bZF zK zA zaz zT zJ zd zg zL)(B:bZA zd zF zg zT zA zaz zJ zyy zL)(J:(zexc>=0))(K:bZE5 zgg zzm)(L:bZFn zd zrp)(M:bZET zrp zd)(N:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(S:bZEA zd zg zgg zrp)(V:bZp zK zL zF zs zA zaz zd zrp)(ad:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ae:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(af:cH27 zg zyy zv)(ag:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(aq:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZFS zd zzm)(aA:bZJi zd zF zyy)(d:cH25 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aa:zs>0)(ac:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(b:¬((8*(2*zgg+(1:ℤ)))>0)):False:=by
 exact @uCmZ zgg
  (om136 a)
  (by clear*-b;omega)
lemma uCma{e r c h p k y g i b w z x A f s t B D m n J u K j L:ℤ}(M:0<=t)(N:(0<=(-1)*t\/0<=-1+(-1)*t+2*b+c+2*f+(-1)*y+(-1)*r+(-2)*e+(-1)*i))(r2:bZBg t w)(r3:bZKo b f k e i g h z)(r4:bZC3 f j x)(r5:bZFt B g L D)(r6:bZGl b c K e i)(r7:bZFD y r b c f)(r8:bZDk K)(r9:0<=c)(S:bZJA b c f y r e i g h)(U:0<=s)(V:bZIL b c f e i g h w s)(aa:0<=j)(ab:bZHC b f k p e i g h)(ac:0<=A)(ad:bZAt b m)(ae:0<=m)(af:bZFP p k c n e m)(ag:bZIy j b c g h p e i z u)(ah:bZE8 x u)(ai:bZGh p k c n e b m g h u j)(aj:bZFj p k c n e b j g h u)(ak:bZIY s J)(al:bZAt n B)(am:bZIM g L D k c b s f h m)(an:0<=r)(ao:0<=1+(-1)*i)(ap:bZD7 p k n e b j m g h u A J)(aq:0<=-1+n)(ar:bZFX y r b c f)(au:0<=(-1)*s)(av:bZC2 t w)(aw:bZa w)(ax:bZV z)(ay:bZM9 f j x)(az:bZV x)
 : False:=by
 exact Gap74.uci (jYB e r c h p k y g i b w z x A f s t B D m n J u K j L)
  (efl jVCP (l jV0n) jVdy jVXR (l jV0X) (l (o jVCk jV0Y)) jVPm jVGx jVJp jVCD (l (o jVWp jV0o)) jVCY jVfi jVB5 (l jVXh) jVCA jVPq jVBe jVMc (l (q (a jV0Z jVO))) jVXQ (l (q jVmu)) jVfW (l jVnF) (l jVPr) (l (o (q (a (a (a (a (a (a (a (v 7) jVID) jVH5) (v 5)) (v 2)) (v 9)) jVDr) jVK)) jV0a)) jVBr jVCQ (l (q jVnL)) jVKc jVJr jVPv (l (o (q (a jVGc jVAG)) (q (a jVc jVAA)))) jVE6 jVCb (l (o (q (a (a jVq jVf) jVAL)) (q (a (a jVG1 jVp) jVAP)))) jVDM)
  (d 5 (uDf 0x24ca5) (d 10 (uAE 0x137ea) (d 14 (d 1 (d 25 (d 32 (d 33 (uD 0x101fa0) JX) (jU 17205527 0x107a3827e3c00e6d2c3c174ccf461e8c2c3d809624a893dae79ccb0f6e65927b083d6ed04649e324f07a324f6b07a3)) (d 33 (jU 11536790 0x654647c1f08e0c8440ccf40f43218038ae95fad703c8660e57e65465d8c5798af1e82bf9) JX)) JY) (d 32 (d 33 (uD 0x101fa0) (d 1 JX JY)) (d 1 (d 34 (uD 0x14d523) (d 25 (d 35 (jU 11733271 0x2f5ac7ff0871899ce4e047b2cbcc717308f6e5e057d5c2c382c9deb3) (d 36 (jU 8585491 0xbfdb0ff062b83cee3717abc9eaf139dd46543b85fcd9) (jU 12814615 0xa79b85ce4987fa902666432493201b05aa724904de049e90129a50cbc93))) (d 36 (jU 7473431 0x7fccc8e453f3c276279996384f5c7f6a09009e1fd33) (jU 10684694 0xfdd627fb146434dd1d333247cc3313cc3cfcb5530f33c75d63)))) (jU 8423944 0x23fc1cd81c727c3))))))
  (_6 (_2 M N) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 S) (_2 U V) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_q al am an) (_2 ao ap) (_q aq ar au) (_2 av aw) (_q ax ay az)) (by decide +kernel)
lemma uCfh{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aF:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(l:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(y:bZDO zM zC zK)(z:bZAq zL zF zM zC zd zg)(A:(zy>=0))(b:(zy<=1))(c:(zF>=0))(B:(zF<=1))(D:((8*zzm)>=0))(d:cH4 zd zF zg zM zC zA zaz zT zJ)(J:bZBS zM zC zd zF zg zA zaz zT zJ)(K:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(L:bZAb zpi zA zaz zM zC zd zF zy)(M:bZD0 zpi zT)(N:cH6 zs zzm zT zJ zgg zpi zF)(S:(zg>=0))(e:bZFk zgg)(U:cH14 zy zg zF zgg)(V:((((2*zL)+zF)%2)=zF))(aa:bZDl zT zK)(ac:bZDE zpi zT zJ)(f:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(ad:cH28 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(ae:bZE9 zg zyy)(h:bZF zK zA zaz zT zJ zd zg zL)(af:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ag:bZEP zgg zzm)(j:bZFn zd zrp)(k:bZET zrp zd)(ah:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZDI zd zg zgg zrp)(m:bZp zK zL zF zs zA zaz zd zrp)(aj:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(q:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(r:cH27 zg zyy zv)(s:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(t:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(u:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(v:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(w:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZFS zd zzm)(az:bZDz zd zF zyy)(x:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(n:zs>0)(o:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(p:¬((8*(2*zgg+(0:ℤ)))>0)):False:=by
 let aA:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz-1+0));let aB:ℤ:=((1+aA)/2);let aC:ℤ:=((zd+zg-zL-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2);let aE:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCma zA zC zF zJ zK zL zM zT zaz zd aB aC aD zexc zg zgg aA aE zph zrp zs zsec zv zy zyy zzm
  (by clear*-;omega)
  om767
  om768
  om242
  om24
  om188
  (om99 l)
  (om71 a)
  (om3 b)
  c
  (om619 d)
  (om214 e)
  (om769 f)
  g
  (om332 h)
  i
  (om110 j)
  (om72 k)
  (om95 m)
  (om270 q)
  (om52 r)
  (om197 s)
  (om202 t)
  (om122 u)
  (om189 v)
  (om365 w)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om604
  om193
lemma uCmb{a:ℤ}(b:0<=a)(c:0<=-1+(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVSR
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uCfi{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(D:bZDv zA zaz)(U:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:bZDO zM zC zK)(f:bZAq zL zF zM zC zd zg)(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:cH4 zd zF zg zM zC zA zaz zT zJ)(m:bZBS zM zC zd zF zg zA zaz zT zJ)(n:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(o:bZAb zpi zA zaz zM zC zd zF zy)(p:bZD0 zpi zT)(q:cH9 zs zzm zT zJ zgg zpi zF)(r:(zg>=0))(a:bZGT zgg)(s:cH22 zy zg zF zgg)(t:((((2*zL)+zF)%2)=zF))(u:bZDl zT zK)(v:bZDE zpi zT zJ)(w:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(x:cH32 zg zM zC zA zaz zd zgg)(y:(zyy>=0))(z:bZE9 zg zyy)(A:bZF zK zA zaz zT zJ zd zg zL)(B:bZA zd zF zg zT zA zaz zJ zyy zL)(J:(zexc>=0))(K:bZE5 zgg zzm)(L:bZFn zd zrp)(M:bZET zrp zd)(N:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(S:bZEA zd zg zgg zrp)(V:bZp zK zL zF zs zA zaz zd zrp)(ad:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ae:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(af:cH27 zg zyy zv)(ag:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(aq:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZFS zd zzm)(aA:bZDz zd zF zyy)(d:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aa:zs>0)(ac:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(b:¬((8*(2*zgg+(1:ℤ)))>0)):False:=by
 exact @uCmb zgg
  (om136 a)
  (by clear*-b;omega)
lemma uCmc{c j e g r v s h i f A B D J k t w x K L y m n M u z p N:ℤ}(S:0<=1+x+(-8)*s+(-4)*j)(U:bZIE x s j c i f e z)(r2:bZJh K c i x)(r3:bZFh L N h g t)(r4:(0<=(-1)*w\/0<=-1+(-1)*w+2*f+e+2*k+(-1)*s+(-1)*j+(-2)*c+(-1)*i))(r5:bZBg w A)(r6:bZOG r c i h g B)(r7:bZC3 k p D)(r8:bZGl f e z c i)(r9:bZFD s j f e k)(V:bZDk z)(aa:0<=e)(ab:0<=N)(ac:bZJA f e k s j c i h g)(ad:bZAt y K)(ae:bZHR y h)(af:bZBI n L)(ag:0<=t)(ah:0<=y+4*h+128*g)(ai:bZIL f e k c i h g A t)(aj:0<=p)(ak:0<=J)(al:bZAt f m)(am:0<=m)(an:bZFP r v e n c m)(ao:bZJt p f e c i h g r B u)(ap:bZE8 D u)(aq:bZGh r v e n c f m h g u p)(ar:bZIj r v e n c f p m h g u)(au:bZIY t M)(av:0<=j)(aw:0<=1+(-1)*i)(ax:bZGW r v n c f p m h g u J M)(ay:0<=-1+n)(az:bZFX s j f e k)(aA:0<=(-1)*t)(aB:bZa g)
 : False:=by
 exact Gap74.uci (jYL c j e g r v s h i f A B D J k t w x K L y m n M u z p N)
  (b 18 (b 9 (axF 1 jV0J (l (o jV0K (q jVSy))) (l (o jVm6 (q (a (a jVi jVDr) jVF)))) (l jV0n) jVdy (l jV0p) (b 8 (l (q (a jVfb jVAL))) jVfa)) (axH 9 jVGx jVK1 jVCD jVCR (l (o jVWp jV0o)) (l (q jVfc)) (l jVm7) jVm8 jVCY)) (b 27 (axH 18 (l jV0M) jVfi jVCT jVCA jVXc jVCU jVfd (l jV0q) (l jVm5)) (axI 27 (l (q (a (a (a (a (a (a (a (a jVP0 jVdL) jVAI) jVB0) jVBX) jVF) jVBP) jVBS) jVHB))) (l (q jV0P)) (l jVnM) jVBr jVCQ (l (q jVnA)) (l jVKm) jVJr jVPv jVHG)))
  (d 16 (uO 0xc30) (d 13 (uD 0x8d84d) (d 4 (d 3 (jU 10684694 0x301c9c5cc4fb1cfccf0f313efc9d447f8fe2c3c983cfcd313047f) (d 2 (jU 10619286 0x3f20439180dc104723104b7e09e92c26b800013d65) (d 1 (d 36 (jU 13863194 0x8ffec3278bcc13f63cfe67c3e609fbf93cd87f030e180c52e1f1987cfe69c4e030e180c3) (jU 16058650 0x2a7faabfc0e99ce1166e78019b7e63398ce39e37e0463d67c2f02f0d34e0508932246fce3123119f0bc0bc3)) (jU 9537818 0x3904609b07321304dc275f81f3189480e730001f3284)))) (jU 8428040 0x1fe065703d8d614))))
  (_6 (_2 S U) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 V) (_2 aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap) (_2 aq ar) (_q au av aw) (_2 ax ay) (_q az aA aB)) (by decide +kernel)
lemma uCfj{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aH:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(p:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(A:bZDO zM zC zK)(B:bZAq zL zF zM zC zd zg)(D:(zy>=0))(b:(zy<=1))(c:(zF>=0))(J:(zF<=1))(d:((8*zzm)>=0))(e:cH4 zd zF zg zM zC zA zaz zT zJ)(K:bZBS zM zC zd zF zg zA zaz zT zJ)(L:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(f:bZAb zpi zA zaz zM zC zd zF zy)(g:bZD0 zpi zT)(h:cH6 zs zzm zT zJ zgg zpi zF)(M:(zg>=0))(i:bZFk zgg)(N:cH14 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(U:bZDl zT zK)(j:bZDE zpi zT zJ)(k:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(V:cH28 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZ3 zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(m:(zexc>=0))(ae:bZEP zgg zzm)(n:bZFn zd zrp)(o:bZET zrp zd)(af:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(q:bZp zK zL zF zs zA zaz zd zrp)(u:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ah:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(w:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(aj:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(am:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(x:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZT zrp zd zg zzm zgg zyy)(ap:bZAU zzm zT zJ zgg zs)(y:bZED zgg zsec)(aq:cH3 zsec zgg zzm zs zT)(ar:bZDR zs zT zzm zph)(au:bZI zzm zT zJ zgg zph)(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZFS zd zzm)(az:bZDz zd zF zyy)(z:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(r:zs>0)(s:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(t:¬((8*(2*zgg+(0:ℤ)))>0)):False:=by
 let aB:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aF:ℤ:=(max (2*zA+zaz+3*0) (aB));let aG:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aA:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz-1+0));let aC:ℤ:=((1+aA)/2);let aD:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2)
 exact @uCmc zA zC zF zJ zK zL zM zT zaz zd aC aD aE zexc zg zgg aA aB aF aG zpi zrp zs zsec zv zy zyy zzm
  om413
  om414
  om415
  om223
  om767
  om768
  om326
  om24
  (om99 p)
  (om71 a)
  (om3 b)
  c
  (om127 d)
  (om619 e)
  (om416 f)
  (om12 g)
  (om224 h)
  (om214 i)
  (om417 j)
  (om769 k)
  l
  m
  (om110 n)
  (om72 o)
  (om95 q)
  (om327 u)
  (om52 v)
  (om197 w)
  (om364 x)
  (om122 y)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om18
lemma uCmd{a:ℤ}(b:0<=a)(c:0<=-1+(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVSR
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uCfk{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(D:bZDv zA zaz)(U:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:bZDO zM zC zK)(f:bZAq zL zF zM zC zd zg)(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:cH4 zd zF zg zM zC zA zaz zT zJ)(m:bZBS zM zC zd zF zg zA zaz zT zJ)(n:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(o:bZAb zpi zA zaz zM zC zd zF zy)(p:bZD0 zpi zT)(q:cH9 zs zzm zT zJ zgg zpi zF)(r:(zg>=0))(a:bZGT zgg)(s:cH22 zy zg zF zgg)(t:((((2*zL)+zF)%2)=zF))(u:bZDl zT zK)(v:bZDE zpi zT zJ)(w:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(x:cH32 zg zM zC zA zaz zd zgg)(y:(zyy>=0))(z:bZE9 zg zyy)(A:bZ3 zK zA zaz zT zJ zd zg zL)(B:bZA zd zF zg zT zA zaz zJ zyy zL)(J:(zexc>=0))(K:bZE5 zgg zzm)(L:bZFn zd zrp)(M:bZET zrp zd)(N:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(S:bZEA zd zg zgg zrp)(V:bZp zK zL zF zs zA zaz zd zrp)(ad:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ae:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(af:cH27 zg zyy zv)(ag:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(aq:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZFS zd zzm)(aA:bZDz zd zF zyy)(d:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aa:zs>0)(ac:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(b:¬((8*(2*zgg+(1:ℤ)))>0)):False:=by
 exact @uCmd zgg
  (om136 a)
  (by clear*-b;omega)
lemma uCme{i f c k w p h j n e B D A J g x r K L M t y N z S u U:ℤ}(V:bZKj r h f e c g)(r1:bZDK r h f e c g)(r2:bZEH L e c g h f i n)(r3:bZBg L A)(r4:bZHK w i n j k B)(r5:bZC3 g u D)(r6:bZFt K j U M)(r7:bZJf e c S i n)(r8:bZFD h f e c g)(r9:bZOg h f w)(aa:bZOh p c r)(ab:bZDk S)(ac:0<=c)(ad:bZGx e c g h f i n j k)(ae:bZIL e c g i n j k A x)(af:0<=u)(ag:0<=J)(ah:bZAt e t)(ai:0<=t)(aj:bZEf u e c i n j k w B z)(ak:bZE8 D z)(al:0<=37+21*w+(-4)*p+(-2)*c+(-12)*y+4*i+4*e+4*u+3*t+(-1)*j+(-32)*k+2*z)(am:bZIY x N)(an:bZAt y K)(ao:bZIM j U M p c e x g k t)(ap:0<=f)(aq:0<=1+(-1)*n)(ar:bZD8 w p y i e u t j k z J N)(au:0<=-1+y)(av:bZFX h f e c g)(aw:0<=(-1)*x)(ax:bZB4 A)(ay:bZa f)(az:bZa h)(aA:(0<=-1+(-1)*r+2*h+f+(-2)*e+(-1)*c+(-2)*g+p\/0<=r+(-2)*h+(-1)*f+2*e+c+2*g+(-1)*p))
 : False:=by
 exact Gap74.uci (jYK i f c k w p h j n e B D A J g x r K L M t y N z S u U)
  (b 17 (b 8 (axF 1 jVkx jVnN (l jVnO) jVFg (l jV0r) (l (o jVCk (q (a (a jVSS jVNH) jVN5)))) (l jVnG)) (axF 9 jVnD jVXe (l (q jVHY)) jVCD jVnP jVXi (b 16 jVBv jVCA))) (b 26 (axH 17 jVNn jVB1 (l jVnJ) jVM4 (l (q (a (a (a (a (a (a (a (a (a jVnQ jV8) (m (-12) jVW)) jVDi) jVB0) jVIk) jVMb) jVF) jVBP) jVBD))) jVfj (l (q (a jVx jVT))) (l (o (q (a (a (a (a (a (a (a (v 7) jVJt) jVLV) (v 5)) (v 2)) (v 9)) jVDr) jVK)) (q (a (a (a (a (a jVJt jVLV) jVBP) jVl) (v 9)) jVK)))) jVBr) (axH 26 jVCQ (l (q jV0s)) jVPu jVJr jVPv jVHi jVMU (l jVQ8) (l (o (q (a (a (a (a (a (a jVGc jVAx) (v 1)) jVAF) jVH) jVAi) (v 5))) (q (a (a (a (a (a (a jVc jVAy) jVe) jV6) (v 2)) jVAg) jVE)))))))
  (d 6 (uDf 0x24c26) (d 13 (uAE 0x136ed) (d 1 (uAr 0x74268080) (d 2 (d 31 (uD 0x16d022) (d 24 (d 32 (d 33 (uAr 0x80423428) (d 34 (s 4 7 7 0x10139c4284ba0) (jU 12814615 0x32285a57dfaf84c6b0587d05994eb804fa6502d2e666414618322c32bef3))) (jU 9570585 0xe0467fe9867658e6618e6e1811a040093c200b0c3593)) (d 33 (d 32 (uAr 0x80423428) (jU 9603352 0x1e3c7fc233873b971e6f3b8f1e3c798c3873e203971ee73)) (uWx 0xd184967faa1060a142a009a84f5498124c37082c1871426e83)))) (jU 8423944 0x1fe0e540e94645)))))
  (_6 (_2 V r1) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap) (_2 aq ar) (_2 au av) (_2 aw ax) (_q ay az aA)) (by decide +kernel)
lemma uCfl{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aG:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(l:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(w:(zy>=0))(d:(zy<=1))(e:(zF>=0))(x:(zF<=1))(y:((8*zzm)>=0))(f:cH12 zd zF zg zM zC zA zaz zT zJ)(z:bZCj zM zC zd zF zg zA zaz zT zJ)(g:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(K:bZFk zgg)(L:cH14 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZGr zT zK)(S:bZDE zpi zT zJ)(U:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(V:cH29 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ae:bZEP zgg zzm)(j:bZFn zd zrp)(k:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(ah:bZC8 zK zL zF zs zA zaz zd zrp)(p:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(q:cH27 zg zyy zv)(aj:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(r:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(s:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(t:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(u:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(v:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:zs>0)(n:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(o:¬((8*(2*zgg+(0:ℤ)))>0)):False:=by
 let aF:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aA:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aE:ℤ:=((1+aA)/2);let aB:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aC:ℤ:=((zg-zyy)/2);let aD:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCme zA zC zF zJ zK zL zM zT zaz zd aB aC aE zexc zg zgg aF aD aA zph zrp zs zsec zv zy zyy zzm
  om183
  om124
  om167
  om168
  om125
  om24
  om188
  (om184 l)
  (om71 a)
  (om243 b)
  (om244 c)
  (om3 d)
  e
  (om419 f)
  (om271 g)
  h
  i
  (om110 j)
  (om72 k)
  (om126 p)
  (om52 q)
  (om770 r)
  (om122 s)
  (om189 t)
  (om365 u)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  om409
  om18
  om18
  (by clear*-;omega)
lemma uCmf{a:ℤ}(b:0<=a)(c:0<=-1+(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVSR
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uCfm{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(D:bZDv zA zaz)(U:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:bZGP zM zC zK)(f:bZDF zL zF zM zC zd zg)(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:cH12 zd zF zg zM zC zA zaz zT zJ)(m:bZCj zM zC zd zF zg zA zaz zT zJ)(n:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(o:bZAc zpi zA zaz zM zC zd zF zy)(p:bZD0 zpi zT)(q:cH9 zs zzm zT zJ zgg zpi zF)(r:(zg>=0))(a:bZGT zgg)(s:cH22 zy zg zF zgg)(t:((((2*zL)+zF)%2)=zF))(u:bZGr zT zK)(v:bZDE zpi zT zJ)(w:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(x:cH33 zg zM zC zA zaz zd zgg)(y:(zyy>=0))(z:bZE9 zg zyy)(A:bZF zK zA zaz zT zJ zd zg zL)(B:bZA zd zF zg zT zA zaz zJ zyy zL)(J:(zexc>=0))(K:bZE5 zgg zzm)(L:bZFn zd zrp)(M:bZET zrp zd)(N:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(S:bZEA zd zg zgg zrp)(V:bZC8 zK zL zF zs zA zaz zd zrp)(ad:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ae:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(af:cH27 zg zyy zv)(ag:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(aq:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(d:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aa:zs>0)(ac:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(b:¬((8*(2*zgg+(1:ℤ)))>0)):False:=by
 exact @uCmf zgg
  (om136 a)
  (by clear*-b;omega)
lemma uCmg{h i b j A k n g r c B u D e w x J K y s p L t M f z:ℤ}(N:bZKj x n i c b e)(S:bZDK x n i c b e)(r2:bZEH K c b e n i h r)(r3:bZBg K u)(r4:bZC3 e f B)(r5:bZFt J g z y)(r6:bZJf c b M h r)(r7:bZFD n i c b e)(r8:bZOh k b x)(r9:bZDk M)(U:0<=b)(V:0<=z)(aa:bZGx c b e n i h r g j)(ab:bZIL c b e h r g j u w)(ac:0<=f)(ad:bZMN e j f c b g k)(ae:0<=D)(af:0<=s)(ag:bZE8 B t)(ah:bZJ1 A k b p h c s g j t f)(ai:bZLn A k b p h c f g j t)(aj:bZIY w L)(ak:bZAt p J)(al:(0<=g+8*y+k+b+c+f\/0<=8*z+8*y+(-1)*s+c+f))(am:0<=i)(an:0<=1+(-1)*r)(ao:bZD8 A k p h c f s g j t D L)(ap:0<=-1+p)(aq:bZFX n i c b e)(ar:0<=(-1)*w)(au:bZB4 u)
 : False:=by
 exact Gap74.uci (jYB h i b j A k n g r c B u D e w x J K y s p L t M f z)
  (eff (l (q jV0b)) (l jVWk) (l (o jVCk jV0t)) (l (q (a jVIM jVAD))) (l (q (a (a jVDk jVf) jVAG))) (l (o jVDb (q (a (a jVfk jVKI) jVIB)))) (l jVmr) jVNu (l jVnH) jVJp jVCD jVBv (l (o (q jV0u) (q (a (a (a (a (a (a (a jVWn jVAT) jVAy) jVe) jVAN) jVA) jVAh) jVIR)))) (l (q (a (a (a (a (a (a (a jVLT jVk) jVAI) (v 8)) (v 7)) jVB7) jVG) (m 32 jVK)))) jVB5 (l (o (q (a (a jVL jVBP) jVp)) jVk2)) jVEl jVBe (l (q (a jVAA jVO))) (l (q (a (a (a (a (a (a (a (a jVXY (m (-5) jVS)) jVAI) jVB0) jVAt) jVF) jVBP) jVBI) jVFY))) (l (q (a (a (a (a (a (a (a jVfe (m (-92) jVS)) jVHl) jVJF) (m 50 jVf)) jVCF) jVDF) (m 25 jVO)))) jVfX (l (q (a jVl jVc))) (l (o (q (a (a (a (a (a (v 7) jVH5) (v 5)) (v 2)) (v 9)) jVf)) (q (a (a (a (a jVID jVH5) jVi) (v 9)) jVf)))) jVBr jVCQ (l (q (a (a (a jVzh jVA4) jVAP) jVA6))) jVKc jVfl jVN2 jVOU)
  (d 5 (uDf 0x24c25) (d 12 (uAE 0x136ec) (d 2 (d 1 (uAr 0x74258080) (d 23 (d 30 (uD 0x169022) (jU 14977304 0x2b7a6bf82678116a6c118206070044d99939606076d702b7b960c1f63526c3741a8c1332b363)) (d 30 (uD 0x169022) (d 15 (jU 9603351 0x171ff00de1cce1cf99c7973e1c79716a30e181871ea73) (jU 8522007 0x34bfd70ccc33ccc72cf0c3348300050800c7553))))) (jU 8423944 0x1fe0e540e873645))))
  (_6 N (_2 S r2) (_2 r3 r4) (_2 r5 r6) (_2 r7 r8) (_2 r9 U) (_2 V aa) (_2 ab ac) (_2 ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_2 an ao) (_2 ap aq) (_2 ar au)) (by decide +kernel)
lemma uCfn{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aF:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(l:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(w:bZGP zM zC zK)(b:bZDF zL zF zM zC zd zg)(x:(zy>=0))(c:(zy<=1))(d:(zF>=0))(y:(zF<=1))(e:((8*zzm)>=0))(f:cH12 zd zF zg zM zC zA zaz zT zJ)(z:bZCj zM zC zd zF zg zA zaz zT zJ)(g:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(A:bZAc zpi zA zaz zM zC zd zF zy)(B:bZD0 zpi zT)(D:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(K:bZFk zgg)(L:cH14 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZGr zT zK)(S:bZDE zpi zT zJ)(U:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(V:cH29 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(i:bZA zd zF zg zT zA zaz zJ zyy zL)(j:(zexc>=0))(ad:bZEP zgg zzm)(ae:bZFn zd zrp)(k:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(ah:bZC9 zK zL zF zs zA zaz zd zrp)(ai:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(p:cH27 zg zyy zv)(ak:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(q:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(r:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(s:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(t:bZDR zs zT zzm zph)(av:bZI zzm zT zJ zgg zph)(u:bZB zL zF zd zzm zyy zT zrp zph)(aw:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ax:cH1 zsec zT zzm zph)(ay:bZG2 zd zzm)(az:bZDz zd zF zyy)(v:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:zs>0)(n:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(o:¬((8*(2*zgg+(0:ℤ)))>0)):False:=by
 let aE:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aA:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aD:ℤ:=((1+aA)/2);let aB:ℤ:=((zg-zyy)/2);let aC:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmg zA zC zF zJ zK zL zM zT zaz zd aB aD zexc zg zgg aE aC aA zph zrp zs zsec zv zy zyy zzm
  om183
  om124
  om167
  om168
  om24
  om188
  (om184 l)
  (om71 a)
  (om244 b)
  (om3 c)
  d
  (om127 e)
  (om419 f)
  (om271 g)
  h
  (om331 i)
  j
  (om72 k)
  (om52 p)
  (om363 q)
  (om618 r)
  (om122 s)
  (om189 t)
  (by clear*-u;omega)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  om409
lemma uCmh{a:ℤ}(b:0<=a)(c:0<=-1+(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVSR
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uCfo{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aB:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(D:bZDv zA zaz)(U:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:bZGP zM zC zK)(f:bZDF zL zF zM zC zd zg)(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:cH12 zd zF zg zM zC zA zaz zT zJ)(m:bZCj zM zC zd zF zg zA zaz zT zJ)(n:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(o:bZAc zpi zA zaz zM zC zd zF zy)(p:bZD0 zpi zT)(q:cH9 zs zzm zT zJ zgg zpi zF)(r:(zg>=0))(a:bZGT zgg)(s:cH22 zy zg zF zgg)(t:((((2*zL)+zF)%2)=zF))(u:bZGr zT zK)(v:bZDE zpi zT zJ)(w:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(x:cH33 zg zM zC zA zaz zd zgg)(y:(zyy>=0))(z:bZE9 zg zyy)(A:bZF zK zA zaz zT zJ zd zg zL)(B:bZA zd zF zg zT zA zaz zJ zyy zL)(J:(zexc>=0))(K:bZE5 zgg zzm)(L:bZFn zd zrp)(M:bZET zrp zd)(N:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(S:bZEA zd zg zgg zrp)(V:bZC9 zK zL zF zs zA zaz zd zrp)(ad:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ae:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(af:cH27 zg zyy zv)(ag:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ah:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ai:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aj:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ak:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(al:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZc zrp zd zg zzm zgg zyy)(ap:bZAr zzm zT zJ zgg zs)(aq:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(az:bZG2 zd zzm)(aA:bZDz zd zF zyy)(d:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aa:zs>0)(ac:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(b:¬((8*(2*zgg+(1:ℤ)))>0)):False:=by
 exact @uCmh zgg
  (om136 a)
  (by clear*-b;omega)
lemma uCmi{f j c i s t u p w e x y k m z A n g B r h D:ℤ}(J:bZIc z u j e c k)(K:bZFh A D p i m)(r2:bZC3 k h x)(r3:0<=2*f+w)(r4:bZFD u j e c k)(r5:0<=c)(r6:0<=1+(-1)*c)(r7:0<=(-1)*z+2*f+w+2*p+64*i)(r8:bZBI g A)(r9:0<=h)(L:0<=y)(M:0<=n)(N:bZFP s t c g f n)(S:bZE8 x r)(U:bZGh s t c g f e n p i r h)(V:bZIY m B)(aa:0<=e+16*D)(ab:0<=2*e+c+2*h)(ac:0<=j)(ad:0<=1+(-1)*w)(ae:bZD7 s t g f e h n p i r y B)(af:0<=-1+g)(ag:bZFX u j e c k)(ah:0<=-1+m)(ai:bZE8 i m)
 : False:=by
 exact Gap74.uci (jYC f j c i s t u p w e x y k m z A n g B r h D)
  (b 12 (axK 0 (l (o jV0v jV0w)) (l (o (q (a (a (a jVo jVKP) jVF) jVBP)) (q (a (a jVo jVI2) jVF)))) (l jV0x) jVCK jVPs jVCD jVCV (l (q (a (a (a (a jVq jVAI) (v 8)) jVAk) jVEd))) (l (o jVCk (q jVYg))) jVB1 jVEc jVCP) (axL 12 (l (q jVzL)) jVPB (l (q (a (a jVzO jVAt) jVE2))) (l jVnR) jV0y (l (q (a jVGv jVBO))) jVBr jVCQ (l (q (a (a (a (a (a (a (a jVzP jVE1) jVAn) (v 7)) jVB7) jVAs) jVAD) jVAq))) (l jVJ4) jVST (l jVMt) jVPt))
  (d 8 (uBa 0x398) (d 1 (d 0 (jU 9568406 0x4fe26450431c09c278618139cf0d11813cf0c) (jU 9568405 0x13f8191531c09c278618139cf0d11813cf0c)) (d 0 (jU 9568405 0x1ff4fe264504742709e18604ff0c15813cf0c) (jU 9568404 0x7fd3f81915742709e18604ff0c15813cf0c))))
  (_6 J (_2 K r2) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 L M) N (_2 S U) V (_2 aa ab) ac (_2 ad ae) (_2 af ag) (_2 ah ai)) (by decide +kernel)
lemma uCfp{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(u:bZDO zM zC zK)(v:bZAq zL zF zM zC zd zg)(w:(zy>=0))(x:(zy<=1))(b:(zF>=0))(c:(zF<=1))(y:((8*zzm)>=0))(z:cH4 zd zF zg zM zC zA zaz zT zJ)(d:bZBS zM zC zd zF zg zA zaz zT zJ)(A:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(B:bZAJ zpi zA zaz zM zC zd zF zy)(D:bZD0 zpi zT)(e:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(K:bZFk zgg)(L:cH35 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZDl zT zK)(S:bZIv zpi zT zJ)(U:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(V:cH36 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(ae:bZEP zgg zzm)(af:bZFn zd zrp)(i:bZET zrp zd)(ag:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZDI zd zg zgg zrp)(j:bZp zK zL zF zs zA zaz zd zrp)(ai:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(o:cH27 zg zyy zv)(p:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZT zrp zd zg zzm zgg zyy)(au:bZAU zzm zT zJ zgg zs)(q:bZED zgg zsec)(av:cH3 zsec zgg zzm zs zT)(aw:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(r:bZFS zd zzm)(s:bZJi zd zF zyy)(t:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(k:zs>0)(l:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(m:(8*(2*zgg+(0:ℤ)))>0)(n:¬(32*zJ>(8*(2*zgg+(0:ℤ))))):False:=by
 let aC:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC));let aD:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aB:ℤ:=((zg-zyy)/2)
 exact @uCmi zA zC zF zJ zK zL zM zT zaz zd aB zexc zg zgg aC aD zrp zs zsec zv zyy zzm
  om357
  om223
  om24
  (om40 g)
  (om71 a)
  b
  (om14 c)
  (by clear*-d;omega)
  (om224 e)
  f
  h
  (om72 i)
  (om95 j)
  (om52 o)
  (om197 p)
  (om122 q)
  (om225 r)
  (om412 s)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-k;omega)
  (by clear*-l;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
lemma uCmj{g t c f m p y j r e D z J K h u A L B w n M x N i k:ℤ}(S:bZKj A y t e c h)(U:bZDK A y t e c h)(r2:0<=B+8*k+j+32*f)(r3:bZG9 B k j f u)(r4:bZHK m g r j f D)(r5:bZC3 h i z)(r6:0<=(-2)*u+k+2*J)(r7:bZMg L J k)(r8:bZGl e c N g r)(r9:bZFD y t e c h)(V:bZMm p c A)(aa:bZDk N)(ab:0<=c)(ac:0<=1+(-1)*c)(ad:0<=k)(ae:bZBI n B)(af:0<=h)(ag:0<=u)(ah:0<=i)(ai:bZLf m g r j f e h p)(aj:0<=K)(ak:bZAt e w)(al:bZFP m p c n g w)(am:bZEf i e c g r j f m D x)(an:bZE8 z x)(ao:bZIj m p c n g e i w j f x)(ap:bZBf M L)(aq:0<=e+16*k)(ar:0<=2*e+c+2*i)(au:0<=1+(-1)*r)(av:bZD7 m p n g e i w j f x K M)(aw:0<=-1+n)(ax:bZFX y t e c h)(ay:bZE8 f u)(az:bZCu i z)
 : False:=by
 exact Gap74.uci (jYB g t c f m p y j r e D z J K h u A L B w n M x N i k)
  (b 17 (axN 1 jVkx (l (q (a (a (a jVZ jVID) (v 7)) jVB7))) (l (o (q jV0z) (q jV00))) jVFg jVXV (l jVzf) (l jV01) jVPm jVGx jVeA jVJp jVCD jVCV jVBv (b 16 (l jVnS) jVCJ)) (b 26 (axH 17 jVCY jVB5 (l jVnE) jVCA jVPq jVMc jVXW jVMP (l (q jV0I))) (axH 26 (l (q (a jVW jVg))) jVXa jVfY jVCQ (l (q jVnL)) jVKc jVJr (l (q (a jVAV jVM))) (l (o (q (a jVFl jVJ)) (q (a jVf jVG)))))))
  (d 15 (uBa 0x3ff) (d 3 (d 19 (jU 15010068 0xd98454140c2122b00e37bc1741748ac93ce2bfbed8b3df40e50388ac457edef3b67) (d 1 (jU 6361612 0x166bd43cc3f90149e49844) (d 34 (s 4 6 4 0xbd1695) (jU 12847383 0x69f52c6b11c01043ed73d73473d71b4f5fec51f6ac2504825094d71afe033147b123)))) (d 19 (jU 17139989 0x185df7c804720a358e601e37ee0bf05f91cc99668e7f7ee8c10982f505e47308e7edfb8185d4735) (jU 8487187 0x33e028108d3493412bf72091a0be52192a))))
  (_6 (_2 S U) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 V aa) (_2 ab ac) (_q ad ae af) (_2 ag ah) (_2 ai aj) (_2 ak al) (_q am an ao) (_2 ap aq) (_2 ar au) (_2 av aw) (_q ax ay az)) (by decide +kernel)
lemma uCfq{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aI:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(n:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(z:bZDO zM zC zK)(b:bZAq zL zF zM zC zd zg)(A:(zy>=0))(c:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(B:cH4 zd zF zg zM zC zA zaz zT zJ)(D:bZBS zM zC zd zF zg zA zaz zT zJ)(J:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(K:bZAJ zpi zA zaz zM zC zd zF zy)(L:bZD0 zpi zT)(g:cH9 zs zzm zT zJ zgg zpi zF)(h:(zg>=0))(i:bZGT zgg)(M:cH42 zy zg zF zgg)(N:((((2*zL)+zF)%2)=zF))(S:bZDl zT zK)(U:bZIv zpi zT zJ)(V:bZFY zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH43 zg zM zC zA zaz zd zgg)(j:(zyy>=0))(ac:bZE9 zg zyy)(k:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ae:bZE5 zgg zzm)(m:bZFn zd zrp)(af:bZET zrp zd)(ag:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZEA zd zg zgg zrp)(o:bZp zK zL zF zs zA zaz zd zrp)(s:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(t:cH27 zg zyy zv)(ak:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(u:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZc zrp zd zg zzm zgg zyy)(au:bZAr zzm zT zJ zgg zs)(av:bZEm zgg zsec)(v:cH5 zsec zgg zzm zs zT)(aw:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(w:bZFS zd zzm)(x:bZJi zd zF zyy)(y:cH25 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(p:zs>0)(q:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ai:(8*(2*zgg+(1:ℤ)))>0)(r:¬(32*zJ>(8*(2*zgg+(1:ℤ))))):False:=by
 let aG:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aH:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aC:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aD:ℤ:=((zg-zyy)/2);let aB:ℤ:=((8*1+16*zgg-8*zzm)/16);let aE:ℤ:=((-zs-zT-8*zzm)/16);let aF:ℤ:=(max (16*aB+16*zzm) (16*aE+16*zzm))
 exact @uCmj zA zC zF zJ zK zL zM zT zaz zd aC aD aB zexc zg zgg aG aF aH zrp zs zsec zv zy zyy zzm
  om183
  om124
  om613
  om329
  om125
  om24
  om292
  om293
  (om99 n)
  (om71 a)
  (om179 b)
  (om3 c)
  d
  (om14 e)
  (om127 f)
  (om330 g)
  h
  (om136 i)
  j
  (om617 k)
  l
  (om110 m)
  (om95 o)
  (om126 s)
  (om52 t)
  (om364 u)
  (om294 v)
  (om225 w)
  (om412 x)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  om265
lemma uCmk{f i c h t u w p r e x y j k z m g A s B n D:ℤ}(J:bZFh z D p h k)(K:bZC3 j n x)(r2:0<=2*f+r)(r3:bZGl e c B f r)(r4:bZFD w i e c j)(r5:bZDk B)(r6:0<=c)(r7:0<=1+(-1)*c)(r8:bZHs e c j w i f r p h)(r9:bZBI g z)(L:0<=n)(M:0<=y)(N:0<=m)(S:bZFP t u c g f m)(U:bZE8 x s)(V:bZGh t u c g f e m p h s n)(aa:bZIY k A)(ab:0<=e+16*D)(ac:0<=i)(ad:0<=1+(-1)*r)(ae:bZD7 t u g f e n m p h s y A)(af:0<=-1+g)(ag:bZFX w i e c j)(ah:0<=-1+k)(ai:bZE8 h k)
 : False:=by
 exact Gap74.uci (jYC f i c h t u w p r e x y j k z m g A s B n D)
  (b 12 (axK 0 (l (o (q (a (a (a jVq jVKP) jVF) jVBP)) (q (a (a jVq jVI2) jVF)))) (l jV0x) jVCK jVk0 jVPs jVeF jVCD jVCV (l (o (q jVkv) (q (a (a (a (a (a (a (a jVWm jVAP) jVAx) (v 1)) jVAI) (v 8)) jVAk) jVEd)))) (l (o jVDb (q jVQO))) jVB1 jVEc) (axL 12 jVCY (l jVzZ) (l jVl5) (l jVza) (l (q (a jVI2 jVT))) jV0y jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVGu jVFF) jVAN) jVB9) jVE1) jVAe) (v 7)) jVB7) jVAq) jVAD) jVAo))) (l jVH2) jVST (l jVMt) jVPt))
  (d 9 (uBa 0x379) (d 0 (d 8 (uAE 0x13668) (jU 9568405 0x13f81915702709e18604ef3c34411810cf3c)) (d 8 (uAE 0x13668) (jU 9570581 0x7fd3f80e45509c27861813bcf0c13318314f3c))))
  (_6 J (_2 K r2) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 L M) N (_2 S U) V (_2 aa ab) ac (_2 ad ae) (_2 af ag) (_2 ah ai)) (by decide +kernel)
lemma uCfr{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(h:bZDv zA zaz)(k:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(v:bZDO zM zC zK)(w:bZAq zL zF zM zC zd zg)(x:(zy>=0))(b:(zy<=1))(c:(zF>=0))(d:(zF<=1))(y:((8*zzm)>=0))(e:cH4 zd zF zg zM zC zA zaz zT zJ)(z:bZBS zM zC zd zF zg zA zaz zT zJ)(A:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(B:bZAb zpi zA zaz zM zC zd zF zy)(D:bZD0 zpi zT)(f:cH6 zs zzm zT zJ zgg zpi zF)(J:(zg>=0))(K:bZFk zgg)(L:cH14 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZDl zT zK)(S:bZDE zpi zT zJ)(U:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(V:cH28 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ae:bZEP zgg zzm)(af:bZFn zd zrp)(j:bZET zrp zd)(ag:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZDI zd zg zgg zrp)(l:bZp zK zL zF zs zA zaz zd zrp)(ai:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(q:cH27 zg zyy zv)(r:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZT zrp zd zg zzm zgg zyy)(au:bZAU zzm zT zJ zgg zs)(s:bZED zgg zsec)(av:cH3 zsec zgg zzm zs zT)(aw:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(t:bZFS zd zzm)(aB:bZDz zd zF zyy)(u:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:zs>0)(n:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(o:(8*(2*zgg+(0:ℤ)))>0)(p:¬(32*zJ>(8*(2*zgg+(0:ℤ))))):False:=by
 let aD:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aC:ℤ:=((zg-zyy)/2)
 exact @uCmk zA zC zF zJ zK zL zM zT zaz zd aC zexc zg zgg aD zrp zs zsec zv zy zyy zzm
  om223
  om24
  (om40 h)
  (om99 k)
  (om71 a)
  (om3 b)
  c
  (om14 d)
  (om420 e)
  (om224 f)
  g
  i
  (om72 j)
  (om95 l)
  (om52 q)
  (om197 r)
  (om122 s)
  (om225 t)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
lemma uCml{h r c k n e A p B D t b x i y u f z w j g:ℤ}(J:(0<=-1+(-1)*b\/0<=-1+x))(K:bZC3 t j B)(r2:0<=(-1)*i+8*g+e+32*c)(r3:(0<=i+(-8)*g+(-1)*e+(-32)*c\/0<=-8+i+(-16)*b+(-1)*e))(r4:bZFA y i)(r5:0<=t)(r6:0<=b)(r7:bZBf r x)(r8:0<=j)(r9:bZLf k h A e c p t n)(L:0<=D)(M:(0<=-1+(-1)*b\/0<=(-1)*g))(N:0<=u)(S:bZFP k n r f h u)(U:bZE8 B w)(V:bZFj k n r f h p j e c w)(aa:(0<=-1+g+4*c+(-2)*b\/0<=(-1)*f+y))(ab:bZIY b z)(ac:0<=p+16*g)(ad:0<=1+(-1)*A)(ae:bZD7 k n f h p j u e c w D z)(af:0<=-1+f)(ag:bZE8 c b)
 : False:=by
 exact Gap74.uci (jYG h r c k n e A p B D t b x i y u f z w j g)
  (efX (l (o (q jVDn) jVLk)) (l (q (a (a jVGa jVh) jVAE))) (l (q (a (a (a jVk jVIQ) (v 5)) jVSX))) (l (o (q (a (a (a jVL jVKe) jVE) jVSY)) (q (a (a jVZq jVKV) jVE)))) (l (o jVFV (q (a jVq jVk)))) jVIt jVEc (l (q (a (v 1) jVN))) jVBe (l (o (q (a (a (a (a jVP jVAI) (v 6)) jVA8) jVSt)) jV02)) jVDD (l (o (q jVDn) jVDa)) jVCY (l (q (a (a (a jVmp jVr) (v 0)) jVEi))) jVSi (l (q (a (a (a (a (a (a (a jV03 (m (-92) jVc)) jVHl) (m 50 (v 7))) (m 50 jVh)) jVEm) jVSu) (m 25 jVZ)))) (l (o (q (a (a jVH8 jVBB) jVAD)) (q jVQO))) (l (q (a jVKV jVT))) (l (q (a (v 7) (m 16 jVS)))) (l jVP1) (l (q (a (a (a (a (a (a (a (a (a (a jVeI jVFF) jVAN) jVI8) jVGH) jVAe) (v 5)) jVSX) jVAq) jVAF) jVAo))) (l jVH2) jVeJ)
  (d 0 (s 3 4 2 0xd8) (d 11 (s 3 4 2 0xce) (d 16 (uAE 0x2551b) (d 4 (uDE 0x5374) (d 3 (d 9 (jU 16089237 0x47848e11b3e0923c8d40061f0041c2ee58c7a47846c7c042d247fcf808d446a5f010b4) (jU 8487058 0x8206d4cd0b4f5094e2fdcc669c)) (s 4 9 4 0x8521c2012))))))
  (_6 J K r2 (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 L) M (_2 N S) U (_2 V aa) ab (_2 ac ad) ae (_2 af ag)) (by decide +kernel)
lemma uCfs{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(r5:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(q:bZCI zM zC zd zF zg)(s:bZDO zM zC zK)(t:bZAq zL zF zM zC zd zg)(u:(zy>=0))(v:(zy<=1))(w:(zF>=0))(x:(zF<=1))(y:((8*zzm)>=0))(z:cH4 zd zF zg zM zC zA zaz zT zJ)(A:bZBS zM zC zd zF zg zA zaz zT zJ)(B:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAb zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(K:cH9 zs zzm zT zJ zgg zpi zF)(a:(zg>=0))(b:bZGT zgg)(c:cH22 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZDl zT zK)(N:bZDE zpi zT zJ)(S:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(U:cH32 zg zM zC zA zaz zd zgg)(d:(zyy>=0))(V:bZE9 zg zyy)(e:bZF zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(f:(zexc>=0))(g:bZE5 zgg zzm)(ac:bZFn zd zrp)(h:bZET zrp zd)(ad:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ae:bZEA zd zg zgg zrp)(i:bZp zK zL zF zs zA zaz zd zrp)(ah:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(l:cH27 zg zyy zv)(aj:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(m:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZc zrp zd zg zzm zgg zyy)(n:bZAr zzm zT zJ zgg zs)(o:bZEm zgg zsec)(ar:cH5 zsec zgg zzm zs zT)(au:bZDR zs zT zzm zph)(av:bZK zzm zT zJ zgg zph)(aw:bZB zL zF zd zzm zyy zT zrp zph)(ax:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(ay:cH1 zsec zT zzm zph)(p:bZFS zd zzm)(az:bZDz zd zF zyy)(r:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(j:zs>0)(af:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ag:(8*(2*zgg+(1:ℤ)))>0)(k:¬(32*zJ>(8*(2*zgg+(1:ℤ))))):False:=by
 let aC:ℤ:=(if 0<8*1+16*zgg then 1 else 0);let aB:ℤ:=((zg-zyy)/2);let aA:ℤ:=(min (8*zzm+zT+32*zJ) (8*1+16*zgg+zT));let aD:ℤ:=(max (0) (-aA))
 exact @uCml zA zF zJ zK zL zT zaz zd aB zexc zg zgg aC aA aD zrp zs zsec zv zyy zzm
  (by clear*-;omega)
  om24
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  a
  (om136 b)
  (by clear*-c;omega)
  d
  (om617 e)
  f
  (by clear*-g;omega)
  (om72 h)
  (om95 i)
  (om52 l)
  (om202 m)
  (by clear*-n;omega)
  (om215 o)
  (om225 p)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-j;omega)
  (by clear*-k;omega)
lemma uCmm{c i e n p g h r A B s j w t f x u y k z:ℤ}(D:bZFh w z g e j)(J:bZC3 s k A)(r2:0<=2*c+h)(r3:bZGl r i y c h)(r4:bZDk y)(r5:0<=i)(r6:0<=z)(r7:bZBI f w)(r8:0<=s)(r9:0<=k)(K:(0<=-2+(-1)*n+2*c+h+2*g+64*e\/0<=(-1)*r+(-1)*s+p+2*c+h+2*g+64*e))(L:0<=B)(M:0<=t)(N:bZFP n p i f c t)(S:bZE8 A u)(U:bZFj n p i f c r k g e u)(V:bZIY j x)(aa:0<=1+(-1)*h)(ab:bZGW n p f c r k t g e u B x)(ac:0<=-1+f)(ad:0<=-1+j)(ae:bZE8 e j)
 : False:=by
 exact Gap74.uci (jYE c i e n p g h r A B s j w t f x u y k z)
  (b 11 (b 5 (efE (l (o (q (a (a (a jVN jVN5) jVE) jVSY)) (q (a (a jVN jVKV) jVE)))) (l (q (a (a jVGa jVZ) jVAE))) jVWr jVzX) (axE 5 jVBr jVBe (l (o jVFV (q jVQX))) jVIt jVBo (l (o (q (a (a (a (a (a jVAc jVP) jVAI) (v 6)) jVA8) jVSt)) jV02)))) (axJ 11 jVDD jVCA (l (q jVzY)) (l (q (a jVAJ jVc))) (l (q (a (a (a (a (a (a (a jV03 (m (-92) jVK)) jVHl) (m 50 (v 7))) (m 50 jVZ)) jVEm) jVSu) (m 25 jVc)))) (l (q (a jVKV jVM))) (l jVP1) (l (q (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVBC) jVAu) jVG3) jVAN) jVI8) jVEv) jVAf) (v 5)) jVSX) jVAn) jVAF) jVAe))) (l jVLl) (l (q jVHO)) jVeJ))
  (d 7 (uBa 0x377) (d 0 (d 10 (jU 17170580 0xa67fd4cc2b2299c00d24242610d04a67064c90924248311063e0991210484168c90920c4) (jU 8519826 0xbfd432db0db0cb3cd1be118618b34)) (d 10 (jU 17170580 0x831fa99ff5330ac8a6700349090984341299c193242490920c50991210484168c90920c4) (jU 8519826 0xdfaff50cb6c36c32cf35118618b34))))
  (_6 D J r2 (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 K) L M N (_2 S U) V (_2 aa ab) ac (_2 ad ae)) (by decide +kernel)
lemma uCft{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(h:bZDv zA zaz)(k:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(s:bZCI zM zC zd zF zg)(u:bZDO zM zC zK)(v:bZAq zL zF zM zC zd zg)(w:(zy>=0))(a:(zy<=1))(b:(zF>=0))(x:(zF<=1))(c:((8*zzm)>=0))(y:cH4 zd zF zg zM zC zA zaz zT zJ)(z:bZBS zM zC zd zF zg zA zaz zT zJ)(A:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(B:bZAb zpi zA zaz zM zC zd zF zy)(D:bZD0 zpi zT)(d:cH6 zs zzm zT zJ zgg zpi zF)(e:(zg>=0))(J:bZFk zgg)(K:cH14 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZDl zT zK)(N:bZDE zpi zT zJ)(S:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(U:cH28 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(V:bZE9 zg zyy)(g:bZ3 zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(ac:bZEP zgg zzm)(ad:bZFn zd zrp)(j:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZDI zd zg zgg zrp)(l:bZp zK zL zF zs zA zaz zd zrp)(ah:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(p:cH27 zg zyy zv)(aj:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(q:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(r:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZDz zd zF zyy)(t:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:zs>0)(ag:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(n:(8*(2*zgg+(0:ℤ)))>0)(o:¬(32*zJ>(8*(2*zgg+(0:ℤ))))):False:=by
 let aD:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aC:ℤ:=((zg-zyy)/2)
 exact @uCmm zA zF zJ zK zL zT zaz zd aC zexc zg zgg aD zrp zs zsec zv zy zyy zzm
  om223
  om24
  (om40 h)
  (om99 k)
  (om3 a)
  b
  (om127 c)
  (om224 d)
  e
  f
  (by clear*-g;omega)
  i
  (om72 j)
  (om95 l)
  (om52 p)
  (om202 q)
  (om122 r)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
lemma uCmn{b w e f r s K j k c x y z g n A B t h D u J p i:ℤ}(L:bZG9 B i j f n)(M:bZC3 g p x)(r2:0<=(-2)*n+i+2*y)(r3:bZMg A y i)(r4:0<=2*b+k)(r5:bZGl c e J b k)(r6:bZFD K w c e g)(r7:bZDk J)(r8:0<=e)(r9:0<=i)(N:bZBI h B)(S:0<=g)(U:0<=n)(V:0<=p)(aa:(0<=-2+(-1)*r+2*b+k+2*j+64*f\/0<=(-1)*c+(-1)*g+s+2*b+k+2*j+64*f))(ab:0<=z)(ac:0<=t)(ad:bZFP r s e h b t)(ae:bZE8 x u)(af:bZFj r s e h b c p j f u)(ag:bZBf D A)(ah:0<=c+16*i)(ai:0<=1+(-1)*k)(aj:bZGW r s h b c p t j f u z D)(ak:0<=-1+h)(al:bZFX K w c e g)(am:bZE8 f n)
 : False:=by
 exact Gap74.uci (jYD b w e f r s K j k c x y z g n A B t h D u J p i)
  (efb (l (o (q (a (a (a jVr jVKM) jVF) jVBP)) (q (a (a (a jVBc jVr) jVKW) jVF)))) (l (q (a (a jVDk jVO) jVAG))) (l (q (a (a jVAi jVU) jVAH))) (l (q (a (a jVM jVKV) (m (-16) jVU)))) jVCK (l (q jVvl)) jVNu jVdq jVCD jVBy (l (o jVCh (q jVQT))) jVCA jVCJ jVCH (l (o (q (a (a (a (a (a jVAc jVY) jVAI) (v 8)) jVAk) jVEd)) (q (a (a (a (a (a (a jVC jVk) (v 5)) jVAI) (v 8)) jVAk) jVEd)))) jVEl jVB2 (l (q (a (a (a jVJq jVn) (v 0)) jVFb))) jVKQ (l (q (a (a (a (a (a (a (a jVSw (m (-92) jVZ)) jVHl) jVJF) (m 50 jVO)) jVCF) jVDF) (m 25 jVS)))) (l (q (a jVh jVo))) (l (q (a (v 9) (m 16 jVU)))) jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVXT jVHT) jVAN) jVB9) jVEb) jVAo) (v 7)) jVB7) jVA7) jVAP) jVAs))) (l jVLb) jVfl (l (q (a jVAV jVK))))
  (d 10 (uBa 0x3ba) (d 0 (d 14 (jU 17170582 0xb4713cc1d2679c0151f042210e049e716cc7c1279fe7c104066d00f83c43e04f819e713cfe7c104066) (jU 7440659 0x341294e84e84a5fbc719a5a2fa98)) (d 14 (jU 19333272 0x831fe1211533c2b2c533ca67c00dc909c261c341ca67c193c909ca67ff831d333c0f5436380f542144a67c533fe909c831c) (jU 9601174 0x37f0d587165db876e1cb97ff6a410b0408b8bfae6c))))
  (_6 L (_2 M r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 N) (_2 S U) V (_2 aa ab) (_2 ac ad) (_2 ae af) ag (_2 ah ai) (_2 aj ak) (_2 al am)) (by decide +kernel)
lemma uCfu{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aH:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(j:bZDv zA zaz)(m:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(w:bZDO zM zC zK)(x:bZAq zL zF zM zC zd zg)(y:(zy>=0))(b:(zy<=1))(c:(zF>=0))(z:(zF<=1))(d:((8*zzm)>=0))(A:cH4 zd zF zg zM zC zA zaz zT zJ)(B:bZBS zM zC zd zF zg zA zaz zT zJ)(D:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(J:bZAb zpi zA zaz zM zC zd zF zy)(K:bZD0 zpi zT)(e:cH9 zs zzm zT zJ zgg zpi zF)(f:(zg>=0))(g:bZGT zgg)(L:cH22 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZDl zT zK)(S:bZDE zpi zT zJ)(U:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(V:cH32 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(aa:bZE9 zg zyy)(i:bZ3 zK zA zaz zT zJ zd zg zL)(ac:bZA zd zF zg zT zA zaz zJ zyy zL)(k:(zexc>=0))(ad:bZE5 zgg zzm)(ae:bZFn zd zrp)(l:bZET zrp zd)(af:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZEA zd zg zgg zrp)(n:bZp zK zL zF zs zA zaz zd zrp)(ai:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(r:cH27 zg zyy zv)(ak:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(s:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZc zrp zd zg zzm zgg zyy)(au:bZAr zzm zT zJ zgg zs)(av:bZEm zgg zsec)(t:cH5 zsec zgg zzm zs zT)(aw:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(u:bZFS zd zzm)(aB:bZDz zd zF zyy)(v:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(o:zs>0)(p:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ah:(8*(2*zgg+(1:ℤ)))>0)(q:¬(32*zJ>(8*(2*zgg+(1:ℤ))))):False:=by
 let aG:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aD:ℤ:=((zg-zyy)/2);let aC:ℤ:=((8*1+16*zgg-8*zzm)/16);let aE:ℤ:=((-zs-zT-8*zzm)/16);let aF:ℤ:=(max (16*aC+16*zzm) (16*aE+16*zzm))
 exact @uCmn zA zC zF zJ zK zL zM zT zaz zd aD aC zexc zg zgg aF aG zrp zs zsec zv zy zyy zzm
  om329
  om24
  om292
  om293
  (om40 j)
  (om99 m)
  (om71 a)
  (om3 b)
  c
  (om127 d)
  (om330 e)
  f
  (om136 g)
  h
  (by clear*-i;omega)
  k
  (om72 l)
  (om95 n)
  (om52 r)
  (om202 s)
  (om294 t)
  (om225 u)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
lemma uCmo{c i b g p u w h r e x y j k z A m f B s D n t:ℤ}(J:bZC3 j n x)(K:bZFt z h t A)(r2:0<=2*c+r)(r3:bZJf e b D c r)(r4:bZFD w i e b j)(r5:bZDk D)(r6:0<=1+(-1)*b)(r7:0<=t)(r8:bZLk e b j w i c r h g)(r9:0<=3+h+2*p)(L:0<=n)(M:0<=y)(N:0<=m)(S:0<=14+6*p+(-4)*u+(-4)*b+(-1)*f+c+3*m)(U:bZE8 x s)(V:0<=16+8*p+(-2)*u+b+(-5)*f+2*c+4*e+2*m+(-1)*h+(-32)*g+2*s+4*n)(aa:bZIY k B)(ab:bZAt f z)(ac:bZPY A g t k)(ad:0<=i)(ae:0<=1+(-1)*r)(af:bZD8 p u f c e n m h g s y B)(ag:0<=-1+f)(ah:bZFX w i e b j)(ai:0<=-1+k)(aj:bZE8 g k)
 : False:=by
 exact Gap74.uci (jYF c i b g p u w h r e x y j k z A m f B s D n t)
  (efa (l jV04) (l (o jVFV (q jV05))) jVCK jVmt jVPs jVfU jVCV jVCH (l jV06) jVN3 jVCU jVEc jVCP (l (q (a (a (a jVXU jVg) (v 0)) jVFF))) jVPB (l (q (a (a (a (a (a (a (a (a (a jVnB (v 2)) jVfV) jVAI) jVB0) jVAj) jVF) jVBP) jVAt) jVFs))) (l jVnR) jVd8 (l (o (q (a jVM jVBC)) (q (a (a jVO jVM) jVAf)))) jVBr jVCQ (l jV07) (l jVJ4) jVST (l jVMt) jVPt)
  (d 1 (uDE 0x53f1) (d 18 (d 8 (uAE 0x136a8) (jU 9568406 0x13f819153fde04e13c30c09de987f84318314f3c)) (d 8 (uAE 0x136a8) (jU 9570581 0x3fe9fc06e29a7e09de7e18679e186a63062813bc))))
  (_6 J (_2 K r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 L) (_2 M N) S (_2 U V) aa (_2 ab ac) ad (_2 ae af) (_2 ag ah) (_2 ai aj)) (by decide +kernel)
lemma uCfv{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(h:bZDv zA zaz)(k:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(w:bZGP zM zC zK)(x:bZDF zL zF zM zC zd zg)(y:(zy>=0))(b:(zy<=1))(z:(zF>=0))(c:(zF<=1))(d:((8*zzm)>=0))(e:cH12 zd zF zg zM zC zA zaz zT zJ)(A:bZCj zM zC zd zF zg zA zaz zT zJ)(B:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAc zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(K:cH6 zs zzm zT zJ zgg zpi zF)(L:(zg>=0))(M:bZFk zgg)(N:cH14 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(f:bZGr zT zK)(U:bZDE zpi zT zJ)(V:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH29 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(ac:bZE9 zg zyy)(ad:bZF zK zA zaz zT zJ zd zg zL)(ae:bZA zd zF zg zT zA zaz zJ zyy zL)(i:(zexc>=0))(af:bZEP zgg zzm)(ag:bZFn zd zrp)(j:bZET zrp zd)(ah:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZDI zd zg zgg zrp)(l:bZC8 zK zL zF zs zA zaz zd zrp)(aj:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(q:cH27 zg zyy zv)(r:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(s:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(t:bZDR zs zT zzm zph)(u:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(v:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(m:zs>0)(n:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(o:(8*(2*zgg+(0:ℤ)))>0)(p:¬(32*zJ>(8*(2*zgg+(0:ℤ))))):False:=by
 let aC:ℤ:=((zg-zyy)/2);let aD:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmo zA zC zF zJ zK zL zM zT zaz zd aC zexc zg zgg aD zph zrp zs zsec zv zy zyy zzm
  om24
  om188
  (om40 h)
  (om184 k)
  (om71 a)
  (om3 b)
  (om14 c)
  (om127 d)
  (om771 e)
  (om328 f)
  g
  i
  (om72 j)
  (om495 l)
  (om52 q)
  (om765 r)
  (om122 s)
  (om189 t)
  (om761 u)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
lemma uCmp{e p b i j u x c g f D y J K r s L M z N w t A B S n h:ℤ}(U:0<=z+8*h+c+32*i)(V:bZG9 z h c i s)(r2:bZHK j e g c i D)(r3:bZC3 r n y)(r4:0<=(-2)*s+h+2*J)(r5:bZMg L J h)(r6:0<=M+c+8*h+8*N)(r7:0<=2*e+g)(r8:bZJf f b S e g)(r9:bZFD x p f b r)(aa:bZOg x p j)(ab:bZDk S)(ac:0<=b)(ad:0<=1+(-1)*b)(ae:0<=h)(af:bZBI t z)(ag:0<=r)(ah:0<=s)(ai:0<=3+c+2*j)(aj:0<=n)(ak:bZLf j e g c i f r u)(al:0<=K)(am:0<=w)(an:0<=14+6*j+(-4)*u+(-4)*b+(-1)*t+e+3*w)(ao:bZEf n f b e g c i j D B)(ap:bZE8 y B)(aq:bZIY s A)(ar:bZBf A L)(au:bZBf t M)(av:(0<=(-1)*u+(-1)*b+8*h+(-1)*c+(-1)*w\/0<=(-1)*u+(-1)*b+(-1)*f+(-1)*n+(-1)*c+(-8)*N))(aw:0<=p)(ax:0<=1+(-1)*g)(ay:bZD8 j u t e f n w c i B K A)(az:0<=-1+t)(aA:bZFX x p f b r)(aB:bZE8 i s)(aC:bZGm x p)(aD:(0<=-2+(-2)*f+(-1)*b+e+g\/0<=1+2*f+b+(-1)*e+(-1)*g))(aE:bZCu n y)
 : False:=by
 exact Gap74.uci (jYK e p b i j u x c g f D y J K r s L M z N w t A B S n h)
  (efn (l (q (a (a (a jVZ jVJt) (v 7)) jVB7))) (l (o (q jV0c) (q jV00))) jVFg (l jV0r) (l (q (a (a jVAe jVV) jVAL))) (l (q (a (a jVc jVLS) (m (-16) jVV)))) (l (q (a (a jVd3 jVJt) jVLV))) jVCK (l jVnG) jVGx jVMh (l (q jVHY)) jVCD jVCV jVCT (l jVnI) jVCJ jVCY jVN3 jVBv (l jVnE) jVCA jVB1 (l (q (a (a (a jVXU jVx) (v 0)) jVMb))) (l jVnJ) jVM4 jVfj (l (q (a jVO jVr))) (l (q (a jVW jVg))) (l (o (q (a (a (a jVWl jVJt) jVF) jVl)) (q (a (a (a jVd4 jV9) jVF) jVN5)))) jVBr jVCQ (l (q jV0s)) jVPu jVJr (l (q (a jVAV jVM))) (l jV08) (l (o (q (a (a (a (a jVAc jVAF) jVH) (v 0)) (v 8))) (q (a (a (a (a (k 1) jV6) (v 2)) jVj) jVA)))) (l (o (q (a jVG6 jVJ)) (q (a jVv jVG)))))
  (d 15 (uO 0xc6f) (d 1 (d 29 (d 36 (uAr 0x81235429) (d 20 (jU 6361487 0x1a3f80152538449c07bc6fd11) (d 37 (uAN 0x8acd128) (d 38 (uAN 0xa489623) (jU 11768213 0x37e5f0bc6ff830b7425f6f1bc8f035e6f19ca7425f3301c2f098076c4bd))))) (d 37 (uAN 0x8acd128) (d 38 (uAN 0xa489623) (d 20 (jU 9572760 0x7e7ac0e1c86678f3e3d78f0139e5ff45f1ff1c9819cc067d317d) (d 36 (uAr 0x81235429) (jU 11800984 0x11e0fc2f90c246a3c4794708e41c178470ce23cc7fbe618fc1324e17c1302731e9f99)))))) (d 20 (jU 11733271 0x25fc21a61cf39ce6484938393868d7ef1724ce091039c27f4e61669c) (jU 9568534 0x33f04a83766c99b062cafeea10454102360bf2c86658))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_q ab ac ad) (_2 ae af) (_q ag ah ai) (_2 aj ak) (_q al am an) (_2 ao ap) (_q aq ar au) (_2 av aw) (_q ax ay az) (_2 aA aB) (_q aC aD aE)) (by decide +kernel)
lemma uCfw{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(p:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(B:bZDF zL zF zM zC zd zg)(D:(zy>=0))(c:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(J:cH12 zd zF zg zM zC zA zaz zT zJ)(K:bZCj zM zC zd zF zg zA zaz zT zJ)(L:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(M:bZAc zpi zA zaz zM zC zd zF zy)(N:bZD0 zpi zT)(g:cH9 zs zzm zT zJ zgg zpi zF)(h:(zg>=0))(i:bZGT zgg)(S:cH22 zy zg zF zgg)(U:((((2*zL)+zF)%2)=zF))(j:bZGr zT zK)(V:bZDE zpi zT zJ)(aa:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(ac:cH33 zg zM zC zA zaz zd zgg)(k:(zyy>=0))(ad:bZE9 zg zyy)(l:bZF zK zA zaz zT zJ zd zg zL)(ae:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(af:bZE5 zgg zzm)(ag:bZFn zd zrp)(o:bZET zrp zd)(ah:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZEA zd zg zgg zrp)(q:bZC8 zK zL zF zs zA zaz zd zrp)(u:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(al:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZc zrp zd zg zzm zgg zyy)(aw:bZAr zzm zT zJ zgg zs)(w:bZEm zgg zsec)(x:cH5 zsec zgg zzm zs zT)(y:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(z:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(A:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(r:zs>0)(s:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(aj:(8*(2*zgg+(1:ℤ)))>0)(t:¬(32*zJ>(8*(2*zgg+(1:ℤ))))):False:=by
 let aI:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aD:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2);let aC:ℤ:=((8*1+16*zgg-8*zzm)/16);let aF:ℤ:=((-zs-zT-8*zzm)/16);let aG:ℤ:=(max (16*aC+16*zzm) (16*aF+16*zzm));let aH:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmp zA zC zF zJ zK zL zM zT zaz zd aD aE aC zexc zg zgg aG aH aI zph zrp zs zsec zv zy zyy zzm
  om613
  om329
  om125
  om24
  om292
  om293
  om494
  (om40 m)
  (om184 p)
  (om71 a)
  (om243 b)
  (om3 c)
  d
  (om14 e)
  (om127 f)
  (om330 g)
  h
  (om136 i)
  (om328 j)
  k
  (om617 l)
  n
  (om72 o)
  (om495 q)
  (om126 u)
  (om52 v)
  (om215 w)
  (om294 x)
  (om411 y)
  (by clear*-z;omega)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om480
  (by clear*-;omega)
  om265
lemma uCmq{c i e g w x y p r h z A s j B D J k f K t L n u:ℤ}(M:bZIc B y i h e s)(N:bZC3 s n z)(r2:bZFt D p u J)(r3:0<=2*c+r)(r4:bZJf h e L c r)(r5:0<=2*y+i)(r6:bZFD y i h e s)(r7:bZDk L)(r8:0<=1+(-1)*e)(r9:0<=u)(S:0<=1+(-1)*B+2*c+r+2*p+64*g)(U:0<=n)(V:0<=A)(aa:0<=k)(ab:bZNZ w x e f c k)(ac:bZE8 z t)(ad:0<=13+8*w+(-2)*x+e+(-5)*f+2*c+4*h+2*k+(-1)*p+(-32)*g+2*t+4*n)(ae:bZIY j K)(af:bZAt f D)(ag:bZPY J g u j)(ah:0<=i)(ai:0<=1+(-1)*r)(aj:bZD8 w x f c h n k p g t A K)(ak:0<=-1+f)(al:0<=-1+j)(am:bZE8 g j)
 : False:=by
 exact Gap74.uci (jYD c i e g w x y p r h z A s j B D J k f K t L n u)
  (b 13 (b 6 (b 3 (ebD (o jV0v jV0w) (q (a (a jVGz jVO) jVAG)) (o jVED (q (a (a (a jVo jVF) jVKM) jVPa)))) jVzc) (axF 6 jVPs jVdq jVCV jVBy (l (q (a (a (a (a jVD1 jVAI) (v 8)) jVAk) jVEd))) jVCH jVEc)) (axL 13 jVB2 (l (q (a (a (a jVXX jVn) (v 0)) jVFb))) jVKQ (l (q (a (a (a (a (a (a (a (a jV09 (m (-5) jVZ)) jVAI) jVB0) jVAz) jVF) jVBP) jVBO) jVEn))) (l (q (a jVI2 jVh))) (l jVnU) (l (o (q (a jVc jVBC)) (q (a (a jVU jVc) jVAf)))) jVBr jVCQ (l (q (a (a (a (a jVze jVB7) jVA7) jVAD) jVAs))) (l jVLb) (l jVMt) jVPt))
  (d 2 (uDE 0x53f2) (d 19 (d 0 (jU 8487064 0x13fc1003fb8130384204dc21fc02110447384) (jU 8487063 0x9fe093fb8130384204dc21fc02200447384)) (d 0 (jU 8487064 0xff4ff0400fee04c0e1081370a02110447384) (jU 8487063 0x7fa7f824fee04c0e1081370a02200447384))))
  (_6 M (_2 N r2) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 S) (_2 U V) aa (_2 ab ac) ad (_2 ae af) ag (_2 ah ai) (_2 aj ak) (_2 al am)) (by decide +kernel)
lemma uCfx{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aG:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(j:bZFT zd zF zy zA zaz)(r:bZDv zM zC)(a:bZCI zM zC zd zF zg)(v:bZGP zM zC zK)(w:bZDF zL zF zM zC zd zg)(x:(zy>=0))(b:(zy<=1))(y:(zF>=0))(c:(zF<=1))(d:((8*zzm)>=0))(z:cH12 zd zF zg zM zC zA zaz zT zJ)(e:bZCj zM zC zd zF zg zA zaz zT zJ)(A:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(B:bZAc zpi zA zaz zM zC zd zF zy)(D:bZD0 zpi zT)(J:cH6 zs zzm zT zJ zgg zpi zF)(K:(zg>=0))(L:bZFk zgg)(M:cH14 zy zg zF zgg)(N:((((2*zL)+zF)%2)=zF))(S:bZGr zT zK)(U:bZDE zpi zT zJ)(V:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH29 zg zM zC zA zaz zd zgg)(f:(zyy>=0))(ac:bZE9 zg zyy)(ad:bZF zK zA zaz zT zJ zd zg zL)(ae:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(af:bZEP zgg zzm)(ag:bZFn zd zrp)(i:bZET zrp zd)(ah:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZDI zd zg zgg zrp)(k:bZC9 zK zL zF zs zA zaz zd zrp)(ak:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(al:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(o:cH27 zg zyy zv)(p:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZT zrp zd zg zzm zgg zyy)(aw:bZAU zzm zT zJ zgg zs)(q:bZED zgg zsec)(ax:cH3 zsec zgg zzm zs zT)(s:bZDR zs zT zzm zph)(t:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(aB:bZG2 zd zzm)(aC:bZDz zd zF zyy)(u:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(l:zs>0)(aj:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(m:(8*(2*zgg+(0:ℤ)))>0)(n:¬(32*zJ>(8*(2*zgg+(0:ℤ))))):False:=by
 let aF:ℤ:=(min (zM+zC) (2*zd+zF+2*zg-2*zM-zC));let aD:ℤ:=((zg-zyy)/2);let aE:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmq zA zC zF zJ zK zL zM zT zaz zd aD zexc zg zgg aF aE zph zrp zs zsec zv zy zyy zzm
  om357
  om24
  om188
  (om40 g)
  (om184 j)
  (om40 r)
  (om71 a)
  (om3 b)
  (om14 c)
  (om127 d)
  (om764 e)
  f
  h
  (om72 i)
  (om362 k)
  (om52 o)
  (by clear*-p;omega)
  (om122 q)
  (om189 s)
  (om761 t)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
lemma uCmr{h m b n g j u p r c A w f x B D i e y z J t K:ℤ}(L:bZC3 f t A)(M:bZFt B p K D)(r2:0<=2*h+r)(r3:bZJf c b J h r)(r4:bZFD u m c b f)(r5:bZOg u m g)(r6:bZDk J)(r7:0<=b)(r8:0<=1+(-1)*b)(r9:bZLk c b f u m h r p n)(N:0<=x)(S:0<=t)(U:bZHn c f j p b n t)(V:0<=w)(aa:0<=i)(ab:bZNZ g j b e h i)(ac:bZE8 A z)(ad:bZJ1 g j b e h c i p n z t)(ae:bZIY x y)(af:bZAt e B)(ag:bZIp p K D j b c x f n i)(ah:0<=m)(ai:0<=1+(-1)*r)(aj:bZD8 g j e h c t i p n z w y)(ak:0<=-1+e)(al:bZFX u m c b f)(am:bZE8 n x)(an:bZGm u m)(ao:(0<=-2+(-1)*b+(-2)*g+e+w+y\/0<=1+b+2*g+(-1)*e+(-1)*w+(-1)*y))(ap:bZa b)(aq:(0<=-7+(-3)*c+r+(-1)*f+(-3)*g+2*j+e+(-1)*i\/0<=6+3*c+(-1)*r+f+3*g+(-2)*j+(-1)*e+i))(ar:bZV h)
 : False:=by
 exact Gap74.uci (jYF h m b n g j u p r c A w f x B D i e y z J t K)
  (efg (l jV04) (l (o jVFV (q jV05))) jVCK jVmt jVPs jVMh jVfU jVCD jVCV (l jV06) jVCA jVCU (l (o (q (a (a (a (a jVC jVN) jVE) jVF) jVH)) (q (a jVXZ jVx)))) jVEc jVCP (l jVzk) jVPB (l (q jVzl)) (l jVnR) jVd8 (l (o (q (a (a (a (a (a (a (a jVSx jVNv) jVFx) (v 5)) (v 2)) (v 9)) jVI2) jVI)) (q (a (a (a (a (a jVNv jVFx) jVBP) jVr) (v 9)) jVI)))) jVBr jVCQ (l jV07) (l jVJ4) jVST jVPt (l jV08) (l (o (q (a (a (a (a jVM0 jVAl) jVT) jVG) jVZ)) (q (a (a (a (a jVLt jVAu) jVg) jVJ) jVn)))) jVIL (l (o (q (a (a (a (a (a (a (a jVCN jVFP) (v 8)) jVN) jVHe) jVA8) jVT) jVr)) (q (a (a (a (a (a (a (a (k 6) jVHF) jVA) jVI) jVGN) jVAv) jVg) jVc)))) jVFQ)
  (d 1 (uDf 0x24c61) (d 20 (d 12 (d 9 JZ (jU 10649749 0x9fc0561dd9b2edc3b7265c7fe1a30a98289365c)) (d 9 JZ (jU 10651925 0x70a0c9931e6f060c793023a3f8aa80e04408263c))) (d 9 JZ (d 27 (uAr 0x81235024) (d 12 (jU 8489239 0xa3fed180e702e2730f82ee70fea1327204f9c) (d 28 (s 4 6 4 0x915657) (d 29 (jU 8489366 0x62a58c25281b3e30d836e07dbf42b1886229c) (d 30 (s 3 6 11 0x2079941354a448451) (d 31 (uD 0x1219a2) (jU 9603350 0x3870a65759a0d9b2e77315d70e7cbfcb5197040cf65c))))))))))
  (_6 (_2 L M) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 N S) (_2 U V) (_2 aa ab) (_2 ac ad) (_2 ae af) (_2 ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_2 ao ap) (_2 aq ar)) (by decide +kernel)
lemma uCfy{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aE:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(j:bZDv zA zaz)(m:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(x:bZDF zL zF zM zC zd zg)(y:(zy>=0))(c:(zy<=1))(d:(zF>=0))(e:(zF<=1))(z:((8*zzm)>=0))(f:cH12 zd zF zg zM zC zA zaz zT zJ)(A:bZCj zM zC zd zF zg zA zaz zT zJ)(B:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAc zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(K:cH9 zs zzm zT zJ zgg zpi zF)(L:(zg>=0))(g:bZGT zgg)(M:cH22 zy zg zF zgg)(N:((((2*zL)+zF)%2)=zF))(S:bZGr zT zK)(U:bZDE zpi zT zJ)(V:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH33 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(ac:bZE9 zg zyy)(ad:bZF zK zA zaz zT zJ zd zg zL)(i:bZA zd zF zg zT zA zaz zJ zyy zL)(k:(zexc>=0))(ae:bZE5 zgg zzm)(af:bZFn zd zrp)(l:bZET zrp zd)(ag:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZEA zd zg zgg zrp)(n:bZC9 zK zL zF zs zA zaz zd zrp)(aj:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(r:cH27 zg zyy zv)(al:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(s:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZc zrp zd zg zzm zgg zyy)(av:bZAr zzm zT zJ zgg zs)(t:bZEm zgg zsec)(aw:cH5 zsec zgg zzm zs zT)(u:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(v:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(w:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(o:zs>0)(p:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ai:(8*(2*zgg+(1:ℤ)))>0)(q:¬(32*zJ>(8*(2*zgg+(1:ℤ))))):False:=by
 let aC:ℤ:=((zg-zyy)/2);let aD:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmr zA zC zF zJ zK zL zM zT zaz zd aC zexc zg zgg aD zph zrp zs zsec zv zy zyy zzm
  om24
  om188
  (om40 j)
  (om184 m)
  (om71 a)
  (om243 b)
  (om3 c)
  d
  (om14 e)
  (om771 f)
  (om136 g)
  h
  (om496 i)
  k
  (om72 l)
  (om362 n)
  (om52 r)
  (om363 s)
  (om215 t)
  (om189 u)
  (om418 v)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
  om480
  (by clear*-;omega)
  om18
  (by clear*-;omega)
  om8
lemma uCms{e k g c p t u h i b y z A B f n D J w x K r j L:ℤ}(M:bZFh J L h c n)(N:bZEH D b g f u k e i)(r2:bZBg D y)(r3:bZHK p e i h c z)(r4:bZC3 f j A)(r5:0<=2*e+i)(r6:bZFD u k b g f)(r7:0<=1+(-1)*g)(r8:0<=L)(r9:bZHs b g f u k e i h c)(S:bZBI x J)(U:bZIL b g f e i h c y n)(V:0<=j)(aa:bZHC b f t p e i h c)(ab:bZMN f c j b g h t)(ac:0<=B)(ad:bZAt b w)(ae:bZEf j b g e i h c p z r)(af:bZE8 A r)(ag:bZIj p t g x e b j w h c r)(ah:bZIY n K)(ai:0<=k)(aj:0<=1+(-1)*i)(ak:bZD7 p t x e b j w h c r B K)(al:bZFX u k b g f)(am:0<=-1+n)(an:bZHD c n)(ao:0<=(-1)*f)
 : False:=by
 exact Gap74.uci (jYD e k g c p t u h i b y z A B f n D J w x K r j L)
  (efc (l (o (q (a (a (a jVg jVKM) jVF) jVBP)) (q (a (a jVg jVDr) jVF)))) (l jV1A) jVdy (l jVnK) (l jVvk) jVCK jVGx jVCV jVBy jVnV (l (o jVDW (q (a jVi jVT)))) jVfi jVCH (l jVXh) (l (o (q (a (a jVK jVBP) jVb)) (q jVeB))) jVCA (l (q (a jVC jVZ))) (l (q (a (a (a jVzd (v 4)) jVAD) jVW))) (l (q (a jVAP jVW))) (l (q (a (a (a (a (a (a (a (a jVXb (m (-44) jVh)) jVN4) jVIO) jVNv) (m 12 jVZ)) jVF) jVBP) jVFs))) (l (q (a jVDr jVS))) jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVGu jVJ8) jVAN) jVB9) jVEb) jVAq) (v 7)) jVB7) jVA6) jVAf) jVA7))) jVJr jVLU jVMd jVN2)
  (d 13 (jU 13896082 0x56e75ff888af0dc615f82c8b28ccf02bf3cf22d36e341b6459467) (d 14 (s 4 9 5 0x1080428221c) (d 9 (uAE 0x126e9) (d 10 (jU 12814739 0xb3887e93f9b80d0f8808ca39a71109bcca34c431c721918ca9) (d 0 (jU 10684693 0x3b06facfb4820e5002136494188084cc1a067971a0e21730) (d 1 (jU 11763862 0x3bb07f4a116580486b3258649a430886464a619068868804064) (jU 12845207 0x3bd83fd2c230209700c8759c970cc9b21c230cc655345c11c87444110cc)))))))
  (_6 M (_2 N r2) (_2 r3 r4) (_2 r5 r6) r7 (_2 r8 r9) (_2 S U) (_2 V aa) ab (_2 ac ad) (_2 ae af) (_2 ag ah) ai (_2 aj ak) (_2 al am) (_2 an ao)) (by decide +kernel)
lemma uCfz{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aH:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(j:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(v:bZDO zM zC zK)(w:bZAq zL zF zM zC zd zg)(x:(zy>=0))(y:(zy<=1))(z:(zF>=0))(b:(zF<=1))(c:((8*zzm)>=0))(d:cH4 zd zF zg zM zC zA zaz zT zJ)(A:bZBS zM zC zd zF zg zA zaz zT zJ)(B:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAJ zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(e:cH6 zs zzm zT zJ zgg zpi zF)(K:(zg>=0))(L:bZFk zgg)(M:cH35 zy zg zF zgg)(N:((((2*zL)+zF)%2)=zF))(S:bZDl zT zK)(U:bZIv zpi zT zJ)(f:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(V:cH36 zg zM zC zA zaz zd zgg)(g:(zyy>=0))(aa:bZE9 zg zyy)(h:bZF zK zA zaz zT zJ zd zg zL)(i:bZA zd zF zg zT zA zaz zJ zyy zL)(k:(zexc>=0))(ac:bZEP zgg zzm)(l:bZFn zd zrp)(ad:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZDI zd zg zgg zrp)(ag:bZp zK zL zF zs zA zaz zd zrp)(q:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(r:cH27 zg zyy zv)(aj:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(s:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(t:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZJi zd zF zyy)(u:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ah:zs>0)(m:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(n:(8*(2*zgg+(0:ℤ)))>0)(o:32*zJ>(8*(2*zgg+(0:ℤ))))(p:¬(zg>0)):False:=by
 let aG:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz-0+0));let aD:ℤ:=((1+aC)/2);let aE:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2)
 exact @uCms zA zC zF zJ zK zL zM zT zaz zd aD aE aF zexc zg zgg aC aG zrp zs zsec zv zyy zzm
  om223
  (by clear*-;omega)
  (by clear*-;omega)
  om125
  om24
  (om40 j)
  (om71 a)
  (om14 b)
  (om127 c)
  (om420 d)
  (om224 e)
  (by clear*-f;omega)
  g
  (om332 h)
  (om331 i)
  k
  (om110 l)
  (om126 q)
  (om52 r)
  (om364 s)
  (om122 t)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
lemma uCmt{f i b g j r n h k c J K L x M e p y N s z t A B D u w:ℤ}(S:bZKj y n i c b e)(U:bZDK y n i c b e)(r2:0<=s)(r3:bZEH s c b e n i f k)(r4:bZBg s x)(r5:bZHK j f k h g J)(r6:bZC3 e u K)(r7:bZFt N h w z)(r8:bZAf z L)(r9:0<=2*f+k)(V:bZFD n i c b e)(aa:bZKI n i j)(ab:bZMm r b y)(ac:0<=b)(ad:0<=1+(-1)*b)(ae:0<=w)(af:0<=16+(-1)*c+(-1)*b+(-1)*e+2*f+k+h+32*g+x+32*p)(ag:0<=p)(ah:0<=h+2*j)(ai:0<=u)(aj:bZHC c e r j f k h g)(ak:0<=M)(al:bZAt c t)(am:bZFP j r b A f t)(an:bZEf u c b f k h g j J D)(ao:bZE8 K D)(ap:bZIY p B)(aq:bZAt A N)(ar:bZIp h w z r b c p e g t)(au:bZMg B L w)(av:0<=i)(aw:0<=1+(-1)*k)(ax:bZD7 j r A f c u t h g D M B)(ay:bZFX n i c b e)(az:bZHD g p)(aA:0<=(-1)*e)(aB:bZV f)(aC:bZBP s x)(aD:bZa g)
 : False:=by
 exact Gap74.uci (jYK f i b g j r n h k c J K L x M e p y N s z t A B D u w)
  (efn jVWi jVNs jVBe (l (o jVDW (q (a (a (a (a (a jVkm jVAX) jVQ) jVe) jVAN) jVA)))) (l (q (a jVId jVAf))) jVFg (l (q (a (a jVEG jVv) jVAH))) (l (o jVCh (q (a (a (a jVn jVF) jVNH) jVKe)))) (l (q (a jVIr jVAL))) jVCK jVMa jVFf jVSO jVCD jVCV jVCT jV1B jVCP jVFy jVBv (l jV1D) jVCJ jVXc jVfd (l (q (a jV0e jVf))) jVVu (l (q (a jVEa jVU))) (l (q (a jVb jVZ))) (l (o (q (a (a (a (a (a (a (a jVSx jVJt) jVIQ) (v 5)) (v 2)) (v 9)) jVEa) jVM)) (q (a (a (a (a (a jVJt jVIQ) jVBP) jVx) (v 9)) jVM)))) (l (q (a (a jVU jVLS) (m (-16) jVV)))) jVBr jVCQ (l (q (a (a (a (a (a (a (a jV0E jVH0) jVA6) (v 7)) jVB7) jVBN) jVAi) jVA2))) jVPp jVSW jVPv jVFQ (l (o (q (a jVF5 jVL)) (q (a jVh jVk)))) jVHG)
  (d 28 (d 7 (jU 8489365 0xfcd046426180811d181bfcc3e60f80fb008b) (d 1 (jU 10619157 0x505fa45117cf2cec114b5521fd4395042fcedc18b8) (d 20 (jU 9570583 0x2d4c328ecb1c30cdc714339feb9b0158873b0c3763) (d 36 (uD 0x111aa9) (d 37 (uA 0xa04142) (d 38 (uD 0x10d831) (d 3 (jU 10684697 0x1ffb3132f55c14cf047b71f2f33cef2d2f5cc1fee104324c7fb72f5ccc43) (jU 11798809 0x33fd6a448407534e34f5cd726c9b3111949b2749b0ccee5d186339b3d726cc04b73463)))))))) (d 7 (jU 10684824 0x2f27f820f0b1be3e4e31c5c1c9c7c638393fccff83390461ff4e0e2eb) (d 1 (jU 9572759 0x8e3fe103065c04e59741b8e5c387fd1fc72660181fcb0e999) (jU 7377302 0x223fa0301202b41a4c43fa3e48c00f80a531))))
  (_6 (_2 S U) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 V) (_q aa ab ac) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_q ak al am) (_2 an ao) (_q ap aq ar) (_2 au av) (_q aw ax ay) (_2 az aA) (_q aB aC aD)) (by decide +kernel)
lemma uCf0{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(l:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(c:bZAq zL zF zM zC zd zg)(z:(zy>=0))(A:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(B:cH4 zd zF zg zM zC zA zaz zT zJ)(D:bZBS zM zC zd zF zg zA zaz zT zJ)(g:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(J:bZAJ zpi zA zaz zM zC zd zF zy)(K:bZD0 zpi zT)(L:cH9 zs zzm zT zJ zgg zpi zF)(M:(zg>=0))(h:bZGT zgg)(N:cH42 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(i:bZDl zT zK)(U:bZIv zpi zT zJ)(V:bZFY zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH43 zg zM zC zA zaz zd zgg)(j:(zyy>=0))(ac:bZE9 zg zyy)(k:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(m:(zexc>=0))(ae:bZE5 zgg zzm)(n:bZFn zd zrp)(af:bZET zrp zd)(ag:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZEA zd zg zgg zrp)(o:bZp zK zL zF zs zA zaz zd zrp)(s:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(t:cH27 zg zyy zv)(al:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZc zrp zd zg zzm zgg zyy)(aw:bZAr zzm zT zJ zgg zs)(u:bZEm zgg zsec)(ax:cH5 zsec zgg zzm zs zT)(v:bZDR zs zT zzm zph)(ay:bZK zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(w:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(x:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZJi zd zF zyy)(y:cH25 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ai:zs>0)(p:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(aj:(8*(2*zgg+(1:ℤ)))>0)(q:32*zJ>(8*(2*zgg+(1:ℤ))))(r:¬(zg>0)):False:=by
 let aI:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aC)/2);let aD:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2);let aG:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aF:ℤ:=((8*zph)/16)
 exact @uCmt zA zC zF zJ zK zL zM zT zaz zd aD aE aF aH zexc zg zgg aI aG aC zph zrp zs zsec zv zyy zzm
  om183
  om124
  om358
  om167
  om168
  om125
  om24
  om188
  om497
  (om40 l)
  (om71 a)
  (om158 b)
  (om179 c)
  d
  (om14 e)
  (om127 f)
  (om504 g)
  (om136 h)
  (om166 i)
  j
  (om332 k)
  m
  (om110 n)
  (om95 o)
  (om126 s)
  (om52 t)
  (om215 u)
  (om189 v)
  (om418 w)
  (om499 x)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  om8
  om490
  om18
lemma uCmu{c m e j k s t g h f y z A B i p D J x K L M n u N w S r U:ℤ}(V:bZEH J f e i t m c h)(r1:bZBg J A)(r2:0<=1+x+(-8)*t+(-4)*m)(r3:bZIE x t m c h f e S)(r4:bZJh K c h x)(r5:bZHK k c h g j y)(r6:bZC3 i r z)(r7:bZFt D g U L)(r8:0<=2*c+h)(r9:bZFD t m f e i)(aa:0<=S)(ab:0<=e)(ac:0<=1+(-1)*e)(ad:bZIL f e i c h g j A p)(ae:bZAt M K)(af:bZHR M g)(ag:0<=g+2*k)(ah:0<=r)(ai:bZHC f i s k c h g j)(aj:0<=B)(ak:bZAt f n)(al:0<=n)(am:bZFP k s e u c n)(an:bZEf r f e c h g j k y w)(ao:bZE8 z w)(ap:bZGh k s e u c f n g j w r)(aq:bZIY p N)(ar:bZAt u D)(au:bZIM g U L s e f p i j n)(av:0<=m)(aw:0<=1+(-1)*h)(ax:bZD7 k s u c f r n g j w B N)(ay:bZFX t m f e i)(az:0<=-1+p)(aA:bZHD j p)(aB:0<=(-1)*i)
 : False:=by
 exact Gap74.uci (jYJ c m e j k s t g h f y z A B i p D J x K L M n u N w S r U)
  (b 18 (b 9 (axF 1 jV1E (l jVmx) (l jVmy) (l jVmz) jVFg (l (q (a (a jVD1 jVX) jVAH))) (b 8 (l (o jVDb jV1F)) jVCK)) (axH 9 jVGx jVCT jVCD jVCV jVXi (l (q jVd5)) (l jVm0) jVFy jVCR)) (b 27 (axH 18 (l jVXh) jVCA (l jVm2) jVCH jVfZ (l (q jVz4)) (l (q (a jVAD jVv))) (l jVz5) (l (q (a jVDr jVf)))) (axH 27 (l (q (a jVR jVc))) (l (o (q (a (a (a (a (a (a (a (v 7) jVXk) jVIQ) (v 5)) (v 2)) (v 9)) jVDr) jVK)) (q (a (a jV1G (v 9)) jVK)))) jVBr jVCQ (l (q (a (a jVm4 jVAf) jVBN))) jVJr jVLU jVMd jVN2)))
  (d 18 (jU 8456592 0x8e7e6092709a111e309b14825f1a2b) (d 4 (d 7 (jU 10621331 0x384fe47f5c1a31e0cba71e1d204367f032e113) (d 28 (jU 9537943 0xa2feafcd84642708425672846843a7c108449) (jU 9539988 0x285fc9fd609208e096a8e1a411a7e04b093))) (d 3 (d 7 (jU 14977303 0x1af08bfa3bfb6b8735619af0a641cc3e6a735e21c839888111bad5163ec619073110227) (d 28 (d 0 (jU 11766041 0x1dc37f3ffb7627311708bbb9f734ebdcc67730c06379cb3361b045ddcc3018db8dc) (jU 11766041 0x770dfcffedd89c3608b845ddcfb9a75ee633b986031bce5ad3045ddcc3018db8dc)) (jU 11733272 0x3f4a7eb7f6c091fc7c62789966132c404c4341818c756c50f8c4c6067))) (d 7 (jU 10619159 0x9e4fe8fe31c3533c337373f1d50437392cccdc42445) (d 28 (jU 11667736 0x7f2bf9ffc21867658eae6e6e013b7208333f24ecdc83c65) (jU 12781848 0x27e77fa7fe084c3ce727270337cc11ee71f35c5c5de71839cdf17270f5))))))
  (_6 (_2 V r1) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_2 ab ac) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_q ao ap aq) (_2 ar au) (_2 av aw) (_2 ax ay) (_q az aA aB)) (by decide +kernel)
lemma uCf1{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(A:bZDO zM zC zK)(B:bZAq zL zF zM zC zd zg)(b:(zy>=0))(D:(zy<=1))(c:(zF>=0))(d:(zF<=1))(J:((8*zzm)>=0))(K:cH4 zd zF zg zM zC zA zaz zT zJ)(L:bZBS zM zC zd zF zg zA zaz zT zJ)(e:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(f:bZAb zpi zA zaz zM zC zd zF zy)(g:bZD0 zpi zT)(M:cH6 zs zzm zT zJ zgg zpi zF)(N:(zg>=0))(S:bZFk zgg)(U:cH14 zy zg zF zgg)(V:((((2*zL)+zF)%2)=zF))(h:bZDl zT zK)(aa:bZDE zpi zT zJ)(ac:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(ad:cH28 zg zM zC zA zaz zd zgg)(i:(zyy>=0))(ae:bZE9 zg zyy)(j:bZF zK zA zaz zT zJ zd zg zL)(af:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ag:bZEP zgg zzm)(m:bZFn zd zrp)(n:bZET zrp zd)(ah:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZDI zd zg zgg zrp)(o:bZp zK zL zF zs zA zaz zd zrp)(t:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(u:cH27 zg zyy zv)(v:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(w:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(x:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(y:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZDz zd zF zyy)(z:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aj:zs>0)(p:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(q:(8*(2*zgg+(0:ℤ)))>0)(r:32*zJ>(8*(2*zgg+(0:ℤ))))(s:¬(zg>0)):False:=by
 let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aC)/2);let aD:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aI:ℤ:=(max (2*zA+zaz+3*0) (aD));let aE:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2);let aG:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmu zA zC zF zJ zK zL zM zT zaz zd aE aF aH zexc zg zgg aG aC aD aI zph zpi zrp zs zsec zv zy zyy zzm
  om167
  om168
  om413
  om414
  om415
  om125
  om24
  om188
  (om40 k)
  (om71 a)
  b
  c
  (om14 d)
  (om271 e)
  (om416 f)
  (om12 g)
  (om166 h)
  i
  (om332 j)
  l
  (om110 m)
  (om72 n)
  (om95 o)
  (om126 t)
  (om52 u)
  (om197 v)
  (om122 w)
  (om189 x)
  (om365 y)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
lemma uCmv{f g b h x t i j k c y z A e n B D J p u K L r w M N S s U:ℤ}(V:bZEH J c b e i g f k)(r1:bZBg J z)(r2:0<=1+p+(-8)*i+(-4)*g)(r3:bZIE p i g f k c b S)(r4:bZBf u p)(r5:bZJh u f k p)(r6:(0<=-1+(-1)*n\/0<=-1+B))(r7:bZC3 e s y)(r8:bZFt D j U K)(r9:0<=2*f+k)(aa:bZFD i g c b e)(ab:bZKI i g x)(ac:0<=S)(ad:0<=1+(-1)*b)(ae:bZJA c b e i g f k j h)(af:0<=16+(-1)*c+(-1)*b+(-1)*e+2*f+k+j+32*h+z+32*n)(ag:bZAt L u)(ah:bZHR L j)(ai:0<=n)(aj:bZBf b B)(ak:0<=s)(al:bZHn c e t j b h s)(am:0<=A)(an:bZAt c r)(ao:bZFP x t b w f r)(ap:bZE8 y N)(aq:bZIY n M)(ar:bZAt w D)(au:bZIp j U K t b c n e h r)(av:0<=g)(aw:0<=1+(-1)*k)(ax:bZD7 x t w f c s r j h N A M)(ay:bZFX i g c b e)(az:bZHD h n)(aA:0<=(-1)*e)(aB:bZa h)
 : False:=by
 exact Gap74.uci (jYJ f g b h x t i j k c y z A e n B D J p u K L r w M N S s U)
  (efk (l (o jVCk jV0t)) (l (q (a jVIM jVAD))) (l jVmx) (l jVmy) jVaF (l jVmz) (l (o (q jVHq) jVKl)) (l (q (a (a jVDk jVX) jVAG))) (l (o jVDb jV1F)) jVCK jVNu jVFf jVCT jVCV (l (o (q jV0u) (q (a (a (a (a (a (a (a jVGv jVAT) jVAy) jVe) jVAN) jVA) jVAh) jVIR)))) (l (q (a (a (a (a (a (a (a jVnW jVk) jVAI) (v 8)) (v 7)) jVB7) jVG) (m 32 jVK)))) (l (q jVd5)) (l jVm0) jVCJ (l (q (a (v 2) jVo))) jVCR (l (o (q jVzt) (q (a jVXZ jVm)))) jVEl (l jVm2) jVfZ jVZ9 (l (q (a jVKW jVf))) (l (q (a jVR jVc))) (l (o (q (a (a (a (a (a (a (a jVSx jVXk) jVIQ) (v 5)) (v 2)) (v 9)) jVKW) jVL)) (q (a (a jV1G (v 9)) jVL)))) jVBr jVCQ (l (q (a (a jVm4 jVAP) jVBN))) jVfl (l jVk3) (l jVJx) jVHG)
  (d 6 (uBa 0x376) (d 14 (uAE 0x127ae) (d 5 (jU 9540106 0x7fc6ddff18679343e0042) (d 3 (d 28 (d 8 Ja (d 21 (d 35 (uWx 0x37e8aa029d0a112214e23888226f8204c0e60c5088202617) (d 0 (jU 9603354 0x7fd755873d9b2e5c39dc99720660c64b39021b2e403198d830) (jU 11798812 0x67fab5534360f0bb2ec9b26c2d0449b27c9b168cd0342ac965233772ec9b16834334355154))) (uWx 0x2087fb4053a14224429c47010422ef8204c0e60c5088202617))) (d 8 Ja (jU 10651929 0x7727f6b1014e9d2e5c2811d73b9d7f10218011ac6093a5cc8647))) (jU 7377417 0x1c7fedfc0191b10f)))))
  (_6 (_2 V r1) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_2 ab ac) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_q ao ap aq) (_2 ar au) (_2 av aw) (_2 ax ay) (_q az aA aB)) (by decide +kernel)
lemma uCf2{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(y:bZAq zL zF zM zC zd zg)(c:(zy>=0))(z:(zy<=1))(A:(zF>=0))(d:(zF<=1))(B:((8*zzm)>=0))(e:cH4 zd zF zg zM zC zA zaz zT zJ)(D:bZBS zM zC zd zF zg zA zaz zT zJ)(f:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(g:bZAb zpi zA zaz zM zC zd zF zy)(h:bZD0 zpi zT)(J:cH9 zs zzm zT zJ zgg zpi zF)(K:(zg>=0))(i:bZGT zgg)(j:cH22 zy zg zF zgg)(L:((((2*zL)+zF)%2)=zF))(M:bZDl zT zK)(N:bZDE zpi zT zJ)(S:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(U:cH32 zg zM zC zA zaz zd zgg)(k:(zyy>=0))(V:bZE9 zg zyy)(aa:bZF zK zA zaz zT zJ zd zg zL)(l:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ac:bZE5 zgg zzm)(o:bZFn zd zrp)(ad:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(p:bZp zK zL zF zs zA zaz zd zrp)(ai:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(t:cH27 zg zyy zv)(ak:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZc zrp zd zg zzm zgg zyy)(av:bZAr zzm zT zJ zgg zs)(u:bZEm zgg zsec)(aw:cH5 zsec zgg zzm zs zT)(v:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(w:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZDz zd zF zyy)(x:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ag:zs>0)(q:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ah:(8*(2*zgg+(1:ℤ)))>0)(r:32*zJ>(8*(2*zgg+(1:ℤ))))(s:¬(zg>0)):False:=by
 let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aC)/2);let aD:ℤ:=(max (8*zM+4*zC+4*0-1) (4*zM+2*zC+4*zA+2*zaz+2*0-4*zd-2*zF-zy));let aI:ℤ:=(max (2*zA+zaz+3*0) (aD));let aF:ℤ:=(if 0<8*1+16*zgg then 1 else 0);let aE:ℤ:=((zg-zyy)/2);let aG:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmv zA zC zF zJ zK zL zM zT zaz zd aE aH zexc zg zgg aF aG aC aD aI zph zpi zrp zs zsec zv zy zyy zzm
  om167
  om168
  om413
  om414
  (by clear*-;omega)
  om415
  (by clear*-;omega)
  om24
  om188
  (om40 m)
  (om71 a)
  (om158 b)
  c
  (om14 d)
  (om619 e)
  (om504 f)
  (om416 g)
  (om12 h)
  (om136 i)
  (by clear*-j;omega)
  k
  (om496 l)
  n
  (om110 o)
  (om95 p)
  (om52 t)
  (om215 u)
  (om189 v)
  (om418 w)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  om18
lemma uCmw{e p b h i j u g k c w x y z f t A B D J m r K s n L:ℤ}(M:bZDK A u p c b f)(N:bZEH D c b f u p e k)(r2:bZBg D y)(r3:bZOG i e k g h w)(r4:bZC3 f n x)(r5:bZFt B g L J)(r6:0<=2*e+k)(r7:bZFD u p c b f)(r8:bZMm j b A)(r9:0<=1+(-1)*b)(S:bZIL c b f e k g h y t)(U:0<=n)(V:bZJF c f j i e k g h)(aa:0<=z)(ab:bZAt c m)(ac:0<=m)(ad:bZFP i j b r e m)(ae:bZJt n c b e k g h i w s)(af:bZE8 x s)(ag:bZGh i j b r e c m g h s n)(ah:bZFj i j b r e c n g h s)(ai:bZIY t K)(aj:bZAt r B)(ak:bZIM g L J j b c t f h m)(al:0<=p)(am:0<=1+(-1)*k)(an:bZGW i j r e c n m g h s z K)(ao:bZFX u p c b f)(ap:0<=-1+t)(aq:0<=(-1)*f)
 : False:=by
 exact Gap74.uci (jYB e p b h i j u g k c w x y z f t A B D J m r K s n L)
  (efe jVPw jVnN (l jVnO) jVXS jVXV (l (o jVCk (q (a (a jVSS jVKI) jVN5)))) jVCK jVGx jVeA jVCV jVXi jVB5 jVm9 jVCA jVNn jVB1 jVdk (l jV1H) jVM4 (l (q (a (a (a (a (a (a (a (a jVP0 jVL2) jVAI) jVB0) jVBO) jVF) jVBP) jVBD) jVFY))) (l (q jVzy)) jVfj (l (q (a jVx jVT))) (l (o (q (a (a (a (a (a (a (a (v 7) jVID) jVLV) (v 5)) (v 2)) (v 9)) jVDr) jVK)) (q (a (a (a (a (a jVID jVLV) jVBP) jVl) (v 9)) jVK)))) jVBr jVCQ (l (q (a (a (a (a jV1I jVB7) jVA2) jVAf) jVA4))) jVJr jVLU jVN2)
  (d 12 (jU 8454416 0x113f4122c26c109c84cc2413650b) (d 5 (jU 8489236 0xc9f8104bc09b0318426136cc1a31c637) (d 0 (d 23 (jU 11700501 0x1f27fc43e3cde3c07f6f3ebf307f1cf9fc98e2e3cfbcc) (jU 10619156 0x3c7fe23c7371c07edcf505ec1fbf3b1c81c73ddc)) (d 1 (d 23 (jU 11766039 0x3d6c3f724326944a093809e171270939b9845657181844a25309950a8c0) Jb) (d 23 (jU 11766040 0x1eb61fb9219050944a093809e171270939b9845657181587625309950a8c0) Jb)))))
  (_6 M (_2 N r2) (_2 r3 r4) (_2 r5 r6) (_2 r7 r8) (_2 r9 S) (_2 U V) (_2 aa ab) ac (_2 ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_2 an ao) (_2 ap aq)) (by decide +kernel)
lemma uCf3{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aI:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(g:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(w:bZDO zM zC zK)(b:bZAq zL zF zM zC zd zg)(x:(zy>=0))(y:(zy<=1))(z:(zF>=0))(c:(zF<=1))(A:((8*zzm)>=0))(B:cH4 zd zF zg zM zC zA zaz zT zJ)(D:bZBS zM zC zd zF zg zA zaz zT zJ)(d:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(J:bZAb zpi zA zaz zM zC zd zF zy)(K:bZD0 zpi zT)(L:cH6 zs zzm zT zJ zgg zpi zF)(M:(zg>=0))(N:bZFk zgg)(S:cH14 zy zg zF zgg)(U:((((2*zL)+zF)%2)=zF))(V:bZDl zT zK)(aa:bZDE zpi zT zJ)(ac:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(ad:cH28 zg zM zC zA zaz zd zgg)(e:(zyy>=0))(ae:bZE9 zg zyy)(f:bZ3 zK zA zaz zT zJ zd zg zL)(af:bZA zd zF zg zT zA zaz zJ zyy zL)(h:(zexc>=0))(ag:bZEP zgg zzm)(i:bZFn zd zrp)(j:bZET zrp zd)(ah:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(ai:bZDI zd zg zgg zrp)(k:bZp zK zL zF zs zA zaz zd zrp)(o:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(al:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(p:cH27 zg zyy zv)(q:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(r:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(s:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(t:bZDR zs zT zzm zph)(ax:bZI zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(u:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZDz zd zF zyy)(v:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aj:zs>0)(l:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(m:(8*(2*zgg+(0:ℤ)))>0)(ak:32*zJ>(8*(2*zgg+(0:ℤ))))(n:¬(zg>0)):False:=by
 let aH:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aG:ℤ:=((1+aC)/2);let aD:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2);let aF:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCmw zA zC zF zJ zK zL zM zT zaz zd aD aE aG zexc zg zgg aH aF aC zph zrp zs zsec zv zyy zzm
  om124
  om167
  om168
  om326
  om24
  om188
  (om40 g)
  (om71 a)
  (om179 b)
  (om14 c)
  (om271 d)
  e
  (om500 f)
  h
  (om110 i)
  (om72 j)
  (om95 k)
  (om327 o)
  (om52 p)
  (om197 q)
  (om202 r)
  (om122 s)
  (om189 t)
  (om365 u)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-l;omega)
  (by clear*-m;omega)
  (by clear*-n;omega)
lemma uCmx{g m c e p x t i j f B D J K L h n M N y z u S A r w:ℤ}(U:bZEH N f c h t m g j)(V:bZBg N K)(r2:0<=8+y+16*n+i)(r3:bZG9 y w i e n)(r4:bZOG p g j i e B)(r5:bZC3 h r D)(r6:0<=(-2)*n+w+2*J)(r7:bZMg M J w)(r8:0<=2*g+j)(r9:bZFD t m f c h)(aa:bZKI t m p)(ab:0<=c)(ac:0<=1+(-1)*c)(ad:0<=w)(ae:bZHs f c h t m g j i e)(af:0<=16+(-1)*f+(-1)*c+(-1)*h+2*g+j+i+32*e+K+32*n)(ag:bZBI u y)(ah:0<=n)(ai:0<=r)(aj:bZJF f h x p g j i e)(ak:bZMN h e r f c i x)(al:0<=L)(am:bZAt f z)(an:bZFP p x c u g z)(ao:bZJt r f c g j i e p B A)(ap:bZE8 D A)(aq:bZBf S M)(ar:0<=m)(au:0<=1+(-1)*j)(av:bZGW p x u g f r z i e A L S)(aw:0<=-1+u)(ax:bZFX t m f c h)(ay:bZHD e n)(az:0<=(-1)*h)(aA:bZa e)
 : False:=by
 exact Gap74.uci (jYB g m c e p x t i j f B D J K L h n M N y z u S A r w)
  (b 17 (b 8 (efI (l (o jVCh jVv0)) (l (q (a jVGr jVAf))) (l (q (a (a (a (k 8) jVh) jVJf) (v 7)))) (l (o (q jVzv) jVzw)) jVXS (l (q (a jVdj jVAH))) (l (q (a (a jVAn jVv) jVAL))) (l jV01)) (b 12 (axC 8 jVCK jVMa jVFf jVCD) (b 14 jVmv (axB 14 (l jV1J) jV1B (l jVkw))))) (b 26 (axH 17 jVCP jVB5 (l (o (q (a (a (a jVIK jVM) jVE) jVY)) (q jV1C))) (l (o jVzx (q jVSP))) jVCJ jVNn jVdk (l jV1H) jVM4) (axH 26 (l (q (a jVO jVg))) jVBr jVCQ (l (q (a (a (a (a jV1I jVB7) jVA2) jVAi) jVA4))) jVPu jVPp jVSW jVPv jVHG)))
  (d 20 (s 5 10 5 0x2082c2108211) (d 16 (uWC 0x3f902680202682407f9917d0b0a0be0113) (d 3 (s 5 10 4 0x8490908022) (d 19 (jU 9537817 0xbbc518c0a5c633e7023066667e08e8fee629be707f31811f) (d 14 (uAE 0x1372e) (d 0 (d 34 (uD 0x105731) (jU 9603352 0x1ff5dd61cee5cce770476cb9ecc8417f7032042e2feb9ecd830)) (d 34 (uD 0x105731) (jU 11798810 0x67fab5d34360f09b26ccb41126cef34c9b3bb2ac3c26fdad0466ee4d937e9b3bb355154))))))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap) (_2 aq ar) (_2 au av) (_2 aw ax) (_q ay az aA)) (by decide +kernel)
lemma uCf4{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aK:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(r6:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(y:bZAq zL zF zM zC zd zg)(z:(zy>=0))(A:(zy<=1))(c:(zF>=0))(d:(zF<=1))(e:((8*zzm)>=0))(f:cH4 zd zF zg zM zC zA zaz zT zJ)(B:bZBS zM zC zd zF zg zA zaz zT zJ)(g:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAb zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(h:cH9 zs zzm zT zJ zgg zpi zF)(K:(zg>=0))(i:bZGT zgg)(L:cH22 zy zg zF zgg)(M:((((2*zL)+zF)%2)=zF))(N:bZDl zT zK)(S:bZDE zpi zT zJ)(U:bZCv zd zF zg zA zaz zT zJ zM zC zgg)(V:cH32 zg zM zC zA zaz zd zgg)(j:(zyy>=0))(aa:bZE9 zg zyy)(k:bZ3 zK zA zaz zT zJ zd zg zL)(l:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ac:bZE5 zgg zzm)(o:bZFn zd zrp)(ad:bZET zrp zd)(ae:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(p:bZp zK zL zF zs zA zaz zd zrp)(u:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(ah:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(ai:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(aj:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(al:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(an:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZc zrp zd zg zzm zgg zyy)(ar:bZAr zzm zT zJ zgg zs)(au:bZEm zgg zsec)(w:cH5 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZK zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZFS zd zzm)(aB:bZDz zd zF zyy)(x:cH10 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(q:zs>0)(r:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ag:(8*(2*zgg+(1:ℤ)))>0)(s:32*zJ>(8*(2*zgg+(1:ℤ))))(t:¬(zg>0)):False:=by
 let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aI:ℤ:=((1+aD)/2);let aJ:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aE:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2);let aC:ℤ:=((8*1+16*zgg-8*zzm)/16);let aG:ℤ:=((-zs-zT-8*zzm)/16);let aH:ℤ:=(max (16*aC+16*zzm) (16*aG+16*zzm))
 exact @uCmx zA zC zF zJ zK zL zM zT zaz zd aE aF aC aI zexc zg zgg aH aD aJ zrp zs zsec zv zyy zzm
  om167
  om168
  om772
  om329
  om326
  om24
  om292
  om293
  (om40 m)
  (om71 a)
  (om158 b)
  c
  (om14 d)
  (om127 e)
  (om420 f)
  (om504 g)
  (om330 h)
  (om136 i)
  j
  (om500 k)
  (om331 l)
  n
  (om110 o)
  (om95 p)
  (om327 u)
  (om52 v)
  (om294 w)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om18
lemma uCmy{h p f c j r u g k e y z A B i m D J K L w s M t n x:ℤ}(N:bZDK D u p e f i)(S:bZEH L e f i u p h k)(r2:bZBg L A)(r3:bZHK j h k g c y)(r4:bZC3 i n z)(r5:bZOc J x g c m)(r6:bZFA K J)(r7:0<=2*h+k)(r8:bZFD u p e f i)(r9:bZOg u p j)(U:bZOh r f D)(V:0<=1+(-1)*f)(aa:0<=x)(ab:bZIL e f i h k g c A m)(ac:0<=3+g+2*j)(ad:0<=n)(ae:bZHC e i r j h k g c)(af:bZMN i c n e f g r)(ag:0<=B)(ah:bZAt e w)(ai:bZEf n e f h k g c j y t)(aj:bZE8 z t)(ak:0<=16+8*j+(-2)*r+f+(-5)*s+2*h+4*e+2*w+(-1)*g+(-32)*c+2*t+4*n)(al:(0<=(-1)*x+(-4)*c+2*m\/0<=(-1)*s+K))(am:bZIY m M)(an:0<=p)(ao:0<=1+(-1)*k)(ap:bZD8 j r s h e n w g c t B M)(aq:0<=-1+s)(ar:0<=-1+m)(au:bZHD c m)(av:0<=(-1)*i)
 : False:=by
 exact Gap74.uci (jYB h p f c j r u g k e y z A B i m D J K L w s M t n x)
  (b 16 (b 8 (efI jVPw (l (o jVDW (q (a (a (a (a (a jVkm jVAg) jVQ) jVe) jVAN) jVA)))) (l (q (a jVId jVAP))) jVFg jVXV (l (o (q (a (a (a jVT jVKI) jVF) jVBP)) (q (a (a jVT jVDr) jVF)))) (l (o jVCh (q (a jVn jVg)))) jVCK) (axF 9 jVnD jVXe jVCV jVBv jVXi jVN3 jVB5)) (axO 16 (l jVXh) (l (o jV1K (q jVeB))) jVCA jVNn (l (q (a jVms jVU))) jVM4 (l (q (a (a (a (a (a (a (a (a (a jVnB (v 2)) jVL2) jVAI) jVB0) jVBO) jVF) jVBP) jVBD) jVFY))) (l (o (q (a (a jV9 jVBC) jVAX)) (q (a jVx jVZ)))) jVfj jVBr jVCQ (l (q (a (a (a (a (a (a (a jV0f jVGF) jVA7) (v 7)) jVB7) jVA2) jVAf) jVA4))) jVPu jVLU jVMd jVN2))
  (d 23 (uAE 0x2669c) (d 0 (d 17 Jc (d 6 (uDf 0x24c26) (d 5 (jU 7408020 0x43f5f9a03c006898a43d096001a54) (jU 7408019 0x20fafcd01e00344c57096001a54)))) (d 6 (jU 8489238 0x5defde1840da8863381badc2a6329ca6c6ac) (d 16 (d 17 Jc (jU 10651923 0xb82fdbfde0498636e063c9818c32e0c0a845f9518f7)) (d 17 Jc (d 5 (jU 7407892 0x337f681e00269aaa1e80d000170) (d 1 (jU 9568408 0x1fdffb8ef817fdf3c724f3cb64674502f05ef54518) (jU 9568409 0x7f7fee3847817fdf3c724f3cb64668b02f05ef54518))))))))
  (_6 (_2 N S) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 U V) (_2 aa ab) (_2 ac ad) (_2 ae af) (_2 ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_2 ao ap) (_2 aq ar) (_2 au av)) (by decide +kernel)
lemma uCf5{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(r6:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(x:(zy>=0))(y:(zy<=1))(z:(zF>=0))(d:(zF<=1))(e:((8*zzm)>=0))(A:cH12 zd zF zg zM zC zA zaz zT zJ)(B:bZCj zM zC zd zF zg zA zaz zT zJ)(f:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(D:bZAc zpi zA zaz zM zC zd zF zy)(J:bZD0 zpi zT)(K:cH6 zs zzm zT zJ zgg zpi zF)(L:(zg>=0))(M:bZFk zgg)(N:cH14 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(g:bZGr zT zK)(U:bZDE zpi zT zJ)(V:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(aa:cH29 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(ac:bZE9 zg zyy)(i:bZF zK zA zaz zT zJ zd zg zL)(j:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ad:bZEP zgg zzm)(m:bZFn zd zrp)(ae:bZET zrp zd)(af:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ag:bZDI zd zg zgg zrp)(ah:bZC8 zK zL zF zs zA zaz zd zrp)(r:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(s:cH27 zg zyy zv)(t:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZT zrp zd zg zzm zgg zyy)(u:bZAU zzm zT zJ zgg zs)(v:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(w:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(n:zs>0)(ai:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(o:(8*(2*zgg+(0:ℤ)))>0)(p:32*zJ>(8*(2*zgg+(0:ℤ))))(q:¬(zg>0)):False:=by
 let aI:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aD)/2);let aE:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2);let aC:ℤ:=(min (8*zzm+zT+32*zJ) (8*0+16*zgg+zT));let aG:ℤ:=(max (0) (-aC))
 exact @uCmy zA zC zF zJ zK zL zM zT zaz zd aE aF aH zexc zg zgg aI aC aG aD zrp zs zsec zv zyy zzm
  om124
  om167
  om168
  om125
  om24
  om773
  om774
  (om40 k)
  (om71 a)
  (om243 b)
  (om244 c)
  (om14 d)
  (om127 e)
  (om271 f)
  (om328 g)
  h
  (om332 i)
  (om331 j)
  l
  (om110 m)
  (om126 r)
  (om52 s)
  (om765 t)
  (om775 u)
  (om122 v)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-n;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
lemma uCmz{b i c h r D t e f g J y z K j n L A M B N w u S x U p V:ℤ}(r0:bZEH L g c j t i b f)(r1:bZBg L z)(r2:0<=-3+A+(-8)*t+(-4)*i)(r3:bZIz A t i b f g c U)(r4:bZOW M b f A)(r5:0<=8+B+16*n+e)(r6:bZG9 B V e h n)(r7:bZHK r b f e h J)(r8:bZC3 j p y)(r9:0<=2*b+f)(aa:bZJf g c U b f)(ab:0<=2*t+i)(ac:bZFD t i g c j)(ad:0<=c)(ae:0<=1+(-1)*c)(af:0<=V)(ag:bZGx g c j t i b f e h)(ah:0<=16+(-1)*g+(-1)*c+(-1)*j+2*b+f+e+32*h+z+32*n)(ai:bZAt N M)(aj:bZHR N e)(ak:bZBI u B)(al:0<=n)(am:0<=3+e+2*r)(an:0<=p)(ao:0<=K)(ap:bZAt g w)(aq:0<=14+6*r+(-4)*D+(-4)*c+(-1)*u+b+3*w)(ar:bZEf p g c b f e h r J x)(au:bZE8 y x)(av:0<=37+21*r+(-4)*D+(-2)*c+(-12)*u+4*b+4*g+4*p+3*w+(-1)*e+(-32)*h+2*x)(aw:bZIY n S)(ax:0<=i)(ay:0<=1+(-1)*f)(az:bZD8 r D u b g p w e h x K S)(aA:0<=-1+u)(aB:bZHD h n)(aC:0<=(-1)*j)(aD:bZV b)(aE:bZD9 j p y)(aF:bZB4 z)(aG:bZa h)
 : False:=by
 exact Gap74.uci (jYL b i c h r D t e f g J y z K j n L A M B N w u S x U p V)
  (efp (l jV1A) (l (q (a jVNW jVAP))) (l (q (a (a jVbZ jVKZ) jVCO))) (l (o (q (a (a jVUw jVKa) jVBY)) (q (a (a (a (a (a (a (a (a (k 2) jVg) jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jV9)))) (l (o (q (a (a jVaE jVAI) (v 8))) (q jVSy))) (l (q (a (a (a (k 8) jVh) jVKD) (v 7)))) (l (o jVm6 jV0L)) jVFg (l (q (a jVfb jVAH))) jVCK (l (q (a (a (a jVMg jVv) jVAN) jVA))) jVGt jVGx jVCD jVCV jVCR jVnP (l (q (a jV1L jVUH))) (l (q jVfc)) (l jVm7) jVm8 jVCY jVN3 jVCT jVCA jVXc (l (q (a (a (a jVXU jVb) (v 0)) jVGG))) (l (q (a jV0A jVf))) jVVu (l (q (a (a (a (a (a (a (a (a (a jVnQ jV8) (m (-12) jVO)) jVDi) jVB0) jVHB) jVGG) jVF) jVBP) jVBS))) (l jVnM) jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVMi jVHh) jVAN) jVB9) jVGL) jVA6) (v 7)) jVB7) jVBN) jVAf) jVA2))) (l jVKm) jVMd jVN2 jVFQ (l (o (q (a (a jVG1 jVs) jVJ)) (q (a (a jVq jVV) jVG)))) jVHi jVHG)
  (d 4 (d 20 (uO 0xb74) (d 6 (jU 14946710 0x1d850febb84d3de01cef8330763bd467f34c28050434fc1d21c038ee1df1a65413) (jU 14946709 0x7606ffaee134f78073be0cc1d8ef519fcd30a0140f1d21c038ee1df1a65413))) (d 20 (uO 0xb74) (d 6 (s 5 10 4 0x84d0808025) (d 3 (d 16 (jU 13896089 0x16e57f14c4b3fc071dc770dc3f3fc7700cf3fdce1c07039718fa72c771dce719c0707) (d 37 (uD 0x111b29) (d 38 (s 4 6 4 0x85c798) (d 39 (d 0 (uA 0xa54040) (jU 9570585 0x460fd61ab9b1e7e6619e663fe09c61924293e284ecc33d34)) (d 40 (uD 0x1116b5) (jU 10686871 0xffcd40bf1505a5c0c6f3792c162f259ec1e0f1a8b928105fb2783cf)))))) (jU 13863191 0x3c0ffd4c3e1737eafc1e0f1f98f207f028e582c70e60cebabf01476b0ae2a5)))))
  (_6 (_2 r0 r1) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_q ah ai aj) (_2 ak al) (_q am an ao) (_2 ap aq) (_q ar au av) (_2 aw ax) (_q ay az aA) (_q aB aC aD) (_q aE aF aG)) (by decide +kernel)
lemma uCf6{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aL:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(p:bZFT zd zF zy zA zaz)(y:bZDv zM zC)(a:bZCI zM zC zd zF zg)(A:bZGP zM zC zK)(B:bZDF zL zF zM zC zd zg)(D:(zy>=0))(J:(zy<=1))(b:(zF>=0))(c:(zF<=1))(d:((8*zzm)>=0))(e:cH12 zd zF zg zM zC zA zaz zT zJ)(K:bZCj zM zC zd zF zg zA zaz zT zJ)(f:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(g:bZAc zpi zA zaz zM zC zd zF zy)(h:bZD0 zpi zT)(i:cH9 zs zzm zT zJ zgg zpi zF)(L:(zg>=0))(j:bZGT zgg)(M:cH22 zy zg zF zgg)(N:((((2*zL)+zF)%2)=zF))(k:bZGr zT zK)(S:bZDE zpi zT zJ)(U:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(V:cH33 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(aa:bZE9 zg zyy)(ac:bZF zK zA zaz zT zJ zd zg zL)(ad:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ae:bZE5 zgg zzm)(o:bZFn zd zrp)(af:bZET zrp zd)(ag:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZEA zd zg zgg zrp)(q:bZC8 zK zL zF zs zA zaz zd zrp)(u:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ak:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(al:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(am:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(w:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZc zrp zd zg zzm zgg zyy)(av:bZAr zzm zT zJ zgg zs)(x:bZEm zgg zsec)(aw:cH5 zsec zgg zzm zs zT)(ax:bZDR zs zT zzm zph)(ay:bZK zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(aA:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aB:cH1 zsec zT zzm zph)(aC:bZG2 zd zzm)(aD:bZDz zd zF zyy)(z:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(r:zs>0)(ai:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(aj:(8*(2*zgg+(1:ℤ)))>0)(s:32*zJ>(8*(2*zgg+(1:ℤ))))(t:¬(zg>0)):False:=by
 let aE:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aI:ℤ:=((1+aE)/2);let aF:ℤ:=(max (8*zM+4*zC+4*1-1) (4*zM+2*zC+4*zA+2*zaz+2*1-4*zd-2*zF-zy));let aJ:ℤ:=(max (2*zA+zaz+3*1) (aF));let aK:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aG:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aH:ℤ:=((zg-zyy)/2)
 exact @uCmz zA zC zF zJ zK zL zM zT zaz zd aG aH aI zexc zg zgg aE aF aJ aK zpi zrp zs zsec zv zy zyy zzm
  om167
  om168
  om615
  om501
  om502
  om772
  om329
  om125
  om24
  (om40 m)
  (om184 p)
  (om40 y)
  (om71 a)
  b
  (om14 c)
  (om127 d)
  (om419 e)
  (om504 f)
  (om503 g)
  (om12 h)
  (om330 i)
  (om136 j)
  (om328 k)
  l
  n
  (om110 o)
  (om495 q)
  (om126 u)
  (om52 v)
  (om770 w)
  (om215 x)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om8
  om345
  om409
  om18
lemma uCm0{f u c h n p z i t e D J K j r L M A B w x N y g S:ℤ}(U:bZDK L z u e c j)(V:0<=B+16*r+i)(r2:bZFh B S i h r)(r3:bZHK n f t i h D)(r4:bZC3 j g J)(r5:0<=M)(r6:(0<=A+(-1)*M\/0<=-1+A+(-2)*e+(-1)*c+(-2)*g))(r7:0<=2*f+t)(r8:bZFD z u e c j)(r9:bZOh p c L)(aa:0<=c)(ab:0<=1+(-1)*c)(ac:0<=S)(ad:bZBI x B)(ae:0<=g)(af:bZHC e j p n f t i h)(ag:bZMN j h g e c i p)(ah:0<=K)(ai:bZAt e w)(aj:bZNZ n p c x f w)(ak:bZEf g e c f t i h n D y)(al:bZE8 J y)(am:0<=13+8*n+(-2)*p+c+(-5)*x+2*f+4*e+2*w+(-1)*i+(-32)*h+2*y+4*g)(an:0<=116+76*n+(-12)*p+(-10)*c+(-44)*x+20*f+8*e+8*g+12*w+(-1)*i+(-32)*h+4*y)(ao:bZIY r N)(ap:(0<=(-2)*z+(-1)*u\/0<=2*e+64*r+2*g+2*f+t+(-2)*z+(-1)*u+(-1)*A))(aq:0<=1+(-1)*t)(ar:bZD8 n p x f e g w i h y K N)(au:bZFX z u e c j)(av:0<=-1+r)(aw:bZHD h r)(ax:0<=(-1)*j)
 : False:=by
 exact Gap74.uci (jYA f u c h n p z i t e D J K j r L M A B w x N y g S)
  (b 16 (b 8 (efI (l jVWk) (l (q (a (a jVZ jVRD) (v 7)))) (l (o (q (a (a (a jVn jVff) jVF) jVBP)) jV0d)) jVFg (l jVwL) jVCP (l (o (q (a jVT jVr)) (q (a (a (a jVG7 jVAF) jVH) jVA2)))) jVCK) (b 12 (b 10 (b 9 jVNu (l jVnH)) jVdr) (axC 12 jVB5 (l jVnS) jVBy (l (o (q (a (a (a (v 9) jVL) jVE) jVY)) (q (a jV0F jVIR))))))) (axO 16 (l (o (q (a (a jVL jVBP) jVR)) jVk2)) jVEl jVPq (l (q (a (a (a jVXX jVl) (v 0)) jVJ8))) (l (q (a (a (a (a (a (a (a (a (a jVBD jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA) jVO))) jVMP (l (q (a (a (a (a (a (a (a (a jV09 (m (-5) jVS)) jVAI) jVB0) jVAt) jVF) jVBP) jVBI) jVGI))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k 116) (m 76 (v 4))) jVSU) (m (-10) (v 2))) (m (-44) jVS)) jVN4) jVIO) (m 8 jVU)) (m 12 jVh)) jVF) jVBP) jVEn))) jVfX (l (o (q jVMZ) (q (a (a (a (a (a (a (a jV6 (m 64 jVK)) jVBD) jVAI) (v 8)) jVAy) jVe) jVg)))) jVCQ (l (q (a (a (a (a (a (a (a jVzg jVEL) jVAs) (v 7)) jVB7) jVA4) jVAP) jVA6))) jVfl (l jVLl) (l jVk3) (l jVJx)))
  (d 13 (jU 10651923 0xb9cff1098b309ec63c7870e04faf3e67571b578f7) (d 15 (jU 9568530 0x1667f00483213aa0c197013ae0d6a20e8c1b) (d 16 (s 4 9 5 0x1080430221e) (d 2 (s 5 10 4 0x8450908021) (d 0 (jU 10649875 0x2206f96fd40298a892988d83888a210316a89a130) (d 25 (jU 13863189 0x1dc65fd31fb4a1101434b009c35664b01cb7721864d79d03044ec3332740) (d 6 (jU 8522007 0xa6fbec4a8202580c8746625b083cc3e3e0528208086f0f8) (jU 11766038 0xee707ed2844104b009c35664b0c844861934c674641a041c3332674))))))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 aa ab) (_2 ac ad) (_2 ae af) (_2 ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_2 ao ap) (_2 aq ar) (_2 au av) (_2 aw ax)) (by decide +kernel)
lemma uCf7{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aK:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(r6:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(x:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(y:(zy>=0))(z:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(A:cH12 zd zF zg zM zC zA zaz zT zJ)(B:bZCj zM zC zd zF zg zA zaz zT zJ)(D:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(J:bZAc zpi zA zaz zM zC zd zF zy)(K:bZD0 zpi zT)(g:cH6 zs zzm zT zJ zgg zpi zF)(L:(zg>=0))(M:bZFk zgg)(N:cH14 zy zg zF zgg)(S:((((2*zL)+zF)%2)=zF))(U:bZGr zT zK)(V:bZDE zpi zT zJ)(aa:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(ac:cH29 zg zM zC zA zaz zd zgg)(h:(zyy>=0))(ad:bZE9 zg zyy)(i:bZF zK zA zaz zT zJ zd zg zL)(j:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ae:bZEP zgg zzm)(m:bZFn zd zrp)(af:bZET zrp zd)(ag:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(ah:bZDI zd zg zgg zrp)(n:bZC9 zK zL zF zs zA zaz zd zrp)(s:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(aj:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(t:cH27 zg zyy zv)(u:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(v:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZT zrp zd zg zzm zgg zyy)(ar:bZAU zzm zT zJ zgg zs)(w:bZED zgg zsec)(au:cH3 zsec zgg zzm zs zT)(av:bZDR zs zT zzm zph)(aw:bZI zzm zT zJ zgg zph)(ax:bZB zL zF zd zzm zyy zT zrp zph)(ay:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(az:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(b:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ai:zs>0)(o:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(p:(8*(2*zgg+(0:ℤ)))>0)(q:32*zJ>(8*(2*zgg+(0:ℤ))))(r:¬(zg>0)):False:=by
 let aI:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aJ:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aD:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aE:ℤ:=((zg-zyy)/2);let aF:ℤ:=((1+2*zA+zaz+3*1-3*1)/2);let aG:ℤ:=(min (aF) (zM+zC+2*1-1));let aC:ℤ:=(max (0) (-1+2*zA+zaz+aG));let aH:ℤ:=(min (aC) (1+2*zd+zF+2*zyy))
 exact @uCm0 zA zC zF zJ zK zL zM zT zaz zd aD aE zexc zg zgg aI aC aH aJ zrp zs zsec zv zyy zzm
  om124
  om612
  om223
  om125
  om24
  (by clear*-;omega)
  (by clear*-;omega)
  (om40 k)
  (om71 a)
  (om244 c)
  d
  (om14 e)
  (om127 f)
  (om224 g)
  h
  (om332 i)
  (om331 j)
  l
  (om110 m)
  (om362 n)
  (om126 s)
  (om52 t)
  (by clear*-u;omega)
  (by clear*-v;omega)
  (om122 w)
  (by clear*-b;omega)
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-o;omega)
  (by clear*-p;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
lemma uCm1{c g b r B D h i j f x J y K e n L M t N S z U V A p aa ab ac u w:ℤ}(r0:bZDK L h g f b e)(r1:0<=t)(r2:bZEH t f b e h g c j)(r3:bZBg t y)(r4:bZIz N h g c j f b ac)(r5:bZOW S c j N)(r6:0<=8+z+16*n+i)(r7:bZG9 z w i r n)(r8:bZC3 e u x)(r9:0<=M+i+8*w+8*U)(ad:bZAf U J)(ae:0<=2*c+j)(af:bZFD h g f b e)(ag:bZOg h g B)(ah:bZOh D b L)(ai:0<=ac)(aj:0<=1+(-1)*b)(ak:0<=w)(al:bZGx f b e h g c j i r)(am:0<=16+(-1)*f+(-1)*b+(-1)*e+2*c+j+i+32*r+y+32*n)(an:bZAt V S)(ao:bZHR V i)(ap:bZBI p z)(aq:0<=n)(ar:0<=u)(au:0<=K)(av:bZAt f A)(aw:bZNZ B D b p c A)(ax:bZE8 x ab)(ay:bZBf p M)(az:bZMg aa J w)(aA:0<=g)(aB:0<=1+(-1)*j)(aC:bZD8 B D p c f u A i r ab K aa)(aD:0<=-1+p)(aE:bZFX h g f b e)(aF:bZHD r n)(aG:0<=(-1)*e)(aH:bZV c)(aI:bZBP t y)(aJ:bZD9 e u x)
 : False:=by
 exact Gap74.uci (jYY c g b r B D h i j f x J y K e n L M t N S z U V A p aa ab ac u w)
  (efp jVPw jVBo jVnN (l jVnO) (l jV0Q) (l (o jV0R jVQj)) (l (q (a (a (a (k 8) jVW) jVKD) (v 7)))) (l (o (q (a jV0S jVBP)) (q (a (a (a jVBc jVx) jVDr) jVF)))) (l (q (a (a jVD1 jVd) jVAG))) (l (q (a (a jVd3 (m 8 jVa)) jVNv))) (l (q (a jVH6 jVAH))) jVCK jVGx jVMh jVXe jVC4 jVCV jVC2 jVnP (l (q (a jV1L jVUH))) jVOp (l (q (a jVEy jVEP))) (l jV0T) jVCY jVCz jVCA (l (q (a jVC jVf))) (l (q (a (a (a jVXX jV9) (v 0)) jVKR))) (l (q (a jVAA jVX))) (l jViR) (l (q (a (a jVV jVKV) (m (-16) jVa)))) jVBr jVCQ (l (q (a jV0W jVBp))) (l jVHw) jVJr jVMd jVN2 jVFQ (l (o (q (a jVHo jVI)) (q (a jVZ jVN)))) (l (o (q (a (a jVG1 jVw) jVD)) (q (a (a jVq jVd) jVB)))))
  (d 7 (s 5 10 4 0x8490908026) (d 22 (uO 0xaf6) (d 18 (uD 0x8d652) (d 5 (jU 11700635 0x2473f286304043870e040870e4bfa24080fc03f80518e003f8e1c88e0b) (d 4 (d 38 (uD 0x115a2b) (d 39 (uA 0xa34141) (d 2 (d 40 (s 4 6 4 0x89c7d8) (d 0 (jU 11733278 0x31cb13083b0681898988508189c3f838c7878b0b863f422116000c7d89871b3c3cd6308) (jU 10684702 0x19e848455d903153333330915333cfe1de4040847467f452b1b367eccc77b4040e1314))) (d 40 (s 4 6 4 0x89c7d8) (d 0 (jU 12814622 0xc79693442ec4dc18cc6630a884c670ff071c7c3e2d17863fa14861617863f6330e3b3e1f35a614) (jU 10684702 0x19e84a455d9398cccccc2454ccf3f8779010211d19fd14ac287467eccc77b4040e1314)))))) (jU 7377417 0x1c7fcdfd01a27013))))))
  (_6 (_2 r0 r1) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_q ak al am) (_2 an ao) (_q ap aq ar) (_2 au av) (_q aw ax ay) (_2 az aA) (_q aB aC aD) (_q aE aF aG) (_q aH aI aJ)) (by decide +kernel)
lemma uCf8{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aL:0<=(1:ℤ)/\(1:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(n:bZDv zA zaz)(r6:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZGP zM zC zK)(c:bZDF zL zF zM zC zd zg)(d:(zy>=0))(z:(zy<=1))(A:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(g:cH12 zd zF zg zM zC zA zaz zT zJ)(B:bZCj zM zC zd zF zg zA zaz zT zJ)(h:bZAj zd zF zg zA zaz zT zJ zM zC zgg)(i:bZAc zpi zA zaz zM zC zd zF zy)(j:bZD0 zpi zT)(k:cH9 zs zzm zT zJ zgg zpi zF)(D:(zg>=0))(l:bZGT zgg)(J:cH22 zy zg zF zgg)(K:((((2*zL)+zF)%2)=zF))(L:bZGr zT zK)(M:bZDE zpi zT zJ)(N:bZCw zd zF zg zA zaz zT zJ zM zC zgg)(S:cH33 zg zM zC zA zaz zd zgg)(m:(zyy>=0))(U:bZE9 zg zyy)(V:bZF zK zA zaz zT zJ zd zg zL)(aa:bZA zd zF zg zT zA zaz zJ zyy zL)(o:(zexc>=0))(ac:bZE5 zgg zzm)(p:bZFn zd zrp)(ad:bZET zrp zd)(ae:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(af:bZEA zd zg zgg zrp)(q:bZC9 zK zL zF zs zA zaz zd zrp)(ah:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ai:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(v:cH27 zg zyy zv)(aj:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ak:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(al:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(am:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(an:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(ao:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZc zrp zd zg zzm zgg zyy)(au:bZAr zzm zT zJ zgg zs)(av:bZEm zgg zsec)(aw:cH5 zsec zgg zzm zs zT)(w:bZDR zs zT zzm zph)(ax:bZK zzm zT zJ zgg zph)(ay:bZB zL zF zd zzm zyy zT zrp zph)(az:bZE zL zF zd zgg zzm zg zyy zT zJ zrp zph)(x:cH1 zsec zT zzm zph)(aA:bZG2 zd zzm)(aB:bZDz zd zF zyy)(y:cH11 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(r:zs>0)(s:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(ag:(8*(2*zgg+(1:ℤ)))>0)(t:32*zJ>(8*(2*zgg+(1:ℤ))))(u:¬(zg>0)):False:=by
 let aI:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aC:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aC)/2);let aD:ℤ:=(max (8*zM+4*zC+4*1-1) (4*zM+2*zC+4*zA+2*zaz+2*1-4*zd-2*zF-zy));let aJ:ℤ:=(max (2*zA+zaz+3*1) (aD));let aK:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*1-16*zgg-zT));let aE:ℤ:=((zg-zyy)/2);let aG:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aF:ℤ:=((8*zph)/16)
 exact @uCm1 zA zC zF zJ zK zL zM zT zaz zd aE aF aH zexc zg zgg aI aG aC aD aJ aK zph zpi zrp zs zsec zv zy zyy zzm
  om124
  om358
  om167
  om168
  om501
  om502
  om772
  om329
  om24
  om494
  om497
  (om40 n)
  (om71 a)
  (om243 b)
  (om244 c)
  d
  (om14 e)
  (om127 f)
  (om419 g)
  (om504 h)
  (om503 i)
  (om12 j)
  (om330 k)
  (om136 l)
  m
  o
  (om110 p)
  (om362 q)
  (om52 v)
  (om411 w)
  (om499 x)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
  om8
  om490
  om345
lemma uCm2{e p f j n t u h m c D y J K g i w L A z r M x N k B:ℤ}(S:bZEH L c f g u p e m)(U:bZBg L J)(r2:0<=A+16*i+h)(r3:bZFh A B h j i)(r4:bZAt w g)(r5:0<=(-1)*w+16*i)(r6:(0<=w+(-1)*g\/0<=w+(-16)*i))(r7:bZHK n e m h j D)(r8:bZC3 g k y)(r9:0<=2*e+m)(V:bZGl c f N e m)(aa:bZFD u p c f g)(ab:bZKI u p n)(ac:bZDk N)(ad:0<=f)(ae:0<=1+(-1)*f)(af:0<=B)(ag:bZHs c f g u p e m h j)(ah:bZIL c f g e m h j J i)(ai:bZBI r A)(aj:0<=h+2*n)(ak:bZMR g u p e m c i)(al:0<=k)(am:bZHC c g t n e m h j)(an:bZMN g j k c f h t)(ao:0<=K)(ap:bZKI c w z)(aq:bZFP n t f r e z)(ar:bZEf k c f e m h j n D x)(au:bZE8 y x)(av:bZLc n t f r e c k z h j x)(aw:bZFj n t f r e c k h j x)(ax:bZIY i M)(ay:0<=c+16*B)(az:0<=2*c+f+2*k)(aA:0<=p)(aB:0<=1+(-1)*m)(aC:bZD7 n t r e c k z h j x K M)(aD:0<=-1+r)(aE:bZFX u p c f g)(aF:0<=-1+i)(aG:bZHD j i)(aH:bZV e)(aI:(0<=-1+(-8)*i+g+(-1)*k+(-1)*y\/0<=8*i+(-1)*g+k+y))
 : False:=by
 exact Gap74.uci (jYB e p f j n t u h m c D y J K g i w L A z r M x N k B)
  (b 22 (b 11 (b 5 (b 2 jV1E (azB 2 (q (a (a jVZ jVKD) (v 7))) (o (q jV0z) (q (a (a jVn jVDr) jVF))) (q jVQO))) (axE 5 (l (q (a jVr jVKD))) (l (o (q jVcN) (q (a jVc jVDr)))) jVFg jVXV jVCK jVPm)) (axJ 11 jVGx jVFf jVJp jVCD jVCV jVBv jVnV jVXi (l jVnS) jVFy (l jV0U))) (b 33 (axJ 22 jVB5 (l jVXh) (l (o jV1K (q jVeB))) jVCA (l (q (a (a jVC jVr) jVh))) jVMc jVXW jVMP (l (q jV0H)) jVfW (l jVnF)) (axJ 33 jVXa jVfY jVBr jVCQ (l (q jVnL)) jVKc jVJr jVLU jVMd jVFQ (l (o (q (a (a (a (a jV2 jVLP) jVK) jVp) jVJ)) (q (a (a (a jVFx jVq) jVf) jVG)))))))
  (d 23 (d 6 (jU 16093586 0x19bf30afc05455181367d4700500072ca8d2f151cbd74335373878802f18b2a14bdb) (d 19 (jU 14944662 0x223f8347462d8521f8c1479918fe3f8f6c051e76e73b3e48cd85319b00894fe3f9b6d) (d 3 (jU 16058648 0x7eff80f399c51c0bc49c0ec099f6479278af9e3e04cfba3dc777ae4cb805f32e0d8093c57cc7d4777) (d 21 (jU 9568533 0xdfe30644ba3065c397262c5b72080403061d5b) (jU 10617110 0x1ff825c3933e9c39f1e7ca805e02fe4820141c38f40bf))))) (d 24 (d 19 (uO 0xcb3) (d 6 (s 5 10 5 0x2100842f08025) (d 3 (s 5 10 4 0x8610c08022) (d 0 (jU 14975255 0x197f377fcf708d3f43ef0013bd2730931ef0143d2dadd864b1801da1d9de949add9320320) (jU 18221465 0x33ff469fe0641ae786a6097167a3b9f002c74e632b70ddcb9f301d34ce25d9c4940dd286e83a65398cddcb4ce325d0974))))) (d 19 (uO 0xcb3) (d 3 (s 5 10 4 0x8610c08022) (d 17 (uD 0x8d8d1) (d 42 (uD 0x115d29) (d 6 (d 43 (uP 0x545a85025) (d 0 (s 3 14 20 0xe3014143e51f210581c611640a507c818a0700d8a036c0e15384404229498a11b606d8) (s 3 15 21 0x718050487c8436d3e410580e30459014a07c80c501c01b14036c07094aa48e322944c5046d80db0))) (d 21 (s 5 10 4 0x8482e08424) (d 43 (uab 0x137b94cc9ea74e10f1dc539d0a32461f5e940c61321133234ef74f) (s 3 12 19 0xa801e43000fb6010605410b02d06003d05912493d14451fc4911c03d3))))))))))
  (_6 (_2 S U) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 V) (_2 aa ab) (_q ac ad ae) (_q af ag ah) (_q ai aj ak) (_2 al am) (_q an ao ap) (_q aq ar au) (_q av aw ax) (_2 ay az) (_q aA aB aC) (_q aD aE aF) (_q aG aH aI)) (by decide +kernel)
lemma uCf9{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aJ:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(o:bZDv zA zaz)(r:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(L:bZAq zL zF zM zC zd zg)(M:(zy>=0))(c:(zy<=1))(d:(zF>=0))(e:(zF<=1))(f:((8*zzm)>=0))(g:cH4 zd zF zg zM zC zA zaz zT zJ)(N:bZBS zM zC zd zF zg zA zaz zT zJ)(h:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(S:bZAJ zpi zA zaz zM zC zd zF zy)(U:bZD0 zpi zT)(i:cH6 zs zzm zT zJ zgg zpi zF)(V:(zg>=0))(aa:bZFk zgg)(ac:cH35 zy zg zF zgg)(ad:((((2*zL)+zF)%2)=zF))(j:bZDl zT zK)(ae:bZIv zpi zT zJ)(af:bZEw zd zF zg zA zaz zT zJ zM zC zgg)(k:cH36 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(ag:bZE9 zg zyy)(m:bZF zK zA zaz zT zJ zd zg zL)(n:bZA zd zF zg zT zA zaz zJ zyy zL)(p:(zexc>=0))(ah:bZEP zgg zzm)(ai:bZFn zd zrp)(aj:bZET zrp zd)(ak:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(q:bZDI zd zg zgg zrp)(s:bZp zK zL zF zs zA zaz zd zrp)(x:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(am:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(y:cH27 zg zyy zv)(an:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(z:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(A:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZT zrp zd zg zzm zgg zyy)(aw:bZAU zzm zT zJ zgg zs)(B:bZED zgg zsec)(ax:cH3 zsec zgg zzm zs zT)(ay:bZDR zs zT zzm zph)(az:bZI zzm zT zJ zgg zph)(aA:bZB zL zF zd zzm zyy zT zrp zph)(aB:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aC:cH1 zsec zT zzm zph)(D:bZFS zd zzm)(J:bZJi zd zF zyy)(K:cH24 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(t:zs>0)(u:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(v:(8*(2*zgg+(0:ℤ)))>0)(w:32*zJ>(8*(2*zgg+(0:ℤ))))(al:zg>0):False:=by
 let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aH:ℤ:=((1+aD)/2);let aI:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aG:ℤ:=(min (zg) (8*0+16*zgg));let aE:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aF:ℤ:=((zg-zyy)/2)
 exact @uCm2 zA zC zF zJ zK zL zM zT zaz zd aE aF aH zexc zg zgg aG aD aI zrp zs zsec zv zy zyy zzm
  om167
  om168
  om612
  om223
  om776
  om777
  om778
  om125
  om24
  (om40 o)
  (om99 r)
  (om71 a)
  (om158 b)
  (om3 c)
  d
  (om14 e)
  (om127 f)
  (om420 g)
  (om271 h)
  (om224 i)
  (om166 j)
  (by clear*-k;omega)
  l
  (om332 m)
  (om331 n)
  p
  (om779 q)
  (om95 s)
  (om126 x)
  (om52 y)
  (om498 z)
  (om202 A)
  (om122 B)
  (om225 D)
  (om412 J)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
  (by clear*-v;omega)
  (by clear*-w;omega)
  om8
  (by clear*-;omega)
lemma uCm3{e j c i n u p g h b k B D z J f m K w L A M r x N y S t U:ℤ}(V:0<=A)(r1:bZEH A b c f p j e h)(r2:bZBg A z)(r3:bZDS m K)(r4:0<=2*b+c+(-2)*k)(r5:0<=1+(-2)*b+(-1)*c+2*k)(r6:bZAt w f)(r7:0<=(-1)*w+16*m)(r8:(0<=w+(-1)*f\/0<=w+(-16)*m))(r9:bZHK n e h g i B)(aa:bZC3 f t D)(ab:bZFt L g U M)(ac:0<=2*e+h)(ad:bZGl b c S e h)(ae:bZFD p j b c f)(af:bZKI p j n)(ag:bZDk S)(ah:0<=1+(-1)*c)(ai:bZHs b c f p j e h g i)(aj:bZIL b c f e h g i z m)(ak:bZBf c K)(al:bZOb f p j e h b m)(am:0<=t)(an:bZHC b f u n e h g i)(ao:0<=J)(ap:0<=r)(aq:bZKI b w r)(ar:bZFP n u c x e r)(au:bZEf t b c e h g i n B y)(av:bZE8 D y)(aw:bZLc n u c x e b t r g i y)(ax:bZFj n u c x e b t g i y)(ay:bZIY m N)(az:bZAt x L)(aA:bZIM g U M u c b m f i r)(aB:0<=j)(aC:0<=h)(aD:0<=1+(-1)*h)(aE:bZD7 n u x e b t r g i y J N)(aF:bZFX p j b c f)(aG:0<=-1+m)(aH:0<=-1+f)(aI:bZV k)(aJ:bZV e)(aK:bZV b)(aL:bZa h)(aM:bZa z)(aN:bZa j)(aO:bZBP k z)(aP:(0<=(-2)*b+(-1)*c+2*k\/0<=-1+2*b+c+(-2)*k))(aQ:(0<=(-1)*j+f+(-1)*p+(-1)*e+(-1)*g+(-32)*i+k\/0<=-1+j+(-1)*f+p+e+g+32*i+(-1)*k))
 : False:=by
 exact Gap74.uci (jYJ e j c i n u p g h b k B D z J f m K w L A M r x N y S t U)
  (efz jVB1 (l (o jVDa (q (a (a (a (a (a (a (a jVl jV6) (v 2)) jVAX) jVQ) jVe) jVAN) jVA)))) jVSd (l (o jVDb jVJ4)) (l (q (a jVGv jVAA))) (l (q (a jVnT jVAG))) (l jVnU) (l (q (a jVn jVJf))) (l (o (q (a jVZ jVo)) (q (a jVZ jVEa)))) (l jVnK) (l jVz0) (l (o jVDW (q (a (a (a jVi jVF) jVbU) jVKP)))) jVCK (l (q jVz1)) jVMa jVFf jVL6 jVCV (l jV1J) (l jVnX) (l (q (a (v 2) jVg))) (l jVz2) jVCR (l jV1D) jVCJ jVCH (l (q (a jVfg jVO))) jVfZ (l (q (a (a (a jVz3 (v 4)) jVAD) jVv))) (l jVk4) (l (q jVz6)) (l (q jVz7)) (l (q (a jVEa jVf))) (l (q (a jVR jVh))) (l (o (q (a (a (a (a (a (a (a (v 7) jVXk) jVP2) (v 5)) (v 2)) (v 9)) jVEa) jVM)) (q (a (a (a (a (a jVXk jVP2) jVBP) jVb) (v 9)) jVM)))) jVBr jVBJ jVCQ (l jVz8) jVPp (l jVH2) jVLU jVFT jVFQ jVDy jVHj jVCn jVMU (l (o (q (a jVEX jVL)) (q (a jVB jVk)))) (l (o (q (a jVWm jVAG)) (q (a jVWn jVAA)))) (l (o (q (a (a (a (a (a (a jVe jVM) jVQ) jVj) jVF) jVBP) jVB)) (q (a (a (a (a (a (a jVQv jVo) (v 6)) (v 0)) (v 7)) jVB7) jVD)))))
  (d 11 (jU 11766292 0xeff061d8987d2770c18dc6e190ce9dc36e58d0ca034d8691b8dd3) (d 3 (uL 0x3243) (d 23 (d 21 (jU 14977555 0xa5fe3a588b242978040ec6690617c6052f5dc668a91d3402050419b0d9a4193) (d 34 (jU 15010325 0xa9be1e4105a7c050c00c020b600c388b6cc9c5161220b6124ab6c5b472589ea80c0b6cc9d3) (jU 17173013 0x213fe17e34845d9141840610690e0160a3c8f927a8512f58690ee9323e447c1c6789b4701848f927a93))) (d 18 (uD 0x8d852) (d 34 (d 42 (uAI 0x9922202645) (d 43 (uD 0x115c2c) (d 44 (uAN 0x8361624) (d 21 (uO 0xcf5) (d 1 (d 46 (s 3 8 20 0xd1c014603ae0e0c2c142c0a0c1e8d00b0ae0c6eb) (uA 0xab4041)) (d 46 (uJ8 0xd1c034602908e0e0c2c142c0a0c1e8d00ee0c6e91010) (d 8 (jU 8589719 0x2b7329c8b00904824c00e0926a4c4c98254602b4d9e24302f5304d8630d) (d 45 (d 47 (d 48 (d 49 (jU 9439641 0x24523519b8369352409625a4e019b0d64e7274ccc3298ab377d9884b30ce4f2ab244913) (d 50 (uP 0x4046a5832) (jU 9441816 0xefb2314d1a5ab9e9357692c25927006b0e93b2726630c53466209630d93cd5922245))) (uac 0x9babf18d9264890904980261926a4c4c86198e241179030ad5482a6d9899)) (uZD 0x2a6c6ed9d72ee5e5e3e4ee028b9757d60bb8fa694a3)) (jU 9439640 0xb9c1316526a4812c4b49c03361ac9ce4e999860a156918bba4b30ce4f2ab244913))))))))) (jU 8491414 0x3fd611202604ceb9242e73cc2890c00410133b70f))))))
  (_6 (_q V r1 r2) (_q r3 r4 r5) (_q r6 r7 r8) (_q r9 aa ab) (_q ac ad ae) (_q af ag ah) (_q ai aj ak) (_4 al am an ao) (_q ap aq ar) (_q au av aw) (_q ax ay az) (_4 aA aB aC aD) (_q aE aF aG) (_q aH aI aJ) (_q aK aL aM) (_4 aN aO aP aQ)) (by decide +kernel)
lemma uCgA{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aL:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(k:bZDv zA zaz)(o:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(B:bZAq zL zF zM zC zd zg)(D:(zy>=0))(c:(zy<=1))(J:(zF>=0))(d:(zF<=1))(K:((8*zzm)>=0))(e:cH4 zd zF zg zM zC zA zaz zT zJ)(L:bZBS zM zC zd zF zg zA zaz zT zJ)(f:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(M:bZAb zpi zA zaz zM zC zd zF zy)(N:bZD0 zpi zT)(S:cH6 zs zzm zT zJ zgg zpi zF)(U:(zg>=0))(V:bZFk zgg)(g:cH14 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(ac:bZDl zT zK)(ad:bZDE zpi zT zJ)(ae:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(h:cH28 zg zM zC zA zaz zd zgg)(i:(zyy>=0))(af:bZE9 zg zyy)(j:bZF zK zA zaz zT zJ zd zg zL)(ag:bZA zd zF zg zT zA zaz zJ zyy zL)(l:(zexc>=0))(ah:bZEP zgg zzm)(ai:bZFn zd zrp)(m:bZET zrp zd)(aj:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(n:bZDI zd zg zgg zrp)(p:bZp zK zL zF zs zA zaz zd zrp)(t:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(am:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(u:cH27 zg zyy zv)(an:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(v:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(w:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(aq:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZAW zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZT zrp zd zg zzm zgg zyy)(aw:bZAU zzm zT zJ zgg zs)(x:bZED zgg zsec)(ax:cH3 zsec zgg zzm zs zT)(y:bZDR zs zT zzm zph)(ay:bZI zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(z:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(aB:bZFS zd zzm)(aC:bZDz zd zF zyy)(A:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ak:zs>0)(q:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(r:(8*(2*zgg+(0:ℤ)))>0)(al:32*zJ>(8*(2*zgg+(0:ℤ))))(s:zg>0):False:=by
 let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aK:ℤ:=((1+aD)/2);let aH:ℤ:=(if 0<8*0+16*zgg then 1 else 0);let aE:ℤ:=((2*zd+zF)/2);let aI:ℤ:=(min (zg) (8*0+16*zgg));let aF:ℤ:=((zK+2*0-2*zA-zaz-2*zT-64*zJ)/2);let aG:ℤ:=((zg-zyy)/2);let aJ:ℤ:=(max (0) (-zT-8*zzm-8*zph))
 exact @uCm3 zA zC zF zJ zK zL zM zT zaz zd aE aF aG aK zexc zg zgg aH aI aJ aD zph zrp zs zsec zv zy zyy zzm
  om358
  om167
  om168
  om620
  (by clear*-;omega)
  (by clear*-;omega)
  om776
  om777
  om778
  om125
  om24
  om188
  (om40 k)
  (om99 o)
  (om71 a)
  (om158 b)
  (om3 c)
  (om14 d)
  (om420 e)
  (om271 f)
  (om621 g)
  (om614 h)
  i
  (om332 j)
  l
  (om72 m)
  (om779 n)
  (om95 p)
  (om126 t)
  (om52 u)
  (om498 v)
  (om202 w)
  (om122 x)
  (om189 y)
  (om365 z)
  mb.1
  ab.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-;omega)
  om8
  om8
  om18
  (by clear*-;omega)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCm4{c k f g n u r j i b z A B D h e J w K L M s x N y S t p:ℤ}(U:bZDS e J)(V:(0<=(-1)*w\/0<=-1+(-1)*w+2*b+f+2*h+(-1)*r+(-1)*k+(-2)*c+(-1)*i))(r2:bZBg w z)(r3:bZOG n c i j g A)(r4:bZC3 h t B)(r5:bZOc K p j g e)(r6:bZFA L K)(r7:0<=2*c+i)(r8:bZGl b f S c i)(r9:bZFD r k b f h)(aa:bZKI r k n)(ab:bZDk S)(ac:0<=1+(-1)*f)(ad:0<=p)(ae:bZHs b f h r k c i j g)(af:bZBf f J)(ag:0<=j+2*n)(ah:bZIL b f h c i j g z e)(ai:bZOb h r k c i b e)(aj:0<=t)(ak:bZJF b h u n c i j g)(al:0<=D)(am:bZAt b s)(an:0<=s)(ao:bZFP n u f x c s)(ap:bZJt t b f c i j g n A y)(aq:bZE8 B y)(ar:(0<=(-1)*p+(-4)*g+2*e\/0<=(-1)*x+L))(au:bZIY e N)(av:(0<=2*e+(-1)*p+(-4)*g\/0<=2*e+(-1)*p+(-1)*M))(aw:bZIM j p M u f b e h g s)(ax:0<=k)(ay:0<=1+(-1)*i)(az:bZGW n u x c b t s j g y D N)(aA:bZFX r k b f h)(aB:0<=-1+e)(aC:bZHD g e)(aD:0<=-1+h)
 : False:=by
 exact Gap74.uci (jYL c k f g n u r j i b z A B D h e J w K L M s x N y S t p)
  (efm (l (o jVED jVH2)) (l (o jVCk (q (a (a (a (a (a (a (a jVFq jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA)))) (l (q (a jVIM jVAA))) (l jV0p) (l (q (a jVfb jVAL))) (l (o (q (a (a (a jVZ jVMF) jVF) jVBP)) (q (a (a jVZ jVDr) jVF)))) (l (o jVDW (q (a jVi jVn)))) jVCK jVfa jVGx jVFf jVK1 jVCV jVCR jVnV (l (q (a (v 2) jVr))) jVFy jVfi (l (o jVFV (q (a jVm1 (m 64 jVM))))) jVCT jVm9 jVCA jVXc jVCU jVfd (l jV0q) (l jVm5) (l (o (q (a (a jVm jVBC) jVAX)) jVQ0)) (l jVnM) (l (o (q (a (a jVAX jVm) jVBC)) (q (a (a jVAX jVm) jVl)))) (l (o (q (a (a (a (a (a (a (a (v 7) jVSa) jVIQ) (v 5)) (v 2)) (v 9)) jVDr) jVK)) (q (a (a jV0C (v 9)) jVK)))) jVBr jVCQ (l (q jVnA)) jVJr jVLU jVMd (l jVLl))
  (d 27 (uAE 0x2875d) (d 6 (jU 8489364 0x20fd3f3623f026250847c64a520a00982664a7) (d 5 (d 14 (uD 0x8984e) (jU 8491414 0x607e4fd611fc04ce48279e89213ea2420c04c099d3)) (d 30 (d 29 (uAE 0x267dd) (d 14 (uD 0x8984e) (d 0 (uL 0x3140) (d 20 (d 18 (jU 8489367 0x27e41081150be650846c6c098856462356528427) (jU 8522136 0x3fcc18608d62fce58618d411c138c2588c8ea85961867)) (d 1 (jU 8554776 0x2c39ecdfae6cb99d6e4cb9e4e0014a600a18d9b2e6c1840) (d 18 (jU 10717466 0x2bfb46170694ca7e8e532399758e3b238ac6e69c1aa19430c0a6532399b0d89c) (jU 9636121 0x2e1e026e6febcdcbccf5bc9cbc541ce117501400637372f30c0c84))))))) (d 29 (uAE 0x267dd) (d 0 (uL 0x3140) (d 1 (jU 7440665 0x3f8fdb118bafdc137320dbe7cd84ee54801309b9909c) (jU 8554779 0x1fcbf00588046cdfae74b99421bb9dcd6149b954a20e9d2e650a4c))))))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_q ab ac ad) (_2 ae af) (_q ag ah ai) (_2 aj ak) (_2 al am) (_2 an ao) (_q ap aq ar) (_2 au av) (_q aw ax ay) (_2 az aA) (_q aB aC aD)) (by decide +kernel)
lemma uCgB{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aK:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(q:bZCO zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(b:bZDO zM zC zK)(J:bZAq zL zF zM zC zd zg)(K:(zy>=0))(c:(zy<=1))(L:(zF>=0))(d:(zF<=1))(e:((8*zzm)>=0))(f:cH4 zd zF zg zM zC zA zaz zT zJ)(M:bZBS zM zC zd zF zg zA zaz zT zJ)(N:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(S:bZAb zpi zA zaz zM zC zd zF zy)(U:bZD0 zpi zT)(V:cH6 zs zzm zT zJ zgg zpi zF)(aa:(zg>=0))(ac:bZFk zgg)(g:cH14 zy zg zF zgg)(ad:((((2*zL)+zF)%2)=zF))(h:bZDl zT zK)(ae:bZDE zpi zT zJ)(i:bZCG zd zF zg zA zaz zT zJ zM zC zgg)(j:cH28 zg zM zC zA zaz zd zgg)(k:(zyy>=0))(af:bZE9 zg zyy)(l:bZ3 zK zA zaz zT zJ zd zg zL)(ag:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ah:bZEP zgg zzm)(o:bZFn zd zrp)(p:bZET zrp zd)(ai:bZAP zg zT zJ zd zF zM zC zy zA zaz zrp)(aj:bZDI zd zg zgg zrp)(r:bZp zK zL zF zs zA zaz zd zrp)(w:cH26 zg zyy zd zF zA zaz zT zJ zK zv)(al:cH13 zg zyy zd zF zA zaz zT zJ zL zK zv)(x:cH27 zg zyy zv)(am:bZAG zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZAH zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ao:bZAD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ap:bZz zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZ5 zK zL zF zs zA zaz zd zyy zT zJ zv)(ar:bZ4 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZCD zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(av:bZv zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aw:bZT zrp zd zg zzm zgg zyy)(y:bZAU zzm zT zJ zgg zs)(z:bZED zgg zsec)(ax:cH3 zsec zgg zzm zs zT)(ay:bZDR zs zT zzm zph)(A:bZI zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(B:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aA:cH1 zsec zT zzm zph)(aB:bZFS zd zzm)(aC:bZDz zd zF zyy)(D:cH7 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(0:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(1:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(ak:zs>0)(s:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(t:(8*(2*zgg+(0:ℤ)))>0)(u:32*zJ>(8*(2*zgg+(0:ℤ))))(v:zg>0):False:=by
 let aI:ℤ:=(if 0<8*0+16*zgg then 1 else 0);let aD:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz-1+0));let aF:ℤ:=((1+aD)/2);let aG:ℤ:=((zK+2*1-2*zA-zaz-2*zT-64*zJ)/2);let aH:ℤ:=((zg-zyy)/2);let aE:ℤ:=(min (8*zzm+zT+32*zJ) (8*0+16*zgg+zT));let aJ:ℤ:=(max (0) (-aE))
 exact @uCm4 zA zC zF zJ zK zL zM zT zaz zd aF aG aH zexc zg zgg aI aD aE aJ zph zrp zs zsec zv zy zyy zzm
  om620
  om767
  om768
  om326
  om24
  om773
  om774
  (om40 m)
  (om99 q)
  (om71 a)
  (om158 b)
  (om3 c)
  (om14 d)
  (om127 e)
  (om420 f)
  (om621 g)
  (om166 h)
  (om769 i)
  (om614 j)
  k
  (om500 l)
  n
  (om110 o)
  (om72 p)
  (om95 r)
  (om327 w)
  (om52 x)
  (om775 y)
  (om122 z)
  (by clear*-A;omega)
  (om365 B)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  (by clear*-u;omega)
  (by clear*-v;omega)
private def bKG:=tree85 d (fun i=>[Jd,Je,Jf,Jg].getD i Jd) (fun i=>[(s 5 10 4),(uL),(uD),(uAA),(uEW),(uEX),(uA),((fun t=>jU (t%268435456) (t >>> 28))),(uP),(uBP),(uF2),(uRG),(uAt),(uAQ),(uVj),(uKi),(uJF)].getD i (s 5 10 4)) (s 5 10 4) 6 2 5
lemma uCm5{d h e i t x j n f c K y r L S b g M U z u V s A N aa w B ab D J p ac:ℤ}(r0:bZKj M j h c e b)(r1:bZDK M j h c e b)(r2:bZEH V c e b j h d f)(r3:bZBg V L)(r4:0<=N+16*g+n)(r5:bZFh N ac n i g)(r6:bZDS b aa)(r7:bZDS g U)(r8:0<=z)(r9:(0<=(-1)*z\/0<=-1+(-1)*z+(-2)*c+(-1)*e+2*b+(-1)*j+(-1)*h+(-1)*J+2*d+f))(ad:bZBg z K)(ae:bZAt u b)(af:0<=(-1)*u+16*g)(ag:(0<=u+(-1)*b\/0<=u+(-16)*g))(ah:bZC3 b p y)(ai:0<=1+2*d+f+(-2)*r)(aj:bZQT d f r)(ak:bZAt s r)(al:(0<=s+(-1)*r\/0<=-1+s+(-1)*j+(-1)*h))(am:0<=A)(an:bZPv A d f s)(ao:bZPc A d f s)(ap:0<=2*d+f)(aq:bZJf c e J d f)(ar:bZFD j h c e b)(au:bZOg j h t)(av:bZOh x e M)(aw:bZDk J)(ax:0<=1+(-1)*e)(ay:0<=ac)(az:bZGx c e b j h d f n i)(aA:bZLk c e b j h d f n i)(aB:bZIL c e b d f n i L g)(aC:bZBI B N)(aD:bZBf J aa)(aE:bZBf e U)(aF:0<=3+n+2*t)(aG:bZMR b j h d f c g)(aH:0<=p)(aI:bZMN b i p c e n x)(aJ:0<=S)(aK:0<=w)(aL:0<=1+(-1)*b+n+32*i+K+2*w+(-1)*c)(aM:bZKI c u w)(aN:bZE8 y D)(aO:0<=37+21*t+(-4)*x+(-2)*e+(-12)*B+4*d+4*c+4*p+3*w+(-1)*n+(-32)*i+2*D)(aP:0<=265+148*t+(-16)*x+(-2)*e+(-92)*B+48*d+50*c+50*p+(-3)*n+(-96)*i+25*D)(aQ:bZIY g ab)(aR:0<=1+2*c+e+2*p)(aS:0<=h)(aT:0<=1+(-1)*f)(aU:bZD8 t x B d c p w n i D S ab)(aV:bZFX j h c e b)(aW:0<=-1+g)(aX:bZHD i g)(aY:0<=-1+b)(aZ:bZB4 K)(a0:bZB4 L)(a1:bZV d)(a2:bZD2 s A)(a3:bZJo t)(a4:(0<=-1+(-8)*g+b+(-1)*p+(-1)*y\/0<=8*g+(-1)*b+p+y))(a5:(0<=-1+2*d+f+(-1)*r+(-1)*c+(-1)*b+16*i+(-8)*g\/0<=(-2)*d+(-1)*f+r+c+b+(-16)*i+8*g))(a6:bZV c)
 : False:=by
 exact Gap74.uci (jYi d h e i t x j n f c K y r L S b g M U z u V s A N aa w B ab D J p ac)
  (efAC jVWi jVNs (l (o jVDB (q (a (a (a (a (a (a jVWs (v 2)) jVAX) jVQ) jVe) jVAN) jVA)))) (l jVjp) (l (q (a (a jVf jVJf) (v 7)))) (l (o (q (a (a (a jVp jVa8) jVF) jVBP)) (q (a (a jVp jVEa) jVF)))) (l (o jVED jVHw)) (l (o jVDb jVLb)) jVBe (l (o jVDW (q (a (a (a (a (a (a (a (a jVF5 jVAF) jVH) jVAX) jVQ) jVe) jVy) jVAI) (v 8))))) jVR0 (l (q (a jVl jVM))) (l (q (a jVl jVJf))) (l (o (q (a jVS jVo)) (q (a jVS jVEa)))) (l (q (a (a jVEG jVt) jVAH))) (l (q (a jVWb jVAP))) (l (q (a jVIP jVAL))) (l (q (a jVb jVI))) (l (o (q (a jVO jVN)) (q (a (a jVGV jVQ) jVe)))) jVBy (l (q jVv8)) (l (o jVCj (q jVv9))) jVCK (l (q (a (a (a jVMg jVa) jVAN) jVA))) jVMa jVMh (l (q (a jVXd jVT))) jVLQ jVCV jVDO (l jV1M) (l (o (q jVdw) (q (a (a (a (a (a (a (a jVnT jVAe) jVAx) (v 1)) jVAI) (v 8)) jVAk) jVEd)))) (l jVnX) (l (o jVDN (q jVNP))) (l (q (a jVa jV9))) (l (q (a (v 2) jVn))) jVN3 (l jV1N) jVCl (l (o (q (a (a jVM jVBP) jV1)) (q jVSP))) jVCJ jVCT (l (q (a (a (a (a (a jVEG (v 7)) jVB7) jVB) jVBl) jVC))) (l (q (a jVRj jVV))) (l (q (a jVAD jVd))) (l (q (a (a (a (a (a (a (a (a (a jVnQ jV8) (m (-12) jVX)) jVDi) jVB0) jVJm) jVLK) jVF) jVBP) jVBu))) (l (q (a (a (a (a (a (a (a jVnC (m (-92) jVX)) jVHl) jVJF) (m 50 jVt)) jVCF) jVDF) (m 25 jVd)))) (l (q (a jVEa jVu))) (l (q (a (a (a (k 1) jV6) (v 2)) jVCL))) jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVMi jVNt) jVAN) jVB9) jVJl) jVBp) (v 7)) jVB7) jVCI) jVAi) jVBn))) jVPp (l jVH2) jVSW jVLU (l jVdx) jVKX jVFQ (l (o (q (a jVGV jVR)) (q (a jVb jVU)))) (l (o (q (a (k 29) jVY)) (q (a jVIe (v 4))))) (l (o (q (a (a (a (a jV2 jVPa) jVM) jV1) jVJ)) (q (a (a (a jVJ3 jVo) jVt) jVG)))) (l (o (q (a (a (a (a (a jVNp jVN) jVC) jVo) jVEM) jVPa)) (q (a (a (a (a (a jVIP jVI) (v 9)) jVM) jVEO) jVJ3)))) jVDy)
  (bKG 0xa18f01427c3a5129dd1251fb0fe6a432671d3187218c18cca66f21a4e95d8cd840a252490cd8336798867020139d3d11861c4cd8a67fc3b7e101dbee4ca799c3a2a7d3e10fbdca9f3b843e71267cea3bafe3ca3a693a1f4fa8ea0cf9d4771e51d1421d5419f2011909a818dfebe6c3e5cf3a1b93b24b96b5dc820494683a7e4dd465268fd653844cc69728120a9219c6b3e2133fa9af50fe91333d3a703c264a9f47c21f3bd29f1dcb48f774865d4030a349d67ef499c4ce7bb8fa321482430291ff655f8caeb4c0a6a4320769a1c869d69874f2295983c3b1f3d45fe4f1e0f5983c3a7a844177833e40232135031beeacdb4fd635844c4980ae102415cb63335c2b7c410446682f3f5d86da7eb1ac22624c057081214bccd70adf104111980b0fd4cf4d8009bd71d70c73ca05e279a90c7c3713a9c4f205cfa431671bffcd7c4f200b72fc60e578d4c77e5faefc6125791a79ae1405222bebce52149efce9e30d40998138fe71af1d12136e7fa707132f4f272f110f2557472b031025034c27813d9879e3033ee7c085148cd88a7fc3d76e4a9f61a19361aeb96786ba5ca714698a3f5cfa4244ff9b2121fb3899c1a4e999854f47843cb606953c76568f7694174688f4a63b67dd94cc4cca24455fb54042018dd6f8964d84bae59e189ce382579a02a08e76c95cfa42957ad4049018dc44fb9fe9830a5d3874e5cdab425c303165863ee013b6bd9e642884660383fe1cba24497f1ffa60c7174e441871e1cbab505008b424c1d80ede0e8ec7d90a2121a0f4ffb2af4fa0714326c7f5cb3c35d2e538a34c41fae7d212a7ab37408160128febe1a5ba28012649ab2a4a9e213002e4382e1b6d64c1e4820090c8647f2acdd0205804a3a884e86625fbc932ca4e0138424f24e251842b3d2a42609987a37fc213b04b694a5e25e4c21272330259f8daa02100c6f5a8092031bdf97f48218c1a649602e1007d21124756c78007d1e48565e51ca02079b638081f131be028b93e57d410010aaaa28f8823328a04038fd66884a4f05304640698180070fc4caf00a2e708c0207c308b840120140e5d)
  (_6 (_4 r0 r1 r2 r3) (_4 r4 r5 r6 r7) (_4 r8 r9 ad ae) (_4 af ag ah ai) (_4 aj ak al am) (_4 an ao ap aq) (_4 ar au av aw) (_4 ax ay az aA) (_4 aB aC aD aE) (_4 aF aG aH aI) (_4 aJ aK aL aM) (_4 aN aO aP aQ) (_4 aR aS aT aU) (_4 aV aW aX aY) (_4 aZ a0 a1 a2) (_4 a3 a4 a5 a6)) (by decide +kernel)
lemma uCgC{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aQ:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(o:bZDv zA zaz)(t:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(d:bZGP zM zC zK)(e:bZDF zL zF zM zC zd zg)(K:(zy>=0))(f:(zy<=1))(L:(zF>=0))(g:(zF<=1))(h:((8*zzm)>=0))(a:cH12 zd zF zg zM zC zA zaz zT zJ)(M:bZCj zM zC zd zF zg zA zaz zT zJ)(i:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(N:bZAc zpi zA zaz zM zC zd zF zy)(S:bZD0 zpi zT)(j:cH6 zs zzm zT zJ zgg zpi zF)(U:(zg>=0))(V:bZFk zgg)(b:cH14 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(k:bZGr zT zK)(ac:bZDE zpi zT zJ)(ad:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(l:cH29 zg zM zC zA zaz zd zgg)(m:(zyy>=0))(ae:bZE9 zg zyy)(af:bZF zK zA zaz zT zJ zd zg zL)(n:bZA zd zF zg zT zA zaz zJ zyy zL)(p:(zexc>=0))(ag:bZEP zgg zzm)(ah:bZFn zd zrp)(q:bZET zrp zd)(r:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(s:bZDI zd zg zgg zrp)(ai:bZC8 zK zL zF zs zA zaz zd zrp)(ak:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(al:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(y:cH27 zg zyy zv)(am:bZCx zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(an:bZCy zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(z:bZCe zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ao:bZB7 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(A:bZCP zK zL zF zs zA zaz zd zyy zT zJ zv)(ap:bZCM zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aq:bZCE zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ar:bZB1 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZT zrp zd zg zzm zgg zyy)(av:bZAU zzm zT zJ zgg zs)(B:bZED zgg zsec)(aw:cH3 zsec zgg zzm zs zT)(ax:bZDR zs zT zzm zph)(ay:bZI zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(aA:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(aB:cH1 zsec zT zzm zph)(aC:bZG2 zd zzm)(D:bZDz zd zF zyy)(J:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(aj:zs>0)(u:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(v:(8*(2*zgg+(0:ℤ)))>0)(w:32*zJ>(8*(2*zgg+(0:ℤ))))(x:zg>0):False:=by
 let aN:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aG:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aM:ℤ:=((1+aG)/2);let aO:ℤ:=(max (-8*zzm-zT-32*zJ) (-8*0-16*zgg-zT));let aP:ℤ:=(if 0<zg then 1 else 0);let aJ:ℤ:=(if 0<8*0+16*zgg then 1 else 0);let aE:ℤ:=(max (0) (-2*zd-zF+2*zg-zM-zC-zy+2*zA+zaz-1));let aH:ℤ:=((1+aE)/2);let aK:ℤ:=(min (zg) (8*0+16*zgg));let aI:ℤ:=((zg-zyy)/2);let aD:ℤ:=((1+2*zA+zaz+3*1-3*1)/2);let aF:ℤ:=(min (aD) (zM+zC+2*1-1));let aL:ℤ:=(max (0) (-1+2*zA+zaz+aF))
 exact @uCm5 zA zC zF zJ zK zL zM zT zaz zd aH aI aD aM zexc zg zgg aN aJ aE aK aG aF aL aO aP zrp zs zsec zv zy zyy zzm
  om183
  om124
  om167
  om168
  om612
  om223
  om45
  om620
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om776
  om777
  om778
  om24
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (om40 o)
  (om184 t)
  (om71 c)
  (om243 d)
  (om244 e)
  (om3 f)
  (om14 g)
  (om127 h)
  (om419 a)
  (om771 a)
  (om271 i)
  (om224 j)
  (by clear*-b;omega)
  (om621 b)
  (om328 k)
  (om616 l)
  m
  (om331 n)
  p
  (om72 q)
  (by clear*-r;omega)
  (om779 s)
  (om52 y)
  (om770 z)
  (om766 A)
  (om122 B)
  (by clear*-D;omega)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-u;omega)
  (by clear*-v;omega)
  (by clear*-w;omega)
  (by clear*-x;omega)
  (by clear*-;omega)
  om409
  om8
  (by clear*-;omega)
  om657
  (by clear*-;omega)
  (by clear*-;omega)
  om8
private def bKH:=tree85 d (fun _=>Jh) (fun i=>[(uAA),(uD),(uDR),((fun t=>jU (t%268435456) (t >>> 28))),(s 5 10 4),(uL),(uA),(uO),(uDc),(s 3 7 15)].getD i (uAA)) (uAA) 6 1 4
lemma uCm6{e f c p S D h n j b x y t J U d g K V L aa ab ac z A M ad ae u w s B N r i:ℤ}(r0:bZKj K h f b c d)(r1:bZDK K h f b c d)(r2:0<=z)(r3:bZEH z b c d h f e j)(r4:bZBg z J)(r5:0<=-3+A+(-8)*h+(-4)*f)(r6:bZIz A h f e j b c N)(r7:bZBf M A)(r8:bZOW M e j A)(r9:bZDS g V)(af:bZC3 d r x)(ag:0<=(-1)*L+16*g+n)(ah:bZOc L i n p g)(ai:bZFA aa L)(aj:0<=1+(-2)*g+i+2*y)(ak:bZMg ab y i)(al:0<=ac+n+8*i+8*ad)(am:bZAf ad t)(an:0<=2*e+j)(ao:bZJf b c N e j)(ap:bZFD h f b c d)(aq:bZOh D c K)(ar:bZDk N)(au:0<=1+(-1)*c)(av:0<=i)(aw:bZGx b c d h f e j n p)(ax:bZIL b c d e j n p J g)(ay:bZAt ae M)(az:bZHR ae n)(aA:bZBf c V)(aB:bZMR d h f e j b g)(aC:0<=r)(aD:0<=U)(aE:bZAt b u)(aF:bZE8 x B)(aG:bZJ1 S D c w e b u n p B r)(aH:bZLn S D c w e b r n p B)(aI:(0<=u+(-1)*b+(-1)*d+(-8)*i\/0<=u+(-1)*b+(-16)*g+(-1)*r))(aJ:(0<=(-1)*i+(-4)*p+2*g\/0<=(-1)*w+aa))(aK:bZIY g s)(aL:bZBf s ab)(aM:bZBf w ac)(aN:bZMg s t i)(aO:0<=f)(aP:0<=1+(-1)*j)(aQ:bZD8 S D w e b r u n p B U s)(aR:bZFX h f b c d)(aS:0<=-1+g)(aT:bZHD p g)(aU:0<=-1+d)(aV:bZV e)(aW:bZBP z J)(aX:bZGS b c j)(aY:bZDZ y t)(aZ:(0<=-2+(-3)*d+(-1)*r+(-1)*x+(-4)*b+(-1)*c+2*h+f+(-1)*s+8*t+8*i\/0<=1+3*d+r+x+4*b+c+(-2)*h+(-1)*f+s+(-8)*t+(-8)*i))(a0:bZDZ g y)
 : False:=by
 exact Gap74.uci (jYa e f c p S D h n j b x y t J U d g K V L aa ab ac z A M ad ae u w s B N r i)
  (ef4 jVWi jVNs jVBy (l (o jVCj jVvv)) (l jVko) (l (q (a (a (a jVAa jVf) jVKZ) jVCO))) (l (o (q (a (a jVWu jVKa) jVBY)) (q (a (a (a (a (a (a (a jVZI jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jV5)))) (l (q jVUi)) (l (o (q (a (a jVWF jVAI) (v 8))) (q jVdt))) (l (o jVDb jVLb)) (l (q (a (a jVEG jV0) jVAG))) (l (q (a (a jVi jVJf) (v 7)))) (l (o (q (a (a (a jVh jVXl) jVF) jVBP)) (q (a (a jVh jVEa) jVF)))) (l (o jVDa (q (a jVl jVi)))) (l (q (a (a (a (k 1) jVAn) jVAC) jVAH))) (l (q (a (a jVW jVKV) (m (-16) jVAC)))) (l (q (a (a (a jVO (v 7)) (m 8 jVAC)) jVJt))) (l (q (a jVH7 jVAL))) jVCK (l (q (a (a (a jVMg jV3) jVAN) jVA))) jVMa (l (q (a jVXd jVT))) jVKO jVCV jVEx (l jV1M) (l jVnX) (l (q (a jVm jVv))) (l (q (a jVEw jVEP))) (l (q (a (v 2) jVn))) (l jV1N) jVCZ jVCJ (l (q (a jVC jVu))) (l (q (a jVAA jVt))) (l (q (a (a (a (a (a (a (a (a jVXY (m (-5) jVd)) jVAI) jVB0) jVBd) jVF) jVBP) jVCL) jVKG))) (l (q (a (a (a (a (a (a (a jVfe (m (-92) jVd)) jVHl) jVJF) (m 50 jV0)) jVCF) jVDF) (m 25 jVt)))) (l (o (q (a (a jVdu jVo) jVXl)) (q (a (a jVdu jVEa) jV4)))) (l (o (q (a (a jVAR jVBC) jVAj)) (q (a jVw jVS)))) (l (q (a jVEa jVa))) (l (q (a jVa jVx))) (l (q (a jVd jVb))) (l (q (a (a jVa jVLS) (m (-16) jVAC)))) jVBr jVCQ (l (q (a (a (a (a (a (a (a (a (a (a jVMi jVMW) jVAN) jVB9) jVGn) jVBn) (v 7)) jVB7) jVCe) jVAi) jVCE))) jVPp (l jVH2) jVSW jVLU jVFQ (l jVyb) (l (o (q (a (a jVDq jVH) (v 8))) (q (a jVSM jVA)))) (l (o (q (a jVJ jVI)) (q (a jVHO jVN)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVAc jVD8) jV4) jVD) jVB9) jVH) jVAx) (v 1)) jVy) jVFZ) (m 8 jVAC))) (q (a (a (a (a (a (a (a (a (a (a (k 1) jVEi) jV0) jVB) jVB0) (v 2)) jVAy) jVe) jVa) jVGf) jVXl)))) (l jV0l))
  (bKH 0x1329868818259060957c7fc42be0404230a8440b600081f700531034cf084888cd0667e566d019e6a3fea874dc91f1e4271c9873e3c1900014203fc4020c88207f9e3c84e04eb9020949909211a212cfecdc47f2388fe570bc374ce7a5cf61e73073de60e7ae7c6ae1534e038178a27e9e6dc7f398e64c3a709c4bcf32147233c2e9f23f91c47f2b85e1ba673d2e7b0f39839ef3073d73e3570a9a701c0bc5111fcfa79bfcc73261d384e25e7990a3919e174f8845c4224e9080970258082e9898373d5c33af5fd932567849e258093c03386424f03d703d7448090570de6bcb98972de9a584b386448892572e6435046705d3fa9ff742a6e0178f2138e4c39f1e8000d100ff10183040c9fe78f213813ae4082d2642484684493fb3723f91c47f0d844e6f4ca7dd0794c14f69829ea9f12bc5014089c2ceb710c5330d38fe5314c9074a128913b4c851c8cf0be7d1fd1c8fe362276f494fb41ea614f3a614f353e4aea502822716747f372194c70d74ca6320e650650a89ce98c28e26785f3f0450848e884022e022e0308c460d4735c82840337ccf355dfe1f4d7409abb1767ac538010121d4dd87507442c05926163f140a18554bbf2ec5d9eb1d65d48590b4d0c86208cf0bc7f668dc93fe0926a9c980e4c24f12c049e019c321279861708901228660cb98925d27f12c259c322444937321a823342c1f0c3f8e0fea8f4fc91e2f1c7971e47e585220428617f18ba04dc39b22452972104233c219f13f9384fe1e270ba7bae23c6c6e5b1b91be4609230184e2117fc54b6fb61b319188ca72d90a3119d140f93af8e4c199eb442712c093c03386449e0d7c97224048a1893f843707c39822f83e5d2c2591afa244489b990c4121b174fe5f006feb90508066e22b964030f32c90117c2e85840158149dff3fe68d8c1f1a89c00302c2462a281e3f7c7f5018441a021184ba0bc80020c1792d28c213171256b80187c4c6c80a3e0a5c8880c303000e0e37)
  (_6 (_q r0 r1 r2) (_4 r3 r4 r5 r6) (_q r7 r8 r9) (_4 af ag ah ai) (_q aj ak al) (_4 am an ao ap) (_q aq ar au) (_4 av aw ax ay) (_q az aA aB) (_4 aC aD aE aF) (_q aG aH aI) (_4 aJ aK aL aM) (_q aN aO aP) (_4 aQ aR aS aT) (_q aU aV aW) (_4 aX aY aZ a0)) (by decide +kernel)
lemma uCgD{zA zC zF zJ zK zL zM zT zaz zd zexc zg zgg zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(aR:0<=(0:ℤ)/\(0:ℤ)<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(m:bZDv zA zaz)(p:bZFT zd zF zy zA zaz)(r9:bZDv zM zC)(a:bZCI zM zC zd zF zg)(K:bZGP zM zC zK)(b:bZDF zL zF zM zC zd zg)(L:(zy>=0))(c:(zy<=1))(M:(zF>=0))(d:(zF<=1))(e:((8*zzm)>=0))(f:cH12 zd zF zg zM zC zA zaz zT zJ)(N:bZCj zM zC zd zF zg zA zaz zT zJ)(g:bZAQ zd zF zg zA zaz zT zJ zM zC zgg)(h:bZAc zpi zA zaz zM zC zd zF zy)(i:bZD0 zpi zT)(S:cH6 zs zzm zT zJ zgg zpi zF)(U:(zg>=0))(V:bZFk zgg)(j:cH14 zy zg zF zgg)(aa:((((2*zL)+zF)%2)=zF))(ac:bZGr zT zK)(ad:bZDE zpi zT zJ)(ae:bZCH zd zF zg zA zaz zT zJ zM zC zgg)(k:cH29 zg zM zC zA zaz zd zgg)(l:(zyy>=0))(af:bZE9 zg zyy)(ag:bZF zK zA zaz zT zJ zd zg zL)(ah:bZA zd zF zg zT zA zaz zJ zyy zL)(n:(zexc>=0))(ai:bZEP zgg zzm)(o:bZFn zd zrp)(aj:bZET zrp zd)(ak:bZBG zg zT zJ zd zF zM zC zy zA zaz zrp)(al:bZDI zd zg zgg zrp)(am:bZC9 zK zL zF zs zA zaz zd zrp)(ao:cH2 zg zyy zd zF zA zaz zT zJ zK zv)(ap:cH0 zg zyy zd zF zA zaz zT zJ zL zK zv)(u:cH27 zg zyy zv)(aq:bZCz zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(v:bZC0 zK zL zF zs zA zaz zd zrp zT zJ zv zyy)(ar:bZCf zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(au:bZB8 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(w:bZCQ zK zL zF zs zA zaz zd zyy zT zJ zv)(av:bZCN zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(aw:bZCF zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(ax:bZB2 zK zL zF zs zA zaz zd zyy zrp zT zJ zv)(x:bZT zrp zd zg zzm zgg zyy)(y:bZAU zzm zT zJ zgg zs)(z:bZED zgg zsec)(A:cH3 zsec zgg zzm zs zT)(B:bZDR zs zT zzm zph)(ay:bZI zzm zT zJ zgg zph)(az:bZB zL zF zd zzm zyy zT zrp zph)(aA:bZD zL zF zd zgg zzm zg zyy zT zJ zrp zph)(D:cH1 zsec zT zzm zph)(aB:bZG2 zd zzm)(aC:bZDz zd zF zyy)(J:cH8 zM zC zd zgg zzm zyy zA zaz zF)(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*(1:ℤ)))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*(0:ℤ)))+(2*zv))+(2*zexc))+(2*zsec))<0))(an:zs>0)(q:3*(2*zM+zC)>2*(2*zd+zF+2*zg))(r:(8*(2*zgg+(0:ℤ)))>0)(s:32*zJ>(8*(2*zgg+(0:ℤ))))(t:zg>0):False:=by
 let aP:ℤ:=(max (0) (4*zM+2*zC-2*zd-zF-2*zg));let aF:ℤ:=(max (0) (2*zd+zF+2*zg-zM-zC-2*zA-zaz));let aO:ℤ:=((1+aF)/2);let aG:ℤ:=(max (8*zM+4*zC+4*1-1) (4*zM+2*zC+4*zA+2*zaz+2*1-4*zd-2*zF-zy));let aQ:ℤ:=(max (2*zA+zaz+3*1) (aG));let aK:ℤ:=(if 0<8*0+16*zgg then 1 else 0);let aH:ℤ:=((zg-zyy)/2);let aE:ℤ:=(min (8*zzm+zT+32*zJ) (8*0+16*zgg+zT));let aL:ℤ:=(max (0) (-aE));let aD:ℤ:=((8*0+16*zgg-8*zzm)/16);let aI:ℤ:=((-zs-zT-8*zzm)/16);let aM:ℤ:=(max (16*aD+16*zzm) (16*aI+16*zzm));let aN:ℤ:=(max (0) (-zT-8*zzm-8*zph));let aJ:ℤ:=((8*zph)/16)
 exact @uCm6 zA zC zF zJ zK zL zM zT zaz zd aH aD aJ aO zexc zg zgg aP aK aE aL aM aN aF aG aQ zph zpi zrp zs zsec zv zy zyy zzm
  om183
  om124
  om358
  om167
  om168
  om615
  om501
  om763
  om502
  om620
  om24
  (by clear*-;omega)
  om773
  om774
  (by clear*-;omega)
  (by clear*-;omega)
  om494
  om497
  (om40 m)
  (om184 p)
  (om71 a)
  (om244 b)
  (om3 c)
  (om14 d)
  (om127 e)
  (om419 f)
  (om271 g)
  (om503 h)
  (om12 i)
  (om621 j)
  (om616 k)
  l
  n
  (om110 o)
  (om52 u)
  (om363 v)
  (om618 w)
  (by clear*-x;omega)
  (om775 y)
  (om122 z)
  (by clear*-A;omega)
  (om411 B)
  (om499 D)
  mb.1
  (om56 ab)
  (by clear*-no;omega)
  (by clear*-q;omega)
  (by clear*-r;omega)
  (by clear*-s;omega)
  (by clear*-t;omega)
  om8
  om490
  om715
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uBi4{zA zC zF zH zJ zK zL zM zT zaz zb zd ze zexc zg zgg zi zpf zph zpi zrp zs zsec zv zy zyy zzm:ℤ}(st:uev ze zi zb zH)(aD:0<=zpf/\zpf<=1)(mb:0<=zC/\zC<=1)(ab:0<=zaz/\zaz<=1)(J:bZDv zA zaz)(V:((((2*((2*zd)+zF))+zy)-((2*zA)+zaz))>=(-zi)))(r9:bZDv zM zC)(c:bZCI zM zC zd zF zg)(e:(((2*(zM+zC))-(2*zi))<=(2*zK)))(f:(((2*zL)+zF)<=((max 0 ((2*((2*zM)+zC))-(((2*zd)+zF)+(2*zg))))+(2*zi))))(g:(zy>=0))(h:(zy<=1))(i:(zF>=0))(j:(zF<=1))(k:((8*zzm)>=0))(l:((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))<(zM+zC))->(((((((2*zd)+zF)+(2*zg))-((2*zM)+zC))-zi)-((2*zA)+zaz))=(2*(zT+(32*zJ))))))(m:(((min (zM+zC) ((((2*zd)+zF)+(2*zg))-((2*zM)+zC)))-zi)<=(((2*zA)+zaz)+(2*(zT+(32*zJ))))))(n:(((((((2*zd)+zF)+zg)-((2*zA)+zaz))-(zT+(32*zJ)))-(((max 0 (((((2*zd)+zF)+(2*zg))-(zM+zC))-((2*zA)+zaz)))+1)/2))<=(zd+(2*((8*zpf)+(16*zgg))))))(o:bZKf zpi zA zaz zi zM zC ze zd zF zy)(p:bZD0 zpi zT)(q:((zs>0)->((zs<=(max ((-(8*zzm))-(zT+(32*zJ))) ((-((8*zpf)+(16*zgg)))-zT)))/\((4*zs)<=(max (zpi-(4*(8*zzm))) ((-zF)-(4*zT)))))))(r:(zg>=0))(s:(((8*zpf)+(16*zgg))>=0))(t:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (((8*zpf)+(16*zgg))>0) then 1 else 0)))))(u:((((2*zL)+zF)%2)=zF))(v:(((zT+(2*zK))+(3*zi))>=0))(w:((((-zpi)-1)+ze)<=(4*(zT+(32*zJ)))))(x:(((((((2*zd)+zF)+zg)-((2*zA)+zaz))-(zT+(32*zJ)))-(((max 0 (((((((2*zd)+zF)+(2*zg))-(zM+zC))-((2*zA)+zaz))-ze)+zi))+1)/2))<=(zd+(2*((8*zpf)+(16*zgg))))))(y:((zg>0)->(((((2*zM)+zC)+zi)-ze)<=(((2*zA)+zaz)+(2*(zd+(2*((8*zpf)+(16*zgg)))))))))(z:(zyy>=0))(A:bZE9 zg zyy)(B:((((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ))))>=((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ)))))\/((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ))))>=0))/\((((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))>=(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ)))))\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))>=0))/\(((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ))))<=0)\/(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))<=0))))(D:bZA zd zF zg zT zA zaz zJ zyy zL)(K:(zexc>=0))(L:((((8*zpf)+(16*zgg))=0)\/((8*zzm)=0)))(M:bZFn zd zrp)(N:bZET zrp zd)(S:((((zg-zi)-(zT+(32*zJ)))-(((max 0 ((((((2*zd)+zF)+(2*zg))-(zM+zC))-(((2*((2*zd)+zF))+zy)-((2*zA)+zaz)))-zi))+1)/2))<=((2*zrp)-zd)))(U:((zd+(2*(min zg ((8*zpf)+(16*zgg)))))<=((2*zrp)-zd)))(aa:(((((((((((6*(2*zK))-(4*((2*zL)+zF)))-(2*zs))+((2*zA)+zaz))+(11*zd))-(4*((2*zd)+zF)))-zaz)+(28*zi))-(6*zb))+(3*((2*zrp)-zd)))>=0))(ac:((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))-((((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv))(ad:((((((zg-zyy)-((((((2*zd)+zF)+zg)+zyy)-((2*zA)+zaz))-(zT+(32*zJ))))+((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((zK+(2*zH))-((2*zA)+zaz))-(2*(zT+(32*zJ)))))-(((((zd+zg)-zL)-((2*zA)+zaz))-(2*(zT+(32*zJ))))%2))<=zv))(ae:cH27 zg zyy zv)(af:(((((((((((((4*(2*zK))-((2*zL)+zF))-(5*zs))+((2*zA)+zaz))+zd)+(2*((2*zd)+zF)))-zaz)+(16*zi))-(3*zb))+((2*zrp)-zd))-(zT+(32*zJ)))+(2*(zv+(2*zyy))))>=0))(ag:(((((((((((((4*(2*zK))-((2*zL)+zF))-(5*zs))+((2*zA)+zaz))+zd)+(2*((2*zd)+zF)))-zaz)+(16*zi))-(4*zb))+((2*zrp)-zd))-(zT+(32*zJ)))+(2*(zv+(2*zyy))))>=0))(ah:(((((((((((((21*(2*zK))-(4*((2*zL)+zF)))-(24*zs))+(4*((2*zA)+zaz)))+(11*zd))-(4*zaz))+(74*zi))-(8*zb))+(8*zyy))+(3*((2*zrp)-zd)))-(2*(zT+(32*zJ))))+(4*zv))>=0))(ai:((((((((((((((17*(2*zK))-(3*((2*zL)+zF)))-(19*zs))+(4*((2*zA)+zaz)))+(7*zd))+(1*((2*zd)+zF)))-(4*zaz))+(60*zi))-(8*zb))+(8*zyy))+(1*((2*zrp)-zd)))-(1*(zT+(32*zJ))))+(4*zv))>=0))(aj:(((((((((((((74*(2*zK))-(8*((2*zL)+zF)))-(92*zs))+(24*((2*zA)+zaz)))+(38*zd))+(6*((2*zd)+zF)))-(24*zaz))+(265*zi))-(56*zb))+(50*zyy))-(3*(zT+(32*zJ))))+(25*zv))>=0))(ak:(((((((((((((161*(2*zK))-(26*((2*zL)+zF)))-(188*zs))+(42*((2*zA)+zaz)))+(86*zd))-(42*zaz))+(568*zi))-(68*zb))+(68*zyy))+(18*((2*zrp)-zd)))-(6*(zT+(32*zJ))))+(34*zv))>=0))(al:((((((((((((((25*(2*zK))-(5*((2*zL)+zF)))-(28*zs))+(6*((2*zA)+zaz)))+(12*zd))-(6*zaz))+(87*zi))-(9*zb))+(8*zyy))+(4*((2*zrp)-zd)))-(2*(zT+(32*zJ))))+(21*zH))+(4*zv))>=0))(am:((((((((((((((38*(2*zK))-(6*((2*zL)+zF)))-(44*zs))+(10*((2*zA)+zaz)))+(22*zd))-(4*((2*zd)+zF)))-(10*zaz))+(131*zi))-(15*zb))+(8*zyy))+(6*((2*zrp)-zd)))-(1*(zT+(32*zJ))))+(4*zv))>=0))(an:((((((2*zrp)-zd)-zd)>=(2*(zg+(8*zzm))))\/((((2*zrp)-zd)-zd)>=(2*(((8*zpf)+(16*zgg))+zyy))))/\(((2*(zg+(8*zzm)))>=(((2*zrp)-zd)-zd))\/((2*(zg+(8*zzm)))>=(2*(((8*zpf)+(16*zgg))+zyy))))/\(((2*(((8*zpf)+(16*zgg))+zyy))>=(((2*zrp)-zd)-zd))\/((2*(((8*zpf)+(16*zgg))+zyy))>=(2*(zg+(8*zzm)))))))(ao:((((8*zzm)+(zT+(32*zJ)))=(((8*zpf)+(16*zgg))+zT))\/(zs=(max 0 (-(min ((8*zzm)+(zT+(32*zJ))) (((8*zpf)+(16*zgg))+zT)))))))(ap:((((8*zpf)+(16*zgg))-(8*zpf))<=zsec))(aq:(zsec>=(max (((((8*zpf)+(16*zgg))-(8*zzm))-((((8*zpf)+(16*zgg))-(8*zzm))%16))+(2*(8*zzm))) (((((-zs)-zT)-(8*zzm))-((((-zs)-zT)-(8*zzm))%16))+(2*(8*zzm))))))(ar:bZDR zs zT zzm zph)(au:((((2*((8*zzm)+(zT+(32*zJ))))>=(2*(((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))+zT)))\/((2*((8*zzm)+(zT+(32*zJ))))>=(2*((zT+(8*zzm))+(8*zph)))))/\(((2*(((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))+zT))>=(2*((8*zzm)+(zT+(32*zJ)))))\/((2*(((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))+zT))>=(2*((zT+(8*zzm))+(8*zph)))))/\(((2*((zT+(8*zzm))+(8*zph)))>=(2*((8*zzm)+(zT+(32*zJ)))))\/((2*((zT+(8*zzm))+(8*zph)))>=(2*(((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))+zT))))))(av:bZB zL zF zd zzm zyy zT zrp zph)(aw:(((((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))))-(2*((zg-zyy)+zyy)))>=((((2*(zT+(32*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy))))\/(((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))))-(2*((zg-zyy)+zyy)))>=(2*((zT+(8*zzm))+(8*zph)))))/\((((((2*(zT+(32*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))))-(2*((zg-zyy)+zyy))))\/(((((2*(zT+(32*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))>=(2*((zT+(8*zzm))+(8*zph)))))/\(((2*((zT+(8*zzm))+(8*zph)))>=((((-((2*zL)+zF))-((2*zd)+zF))+(2*((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm))))-(2*((zg-zyy)+zyy))))\/((2*((zT+(8*zzm))+(8*zph)))>=((((2*(zT+(32*zJ)))+((2*zrp)-zd))-zd)-(2*((zg-zyy)+zyy)))))))(ax:cH1 zsec zT zzm zph)(ay:((zd+(2*(8*zzm)))>=(-zi)))(az:(((ze+((2*zd)+zF))+(2*zyy))>=0))(d:((((2*zM)+zC)>0)->(((((((2*(zd+(2*((((8*zpf)+(16*zgg))-(8*zzm))+(8*zzm)))))+(2*zyy))+((2*zA)+zaz))+ze)-zi)-((2*zM)+zC))>=(min (max 0 ((((2*zA)+zaz)+(min (((((2*zA)+zaz)+(3*(ze-zi)))+1)/2) ((((zM+zC)+ze)-zi)+ze)))-1)) ((ze+((2*zd)+zF))+(2*zyy))))))(no:((((((((((((((((0+(2*(2*zK)))+((-1)*((2*zL)+zF)))+((-3)*zs))+(1*((2*zA)+zaz)))+(3*zd))+(1*((2*zd)+zF)))+((-1)*zaz))+(8*zi))+(4*zyy))+(1*((2*zrp)-zd)))+((-1)*(zT+(32*zJ))))+(2*zH))+(2*zv))+(2*zexc))+(2*zsec))<0))(aF:¬(zs>0/\3*(2*zM+zC)>2*(2*zd+zF+2*zg)/\(8*(2*zgg+zpf))>0/\32*zJ>(8*(2*zgg+zpf))/\zg>0/\zpf=1)):False:=by
 have aE:zpf=0\/zpf=1:=by clear*-aD;omega
 unfold uev at st;rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .rcases aE with rfl|rfl
  .by_cases a:zs>0;swap
   .exact uCfL (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfV (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+0))>0;swap
   .exact uCff (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+0));swap
   .exact uCfp (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCfz (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact uCf9 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
  .by_cases a:zs>0;swap
   .exact uCfM (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfW (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+1))>0;swap
   .exact uCfg (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+1));swap
   .exact uCfq (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf0 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact aF ⟨a,b,aA,aB,aC,rfl⟩
 .rcases aE with rfl|rfl
  .by_cases a:zs>0;swap
   .exact uCfN (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfX (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+0))>0;swap
   .exact uCfh (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+0));swap
   .exact uCfr (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf1 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact uCgA (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
  .by_cases a:zs>0;swap
   .exact uCfO (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfY (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+1))>0;swap
   .exact uCfi (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+1));swap
   .exact uCfs (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf2 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact aF ⟨a,b,aA,aB,aC,rfl⟩
 .rcases aE with rfl|rfl
  .by_cases a:zs>0;swap
   .exact uCfP (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfZ (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+0))>0;swap
   .exact uCfj (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+0));swap
   .exact uCft (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf3 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact uCgB (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
  .by_cases a:zs>0;swap
   .exact uCfQ (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfa (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+1))>0;swap
   .exact uCfk (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+1));swap
   .exact uCfu (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf4 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact aF ⟨a,b,aA,aB,aC,rfl⟩
 .rcases aE with rfl|rfl
  .by_cases a:zs>0;swap
   .exact uCfR (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfb (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+0))>0;swap
   .exact uCfl (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+0));swap
   .exact uCfv (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf5 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact uCgC (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
  .by_cases a:zs>0;swap
   .exact uCfS (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfc (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+1))>0;swap
   .exact uCfm (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+1));swap
   .exact uCfw (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf6 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact aF ⟨a,b,aA,aB,aC,rfl⟩
 .rcases aE with rfl|rfl
  .by_cases a:zs>0;swap
   .exact uCfT (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfd (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+0))>0;swap
   .exact uCfn (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+0));swap
   .exact uCfx (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf7 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact uCgD (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
  .by_cases a:zs>0;swap
   .exact uCfU (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a
   by_cases b:3*(2*zM+zC)>2*(2*zd+zF+2*zg);swap
   .exact uCfe (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b
   by_cases aA:(8*(2*zgg+1))>0;swap
   .exact uCfo (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA
   by_cases aB:32*zJ>(8*(2*zgg+1));swap
   .exact uCfy (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB
   by_cases aC:zg>0;swap
   .exact uCf8 (zA:=zA) (zC:=zC) (zF:=zF) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zd:=zd) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) aD mb ab J V r9 c e f g h i j k l m n o p q r s t u v w x y z A B D K L M N S U aa ac ad ae af ag ah ai aj ak al am an ao ap aq ar au av aw ax ay az d no a b aA aB aC
   exact aF ⟨a,b,aA,aB,aC,rfl⟩
lemma uCjg{f h g a c d e:ℤ}(i:bZF5 d g e c f)(j:bZHD a h)(k:bZHA c d a g e f)(l:bZHc c d a g e f)(m:bZMn e h)(n:bZJb c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jVfo jV1S)
  Jj
  (_4 i (_2 j k) l (_2 m n)) (by decide +kernel)
lemma uDeN{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZJp zM zD zg)(v:cH44 zM zD zg)(w:bZJR zD zA)(d:bZHd zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZIq zK zM)(i:bZCl zM zA zD zB)(j:bZDo zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA4 zM zR zL zD zg zA)(l:cH37 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEg zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH15 zK zM zD zg zR zL zB zA zP)(b:(zg<((16*zB)+8)))(c:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCjg zA zB zD zL zM zR zg
  (om295 d)
  (om159 e)
  (om780 a)
  (om781 a)
  (om180 b)
  (om421 c)
lemma uCjh{g i f r j e t h n p c k m:ℤ}(u:bZPi f c e g n)(w:0<=(-2)*f+(-2)*c+e+2*g+2*n)(N:bZBf k n)(r3:bZE0 k n)(r4:bZAt m c)(r5:bZEI m c i)(r6:bZDj c p)(r7:bZAf c p)(r8:0<=g)(r9:0<=f)(x:0<=(-1)*e+2*f+2*c)(y:bZKs h f c e g)(z:bZF5 h f c e g)(A:bZBf r e)(B:bZKk f c g h k i)(D:bZAy t f m)(J:bZGX r e f c h j i g t p)(K:bZMn c i)(L:bZOp e h j)(M:bZN5 e h j)(S:0<=(-1)*g)(U:bZOd p i)(V:(0<=-3+2*f+c+e+(-1)*k+m+h+(-32)*j\/0<=2+(-2)*f+(-1)*c+(-1)*e+k+(-1)*m+(-1)*h+32*j))(aa:(0<=(-1)*g+(-1)*e+(-1)*h+10*j+i\/0<=-1+g+e+h+(-10)*j+(-1)*i))(ab:bZMx j i)
 : False:=by
 exact Gap74.uci (jYm g i f r j e t h n p c k m)
  (b 12 (b 6 (b 3 (efD (l (q jV1T)) (l (q jV1U)) jVfq) jV1W) (axE 6 (l (q (a jVB jVAF))) jVJu jVA9 jVCD (l (q (a jVS2 jVAG))) jVP3)) (b 18 (axE 12 jVP4 jVF0 jVft jVN7 jVS4 (l jVnZ)) (b 21 jV1X (azC 21 (o jVnb jVnc) (o (q (a (a (a (a (a (a (a jVAa jV7) jVB) (v 5)) jVJ) jVI) (v 7)) jVF1)) (q (a (a (a (a (a (a jVXn jVD) jVE) jVG) jVN) jVF) jVGw))) (o (q (a (a (a (a jVj jVE) jVF) jVKb) (v 1))) (q (a (a (a (a jVJw (v 5)) (v 7)) jVKh) jVe))) jVXo))))
  (d 21 (uAE 0x23696) (d 22 (s 3 7 13 0x5880a1510206202c84e6021) (d 5 (d 23 (jU 7377291 0x27e66e8083ad61d906e4d7) (d 24 (jU 5280139 0x762745008e174cd7) (d 3 (s 2 8 9 0x81171f0d171e152210) (s 3 9 8 0x80824121b0c8b81223)))) (uDE 0x6e14))))
  (_6 u (_2 w N) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 x y) z (_2 A B) D (_2 J K) L (_2 M S) (_2 U V) (_2 aa ab)) (by decide +kernel)
lemma uDeO{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(k:(zB>=0))(g:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(j:bZJp zM zD zg)(u:cH44 zM zD zg)(v:bZJR zD zA)(b:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(l:bZCl zM zA zD zB)(e:bZDo zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA4 zM zR zL zD zg zA)(o:cH37 zK zA zM zR zL)(f:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEg zP zg zR zD zM zA)(r:cH23 zR zL zB)(h:cH15 zK zM zD zg zR zL zB zA zP)(i:(zg<((16*zB)+8)))(a:bZMb zM zR zL zA)
 : False:=by
 let x:ℤ:=((1+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCjh zA zB zD zK zL zM zP zR x y zg z aa
  om505
  om506
  om507
  om508
  om226
  om96
  om2
  om0
  c
  g
  (by clear*-j;omega)
  (om422 b)
  (om295 b)
  (om216 d)
  (om509 e)
  (om86 f)
  (om366 h)
  (om180 i)
  (om423 a)
  (om424 a)
  (om425 a)
  om622
  (by clear*-;omega)
  (by clear*-;omega)
  om510
lemma uCji{e h f r p g t i m u c j n:ℤ}(w:bZPi f c g e m)(x:0<=(-2)*f+(-2)*c+g+2*e+2*m)(S:bZBf j m)(r3:0<=j)(r4:bZE0 j m)(r5:bZAt n c)(r6:bZEI n c h)(r7:bZAf c u)(r8:0<=(-1)*g+2*f+2*c)(r9:0<=2*f+(-1)*e)(y:bZKs i f c g e)(z:bZF5 i f c g e)(A:bZBf r g)(B:bZKk f c e i j h)(D:bZAy t f n)(J:bZGX r g f c i p h e t u)(K:bZMn c h)(L:bZOp g i p)(M:0<=-1+e)(N:bZa f)(U:(0<=-3+(-1)*c+e+2*m+(-1)*j+n\/0<=2+c+(-1)*e+(-2)*m+j+(-1)*n))(V:(0<=5+2*c+(-1)*i+2*f+(-2)*g+(-1)*e+16*h\/0<=-6+(-2)*c+i+(-2)*f+2*g+e+(-16)*h))(aa:bZJB h p)
 : False:=by
 exact Gap74.uci (jYm e h f r p g t i m u c j n)
  (b 11 (b 5 (b 2 jV1a (axB 2 jVfq jVEc jVS1)) (axE 5 (l (q (a jVN jVB))) jVXm jVJu (l (q (a jVS2 jVAG))) jVfw jVP3)) (axK 11 jVP4 jVF0 jVft jVN7 jVS4 (l jVnZ) jVKg jVFj jVIL (l (o (q (a (a (a (a jVPj (v 0)) jVAE) jVJ) jVI)) (q (a (a (a (a jVXN jVj) jVAJ) jVG) jVN)))) (l (o (q (a (a (a (a (a (a (k 5) jVAG) jVF) jV7) jVAv) jVj) jVDG)) (q (a (a (a (a (a (a jVBm jVAA) (v 7)) jV8) jVA8) (v 0)) jVC1)))) jVMk))
  (d 19 (uAE 0x20619) (d 20 (uOp 0x2d61840820c81745e85c) (d 4 (d 6 (d 21 Jk (d 22 (s 3 9 9 0x101148402619160a48409) (jU 6359309 0xbecd0bd00f1744cb8bd16))) (uDE 0x6615)) (d 6 (d 22 (jU 6326668 0x2fc8b40058389ac918b9) (d 21 Jk (jU 6359434 0x5f634e00f128b22d))) (uDE 0x6615)))))
  (_6 w x S (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 y) z (_2 A B) D (_2 J K) L (_2 M N) U (_2 V aa)) (by decide +kernel)
lemma uDeP{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(k:(zB>=0))(s:(zD>=0))(t:(zg>0))(u:(((2*zM)+0)>0))(h:bZJp zM zD zg)(v:cH44 zM zD zg)(i:bZJR zD zA)(b:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(c:bZIq zK zM)(l:bZCl zM zA zD zB)(d:bZDo zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA4 zM zR zL zD zg zA)(o:cH37 zK zA zM zR zL)(e:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEg zP zg zR zD zM zA)(r:cH23 zR zL zB)(f:cH15 zK zM zD zg zR zL zB zA zP)(g:(zg<((16*zB)+8)))(a:cH48 zM zR zL zA)
 : False:=by
 let x:ℤ:=((1+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCji zA zB zD zK zL zM zP zR x y zg z aa
  om505
  om506
  om507
  (by clear*-;omega)
  om508
  om226
  om96
  om0
  (by clear*-h;omega)
  (om623 i)
  (om422 b)
  (om295 b)
  (om216 c)
  (om509 d)
  (om86 e)
  (om366 f)
  (om180 g)
  (om426 a)
  (om427 a)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uCjj{f h g a c d e:ℤ}(i:bZF5 d g e c f)(j:bZHD a h)(k:bZHA c d a g e f)(l:bZHc c d a g e f)(m:bZJC e h)(n:bZJb c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jVfo jV1d)
  Jj
  (_4 i (_2 j k) l (_2 m n)) (by decide +kernel)
lemma uDeQ{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZJp zM zD zg)(v:cH44 zM zD zg)(w:bZJR zD zA)(d:bZHd zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZIq zK zM)(i:bZCl zM zA zD zB)(j:bZDo zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA4 zM zR zL zD zg zA)(l:cH37 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEg zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH15 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(c:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCjj zA zB zD zL zM zR zg
  (om295 d)
  (om159 e)
  (om780 a)
  (om781 a)
  (om169 b)
  (om421 c)
lemma uCjk{e h f t m g u i j p c n r:ℤ}(w:bZPi f c g e j)(x:0<=(-2)*f+(-2)*c+g+2*e+2*j)(S:bZBf n j)(r3:bZE0 n j)(r4:bZEI r c h)(r5:bZAf c p)(r6:0<=e)(r7:0<=f)(r8:bZKs i f c g e)(r9:bZF5 i f c g e)(y:bZBf t g)(z:bZKk f c e i n h)(A:bZAy u f r)(B:bZGX t g f c i m h e u p)(D:bZPd c h)(J:bZJC c h)(K:bZOp g i m)(L:bZN5 g i m)(M:0<=(-1)*e)(N:(0<=6+3*f+2*c+(-2)*g+(-1)*e+(-1)*j+(-1)*i+16*h\/0<=-7+(-3)*f+(-2)*c+2*g+e+j+i+(-16)*h))(U:bZOr c p h)(V:bZJB h m)
 : False:=by
 exact Gap74.uci (jYm e h f t m g u i j p c n r)
  (b 11 (b 5 (b 2 jV1a jVnd) (axE 5 jVJu jVA9 jVCD jVP3 jVP4 jVF0)) (b 16 (axC 11 jVft jVN7 jVS4 jVnf) (axE 16 jVKg jVLX jVE4 (l (o (q (a (a (a (a (a (a (a (k 6) jVC6) jVAG) jVAv) jVj) jVA) jVF) jVDG)) (q (a (a (a (a (a (a (a jVCN jVDp) jVAA) jVA8) (v 0)) (v 8)) (v 7)) jVC1)))) (l (o jV1e jV1f)) jVMk)))
  (d 4 (d 19 (d 20 Jl (d 3 (d 21 Jm Jn) (s 3 5 7 0x226d62109))) (d 20 Jl (d 21 (d 3 (s 2 8 9 0x811608170d2a1e0e10) (s 2 8 9 0x810a080b0d1e060e04)) Jn))) (d 21 (d 20 Jl (d 3 (jU 8554765 0x57d37c8932042e4c27dc9a4baac) (jU 7408012 0xdf63462646002ec2794177))) (uK2 0x13f2141e0039c0ba853)))
  (_6 w x S (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 y) z A B (_2 D J) K (_2 L M) N (_2 U V)) (by decide +kernel)
lemma uDeR{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(j:(zB>=0))(h:(zD>=0))(r:(zg>0))(s:(((2*zM)+0)>0))(t:bZJp zM zD zg)(u:cH44 zM zD zg)(v:bZJR zD zA)(c:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(e:bZIq zK zM)(k:bZCl zM zA zD zB)(f:bZDo zD zg zA zR zM zB)(l:bZEQ zK zR zL)(m:bZA4 zM zR zL zD zg zA)(n:cH37 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEg zP zg zR zD zM zA)(q:cH23 zR zL zB)(i:cH15 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:bZMb zM zR zL zA)
 : False:=by
 let x:ℤ:=((1+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCjk zA zB zD zK zL zM zP zR x y zg z aa
  om505
  om506
  om507
  om508
  om96
  om0
  d
  h
  (om422 c)
  (om295 c)
  (om216 e)
  (om509 f)
  (om86 g)
  (om366 i)
  (om217 b)
  (om169 b)
  (om423 a)
  (om424 a)
  (om425 a)
  (by clear*-;omega)
  om782
  om296
lemma uCjl{f b c t e h w n r u i g p j:ℤ}(x:bZPi c g h f r)(y:0<=(-2)*c+(-2)*g+h+2*f+2*r)(U:bZBf p r)(r3:0<=p)(r4:bZE0 p r)(r5:0<=t+(-2)*f+2*h+n+(-32)*e+(-2)*u)(r6:bZJC j b)(r7:bZEI j g b)(r8:bZDj g i)(r9:bZAf g i)(z:0<=2*c+(-1)*f)(A:bZKs n c g h f)(B:bZF5 n c g h f)(D:bZBf t h)(J:bZKk c g f n p b)(K:0<=(-1)*t+2*f+(-2)*h+(-1)*n+32*e+2*u)(L:bZAy w c j)(M:bZGX t h c g n e b f w i)(N:bZPd g b)(S:bZJC g b)(V:bZOp h n e)(aa:bZN5 h n e)(ab:0<=-1+f)(ac:bZa c)(ad:(0<=-4+j+(-1)*b+2*i+n+c+(-1)*h+f+t+(-10)*e\/0<=3+(-1)*j+b+(-2)*i+(-1)*n+(-1)*c+h+(-1)*f+(-1)*t+10*e))(ae:(0<=-8+j+(-15)*b+(-1)*g+2*i+n+(-1)*c+f+10*e\/0<=7+(-1)*j+15*b+g+(-2)*i+(-1)*n+c+(-1)*f+(-10)*e))(af:(0<=-5+j+(-6)*b+2*i+c+(-1)*h+4*e\/0<=4+(-1)*j+6*b+(-2)*i+(-1)*c+h+(-4)*e))(ag:(0<=-13+(-1)*c+(-1)*g+f+r+j+(-25)*b+2*i+6*e\/0<=12+c+g+(-1)*f+(-1)*r+(-1)*j+25*b+(-2)*i+(-6)*e))(ah:(0<=-10+c+g+(-2)*f+(-8)*e+(-1)*u+(-20)*b+j+2*i\/0<=9+(-1)*c+(-1)*g+2*f+8*e+u+20*b+(-1)*j+(-2)*i))(ai:(0<=-3+(-1)*c+(-1)*g+(-1)*h+16*e+(-8)*b+j+2*i\/0<=2+c+g+h+(-16)*e+8*b+(-1)*j+(-2)*i))(aj:(0<=-7+(-1)*c+(-1)*g+f+n+10*e+(-15)*b+j+2*i\/0<=6+c+g+(-1)*f+(-1)*n+(-10)*e+15*b+(-1)*j+(-2)*i))(ak:bZBK f)(al:(0<=-8+(-1)*p+r+(-1)*h+12*e+(-18)*b+j+2*i\/0<=7+p+(-1)*r+h+(-12)*e+18*b+(-1)*j+(-2)*i))(am:(0<=-10+(-1)*p+(-19)*b+2*g+(-1)*n+c+(-1)*h+(-1)*f+2*e\/0<=9+p+19*b+(-2)*g+n+(-1)*c+h+f+(-2)*e))(an:bZPw b e)
 : False:=by
 exact Gap74.uci (jYn f b c t e h w n r u i g p j)
  (efj (l (q (a jV1g jVAJ))) (l (q (a (a (a (a jV8 jVAD) (v 5)) jVAI) jVAE))) jVng jVEl jVMl jVfy jVfz jVN8 jVf0 jVIS jVfw jVMm jVMn jVF0 jVXq jVf1 jVIT (l (q (a jV1j jVD6))) (l jVS5) jVXr jVKg jVLX jVFj jVIL (l (o (q (a (a (a (a (a (a (a (a (a jVBE jVL) jVe) jVAG) (v 7)) (v 2)) jVE) (v 0)) (v 3)) jVKh)) (q (a (a (a (a (a (a (a (a jVZk (v 1)) jVAA) jVF) jVH) (v 5)) jVj) jVP) jVKb)))) (l (o (q (a (a (a (a (a (a (a jVZq jVNj) jVJ) jVAG) (v 7)) jVH) (v 0)) jVKb)) (q (a (a (a (a (a (a (a (a (k 7) jVk) (m 15 (v 1))) jVG) jVAA) jVF) (v 2)) jVj) jVKh)))) (l (o (q (a (a (a (a (a (a jVBU jVL) jVOz) jVAG) (v 2)) jVE) jVBk)) (q (a (a (a (a (a (a (k 4) jVk) jVDz) jVAA) jVH) (v 5)) jVBq)))) (l (o (q (a (a (a (a (a (a (a (a jVE7 jVH) jVJ) (v 0)) (v 8)) jVL) (m (-25) (v 1))) jVAG) jVPn)) (q (a (a (a (a (a (a (a (a jVEU (v 2)) jVG) jVj) jVA) jVk) (m 25 (v 1))) jVAA) jVNi)))) (l (o (q (a (a (a (a (a (a (a (a jVDK (v 2)) jVG) jVAN) jVLY) jVC) (m (-20) (v 1))) jVL) jVAG)) (q (a (a (a (a (a (a (a (a (k 9) jVH) jVJ) jVAI) jVHk) (v 9)) (m 20 (v 1))) jVk) jVAA)))) (l (o (q (a (a (a (a (a (a (a jVAa jVH) jVJ) jVE) jVKY) jVHm) jVL) jVAG)) (q (a (a (a (a (a (a (a (k 2) (v 2)) jVG) (v 5)) jVKf) jVEp) jVk) jVAA)))) (l (o (q (a (a (a (a (a (a (a (a jVCN jVH) jVJ) (v 0)) (v 7)) jVKb) jVNj) jVL) jVAG)) (q (a (a (a (a (a (a (a (a (k 6) (v 2)) jVG) jVj) jVF) jVKh) (m 15 (v 1))) jVk) jVAA)))) (l jVr7) (l (o (q (a (a (a (a (a (a (a jVBc jVN) (v 8)) jVE) (m 12 (v 4))) (m (-18) (v 1))) jVL) jVAG)) (q (a (a (a (a (a (a (a (k 7) jVI) jVA) (v 5)) jVMG) (m 18 (v 1))) jVk) jVAA)))) (l (o (q (a (a (a (a (a (a (a (a jVDK jVN) (m (-19) (v 1))) jVAH) jVF) (v 2)) jVE) jVj) jVAu)) (q (a (a (a (a (a (a (a (a (k 9) jVI) (m 19 (v 1))) jVAD) (v 7)) jVH) (v 5)) (v 0)) jVAl)))) jVni)
  (d 23 (uAE 0x206da) (d 24 (s 3 10 11 0x280181314c2412a0aa082634c536) (d 25 (s 3 8 10 0xa8586051504d58a35156) (d 26 (s 3 5 8 0xcc52e8a92e) (d 27 (s 3 8 10 0x8008320908572a494d40) (d 28 (s 4 9 11 0x48040a03128420a348a45d211) (d 29 (s 3 8 11 0xa02072109829398d3e1339) (d 7 (d 30 (s 3 8 11 0xb85020222b102d18b61311) (d 31 (d 32 (jU 5280140 0x235b608460992b7286) (d 4 (d 33 (jU 3150474 0xa0043144306820f) (d 34 (s 4 8 9 0xc0203a228831325310) (jU 8557069 0x2b6913dcdd1010e44c13e7172f0f60))) (d 34 (uQO 0x27eb0f54260059c2129f) (s 4 10 8 0x8083a0943115c5108011)))) (d 33 (jU 6328844 0x5fcc596d011e07639131f3cf) (d 34 (uQO 0x27ed3a84c00b380b129f) (d 4 (jU 8557069 0x2bf655e4249010dc4c13e494ab8f58) (s 4 5 5 0x10f56f4)))))) (d 34 (uQO 0x27eb0f541e0059c2129f) (d 4 (jU 8556942 0x1bfbcd769ba20212389077ba7a5208ef88) (jU 6394379 0xbfbd4003c305d2092b93)))))))))))
  (_6 (_2 x y) (_2 U r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 z A) (_2 B D) (_q J K L) (_2 M N) (_2 S V) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_q al am an)) (by decide +kernel)
lemma uDeS{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(k:(zB>=0))(r:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZJp zM zD zg)(v:cH44 zM zD zg)(i:bZJR zD zA)(c:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(l:bZCl zM zA zD zB)(e:bZDo zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA4 zM zR zL zD zg zA)(f:cH37 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEg zP zg zR zD zM zA)(q:cH23 zR zL zB)(h:cH15 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:cH48 zM zR zL zA)
 : False:=by
 let x:ℤ:=((1+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (x) (0));let y:ℤ:=((zK-2*zA+2*zM+zR-32*zL)/2);let ab:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCjl zA zB zD zK zL zM zP zR x y z zg aa ab
  om505
  om506
  om507
  (by clear*-;omega)
  om508
  om511
  om218
  om96
  om2
  om0
  (om623 i)
  (om422 c)
  (om295 c)
  (om216 d)
  (om509 e)
  (om783 f)
  (om86 g)
  (om366 h)
  (om217 b)
  (om169 b)
  (om426 a)
  (om512 a)
  (om427 a)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om119
  (by clear*-;omega)
  (by clear*-;omega)
  om784
lemma uCjm{f i c k g d m h n e j:ℤ}(p:bZEI j e i)(r:bZAf e n)(v:0<=i)(w:0<=-1+3*d+(-2)*c+(-2)*e)(x:0<=2*c+(-1)*f)(y:bZF5 h c e d f)(z:bZHD g i)(A:bZBf k d)(B:bZHA d h g c e f)(D:bZHc d h g c e f)(s:bZAy m c j)(t:bZGX k d c e h g i f m n)(u:bZJb d h g)
 : False:=by
 exact Gap74.uci (jYo f i c k g d m h n e j)
  (b 6 (b 3 jVXt (axB 3 (l (q (a (a (a jV2 jVFw) jV8) jVAF))) jVfw jVP5)) (b 9 jV1l (axC 9 jV1n jVXu (l (q (a (a (a (a (a (a (a jVfu jVAF) jVAh) jVFh) jVFi) jVAN) jVQ) jVIj))) (l (o jVP6 (q jV1o))))))
  Jw
  (_8 p (_2 r v) w (_2 x y) z (_2 A B) (_2 D s) (_2 t u)) (by decide +kernel)
lemma uDeT{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(b:(zB>=0))(s:(zD>=0))(u:(zg>0))(v:(((2*zM)+0)>0))(w:bZJp zM zD zg)(g:cH44 zM zD zg)(h:bZJR zD zA)(i:bZHd zR zD zg zM zA)(j:((32*zL)>((16*zB)+8)))(c:bZIq zK zM)(l:bZCl zM zA zD zB)(m:bZDo zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZA4 zM zR zL zD zg zA)(o:cH37 zK zA zM zR zL)(d:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEg zP zg zR zD zM zA)(r:cH23 zR zL zB)(e:cH15 zK zM zD zg zR zL zB zA zP)(t:(zg>((16*zB)+8)))(f:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 let y:ℤ:=(min (zg) (8+16*zB));let x:ℤ:=((zg)/2)
 exact @uCjm zA zB zD zK zL zM zP zR x zg y
  om96
  om0
  b
  (by clear*-g;omega)
  (om623 h)
  (om295 i)
  (om159 j)
  (om216 c)
  (om780 a)
  (om781 a)
  (om86 d)
  (om366 e)
  (om421 f)
lemma uCjn{h i e k f g w j r n c u t p:ℤ}(x:0<=u)(y:(0<=t+(-1)*u\/0<=t+(-2)*e))(U:0<=k+(-2)*h+2*g+j+(-32)*f+(-2)*r)(r3:bZJC p i)(r4:bZEI p c i)(r5:bZDj c n)(r6:bZAf c n)(r7:0<=h)(r8:0<=e)(r9:bZKs j e c g h)(z:bZF5 j e c g h)(A:bZBf k g)(B:bZJx g t h e i)(D:bZOp k j f)(J:0<=(-1)*k+2*h+(-2)*g+(-1)*j+32*f+2*r)(K:bZAy w e p)(L:bZGX k g e c j f i h w n)(M:bZPF c i)(N:bZOp g j f)(S:bZN5 g j f)(V:0<=(-1)*h)(aa:(0<=-2+p+c+(-1)*n+e+(-16)*f\/0<=1+(-1)*p+(-1)*c+n+(-1)*e+16*f))(ab:bZPw i f)(ac:(0<=-2+(-1)*h+j+(-1)*e+(-1)*c+2*g+(-4)*i+(-8)*f+(-1)*r\/0<=1+h+(-1)*j+e+c+(-2)*g+4*i+8*f+r))(ad:(0<=2+2*e+c+(-1)*g+12*i+k+(-24)*f+n\/0<=-3+(-2)*e+(-1)*c+g+(-12)*i+(-1)*k+24*f+(-1)*n))
 : False:=by
 exact Gap74.uci (jYn h i e k f g w j r n c u t p)
  (b 12 (efM jVEc (l (o jVmD (q (a jVI jV8)))) (l (q (a jV1h jVAJ))) jVfz (l (o (q (a jVL jVD)) jVnh)) (l (q (a jVB jVAF))) jVJu jVA9 jVCD jVP3 jVP4 jVF0) (b 18 (axE 12 jVf4 jVXv (l (q (a jV1i jVAE))) jVIT jVS4 jVf5) (b 21 jV1X (axC 21 (l (o (q (a (a (a (a jVJO jVB) jVC) (v 2)) jVKf)) (q (a (a (a (a jVDk jVD) (v 9)) jVH) jVKY)))) jVni (l (o (q (a (a (a (a (a (a (a jVf6 (v 7)) jVH) jVD) jVA8) jVCO) jVLY) jVA)) (q (a (a (a (a (a (a (a jVf7 jVF) (v 2)) jVB) jVAv) jVBY) jVHk) (v 8))))) (l (o (q (a (a (a (a (a (a jVS7 jVB) jVE) jVNh) (v 3)) (m (-24) (v 4))) (v 9))) (q (a (a (a (a (a (a (a jVAa jV8) jVD) (v 5)) (m (-12) (v 1))) jVP) (m 24 (v 4))) jVC))))))))
  (d 4 (uDE 0x7213) (d 21 (s 2 6 11 0x282093041d14097a3) (d 1 (d 22 Jx (d 23 (s 3 7 10 0x221024844206494408) (d 24 (s 3 6 9 0x234c828a512208) (jU 5312907 0x60f1f72ae2527e000)))) (d 22 Jx (jU 6357260 0xbea7200a339ca559)))))
  (_6 x (_2 y U) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 z A) B (_2 D J) K (_2 L M) N (_2 S V) (_2 aa ab) (_2 ac ad)) (by decide +kernel)
lemma uDeU{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(l:(zB>=0))(i:(zD>=0))(r:(zg>0))(s:(((2*zM)+0)>0))(t:bZJp zM zD zg)(u:cH44 zM zD zg)(v:bZJR zD zA)(b:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(e:bZCl zM zA zD zB)(m:bZDo zD zg zA zR zM zB)(f:bZEQ zK zR zL)(n:bZA4 zM zR zL zD zg zA)(g:cH37 zK zA zM zR zL)(h:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEg zP zg zR zD zM zA)(q:cH23 zR zL zB)(j:cH15 zK zM zD zg zR zL zB zA zP)(k:(zg>((16*zB)+8)))(a:bZMb zM zR zL zA)
 : False:=by
 let aa:ℤ:=(min (zA) (zM));let x:ℤ:=(max (0) (-1+2*zA+aa));let ab:ℤ:=(min (x) (2*zD));let y:ℤ:=((zK-2*zA+2*zM+zR-32*zL)/2);let ac:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCjn zA zB zD zK zL zM zP zR y z zg x ab ac
  (by clear*-;omega)
  (by clear*-;omega)
  om511
  om218
  om96
  om2
  om0
  c
  i
  (om422 b)
  (om295 b)
  (om216 d)
  (by clear*-e;omega)
  (om513 f)
  (om783 g)
  (om86 h)
  (om366 j)
  (om203 k)
  (om423 a)
  (om424 a)
  (om425 a)
  (by clear*-;omega)
  om784
  (by clear*-;omega)
  (by clear*-;omega)
private def bKI:=tree85 d (fun _=>Jy) (fun i=>[(uDf),(uD),(uAB),(uAr),(s 3 7 13),((fun t=>jU (t%268435456) (t >>> 28))),(uAI),(s 3 9 17),(s 3 9 13),(s 3 7 15),(s 5 10 6),(uB7),(uKB),(uQO)].getD i (uDf)) (uDf) 6 1 4
lemma uCjo{b g c s i e z j f t h x d p y r u w n:ℤ}(A:bZAt p b)(B:bZAE p b e)(r2:0<=1+y+(-2)*b+(-1)*p)(r3:bZAz r c)(r4:(0<=r+(-1)*y\/0<=r+(-2)*c))(r5:bZPi c d e b f)(r6:0<=(-2)*c+(-2)*d+e+2*b+2*f)(r7:bZBf u f)(r8:bZE0 u f)(r9:0<=s+(-2)*b+2*e+j+(-32)*i+(-2)*t)(D:bZJC w g)(J:bZEI w d g)(K:bZOl c d e b h)(L:0<=2*c+(-2)*d+e+(-2)*b+2*h)(M:bZBf n h)(N:0<=n)(S:bZE0 n h)(U:bZAf d x)(V:0<=g)(aa:0<=c)(ab:0<=2*c+(-1)*b)(ac:bZKs j c d e b)(ad:bZF5 j c d e b)(ae:bZJx e r b c g)(af:bZKk c d b j u g)(ag:bZOp s j i)(ah:0<=(-1)*s+2*b+(-2)*e+(-1)*j+32*i+2*t)(ai:bZAy z c w)(aj:bZGX s e c d j i g b z x)(ak:bZPF d g)(al:bZOp e j i)(am:bZN5 e j i)(an:0<=-1+b)(ao:bZa c)(ap:(0<=-8+(-1)*b+d+(-1)*f+(-16)*g\/0<=7+b+(-1)*d+f+16*g))(aq:bZBP h f)(ar:(0<=(-1)*c+2*d+(-1)*e+b+(-1)*f+(-1)*h\/0<=-1+c+(-2)*d+e+(-1)*b+f+h))(au:bZKh c b f h)(av:(0<=5+(-1)*d+b+f+16*g\/0<=-6+d+(-1)*b+(-1)*f+(-16)*g))(aw:(0<=1+(-1)*n+(-2)*i+3*g\/0<=-2+n+2*i+(-3)*g))(ax:(0<=-1+(-2)*c+(-2)*d+e+2*b+2*f\/0<=2*c+2*d+(-1)*e+(-2)*b+(-2)*f))(ay:(0<=2*d+(-1)*e+(-1)*h+(-1)*f\/0<=-1+(-2)*d+e+h+f))(az:bZAN p)(aA:(0<=(-2)*b+(-1)*t+c+d+(-1)*f\/0<=-1+2*b+t+(-1)*c+(-1)*d+f))(aB:(0<=1+b+(-1)*c+(-1)*h\/0<=-2+(-1)*b+c+h))(aC:(0<=9+d+(-8)*i+2*c+(-1)*e+28*g+b\/0<=-10+(-1)*d+8*i+(-2)*c+e+(-28)*g+(-1)*b))(aD:bZJB g i)
 : False:=by
 exact Gap74.uci (jYH b g c s i e z j f t h x d p y r u w n)
  (efv (l (q (a jVk (v 0)))) (l (o (q (a jVL jVj)) (q (a jVL jVE)))) (l (q (a (a jVL8 jVAN) jVk))) (l (q (a jVo jV7))) (l jV1p) (l (q (a jV1q jVAJ))) (l (q (a jV1r jVAE))) (l (q (a jVc jVA))) (l jV1s) jVfy (l jV1t) (l jV1u) (l (q jVnj)) (l (q jVnk)) (l jVnl) jVBo (l jV1v) jVP7 jVBr jVCD jVfw (l jVnm) (l jVnn) (l (q jVno)) (l jV1x) jVXv jVf1 (l (q (a jVN6 jVAo))) (l (q (a (a (a (a (a (a (a jVfu jVAP) jVAh) jVFh) jVFi) jVAN) jVQ) jVDm))) jVf8 jVKg jVLX jVFj jVIL (l (o (q (a (a (a (a jVBc jVj) jVI) jVA) jVC1)) (q (a (a (a (a (k 7) (v 0)) jVN) (v 8)) jVDG)))) (l jV1y) (l (o (q (a (a (a (a (a jVH jVAL) jVE) (v 0)) jVA) jVD)) (q (a (a (a (a (a jVHN jVAP) (v 5)) jVj) (v 8)) jVB)))) (l (o (q (a (a (a (v 2) jVj) jVA) jVB)) (q (a (a (a jVE9 (v 0)) (v 8)) jVD)))) (l (o (q (a (a (a (a (k 5) jVN) (v 0)) (v 8)) jVDG)) (q (a (a (a (a jVBm jVI) jVj) jVA) jVC1)))) (l (o (q (a (a jVFu jVAl) jVBF)) (q (a (a jVQx jVAu) jVDP)))) (l (o (q (a jV1z jVAE)) (q jVnp))) (l (o (q (a (a (a jVAL jVE) jVD) jVA)) (q (a (a (a jVVM (v 5)) jVB) (v 8))))) jVG5 (l (o (q (a (a (a (a jVAN jVC) (v 2)) jVI) jVA)) (q (a (a (a (a (a jV2 jVAI) (v 9)) jVH) jVN) (v 8))))) (l (o (q (a (a jVf7 jVH) jVD)) (q (a (a jVf6 (v 2)) jVB)))) (l (o (q (a (a (a (a (a (a (k 9) jVI) jVLY) jV7) jVE) (m 28 (v 1))) (v 0))) (q (a (a (a (a (a (a jVDK jVN) jVHk) jV8) (v 5)) (m (-28) (v 1))) jVj)))) jVMk)
  (bKI 0xb022000d140d227e4b53048120810a0d0757c211709fcc3dc87800a3f0a4babc16de5fff8800a386292ab680c234160d2f208a7a0404280820420867891aa08d592a18102101b7ed5ca002b1842111c3503ebc749e642c6a49a7a1a218308506036bcc89532750a4203b58030fa83c244a4181022854144a994a9a00dcfb4815021c6548d440282af1c4629140a41d8f620189811786849cd8102f0ec4d47f4c4395f370cbbfdf1805a0e2241a122f34aa30214026991090a00205d062f9d72eb20024d0d322fccb74d14830c8c8048beb58608084ce908110804638121148283600e47039099fc3b0735fd6b6f370cbbfd6de460168388906848be09248d00e40a6e203a5a030f43edc8f22b800088ff1e25ef02f2c8af092120d09d7aeb1206081140656254469e82e9e05589498083f00aacc4c041f8040283041212021040b880ada00c3cc60a8050e35)
  (_6 (_2 A B) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 D) (_q J K L) (_q M N S) (_q U V aa) (_q ab ac ad) (_q ae af ag) (_q ah ai aj) (_q ak al am) (_q an ao ap) (_q aq ar au) (_q av aw ax) (_q ay az aA) (_q aB aC aD)) (by decide +kernel)
lemma uDeV{zA zB zD zg zK zL zM zP zR:ℤ}(m:(zA>=0))(c:(zB>=0))(i:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZJp zM zD zg)(v:cH44 zM zD zg)(l:bZJR zD zA)(b:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(n:bZIq zK zM)(d:bZCl zM zA zD zB)(e:bZDo zD zg zA zR zM zB)(f:bZEQ zK zR zL)(o:bZA4 zM zR zL zD zg zA)(g:cH37 zK zA zM zR zL)(h:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEg zP zg zR zD zM zA)(r:cH23 zR zL zB)(j:cH15 zK zM zD zg zR zL zB zA zP)(k:(zg>((16*zB)+8)))(a:cH48 zM zR zL zA)
 : False:=by
 let z:ℤ:=(min (zA) (zM));let aa:ℤ:=(max (0) (-1+2*zA+z));let ad:ℤ:=(min (aa) (2*zD));let x:ℤ:=((1+2*zD+2*zg-zM-2*zA)/2);let ae:ℤ:=(max (x) (0));let ab:ℤ:=((zK-2*zA+2*zM+zR-32*zL)/2);let af:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let ag:ℤ:=(max (y) (0));let ac:ℤ:=((zg)/2)
 exact @uCjo zA zB zD zK zL zM zP zR x ab y ac zg z aa ad ae af ag
  om123
  om113
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om505
  om506
  om507
  om508
  om511
  om218
  om96
  om428
  om514
  (by clear*-;omega)
  om785
  om624
  om0
  c
  i
  (om623 l)
  (om422 b)
  (om295 b)
  (by clear*-d;omega)
  (om509 e)
  (om513 f)
  (om783 g)
  (om86 h)
  (om366 j)
  (om203 k)
  (om426 a)
  (om512 a)
  (om427 a)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uBkO{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=0))(p:(zg>0))(q:(((2*zM)+0)>0))(s:bZJp zM zD zg)(t:cH44 zM zD zg)(u:bZJR zD zA)(v:bZHd zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(e:bZCl zM zA zD zB)(f:bZDo zD zg zA zR zM zB)(g:bZEQ zK zR zL)(h:bZA4 zM zR zL zD zg zA)(i:cH37 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZEg zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH15 zK zM zD zg zR zL zB zA zP)
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDeN b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDeO b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDeP b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDeQ b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDeR b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDeS b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDeT b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDeU b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDeV b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}}
lemma uCjp{f h g a c d e:ℤ}(i:bZIf d g e c f)(j:bZHD a h)(k:bZKK c d a g e f)(m:bZKp c d a g e f)(n:bZMn e h)(o:bZGi c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 (b 1 jVnq jV11) (axB 3 (l jV12) jVfp jVQA))
  Jj
  (_4 i (_2 j k) m (_2 n o)) (by decide +kernel)
lemma uDeW{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(w:bZJS zD zA)(d:bZHe zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZGy zK zM)(i:bZCm zM zA zD zB)(j:bZDp zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA5 zM zR zL zD zg zA)(l:cH38 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEh zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH16 zK zM zD zg zR zL zB zA zP)(b:(zg<((16*zB)+8)))(c:cH47 zM zR zL)
 : False:=by
 exact @uCjp zA zB zD zL zM zR zg
  (om297 d)
  (om159 e)
  (om786 a)
  (om787 a)
  (om180 b)
  (om298 c)
lemma uCjq{c h f p r g t m i u e j n:ℤ}(w:bZOR f e g c i)(x:0<=2+(-2)*f+(-2)*e+g+2*c+2*i)(S:bZBf j i)(r3:bZE0 j i)(r4:bZAt n e)(r5:bZEI n e h)(r6:bZAf e u)(r7:0<=c)(r8:0<=-1+(-1)*g+2*f+2*e)(r9:bZHD f c)(y:bZN6 m f e g c)(z:bZIf m f e g c)(A:bZPo p g)(B:0<=17+(-1)*f+(-1)*e+2*c+m+j+32*h)(D:bZAy t f n)(J:bZH8 p g f e m r h c t u)(K:bZMn e h)(L:bZMo g m r)(M:0<=(-1)*c)(N:bZa f)(U:(0<=-14+2*f+e+(-2)*g+(-1)*c+i+(-1)*j+n+(-1)*m+p+(-16)*h\/0<=13+(-2)*f+(-1)*e+2*g+c+(-1)*i+j+(-1)*n+m+(-1)*p+16*h))(V:(0<=-10+f+e+(-1)*c+(-1)*j+(-16)*h\/0<=9+(-1)*f+(-1)*e+c+j+16*h))(aa:(0<=-2+c+i\/0<=1+(-1)*c+(-1)*i))(ab:bZJB h r)
 : False:=by
 exact Gap74.uci (jYm c h f p r g t m i u e j n)
  (b 12 (b 6 (b 3 jV13 jV1W) (axE 6 jVJu jVA9 (l jV14) jVQB jVf9 jVXx)) (axK 12 jVIU (l jV15) jVN7 (l jVnt) (l jVnZ) jVGR jVE4 jVIL (l (o (q (a (a (a (a (a (a (a (a (a (a jVFm jV7) jVB) jVAv) jVj) (v 8)) jVJ) jVI) jVF) (v 3)) jVC1)) (q (a (a (a (a (a (a (a (a (a (a (k 13) jV8) jVD) jVA8) (v 0)) jVA) jVG) jVN) (v 7)) jVP) jVDG)))) (l (o (q (a (a (a (a (a jVDK (v 2)) jVB) jVj) jVJ) jVC1)) (q (a (a (a (a (a (k 9) jVH) jVD) (v 0)) jVG) jVDG)))) (l (o (q (a jVXy (v 8))) (q (a jVOl jVA)))) jVMk))
  (d 5 (d 19 (uAE 0x29457) (d 20 (uOp 0x2e91830ca042e4655154) (d 21 (s 3 5 8 0xc3908aa909) (d 3 (d 22 (s 2 5 13 0x1c7b1042c0ec425d4) (d 23 (s 2 7 8 0x80203870a2c38b) Jz)) (d 23 (s 3 8 7 0x810a080b091713) Jz))))) (uDE 0x6a14))
  (_6 w (_2 x S) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 y z) A (_2 B D) J (_2 K L) M (_2 N U) V (_2 aa ab)) (by decide +kernel)
lemma uDeX{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(k:(zB>=0))(s:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(i:bZJq zM zD zg)(v:cH45 zM zD zg)(j:bZJS zD zA)(b:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(l:bZCm zM zA zD zB)(e:bZDp zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA5 zM zR zL zD zg zA)(o:cH38 zK zA zM zR zL)(f:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEh zP zg zR zD zM zA)(r:cH23 zR zL zB)(g:cH16 zK zM zD zg zR zL zB zA zP)(h:(zg<((16*zB)+8)))(a:bZJm zM zR zL zA)
 : False:=by
 let x:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCjq zA zB zD zK zL zM zP zR x y zg z aa
  om429
  om515
  om788
  om516
  om226
  om96
  om0
  c
  (om789 i)
  (om367 j)
  (om430 b)
  (om297 b)
  (om204 d)
  (om517 e)
  (om86 f)
  (om368 g)
  (om180 h)
  (om431 a)
  (om432 a)
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uCjr{c h f t i e u r p g j b w n x:ℤ}(y:bZOR f b e c p)(z:0<=2+(-2)*f+(-2)*b+e+2*c+2*p)(V:0<=w)(r3:bZE0 w p)(r4:bZAt n b)(r5:bZEI n b h)(r6:bZOl f b e c g)(r7:0<=2*f+(-2)*b+e+(-2)*c+2*g)(r8:0<=x)(r9:bZE0 x g)(A:bZDj b j)(B:bZAf b j)(D:bZHD f c)(J:bZN6 r f b e c)(K:bZIf r f b e c)(L:bZPo t e)(M:0<=17+(-1)*f+(-1)*b+2*c+r+w+32*h)(N:bZAy u f n)(S:(0<=-8+b+(-16)*h\/0<=(-1)*u+f+2*n))(U:bZGJ u b r x)(aa:bZH8 t e f b r i h c u j)(ab:bZMn b h)(ac:bZMo e r i)(ad:bZKE e r i)(ae:0<=-1+c)(af:bZJr n b g)(ag:(0<=-1+(-1)*b+c+p+g+n\/0<=b+(-1)*c+(-1)*p+(-1)*g+(-1)*n))(ah:bZOd j h)(ai:(0<=-2+2*f+(-2)*c+(-1)*p+g\/0<=1+(-2)*f+2*c+p+(-1)*g))(aj:(0<=-1+e+(-1)*x+(-1)*j+(-16)*i+g\/0<=(-1)*e+x+j+16*i+(-1)*g))(ak:bZDZ f c)(al:(0<=(-1)*b+e+(-1)*c+g+(-1)*n\/0<=-1+b+(-1)*e+c+(-1)*g+n))(am:(0<=1+(-1)*f+(-1)*b+e+c+p+(-1)*u+n\/0<=-2+f+b+(-1)*e+(-1)*c+(-1)*p+u+(-1)*n))(an:(0<=(-1)*b+(-1)*e+2*c+p+8*h+t+j\/0<=-1+b+e+(-2)*c+(-1)*p+(-8)*h+(-1)*t+(-1)*j))(ao:(0<=-9+b+j+2*f+t+(-8)*h+(-32)*i\/0<=8+(-1)*b+(-1)*j+(-2)*f+(-1)*t+8*h+32*i))(ap:(0<=-1+2*b+e+c+(-1)*g+r+(-32)*i\/0<=(-2)*b+(-1)*e+(-1)*c+g+(-1)*r+32*i))(aq:(0<=-1+(-1)*b+(-1)*e+2*c+2*i+5*h+t+j\/0<=b+e+(-2)*c+(-2)*i+(-5)*h+(-1)*t+(-1)*j))(ar:(0<=-3+(-1)*w+(-1)*b+f+e+(-1)*c+g+(-4)*h+(-8)*i\/0<=2+w+b+(-1)*f+(-1)*e+c+(-1)*g+4*h+8*i))(au:bZMy i h)
 : False:=by
 exact Gap74.uci (jYp c h f t i e u r p g j b w n x)
  (efn (l (q (a jV16 jVAJ))) (l (q (a (a (a (a jVXn jVAD) (v 5)) jVAI) jVAE))) jVEl jVMl jVXz jVN8 (l (q (a jV17 jVAF))) (l (q (a jV18 jV6))) jVCJ (l jVgB) jVf0 jVIS jVQB (l jVnu) (l jVnv) jVIU (l jV19) jVIT (l jV2A) jVgC (l (q (a jV2B jVD6))) jVS9 jVGR jVHI jVFj (l (o (q (a (a jVEt jVJ) (v 9))) (q (a (a jVk jVG) jVC)))) (l (o (q (a (a (a (a jVDn (v 0)) (v 8)) (v 9)) jVL)) (q (a (a (a (a jVG jVj) jVA) jVC) jVk)))) (l (o jVnw jVnx)) (l (o (q (a (a (a jVgD jVAN) jVA) (v 9))) (q (a (a (a jVKi jVAI) (v 8)) jVC)))) (l (o (q (a (a (a (a jVEJ jVq) jVD) jVKf) (v 9))) (q (a (a (a (a jVE jVK) jVB) jVKY) jVC)))) (l (o (q (a jVH (v 0))) (q (a jVHN jVj)))) (l (o (q (a (a (a (a jVJ (v 5)) jVj) (v 9)) jVk)) (q (a (a (a (a jVHO jVE) (v 0)) jVC) jVL)))) (l (o (q (a (a (a (a jVny (v 0)) (v 8)) jVQ) jVL)) (q (a (a (a (a jVnz jVj) jVA) (v 6)) jVk)))) (l (o (q (a (a (a (a (a (a jVJ jVE) jVAI) (v 8)) jVEp) (v 3)) jVB)) (q (a (a (a (a (a (a jVHO (v 5)) jVAN) jVA) jVHm) jVP) jVD)))) (l (o (q (a (a (a (a (a (a jVCS jVG) jVB) jV7) (v 3)) jVHm) jVF1)) (q (a (a (a (a (a (a (k 8) jVJ) jVD) jV8) jVP) jVEp) jVGw)))) (l (o (q (a (a (a (a (a (a jV2 jVAH) (v 5)) (v 0)) jVC) (v 7)) jVF1)) (q (a (a (a (a (a jVAD jVE) jVj) (v 9)) jVF) jVGw)))) (l (o (q (a (a (a (a (a (a jVDn jVE) jVAI) jVAu) (m 5 (v 1))) (v 3)) jVB)) (q (a (a (a (a (a (a jVG (v 5)) jVAN) jVAl) (m (-5) (v 1))) jVP) jVD)))) (l (o (q (a (a (a (a (a (a (a (a jVAa jVN) jVJ) (v 2)) (v 5)) jVj) (v 9)) jVCO) jVLY)) (q (a (a (a (a (a (a (a (a (k 2) jVI) jVG) jVH) jVE) (v 0)) jVC) jVBY) jVHk)))) (l jVX0))
  (d 25 (s 3 8 12 0xa01930501211401188245184) (d 5 (d 26 (s 3 9 13 0x110700c4c0a0110850022220602888) (d 9 (d 27 (uAE 0x2569a) (d 28 (uD 0x155221) (d 18 (uO 0x8b2) (d 29 (s 2 5 11 0x40ae5b1e651dc5) (s 3 7 13 0x71a0470d11425044e225189))))) (d 18 (uO 0x8b2) (d 27 (uAE 0x2569a) (d 29 (s 2 6 11 0x2269361b29224568d) (d 28 (uD 0x155221) (d 30 (s 3 8 13 0xc071522951082822206c993a44) (d 31 (s 3 5 7 0x59885b14e) (d 32 (s 4 6 7 0x27511494610) (d 3 (d 33 (uKC 0x8811612220315841603170) (d 34 (uDa 0x70b042090244282122550d3) (d 35 (s 4 9 12 0xa01a580813808842e0411cd4245) (d 36 (s 4 9 8 0x808c1b447253c1e210) J0)))) (d 35 (uDc 0xea308140222030805243714133) (d 33 (d 37 (uKC 0x814c223031112432616172) (uDc 0x41414049811010411144144053)) (d 34 (s 4 6 10 0x820928411594813) (d 36 (d 37 (s 4 8 9 0x822249152314214182) (d 38 (s 4 7 8 0x80c4d114e589b3) (jU 7442829 0x3bde99f95fe60251177d248fc673))) J0)))))))))))))) (uDE 0x7e14)))
  (_6 (_2 y z) (_2 V r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 A) (_q B D J) (_2 K L) (_q M N S) (_2 U aa) (_q ab ac ad) (_2 ae af) (_q ag ah ai) (_2 aj ak) (_q al am an) (_2 ao ap) (_q aq ar au)) (by decide +kernel)
lemma uDeY{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(l:(zB>=0))(r:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(j:bZJS zD zA)(b:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(c:bZGy zK zM)(m:bZCm zM zA zD zB)(d:bZDp zD zg zA zR zM zB)(n:bZEQ zK zR zL)(o:bZA5 zM zR zL zD zg zA)(p:cH38 zK zA zM zR zL)(e:bZCc zP zD zg zB)(f:bZAm zg zB zP zD)(g:bZEh zP zg zR zD zM zA)(q:cH23 zR zL zB)(h:cH16 zK zM zD zg zR zL zB zA zP)(i:(zg<((16*zB)+8)))(a:cH46 zM zR zL zA)
 : False:=by
 let x:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (x) (0));let ab:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let ac:ℤ:=(max (y) (0));let z:ℤ:=((zg)/2)
 exact @uCjr zA zB zD zK zL zM zP zR x y z zg aa ab ac
  om429
  om515
  (by clear*-;omega)
  om516
  om226
  om96
  om428
  om514
  om785
  om624
  om2
  om0
  (om367 j)
  (om430 b)
  (om297 b)
  (om204 c)
  (om517 d)
  (om86 e)
  (om625 f)
  (om790 g)
  (om368 h)
  (om180 i)
  (om433 a)
  (om518 a)
  (om434 a)
  (by clear*-;omega)
  (by clear*-;omega)
  om622
  (by clear*-;omega)
  (by clear*-;omega)
  om384
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om519
lemma uCjs{f h g a c d e:ℤ}(i:bZIf d g e c f)(j:bZHD a h)(k:bZKK c d a g e f)(m:bZKp c d a g e f)(n:bZJC e h)(o:bZGi c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 (b 1 jVnq jV11) (axB 3 (l jV12) jVXp jVQA))
  Jj
  (_4 i (_2 j k) m (_2 n o)) (by decide +kernel)
lemma uDeZ{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(w:bZJS zD zA)(d:bZHe zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZGy zK zM)(i:bZCm zM zA zD zB)(j:bZDp zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA5 zM zR zL zD zg zA)(l:cH38 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEh zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH16 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(c:cH47 zM zR zL)
 : False:=by
 exact @uCjs zA zB zD zL zM zR zg
  (om297 d)
  (om159 e)
  (om786 a)
  (om787 a)
  (om169 b)
  (om298 c)
lemma uCjt{g h e r i f t j k n c m p:ℤ}(u:bZOR e c f g k)(w:0<=2+(-2)*e+(-2)*c+f+2*g+2*k)(N:bZBf m k)(r3:bZE0 m k)(r4:bZEI p c h)(r5:bZAf c n)(r6:0<=g)(r7:bZHD e g)(r8:bZN6 j e c f g)(r9:bZIf j e c f g)(x:bZPo r f)(y:0<=17+(-1)*e+(-1)*c+2*g+j+m+32*h)(z:bZAy t e p)(A:bZH8 r f e c j i h g t n)(B:bZPd c h)(D:bZJC c h)(J:bZMo f j i)(K:bZKE f j i)(L:0<=(-1)*g)(M:bZa e)(S:bZL8 n h)(U:(0<=6+e+c+(-1)*f+(-1)*k+16*h\/0<=-7+(-1)*e+(-1)*c+f+k+(-16)*h))(V:(0<=-2+2*e+c+f+(-2)*g+(-1)*m+(-32)*i\/0<=1+(-2)*e+(-1)*c+(-1)*f+2*g+m+32*i))(aa:bZMy i h)
 : False:=by
 exact Gap74.uci (jYm g h e r i f t j k n c m p)
  (b 12 (b 6 (b 3 jV13 (axB 3 jVS1 jVXm jVJu)) (axE 6 jVA9 jVQB jVf9 jVXx jVIU (l jV15))) (axK 12 jVN7 (l jVnt) (l jVfx) jVne jVGR jVHI jVE4 jVIL (l (o jVnc jVnb)) (l jV2C) (l (o (q (a (a (a (a (a jVgD jVB) (v 5)) jVAN) jVJ) jVF1)) (q (a (a (a (a (a jVKi jVD) jVE) jVAI) jVG) jVGw)))) (l jVX0)))
  (d 19 (uAE 0x2b416) (d 4 (d 20 (uAE 0x25615) (d 21 (s 3 7 12 0xa081c3932604094030929) (d 22 (uOp 0x2d4a270411c44d349409) (d 3 (d 23 (s 2 9 13 0x1c03084d107102014208214820c430) (jU 7408013 0x27c8982f2160078d3a254)) (d 23 (s 3 9 8 0x820642819168a02009) (jU 5280137 0x1f4600ab9302)))))) (d 23 (d 3 (jU 8554893 0x15fdc931902172613d72244972ac) (jU 7408012 0xdf94626c6002ec27744177)) (uK2 0x9f787aa0f001ce12853))))
  (_6 u (_2 w N) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 x y) z (_2 A B) D (_2 J K) L (_2 M S) U (_2 V aa)) (by decide +kernel)
lemma uDea{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(j:(zB>=0))(r:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(i:bZJS zD zA)(c:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(k:bZCm zM zA zD zB)(f:bZDp zD zg zA zR zM zB)(l:bZEQ zK zR zL)(m:bZA5 zM zR zL zD zg zA)(n:cH38 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEh zP zg zR zD zM zA)(q:cH23 zR zL zB)(h:cH16 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:bZJm zM zR zL zA)
 : False:=by
 let x:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCjt zA zB zD zK zL zM zP zR x y zg z aa
  om429
  om515
  om788
  om516
  om96
  om0
  d
  (om367 i)
  (om430 c)
  (om297 c)
  (om204 e)
  (om517 f)
  (om86 g)
  (om368 h)
  (om217 b)
  (om169 b)
  (om431 a)
  (om520 a)
  (om432 a)
  om18
  om435
  (by clear*-;omega)
  (by clear*-;omega)
  om519
lemma uCju{e h f p i c r g s k m b n j:ℤ}(t:bZOR f b c e s)(u:bZE0 n s)(M:bZOl f b c e k)(U:0<=2*f+(-2)*b+c+(-2)*e+2*k)(V:bZBf j k)(r5:0<=j)(r6:bZE0 j k)(r7:bZAf b m)(r8:0<=-1+(-1)*c+2*f+2*b)(r9:bZHD f e)(w:bZN6 g f b c e)(x:bZIf g f b c e)(y:bZPo p c)(z:0<=17+(-1)*f+(-1)*b+2*e+g+n+32*h)(A:bZGJ r b g j)(B:bZH8 p c f b g i h e r m)(D:bZPd b h)(J:bZJC b h)(K:bZMo c g i)(L:bZKE c g i)(N:0<=-1+e)(S:(0<=2+(-1)*f+(-1)*b+c+e+g+(-2)*i+3*h\/0<=-3+f+b+(-1)*c+(-1)*e+(-1)*g+2*i+(-3)*h))
 : False:=by
 exact Gap74.uci (jYn e h f p i c r g s k m b n j)
  (efW (l (q (a jV16 jVAJ))) jVMl (l (q (a jV17 jVAF))) (l (q (a jV18 jV6))) (l jVn0) jVCA (l (o (q (a jVk (v 9))) jVJx)) jVIS (l (q (a (a jVFc jV7) jVAH))) jVQB (l jVnu) (l jVnv) jVIU (l jV19) (l (q (a (a (a (v 6) jVJ) (v 7)) jVL))) (l (q (a jV2B jVD6))) (l jVS5) jVXr jVGR jVHI jVFj (l (o (q (a (a (a (a (a (a jVTc jVJ) (v 5)) (v 0)) (v 7)) jVAl) jVBF)) (q (a (a (a (a (a (a jVTd jVG) jVE) jVj) jVF) jVAu) jVDP)))))
  (d 6 (d 21 (jU 8454412 0x37e08450acc643e6cd12a0f36a) (jU 8519948 0x9fde09e8812e646c030233d42)) (d 21 (jU 8521996 0x33e825486000ccc4f104ac4687) (d 1 (jU 7506317 0x37da1d448c8108931ccaa4226220) (jU 7377291 0x4fc1e4800880ebfd04c45))))
  (_6 t u M (_2 U V) r5 (_2 r6 r7) r8 (_2 r9 w) x y z (_2 A B) D (_2 J K) L (_2 N S)) (by decide +kernel)
lemma uDeb{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(k:(zB>=0))(s:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(h:bZJq zM zD zg)(v:cH45 zM zD zg)(i:bZJS zD zA)(c:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(l:bZCm zM zA zD zB)(e:bZDp zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA5 zM zR zL zD zg zA)(o:cH38 zK zA zM zR zL)(p:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(f:bZEh zP zg zR zD zM zA)(r:cH23 zR zL zB)(g:cH16 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:cH46 zM zR zL zA)
 : False:=by
 let x:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (x) (0));let y:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let ab:ℤ:=(max (y) (0));let z:ℤ:=((zg)/2)
 exact @uCju zA zB zD zK zL zM zP zR x y z zg aa ab
  om429
  om516
  om428
  om514
  (by clear*-;omega)
  om785
  om624
  om0
  (om789 h)
  (om367 i)
  (om430 c)
  (om297 c)
  (om204 d)
  (om517 e)
  (om790 f)
  (om368 g)
  (om217 b)
  (om169 b)
  (om433 a)
  (om518 a)
  (om434 a)
  (by clear*-;omega)
lemma uCjv{f i e m h c n g p r b j:ℤ}(s:bZOl e b c f p)(t:bZE0 j p)(B:bZAf b r)(D:0<=f)(J:0<=i)(K:0<=-1+(-1)*c+2*e+2*b)(L:0<=1+3*c+(-2)*e+(-2)*b)(M:bZHD e f)(N:bZIf g e b c f)(S:bZPo m c)(u:bZKK c g h e b f)(w:bZKp c g h e b f)(x:bZGJ n b g j)(y:bZH8 m c e b g h i f n r)(z:bZPF b i)(A:bZGi c g h)
 : False:=by
 exact Gap74.uci (ebM f i e m h c n g p r b j)
  (efQ (l (q (a (a (a (a jVKi jVAG) jVE) jVAI) jVAJ))) jVS1 jVJu jVA9 jVBr (l jV14) (l (q (a (a (a (k 1) jVFw) jV8) jVAA))) jVQB jVXx jVIU (l (o (q (a (a jV2D jVD) jVAI)) (o jVS8 jVS8))) (l (o jVP6 (o jVP6 (q (a (a (a jVKi jVD) jVAI) (v 7)))))) (l (q (a (a (a (v 6) jVD) (v 7)) jVG))) (l jVnt) jVf5 jVn1)
  (d 10 (d 1 (jU 8487053 0x1085a7026e82fee3080) (jU 7405708 0x63025217ec41)) (d 10 (d 11 (d 15 J1 J2) (d 15 J1 J3)) (d 15 J1 (d 11 J2 J3))))
  (_6 s t B D J K L M N S u w x y z A) (by decide +kernel)
lemma uDec{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(t:(zD>=0))(u:(zg>0))(v:(((2*zM)+1)>0))(i:bZJq zM zD zg)(j:cH45 zM zD zg)(k:bZJS zD zA)(l:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(m:bZCm zM zA zD zB)(n:bZDp zD zg zA zR zM zB)(o:bZEQ zK zR zL)(a:bZA5 zM zR zL zD zg zA)(p:cH38 zK zA zM zR zL)(q:bZCc zP zD zg zB)(r:bZAm zg zB zP zD)(e:bZEh zP zg zR zD zM zA)(s:cH23 zR zL zB)(f:cH16 zK zM zD zg zR zL zB zA zP)(g:(zg>((16*zB)+8)))(h:cH47 zM zR zL)
 : False:=by
 let x:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let z:ℤ:=(max (x) (0));let y:ℤ:=((zg)/2)
 exact @uCjv zA zB zD zK zL zM zP zR x y zg z
  om428
  om624
  om0
  b
  c
  (om789 i)
  (by clear*-j;omega)
  (om367 k)
  (om297 l)
  (om204 d)
  (om786 a)
  (om787 a)
  (om790 e)
  (om368 f)
  (om203 g)
  (om298 h)
private def bKJ:=tree85 d (fun i=>[J4,J5,J6,J7,J8].getD i J4) (fun i=>[(uDE),(s 4 6 5),(s 4 6 6),(s 4 8 10),(s 4 9 8),(uD),((fun t=>jU (t%268435456) (t >>> 28))),(s 4 5 5),(uBH),(uAE),(s 4 15 11),(s 4 14 13)].getD i (uDE)) (uDE) 6 3 4
lemma uCjw{d f c j h e y i r p n s g t u w x:ℤ}(z:0<=1+(-1)*t+d)(A:(0<=-1+t+(-1)*d\/0<=-1+t+(-1)*e))(r2:bZCa u d t)(r3:(0<=(-1)*u\/0<=(-1)*u+2*d+t))(r4:bZAt w u)(r5:(0<=w+(-1)*u\/0<=w+(-2)*c))(r6:bZOR c g e d r)(r7:0<=2+(-2)*c+(-2)*g+e+2*d+2*r)(r8:0<=j+(-2)*d+2*e+i+(-32)*h+(-2)*p)(r9:bZJC x f)(B:bZEI x g f)(D:bZOl c g e d n)(J:0<=2*c+(-2)*g+e+(-2)*d+2*n)(K:bZDj g s)(L:bZAf g s)(M:0<=d)(N:0<=e)(S:bZHD c d)(U:bZN6 i c g e d)(V:bZIf i c g e d)(aa:bZPo j e)(ab:bZJx e w d c f)(ac:0<=(-1)*j+2*d+(-2)*e+(-1)*i+32*h+2*p)(ad:bZAy y c x)(ae:bZH8 j e c g i h f d y s)(af:bZPF g f)(ag:bZMo e i h)(ah:bZKE e i h)(ai:0<=(-1)*d)(aj:bZa s)(ak:bZa c)(al:(0<=1+(-1)*j+(-1)*e+(-1)*i+32*h+(-1)*c+(-1)*f\/0<=-2+j+e+i+(-32)*h+c+f))(am:(0<=(-1)*j+e+p+c+(-1)*g+n\/0<=-1+j+(-1)*e+(-1)*p+(-1)*c+g+(-1)*n))(an:bZMz g s f)(ao:(0<=-16+e+(-1)*c+(-32)*f\/0<=15+(-1)*e+c+32*f))(ap:(0<=7+(-1)*g+i+j+(-1)*h+17*f+(-1)*p\/0<=-8+g+(-1)*i+(-1)*j+h+(-17)*f+p))(aq:(0<=5+j+d+(-4)*e+(-1)*i+4*h+p+2*g+3*c+26*f\/0<=-6+(-1)*j+(-1)*d+4*e+i+(-4)*h+(-1)*p+(-2)*g+(-3)*c+(-26)*f))(ar:(0<=8+(-1)*c+(-1)*g+13*f+2*h\/0<=-9+c+g+(-13)*f+(-2)*h))(au:(0<=-5+(-1)*d+2*c+(-1)*e+j+n\/0<=4+d+(-2)*c+e+(-1)*j+(-1)*n))(av:(0<=-3+(-3)*c+e+d+(-1)*n+i+(-4)*h+(-10)*f\/0<=2+3*c+(-1)*e+(-1)*d+n+(-1)*i+4*h+10*f))(aw:(0<=1+(-2)*d+(-1)*r\/0<=-2+2*d+r))(ax:(0<=(-2)*c+2*d+r+(-1)*n\/0<=-1+2*c+(-2)*d+(-1)*r+n))(ay:(0<=1+(-2)*c+d+(-1)*n+(-3)*f+2*h\/0<=-2+2*c+(-1)*d+n+3*f+(-2)*h))
 : False:=by
 exact Gap74.uci (jYM d f c j h e y i r p n s g t u w x)
  (b 21 (b 10 (b 5 (efE (l (q (a jVDk (v 0)))) (l (o (q (a jVEt jVj)) (q (a jVEt jVE)))) (l jV2E) jV2F) (axD 5 (l jV1p) (l (q jVn2)) (l (q (a jV2G jVAE))) jVfy (l jVn3))) (axJ 10 (l jV2I) (l (q jVnj)) (l (q jVnk)) jVgE jVP7 jVA9 jVLv jVQB jVgF jVgG jVIU)) (b 32 (axJ 21 (l (q jVno)) jVf1 (l jVn4) (l (q (a jV2J jVDm))) jVf8 jVGR jVHI jVE4 jVES jVIL (l (o (q (a (a (a (a (a jVMe jVE) jVF) jVGw) jVH) jVe)) (q (a (a (a jV2K jVF1) (v 2)) (v 1)))))) (azJ 32 jV2L (o (q (a (a (a (k 4) jVN) jVG) jVEp)) (q (a (a (a jVBU jVI) jVJ) jVHm))) (o (q jV2M) (q jV2N)) (o (q (a (a (a (a (a (a (k 7) jVN) (v 7)) (v 3)) jVY) (m 17 (v 1))) jVC)) (q (a (a (a (a (a (a jVBc jVI) jVF) jVP) (v 4)) (m (-17) (v 1))) (v 9)))) (o (q (a (a (a (a (a (a (a (a (a (k 5) (v 3)) (v 0)) jVEA) jVF) jVBk) (v 9)) jVAL) jVC6) (m 26 (v 1)))) (q (a (a (a (a (a (a (a (a (a jVBm jVP) jVj) jVCg) (v 7)) jVBq) jVC) jVAP) jVDp) (m (-26) (v 1))))) (o (q (a (a (a (a (k 8) jVH) jVN) (m 13 (v 1))) jVAu)) (q (a (a (a (a jVCS (v 2)) jVI) jVPL) jVAl))) (o (q (a (a (a (a (a jVBU jVj) jV7) jVE) (v 3)) jVB)) (q (a (a (a (a (a (k 4) (v 0)) jV8) (v 5)) jVP) jVD))) (o (q (a (a (a (a (a (a (a jVAa jVDp) (v 5)) (v 0)) jVD) (v 7)) jVBq) jVgH)) (q (a (a (a (a (a (a (a (k 2) jVC6) jVE) jVj) jVB) jVF) jVBk) jVGK))) (o (q (a (a (k 1) jVAN) jVA)) (q (a (a jVAc jVAI) (v 8)))) (o (q (a (a (a jV8 jVAI) (v 8)) jVD)) (q (a (a (a jVL1 jVAN) jVA) jVB))) (o (q (a (a (a (a jVKi (v 0)) jVD) jVDP) jVAu)) (q (a (a (a (a jVgD jVj) jVB) jVBF) jVAl))))))
  (bKJ 0xa02814a23c852a32fe365a7ab5ba14276df044ca9dc85f70804088c7852ddd0efda2818577353610840efa6c4273f4932171cf13c051c907064ddf509132a23f3deb5c6703f6dc380cd6dd9483ca1f46000049090785ade37a05e8ae22f80b2031700c08b89c1e4d919e5a018006016df2b601137c6e445d3002e1884637c5590190221a274f829ae9276dd016784512ac9b6a8103ec51a49044092e2e254c032f2459849802078a0cf083d902044800b8e111cc21301dfbc811244a993a852a8fa817319ac1cc92c912e0a235140db788b895300cbdbe1212ce6447d1e89f80927f020f1d1f123d3f2d3df050fa4b62aca4822049724598498020785e864040e3b)
  (_6 (_2 z A) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 B D) (_q J K L) (_q M N S) (_q U V aa) (_2 ab ac) (_q ad ae af) (_q ag ah ai) (_q aj ak al) (_2 am an) (_q ao ap aq) (_q ar au av) (_q aw ax ay)) (by decide +kernel)
lemma uDed{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(l:(zB>=0))(s:(zD>=0))(t:(zg>0))(j:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(k:bZJS zD zA)(b:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(e:bZCm zM zA zD zB)(m:bZDp zD zg zA zR zM zB)(n:bZEQ zK zR zL)(o:bZA5 zM zR zL zD zg zA)(f:cH38 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEh zP zg zR zD zM zA)(r:cH23 zR zL zB)(h:cH16 zK zM zD zg zR zL zB zA zP)(i:(zg>((16*zB)+8)))(a:bZJm zM zR zL zA)
 : False:=by
 let x:ℤ:=(min (1+zA) (1+zM));let y:ℤ:=(max (0) (2*zA+x));let ad:ℤ:=(min (y) (2*zD));let z:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=((zK-2*zA+2*zM+zR-32*zL)/2);let ae:ℤ:=(min (zg) (8+16*zB));let ab:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let ac:ℤ:=((zg)/2)
 exact @uCjw zA zB zD zK zL zM zP zR z aa ab ac zg x y ad ae
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om429
  om515
  om511
  om218
  om96
  om428
  om514
  om2
  om0
  c
  (by clear*-j;omega)
  (om367 k)
  (om430 b)
  (om297 b)
  (om204 d)
  (by clear*-e;omega)
  (by clear*-f;omega)
  (om86 g)
  (om368 h)
  (om203 i)
  (om431 a)
  (om520 a)
  (om432 a)
  om74
  om18
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
private def bKK:=tree85 d (fun i=>[J9,JAA,JAB,JAC].getD i J9) (fun i=>[(s 2 8 14),(s 4 7 6),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 7 14),(s 3 8 14),(uAI),(uAr),(s 3 9 10),(s 3 7 15),(s 2 6 14),(s 4 10 8),(s 4 7 8),(s 3 7 16),(s 4 10 9),(s 3 9 17),(s 4 7 7),(uQO)].getD i (s 2 8 14)) (s 2 8 14) 6 2 5
lemma uCjx{c i f s j b y n g t h w e x p r u:ℤ}(z:0<=x)(A:(0<=p+(-1)*x\/0<=p+(-2)*f))(r2:bZOR f e b c g)(r3:0<=2+(-2)*f+(-2)*e+b+2*c+2*g)(r4:bZBf r g)(r5:0<=r)(r6:bZE0 r g)(r7:0<=s+(-2)*c+2*b+n+(-32)*j+(-2)*t)(r8:bZJC u i)(r9:bZEI u e i)(B:bZOl f e b c h)(D:0<=2*f+(-2)*e+b+(-2)*c+2*h)(J:bZAf e w)(K:bZHD f c)(L:bZN6 n f e b c)(M:bZIf n f e b c)(N:bZPo s b)(S:bZJx b p c f i)(U:0<=17+(-1)*f+(-1)*e+2*c+n+r+32*i)(V:0<=(-1)*s+2*c+(-2)*b+(-1)*n+32*j+2*t)(aa:bZAy y f u)(ab:bZH8 s b f e n j i c y w)(ac:bZPF e i)(ad:bZMo b n j)(ae:bZKE b n j)(af:0<=-1+c)(ag:bZV h)(ah:bZa g)(ai:bZBK f)(aj:bZAN c)(ak:bZCi r)(al:(0<=1+(-2)*f+(-2)*e+b+2*c+2*g\/0<=-2+2*f+2*e+(-1)*b+(-2)*c+(-2)*g))(am:(0<=-4+(-1)*h+g\/0<=3+h+(-1)*g))(an:(0<=(-1)*f+(-1)*e+b+g+(-1)*t\/0<=-1+f+e+(-1)*b+(-1)*g+t))(ao:(0<=-1+2*f+(-2)*e+b+(-2)*c+2*h\/0<=(-2)*f+2*e+(-1)*b+2*c+(-2)*h))(ap:bZGm g h)(aq:bZOq h g)(ar:(0<=-9+p+(-1)*e+b+(-1)*c+(-16)*i+h\/0<=8+(-1)*p+e+(-1)*b+c+16*i+(-1)*h))(au:bZJr f c h)(av:(0<=-2+2*e+(-2)*b+(-2)*g+(-1)*h+(-1)*i+22*j\/0<=1+(-2)*e+2*b+2*g+h+i+(-22)*j))(aw:bZPw i j)(ax:bZBK g)(ay:bZBP h g)(az:bZCi f)
 : False:=by
 exact Gap74.uci (jYM c i f s j b y n g t h w e x p r u)
  (efs jVCA (l (o (q (a jVK jVk)) (q (a jVK jV8)))) (l (q jVn2)) (l (q (a jV2G jVAE))) (l (q (a jVM jVA))) jVCY (l jV2O) jVfy (l jVn3) (l jV2I) (l (q jVnj)) (l (q jVnk)) jVP7 jVQB jVgF jVgG jVIU (l (q jVn5)) (l (q (a (a (a (a (a (a (k 17) jVH) jVN) jVAI) (v 7)) jVM) jVGy))) jVf1 (l jVn4) (l (q (a jV2J jVDm))) jVf8 jVGR jVHI jVFj jVFT jVHj (l jVcb) (l (o (q jVOl) (q jVXy))) (l jVeP) (l (o (q jVn6) (q (a (a (a (a jVgD jVAL) jVE) jVAN) jVAJ)))) (l (o (q (a (a jVBE jVD) (v 8))) (q (a (a (k 3) jVB) jVA)))) (l (o (q (a (a (a (a jVH jVN) (v 5)) (v 8)) jVC)) (q (a (a (a (a jVHN jVI) jVE) jVA) (v 9))))) (l (o (q (a (a (a (a jVL1 jVAP) (v 5)) jVAN) jVAG)) (q (a jV2P jVAA)))) (l (o (q (a jVA jVD)) (q (a jVCy jVB)))) (l jV2Q) (l (o (q (a (a (a (a (a (a jVCS jVK) jVN) (v 5)) jVj) jVC1) jVB)) (q (a (a (a (a (a (a (k 8) jVq) jVI) jVE) (v 0)) jVDG) jVD)))) (l (o (q (a (a jVHN jVj) jVB)) (q (a (a jVH (v 0)) jVD)))) (l (o (q (a (a (a (a (a (a jVAc jVAL) jVAv) jVAJ) jVD) jVe) (m 22 (v 4)))) (q (a (a (a (a (a (a (k 1) jVAP) jVA8) jVAE) jVB) (v 1)) (m (-22) (v 4)))))) jVni (l jVap) (l jV1y) jVPT)
  (d 26 (bKK 0x3094518680808d0a0591022915c8c078380f1461e02023428164408a4572301e0e03926ce1d6a624c904bb04c81293eb02a9ef210a46d06912408b9312901142a2b0368eafa0448d38dfa6e55165e613a7f64f1047f32f5a69c206483428172064d05129680a5da1014db05cfe64e37e1fcf62a4b33309cf93c411fccbd69a7081920d0a45e60900f88c08378d824b1c6962408b981291227c0c0fc84680912623028bce020895745848085c602490909d81c27102819a589022e604a40451360647e042f8045c8101441392334cf19b051918f07c5d611f310136452126c8d84e4f0bd82888c78402ea404082698240587dc4518680808d0a05910229151078380e229) (bKK 0x13a13a184a824e2cbcd78808dc846c94149414a46c8c984149078522e4fd7934878007e7016294e0b43892a0f810bf0c5a0163194291fc83089458342f4979e95575d61ac1f1903ae7f0c01464838211781067ad261ba031fc17fb3ed35f209611e58699e1a68830c8c78422f28609474138a50242814989445028945406450280277718fd79e97bdbe2948245f17925d344a5712925c7db09311900c45c8735f3c4f1d00174811908dbc1c62638201711940d8029154241487404c91110176f1fd791116fd09b1c130611a090645c950042fb63e748059ca149c7e720c2241a0e8bbcc592cb14089c5042221416191c380719e53e8883232a0964c948072fc8708d01224c460517d4297fad10f3165ccf9ab3086c58072120c0845d1c888a0a640a2fac4f9e19554904e3c2332834e0a3241a0f0bc3209112cc8145ee3f656a9068c19b007d3a73e2d3000018846402417bfb1ee51a6900b3a5275f18061118f0785d0acc488f78c77da814d008211e220f509f442717c28c463c3017d15184a817e1d2003cb05d20a2b8d830c9458382fa33096b8a2044480b0f744a809e2ffd5a023d0e37620bb43e4e783049070462e3ac8a22ad0f223878f0458b8b9960e2141c118b8b69a10506229848190b0190260a2bc1418884108ce1007211828ae49))
  (_6 (_2 z A) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 B) (_2 D J) (_q K L M) (_q N S U) (_q V aa ab) (_2 ac ad) (_q ae af ag) (_q ah ai aj) (_q ak al am) (_2 an ao) (_q ap aq ar) (_q au av aw) (_q ax ay az)) (by decide +kernel)
lemma uDee{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(l:(zB>=0))(r:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZJq zM zD zg)(v:cH45 zM zD zg)(j:bZJS zD zA)(b:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(c:bZGy zK zM)(d:bZCm zM zA zD zB)(e:bZDp zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA5 zM zR zL zD zg zA)(f:cH38 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEh zP zg zR zD zM zA)(q:cH23 zR zL zB)(h:cH16 zK zM zD zg zR zL zB zA zP)(i:(zg>((16*zB)+8)))(a:cH46 zM zR zL zA)
 : False:=by
 let ac:ℤ:=(min (1+zA) (1+zM));let y:ℤ:=(max (0) (2*zA+ac));let ad:ℤ:=(min (y) (2*zD));let x:ℤ:=((-1+2*zD+2*zg-zM-2*zA)/2);let ae:ℤ:=(max (x) (0));let z:ℤ:=((zK-2*zA+2*zM+zR-32*zL)/2);let af:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((1-2*zD+2*zg-zM+2*zA)/2);let ab:ℤ:=((zg)/2)
 exact @uCjx zA zB zD zK zL zM zP zR x z aa ab zg y ad ae af
  (by clear*-;omega)
  (by clear*-;omega)
  om429
  om515
  om788
  (by clear*-;omega)
  om516
  om511
  om218
  om96
  om428
  om514
  om0
  (om367 j)
  (om430 b)
  (om297 b)
  (om204 c)
  (by clear*-d;omega)
  (om517 e)
  (by clear*-f;omega)
  (om86 g)
  (om368 h)
  (om203 i)
  (om433 a)
  (om518 a)
  (om434 a)
  (by clear*-;omega)
  (by clear*-;omega)
  om119
  om98
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om784
  (by clear*-;omega)
  (by clear*-;omega)
  om134
lemma uBkP{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=0))(p:(zg>0))(q:(((2*zM)+1)>0))(s:bZJq zM zD zg)(t:cH45 zM zD zg)(u:bZJS zD zA)(v:bZHe zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(e:bZCm zM zA zD zB)(f:bZDp zD zg zA zR zM zB)(g:bZEQ zK zR zL)(h:bZA5 zM zR zL zD zg zA)(i:cH38 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZEh zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH16 zK zM zD zg zR zL zB zA zP)
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDeW b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDeX b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDeY b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDeZ b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDea b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDeb b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDec b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDed b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDee b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}}
lemma uCjy{f i a g c h e:ℤ}(j:0<=i)(k:0<=a)(m:0<=-1+e)(n:0<=3*c+(-2)*a+(-2)*e)(o:bZF5 h a e c f)(p:bZHD g i)(r:bZJs c h g a e f)(t:bZFo c h g a e f)(u:0<=(-1)*f)(v:bZGi c h g)
 : False:=by
 exact Gap74.uci (jYl f i a g c h e)
  (b 5 (b 2 jVn7 (axB 2 (l (q jVFH)) (l jV2R) jVfm)) (axD 5 jVSz (l jVn9) (l jVgI) jVE4 jVQA))
  (d 6 (d 7 (s 1 7 8 0xc185401c0c540) (d 7 (s 1 7 8 0xc185401c0c540) (s 1 7 8 0xc182401c0c540))) (d 6 (d 9 (s 3 4 2 0xae) (d 7 (s 3 4 2 0x9f) (d 7 (s 3 4 2 0x9f) (s 1 7 8 0x8185c01c0c540)))) (s 1 4 6 0x77624b)))
  (_8 j k m (_2 n o) p r t (_2 u v)) (by decide +kernel)
lemma uDef{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(b:(zB>=0))(c:(zD>=0))(f:(zg>0))(v:(((2*zM)+1)>0))(w:bZE6 zM zD zg)(g:cH30 zM zD zg)(x:bZGA zD zA)(h:bZEx zR zD zg zM zA)(i:((32*zL)>((16*zB)+8)))(k:bZGy zK zM)(l:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(o:cH31 zK zA zM zR zL)(p:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(r:bZB5 zP zg zR zD zM zA)(s:cH23 zR zL zB)(t:cH17 zK zM zD zg zR zL zB zA zP)(d:bZQP zA)(u:(zg<((16*zB)+8)))(e:cH47 zM zR zL)
 : False:=by
 exact @uCjy zA zB zD zL zM zR zg
  b
  c
  (by clear*-f;omega)
  (om521 g)
  (om227 h)
  (om159 i)
  (om791 a)
  (om522 a)
  (om299 d)
  (om298 e)
lemma uCjz{g i e p m f w h t r u c j n:ℤ}(x:bZKt e c f g t)(y:bZOm e c f g t)(U:bZBf j t)(r3:0<=j)(r4:bZE0 j t)(r5:bZMT p g f h m r)(r6:bZAt n c)(r7:bZEI n c i)(r8:bZAf c u)(r9:0<=g)(z:0<=e)(A:0<=(-1)*f+2*e+2*c)(B:bZKs h e c f g)(D:bZF5 h e c f g)(J:bZPo p f)(K:bZNx e c g h j i)(L:bZKu p g f h m r)(M:bZAy w e n)(N:bZGX p f e c h m i g w u)(S:0<=(-1)*g)(V:bZMn c i)(aa:bZMo f h m)(ab:bZKE f h m)(ac:(0<=-3+2*e+c+(-1)*f+(-1)*g+(-1)*j+n\/0<=2+(-2)*e+(-1)*c+f+g+j+(-1)*n))(ad:(0<=-9+n+e+(-1)*g+(-1)*j+(-16)*i\/0<=8+(-1)*n+(-1)*e+g+j+16*i))(ae:(0<=-2+e+c+(-1)*f+g+r\/0<=1+(-1)*e+(-1)*c+f+(-1)*g+(-1)*r))(af:bZMy m i)(ag:(0<=1+(-1)*p+(-1)*f+(-1)*h+8*m+r+c+e+4*i\/0<=-2+p+f+h+(-8)*m+(-1)*r+(-1)*c+(-1)*e+(-4)*i))
 : False:=by
 exact Gap74.uci (jYn g i e p m f w h t r u c j n)
  (b 14 (b 7 (b 3 jVoA jV2U) (b 10 (axB 7 jVN8 jVIS jVA9) (b 12 (b 11 jVCD (l jVoB)) jVoC))) (axM 14 jVIU (l (q jVoE)) jVN9 jVIT (l (q (a jV1j jVD6))) jVE4 jVS9 jVGR jVHI (l (o (q (a (a (a (a (a (a jVAa jV7) jVG) jVE) jVj) jVN) jVL)) (q (a (a (a (a (a jVXn jVJ) (v 5)) (v 0)) jVI) jVk)))) (l (o (q (a (a (a (a (a jVCS jVL) (v 2)) jVj) jVN) jVC1)) (q (a (a (a (a (a (k 8) jVk) jVH) (v 0)) jVI) jVDG)))) (l (o (q (a (a jVnz (v 0)) (v 9))) (q (a (a jVny jVj) jVC)))) (l jVX0) (l (o (q (a (a (a (a (a (a (a jVMe jVE) jVF) jVHk) (v 9)) jVG) (v 2)) jVBY)) (q (a (a (a (a (a jV2K jVLY) jVC) jVJ) jVH) jVCO))))))
  (d 7 (d 23 (uOp 0x2d6112093205d845f811) (d 4 (d 24 (s 3 5 5 0x107a5ce) (d 25 (d 26 (s 2 9 13 0x1c1310a01204030404628041a8c630) (jU 7442828 0x27c27a9e824493431452277)) (d 26 (jU 7473546 0x1fd2784a0a212734a9c8) (d 27 JAD (jU 7442830 0x179bf3e90405e1b45ca68a98688))))) (d 26 (s 4 10 8 0x810210cc311605108011) (d 27 JAD (jU 7473548 0x2f6fcb8cc208b2e8f451a8af))))) (uDE 0x7216))
  (_6 x (_2 y U) (_2 r3 r4) (_2 r5 r6) r7 (_2 r8 r9) (_2 z A) (_2 B D) J (_2 K L) (_2 M N) (_2 S V) aa (_2 ab ac) (_2 ad ae) (_2 af ag)) (by decide +kernel)
lemma uDeg{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(m:(zB>=0))(h:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(l:bZE6 zM zD zg)(v:cH30 zM zD zg)(w:bZGA zD zA)(b:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(n:bZAp zM zA zD zB)(e:bZBR zD zg zA zR zM zB)(o:bZEQ zK zR zL)(p:bZw zM zR zL zD zg zA)(f:cH31 zK zA zM zR zL)(g:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(r:bZB5 zP zg zR zD zM zA)(s:cH23 zR zL zB)(i:cH17 zK zM zD zg zR zL zB zA zP)(j:bZQP zA)(k:(zg<((16*zB)+8)))(a:bZJm zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (y) (0));let z:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ac:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCjz zA zB zD zK zL zM zP zR y z aa zg ab ac
  om228
  om333
  om436
  om523
  om245
  om300
  om226
  om96
  om0
  c
  h
  (om437 l)
  (om438 b)
  (om227 b)
  (om204 d)
  (om792 e)
  (by clear*-f;omega)
  (om86 g)
  (om793 i)
  (om299 j)
  (om180 k)
  (om431 a)
  (om520 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om519
  (by clear*-;omega)
lemma uCj0{a:ℤ}(b:0<=(-1)*a)(c:0<=-1+a)
 : False:=by
 exact Gap74.uci (l a)
  jVoF
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDeh{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH17 zK zM zD zg zR zL zB zA zP)(a:bZQP zA)(q:(zg<((16*zB)+8)))(b:cH46 zM zR zL zA)
 : False:=by
 exact @uCj0 zA
  (om299 a)
  (om434 b)
lemma uCj1{h j e i f g c:ℤ}(k:0<=j)(m:0<=e)(p:0<=3*f+(-2)*e+(-2)*c)(r:bZF5 g e c f h)(t:bZHD i j)(u:bZJs f g i e c h)(w:(0<=2*f+2*g+(-32)*i+(-2)*e+(-1)*c+2*h\/(0<=-1+(-2)*f+(-1)*g+32*i\/0<=-1+(-2)*e+(-1)*c+2*h+g)))(x:0<=(-1)*h)(y:bZPd c j)(z:bZJC c j)(n:bZGi f g i)
 : False:=by
 exact Gap74.uci (jYl h j e i f g c)
  (b 5 (b 2 jVn7 jV2W) (axE 5 (l jVn9) (l (o jVfn (o jVS0 jVn8))) jVE4 (l (q (a (a jVBc (v 6)) jVC1))) jVXp jVQA))
  (d 5 (s 2 7 4 0xe1200b) (d 5 (d 10 (s 3 4 2 0xcd) (d 6 (s 2 7 4 0xc1600b) (d 6 (s 3 4 2 0xbe) (s 2 7 5 0x40c1600b)))) (s 1 7 7 0x103870c08540)))
  (_8 k m p (_2 r t) u (_2 w x) y (_2 z n)) (by decide +kernel)
lemma uDei{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(c:(zB>=0))(d:(zD>=0))(u:(zg>0))(v:(((2*zM)+1)>0))(w:bZE6 zM zD zg)(g:cH30 zM zD zg)(x:bZGA zD zA)(h:bZEx zR zD zg zM zA)(i:((32*zL)>((16*zB)+8)))(k:bZGy zK zM)(l:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(o:cH31 zK zA zM zR zL)(p:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(r:bZB5 zP zg zR zD zM zA)(s:cH23 zR zL zB)(t:cH17 zK zM zD zg zR zL zB zA zP)(e:bZQP zA)(b:bZOQ zg zB)(f:cH47 zM zR zL)
 : False:=by
 exact @uCj1 zA zB zD zL zM zR zg
  c
  d
  (om521 g)
  (om227 h)
  (om159 i)
  (om791 a)
  (by clear*-a;omega)
  (om299 e)
  (om217 b)
  (om169 b)
  (om298 f)
lemma uCj2{c g e m i f n h o p b j k:ℤ}(r:bZKt e b f c o)(s:bZE0 j o)(B:bZEI k b g)(D:bZAf b p)(J:0<=c)(K:0<=e)(L:bZKs h e b f c)(M:bZF5 h e b f c)(N:bZPo m f)(S:bZNx e b c h j g)(t:bZAy n e k)(u:bZGX m f e b h i g c n p)(v:0<=(-1)*c)(w:bZPd b g)(x:bZJC b g)(y:bZMo f h i)(z:bZKE f h i)(A:bZMx i g)
 : False:=by
 exact Gap74.uci (jYm c g e m i f n h o p b j k)
  (efS (l (q (a jV2X jVAJ))) jVS1 jVXm jVJu jVA9 jVCD jVP3 jVP4 jVIU (l jV2Y) jVN7 jVS4 jVE4 (l jVfx) jVne jVGR jVHI (l jVXo))
  (d 2 (d 17 (jU 7407883 0x13e544c801e782ed15) (d 1 (jU 8554765 0x57de44a902172613ee44892e2c) (jU 7375116 0xdf6269c005c0e27f20bb))) (d 17 (jU 7407883 0x13e543c801e782ed15) (d 1 (jU 8554765 0x57de49a902172613ee44892e2c) (jU 7407884 0x1bec4d9a000bb09fa20bb))))
  (_6 r s B D J K L (_2 M N) S t u v w x y (_2 z A)) (by decide +kernel)
lemma uDej{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(k:(zB>=0))(h:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(w:bZGA zD zA)(c:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(l:bZAp zM zA zD zB)(f:bZBR zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZw zM zR zL zD zg zA)(o:cH31 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZB5 zP zg zR zD zM zA)(r:cH23 zR zL zB)(i:cH17 zK zM zD zg zR zL zB zA zP)(j:bZQP zA)(a:bZOQ zg zB)(b:bZJm zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (y) (0));let ab:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCj2 zA zB zD zK zL zM zP zR y z zg aa ab
  om228
  om245
  om96
  om0
  d
  h
  (om438 c)
  (om227 c)
  (om204 e)
  (om792 f)
  (om86 g)
  (om793 i)
  (om299 j)
  (om217 a)
  (om169 a)
  (om431 b)
  (om520 b)
  om510
lemma uCj3{a:ℤ}(b:0<=(-1)*a)(c:0<=-1+a)
 : False:=by
 exact Gap74.uci (l a)
  jVoF
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDek{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH17 zK zM zD zg zR zL zB zA zP)(a:bZQP zA)(q:bZOQ zg zB)(b:cH46 zM zR zL zA)
 : False:=by
 exact @uCj3 zA
  (om299 a)
  (om434 b)
lemma uCj4{g j c h e i f:ℤ}(k:0<=j)(m:0<=c)(n:0<=3*e+(-2)*c+(-2)*f)(o:bZF5 i c f e g)(p:bZHD h j)(r:bZJs e i h c f g)(t:bZFo e i h c f g)(u:0<=(-1)*g)(w:bZPF f j)(x:bZGi e i h)
 : False:=by
 exact Gap74.uci (jYl g j c h e i f)
  (b 5 (b 2 jVn7 jV2W) (axD 5 (l jVn9) (l jVgI) jVE4 (l (q (a (a jVCS (v 6)) jVC1))) jVQA))
  (d 5 (d 6 (s 0 6 8 0xc31601c1160) (d 6 (s 0 6 8 0xc31601c1160) (s 0 6 8 0xc30a01c1160))) (d 5 (d 9 (s 3 4 2 0xbd) (d 6 (s 3 4 2 0xae) (d 6 (s 3 4 2 0xae) (s 1 7 8 0xa185c01c08540)))) (s 1 7 7 0x103870c08540)))
  (_8 k m n (_2 o p) r t u (_2 w x)) (by decide +kernel)
lemma uDel{zA zB zD zg zK zL zM zP zR:ℤ}(j:(zA>=0))(b:(zB>=0))(c:(zD>=0))(u:(zg>0))(v:(((2*zM)+1)>0))(w:bZE6 zM zD zg)(g:cH30 zM zD zg)(x:bZGA zD zA)(h:bZEx zR zD zg zM zA)(i:((32*zL)>((16*zB)+8)))(k:bZGy zK zM)(l:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(o:cH31 zK zA zM zR zL)(p:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(r:bZB5 zP zg zR zD zM zA)(s:cH23 zR zL zB)(t:cH17 zK zM zD zg zR zL zB zA zP)(d:bZQP zA)(e:(zg>((16*zB)+8)))(f:cH47 zM zR zL)
 : False:=by
 exact @uCj4 zA zB zD zL zM zR zg
  b
  c
  (om521 g)
  (om227 h)
  (om159 i)
  (om791 a)
  (om522 a)
  (om299 d)
  (om203 e)
  (om298 f)
lemma uCj5{c f h p g e x i n y j r u w t:ℤ}(z:(0<=-2+r+(-1)*c\/0<=-3+r+(-1)*e))(A:0<=1+u+(-2)*c+(-1)*r)(r2:bZJX w u h)(r3:bZMT p c e i g n)(r4:bZJC t f)(r5:bZEI t j f)(r6:bZAf j y)(r7:0<=c)(r8:0<=f)(r9:0<=h)(B:bZKs i h j e c)(D:bZF5 i h j e c)(J:bZPo p e)(K:bZJx e w c h f)(L:bZKu p c e i g n)(M:bZAy x h t)(N:bZGX p e h j i g f c x y)(S:0<=(-1)*c)(U:bZPF j f)(V:bZMo e i g)(aa:bZKE e i g)(ab:(0<=7+(-1)*n+16*f\/0<=-8+n+(-16)*f))(ac:(0<=-4+2*c+(-1)*e+12*g+n+(-2)*f\/0<=3+(-2)*c+e+(-12)*g+(-1)*n+2*f))(ad:bZJB f g)
 : False:=by
 exact Gap74.uci (jYp c f h p g e x i n y j r u w t)
  (b 12 (b 6 (axB 2 (efD (l (o (q (a jVLa jVj)) (q (a jVUN jVE)))) (l (q (a (a (a (k 1) jVI) jVAN) jVJ))) jVoG) (l (q (a jV2T jVAJ))) jV2a) (axE 6 jVJu jVA9 jVBr jVCD jVP3 jVP4)) (axK 12 jVIU (l (q jVoH)) (l (q (a jV2V jVAE))) jVX3 jVS4 jVE4 jVf5 jVGR jVHI (l (o (q (a (a (k 7) jVA) jVDG)) (q (a (a jVBc (v 8)) jVC1)))) (l (o (q (a (a (a (a (a jVBE jVAI) jVE) (m 12 (v 4))) (v 8)) jVBs)) (q (a (a (a (a (a (k 3) jVAN) (v 5)) jVMG) jVA) jVBR)))) jVMk))
  (d 5 (uDE 0x7214) (d 0 (d 2 (d 21 (s 3 7 12 0xa300c3810214c812e8815) (d 22 (jU 4231564 0x7d403279c49c888) (d 23 (jU 5278092 0x3e3d64e380e729b200) (jU 8524172 0x23eb893640026e3c881024cf)))) JAE) (d 2 (jU 8521999 0x2083208d0b08e89fa051550410) JAE)))
  (_6 z (_2 A r2) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 B D) J (_2 K L) M (_2 N S) U (_2 V aa) ab (_2 ac ad)) (by decide +kernel)
lemma uDem{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(i:(zD>=0))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(w:bZGA zD zA)(b:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(o:bZw zM zR zL zD zg zA)(g:cH31 zK zA zM zR zL)(h:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZB5 zP zg zR zD zM zA)(r:cH23 zR zL zB)(j:cH17 zK zM zD zg zR zL zB zA zP)(k:bZQP zA)(l:(zg>((16*zB)+8)))(a:bZJm zM zR zL zA)
 : False:=by
 let y:ℤ:=(min (2+zA) (3+zM));let z:ℤ:=(max (0) (-1+2*zA+y));let ac:ℤ:=(min (z) (2+2*zD));let aa:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ad:ℤ:=(min (zg) (8+16*zB));let ab:ℤ:=((zg)/2)
 exact @uCj5 zA zB zD zK zL zM zP zR aa ab zg y z ac ad
  om794
  om795
  om796
  om300
  om218
  om96
  om0
  c
  d
  i
  (om438 b)
  (om227 b)
  (om204 e)
  (om797 f)
  (by clear*-g;omega)
  (om86 h)
  (om793 j)
  (om299 k)
  (om203 l)
  (om431 a)
  (om520 a)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uCj6{a:ℤ}(b:0<=(-1)*a)(c:0<=-1+a)
 : False:=by
 exact Gap74.uci (l a)
  jVoF
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDen{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH17 zK zM zD zg zR zL zB zA zP)(a:bZQP zA)(q:(zg>((16*zB)+8)))(b:cH46 zM zR zL zA)
 : False:=by
 exact @uCj6 zA
  (om299 a)
  (om434 b)
lemma uBkQ{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=0))(q:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(e:bZAp zM zA zD zB)(f:bZBR zD zg zA zR zM zB)(g:bZEQ zK zR zL)(h:bZw zM zR zL zD zg zA)(i:cH31 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZB5 zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH17 zK zM zD zg zR zL zB zA zP)(p:bZQP zA)
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDef b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDeg b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDeh b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDei b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDej b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDek b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDel b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDem b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDen b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}}
lemma uCj7{e g f a b c d:ℤ}(h:bZF5 c f d b e)(i:bZHD a g)(j:bZGz b c a f d e)(k:bZFo b c a f d e)(l:bZMn d g)(m:bZGi b c a)
 : False:=by
 exact Gap74.uci (jYl e g f a b c d)
  jV2c
  Jj
  (_4 h (_2 i j) k (_2 l m)) (by decide +kernel)
lemma uDeo{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(v:bZE6 zM zD zg)(w:cH30 zM zD zg)(x:bZGA zD zA)(d:bZEx zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZGy zK zM)(i:bZAp zM zA zD zB)(j:bZBR zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(l:cH31 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZB5 zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH18 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+0)>0))(b:(zg<((16*zB)+8)))(c:cH47 zM zR zL)
 : False:=by
 exact @uCj7 zA zB zD zL zM zR zg
  (om227 d)
  (om159 e)
  (om798 a)
  (om522 a)
  (om180 b)
  (om298 c)
lemma uCj8{a:ℤ}(b:0<=-1+a)(c:0<=(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVoI
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDep{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH18 zK zM zD zg zR zL zB zA zP)(a:(((2*zA)+0)>0))(q:(zg<((16*zB)+8)))(b:bZJm zM zR zL zA)
 : False:=by
 exact @uCj8 zA
  (om439 a)
  (om432 b)
lemma uCj9{f i e r n g o h t u p c j k m:ℤ}(v:bZKt e c g f t)(w:0<=j)(N:bZE0 j t)(r3:bZAt k c)(r4:bZEI k c i)(r5:bZOS e c g f u)(r6:0<=m)(r7:bZE0 m u)(r8:bZAf c p)(r9:0<=e)(x:0<=(-1)*g+2*e+2*c)(y:bZPG e f)(z:bZKs h e c g f)(A:bZF5 h e c g f)(B:bZPo r g)(D:bZNx e c f h j i)(J:bZAy o e k)(K:bZGJ o c h m)(L:bZLZ r g e c h n i f o p)(M:0<=-1+f)(S:bZMn c i)(U:bZMo g h n)(V:bZMy n i)
 : False:=by
 exact Gap74.uci (jYp f i e r n g o h t u p c j k m)
  (b 11 (efL jVX2 jVEl jVMl jVXz jVN8 (l (q (a jV2d jVAF))) jVCJ (l jVgB) jVIS jVCD (l jVoB)) (b 17 (b 14 (b 12 jVIV jVoC) (axB 14 jVIU (l (q jVoE)) jVIT)) (axE 17 jVgC (l (q (a (a (a (a (a (a (a jV2e jVAD) jVAh) jVFh) jVFi) jVAN) jVQ) jVD6))) jVFj jVS9 jVGR (l jVX0))))
  (d 4 (d 7 (d 22 (jU 8522124 0x4fde13cc412b9a5819823790b) (jU 8524172 0x4fc7227142a17826c51b0a497)) (d 2 (d 22 (jU 8554893 0xafb224c84190b9309f293a4771ac) (s 2 9 13 0x140089801a0d18828301b0c940a028)) (d 22 (jU 7375243 0x9f07a3018881c3f309115) (jU 7440779 0x4f98f08451702e2944f)))) (uDE 0x7e13))
  (_6 v w N (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 x) y (_2 z A) B (_2 D J) K (_2 L M) S (_2 U V)) (by decide +kernel)
lemma uDeq{zA zB zD zg zK zL zM zP zR:ℤ}(m:(zA>=0))(n:(zB>=0))(f:(zD>=0))(u:(zg>0))(v:(((2*zM)+1)>0))(k:bZE6 zM zD zg)(w:cH30 zM zD zg)(l:bZGA zD zA)(a:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(b:bZGy zK zM)(o:bZAp zM zA zD zB)(c:bZBR zD zg zA zR zM zB)(p:bZEQ zK zR zL)(q:bZw zM zR zL zD zg zA)(r:cH31 zK zA zM zR zL)(d:bZCc zP zD zg zB)(s:bZAm zg zB zP zD)(e:bZB5 zP zg zR zD zM zA)(t:cH23 zR zL zB)(g:cH18 zK zM zD zg zR zL zB zA zP)(h:(((2*zA)+0)>0))(i:(zg<((16*zB)+8)))(j:cH46 zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (y) (0));let ac:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let ad:ℤ:=(max (z) (0));let aa:ℤ:=((zg)/2)
 exact @uCj9 zA zB zD zK zL zM zP zR y z aa zg ab ac ad
  om228
  om523
  om245
  om226
  om96
  om440
  om626
  om627
  om0
  f
  (om437 k)
  (om628 l)
  (om438 a)
  (om227 a)
  (om204 b)
  (om792 c)
  (om86 d)
  (by clear*-e;omega)
  (om629 g)
  (om439 h)
  (om180 i)
  (om433 j)
  om519
lemma uCkA{e g f a b c d:ℤ}(h:bZF5 c f d b e)(i:bZHD a g)(j:bZGz b c a f d e)(k:bZFo b c a f d e)(l:bZJC d g)(m:bZGi b c a)
 : False:=by
 exact Gap74.uci (jYl e g f a b c d)
  jV2f
  Jj
  (_4 h (_2 i j) k (_2 l m)) (by decide +kernel)
lemma uDer{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(v:bZE6 zM zD zg)(w:cH30 zM zD zg)(x:bZGA zD zA)(d:bZEx zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZGy zK zM)(i:bZAp zM zA zD zB)(j:bZBR zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(l:cH31 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZB5 zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH18 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+0)>0))(b:bZOQ zg zB)(c:cH47 zM zR zL)
 : False:=by
 exact @uCkA zA zB zD zL zM zR zg
  (om227 d)
  (om159 e)
  (om798 a)
  (om522 a)
  (om169 b)
  (om298 c)
lemma uCkB{a:ℤ}(b:0<=-1+a)(c:0<=(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVoI
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDes{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH18 zK zM zD zg zR zL zB zA zP)(a:(((2*zA)+0)>0))(q:bZOQ zg zB)(b:bZJm zM zR zL zA)
 : False:=by
 exact @uCkB zA
  (om439 a)
  (om432 b)
lemma uCkC{g c h p f b w e j i n r t u:ℤ}(x:bZIx n g)(y:(0<=-2+n+(-1)*g\/0<=-3+n+(-1)*b))(U:0<=1+r+(-2)*g+(-1)*n)(r3:bZJX t r h)(r4:bZEI u i c)(r5:bZAf i j)(r6:0<=c)(r7:0<=h)(r8:0<=(-1)*b+2*h+2*i)(r9:bZPG h g)(z:bZKs e h i b g)(A:bZF5 e h i b g)(B:bZPo p b)(D:bZJx b t g h c)(J:bZAy w h u)(K:bZLZ p b h i e f c g w j)(L:0<=-1+g)(M:bZPd i c)(N:bZJC i c)(S:bZMo b e f)(V:bZKE b e f)(aa:(0<=1+(-1)*i+c+e+(-1)*h+b+(-1)*f\/0<=-2+i+(-1)*c+(-1)*e+h+(-1)*b+f))(ab:bZL8 j c)(ac:(0<=1+4*c+(-1)*e+(-2)*b+29*f\/0<=-2+(-4)*c+e+2*b+(-29)*f))(ad:(0<=-12+g+e+b+(-20)*c+p+(-24)*f+j\/0<=11+(-1)*g+(-1)*e+(-1)*b+20*c+(-1)*p+24*f+(-1)*j))(ae:(0<=-4+2*b+e+(-26)*f+(-9)*c\/0<=3+(-2)*b+(-1)*e+26*f+9*c))(af:(0<=-6+2*b+e+(-12)*c+(-24)*f\/0<=5+(-2)*b+(-1)*e+12*c+24*f))
 : False:=by
 exact Gap74.uci (jYn g c h p f b w e j i n r t u)
  (efb (l jVoJ) (l jV2g) (l jV2h) (l jVgJ) (l jVgK) jVXs jVBr jVCD (l (q (a jVS2 jV6))) jVIV (l jVoK) jVP5 jVIU jVf4 jVIT (l jVoL) jVFj (l jV2i) (l jV2j) jVGR jVHI (l (o (q (a (a (a (a (a jVEj (v 1)) (v 7)) jVH) (v 5)) jVY)) (q (a (a (a (a (a jVIK jVe) jVF) (v 2)) jVE) (v 4))))) (l jV2k) (l (o (q (a (a (a (a (k 1) jVBY) jVF) jVAv) (m 29 (v 4)))) (q (a (a (a (a jVAc jVCO) (v 7)) jVA8) (m (-29) (v 4)))))) (l (o (q (a (a (a (a (a (a (a jVET (v 0)) (v 7)) (v 5)) (m (-20) (v 1))) (v 3)) (m (-24) (v 4))) (v 8))) (q (a (a (a (a (a (a (a jVEN jVj) jVF) jVE) (m 20 (v 1))) jVP) (m 24 (v 4))) jVA)))) (l (o (q (a (a (a jVMz (v 7)) (m (-26) (v 4))) (m (-9) (v 1)))) (q (a (a (a (a (k 3) jVAv) jVF) (m 26 (v 4))) (m 9 (v 1)))))) (l (o (q (a (a (a (a jVBm jVA8) (v 7)) (m (-12) (v 1))) (m (-24) (v 4)))) (q (a (a (a (a (k 5) jVAv) jVF) jVNh) (m 24 (v 4)))))))
  (d 4 (d 3 (d 21 (jU 8456588 0x9f9284d3b003c9bb85c9f229) (d 22 JAF (d 23 (jU 8556940 0xa38b0b33b6e4404566e2292e953) (d 1 (d 24 (s 3 6 11 0x26418208656418619) (d 25 (s 4 7 6 0x2031624d9bc) (jU 7475595 0x4fd6a4d2f2c102366c11cd53))) (jU 11731213 0x1b1182c825724020c69d57aea2af178))))) (d 22 JAF (d 25 (d 26 (s 2 6 12 0xcd165210431048b20f) JAG) (jU 7475595 0x9fad49a5e902366c292f953)))) (d 22 JAF (d 21 (jU 8491404 0x313f0aa28e000b1376a4fa53) (d 25 (d 23 (s 4 6 4 0x463716) (d 1 (d 3 (d 26 (s 3 6 12 0x8e5e08218816418619) JAG) (d 26 (s 2 6 12 0xcd165a10431048b20f) JAG)) (jU 10654093 0xf058109262022b022851752a8888))) (jU 7475595 0x9fad49a46902366c292f953)))))
  (_6 x (_2 y U) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 z) (_2 A B) D (_2 J K) (_2 L M) (_2 N S) V (_2 aa ab) (_2 ac ad) (_2 ae af)) (by decide +kernel)
lemma uDet{zA zB zD zg zK zL zM zP zR:ℤ}(m:(zA>=0))(d:(zB>=0))(h:(zD>=0))(u:(zg>0))(v:(((2*zM)+1)>0))(k:bZE6 zM zD zg)(w:cH30 zM zD zg)(l:bZGA zD zA)(c:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(n:bZBR zD zg zA zR zM zB)(o:bZEQ zK zR zL)(p:bZw zM zR zL zD zg zA)(q:cH31 zK zA zM zR zL)(g:bZCc zP zD zg zB)(r:bZAm zg zB zP zD)(s:bZB5 zP zg zR zD zM zA)(t:cH23 zR zL zB)(i:cH18 zK zM zD zg zR zL zB zA zP)(j:(((2*zA)+0)>0))(a:bZOQ zg zB)(b:cH46 zM zR zL zA)
 : False:=by
 let y:ℤ:=(min (2+zA) (3+zM));let z:ℤ:=(max (0) (-1+2*zA+y));let ab:ℤ:=(min (z) (2+2*zD));let ac:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCkC zA zB zD zK zL zM zP zR aa zg y z ab ac
  (by clear*-;omega)
  om794
  om795
  om796
  om96
  om0
  d
  h
  (om437 k)
  (om628 l)
  (om438 c)
  (om227 c)
  (om204 e)
  (om797 f)
  (om86 g)
  (om629 i)
  (om439 j)
  (om217 a)
  (om169 a)
  (om433 b)
  (om518 b)
  (by clear*-;omega)
  om435
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkD{f i a k g c m h n e j:ℤ}(o:bZEI j e i)(p:bZAf e n)(t:0<=i)(u:0<=3*c+(-2)*a+(-2)*e)(v:bZPG a f)(w:bZF5 h a e c f)(x:bZHD g i)(y:bZPo k c)(z:bZGz c h g a e f)(A:bZFo c h g a e f)(q:bZAy m a j)(r:bZLZ k c a e h g i f m n)(s:bZGi c h g)
 : False:=by
 exact Gap74.uci (jYo f i a k g c m h n e j)
  (b 6 (b 3 jVXt (axB 3 (l jV2l) jVIV jVP5)) (axF 6 jVf2 jVIU (l jV2m) (l jV2n) jVXu (l jVoL) jVn1))
  (d 8 Jq (d 8 JAH JAH))
  (_8 o (_2 p t) u (_2 v w) x (_2 y z) (_2 A q) (_2 r s)) (by decide +kernel)
lemma uDeu{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(b:(zB>=0))(s:(zD>=0))(v:(zg>0))(w:(((2*zM)+1)>0))(x:bZE6 zM zD zg)(g:cH30 zM zD zg)(h:bZGA zD zA)(i:bZEx zR zD zg zM zA)(j:((32*zL)>((16*zB)+8)))(c:bZGy zK zM)(l:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZw zM zR zL zD zg zA)(o:cH31 zK zA zM zR zL)(d:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZB5 zP zg zR zD zM zA)(r:cH23 zR zL zB)(e:cH18 zK zM zD zg zR zL zB zA zP)(t:(((2*zA)+0)>0))(u:(zg>((16*zB)+8)))(f:cH47 zM zR zL)
 : False:=by
 let z:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCkD zA zB zD zK zL zM zP zR y zg z
  om96
  om0
  b
  (om521 g)
  (om628 h)
  (om227 i)
  (om159 j)
  (om204 c)
  (om798 a)
  (om522 a)
  (om86 d)
  (om629 e)
  (om298 f)
lemma uCkE{a:ℤ}(b:0<=-1+a)(c:0<=(-1)*a)
 : False:=by
 exact Gap74.uci (l a)
  jVoI
  JW
  ⟨b,c⟩ (by decide +kernel)
lemma uDev{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(o:(zD>=0))(r:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZGy zK zM)(f:bZAp zM zA zD zB)(g:bZBR zD zg zA zR zM zB)(h:bZEQ zK zR zL)(i:bZw zM zR zL zD zg zA)(j:cH31 zK zA zM zR zL)(k:bZCc zP zD zg zB)(l:bZAm zg zB zP zD)(m:bZB5 zP zg zR zD zM zA)(n:cH23 zR zL zB)(p:cH18 zK zM zD zg zR zL zB zA zP)(a:(((2*zA)+0)>0))(q:(zg>((16*zB)+8)))(b:bZJm zM zR zL zA)
 : False:=by
 exact @uCkE zA
  (om439 a)
  (om432 b)
lemma uCkF{b g c n i e u f p h m t r j:ℤ}(w:bZIx m b)(x:(0<=-2+m+(-1)*b\/0<=-3+m+(-1)*e))(S:0<=1+t+(-2)*b+(-1)*m)(r3:0<=2+(-1)*r+2*c)(r4:bZJX r t c)(r5:bZJC j g)(r6:bZEI j h g)(r7:bZAf h p)(r8:0<=g)(r9:0<=c)(y:bZPG c b)(z:bZKs f c h e b)(A:bZF5 f c h e b)(B:bZPo n e)(D:bZJx e r b c g)(J:bZAy u c j)(K:bZLZ n e c h f i g b u p)(L:0<=-1+b)(M:bZPF h g)(N:bZMo e f i)(U:bZKE e f i)(V:(0<=-6+2*b+f+2*c+(-1)*e+j+2*n+(-32)*i+2*p\/0<=5+(-2)*b+(-1)*f+(-2)*c+e+(-1)*j+(-2)*n+32*i+(-2)*p))(aa:(0<=-2+(-1)*b+h+(-1)*f+c+(-1)*e+(-3)*g+2*i\/0<=1+b+(-1)*h+f+(-1)*c+e+3*g+(-2)*i))
 : False:=by
 exact Gap74.uci (jYn b g c n i e u f p h m t r j)
  (efX (l jVoJ) (l jV2g) (l jV2h) (l (q (a jVQc jV7))) (l jVgJ) jVfz (l jVgK) jVXs jVBr jVCD jVIV (l jVoK) jVP5 jVIU jVf4 jVIT (l jVoL) jVFj (l jV2o) jVGR jVHI (l (o (q (a (a (a (a (a (a (a (a jVBm jVAI) (v 7)) jV7) jVE) jVL) jVAr) jVF1) jVAE)) (q (a (a (a (a (a (a (a (a (k 5) jVAN) jVF) jV8) (v 5)) jVk) jVAV) jVGw) jVAJ)))) (l (o (q (a (a (a (a (a (a jVf6 (v 9)) jVF) (v 2)) jVE) jVDP) jVAu)) (q (a (a (a (a (a (a jVf7 jVC) (v 7)) jVH) (v 5)) jVBF) jVAl)))))
  (d 6 (uDE 0x6e15) (d 1 (d 4 (d 21 (s 3 6 11 0x214102104195d9619) (d 22 (jU 6357261 0xfcc8b106680f5df8cc611) (jU 6359436 0x3f25c2af8ee511c4443))) (d 22 (jU 6361483 0x2fc2e00319ae2909d3) (jU 7377291 0x13ec87a020e4bb01ec5b))) (jU 8456589 0x221803c06913f22904812)))
  (_6 w x S (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 y) z (_2 A B) D (_2 J K) L (_2 M N) U (_2 V aa)) (by decide +kernel)
lemma uDew{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(c:(zB>=0))(g:(zD>=0))(t:(zg>0))(u:(((2*zM)+1)>0))(v:bZE6 zM zD zg)(w:cH30 zM zD zg)(k:bZGA zD zA)(b:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(e:bZAp zM zA zD zB)(m:bZBR zD zg zA zR zM zB)(n:bZEQ zK zR zL)(o:bZw zM zR zL zD zg zA)(p:cH31 zK zA zM zR zL)(f:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(r:bZB5 zP zg zR zD zM zA)(s:cH23 zR zL zB)(h:cH18 zK zM zD zg zR zL zB zA zP)(i:(((2*zA)+0)>0))(j:(zg>((16*zB)+8)))(a:cH46 zM zR zL zA)
 : False:=by
 let y:ℤ:=(min (2+zA) (3+zM));let z:ℤ:=(max (0) (-1+2*zA+y));let ab:ℤ:=(min (z) (2+2*zD));let ac:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCkF zA zB zD zK zL zM zP zR aa zg y z ab ac
  (by clear*-;omega)
  om794
  om795
  (by clear*-;omega)
  om796
  om218
  om96
  om0
  c
  g
  (om628 k)
  (om438 b)
  (om227 b)
  (om204 d)
  (om797 e)
  (om86 f)
  (om629 h)
  (om439 i)
  (om203 j)
  (om433 a)
  (om518 a)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uBkR{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=0))(q:(zg>0))(s:(((2*zM)+1)>0))(t:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZGA zD zA)(w:bZEx zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZGy zK zM)(e:bZAp zM zA zD zB)(f:bZBR zD zg zA zR zM zB)(g:bZEQ zK zR zL)(h:bZw zM zR zL zD zg zA)(i:cH31 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZB5 zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH18 zK zM zD zg zR zL zB zA zP)(p:(((2*zA)+0)>0))
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDeo b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDep b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDeq b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDer b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDes b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDet b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+0)+zR)-(32*zL))≠0);{exact uDeu b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDev b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDew b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}}
lemma uCkG{f h g a c d e:ℤ}(i:bZF5 d g e c f)(j:bZHD a h)(k:bZHA c d a g e f)(l:bZHc c d a g e f)(m:bZMn e h)(n:bZJb c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jVfo jV1S)
  Jj
  (_4 i (_2 j k) l (_2 m n)) (by decide +kernel)
lemma uDex{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(t:(zg>0))(u:(((2*zM)+0)>0))(v:bZGU zM zD zg)(w:cH34 zM zD zg)(x:bZJT zD zA)(d:bZHf zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZIq zK zM)(i:bZCn zM zA zD zB)(j:bZDq zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA6 zM zR zL zD zg zA)(l:cH39 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEi zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH19 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+1)>0))(b:(zg<((16*zB)+8)))(c:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkG zA zB zD zL zM zR zg
  (om301 d)
  (om159 e)
  (om799 a)
  (om800 a)
  (om180 b)
  (om421 c)
lemma uCkH{c m g u p f w j h n i y e r t x:ℤ}(z:bZKt g e f c h)(A:bZOm g e f c h)(r2:bZBf r h)(r3:0<=r)(r4:bZE0 r h)(r5:0<=-1+u+(-2)*c+2*f+j+(-32)*p+(-2)*n)(r6:bZAt t e)(r7:0<=(-2)*g+2*e+(-1)*f+2*c+(-2)*i)(r8:0<=1+2*g+(-2)*e+f+(-2)*c+2*i)(r9:0<=x)(B:bZE0 x i)(D:bZAf e y)(J:0<=c)(K:0<=g)(L:bZKs j g e f c)(M:bZF5 j g e f c)(N:bZBf u f)(S:bZKk g e c j r m)(U:0<=1+(-1)*u+2*c+(-2)*f+(-1)*j+32*p+2*n)(V:bZAy w g t)(aa:(0<=-8+e+(-16)*m\/0<=(-1)*w+g+2*t))(ab:bZGJ w e j x)(ac:bZH9 u f g e j p m c w y)(ad:bZMn e m)(ae:bZOp f j p)(af:bZN5 f j p)(ag:0<=(-1)*c)(ah:(0<=(-1)*u+f+n+g+(-1)*e+i\/0<=-1+u+(-1)*f+(-1)*n+(-1)*g+e+(-1)*i))(ai:(0<=-1+e+c+(-1)*i+(-1)*w+t\/0<=(-1)*e+(-1)*c+i+w+(-1)*t))(aj:(0<=-1+3*g+(-3)*c+(-1)*h+i\/0<=(-3)*g+3*c+h+(-1)*i))(ak:(0<=-1+(-1)*g+(-1)*e+f+h+(-1)*n\/0<=g+e+(-1)*f+(-1)*h+n))(al:(0<=6+(-1)*f+3*c+h+n+16*m+(-1)*i\/0<=-7+f+(-3)*c+(-1)*h+(-1)*n+(-16)*m+i))(am:(0<=1+(-1)*r+h+(-1)*c+(-2)*p+3*m\/0<=-2+r+(-1)*h+c+2*p+(-3)*m))(an:bZD9 e h t)
 : False:=by
 exact Gap74.uci (jYr c m g u p f w j h n i y e r t x)
  (b 17 (axN 1 jV2p (l (q (a jVL jVA))) jVCA jVoM (l jVoN) (l (q jVQX)) (l (q (a jV2P jVAA))) (l (q (a (a (a (a jVMj jVAP) (v 5)) jVAN) jVAG))) jVCY jVoO jVP7 jVA9 jVCD (l jVnm) (b 16 (l jVnn) jVF0)) (axP 17 (l jV2q) (l (q jVoP)) jVX3 (l jV2r) (l (q (a (a (a (v 6) jVN) (v 7)) jVM))) (l (q (a (a (a (a (a (a (a jVoQ jVAP) jVAh) jVFh) jVFi) jVAN) jVQ) jVDm))) (l jVoR) jVKg jVLX jVE4 (l jV2L) (l (o (q (a (a (a (a jVEE (v 0)) jVD) jVQ) jVK)) (q (a (a (a (a jVN jVj) jVB) (v 6)) jVq)))) (l (o (q (a (a (a (a jV2 jVC6) jVX4) jVA) jVB)) (q (a (a (a jVDp jVX5) (v 8)) jVD)))) (l (o (q (a (a (a (a jVE9 jVN) (v 5)) (v 8)) jVC)) (q (a (a (a (a (v 2) jVI) jVE) jVA) (v 9))))) (l (o (q (a (a (a (a (a (a (k 6) jVE) jVX5) (v 8)) (v 9)) jVDG) jVD)) (q (a (a (a (a (a (a jVCN (v 5)) jVX4) jVA) jVC) jVC1) jVB)))) (l (o (q (a (a (a (a jVDk (v 8)) jVj) jVAl) jVBF)) (q (a (a (a (a jVJO jVA) (v 0)) jVAu) jVDP)))) (l (o (q (a (a jVEE jVA) jVq)) (q (a (a jVN (v 8)) jVK))))))
  (d 20 (uO 0x8b4) (d 10 (d 27 (s 4 6 5 0x21618455) (d 28 (jU 5343757 0x199e8988e8d92f212c18f8111) (d 29 (s 3 8 15 0xf02082705011114212a02080818d79) (d 30 (s 4 6 5 0x255517d0) (d 31 (s 3 6 12 0xa1948a24c2d061b908) (d 32 (jU 5280268 0x7c1592179103c6e3076) (d 4 (jU 5276044 0x7d85f201510800802fc) (jU 6328717 0xfc7ef6805409cd98f87693f3)))))))) (d 32 (jU 7440781 0x4ffb1a1245c074c951346d0678) (d 4 (jU 8554893 0xdfb549d448408789308ae908b81ba0) (d 33 (s 4 6 7 0x26510514611) (s 4 10 9 0x1e08163109831161e18c811))))))
  (_6 (_2 z A) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 B D) (_2 J K) (_q L M N) (_2 S U) (_2 V aa) (_2 ab ac) (_2 ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak) (_q al am an)) (by decide +kernel)
lemma uDey{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(m:(zB>=0))(j:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(w:bZJT zD zA)(b:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(n:bZCn zM zA zD zB)(e:bZDq zD zg zA zR zM zB)(o:bZEQ zK zR zL)(p:bZA6 zM zR zL zD zg zA)(f:cH39 zK zA zM zR zL)(g:bZCc zP zD zg zB)(h:bZAm zg zB zP zD)(i:bZEi zP zg zR zD zM zA)(q:cH23 zR zL zB)(k:cH19 zK zM zD zg zR zL zB zA zP)(r:(((2*zA)+1)>0))(l:(zg<((16*zB)+8)))(a:bZMb zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ac:ℤ:=(max (y) (0));let aa:ℤ:=((-1+zK-2*zA+2*zM+zR-32*zL)/2);let ad:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((-2*zD+2*zg-zM+2*zA)/2);let ae:ℤ:=(max (z) (0));let ab:ℤ:=((zg)/2)
 exact @uCkH zA zB zD zK zL zM zP zR y aa z ab zg ac ad ae
  om228
  om333
  om436
  om523
  om245
  om801
  om226
  om802
  om803
  om804
  om805
  om0
  c
  j
  (om441 b)
  (om301 b)
  (om216 d)
  (om630 e)
  (om806 f)
  (om86 g)
  (om625 h)
  (om807 i)
  (om369 k)
  (om180 l)
  (om423 a)
  (om424 a)
  (om425 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkI{f u e w r i t n y j h c x p g:ℤ}(z:bZKt e c i f y)(A:bZE0 x y)(r2:bZAt p c)(r3:0<=(-2)*e+2*c+(-1)*i+2*f+(-2)*j)(r4:0<=1+2*e+(-2)*c+i+(-2)*f+2*j)(r5:bZBf g j)(r6:0<=g)(r7:bZE0 g j)(r8:bZDj c h)(r9:bZAf c h)(B:bZPG e f)(D:bZKs n e c i f)(J:bZF5 n e c i f)(K:bZBf w i)(L:bZKk e c f n x u)(M:bZOp w n r)(N:bZAy t e p)(S:(0<=-8+c+(-16)*u\/0<=(-1)*t+e+2*p))(U:bZGJ t c n g)(V:bZH9 w i e c n r u f t h)(aa:bZMn c u)(ab:bZOp i n r)(ac:bZN5 i n r)(ad:0<=-1+f)(ae:(0<=-2+(-1)*e+2*c+f+(-1)*g+(-1)*w\/0<=1+e+(-2)*c+(-1)*f+g+w))(af:(0<=-3+(-3)*e+3*c+3*f+(-1)*j+(-1)*g+(-1)*h+n+(-16)*r\/0<=2+3*e+(-3)*c+(-3)*f+j+g+h+(-1)*n+16*r))(ag:(0<=-2+p+2*c+(-2)*e+2*f+(-2)*g+(-2)*h+(-1)*t\/0<=1+(-1)*p+(-2)*c+2*e+(-2)*f+2*g+2*h+t))(ah:(0<=-3+5*c+(-4)*e+(-2)*i+4*f+(-2)*j+(-2)*h+(-2)*g\/0<=2+(-5)*c+4*e+2*i+(-4)*f+2*j+2*h+2*g))(ai:(0<=-2+3*c+(-2)*h+(-2)*e+(-1)*i+2*f+(-1)*j+(-1)*g\/0<=1+(-3)*c+2*h+2*e+i+(-2)*f+j+g))(aj:(0<=-3+(-5)*e+5*f+n+5*c+(-1)*i+(-2)*g+(-10)*r+(-1)*u+(-2)*h+(-2)*j\/0<=2+5*e+(-5)*f+(-1)*n+(-5)*c+i+2*g+10*r+u+2*h+2*j))(ak:(0<=-1+2*c+(-3)*e+3*f+n+(-6)*r+(-1)*g+u+(-1)*h+(-1)*j\/0<=(-2)*c+3*e+(-3)*f+(-1)*n+6*r+g+(-1)*u+h+j))(al:(0<=-2+(-1)*p+4*c+(-2)*g+(-4)*e+(-1)*i+4*f+(-2)*h+(-2)*j\/0<=1+p+(-4)*c+2*g+4*e+i+(-4)*f+2*h+2*j))(am:(0<=(-1)*p+(-2)*c+(-1)*f+2*h+t\/0<=-1+p+2*c+f+(-2)*h+(-1)*t))(an:(0<=-1+(-1)*e+2*c+(-1)*i+2*f+(-1)*g+(-1)*j\/0<=e+(-2)*c+i+(-2)*f+g+j))(ao:(0<=-1+(-1)*p+(-1)*e+f+n+t\/0<=p+e+(-1)*f+(-1)*n+(-1)*t))(ap:(0<=-2+2*p+e+(-1)*t+(-3)*u+2*r\/0<=1+(-2)*p+(-1)*e+t+3*u+(-2)*r))
 : False:=by
 exact Gap74.uci (jYp f u e w r i t n y j h c x p g)
  (b 18 (b 9 (b 4 (efE jVX2 jVMl jVXz (l (q (a jV2s jVAF)))) (b 6 jV2t (axB 6 jVCJ (l jVgB) jVf0))) (axH 9 jVIS jVIV jVMm jVMn jVF0 jVXq jVXv jVIT (l jV2A))) (b 27 (axH 18 jVgC jVgL jVS9 jVKg jVLX jVFj (l (o (q (a (a (a (a jVM0 jVAH) (v 0)) jVq) jVP)) (q (a (a (a (a jVLt jVAD) jVj) jVK) (v 3))))) (l (o (q (a (a (a (a (a (a (a (a jVAa jVDp) jVG8) jVX5) jVC) jVq) jVD) (v 7)) jVKf)) (q (a (a (a (a (a (a (a (a (k 2) jVC6) jVKT) jVX4) (v 9)) jVK) jVB) jVF) jVKY)))) (l (o (q (a (a (a (a (a (a jVJO jVAH) jV8) jVAI) jVAi) jVAA) jVQ)) (q (a (a (a (a (a (a jVDk jVAD) jV7) jVAN) jVAg) jVAG) (v 6)))))) (azH 27 (o (q (a (a (a (a (a (a (a jVAa jVPx) jVBi) jVAv) jVDi) jVAF) jVAA) jVAi)) (q (a (a (a (a (a (a (a (k 2) jVPy) jVBB) jVA8) jVCt) jV6) jVAG) jVAg))) (o (q (a (a (a (a (a (a (a jVAc jVG8) jVAA) jV8) jVE) jVAI) jVC) jVq)) (q (a (a (a (a (a (a (a (k 1) jVKT) jVAG) jV7) (v 5)) jVAN) (v 9)) jVK))) (o (q (a (a (a (a (a (a (a (a (a (a jVAa jVWo) jVWe) (v 7)) jVPx) jVE) jVAi) jVKh) jVe) jVAA) jVAF)) (q (a (a (a (a (a (a (a (a (a (a (k 2) (m 5 (v 2))) (m (-5) (v 0))) jVF) jVPy) (v 5)) jVAg) jVKb) (v 1)) jVAG) jV6))) (o (q (a (a (a (a (a (a (a (a (a jV2 jVAH) jVDp) jVX5) (v 7)) jVNi) jVq) (v 1)) jVD) jVC)) (q (a (a (a (a (a (a (a (a jVAD jVC6) jVX4) jVF) jVPn) jVK) jVe) jVB) (v 9)))) (o (q (a (a (a (a (a (a (a jVOI jVDT) jVAi) jVBi) jVE) jVDi) jVAA) jVAF)) (q (a (a (a (a (a (a (a jVJL jVDm) jVAg) jVBB) (v 5)) jVCt) jVAG) jV6))) (o (q (a (a (a (a jVk jVAD) jVj) jVAG) (v 6))) (q (a (a (a (a jVEt jVAH) (v 0)) jVAA) jVQ))) (o (q (a (a (a (a (a jVE9 jVAH) jVE) jVAI) jVq) jVC)) (q (a (a (a (a (a (v 2) jVAD) (v 5)) jVAN) jVK) (v 9)))) (o (q (a (a (a (a jVFo jVH) (v 0)) (v 7)) (v 6))) (q (a (a (a (a jVL (v 2)) jVj) jVF) jVQ))) (o (q (a (a (a (a (a jVAc jVAT) (v 2)) jVQ) jVDP) jVAu)) (q (a (a (a (a (a (k 1) jVAf) jVH) (v 6)) jVBF) jVAl))))))
  (d 17 (uO 0x8b1) (d 24 (s 3 7 12 0xe1814d0204ad21608f034) (d 25 (s 3 9 12 0xb0200d051500804af15c3cd8114) (d 26 (s 2 5 11 0x5125344ee9c0ae) (d 27 (s 3 6 12 0xe30461428269554c62) (d 7 (d 28 (uD 0x1018a9) (d 29 (s 3 11 12 0xe00b42b9aa80a2e40500a45018457d057) (d 30 (jU 9605517 0x11387b974ea7901c0884bc25ecd0d32a) (d 31 (s 3 10 13 0x3d0607c6281d016370c64b2a526054e62) (d 32 (uY0 0x8634d02417da0f744c4e2476) (d 33 (s 4 8 9 0xa0305910501240221c) (d 35 (jU 6396427 0x2f989e85011246db898e832) (s 3 10 12 0xa90661cc18102c90cc20108a320052)))))))) (d 34 (s 3 8 13 0x8e0b691878197132a22921125a) (d 35 (d 1 (jU 7475726 0xdfbcd5b121021df2411a8b4942e4640) (jU 7377420 0x9fdc2c8019f20451fa45c45)) (jU 7442956 0x9f2ab270a407cad6aea91f4c9e)))))))))
  (_6 (_2 z A) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 B) (_2 D J) (_2 K L) (_q M N S) (_2 U V) (_2 aa ab) (_2 ac ad) (_q ae af ag) (_2 ah ai) (_2 aj ak) (_2 al am) (_q an ao ap)) (by decide +kernel)
lemma uDez{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(m:(zB>=0))(r:(zD>=0))(t:(zg>0))(u:(((2*zM)+0)>0))(v:bZGU zM zD zg)(w:cH34 zM zD zg)(k:bZJT zD zA)(b:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(c:bZIq zK zM)(n:bZCn zM zA zD zB)(d:bZDq zD zg zA zR zM zB)(e:bZEQ zK zR zL)(o:bZA6 zM zR zL zD zg zA)(p:cH39 zK zA zM zR zL)(f:bZCc zP zD zg zB)(g:bZAm zg zB zP zD)(h:bZEi zP zg zR zD zM zA)(q:cH23 zR zL zB)(i:cH19 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+1)>0))(j:(zg<((16*zB)+8)))(a:cH48 zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (y) (0));let ac:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((-2*zD+2*zg-zM+2*zA)/2);let ad:ℤ:=(max (z) (0));let aa:ℤ:=((zg)/2)
 exact @uCkI zA zB zD zK zL zM zP zR y z aa zg ab ac ad
  om228
  om245
  om226
  om802
  om803
  (by clear*-;omega)
  om804
  om805
  om2
  om0
  (om631 k)
  (om441 b)
  (om301 b)
  (om216 c)
  (om630 d)
  (om513 e)
  (om86 f)
  (om625 g)
  (om807 h)
  (om369 i)
  (om180 j)
  (om426 a)
  (om512 a)
  (om427 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkJ{f h g a c d e:ℤ}(i:bZF5 d g e c f)(j:bZHD a h)(k:bZHA c d a g e f)(l:bZHc c d a g e f)(m:bZJC e h)(n:bZJb c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jVfo jV1d)
  Jj
  (_4 i (_2 j k) l (_2 m n)) (by decide +kernel)
lemma uDe0{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=0))(t:(zg>0))(u:(((2*zM)+0)>0))(v:bZGU zM zD zg)(w:cH34 zM zD zg)(x:bZJT zD zA)(d:bZHf zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZIq zK zM)(i:bZCn zM zA zD zB)(j:bZDq zD zg zA zR zM zB)(k:bZEQ zK zR zL)(a:bZA6 zM zR zL zD zg zA)(l:cH39 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEi zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH19 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+1)>0))(b:bZOQ zg zB)(c:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkJ zA zB zD zL zM zR zg
  (om301 d)
  (om159 e)
  (om799 a)
  (om800 a)
  (om169 b)
  (om421 c)
lemma uCkK{e i g j k f u h m p r c n t:ℤ}(w:bZKt g c f e m)(x:bZOm g c f e m)(S:bZBf n m)(r3:0<=n)(r4:bZE0 n m)(r5:0<=-1+j+(-2)*e+2*f+h+(-32)*k+(-2)*p)(r6:bZEI t c i)(r7:bZAf c r)(r8:0<=e)(r9:0<=g)(y:bZKs h g c f e)(z:bZF5 h g c f e)(A:bZBf j f)(B:bZKk g c e h n i)(D:0<=1+(-1)*j+2*e+(-2)*f+(-1)*h+32*k+2*p)(J:bZAy u g t)(K:bZH9 j f g c h k i e u r)(L:bZPd c i)(M:bZJC c i)(N:bZOp f h k)(U:bZN5 f h k)(V:0<=(-1)*e)(aa:bZOr c r i)(ab:(0<=(-1)*g+(-1)*c+f+2*e+m+(-1)*j+p\/0<=-1+g+c+(-1)*f+(-2)*e+(-1)*m+j+(-1)*p))(ac:bZJB i k)
 : False:=by
 exact Gap74.uci (jYn e i g j k f u h m p r c n t)
  (b 12 (b 6 (b 3 jVoA (axB 3 jVEl jVMl (l jVoN))) (axE 6 jVN8 jVIS jVA9 jVCD jVMm jVMn)) (axL 12 jVF0 jVXq (l (q jVoP)) jVIT jVgL (l jVS5) jVXr jVKg jVLX jVE4 (l (o (q (a (a jVZb jVD) jVHm)) (q (a (a jVZa jVB) jVEp)))) (l (o (q (a (a (a (a (a (a jVH jVJ) (v 5)) jVAI) (v 8)) jVP) (v 9))) (q (a (a (a (a (a (a jVHN jVG) jVE) jVAN) jVA) (v 3)) jVC)))) jVMk))
  (d 4 (d 22 (uAE 0x23697) (d 23 (s 3 5 5 0x127b988) (d 6 (d 24 (jU 8556941 0xaf971344b8808162e0e09f64a4dd3) (jU 7408014 0xfe4d22200070e0440d1a27)) (d 24 (jU 8556942 0xaf971344b124808162e0e09f64a4dd3) (uK2 0x13ee10a13002ce05e5b))))) (d 24 (s 3 9 8 0x810642a19170a42009) (s 3 8 9 0x82180a1e081c111009)))
  (_6 w (_2 x S) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 y z) A (_2 B D) J (_2 K L) M (_2 N U) (_2 V aa) (_2 ab ac)) (by decide +kernel)
lemma uDe1{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(k:(zB>=0))(i:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(w:bZJT zD zA)(c:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZIq zK zM)(l:bZCn zM zA zD zB)(f:bZDq zD zg zA zR zM zB)(m:bZEQ zK zR zL)(n:bZA6 zM zR zL zD zg zA)(g:cH39 zK zA zM zR zL)(h:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEi zP zg zR zD zM zA)(q:cH23 zR zL zB)(j:cH19 zK zM zD zg zR zL zB zA zP)(r:(((2*zA)+1)>0))(b:bZOQ zg zB)(a:bZMb zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (y) (0));let z:ℤ:=((-1+zK-2*zA+2*zM+zR-32*zL)/2);let ac:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCkK zA zB zD zK zL zM zP zR y z aa zg ab ac
  om228
  om333
  om436
  om523
  om245
  om801
  om96
  om0
  d
  i
  (om441 c)
  (om301 c)
  (om216 e)
  (om630 f)
  (om806 g)
  (om86 h)
  (om369 j)
  (om217 b)
  (om169 b)
  (om423 a)
  (om424 a)
  (om425 a)
  om782
  (by clear*-;omega)
  om296
lemma uCkL{f h g t m e p i u j n c r s k:ℤ}(w:bZKt g c e f u)(x:bZE0 r u)(S:bZEI s c h)(r3:0<=(-2)*g+2*c+(-1)*e+2*f+(-2)*j)(r4:0<=1+2*g+(-2)*c+e+(-2)*f+2*j)(r5:bZBf k j)(r6:0<=k)(r7:bZE0 k j)(r8:bZAf c n)(r9:0<=g)(y:0<=1+(-1)*e+2*g+2*c)(z:bZPG g f)(A:bZKs i g c e f)(B:bZF5 i g c e f)(D:bZBf t e)(J:bZKk g c f i r h)(K:bZAy p g s)(L:bZGJ p c i k)(M:bZH9 t e g c i m h f p n)(N:bZPd c h)(U:bZJC c h)(V:bZOp e i m)(aa:bZN5 e i m)(ab:0<=-1+f)(ac:bZL8 n h)(ad:(0<=-1+(-2)*c+e+(-1)*f+j\/0<=2*c+(-1)*e+f+(-1)*j))(ae:bZMy m h)
 : False:=by
 exact Gap74.uci (jYp f h g t m e p i u j n c r s k)
  (b 13 (b 6 (axB 2 (efD jVX2 jVMl jVN8) (l (q (a jV2s jVAF))) jV2t) (axF 6 jVCJ (l jVgB) jVIS jVCD (l (q jVoS)) jVIV jVMm)) (axM 13 jVMn jVF0 jVXq jVIT jVgC jVgL (l jVS5) jVXr jVKg jVLX jVFj (l (o jVnx jVnw)) (l (o (q (a (a (a (a jV2 jVAD) (v 5)) jVj) (v 9))) (q (a (a (a jVAH jVE) (v 0)) jVC)))) (l jVX0)))
  (d 2 (d 24 (uAE 0x24698) (d 25 (uAE 0x2e593) (d 7 (d 26 (jU 7440779 0x27c2265e159801599622ed) (uQO 0x27dc6141e0439c05c6a)) (d 26 (d 1 (jU 8557069 0x2becc64e44c90905c4c13eb48b858) (uK2 0x27dd079900444c0fdc5c45)) (jU 9572749 0x21f4c48d42b804099f4c2f42f2c8a))))) (d 24 (uAE 0x24698) (d 26 (d 1 (jU 8557069 0x2becc64e47490905c4c13eb48b858) (jU 6394252 0x17d6a8a41028609c5f229)) (uK2 0x13ee54160439c243f6a))))
  (_6 w (_2 x S) r3 (_2 r4 r5) r6 (_2 r7 r8) (_2 r9 y) (_2 z A) B (_2 D J) (_2 K L) (_2 M N) U (_2 V aa) (_2 ab ac) (_2 ad ae)) (by decide +kernel)
lemma uDe2{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(m:(zB>=0))(h:(zD>=0))(u:(zg>0))(v:(((2*zM)+0)>0))(j:bZGU zM zD zg)(w:cH34 zM zD zg)(k:bZJT zD zA)(c:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(n:bZCn zM zA zD zB)(e:bZDq zD zg zA zR zM zB)(o:bZEQ zK zR zL)(p:bZA6 zM zR zL zD zg zA)(q:cH39 zK zA zM zR zL)(f:bZCc zP zD zg zB)(r:bZAm zg zB zP zD)(g:bZEi zP zg zR zD zM zA)(s:cH23 zR zL zB)(i:cH19 zK zM zD zg zR zL zB zA zP)(t:(((2*zA)+1)>0))(b:bZOQ zg zB)(a:cH48 zM zR zL zA)
 : False:=by
 let y:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (y) (0));let ac:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((-2*zD+2*zg-zM+2*zA)/2);let ad:ℤ:=(max (z) (0));let aa:ℤ:=((zg)/2)
 exact @uCkL zA zB zD zK zL zM zP zR y z aa zg ab ac ad
  om228
  om245
  om96
  om802
  om803
  (by clear*-;omega)
  om804
  om805
  om0
  h
  (om808 j)
  (om631 k)
  (om441 c)
  (om301 c)
  (om216 d)
  (om630 e)
  (om86 f)
  (om807 g)
  (om369 i)
  (om217 b)
  (om169 b)
  (om426 a)
  (om512 a)
  (om427 a)
  om435
  (by clear*-;omega)
  om519
lemma uCkM{f i c k g d m h n e j:ℤ}(p:bZEI j e i)(r:bZAf e n)(v:0<=i)(w:0<=-2+3*d+(-2)*c+(-2)*e)(x:bZPG c f)(y:bZF5 h c e d f)(z:bZHD g i)(A:bZBf k d)(B:bZHA d h g c e f)(D:bZHc d h g c e f)(s:bZAy m c j)(t:bZH9 k d c e h g i f m n)(u:bZJb d h g)
 : False:=by
 exact Gap74.uci (jYo f i c k g d m h n e j)
  (b 6 (b 3 jVXt (axB 3 (l (q jV2u)) jVIV jVP5)) (b 9 jV1l (axC 9 jV1n jVXu (l (q (a jV2v jVIj))) (l (o jVP6 (q jV1o))))))
  Jw
  (_8 p (_2 r v) w (_2 x y) z (_2 A B) (_2 D s) (_2 t u)) (by decide +kernel)
lemma uDe3{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(b:(zB>=0))(s:(zD>=0))(v:(zg>0))(w:(((2*zM)+0)>0))(x:bZGU zM zD zg)(g:cH34 zM zD zg)(h:bZJT zD zA)(i:bZHf zR zD zg zM zA)(j:((32*zL)>((16*zB)+8)))(c:bZIq zK zM)(l:bZCn zM zA zD zB)(m:bZDq zD zg zA zR zM zB)(n:bZEQ zK zR zL)(a:bZA6 zM zR zL zD zg zA)(o:cH39 zK zA zM zR zL)(d:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEi zP zg zR zD zM zA)(r:cH23 zR zL zB)(e:cH19 zK zM zD zg zR zL zB zA zP)(t:(((2*zA)+1)>0))(u:(zg>((16*zB)+8)))(f:((((((2*zM)+0)+0)+zR)-(32*zL))≠0))
 : False:=by
 let z:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCkM zA zB zD zK zL zM zP zR y zg z
  om96
  om0
  b
  (by clear*-g;omega)
  (om631 h)
  (om301 i)
  (om159 j)
  (om216 c)
  (om799 a)
  (om800 a)
  (om86 d)
  (om369 e)
  (om421 f)
lemma uCkN{f c g n h b y i p r j e t w x u:ℤ}(z:bZIx t f)(A:(0<=-2+t+(-1)*f\/0<=-2+t+(-1)*b))(r2:bZCa w f t)(r3:bZJX x w g)(r4:bZKt g e b f p)(r5:bZOm g e b f p)(r6:0<=-1+n+(-2)*f+2*b+i+(-32)*h+(-2)*r)(r7:bZJC u c)(r8:bZEI u e c)(r9:bZAf e j)(B:0<=f)(D:0<=c)(J:0<=g)(K:bZKs i g e b f)(L:bZF5 i g e b f)(M:bZBf n b)(N:0<=34+(-2)*b+(-1)*x+2*f+2*g+64*c)(S:bZOp n i h)(U:0<=1+(-1)*n+2*f+(-2)*b+(-1)*i+32*h+2*r)(V:bZAy y g u)(aa:bZH9 n b g e i h c f y j)(ab:bZPF e c)(ac:bZOp b i h)(ad:bZN5 b i h)(ae:0<=(-1)*f)(af:(0<=6+b+(-1)*n+(-1)*r+16*c\/0<=-7+(-1)*b+n+r+(-16)*c))(ag:(0<=-8+2*f+g+e+(-1)*b+p+(-1)*i+(-6)*c+4*h\/0<=7+(-2)*f+(-1)*g+(-1)*e+b+(-1)*p+i+6*c+(-4)*h))(ah:(0<=4+2*g+2*e+(-1)*b+(-1)*p+(-1)*j+(-4)*h+14*c\/0<=-5+(-2)*g+(-2)*e+b+p+j+4*h+(-14)*c))(ai:bZBC e j)(aj:(0<=4+8*c+(-1)*j\/0<=-5+(-8)*c+j))(ak:(0<=-2+(-1)*i+g+e+(-1)*b+(-3)*c+2*h\/0<=1+i+(-1)*g+(-1)*e+b+3*c+(-2)*h))(al:(0<=-6+(-10)*c+n+(-4)*h+(-1)*r+(-1)*e+2*j\/0<=5+10*c+(-1)*n+4*h+r+e+(-2)*j))
 : False:=by
 exact Gap74.uci (jYr f c g n h b y i p r j e t w x u)
  (efg (l (q (a jVQc (v 0)))) (l (o (q (a jVLc jVj)) (q (a jVLc jVE)))) (l (q (a (a jVL jVAN) jVN))) (l jVoT) jVX2 jV2S (l jVoN) (l jV2w) jVoU jVIS jVA9 jVBr jVCD jVMm jVMn jVF0 (l (q (a (a (a (a (a (k 34) jVAv) jVq) jVAI) jV7) jVS6))) jVXv (l (q jVoP)) (l jVoV) jVgL (l jVoW) jVKg jVLX jVE4 (l (o (q (a (a (a (a (k 6) (v 5)) jVP) jVC) jVDG)) (q (a (a (a (a jVCN jVE) (v 3)) (v 9)) jVC1)))) (l (o (q (a (a (a (a (a (a (a (a jVBc jVAI) (v 2)) jVG) jVE) (v 8)) jVF) jVOz) jVBk)) (q (a (a (a (a (a (a (a (a (k 7) jVAN) jVH) jVJ) (v 5)) jVA) (v 7)) jVDz) jVBq)))) (l (o (q (a (a (a (a (a (a (a (k 4) jV7) jVAH) jVE) jVA) jVD) jVBq) (m 14 (v 1)))) (q (a (a (a (a (a (a (a jVBU jV8) jVAD) (v 5)) (v 8)) jVB) jVBk) (m (-14) (v 1)))))) (l jV2x) (l (o (q (a (a (k 4) jVEp) jVD)) (q (a (a jVBU jVHm) jVB)))) (l (o (q (a (a (a (a (a (a jVAc jVF) (v 2)) jVG) jVE) jVDP) jVAu)) (q (a (a (a (a jVXw jVJ) (v 5)) jVBF) jVAl)))) (l (o (q (a (a (a (a (a (a jVBm jVgH) (v 3)) jVBq) jVC) jVJ) jVAG)) (q (a (a (a (a (a (a (k 5) jVGK) jVP) jVBk) (v 9)) jVG) jVAA)))))
  (d 8 (uDE 0x7217) (d 1 (d 3 (d 25 (jU 4231692 0x131b140048f4a0b68a3) (d 26 (uOp 0x2344c35869361b418619) (d 27 (s 3 7 8 0x84cc4092ec0925) (d 28 (d 29 (uD 0x101335) (d 30 (jU 5312909 0x3e69a2a401449b9a9c211) (uQO 0x9f32f90b00154ba2ecdaa3))) (d 29 (d 31 (s 3 7 13 0x42664582010210a72881021) (d 30 (s 3 9 11 0x1820021111805a1b719886214) JAI)) (d 30 (jU 6361612 0x7e0f0598c9d52f2673c211) (uQO 0x13e0f8169a800fc4ba2ecdaa3))))))) (d 25 (jU 5313036 0x271b225884264b25bb1a3) (d 30 (jU 6361484 0x17ef8dc8028d5734853cf) JAI))) (jU 8491405 0x9010001281c27e905b820)))
  (_6 (_2 z A) (_2 r2 r3) (_2 r4 r5) (_2 r6 r7) (_2 r8 r9) (_2 B D) (_2 J K) (_2 L M) (_2 N S) (_2 U V) (_2 aa ab) (_2 ac ad) (_2 ae af) (_2 ag ah) (_2 ai aj) (_2 ak al)) (by decide +kernel)
lemma uDe4{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(d:(zB>=0))(j:(zD>=0))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(w:bZJT zD zA)(b:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(e:bZIq zK zM)(f:bZCn zM zA zD zB)(m:bZDq zD zg zA zR zM zB)(g:bZEQ zK zR zL)(n:bZA6 zM zR zL zD zg zA)(h:cH39 zK zA zM zR zL)(i:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEi zP zg zR zD zM zA)(q:cH23 zR zL zB)(k:cH19 zK zM zD zg zR zL zB zA zP)(r:(((2*zA)+1)>0))(l:(zg>((16*zB)+8)))(a:bZMb zM zR zL zA)
 : False:=by
 let y:ℤ:=(min (2+zA) (2+zM));let z:ℤ:=(max (0) (2*zA+y));let ad:ℤ:=(min (z) (2+2*zD));let aa:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=((-1+zK-2*zA+2*zM+zR-32*zL)/2);let ae:ℤ:=(min (zg) (8+16*zB));let ac:ℤ:=((zg)/2)
 exact @uCkN zA zB zD zK zL zM zP zR aa ab ac zg y z ad ae
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om228
  om333
  om801
  om218
  om96
  om0
  c
  d
  j
  (om441 b)
  (om301 b)
  (om216 e)
  (by clear*-f;omega)
  (om513 g)
  (om806 h)
  (om86 i)
  (om369 k)
  (om203 l)
  (om423 a)
  (om424 a)
  (om425 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om69
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkO{b c e j h f u i w g n r t p:ℤ}(x:bZIx n b)(y:(0<=-2+n+(-1)*b\/0<=-2+n+(-1)*f))(U:bZCa r b n)(r3:bZJX t r e)(r4:bZJC p c)(r5:bZEI p g c)(r6:bZAf g w)(r7:0<=c)(r8:0<=e)(r9:bZPG e b)(z:bZKs i e g f b)(A:bZF5 i e g f b)(B:bZBf j f)(D:0<=34+(-2)*f+(-1)*t+2*b+2*e+64*c)(J:bZOp j i h)(K:bZAy u e p)(L:bZH9 j f e g i h c b u w)(M:bZPF g c)(N:bZOp f i h)(S:bZN5 f i h)(V:0<=-1+b)(aa:(0<=13+b+(-1)*j+32*c\/0<=-14+(-1)*b+j+(-32)*c))(ab:(0<=-16+f+(-1)*e+(-32)*c\/0<=15+(-1)*f+e+32*c))(ac:(0<=-2+g+e+f+(-1)*b+(-30)*h+(-3)*c\/0<=1+(-1)*g+(-1)*e+(-1)*f+b+30*h+3*c))
 : False:=by
 exact Gap74.uci (jYn b c e j h f u i w g n r t p)
  (efY (l jVoJ) (l (o (q (a jVJ1 jVj)) (q (a jVJ1 jVE)))) (l jV2y) (l jVgJ) jVfz (l jVgK) jVXs jVBr jVCD jVIV (l jVoK) jVP5 jVF0 (l (q (a (a (a (a (a (k 34) jVAv) jVN) jVAI) jV7) jVS6))) jVXv jVIT (l (q (a jV2v jVIj))) (l jV2o) jVKg jVLX jVFj (l (o (q (a (a (a (k 13) (v 0)) jVP) jVGy)) (q (a (a (a jVFm jVj) (v 3)) jVX1)))) (l (o (q jV2M) (q jV2N))) (l (o (q (a (a (a (a (a jVIK (v 2)) (v 5)) jVj) (m (-30) (v 4))) jVDP)) (q (a (a (a (a (a jVEj jVH) jVE) (v 0)) (m 30 (v 4))) jVBF)))))
  (d 5 (uDE 0x6e14) (d 1 (d 3 (d 21 (s 3 7 11 0x140d3020418b022e9025) (d 22 (s 4 6 6 0x856650411) (d 23 (s 3 8 11 0x8031206110080a21731015) (jU 8458635 0x47dd44c0b800f87a80ba857)))) (d 23 (jU 6357259 0x5febc002355c5213b) (jU 7375243 0x27e65c1e02597381e72b))) (jU 8456461 0x800543489f91704812)))
  (_6 x (_2 y U) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 z A) B (_2 D J) K (_2 L M) N (_2 S V) aa (_2 ab ac)) (by decide +kernel)
lemma uDe5{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(c:(zB>=0))(h:(zD>=0))(t:(zg>0))(u:(((2*zM)+0)>0))(v:bZGU zM zD zg)(w:cH34 zM zD zg)(k:bZJT zD zA)(b:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(e:bZCn zM zA zD zB)(m:bZDq zD zg zA zR zM zB)(f:bZEQ zK zR zL)(n:bZA6 zM zR zL zD zg zA)(o:cH39 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEi zP zg zR zD zM zA)(r:cH23 zR zL zB)(i:cH19 zK zM zD zg zR zL zB zA zP)(s:(((2*zA)+1)>0))(j:(zg>((16*zB)+8)))(a:cH48 zM zR zL zA)
 : False:=by
 let y:ℤ:=(min (2+zA) (2+zM));let z:ℤ:=(max (0) (2*zA+y));let ab:ℤ:=(min (z) (2+2*zD));let ac:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCkO zA zB zD zK zL zM zP zR aa zg y z ab ac
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om218
  om96
  om0
  c
  h
  (om631 k)
  (om441 b)
  (om301 b)
  (om216 d)
  (by clear*-e;omega)
  (om513 f)
  (om86 g)
  (om369 i)
  (om203 j)
  (om426 a)
  (om512 a)
  (om427 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uBkS{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=0))(q:(zg>0))(s:(((2*zM)+0)>0))(t:bZGU zM zD zg)(u:cH34 zM zD zg)(v:bZJT zD zA)(w:bZHf zR zD zg zM zA)(x:((32*zL)>((16*zB)+8)))(d:bZIq zK zM)(e:bZCn zM zA zD zB)(f:bZDq zD zg zA zR zM zB)(g:bZEQ zK zR zL)(h:bZA6 zM zR zL zD zg zA)(i:cH39 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZEi zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH19 zK zM zD zg zR zL zB zA zP)(p:(((2*zA)+1)>0))
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDex b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDey b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDez b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDe0 b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDe1 b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDe2 b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+0)+zR)-(32*zL))≠0);{exact uDe3 b c n q s t u v w x d e f g h i j k l m o p r test};by_cases a:zA=0;{exact uDe4 b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test;omega)};{exact uDe5 b c n q s t u v w x d e f g h i j k l m o p r (by clear*-a test b;omega)}}
lemma uCkP{e g f a b c d:ℤ}(h:bZF5 c f d b e)(i:bZHD a g)(j:bZGz b c a f d e)(k:bZFo b c a f d e)(l:bZMn d g)(m:bZGi b c a)
 : False:=by
 exact Gap74.uci (jYl e g f a b c d)
  jV2c
  Jj
  (_4 h (_2 i j) k (_2 l m)) (by decide +kernel)
lemma uDe6{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(w:bZIr zD zA)(d:bZHg zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZNS zK zM)(i:bZCo zM zA zD zB)(j:bZDr zD zg zA zR zM zB)(k:bZHx zK zR zL)(a:bZA7 zM zR zL zD zg zA)(l:cH40 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEj zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH20 zK zM zD zg zR zL zB zA zP)(b:(zg<((16*zB)+8)))(c:((((((2*zM)+0)+1)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkP zA zB zD zL zM zR zg
  (om302 d)
  (om159 e)
  (om809 a)
  (om810 a)
  (om180 b)
  (om811 c)
lemma uCkQ{e i g p f h x j n w t c u r:ℤ}(y:bZOn g c h e n)(z:bZPx g c h e n)(V:bZBf u n)(r3:0<=u)(r4:bZE0 u n)(r5:bZMT p e h j f w)(r6:bZAt r c)(r7:bZEI r c i)(r8:bZAf c t)(r9:0<=e)(A:0<=1+g)(B:0<=1+(-1)*h+2*g+2*c)(D:bZKs j g c h e)(J:bZF5 j g c h e)(K:0<=1+p+(-1)*h)(L:bZNx g c e j u i)(M:0<=3+2*p+j+(-32)*f)(N:bZKu p e h j f w)(S:bZAy x g r)(U:bZIA p h g c j f i e x t)(aa:bZMn c i)(ab:bZMo h j f)(ac:bZKE h j f)(ad:0<=(-1)*e)(ae:(0<=-4+e+n\/0<=3+(-1)*e+(-1)*n))(af:(0<=-4+r+c+2*g+(-2)*h+p\/0<=3+(-1)*r+(-1)*c+(-2)*g+2*h+(-1)*p))(ag:(0<=-2+r+(-1)*c+(-3)*i+2*f\/0<=1+(-1)*r+c+3*i+(-2)*f))(ah:(0<=c+(-1)*t+(-1)*e+(-8)*f+4*i\/0<=-1+(-1)*c+t+e+8*f+(-4)*i))(ai:(0<=(-1)*p+e+(-1)*h+(-1)*j+8*f+w+g+c+4*i\/0<=-1+p+(-1)*e+h+j+(-8)*f+(-1)*w+(-1)*g+(-1)*c+(-4)*i))(aj:(0<=3+e+n+(-8)*f+12*i\/0<=-4+(-1)*e+(-1)*n+8*f+(-12)*i))(ak:(0<=g+c+(-1)*e+(-1)*n+(-10)*f+(-1)*i\/0<=-1+(-1)*g+(-1)*c+e+n+10*f+i))
 : False:=by
 exact Gap74.uci (jYn e i g p f h x j n w t c u r)
  (b 15 (b 7 (b 3 (efD jVgM jVgN jVng) jV2U) (axG 7 jVN8 jVIS jVA9 jVX6 (l (q jVoS)) jVMm jVMn jVX7)) (axO 15 (l (q jVoE)) jVX8 jVN9 jVIT jVgP jVS9 jVGR jVHI jVE4 (l (o (q (a (a jVBE (v 0)) (v 8))) (q (a (a (k 3) jVj) jVA)))) (l (o (q (a (a (a (a (a jVBE jVL) jVG) jV7) jVAv) (v 3))) (q (a (a (a (a jVZk jVJ) jV8) jVA8) jVP)))) (l (o (q (a (a (a jVJO jVJ) jVDP) jVAu)) (q (a (a (a jVDk jVG) jVBF) jVAl)))) (l (o (q (a (a (a (a jVG jVD) jVj) jVLY) jVBY)) (q (a (a (a (a jVDn jVB) (v 0)) jVHk) jVCO)))) (l (o (q (a (a (a (a (a (a (a (a jVP (v 0)) jVE) jVF) jVHk) (v 9)) (v 2)) jVG) jVBY)) (q (a (a (a (a (a (a (a (a jVLN jVj) (v 5)) (v 7)) jVLY) jVC) jVH) jVJ) jVCO)))) (l (o (q (a (a (a (a (k 3) (v 0)) (v 8)) jVLY) jVNh)) (q (a (a (a (a jVBE jVj) jVA) jVHk) (m (-12) (v 1)))))) (l (o (q (a (a (a (a (a (v 2) jVG) jVj) jVA) jVKh) jVe)) (q (a (a (a (a (a jVE9 jVJ) (v 0)) (v 8)) jVKb) (v 1)))))))
  (d 7 (d 4 (d 24 (uOp 0x2e61020a3205d84123dc) (d 25 (s 3 6 13 0x386b081049822bc2165c) (d 26 (jU 6359434 0x1f822ab8012e95e9c9) (d 27 (s 3 8 10 0xa412080b212160906017) (d 28 (s 3 8 10 0xc0239012080b81841165) (d 29 (s 3 9 11 0x4018065288603063419446c80) (d 30 (s 4 6 8 0xcd3654490451) (s 3 7 8 0x306ae0f12244df)))))))) (d 26 (s 3 9 9 0x1020c854322e808a42009) (d 30 (s 4 7 8 0xc689029404d2b1) (jU 7377293 0x13fb674cd01a334ec98a9f67e)))) (uDE 0x7216))
  (_6 y (_2 z V) (_2 r3 r4) (_2 r5 r6) (_2 r7 r8) (_2 r9 A) (_2 B D) (_2 J K) (_2 L M) (_2 N S) (_2 U aa) (_2 ab ac) (_2 ad ae) (_2 af ag) (_2 ah ai) (_2 aj ak)) (by decide +kernel)
lemma uDe7{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(m:(zB>=0))(i:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(l:bZGU zM zD zg)(u:cH34 zM zD zg)(v:bZIr zD zA)(b:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNS zK zM)(n:bZCo zM zA zD zB)(e:bZDr zD zg zA zR zM zB)(f:bZHx zK zR zL)(o:bZA7 zM zR zL zD zg zA)(g:cH40 zK zA zM zR zL)(h:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEj zP zg zR zD zM zA)(r:cH23 zR zL zB)(j:cH20 zK zM zD zg zR zL zB zA zP)(k:(zg<((16*zB)+8)))(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let x:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (x) (0));let y:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ab:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCkQ zA zB zD zK zL zM zP zR x y z zg aa ab
  om442
  om443
  om524
  (by clear*-;omega)
  om525
  om300
  om226
  om96
  om0
  c
  (om50 i)
  (om808 l)
  (om444 b)
  (om302 b)
  (om526 d)
  (om527 e)
  (om528 f)
  (om632 g)
  (om86 h)
  (om370 j)
  (om180 k)
  (om812 a)
  (om813 a)
  (om814 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkR{b h c r i f p j g w m t e u n x:ℤ}(y:bZOn c e f b g)(z:bZPx c e f b g)(V:bZBf u g)(r3:0<=u)(r4:bZE0 u g)(r5:bZMT r b f j i w)(r6:bZAt n e)(r7:bZOS c e f b m)(r8:0<=3+2*c+(-2)*e+f+(-2)*b+2*m)(r9:0<=x)(A:bZE0 x m)(B:bZDj e t)(D:bZAf e t)(J:0<=2+2*c+(-1)*b)(K:bZKs j c e f b)(L:bZF5 j c e f b)(M:0<=1+r+(-1)*f)(N:bZNx c e b j u h)(S:0<=3+2*r+j+(-32)*i)(U:bZKu r b f j i w)(aa:bZAy p c n)(ab:(0<=-8+e+(-16)*h\/0<=(-1)*p+c+2*n))(ac:bZOO p e j x)(ad:bZIA r f c e j i h b p t)(ae:bZMn e h)(af:bZMo f j i)(ag:bZKE f j i)(ah:0<=-1+b)(ai:bZV c)(aj:(0<=-3+(-2)*c+2*b+g+(-1)*m\/0<=2+2*c+(-2)*b+(-1)*g+m))(ak:(0<=-2+(-1)*c+(-1)*e+f+2*b+g+(-1)*r+w\/0<=1+c+e+(-1)*f+(-2)*b+(-1)*g+r+(-1)*w))(al:(0<=5+(-1)*c+(-1)*e+(-1)*f+2*b+g+w+(-1)*n+16*h+p\/0<=-6+c+e+f+(-2)*b+(-1)*g+(-1)*w+n+(-16)*h+(-1)*p))(am:(0<=5+c+e+(-1)*f+(-1)*u+16*h\/0<=-6+(-1)*c+(-1)*e+f+u+(-16)*h))(an:(0<=-2+(-2)*c+(-2)*e+f+2*b+2*g\/0<=1+2*c+2*e+(-1)*f+(-2)*b+(-2)*g))(ao:(0<=c+f+(-1)*b+(-10)*i+(-1)*p+n+(-1)*h\/0<=-1+(-1)*c+(-1)*f+b+10*i+p+(-1)*n+h))(ap:(0<=(-1)*e+(-1)*b+m+(-1)*t+16*i\/0<=-1+e+b+(-1)*m+t+(-16)*i))(aq:bZOd t h)(ar:(0<=1+n+(-1)*e+c+f+(-1)*b+m+j+(-10)*i+(-1)*h+(-1)*g\/0<=-2+(-1)*n+e+(-1)*c+(-1)*f+b+(-1)*m+(-1)*j+10*i+h+g))(au:bZHy g n j)(av:bZO7 c b m)(aw:bZJB h i)
 : False:=by
 exact Gap74.uci (jYr b h c r i f p j g w m t e u n x)
  (efp (l (q (a (a (a (a jVS7 jVAL) jVE) jVAN) jVAJ))) (l (q (a jV1z jVAE))) (l (q (a jVL jVA))) jVCA jVoM jVQC (l (q jVQX)) (l (q jVoX)) (l (q jVoY)) jVCY jVoO jVgE jVP7 jVX9 (l jVnm) (l jVnn) jVX7 (l (q (a (a (a (a (a (a jVDv jVH) jVN) jVAI) (v 7)) jVL) jVGy))) jVX8 jVN9 jVX3 (l jV2r) (l (q (a jV2z jVM))) (l (q (a (a (a (a (a (a (a jVgO jVAP) jVAh) jVFh) jVFi) jVAN) jVQ) jVDm))) (l jVoR) jVGR jVHI jVFj jVPH (l (o (q (a (a (a (a jVAa jV8) jVAI) (v 8)) jVD)) (q (a (a (a jVS7 jVAN) jVA) jVB)))) (l (o (q (a (a (a (a (a (a jVM0 jVN) (v 5)) jVAI) (v 8)) jVP) (v 9))) (q (a (a (a (a (a (a jVLt jVI) jVE) jVAN) jVA) (v 3)) jVC)))) (l (o (q (a (a (a (a (a (a (a (a (a (k 5) jVH) jVN) jVE) jVAI) (v 8)) (v 9)) jVq) jVDG) (v 6))) (q (a (a (a (a (a (a (a (a (a jVBm (v 2)) jVI) (v 5)) jVAN) jVA) jVC) jVK) jVC1) jVQ)))) (l (o (q (a (a (a (a (a (k 5) (v 2)) jVI) jVE) jVk) jVDG)) (q (a (a (a (a (a jVBm jVH) jVN) (v 5)) jVL) jVC1)))) (l (o (q (a (a (a (a jVOA jVAP) (v 5)) jVAI) jVAE)) (q (a jV1q jVAJ)))) (l (o (q (a (a (a (a (a (a (v 2) (v 5)) jVj) jVKh) jVQ) jVK) jVe)) (q (a (a (a (a (a (a jVE9 jVE) (v 0)) jVKb) (v 6)) jVq) (v 1))))) (l (o (q (a (a (a (a jVN jVj) jVB) jVJ) jVKY)) (q (a (a (a (a jVEE (v 0)) jVD) jVG) jVKf)))) (l jV20) (l (o (q (a (a (a (a (a (a (a (a (a jVL8 jVN) (v 2)) (v 5)) jVj) jVB) (v 7)) jVKh) jVe) jVA)) (q (a (a (a (a (a (a (a (a (a jVbk jVI) jVH) jVE) (v 0)) jVD) jVF) jVKb) (v 1)) (v 8))))) (l (o (q (a (a jVA jVK) (v 7))) (q (a (a jVCy jVq) jVF)))) (l (o (q (a (a jV7 jVj) jVB)) (q (a (a jVP8 (v 0)) jVD)))) jVMk)
  (d 21 (uO 0x8b5) (d 28 (uAE 0x2075d) (d 29 (uD 0x1513a0) (d 30 (s 4 7 5 0x436e71220) (d 31 (s 3 6 12 0xa1941944994a558308) (d 10 (d 32 (uOp 0x2b88920b49244a1d060d) (d 33 (d 35 (s 4 6 7 0x26411652517) (d 34 (s 3 9 13 0x10028940a4aa30aa550532e2c0125f) (d 37 (s 3 8 11 0x8369282d33282b592d405e) (jU 6296079 0x8d046c4d34945cfd46008346165b1136b)))) (d 35 (s 4 6 7 0x26411652517) (d 34 (s 3 11 13 0xa0b0ce20c8920050ba5618a0218d403495f) (d 37 (d 4 (d 36 (uAE 0x2b71b) (s 3 10 16 0x502288a8e8511294ad40280530ed0842412a019b)) (d 38 (d 39 (s 4 6 9 0x20967a27421891) (d 40 (uKB 0x502040c1330a1211) (s 3 9 12 0xc099446740502c40520a9444431))) (jU 8589837 0x40cbc7d08db020c4584d334924e2b0039b))) (jU 8557070 0x52e998a54c29d622c88b89fc473ee48edca363)))))) (d 40 (d 4 (jU 8589838 0x37f3c6b53904c1209488284651726492f193) (jU 7379467 0x13fdc2c400380891f51288c)) (jU 7445004 0x7f8e2ed803e2c282269cda51))))))))
  (_6 (_2 y z) (_q V r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 A B) (_q D J K) (_2 L M) (_q N S U) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_q ah ai aj) (_2 ak al) (_q am an ao) (_q ap aq ar) (_q au av aw)) (by decide +kernel)
lemma uDe8{zA zB zD zg zK zL zM zP zR:ℤ}(m:(zA>=0))(n:(zB>=0))(r:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(l:bZIr zD zA)(b:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(c:bZNS zK zM)(o:bZCo zM zA zD zB)(d:bZDr zD zg zA zR zM zB)(e:bZHx zK zR zL)(p:bZA7 zM zR zL zD zg zA)(f:cH40 zK zA zM zR zL)(g:bZCc zP zD zg zB)(h:bZAm zg zB zP zD)(i:bZEj zP zg zR zD zM zA)(q:cH23 zR zL zB)(j:cH20 zK zM zD zg zR zL zB zA zP)(k:(zg<((16*zB)+8)))(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let x:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (x) (0));let z:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ac:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let ad:ℤ:=(max (y) (0));let aa:ℤ:=((zg)/2)
 exact @uCkR zA zB zD zK zL zM zP zR x z y aa zg ab ac ad
  om442
  om443
  om524
  (by clear*-;omega)
  om525
  om300
  om226
  om440
  om529
  om626
  om627
  om2
  om0
  (om530 l)
  (om444 b)
  (om302 b)
  (om526 c)
  (om527 d)
  (om528 e)
  (om632 f)
  (om86 g)
  (om625 h)
  (by clear*-i;omega)
  (om370 j)
  (om180 k)
  (om815 a)
  (om816 a)
  (om817 a)
  om8
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om622
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uCkS{e g f a b c d:ℤ}(h:bZF5 c f d b e)(i:bZHD a g)(j:bZGz b c a f d e)(k:bZFo b c a f d e)(l:bZJC d g)(m:bZGi b c a)
 : False:=by
 exact Gap74.uci (jYl e g f a b c d)
  jV2f
  Jj
  (_4 h (_2 i j) k (_2 l m)) (by decide +kernel)
lemma uDe9{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(w:bZIr zD zA)(d:bZHg zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZNS zK zM)(i:bZCo zM zA zD zB)(j:bZDr zD zg zA zR zM zB)(k:bZHx zK zR zL)(a:bZA7 zM zR zL zD zg zA)(l:cH40 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEj zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH20 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(c:((((((2*zM)+0)+1)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkS zA zB zD zL zM zR zg
  (om302 d)
  (om159 e)
  (om809 a)
  (om810 a)
  (om169 b)
  (om811 c)
lemma uCkT{g h e t j f u i k p c n r:ℤ}(w:bZOn e c f g k)(x:bZPx e c f g k)(S:bZBf n k)(r3:bZE0 n k)(r4:bZEI r c h)(r5:bZAf c p)(r6:0<=g)(r7:0<=1+e)(r8:bZKs i e c f g)(r9:bZF5 i e c f g)(y:bZNx e c g i n h)(z:0<=3+2*t+i+(-32)*j)(A:bZAy u e r)(B:bZIA t f e c i j h g u p)(D:bZPd c h)(J:bZJC c h)(K:bZMo f i j)(L:bZKE f i j)(M:0<=(-1)*g)(N:bZL8 p h)(U:(0<=6+e+c+(-1)*f+(-1)*k+16*h\/0<=-7+(-1)*e+(-1)*c+f+k+(-16)*h))(V:(0<=(-1)*e+(-1)*c+(-1)*f+g+3*h+30*j\/0<=-1+e+c+f+(-1)*g+(-3)*h+(-30)*j))
 : False:=by
 exact Gap74.uci (jYm g h e t j f u i k p c n r)
  (b 11 (b 5 (b 2 (b 1 (l (q (a (a (a (a jVS7 jVAG) jVE) jVAN) jVAJ))) (l (q (a (a (a (a jVP8 jVAA) (v 5)) jVAI) jVAE)))) jVnd) (axE 5 jVJu jVA9 jVX6 jVP3 jVP4 (l jV2Y))) (b 16 (axC 11 jVX8 jVN7 (l (q (a (a (a (a (a (a (a jVgO jVAA) jVAh) jVFh) jVFi) jVAN) jVQ) jVB9))) jVnf) (axE 16 jVGR jVHI jVE4 (l (o jVnc jVnb)) (l jV2C) (l (o (q (a (a (a (a (a jVH jVD) jVE) (v 0)) jVBF) (m 30 (v 4)))) (q (a (a (a (a (a jVHN jVB) (v 5)) jVj) jVDP) (m (-30) (v 4)))))))))
  (d 3 (d 19 (uAE 0x24615) (d 4 (d 20 (s 2 6 12 0xa1074530410915e295) (d 21 (s 3 8 8 0x8013790c79080d08) (jU 8552717 0x15f6667ecc9010245cc3dc948ba58))) (d 21 (jU 7377291 0x4fa0e4cba16004cba2f53) (jU 8552717 0x15f6667ef49010245cc3dc948ba58)))) (d 21 (s 3 8 9 0x8219791c791b101009) (s 3 9 8 0x81061ec196e0a02009)))
  (_6 w x S (_2 r3 r4) r5 (_2 r6 r7) r8 (_2 r9 y) z A B (_2 D J) K (_2 L M) N (_2 U V)) (by decide +kernel)
lemma uDfA{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(j:(zB>=0))(h:(zD>=(-1)))(r:(zg>0))(s:(((2*zM)+0)>0))(t:bZGU zM zD zg)(u:cH34 zM zD zg)(v:bZIr zD zA)(c:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(k:bZNS zK zM)(l:bZCo zM zA zD zB)(e:bZDr zD zg zA zR zM zB)(f:bZHx zK zR zL)(m:bZA7 zM zR zL zD zg zA)(n:cH40 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEj zP zg zR zD zM zA)(q:cH23 zR zL zB)(i:cH20 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let x:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCkT zA zB zD zK zL zM zP zR x y zg z aa
  om442
  om443
  om524
  om525
  om96
  om0
  d
  (om50 h)
  (om444 c)
  (om302 c)
  (om527 e)
  (om528 f)
  (om86 g)
  (om370 i)
  (om217 b)
  (om169 b)
  (om812 a)
  (om813 a)
  (om814 a)
  om435
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkU{c e g n f j z i p t r h u x w y:ℤ}(A:bZAt u c)(B:bZKC u c j)(r2:0<=1+x+(-2)*c+(-1)*u)(r3:0<=2+(-1)*w+2*g)(r4:bZJX w x g)(r5:bZOn g h j c p)(r6:bZPx g h j c p)(r7:bZMT n c j i f t)(r8:bZEI y h e)(r9:bZDj h r)(D:bZAf h r)(J:0<=e)(K:0<=1+(-1)*j+2*g+2*h)(L:0<=2+2*g+(-1)*c)(M:bZKs i g h j c)(N:bZF5 i g h j c)(S:0<=1+n+(-1)*j)(U:bZJx j w c g e)(V:0<=3+2*n+i+(-32)*f)(aa:bZKu n c j i f t)(ab:bZAy z g y)(ac:bZIA n j g h i f e c z r)(ad:bZPd h e)(ae:bZJC h e)(af:bZMo j i f)(ag:bZKE j i f)(ah:0<=-1+c)(ai:(0<=1+g+h+(-1)*c+(-2)*p+e+i+(-1)*f\/0<=-2+(-1)*g+(-1)*h+c+2*p+(-1)*e+(-1)*i+f))(aj:bZV g)(ak:(0<=1+e+(-1)*c+(-1)*f\/0<=-2+(-1)*e+c+f))(al:bZL8 r e)(am:(0<=-3+(-1)*g+c+p+(-2)*e+f\/0<=2+g+(-1)*c+(-1)*p+2*e+(-1)*f))(an:(0<=7+13*e+i+f+(-1)*p\/0<=-8+(-13)*e+(-1)*i+(-1)*f+p))(ao:bZGD n)(ap:bZNo e f)(aq:(0<=5+2*c+(-1)*h+p+i+16*e+n+(-16)*f+r\/0<=-6+(-2)*c+h+(-1)*p+(-1)*i+(-16)*e+(-1)*n+16*f+(-1)*r))(ar:(0<=-2+(-1)*c+(-1)*i+g+h+(-1)*j+(-3)*e+2*f\/0<=1+c+i+(-1)*g+(-1)*h+j+3*e+(-2)*f))(au:(0<=-6+(-1)*c+(-10)*e+n+(-4)*f+(-1)*t\/0<=5+c+10*e+(-1)*n+4*f+t))
 : False:=by
 exact Gap74.uci (jYr c e g n f j z i p t r h u x w y)
  (b 19 (b 9 (b 4 (b 2 jV21 jV22) (axD 4 (l jVoT) jVgM jVgN jVQC jVoU)) (axI 9 jVf0 jVIS jVBr (l (q jVoS)) jVX9 jVMm jVMn jVX7 (l (q jVn5)) jVX8)) (b 28 (axH 19 jVN9 (l jVoV) jVgP (l jVS5) jVXr jVGR jVHI jVFj (l (o (q (a (a (a (a (a (a jVLt jVG) jVj) jVAJ) (v 1)) (v 7)) jVY)) (q (a (a (a (a (a (a jVM0 jVJ) (v 0)) jVAE) jVe) jVF) (v 4)))))) (b 33 (axD 28 jVPH (l (o (q (a (a jVTu jVj) jVY)) (q (a (a jVTv (v 0)) (v 4))))) (l (o jVnx jVnw)) (l (o (q (a (a (a (a (a jVAa jVH) (v 0)) (v 8)) jVBs) (v 4))) (q (a (a (a (a (a (k 2) (v 2)) jVj) jVA) jVBR) jVY)))) (l (o (q (a (a (a (a (k 7) (m 13 (v 1))) (v 7)) (v 4)) jVA)) (q (a (a (a (a jVBc jVPL) jVF) jVY) (v 8)))))) (azD 33 (o (q (a jVC3 jVP)) (q (a jVD2 (v 3)))) (o (q (a (v 1) jVY)) (q (a jVKA (v 4)))) (o (q (a (a (a (a (a (a (a (a (k 5) jVAI) jVJ) (v 8)) (v 7)) jVDG) (v 3)) jVKf) jVB)) (q (a (a (a (a (a (a (a (a jVBm jVAN) jVG) jVA) jVF) jVC1) jVP) jVKY) jVD))) (o (q (a (a (a (a (a (a jVf6 jVF) (v 2)) jVG) jVE) jVDP) jVAu)) (q (a (a (a (a (a (a jVf7 (v 7)) jVH) jVJ) (v 5)) jVBF) jVAl))) (o (q (a (a (a (a (a jVBm jVj) jVgH) (v 3)) jVBq) jVC)) (q (a (a (a (a (a (k 5) (v 0)) jVGK) jVP) jVBk) (v 9))))))))
  (d 8 (d 27 (jU 8458637 0x9f98d04c005537416a7c4a67fb) (d 28 (uAE 0x2171d) (d 29 (jU 8458764 0x27e05d9d9a09800a3f49f12a3) (d 30 (uAE 0x276da) (d 31 (s 3 12 13 0x9e03a03205f31507910e80e91d21533621d24f5) (d 32 (jU 8458765 0x1932c66026dee07b5b001509cf71ca3) (d 33 (jU 13898253 0xc719e33c01936f5be000001651fb6024dd7f00a3) (d 34 (jU 9570829 0x1978c30c3264509c0017e486439451) (d 4 (d 1 (d 35 (jU 4231693 0x3e32b31142b6cf1c101) (d 36 (d 37 (s 3 8 13 0x814443495132413a3721393839) (jU 7471500 0x5e1fe99c848988000b9b7d10b7)) (jU 8491406 0x3bf73ba3f82ef411ab8f71794f208209))) (jU 8456590 0x2fd97582d404e7cfaa74440b826)) (d 36 (jU 6357388 0xbf75c31001422ae534e4) (jU 7442955 0x27d767a6b80012a5d24ca3))))))))))) (d 28 (uAE 0x2171d) (d 30 (uAE 0x276da) (d 36 (d 37 (d 4 (d 1 (uDc 0x86436161201010414823414041) (jU 9537936 0xe07f6c64fca0034876b3fa93908404dc)) (jU 6357388 0xbf75c059001422ae534e4)) (jU 7471500 0x5e1fe99c848a88000b9b7d10b7)) (jU 7445003 0x13f58f22540003612e4a147)))))
  (_6 (_2 A B) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 D) (_q J K L) (_2 M N) (_q S U V) (_2 aa ab) (_2 ac ad) (_2 ae af) (_q ag ah ai) (_2 aj ak) (_q al am an) (_2 ao ap) (_q aq ar au)) (by decide +kernel)
lemma uDfB{zA zB zD zg zK zL zM zP zR:ℤ}(m:(zA>=0))(d:(zB>=0))(s:(zD>=(-1)))(t:(zg>0))(u:(((2*zM)+0)>0))(k:bZGU zM zD zg)(v:cH34 zM zD zg)(l:bZIr zD zA)(c:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(e:bZNS zK zM)(f:bZCo zM zA zD zB)(n:bZDr zD zg zA zR zM zB)(g:bZHx zK zR zL)(o:bZA7 zM zR zL zD zg zA)(h:cH40 zK zA zM zR zL)(i:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEj zP zg zR zD zM zA)(r:cH23 zR zL zB)(j:cH20 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let x:ℤ:=(min (zA) (1+zM));let y:ℤ:=(max (0) (-1+2*zA+x));let ac:ℤ:=(min (y) (2+2*zD));let z:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ad:ℤ:=(min (zg) (8+16*zB));let ab:ℤ:=((zg)/2)
 exact @uCkU zA zB zD zK zL zM zP zR z aa ab zg x y ac ad
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om818
  om442
  om443
  om300
  om96
  om2
  om0
  d
  (om808 k)
  (om530 l)
  (om444 c)
  (om302 c)
  (om526 e)
  (om819 f)
  (om528 g)
  (om632 h)
  (om86 i)
  (om370 j)
  (om217 b)
  (om169 b)
  (om815 a)
  (om816 a)
  (om817 a)
  (by clear*-;omega)
  om8
  (by clear*-;omega)
  om435
  (by clear*-;omega)
  (by clear*-;omega)
  om390
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkV{f i c k g d m h n e j:ℤ}(o:bZEI j e i)(p:bZAf e n)(u:0<=i)(v:0<=-2+3*d+(-2)*c+(-2)*e)(w:0<=2+2*c+(-1)*f)(x:bZF5 h c e d f)(y:bZHD g i)(z:0<=1+k+(-1)*d)(A:bZGz d h g c e f)(B:bZFo d h g c e f)(r:bZAy m c j)(s:bZIA k d c e h g i f m n)(t:bZGi d h g)
 : False:=by
 exact Gap74.uci (jYo f i c k g d m h n e j)
  (b 6 (b 3 jVXt (axB 3 (l (q jV2u)) jVX9 jVP5)) (axF 6 jVf2 jVX7 (l jV2m) (l jV2n) jVXu (l (q (a (a (a (a (a (a (a jVgO jVAF) jVAh) jVFh) jVFi) jVAN) jVQ) jVIj))) jVn1))
  Jw
  (_8 o (_2 p u) v (_2 w x) y (_2 z A) (_2 B r) (_2 s t)) (by decide +kernel)
lemma uDfC{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(b:(zB>=0))(s:(zD>=(-1)))(u:(zg>0))(v:(((2*zM)+0)>0))(w:bZGU zM zD zg)(g:cH34 zM zD zg)(h:bZIr zD zA)(i:bZHg zR zD zg zM zA)(j:((32*zL)>((16*zB)+8)))(c:bZNS zK zM)(l:bZCo zM zA zD zB)(m:bZDr zD zg zA zR zM zB)(n:bZHx zK zR zL)(a:bZA7 zM zR zL zD zg zA)(o:cH40 zK zA zM zR zL)(d:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEj zP zg zR zD zM zA)(r:cH23 zR zL zB)(e:cH20 zK zM zD zg zR zL zB zA zP)(t:(zg>((16*zB)+8)))(f:((((((2*zM)+0)+1)+zR)-(32*zL))≠0))
 : False:=by
 let y:ℤ:=(min (zg) (8+16*zB));let x:ℤ:=((zg)/2)
 exact @uCkV zA zB zD zK zL zM zP zR x zg y
  om96
  om0
  b
  (by clear*-g;omega)
  (om530 h)
  (om302 i)
  (om159 j)
  (om526 c)
  (om809 a)
  (om810 a)
  (om86 d)
  (om370 e)
  (om811 f)
lemma uCkW{e h f p i c z j r t w g x y n u:ℤ}(A:0<=x)(B:bZJX y x f)(r2:bZOn f g c e r)(r3:bZPx f g c e r)(r4:bZBf n r)(r5:bZE0 n r)(r6:bZMT p e c j i t)(r7:bZJC u h)(r8:bZEI u g h)(r9:bZAf g w)(D:0<=e)(J:0<=2+2*f+(-1)*e)(K:bZKs j f g c e)(L:bZF5 j f g c e)(M:0<=1+p+(-1)*c)(N:bZJx c y e f h)(S:bZNx f g e j n h)(U:bZKu p e c j i t)(V:bZAy z f u)(aa:bZIA p c f g j i h e z w)(ab:bZPF g h)(ac:bZMo c j i)(ad:bZKE c j i)(ae:0<=(-1)*e)(af:bZBK n)(ag:(0<=1+(-1)*f+(-1)*g+c+e+j+3*h+(-2)*i\/0<=-2+f+g+(-1)*c+(-1)*e+(-1)*j+(-3)*h+2*i))(ah:(0<=-5+g+(-1)*c+f+(-4)*h+p+(-8)*i\/0<=4+(-1)*g+c+(-1)*f+4*h+(-1)*p+8*i))(ai:(0<=-5+(-1)*f+(-1)*g+2*c+e+r+(-1)*n+j+(-11)*h+(-14)*i\/0<=4+f+g+(-2)*c+(-1)*e+(-1)*r+n+(-1)*j+11*h+14*i))(aj:(0<=-3+2*e+(-1)*c+12*i+t+(-2)*h\/0<=2+(-2)*e+c+(-12)*i+(-1)*t+2*h))
 : False:=by
 exact Gap74.uci (jYr e h f p i c z j r t w g x y n u)
  (b 14 (b 7 (efH jVEl jVoG jVgM jVgN (l (q (a jVK jVA))) (l (o (q (a jVq (v 8))) jVFV)) jVQC) (b 10 (axB 7 (l jV2w) jVoU jVIS) (b 12 (b 11 jVA9 jVX9) jVoC))) (axN 14 jVX7 (l (q jVoH)) (l (q (a (a jVoD jVK) jVGy))) jVN9 (l jVoV) jVgP (l jVoW) jVGR jVHI jVE4 jVM7 (l (o (q (a (a (a (a jVny (v 0)) (v 7)) jVBF) jVAl)) (q (a (a (a (a jVnz jVj) jVF) jVDP) jVAu)))) (l (o (q (a (a (a (a (a jVZb jVE) (v 2)) jVCO) (v 3)) jVLY)) (q (a (a (a (a (a jVZa (v 5)) jVH) jVBY) jVP) jVHk)))) (l (o (q (a (a (a (a (a (a (a (a (a jVBU jVH) jVJ) jVA8) (v 0)) (v 8)) jVq) (v 7)) (m (-11) (v 1))) (m (-14) (v 4)))) (q (a (a (a (a (a (a (a (a (a (k 4) (v 2)) jVG) jVAv) jVj) jVA) jVK) jVF) (m 11 (v 1))) (m 14 (v 4)))))) (l (o (q (a (a (a (a (a jVAa jVAI) jVE) (m 12 (v 4))) (v 9)) jVBs)) (q (a (a (a (a (a (k 2) jVAN) (v 5)) jVMG) jVC) jVBR))))))
  (d 1 (d 8 (uDE 0x6e17) (d 24 (d 25 (s 3 9 9 0x100100602236788784013) (s 3 9 8 0x800a032140db7c200b)) (d 25 JAJ (d 26 (s 3 6 10 0x891448295416410) (d 27 (s 4 7 8 0xa2c502544a1892) (d 5 (d 28 (s 4 6 5 0x21499596) (s 3 6 9 0x1026b2ca27150d)) (uO 0xca5))))))) (d 8 (uDE 0x6e17) (d 25 JAJ (jU 6361483 0x17de2d00b19ae250b79))))
  (_6 A (_2 B r2) (_2 r3 r4) (_2 r5 r6) r7 (_2 r8 r9) (_2 D J) (_2 K L) M (_2 N S) (_2 U V) (_2 aa ab) (_2 ac ad) (_2 ae af) (_2 ag ah) (_2 ai aj)) (by decide +kernel)
lemma uDfD{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(l:(zB>=0))(r:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(k:bZIr zD zA)(b:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNS zK zM)(e:bZCo zM zA zD zB)(f:bZDr zD zg zA zR zM zB)(m:bZHx zK zR zL)(n:bZA7 zM zR zL zD zg zA)(g:cH40 zK zA zM zR zL)(h:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEj zP zg zR zD zM zA)(q:cH23 zR zL zB)(i:cH20 zK zM zD zg zR zL zB zA zP)(j:(zg>((16*zB)+8)))(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let ab:ℤ:=(min (zA) (1+zM));let y:ℤ:=(max (0) (-1+2*zA+ab));let ac:ℤ:=(min (y) (2+2*zD));let x:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let ad:ℤ:=(max (x) (0));let z:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ae:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((zg)/2)
 exact @uCkW zA zB zD zK zL zM zP zR x z aa zg y ac ad ae
  (by clear*-;omega)
  om818
  om442
  om443
  om524
  om525
  om300
  om218
  om96
  om0
  c
  (om530 k)
  (om444 b)
  (om302 b)
  (om526 d)
  (om819 e)
  (om527 f)
  (om632 g)
  (om86 h)
  (om370 i)
  (om203 j)
  (om812 a)
  (om813 a)
  (om814 a)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkX{e h c t m g z i j n p f u y w r x:ℤ}(A:bZAt u e)(B:bZKC u e g)(r2:0<=1+y+(-2)*e+(-1)*u)(r3:0<=2+(-1)*w+2*c)(r4:bZJX w y c)(r5:bZOn c f g e j)(r6:bZPx c f g e j)(r7:bZBf r j)(r8:bZE0 r j)(r9:bZJC x h)(D:bZEI x f h)(J:bZOS c f g e n)(K:0<=3+2*c+(-2)*f+g+(-2)*e+2*n)(L:bZAf f p)(M:0<=h)(N:0<=1+c)(S:0<=2+2*c+(-1)*e)(U:bZKs i c f g e)(V:bZF5 i c f g e)(aa:bZJx g w e c h)(ab:bZNx c f e i r h)(ac:0<=3+2*t+i+(-32)*m)(ad:bZAy z c x)(ae:bZIA t g c f i m h e z p)(af:bZPF f h)(ag:bZMo g i m)(ah:bZKE g i m)(ai:0<=-1+e)(aj:bZV c)(ak:bZa j)(al:(0<=-2+f+c+(-1)*e+(-1)*i+(-1)*g+(-3)*h+2*m\/0<=1+(-1)*f+(-1)*c+e+i+g+3*h+(-2)*m))(am:bZFc n)(an:bZDy n)(ao:bZCi r)(ap:(0<=-2+(-2)*c+(-2)*f+g+2*e+2*j\/0<=1+2*c+2*f+(-1)*g+(-2)*e+(-2)*j))(aq:bZBC f p)(ar:bZCu n j)(au:(0<=-3+f+(-1)*i+2*c+(-2)*g+(-1)*e+t\/0<=2+(-1)*f+i+(-2)*c+2*g+e+(-1)*t))(av:(0<=1+(-1)*j+(-1)*n+(-6)*m+h+p\/0<=-2+j+n+6*m+(-1)*h+(-1)*p))
 : False:=by
 exact Gap74.uci (jYM e h c t m g z i j n p f u y w r x)
  (b 19 (b 9 (b 4 (b 2 jV21 jV22) (axD 4 (l jVoT) jVgM jVgN (l (q (a jVM jVA))) (l jV2O))) (axI 9 (l jVn3) (l (o (q (a jVc jVJ)) jV2H)) (l (q (a jV2d jVAF))) (l (q (a (a (a (a (a (k 3) jV7) jVAD) (v 5)) jVAN) jV6))) jVIS jVBr jVX6 jVX9 jVMm jVMn)) (b 29 (axI 19 (l (q jVn5)) (l (q (a (a jVoD jVM) jVGy))) jVX8 (l jVn4) jVgP (l jVoW) jVGR jVHI jVFj jVPH) (b 34 (axD 29 jVHj (l (o (q (a (a (a (a (a (a jVLa (v 2)) jVj) jVF) jVE) jVDP) jVAu)) (q (a (a (a (a (a (a jVHs jVH) (v 0)) (v 7)) (v 5)) jVBF) jVAl)))) (l (o (q jVRt) (q (a (k 2) (v 9))))) (l jVTA) (l jVeP)) (azD 34 (o (q (a (a (a (a jVOA jVAD) (v 5)) jVAI) jVAE)) (q (a jV1g jVAJ))) jV2x (o (q (a jVDq jVA)) (q (a (v 9) (v 8)))) (o (q (a (a (a (a (a jVUN jVF) jV7) jVAv) jVj) (v 3))) (q (a (a (a (a (a jVan (v 7)) jV8) jVA8) (v 0)) jVP))) (o (q (a (a (a (a jVEe jVC) jVNi) (v 1)) jVB)) (q (a (a (a (a jVIn (v 9)) jVPn) jVe) jVD)))))))
  (d 10 (uDE 0x7619) (d 1 (d 28 (uD 0x101530) (d 29 (d 4 (s 4 7 8 0x8910e214041021) (d 30 JAK (jU 9539980 0x2df01f82745f1042aadd0eeaa9fdb))) (d 30 (d 4 (d 32 (d 8 (d 31 (d 33 (d 34 (jU 9539984 0x603fa1f984ea08501794b8efaaaea9a29) (d 35 (jU 6427150 0x914a45f9bae502090ae469a192ae3) (d 36 (jU 7475726 0x12607efc56d9408241bd1e7c84324de3) (d 37 (uDc 0x8061307163516120217114424a) (d 38 (s 4 9 9 0x181b030c8083243106a16) (s 3 11 12 0xb80b085c4f1b613091296014cb8405c57)))))) (jU 7475601 0xcd13e0d72e1c79d0e9f803e4cec1a7469)) (d 33 (jU 8524177 0x1e5c57e76400013268ef12605787326449) (jU 7475601 0xcc14e0d72e1c79d0e9f803e4cec1a7469))) (uDf 0x34827)) (jU 8556943 0x1ce7e2fb326060d353777b48c357a9a8a9)) JAK) (jU 8489356 0x33e60ecc266232114b8b9a5a92b)))) (jU 8456717 0x2001140d227e455104812)))
  (_6 (_2 A B) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 D) (_q J K L) (_2 M N) (_q S U V) (_2 aa ab) (_q ac ad ae) (_2 af ag) (_q ah ai aj) (_2 ak al) (_q am an ao) (_2 ap aq) (_q ar au av)) (by decide +kernel)
lemma uDfE{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(c:(zB>=0))(h:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+0)>0))(u:bZGU zM zD zg)(v:cH34 zM zD zg)(k:bZIr zD zA)(b:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(m:bZNS zK zM)(d:bZCo zM zA zD zB)(e:bZDr zD zg zA zR zM zB)(f:bZHx zK zR zL)(n:bZA7 zM zR zL zD zg zA)(o:cH40 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEj zP zg zR zD zM zA)(r:cH23 zR zL zB)(i:cH20 zK zM zD zg zR zL zB zA zP)(j:(zg>((16*zB)+8)))(a:(((((((2*zM)+0)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let y:ℤ:=(min (zA) (1+zM));let z:ℤ:=(max (0) (-1+2*zA+y));let ac:ℤ:=(min (z) (2+2*zD));let x:ℤ:=((2+2*zD+2*zg-zM-2*zA)/2);let ad:ℤ:=(max (x) (0));let ae:ℤ:=(min (zg) (8+16*zB));let aa:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let ab:ℤ:=((zg)/2)
 exact @uCkX zA zB zD zK zL zM zP zR x aa ab zg y z ac ad ae
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om818
  om442
  om443
  om524
  om525
  om218
  om96
  om440
  om529
  om0
  c
  (om50 h)
  (om530 k)
  (om444 b)
  (om302 b)
  (om819 d)
  (om527 e)
  (om528 f)
  (om86 g)
  (om370 i)
  (om203 j)
  (om815 a)
  (om816 a)
  (om817 a)
  om8
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om69
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uBkT{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=(-1)))(p:(zg>0))(q:(((2*zM)+0)>0))(s:bZGU zM zD zg)(t:cH34 zM zD zg)(u:bZIr zD zA)(v:bZHg zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNS zK zM)(e:bZCo zM zA zD zB)(f:bZDr zD zg zA zR zM zB)(g:bZHx zK zR zL)(h:bZA7 zM zR zL zD zg zA)(i:cH40 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZEj zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH20 zK zM zD zg zR zL zB zA zP)
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+0)+1)+zR)-(32*zL))≠0);{exact uDe6 b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDe7 b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDe8 b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+1)+zR)-(32*zL))≠0);{exact uDe9 b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDfA b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDfB b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+0)+1)+zR)-(32*zL))≠0);{exact uDfC b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDfD b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDfE b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}}
lemma uCkY{f h g a c d e:ℤ}(i:bZIf d g e c f)(j:bZHD a h)(k:bZKL c d a g e f)(m:bZKy c d a g e f)(n:bZMn e h)(p:bZOT c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jV24 (axB 3 (l jV25) jVfp (l (o (q jV26) jVP9))))
  Jj
  (_4 i (_2 j k) m (_2 n p)) (by decide +kernel)
lemma uDfF{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(w:bZIs zD zA)(d:bZHh zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZNT zK zM)(i:bZCp zM zA zD zB)(j:bZDs zD zg zA zR zM zB)(k:bZHx zK zR zL)(a:bZA8 zM zR zL zD zg zA)(l:cH41 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEk zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH21 zK zM zD zg zR zL zB zA zP)(b:(zg<((16*zB)+8)))(c:((((((2*zM)+1)+1)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkY zA zB zD zL zM zR zg
  (om303 d)
  (om159 e)
  (om820 a)
  (om821 a)
  (om180 b)
  (om822 c)
lemma uCkZ{c h f t j g x n i u p e w r:ℤ}(y:bZKt f e g c i)(z:bZOm f e g c i)(V:bZBf w i)(r3:bZE0 w i)(r4:bZMT t c g n j u)(r5:bZAt r e)(r6:bZEI r e h)(r7:bZAf e p)(r8:0<=c)(r9:0<=1+f)(A:0<=(-1)*g+2*f+2*e)(B:bZN6 n f e g c)(D:bZIf n f e g c)(J:bZBf t g)(K:bZKk f e c n w h)(L:bZKu t c g n j u)(M:bZAy x f r)(N:bZIB t g f e n j h c x p)(S:bZMn e h)(U:0<=2+2*g+n+(-32)*j)(aa:bZQQ g n j)(ab:0<=(-1)*c)(ac:bZCu c i)(ad:(0<=-3+(-1)*e+2*c+i+r\/0<=2+e+(-2)*c+(-1)*i+(-1)*r))(ae:bZJB h j)(af:(0<=3+2*e+2*f+(-1)*n+(-2)*g+16*h\/0<=-4+(-2)*e+(-2)*f+n+2*g+(-16)*h))(ag:(0<=-2+(-2)*f+(-1)*e+g+c+i+(-1)*p+(-4)*j+(-2)*h\/0<=1+2*f+e+(-1)*g+(-1)*c+(-1)*i+p+4*j+2*h))(ah:(0<=2+(-1)*f+2*c+i+(-10)*j+u+(-1)*p+7*h\/0<=-3+f+(-2)*c+(-1)*i+10*j+(-1)*u+p+(-7)*h))
 : False:=by
 exact Gap74.uci (jYn c h f t j g x n i u p e w r)
  (b 14 (b 7 (b 3 jVoA (axC 3 jVMl jVQC jVXz jVN8)) (axF 7 jVIS jVA9 jVX6 (l jVoB) (l jVnu) (l jVnv) jVF0)) (axM 14 jVXq jVN9 jVIT (l (q (a (a (a (a (a (a (a jVgQ jVAD) jVAh) jVFh) jVFi) jVAN) jVQ) jVD6))) jVS9 (l jVOB) (l jVMo) jVE4 (l (o (q (a jVPo jVA)) (q (a (v 0) (v 8))))) (l (o (q (a (a (a jVSb jVAI) (v 8)) jVL)) (q (a (a (a jVSc jVAN) jVA) jVk)))) jVMk (l (o (q (a (a (a (a (a (k 3) jVAH) jV7) jVF) jVAv) jVDG)) (q (a (a (a (a (a jVBE jVAD) jV8) (v 7)) jVA8) jVC1)))) (l (o (q (a (a (a (a (a (a (a jVOA jVJ) (v 5)) (v 0)) (v 8)) jVD) jVBq) jVBs)) (q (a (a (a (a (a (a (a jVMj jVG) jVE) jVj) jVA) jVB) jVBk) jVBR)))) (l (o (q (a (a (a (a (a (a jVTc jVAI) (v 8)) jVKh) (v 9)) jVD) (m 7 (v 1)))) (q (a (a (a (a (a (a jVTd jVAN) jVA) jVKb) jVC) jVB) (m (-7) (v 1))))))))
  (d 6 (d 22 (uAE 0x2b611) (d 3 (d 23 (s 3 7 13 0x5952c1010226202c42e4d38) (d 24 (jU 7473421 0x1beb7904000ec309f9584d5b7) (d 25 JAL (d 26 (uKB 0x61830081822c5b50) JAM)))) (d 24 (jU 6394376 0x3f9124d188e0201) (d 26 (uKB 0x618440c1040c5b30) (d 25 JAL JAM))))) (uDE 0x6e15))
  (_6 y (_2 z V) (_2 r3 r4) (_2 r5 r6) r7 (_2 r8 r9) (_2 A B) (_2 D J) K (_2 L M) (_2 N S) (_2 U aa) ab (_2 ac ad) (_2 ae af) (_2 ag ah)) (by decide +kernel)
lemma uDfG{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(l:(zB>=0))(h:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+1)>0))(k:bZE6 zM zD zg)(u:cH30 zM zD zg)(v:bZIs zD zA)(b:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNT zK zM)(m:bZCp zM zA zD zB)(e:bZDs zD zg zA zR zM zB)(n:bZHx zK zR zL)(o:bZA8 zM zR zL zD zg zA)(f:cH41 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(i:cH21 zK zM zD zg zR zL zB zA zP)(j:(zg<((16*zB)+8)))(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let x:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let aa:ℤ:=(max (x) (0));let y:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ab:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCkZ zA zB zD zK zL zM zP zR x y z zg aa ab
  om228
  om333
  om436
  om245
  om300
  om226
  om96
  om0
  c
  (om50 h)
  (om437 k)
  (om445 b)
  (om303 b)
  (om371 d)
  (om633 e)
  (om823 f)
  (om86 g)
  (om372 i)
  (om180 j)
  (om824 a)
  (om825 a)
  (om826 a)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
private def bKL:=tree85 d (fun _=>JAN) (fun i=>[(s 4 6 7),(uAE),((fun t=>jU (t%268435456) (t >>> 28))),(s 3 8 12),(s 4 9 7),(s 3 7 11),(s 4 10 8),(s 3 9 12),(s 3 10 13),(uAN),(s 4 9 10),(uDf),(s 3 9 10),(s 4 11 10),(s 4 10 10),(s 4 8 8),(s 3 10 15),(s 3 11 13),(uCc),(s 5 10 9),(s 4 12 14),(s 4 9 12),(s 4 11 11),(s 4 8 9),(s 4 12 13),(s 4 10 14),(s 4 9 9),(s 3 9 11),(uAr),(s 4 7 6)].getD i (s 4 6 7)) (s 4 6 7) 6 1 5
lemma uCka{e h f r i g y n w t p j c z x u:ℤ}(A:bZKt f c g e w)(B:bZOm f c g e w)(r2:0<=z)(r3:bZE0 z w)(r4:bZMT r e g n i t)(r5:bZAt x c)(r6:bZEI x c h)(r7:bZOS f c g e p)(r8:0<=3+2*f+(-2)*c+g+(-2)*e+2*p)(r9:0<=u)(D:bZE0 u p)(J:bZDj c j)(K:bZAf c j)(L:0<=(-1)*g+2*f+2*c)(M:bZPG f e)(N:bZN6 n f c g e)(S:bZIf n f c g e)(U:bZBf r g)(V:bZKk f c e n z h)(aa:bZKu r e g n i t)(ab:bZAy y f x)(ac:bZOO y c n u)(ad:bZIB r g f c n i h e y j)(ae:bZMn c h)(af:0<=2+2*g+n+(-32)*i)(ag:bZQQ g n i)(ah:0<=-1+e)(ai:(0<=(-1)*f+(-1)*c+g+e+w+(-1)*u+(-1)*y+x\/0<=-1+f+c+(-1)*g+(-1)*e+(-1)*w+u+y+(-1)*x))(aj:(0<=-2+(-2)*f+e+(-1)*p\/0<=1+2*f+(-1)*e+p))(ak:bZOd j h)(al:bZFc p)(am:bZBK f)(an:bZBC c j)(ao:(0<=(-1)*f+c+(-1)*g+e+(-1)*p+2*j\/0<=-1+f+(-1)*c+g+(-1)*e+p+(-2)*j))(ap:(0<=-5+2*c+(-1)*f+(-1)*g+e+(-15)*h+10*i\/0<=4+(-2)*c+f+g+(-1)*e+15*h+(-10)*i))(aq:(0<=2*c+2*f+(-1)*g+(-1)*e+(-2)*i+3*h+(-1)*w\/0<=-1+(-2)*c+(-2)*f+g+e+2*i+(-3)*h+w))(ar:(0<=-1+c+(-1)*j+(-1)*g+16*i\/0<=(-1)*c+j+g+(-16)*i))(au:bZAN f)(av:bZCi f)(aw:(0<=2*c+(-1)*g+e+(-2)*i+3*h+(-1)*p\/0<=-1+(-2)*c+g+(-1)*e+2*i+(-3)*h+p))(ax:(0<=-3+(-2)*c+j+(-2)*f+(-9)*h+22*i\/0<=2+2*c+(-1)*j+2*f+9*h+(-22)*i))(ay:(0<=-6+(-1)*n+c+(-2)*e+(-20)*h+(-8)*i\/0<=5+n+(-1)*c+2*e+20*h+8*i))(az:(0<=(-1)*c+j+4*i+2*h\/0<=-1+c+(-1)*j+(-4)*i+(-2)*h))(aA:(0<=-8+(-1)*r+(-1)*e+(-1)*n+t+f+c+(-16)*h\/0<=7+r+e+n+(-1)*t+(-1)*f+(-1)*c+16*h))(aB:(0<=-3+g+(-2)*e+(-6)*i+(-1)*t+(-7)*h\/0<=2+(-1)*g+2*e+6*i+t+7*h))(aC:(0<=5+(-1)*r+g+(-12)*i+t+2*f+(-1)*c+p+(-1)*u+10*h+j\/0<=-6+r+(-1)*g+12*i+(-1)*t+(-2)*f+c+(-1)*p+u+(-10)*h+(-1)*j))(aD:bZJB h i)
 : False:=by
 exact Gap74.uci (jYr e h f r i g y n w t p j c z x u)
  (b 23 (b 11 (b 5 (b 2 jV2p (axB 2 jVCA jVoM jVQC)) (axE 5 (l (q jVQX)) (l (o (q (a jVK jVN)) jV2Z)) (l (q jVoX)) (l (q jVoY)) jVCY jVoO)) (axK 11 jVgE jVP7 (l (q (a jVS2 jVAL))) jVIV jVgF jVgG jVF0 (l jV2q) jVN9 jVX3 (l (q (a jV2z jVM))) (l (q (a jV27 jVDm))))) (b 35 (b 29 (axE 23 (l jVoR) (l jVOB) (l jVMo) jVFj (l (o (q (a (a (a (a (a (a (a jVH jVN) (v 5)) (v 0)) (v 8)) jVo) jVQ) jVK)) (q (a (a (a (a (a (a (a jVHN jVI) jVE) jVj) jVA) jVM) (v 6)) jVq)))) (l (o (q (a (a jVOA (v 0)) jVD)) (q (a (a jVMj jVj) jVB))))) (azE 29 jV20 jVoZ jVcb jV28 (o (q (a (a (a (a (a jVH jVI) jVE) (v 0)) jVD) jVAH)) (q (a (a (a (a (a jVHN jVN) (v 5)) jVj) jVB) jVAD))) (o (q (a (a (a (a (a (a jVBU jVAL) jVH) jVE) (v 0)) jVNj) jVKb)) (q (a (a (a (a (a (a (k 4) jVAP) (v 2)) (v 5)) jVj) (m 15 (v 1))) jVKh))))) (axK 35 (l (o (q (a (a (a (a (a (a jVAL jV7) jVE) jVj) jVAl) jVBF) jVA)) (q (a (a (a (a (a (a jVVM jV8) (v 5)) (v 0)) jVAu) jVDP) (v 8))))) (l (o (q (a (a (a jVEE jVJ) jVE) jVKY)) (q (a (a (a jVN jVG) (v 5)) jVKf)))) (l jVVr) jVPT (l (o (q (a (a (a (a (a jVAL jVE) (v 0)) jVAl) jVBF) jVD)) (q (a (a (a (a (a jVVM (v 5)) jVj) jVAu) jVDP) jVB)))) (l (o (q (a (a (a (a (a jVAa jVAP) jVG) jV8) (m (-9) (v 1))) (m 22 (v 4)))) (q (a (a (a (a (a (k 2) jVAL) jVJ) jV7) (m 9 (v 1))) (m (-22) (v 4)))))) (l (o (q (a (a (a (a (a jVBm jVF) jVI) jVAN) (m (-20) (v 1))) jVLY)) (q (a (a (a (a (a (k 5) (v 7)) jVN) jVAI) (m 20 (v 1))) jVHk)))) (l (o (q (a (a (a jVN jVG) jVBk) jVBR)) (q (a (a (a jVEE jVJ) jVBq) jVBs)))) (l (o (q (a (a (a (a (a (a (a jVBc jVP) jVj) jVF) (v 9)) (v 2)) jVI) jVC1)) (q (a (a (a (a (a (a (a (k 7) (v 3)) (v 0)) (v 7)) jVC) jVH) jVN) jVDG)))) (l (o (q (a (a (a (a jVdD jVAN) jVNi) jVC) (m (-7) (v 1)))) (q (a (a (a (a jVR3 jVAI) jVPn) (v 9)) (m 7 (v 1)))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 5) jVP) (v 5)) jVMG) (v 9)) jV7) jVN) jVB) jVo) jVGK) jVG)) (q (a (a (a (a (a (a (a (a (a (a jVBm (v 3)) jVE) (m 12 (v 4))) jVC) jV8) jVI) jVD) jVM) jVgH) jVJ)))) jVMk)))
  (d 6 (d 27 (s 4 6 7 0x205104d6610) (d 28 (uAE 0x2e518) (d 29 (uAE 0x256db) (d 30 (bKL 0xd2201495384fe34b87d4284e03c21c9d32a4e9e273c20448342817a0faa7f5915c48801e1da469583049050362f5ac4ca4a04942514506cc24a04a4320d819869424aa50032615538fb171acfa2e009f979217c3e782889070422e4830c89016d2d648c648580b6100ca85d24812479f0346350c2c0c0960a407802f3f41026408552046074bc6a85c44844221045e426589c400bb3cc32436a290a029a82511222d032ee801e08b84b03486882484a2428d8688947821247fc0d0be8f9b42d0d2a78f1879832ef190a17403a799c1480abf08a467d3a7f7ad30f40211303f27c24f788bc1c4463423179942908c120b1964d5ac0593d2599a1604ea599646984d0fa0836a4ccce596e6083ffc0d03f2d0b434a9e3c23ee79832ef40802756492631642c059ac12c82e81c6f3e0d77d345a34d3cf11fe7b05d9e70fe0060fb2868efb18284d050302f3ebc893a42d8e2ca0878b80ba560e32418110befbd0eeba8a5ae2e3a0ee22c6e1d5a2de83949070502e6705202afc6958602933024422170a1a9000b2bc64285d00e9e702603c5b1262988f23d3c0238c27a38210a3c5440f278b44321a3028e66111b0367efa446821d109431171e06c5f0050ddec8f8d95154791e4fc7b05e73da3c4f820048302717150a4180a048a40cde96050be042883f29ce3d651485d2aaf5338ce9980e3231a118ba00b25a941ec535e0204f10f276a230501214401ec22c0c0fe919d96211604ea9935202089068362e43) (bKL 0x2a469c229e650144e05f7c8814214a296ae35c51fa66ada7e1108ab9016a13583889068462f06a45458047391006ce2f092044089c403c6886002f907edc4280b0de8150482842129285819df82401320388301920f21c03ea0006dbcc8362b8de120240b8c87240179fd51022824329202d1004afc48210d1500d942314da0015d7b122114b48176a48442840c0a804010906216a29422211e7990159827035010010340017379137027148548109f1fab8c8a0e0c2915284ac412a3241a3fa09369af998491c8e93023ce9c4980d9fc19042b138b3b08e208257e2141a4186a0498183422844738651a20fdbe2cc044308442440211450630130375e23))))) (uDf 0x30825))
  (_6 (_2 A B) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 D) (_q J K L) (_q M N S) (_q U V aa) (_q ab ac ad) (_q ae af ag) (_q ah ai aj) (_q ak al am) (_q an ao ap) (_q aq ar au) (_q av aw ax) (_q ay az aA) (_q aB aC aD)) (by decide +kernel)
lemma uDfH{zA zB zD zg zK zL zM zP zR:ℤ}(l:(zA>=0))(m:(zB>=0))(s:(zD>=(-1)))(t:(zg>0))(u:(((2*zM)+1)>0))(j:bZE6 zM zD zg)(v:cH30 zM zD zg)(k:bZIs zD zA)(b:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(c:bZNT zK zM)(n:bZCp zM zA zD zB)(d:bZDs zD zg zA zR zM zB)(o:bZHx zK zR zL)(p:bZA8 zM zR zL zD zg zA)(e:cH41 zK zA zM zR zL)(f:bZCc zP zD zg zB)(q:bZAm zg zB zP zD)(g:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(h:cH21 zK zM zD zg zR zL zB zA zP)(i:(zg<((16*zB)+8)))(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let x:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ab:ℤ:=(max (x) (0));let z:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let ac:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let ad:ℤ:=(max (y) (0));let aa:ℤ:=((zg)/2)
 exact @uCka zA zB zD zK zL zM zP zR x z y aa zg ab ac ad
  om228
  om333
  om523
  om245
  om300
  om226
  om96
  om440
  om529
  om626
  om627
  om2
  om0
  (om437 j)
  (om446 k)
  (om445 b)
  (om303 b)
  (om371 c)
  (om633 d)
  (om823 e)
  (om86 f)
  (by clear*-g;omega)
  (om372 h)
  (om180 i)
  (om827 a)
  (om828 a)
  (om829 a)
  (by clear*-;omega)
  (by clear*-;omega)
  om622
  (by clear*-;omega)
  om119
  om69
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om98
  om134
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om296
lemma uCkb{f h g a c d e:ℤ}(i:bZIf d g e c f)(j:bZHD a h)(k:bZKL c d a g e f)(m:bZKy c d a g e f)(n:bZJC e h)(p:bZOT c d a)
 : False:=by
 exact Gap74.uci (jYl f h g a c d e)
  (b 3 jV24 (axB 3 (l jV25) jVXp (l (o (q jV26) jVP9))))
  Jj
  (_4 i (_2 j k) m (_2 n p)) (by decide +kernel)
lemma uDfI{zA zB zD zg zK zL zM zP zR:ℤ}(f:(zA>=0))(g:(zB>=0))(q:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(w:bZIs zD zA)(d:bZHh zR zD zg zM zA)(e:((32*zL)>((16*zB)+8)))(h:bZNT zK zM)(i:bZCp zM zA zD zB)(j:bZDs zD zg zA zR zM zB)(k:bZHx zK zR zL)(a:bZA8 zM zR zL zD zg zA)(l:cH41 zK zA zM zR zL)(m:bZCc zP zD zg zB)(n:bZAm zg zB zP zD)(o:bZEk zP zg zR zD zM zA)(p:cH23 zR zL zB)(r:cH21 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(c:((((((2*zM)+1)+1)+zR)-(32*zL))≠0))
 : False:=by
 exact @uCkb zA zB zD zL zM zR zg
  (om303 d)
  (om159 e)
  (om820 a)
  (om821 a)
  (om169 b)
  (om822 c)
lemma uCkc{e h f r j g t i k n c m p:ℤ}(u:bZKt f c g e k)(w:bZOm f c g e k)(N:bZBf m k)(V:bZE0 m k)(r4:bZEI p c h)(r5:bZAf c n)(r6:0<=e)(r7:bZPG f e)(r8:bZN6 i f c g e)(r9:bZIf i f c g e)(x:bZBf r g)(y:bZKk f c e i m h)(z:bZAy t f p)(A:bZIB r g f c i j h e t n)(B:bZPd c h)(D:bZJC c h)(J:0<=2+2*g+i+(-32)*j)(K:bZQQ g i j)(L:0<=(-1)*e)(M:bZBP f e)(S:bZOr c n h)(U:bZMx j h)
 : False:=by
 exact Gap74.uci (jYm e h f r j g t i k n c m p)
  (b 11 (b 5 (b 2 (b 1 (l (q (a jV2X jVAJ))) (l (q (a (a (a (a jVKi jVAA) (v 5)) jVAI) jVAE)))) jVnd) (axE 5 jVJu jVA9 jVIV jVf9 jVXx jVF0)) (b 16 (axC 11 jVft jVN7 (l (q (a jV29 jVB9))) jVnf) (axE 16 (l jVOB) (l jVMo) jVE4 (l jV3A) (l (o jV1e jV1f)) (l jVXo))))
  (d 4 (d 3 (d 19 (uAE 0x20697) (d 20 Jl (d 21 (uK2 0x27cc0baa17001ce44d53) Jm))) (d 21 (jU 6359433 0x3f584a2ed23e623) (s 3 9 8 0x810642819168a02009))) (d 19 (uAE 0x20697) (d 21 (uK2 0x27d17541e0039c898853) (d 3 (jU 8554893 0x15f9c931902172613d72244972ac) (jU 7407884 0x6fd4c4d9800bb09fa20bf)))))
  (_6 u w N (_2 V r4) r5 (_2 r6 r7) r8 (_2 r9 x) y z A (_2 B D) J (_2 K L) M (_2 S U)) (by decide +kernel)
lemma uDfJ{zA zB zD zg zK zL zM zP zR:ℤ}(d:(zA>=0))(j:(zB>=0))(r:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(i:bZIs zD zA)(c:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(e:bZNT zK zM)(k:bZCp zM zA zD zB)(f:bZDs zD zg zA zR zM zB)(l:bZHx zK zR zL)(m:bZA8 zM zR zL zD zg zA)(n:cH41 zK zA zM zR zL)(g:bZCc zP zD zg zB)(o:bZAm zg zB zP zD)(p:bZEk zP zg zR zD zM zA)(q:cH23 zR zL zB)(h:cH21 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let x:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let z:ℤ:=(max (x) (0));let aa:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((zg)/2)
 exact @uCkc zA zB zD zK zL zM zP zR x y zg z aa
  om228
  om333
  om436
  om245
  om96
  om0
  d
  (om446 i)
  (om445 c)
  (om303 c)
  (om371 e)
  (om633 f)
  (om86 g)
  (om372 h)
  (om217 b)
  (om169 b)
  (om824 a)
  (om825 a)
  (om826 a)
  om404
  om782
  om510
lemma uCkd{f c b t h g u i n e j p k r:ℤ}(w:0<=1+(-1)*j+f)(x:(0<=-1+j+(-1)*f\/0<=-2+j+(-1)*g))(S:bZCa p f j)(r3:0<=2+(-1)*k+2*b)(r4:bZJX k p b)(r5:bZEI r e c)(r6:bZAf e n)(r7:0<=c)(r8:0<=(-1)*g+2*b+2*e)(r9:bZPG b f)(y:bZN6 i b e g f)(z:bZIf i b e g f)(A:bZBf t g)(B:bZJx g k f b c)(D:bZAy u b r)(J:bZIB t g b e i h c f u n)(K:bZPd e c)(L:bZJC e c)(M:0<=2+2*g+i+(-32)*h)(N:bZQQ g i h)(U:0<=-1+f)(V:bZL8 n c)(aa:(0<=-2+(-1)*b+(-1)*e+(-5)*c+14*h\/0<=1+b+e+5*c+(-14)*h))(ab:bZMx h c)
 : False:=by
 exact Gap74.uci (jYn f c b t h g u i n e j p k r)
  (efY (l (q (a jVGa (v 0)))) (l (o (q (a jVDV jVj)) (q (a jVJ1 jVE)))) (l jV2y) (l (q (a jVQc jV7))) (l jVgJ) (l jVgK) jVXs jVBr (l (q (a jVS2 jV6))) jVIV (l (q (a (a (a jVXw jVC) (v 5)) (v 0)))) (l (q jV3B)) jVF0 jVf4 jVIT (l (q (a jV3C jVIj))) (l jV2i) (l jV2j) (l jVOB) (l jVMo) jVFj (l jV2k) (l (o (q (a (a (a jVM0 jVC) (m (-5) (v 1))) (m 14 (v 4)))) (q (a (a (a jVLt (v 9)) (m 5 (v 1))) (m (-14) (v 4)))))) (l jVXo))
  (d 5 (d 1 (d 21 (uAE 0x24656) (d 4 (d 22 (s 3 9 10 0x202d938a487276240409049) (jU 9605518 0x43e1ae89691ee8681c1ae96f31ac88488889)) (d 23 (uK2 0x9f718507800e7016f57) (jU 6361484 0x5f742cc8010c694893)))) (jU 9570573 0x11a9c8209b826c73f8c37924)) (d 21 (uAE 0x24656) (d 23 (uK2 0x9f718505800e7016f57) (d 4 (d 1 (jU 5312909 0x1f706ba002185744611) (jU 10651919 0x21f6b5c8d3102022c9beff6502613664)) (jU 6361484 0x5f742c168010c694893)))))
  (_6 w (_2 x S) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 y z) A (_2 B D) J (_2 K L) M (_2 N U) V (_2 aa ab)) (by decide +kernel)
lemma uDfK{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(d:(zB>=0))(s:(zD>=(-1)))(t:(zg>0))(u:(((2*zM)+1)>0))(i:bZE6 zM zD zg)(v:cH30 zM zD zg)(j:bZIs zD zA)(c:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(e:bZNT zK zM)(f:bZCp zM zA zD zB)(l:bZDs zD zg zA zR zM zB)(m:bZHx zK zR zL)(n:bZA8 zM zR zL zD zg zA)(o:cH41 zK zA zM zR zL)(g:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(h:cH21 zK zM zD zg zR zL zB zA zP)(b:bZOQ zg zB)(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let x:ℤ:=(min (1+zA) (2+zM));let y:ℤ:=(max (0) (2*zA+x));let aa:ℤ:=(min (y) (2+2*zD));let ab:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((zg)/2)
 exact @uCkd zA zB zD zK zL zM zP zR z zg x y aa ab
  om830
  om831
  om832
  (by clear*-;omega)
  om833
  om96
  om0
  d
  (om437 i)
  (om446 j)
  (om445 c)
  (om303 c)
  (om371 e)
  (om834 f)
  (om86 g)
  (om372 h)
  (om217 b)
  (om169 b)
  (om827 a)
  (om828 a)
  (om829 a)
  om435
  (by clear*-;omega)
  om510
lemma uCke{g j c m h e n i p f k:ℤ}(r:bZEI k f j)(s:bZAf f p)(w:0<=j)(x:0<=3*e+(-2)*c+(-2)*f)(y:bZPG c g)(z:bZIf i c f e g)(A:bZHD h j)(B:bZBf m e)(D:bZKL e i h c f g)(J:bZKy e i h c f g)(t:bZAy n c k)(u:bZIB m e c f i h j g n p)(v:bZOT e i h)
 : False:=by
 exact Gap74.uci (jYo g j c m h e n i p f k)
  (b 6 (b 3 jVXt (axB 3 (l jV2l) jVIV (l (q jV3B)))) (axF 6 jVf2 jVF0 (l (o (q (a (a jV2D jVC) jVAI)) (o jVOB jVOB))) (l (o jVMo (o jVMo jV1m))) jVXu (l (q (a jV3C jVIj))) (l (o (q (a (a (a jVAa jVAv) jVF) jVGw)) jVS8))))
  (d 8 Jq (d 8 JAH JAH))
  (_8 r (_2 s w) x (_2 y z) A (_2 B D) (_2 J t) (_2 u v)) (by decide +kernel)
lemma uDfL{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(b:(zB>=0))(s:(zD>=(-1)))(u:(zg>0))(v:(((2*zM)+1)>0))(w:bZE6 zM zD zg)(g:cH30 zM zD zg)(h:bZIs zD zA)(i:bZHh zR zD zg zM zA)(j:((32*zL)>((16*zB)+8)))(c:bZNT zK zM)(l:bZCp zM zA zD zB)(m:bZDs zD zg zA zR zM zB)(n:bZHx zK zR zL)(a:bZA8 zM zR zL zD zg zA)(o:cH41 zK zA zM zR zL)(d:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(e:cH21 zK zM zD zg zR zL zB zA zP)(t:(zg>((16*zB)+8)))(f:((((((2*zM)+1)+1)+zR)-(32*zL))≠0))
 : False:=by
 let y:ℤ:=(min (zg) (8+16*zB));let x:ℤ:=((zg)/2)
 exact @uCke zA zB zD zK zL zM zP zR x zg y
  om96
  om0
  b
  (om521 g)
  (om446 h)
  (om303 i)
  (om159 j)
  (om371 c)
  (om820 a)
  (om821 a)
  (om86 d)
  (om372 e)
  (om822 f)
private def bKM:=tree85 d (fun i=>[JAO,JAP,JAQ].getD i JAO) (fun i=>[(uDf),(uD),(uAN),(uOx),(uAr),(uB6),(s 3 6 13),(s 3 8 14),(uFI),(uDc),(s 4 9 14),(s 3 7 13),(uO),(s 4 10 12),((fun t=>jU (t%268435456) (t >>> 28))),(uCc),(uEg),(uBc),(uKC),(uL5),(uAZ),(uGn),(uBk),(uSN),(s 4 6 9),(s 4 9 11),(s 4 6 15),(uIZ),(uA),(s 4 5 5),(uBH),(s 5 6 4)].getD i (uDf)) (uDf) 6 2 5
lemma uCkf{c h f r m g B t j u i n e w x y A p z:ℤ}(D:0<=1+(-1)*w+c)(J:(0<=-1+w+(-1)*c\/0<=-2+w+(-1)*g))(r2:bZCa x c w)(r3:(0<=(-1)*x\/0<=(-1)*x+2*c+w))(r4:bZAt y x)(r5:bZJX y x f)(r6:bZKt f e g c j)(r7:bZOm f e g c j)(r8:bZBf A j)(r9:bZE0 A j)(K:bZMT r c g t m u)(L:bZJC p h)(M:bZEI p e h)(N:bZOS f e g c i)(S:0<=3+2*f+(-2)*e+g+(-2)*c+2*i)(U:bZBf z i)(V:0<=z)(aa:bZE0 z i)(ab:bZDj e n)(ac:bZAf e n)(ad:0<=c)(ae:0<=g)(af:bZPG f c)(ag:bZN6 t f e g c)(ah:bZIf t f e g c)(ai:bZBf r g)(aj:bZJx g y c f h)(ak:bZKk f e c t A h)(al:bZKu r c g t m u)(am:bZAy B f p)(an:bZIB r g f e t m h c B n)(ao:bZPF e h)(ap:0<=2+2*g+t+(-32)*m)(aq:bZQQ g t m)(ar:0<=(-1)*c)(au:bZBP f c)(av:(0<=1+p+2*f+g+(-1)*c+i+(-1)*z+(-32)*m\/0<=-2+(-1)*p+(-2)*f+(-1)*g+c+(-1)*i+z+32*m))(aw:bZDZ j i)(ax:(0<=1+3*f+(-3)*c+(-2)*j+2*i\/0<=-2+(-3)*f+3*c+2*j+(-2)*i))(ay:(0<=-4+p+2*e+c+(-2)*i+2*n+(-32)*m+(-1)*u\/0<=3+(-1)*p+(-2)*e+(-1)*c+2*i+(-2)*n+32*m+u))(az:bZBK A)(aA:(0<=-5+e+(-1)*c+(-8)*h+(-1)*n\/0<=4+(-1)*e+c+8*h+n))(aB:(0<=2+3*f+e+(-3)*g+p+16*h+2*r+(-16)*m+n\/0<=-3+(-3)*f+(-1)*e+3*g+(-1)*p+(-16)*h+(-2)*r+16*m+(-1)*n))(aC:bZCu i j)(aD:(0<=-17+2*c+(-3)*f+(-1)*e+2*g+j+(-1)*i+(-32)*h+(-1)*u\/0<=16+(-2)*c+3*f+e+(-2)*g+(-1)*j+i+32*h+u))(aE:(0<=-11+c+(-1)*f+e+(-1)*g+(-1)*j+(-1)*i+r+(-16)*h+(-1)*p+(-1)*n+16*m\/0<=10+(-1)*c+f+(-1)*e+g+j+i+(-1)*r+16*h+p+n+(-16)*m))(aF:(0<=(-2)*f+(-2)*e+g+2*c+2*j\/0<=-1+2*f+2*e+(-1)*g+(-2)*c+(-2)*j))(aG:(0<=7+f+(-1)*e+g+(-1)*c+(-1)*j+i+t+r+(-16)*m+(-1)*p+8*h\/0<=-8+(-1)*f+e+(-1)*g+c+j+(-1)*i+(-1)*t+(-1)*r+16*m+p+(-8)*h))(aH:(0<=-4+3*e+(-2)*g+c+(-2)*j+p+(-1)*i\/0<=3+(-3)*e+2*g+(-1)*c+2*j+(-1)*p+i))(aI:(0<=-2+c+(-1)*f+(-3)*h+2*m\/0<=1+(-1)*c+f+3*h+(-2)*m))(aJ:(0<=(-1)*c+2*e+(-1)*n+2*f+(-2)*g+8*h+(-1)*j+r\/0<=-1+c+(-2)*e+n+(-2)*f+2*g+(-8)*h+j+(-1)*r))(aK:(0<=-15+(-1)*f+(-2)*e+2*g+j+i+(-32)*h\/0<=14+f+2*e+(-2)*g+(-1)*j+(-1)*i+32*h))(aL:(0<=-17+(-2)*c+y+g+(-1)*f+(-32)*h\/0<=16+2*c+(-1)*y+(-1)*g+f+32*h))(aM:bZOq i j)(aN:(0<=-1+(-1)*f+2*e+(-1)*g+c+(-1)*i+(-1)*j\/0<=f+(-2)*e+g+(-1)*c+i+j))(aO:(0<=-1+(-1)*r+2*c+u+p+(-1)*e+2*n+f\/0<=r+(-2)*c+(-1)*u+(-1)*p+e+(-2)*n+(-1)*f))(aP:bZBC e n)(aQ:bZNH e c u)(aR:(0<=-2+2*e+(-1)*g+(-1)*j+(-1)*i\/0<=1+(-2)*e+g+j+i))(aS:(0<=-3+(-1)*c+(-1)*e+r+(-1)*u+n+(-8)*h\/0<=2+c+e+(-1)*r+u+(-1)*n+8*h))(aT:(0<=-3+(-1)*c+(-1)*t+f+e+(-1)*g+(-3)*h+2*m\/0<=2+c+t+(-1)*f+(-1)*e+g+3*h+(-2)*m))
 : False:=by
 exact Gap74.uci (jYH c h f r m g B t j u i n e w x y A p z)
  (b 30 (b 15 (b 7 (b 3 (ebD (q (a jVDk (v 0))) (o (q (a jVEt jVj)) (q (a jVJO jVE))) jV2E) (axB 4 jV2F (l (o (q (a jVM jVq)) (q (a jVOe jV8)))) (l (q jVnp)))) (b 11 (axC 7 (l (q jVn6)) (l (q (a jVc jVA))) (l jV1s) jVQC) (azC 11 jV1t jV1u (q jVoX) (q jVoY)))) (axN 15 (l jVnl) jVBo (l jV1v) jVgE jVP7 jVA9 jVLv jVIV jVgF jVgG jVF0 (l (q jVno)) (l jV1x) jVN9 (l (q (a jVN6 jVAo))))) (b 45 (axN 30 (l (q (a jV27 jVDm))) jVf8 (l jVOB) (l jVMo) jVE4 (l jV3A) (l (o (q (a (a (a (a (a (a jVIM jV7) (v 5)) jVj) jVB) jVn) jVF1)) (q (a (a (a (a (a (a jVeK jV8) jVE) (v 0)) jVD) jVZ) jVGw)))) (l jV3D) (l (o (q (a (a (a (a (k 1) jVC6) jVX4) jVAJ) jVAG)) (q (a (a (a (a jVAc jVDp) jVX5) jVAE) jVAA)))) (l (o (q (a (a (a (a (a (a (a jVBE jVT) jVAL) (v 0)) jVAA) jVAH) jVF1) jVC)) (q (a (a (a (a (a (a jVUw jVAP) jVj) jVAG) jVAD) jVGw) (v 9))))) jVJX (l (o (q (a (a (a (a jVBU jVI) jVj) jVHm) jVJ)) (q (a (a (a (a (k 4) jVN) (v 0)) jVEp) jVG)))) (l (o (q (a (a (a (a (a (a (a (a (k 2) jVC6) jVI) jVEm) jVT) jVDG) jVAr) jVKf) jVG)) (q (a (a (a (a (a (a (a (a jVAa jVDp) jVN) jVFw) jVg) jVC1) jVAV) jVKY) jVJ)))) (l (o (q (a jVEX jVA)) (q (a jVB (v 8))))) (l (o (q (a (a (a (a (a (a (a (a jVFn jVAI) jVDp) jVN) jVA8) (v 8)) jVD) jVX1) jVC)) (q (a (a (a (a (a (a (a (a (k 16) jVAN) jVC6) jVI) jVAv) jVA) jVB) jVGy) (v 9)))))) (azO 45 (o (q (a (a (a (a (a (a (a (a (a (a (a jVD4 (v 0)) jVH) jVI) jVE) jVA) jVD) (v 3)) jVC1) jVg) jVJ) jVKY)) (q (a (a (a (a (a (a (a (a (a (a (a jVD3 jVj) (v 2)) jVN) (v 5)) (v 8)) jVB) jVP) jVDG) jVT) jVG) jVKf))) (o (q (a jV1r jVAE)) (q jVn2)) (o (q (a (a (a (a (a (a (a (a (a (a (a (k 7) (v 2)) jVN) (v 5)) jVj) jVA) jVB) (v 7)) (v 3)) jVKf) jVg) jVEp)) (q (a (a (a (a (a (a (a (a (a (a (a jVBc jVH) jVI) jVE) (v 0)) (v 8)) jVD) jVF) jVP) jVKY) jVT) jVHm))) (o (q (a (a (a (a (a (a jVBE jVWQ) jVAv) (v 0)) jVAJ) jVT) jVD)) (q (a (a (a (a (a (a (k 3) jVWR) jVA8) jVj) jVAE) jVg) jVB))) (o (q (a (a (a jVXy jVH) jVDP) jVAu)) (q (a (a (a jVOl (v 2)) jVBF) jVAl))) (o (q (a (a (a (a (a (a (a jVj jVAL) jVJ) jV7) jVAv) jVEp) jVA) (v 3))) (q (a (a (a (a (a (a (a jVJw jVAP) jVG) jV8) jVA8) jVHm) (v 8)) jVP))) (o (q (a (a (a (a (a (a jVD2 jVH) jVAP) jVA8) (v 8)) jVB) jVX1)) (q (a (a (a (a (a (a jVC3 (v 2)) jVAL) jVAv) jVA) jVD) jVGy))) (o (q (a (a (a (a (a jVFn jVAN) jVM) (v 5)) jVH) jVX1)) (q (a (a (a (a (a (k 16) jVAI) jVo) jVE) (v 2)) jVGy))) jV2Q (o (q (a (a (a (a (a jVE9 jVAL) jVE) (v 0)) jVD) jVA)) (q (a (a (a (a (a (v 2) jVAP) (v 5)) jVj) jVB) (v 8)))) (o (q (a (a (a (a (a (a jVHV jVAI) (v 9)) jVT) jVN) jVAH) (v 2))) (q (a (a (a (a (a (a (v 3) jVAN) jVC) jVg) jVI) jVAD) jVH))) jV28 (o (q (a (a jVQc (v 0)) (v 9))) (q (a (a (a jVAa jVI) jVj) jVC))) (o (q (a (a (a (a jVAc jVAL) jVE) jVA) jVD)) (q (a (a (a (a (k 1) jVAP) (v 5)) (v 8)) jVB))) (o (q (a (a (a (a (a (a jVAa jVj) jVN) (v 3)) jVC) jVG) jVHm)) (q (a (a (a (a (a (a (k 2) (v 0)) jVI) jVP) (v 9)) jVJ) jVEp))) (o (q (a (a (a (a (a (a (a jVAa jVj) jVF) (v 2)) jVI) jVE) jVDP) jVAu)) (q (a (a (a (a (a (a (a (k 2) (v 0)) (v 7)) jVH) jVN) (v 5)) jVBF) jVAl))))))
  (d 1 (d 12 (uDf 0x3282b) (d 5 (d 35 (uD 0x1015b6) (d 3 (uAN 0xe081021) (d 36 (uOx 0x111383854010099060622501c4a2fb) (d 37 (uAr 0x41952527) (d 38 (uAr 0x80576567) (d 39 (bKM 0x1429092fa900d9ea56b16ae5e60364641101022c1622123728b0693dc51e1c84310810d1a333cbc175f626260d9444402020b032240a0e64eb07d5e8201018a3080a9c611c48880841a4f80a10a3428151760890210551c810285d470e0c6e4895608c4c8381c3f2259941021131549148e050de908808129424454224480b8285e15) (bKM 0xc173c15fbd86237a92e1e8000e652ce2b09bac8410506850efa3a45b02680dce5f7cbdb37372400178f3324dc934e6d58b20c42420153bca2e9da709d7a264001b619b217299c50537181466a3c2677d1c8f091d268cf890c0c5a580c7cf12930e5c411911141804a483077a439386ea04bea40367bde204e8688c98424c88905498169717a256743b878b36c7be1786b1906f7c4d18a69984e64228904904417d7f07cd5e4b3ec51114c0a135140bbba0e351291c20377f1086430188339e412513afec09ac0763f08b36bb71c201c077bf8d0d4683483b7e3186b581020509e08c99930620cdbc896fd700c1f52f64c5a353b73eb93dcd44000cc0cc8c08b9f04b38390d0704eefb3770e5d3b5c13091abd04db09ce13d896c91961883f5f83010682a34744489a408480820d538d66517c6e4de89381008293f84404ad47e6520c860c6ac0b4bab27382592aef860012488b8dfe5b962d9618310508856ef5230b84422011c810b0032a81540dc7c0231fb70104f2313fbc9dc80151c51fcf92e4554520e3241e123bae2c94097d4806cf990089804c8598a10d184209a41887b0953264089021039fe021d4e318c4710c62400a2140633a01e6f57f974347163a5581d32016b6828081082018e095df117edb1e75db88c5408554d313b8dd367e050080841890785ceffb79b6f0b50a8a3c48b794220c2241a0fbbd15121806008021a002210929406bb83cde4b))))))) (d 3 (s 4 5 5 0x11f4213) (d 35 (uD 0x1015b6) (uBH 0x203c4081120))))) (s 5 6 4 0xb33820))
  (_6 (_q D J r2) (_4 r3 r4 r5 r6) (_4 r7 r8 r9 K) (_4 L M N S) (_q U V aa) (_4 ab ac ad ae) (_4 af ag ah ai) (_4 aj ak al am) (_q an ao ap) (_4 aq ar au av) (_4 aw ax ay az) (_4 aA aB aC aD) (_4 aE aF aG aH) (_4 aI aJ aK aL) (_4 aM aN aO aP) (_4 aQ aR aS aT)) (by decide +kernel)
lemma uDfM{zA zB zD zg zK zL zM zP zR:ℤ}(c:(zA>=0))(m:(zB>=0))(s:(zD>=(-1)))(t:(zg>0))(k:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(l:bZIs zD zA)(b:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNT zK zM)(e:bZCp zM zA zD zB)(f:bZDs zD zg zA zR zM zB)(n:bZHx zK zR zL)(o:bZA8 zM zR zL zD zg zA)(g:cH41 zK zA zM zR zL)(h:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(i:cH21 zK zM zD zg zR zL zB zA zP)(j:(zg>((16*zB)+8)))(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA=0)))
 : False:=by
 let z:ℤ:=(min (1+zA) (2+zM));let aa:ℤ:=(max (0) (2*zA+z));let ad:ℤ:=(min (aa) (2+2*zD));let x:ℤ:=((2*zD+2*zg-zM-2*zA)/2);let ae:ℤ:=(max (x) (0));let ab:ℤ:=((1+zK-2*zA+2*zM+zR-32*zL)/2);let af:ℤ:=(min (zg) (8+16*zB));let y:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let ag:ℤ:=(max (y) (0));let ac:ℤ:=((zg)/2)
 exact @uCkf zA zB zD zK zL zM zP zR x ab y ac zg z aa ad ae af ag
  om830
  om831
  om832
  (by clear*-;omega)
  (by clear*-;omega)
  om833
  om228
  om333
  om436
  om245
  om300
  om218
  om96
  om440
  om529
  (by clear*-;omega)
  om626
  om627
  om2
  om0
  c
  (by clear*-k;omega)
  (om446 l)
  (om445 b)
  (om303 b)
  (om371 d)
  (om834 e)
  (om633 f)
  (om823 g)
  (om86 h)
  (om372 i)
  (om203 j)
  (om824 a)
  (om825 a)
  (om826 a)
  om404
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  om69
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
  (by clear*-;omega)
lemma uCkg{c h f t m g u i n w e j r s p:ℤ}(x:0<=1+(-1)*j+c)(y:(0<=-1+j+(-1)*c\/0<=-2+j+(-1)*g))(U:bZCa r c j)(r3:bZJX s r f)(r4:bZJC p h)(r5:bZEI p e h)(r6:bZOS f e g c n)(r7:0<=3+2*f+(-2)*e+g+(-2)*c+2*n)(r8:bZAf e w)(r9:0<=h)(z:0<=1+f)(A:bZPG f c)(B:bZN6 i f e g c)(D:bZIf i f e g c)(J:bZBf t g)(K:bZJx g s c f h)(L:bZAy u f p)(M:bZIB t g f e i m h c u w)(N:bZPF e h)(S:0<=2+2*g+i+(-32)*m)(V:bZQQ g i m)(aa:0<=-1+c)(ab:(0<=7+(-1)*e+n+16*h\/0<=-8+e+(-1)*n+(-16)*h))(ac:bZMx m h)
 : False:=by
 exact Gap74.uci (jYp c h f t m g u i n w e j r s p)
  (b 12 (b 6 (axB 2 (ebD (q (a jVHs (v 0))) (o (q (a jVHO jVj)) (q (a jVLa jVE))) (q (a (a jVI jVAN) jVJ))) jVoG jV2a) (axE 6 (l (q (a (a (a (a jVOA jVAG) jVE) jVAI) jVAJ))) (l (q (a (a (a (a (a (k 3) jV7) jVAA) (v 5)) jVAN) jVAE))) jVJu jVBr jVX6 jVIV)) (axK 12 jVf9 jVXx jVF0 (l (q jVoH)) jVX3 (l (q (a jV29 jVB9))) jVf5 (l jVOB) (l jVMo) jVFj (l (o (q (a (a (a (k 7) jVD) (v 8)) jVDG)) (q (a (a (a jVBc jVB) jVA) jVC1)))) (l jVXo)))
  (d 5 (uDE 0x7214) (d 1 (d 22 (d 23 (uK2 0x13ee121e0039c05ca57) (jU 6361483 0x2f87e168038c93923c57)) (d 23 (jU 9570700 0x10f82f49a309c000cc7e712c62b) (d 3 (jU 5312910 0x3e9ae1000430a6a4c211) (jU 6357259 0x5fc5a0063195293b)))) (jU 8456461 0x22003c0d227e55704812)))
  (_6 x (_2 y U) r3 (_2 r4 r5) r6 (_2 r7 r8) r9 (_2 z A) B (_2 D J) K (_2 L M) N (_2 S V) aa (_2 ab ac)) (by decide +kernel)
lemma uDfN{zA zB zD zg zK zL zM zP zR:ℤ}(k:(zA>=0))(c:(zB>=0))(g:(zD>=(-1)))(s:(zg>0))(t:(((2*zM)+1)>0))(u:bZE6 zM zD zg)(v:cH30 zM zD zg)(j:bZIs zD zA)(b:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNT zK zM)(e:bZCp zM zA zD zB)(l:bZDs zD zg zA zR zM zB)(m:bZHx zK zR zL)(n:bZA8 zM zR zL zD zg zA)(o:cH41 zK zA zM zR zL)(f:bZCc zP zD zg zB)(p:bZAm zg zB zP zD)(q:bZEk zP zg zR zD zM zA)(r:cH23 zR zL zB)(h:cH21 zK zM zD zg zR zL zB zA zP)(i:(zg>((16*zB)+8)))(a:(((((((2*zM)+1)+1)+zR)-(32*zL))=0)/\(zA>0)))
 : False:=by
 let x:ℤ:=(min (1+zA) (2+zM));let y:ℤ:=(max (0) (2*zA+x));let ab:ℤ:=(min (y) (2+2*zD));let ac:ℤ:=(min (zg) (8+16*zB));let z:ℤ:=((-2-2*zD+2*zg-zM+2*zA)/2);let aa:ℤ:=((zg)/2)
 exact @uCkg zA zB zD zK zL zM zP zR z aa zg x y ab ac
  om830
  om831
  om832
  om833
  om218
  om96
  om440
  om529
  om0
  c
  (om50 g)
  (om446 j)
  (om445 b)
  (om303 b)
  (om371 d)
  (om834 e)
  (om86 f)
  (om372 h)
  (om203 i)
  (om827 a)
  (om828 a)
  (om829 a)
  (by clear*-;omega)
  om510
lemma uBkU{zA zB zD zg zK zL zM zP zR:ℤ}(b:(zA>=0))(c:(zB>=0))(n:(zD>=(-1)))(p:(zg>0))(q:(((2*zM)+1)>0))(s:bZE6 zM zD zg)(t:cH30 zM zD zg)(u:bZIs zD zA)(v:bZHh zR zD zg zM zA)(w:((32*zL)>((16*zB)+8)))(d:bZNT zK zM)(e:bZCp zM zA zD zB)(f:bZDs zD zg zA zR zM zB)(g:bZHx zK zR zL)(h:bZA8 zM zR zL zD zg zA)(i:cH41 zK zA zM zR zL)(j:bZCc zP zD zg zB)(k:bZAm zg zB zP zD)(l:bZEk zP zg zR zD zM zA)(m:cH23 zR zL zB)(o:cH21 zK zM zD zg zR zL zB zA zP)
 : False:=by rcases lt_trichotomy zg (16*zB+8) with r|r|r;{by_cases test:((((((2*zM)+1)+1)+zR)-(32*zL))≠0);{exact uDfF b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDfG b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDfH b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+1)+zR)-(32*zL))≠0);{exact uDfI b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDfJ b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDfK b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}};{by_cases test:((((((2*zM)+1)+1)+zR)-(32*zL))≠0);{exact uDfL b c n p q s t u v w d e f g h i j k l m o r test};by_cases a:zA=0;{exact uDfM b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test;omega)};{exact uDfN b c n p q s t u v w d e f g h i j k l m o r (by clear*-a test b;omega)}}
lemma uCbz{zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zexc zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zsec zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)(r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))(j:(za>=0))(s:(zh>=(-zi)))(c:bZMf za zh zo zy)(b:bZLj zth zo zg)(r9:(zm>=0))(g:bZP0 zm zth)(i:bZGL zm zi zk)(B:bZGV zl zm zth zi)(D:(zy>=0))(J:(zy<=1))(K:(zF>=0))(L:(zF<=1))(ae:(zzd>=0))(a:bZPj zo zd zF)(l:bZLj zQ zd zg1)(M:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))(af:bZF4 zm zth zi za zR)(ag:bZDU zo zg za zR zth zm zQ)(ah:bZCT zpi za zi zm ze zh)(ai:bZD0 zpi zT)(aj:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))(ak:(zg>=0))(al:(zg1>=0))(z:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))(am:((zl%2)=zF))(m:bZMG zT zk zi)(an:bZLd zpi ze zR)(d:bZFe zo zg za zR zth zm ze zi zQ)(ao:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))(ap:(zyy>=0))(N:bZE9 zg zyy)(e:bZGH zX zk zH za zR)(A:bZGE zY zo zg zl za zR)(S:bZHl zU zo zg zT za zR)(n:bZNm zZz zo zg zyy za zR)(U:bZBu zX zY)(o:bZBh zU zZz zY)(p:(zexc>=0))(q:(((ze=1)/\(zi=0)/\(zH=0)/\(za>0))->(zexc>=1)))(V:bZE9 zg1 zzd)(aq:(zd<=zP))(ar:((zP+zd)>=0))(au:(((zP+zd)%2)=0))(f:bZGv zg zi zR zth zm zh zP)(r:bZOf zd zg zg1 zP)(av:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))(t:(((zX+zU)%2)=0))(aw:((((zg-zyy)-zZz)-(zX%2))<=zv))(ax:((((((zg-zyy)-zZz)+zY)-zX)-(zY%2))<=zv))(u:cH27 zg zyy zv)(ay:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(aA:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(4*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(aB:(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*(za%2)))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))>=0))(aC:((((((((((((((17*zk)-(3*zl))-(19*zs))+(4*za))+(7*zd))+(1*zo))-(4*(za%2)))+(60*zi))-(8*zb))+(8*zyy))+(1*zP))-(1*zR))+(4*zv))>=0))(aD:(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*(za%2)))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))>=0))(aE:(((((((((((((161*zk)-(26*zl))-(188*zs))+(42*za))+(86*zd))-(42*(za%2)))+(568*zi))-(68*zb))+(68*zyy))+(18*zP))-(6*zR))+(34*zv))>=0))(aF:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*(za%2)))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))>=0))(aG:((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*(za%2)))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))>=0))(v:bZBU zP zd zg zzd zg1 zyy)(aa:bZJl zzd zR zg1 zT zs)(ab:(((zR-zT)%32)=0))(aH:((zg1%8)=0))(aI:((zzd%8)=0))(w:((zg1-(zg1%16))<=zsec))(ac:bZBe ze za zh zo zyy zg)(ad:bZCb ze zo zd zzd zg1)(aJ:(zsec>=(max (((zg1-zzd)-((zg1-zzd)%16))+(2*zzd)) (((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%16))+(2*zzd)))))(aK:(zs=(max 0 (-zoPhi2))))(aL:bZCU zzd zR zg1 zT zoPhi2)(aM:bZBv zl zo zzd zyy zT zP zd zoPhi2)(aN:bZAe zl zo zg1 zzd zg zyy zR zP zd zoPhi2)(aO:((((zoPhi2-zT)-zzd)%8)=0))(aP:(zsec>=((((zoPhi2-zT)-zzd)-(((zoPhi2-zT)-zzd)%16))+(2*zzd))))(y:((zd+(2*zzd))>=(-zi)))(aQ:(((ze+zo)+(2*zyy))>=0))(k:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))(no:(((((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(3*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(4*zyy))+(1*zP))+((-1)*zR))+(2*zH))+(2*zv))+(2*zexc))+(2*zsec))<0)(ht:zs>0/\3*zm>2*zth/\zg1>0/\zR-zT>zg1/\zg>0/\zg1%16=8)
 : False:=by
 rcases ht with ⟨ps,dist,pg1,high,pg,bbit⟩;have mp:0<zm:=by clear*-g dist;omega
 have aR:2*zR=zth-zm-zi-za:=by clear*-M dist;omega
 have dy:zyy=0:=by clear*-N pg;omega
 have dz:zzd=0:=by clear*-V pg1;omega
 have SE:zs= -zT-zg1:=by clear*-aa high ps dz;omega
 have rK:zk=2*(zk/2):=by clear*-e;omega
 have rJ:zR-zT=32*((zR-zT)/32):=by clear*-ab;omega
 have rB:zg1=16*(zg1/16)+8:=by clear*-bbit;omega
 have Hn:0<=zH:=by unfold uev at st;clear*-st;omega
 have aV:0<zX:=by clear*-e aR dist Hn i;omega
 have YE:zY=0:=by clear*-A aR dist b B U aV;omega
 have LE:zl=2*zm+2*zi-zth:=by clear*-A aR YE b;omega
 have UE:zU=zm+zi+zT:=by clear*-S aR b;omega
 have aT:(ze=0/\zi=0)\/(ze=1/\zi=0)\/(ze=1/\zi=1):=by unfold uev at st;clear*-st;omega
 have fE:zF=ze:=by
  have ft:=z;clear*-ft K L aT pg1 ad dz a;split_ifs at ft <;> omega
 have yE:zy=ze:=by
  have ft:=z;clear*-ft D J aT pg ac dy c;split_ifs at ft <;> omega
 have aU (x:ℤ):(max 0 x+1)/2=max ((x+1)/2) 0:=by
  clear*-x;obtain h|h:=le_total 0 x
  .rw[max_eq_right h];omega
  .rw[max_eq_left h];omega
 unfold bZFe at d;unfold bZGv at f;rw[aU] at d f;have aS:za%2=0\/za%2=1:=by clear*-;omega
 rcases aT with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 .rcases aS with az|az
  .have rA:za=2*(za/2)+0:=by clear*-az;omega
   have rM:zm=2*(zm/2)+0:=by clear*-rA aR b a fE;omega
   exact uBkO (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
    (by clear*-j;omega)
    (by clear*-pg1;omega)
    (by clear*-y dz;omega)
    (by clear*-pg;omega)
    (by clear*-mp rM;omega)
    (by clear*-rM g b a fE;omega)
    (by clear*-rM dist b a fE;omega)
    (by clear*-s c a yE fE rA;omega)
    (by clear*-aR b a fE rM rA;omega)
    (by clear*-rJ high rB;omega)
    (by clear*-rK i rM;omega)
    (by clear*-k mp dy a fE rA rM rB;omega)
    (by clear*-d l b a fE rA rM rB;omega)
    (by clear*-m rJ rK;omega)
    (by clear*-o YE UE n dy rA rM a fE rJ;omega)
    (by clear*-t UE e rK rA rM rJ;omega)
    (by clear*-r rB;omega)
    (by clear*-v rB dy dz;omega)
    (by clear*-f rA b c a yE fE rM;omega)
    (by clear*-ps SE rJ rB;omega)
    (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn ;omega)
  .have rA:za=2*(za/2)+1:=by clear*-az;omega
   have rM:zm=2*(zm/2)+1:=by clear*-rA aR b a fE;omega
   exact uBkP (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
    (by clear*-j;omega)
    (by clear*-pg1;omega)
    (by clear*-y dz;omega)
    (by clear*-pg;omega)
    (by clear*-mp rM;omega)
    (by clear*-rM g b a fE;omega)
    (by clear*-rM dist b a fE;omega)
    (by clear*-s c a yE fE rA;omega)
    (by clear*-aR b a fE rM rA;omega)
    (by clear*-rJ high rB;omega)
    (by clear*-rK i rM;omega)
    (by clear*-k mp dy a fE rA rM rB;omega)
    (by clear*-d l b a fE rA rM rB;omega)
    (by clear*-m rJ rK;omega)
    (by clear*-o YE UE n dy rA rM a fE rJ;omega)
    (by clear*-t UE e rK rA rM rJ;omega)
    (by clear*-r rB;omega)
    (by clear*-v rB dy dz;omega)
    (by clear*-f rA b c a yE fE rM;omega)
    (by clear*-ps SE rJ rB;omega)
    (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn ;omega)
 .rcases aS with az|az
  .have rA:za=2*(za/2)+0:=by clear*-az;omega
   have rM:zm=2*(zm/2)+1:=by clear*-rA aR b a fE;omega
   by_cases rc:za>0
   .exact uBkR (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
     (by clear*-j;omega)
     (by clear*-pg1;omega)
     (by clear*-y dz;omega)
     (by clear*-pg;omega)
     (by clear*-mp rM;omega)
     (by clear*-rM g b a fE;omega)
     (by clear*-rM dist b a fE;omega)
     (by clear*-s c a yE fE rA;omega)
     (by clear*-aR b a fE rM rA;omega)
     (by clear*-rJ high rB;omega)
     (by clear*-rK i rM;omega)
     (by clear*-k mp dy a fE rA rM rB;omega)
     (by clear*-d l b a fE rA rM rB;omega)
     (by clear*-m rJ rK;omega)
     (by clear*-o YE UE n dy rA rM a fE rJ;omega)
     (by clear*-t UE e rK rA rM rJ;omega)
     (by clear*-r rB;omega)
     (by clear*-v rB dy dz;omega)
     (by clear*-f rA b c a yE fE rM;omega)
     (by clear*-ps SE rJ rB;omega)
     (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn rc;omega)
     (by clear*-rA rc;omega)
   .exact uBkQ (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
     (by clear*-j;omega)
     (by clear*-pg1;omega)
     (by clear*-y dz;omega)
     (by clear*-pg;omega)
     (by clear*-mp rM;omega)
     (by clear*-rM g b a fE;omega)
     (by clear*-rM dist b a fE;omega)
     (by clear*-s c a yE fE rA;omega)
     (by clear*-aR b a fE rM rA;omega)
     (by clear*-rJ high rB;omega)
     (by clear*-rK i rM;omega)
     (by clear*-k mp dy a fE rA rM rB;omega)
     (by clear*-d l b a fE rA rM rB;omega)
     (by clear*-m rJ rK;omega)
     (by clear*-o YE UE n dy rA rM a fE rJ;omega)
     (by clear*-t UE e rK rA rM rJ;omega)
     (by clear*-r rB;omega)
     (by clear*-v rB dy dz;omega)
     (by clear*-f rA b c a yE fE rM;omega)
     (by clear*-ps SE rJ rB;omega)
     (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn rc;omega)
     (by clear*-rA rc;omega)
  .have rA:za=2*(za/2)+1:=by clear*-az;omega
   have rM:zm=2*(zm/2)+0:=by clear*-rA aR b a fE;omega
   have rc:za>0:=by clear*-az j;omega
   exact uBkS (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
    (by clear*-j;omega)
    (by clear*-pg1;omega)
    (by clear*-y dz;omega)
    (by clear*-pg;omega)
    (by clear*-mp rM;omega)
    (by clear*-rM g b a fE;omega)
    (by clear*-rM dist b a fE;omega)
    (by clear*-s c a yE fE rA;omega)
    (by clear*-aR b a fE rM rA;omega)
    (by clear*-rJ high rB;omega)
    (by clear*-rK i rM;omega)
    (by clear*-k mp dy a fE rA rM rB;omega)
    (by clear*-d l b a fE rA rM rB;omega)
    (by clear*-m rJ rK;omega)
    (by clear*-o YE UE n dy rA rM a fE rJ;omega)
    (by clear*-t UE e rK rA rM rJ;omega)
    (by clear*-r rB;omega)
    (by clear*-v rB dy dz;omega)
    (by clear*-f rA b c a yE fE rM;omega)
    (by clear*-ps SE rJ rB;omega)
    (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn rc;omega)
    (by clear*-rA rc;omega)
 .rcases aS with az|az
  .have rA:za=2*(za/2)+0:=by clear*-az;omega
   have rM:zm=2*(zm/2)+0:=by clear*-rA aR b a fE;omega
   exact uBkT (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
    (by clear*-j;omega)
    (by clear*-pg1;omega)
    (by clear*-y dz;omega)
    (by clear*-pg;omega)
    (by clear*-mp rM;omega)
    (by clear*-rM g b a fE;omega)
    (by clear*-rM dist b a fE;omega)
    (by clear*-s c a yE fE rA;omega)
    (by clear*-aR b a fE rM rA;omega)
    (by clear*-rJ high rB;omega)
    (by clear*-rK i rM;omega)
    (by clear*-k mp dy a fE rA rM rB;omega)
    (by clear*-d l b a fE rA rM rB;omega)
    (by clear*-m rJ rK;omega)
    (by clear*-o YE UE n dy rA rM a fE rJ;omega)
    (by clear*-t UE e rK rA rM rJ;omega)
    (by clear*-r rB;omega)
    (by clear*-v rB dy dz;omega)
    (by clear*-f rA b c a yE fE rM;omega)
    (by clear*-ps SE rJ rB;omega)
    (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn ;omega)
  .have rA:za=2*(za/2)+1:=by clear*-az;omega
   have rM:zm=2*(zm/2)+1:=by clear*-rA aR b a fE;omega
   exact uBkU (zA:=za/2) (zB:=zg1/16) (zD:=zd) (zg:=zg) (zK:=zk/2) (zL:=(zR-zT)/32) (zM:=zm/2) (zP:=zP) (zR:=zR)
    (by clear*-j;omega)
    (by clear*-pg1;omega)
    (by clear*-y dz;omega)
    (by clear*-pg;omega)
    (by clear*-mp rM;omega)
    (by clear*-rM g b a fE;omega)
    (by clear*-rM dist b a fE;omega)
    (by clear*-s c a yE fE rA;omega)
    (by clear*-aR b a fE rM rA;omega)
    (by clear*-rJ high rB;omega)
    (by clear*-rK i rM;omega)
    (by clear*-k mp dy a fE rA rM rB;omega)
    (by clear*-d l b a fE rA rM rB;omega)
    (by clear*-m rJ rK;omega)
    (by clear*-o YE UE n dy rA rM a fE rJ;omega)
    (by clear*-t UE e rK rA rM rJ;omega)
    (by clear*-r rB;omega)
    (by clear*-v rB dy dz;omega)
    (by clear*-f rA b c a yE fE rM;omega)
    (by clear*-ps SE rJ rB;omega)
    (by clear*-no rK rM rA rB rJ SE LE dy b a fE u w p q Hn ;omega)
lemma uBcc{zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zexc zg zg1 zh zi zk zl zm zo zoPhi2 zpi zs zsec zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)(r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))(r5:(za>=0))(r6:(zh>=(-zi)))(r7:bZMf za zh zo zy)(c:bZLj zth zo zg)(r9:(zm>=0))(h:bZP0 zm zth)(j:bZGL zm zi zk)(k:bZGV zl zm zth zi)(l:(zy>=0))(m:(zy<=1))(n:(zF>=0))(o:(zF<=1))(p:(zzd>=0))(a:bZPj zo zd zF)(q:bZLj zQ zd zg1)(r:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))(s:bZF4 zm zth zi za zR)(t:bZDU zo zg za zR zth zm zQ)(v:bZCT zpi za zi zm ze zh)(w:bZD0 zpi zT)(x:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))(y:(zg>=0))(z:(zg1>=0))(A:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))(b:((zl%2)=zF))(B:bZMG zT zk zi)(D:bZLd zpi ze zR)(J:bZFe zo zg za zR zth zm ze zi zQ)(K:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))(L:(zyy>=0))(M:bZE9 zg zyy)(e:bZGH zX zk zH za zR)(N:bZGE zY zo zg zl za zR)(S:bZHl zU zo zg zT za zR)(U:bZNm zZz zo zg zyy za zR)(V:bZBu zX zY)(aa:bZBh zU zZz zY)(ab:(zexc>=0))(aI:(((ze=1)/\(zi=0)/\(zH=0)/\(za>0))->(zexc>=1)))(ac:bZE9 zg1 zzd)(ad:(zd<=zP))(ae:((zP+zd)>=0))(af:(((zP+zd)%2)=0))(ag:bZGv zg zi zR zth zm zh zP)(ah:bZOf zd zg zg1 zP)(ai:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0))(aJ:(((zX+zU)%2)=0))(aj:((((zg-zyy)-zZz)-(zX%2))<=zv))(ak:((((((zg-zyy)-zZz)+zY)-zX)-(zY%2))<=zv))(al:cH27 zg zyy zv)(am:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(an:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-(za%2))+(16*zi))-(4*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(ao:(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*(za%2)))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))>=0))(ap:((((((((((((((17*zk)-(3*zl))-(19*zs))+(4*za))+(7*zd))+(1*zo))-(4*(za%2)))+(60*zi))-(8*zb))+(8*zyy))+(1*zP))-(1*zR))+(4*zv))>=0))(aq:(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*(za%2)))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))>=0))(ar:(((((((((((((161*zk)-(26*zl))-(188*zs))+(42*za))+(86*zd))-(42*(za%2)))+(568*zi))-(68*zb))+(68*zyy))+(18*zP))-(6*zR))+(34*zv))>=0))(au:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*(za%2)))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))>=0))(av:((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*(za%2)))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))>=0))(aw:bZBU zP zd zg zzd zg1 zyy)(ax:bZJl zzd zR zg1 zT zs)(f:(((zR-zT)%32)=0))(d:((zg1%8)=0))(g:((zzd%8)=0))(ay:((zg1-(zg1%16))<=zsec))(aK:bZBe ze za zh zo zyy zg)(aL:bZCb ze zo zd zzd zg1)(az:(zsec>=(max (((zg1-zzd)-((zg1-zzd)%16))+(2*zzd)) (((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%16))+(2*zzd)))))(aA:(zs=(max 0 (-zoPhi2))))(aB:bZCU zzd zR zg1 zT zoPhi2)(aC:bZBv zl zo zzd zyy zT zP zd zoPhi2)(aD:bZAe zl zo zg1 zzd zg zyy zR zP zd zoPhi2)(aE:((((zoPhi2-zT)-zzd)%8)=0))(aF:(zsec>=((((zoPhi2-zT)-zzd)-(((zoPhi2-zT)-zzd)%16))+(2*zzd))))(aG:((zd+(2*zzd))>=(-zi)))(aH:(((ze+zo)+(2*zyy))>=0))(i:((zm>0)->(((((((2*(zd+(2*((zg1-zzd)+zzd))))+(2*zyy))+za)+ze)-zi)-zm)>=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy))))))
 : 0<=(((((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(3*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(4*zyy))+(1*zP))+((-1)*zR))+(2*zH))+(2*zv))+(2*zexc))+(2*zsec)):=by
 by_contra! no
 by_cases ht:zs>0/\3*zm>2*zth/\zg1>0/\zR-zT>zg1/\zg>0/\zg1%16=8
 .exact uCbz st r4 r5 r6 r7 c r9 h j k l m n o p a q r s t v w x y z A b B D J K L M e N S U V aa ab aI ac ad ae af ag ah ai aJ aj ak al am an ao ap aq ar au av aw ax f d g ay aK aL az aA aB aC aD aE aF aG aH i no ht
 let zaz:ℤ:=za%2;let zM:ℤ:=zm/2;let zC:ℤ:=zm%2;let zA:ℤ:=za/2;let zK:ℤ:=zk/2;let zL:ℤ:=zl/2;let zrp:ℤ:=(zP+zd)/2;let zJ:ℤ:=(zR-zT)/32;let zgg:ℤ:=zg1/16;let zpf:ℤ:=zg1/8%2;let zzm:ℤ:=zzd/8;let zph:ℤ:=(zoPhi2-zT-zzd)/8;have aU:(za%2)=zaz:=by clear*-;omega
 have aX:((zm+1)/2)=(zM+zC):=by clear*-;omega
 have a4:(zg1%16)=(8*zpf):=by clear*-d;omega
 have aZ:zX=(zK+2*zH-za-2*zR):=by clear*-e;omega
 have a0:zY=(zd+zg-zL-za-2*zR):=by clear*-N a b;omega
 have a5:zU=(zth+zT-za-2*zR):=by clear*-S c;omega
 have a1:zZz=(zo+zg+zyy-za-zR):=by clear*-U;omega
 have a2:zQ=(zd+2*zg1):=by clear*-q;omega
 have a3:zh=(2*zo+zy-za):=by clear*-r7;omega
 have aW:zth=(zo+2*zg):=by clear*-c;omega
 have aN:zo=(2*zd+zF):=by clear*-a;omega
 have aS:zk=(2*zK):=by clear*-e;omega
 have aM:za=(2*zA+zaz):=by clear*-;omega
 have aR:zl=(2*zL+zF):=by clear*-b;omega
 have aP:zP=(2*zrp-zd):=by clear*-af;omega
 have aO:zR=(zT+32*zJ):=by clear*-f;omega
 have aQ:zg1=(8*zpf+16*zgg):=by clear*-d;omega
 have aT:zzd=(8*zzm):=by clear*-g;omega
 have aY:zoPhi2=(zT+8*zzm+8*zph):=by clear*-g aE;omega
 have aV:zm=(2*zM+zC):=by clear*-;omega
 exact uBi4 (zA:=zA) (zC:=zC) (zF:=zF) (zH:=zH) (zJ:=zJ) (zK:=zK) (zL:=zL) (zM:=zM) (zT:=zT) (zaz:=zaz) (zb:=zb) (zd:=zd) (ze:=ze) (zexc:=zexc) (zg:=zg) (zgg:=zgg) (zi:=zi) (zpf:=zpf) (zph:=zph) (zpi:=zpi) (zrp:=zrp) (zs:=zs) (zsec:=zsec) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzm:=zzm) st (by clear*-;omega) (by clear*-;omega) (by clear*-;omega)
  (by have u:=r5;rw[aM] at u;exact u)
  (by have u:=r6;rw[a3,aN,aM] at u;exact u)
  (by have u:=r9;rw[aV] at u;exact u)
  (by have u:=h;unfold bZP0 at u;rw[aW,aN,aV] at u;exact u)
  (by have u:=j;unfold bZGL at u;rw[aX,aS] at u;exact u)
  (by have u:=k;unfold bZGV at u;rw[aW,aN,aR,aV] at u;exact u)
  l
  m
  n
  o
  (by have u:=p;rw[aT] at u;exact u)
  (by have u:=r;rw[aX,aW,aN,aM,aO,aV] at u;exact u)
  (by have u:=s;unfold bZF4 at u;rw[aX,aW,aN,aM,aO,aV] at u;exact u)
  (by have u:=t;unfold bZDU at u;rw[aX,a2,aW,aN,aM,aO,aQ] at u;exact u)
  (by have u:=v;unfold bZCT at u;rw[a3,aN,aM,aV] at u;exact u)
  w
  (by have u:=x;rw[aO,aQ,aT] at u;exact u)
  y
  (by have u:=z;rw[aQ] at u;exact u)
  (by have u:=A;rw[aQ] at u;exact u)
  (by have u:=b;rw[aR] at u;exact u)
  (by have u:=B;unfold bZMG at u;rw[aS] at u;exact u)
  (by have u:=D;unfold bZLd at u;rw[aO] at u;exact u)
  (by have u:=J;unfold bZFe at u;rw[aX,a2,aW,aN,aM,aO,aQ] at u;exact u)
  (by have u:=K;rw[a2,aM,aQ,aV] at u;exact u)
  L
  M
  (by have u:=V;unfold bZBu at u;rw[aZ,a0,aM,aO] at u;exact u)
  (by have u:=aa;unfold bZBh at u;rw[a0,a5,a1,aW,aN,aM,aO] at u;exact u)
  ab
  (by have u:=ac;unfold bZE9 at u;rw[aQ,aT] at u;exact u)
  (by have u:=ad;rw[aP] at u;exact u)
  (by have u:=ae;rw[aP] at u;exact u)
  (by have u:=ag;unfold bZGv at u;rw[aX,a3,aW,aN,aM,aP,aO] at u;exact u)
  (by have u:=ah;unfold bZOf at u;rw[aP,aQ] at u;exact u)
  (by have u:=ai;rw[aU,aN,aS,aM,aR,aP] at u;exact u)
  (by have u:=aj;rw[aZ,a1,aN,aM,aO] at u;exact u)
  (by have u:=ak;rw[aZ,a0,a1,aN,aM,aO] at u;exact u)
  al
  (by have u:=am;rw[aU,aN,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=an;rw[aU,aN,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=ao;rw[aU,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=ap;rw[aU,aN,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=aq;rw[aU,aN,aS,aM,aR,aO] at u;exact u)
  (by have u:=ar;rw[aU,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=au;rw[aU,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=av;rw[aU,aN,aS,aM,aR,aP,aO] at u;exact u)
  (by have u:=aw;unfold bZBU at u;rw[aP,aQ,aT] at u;exact u)
  (by have u:=ax;unfold bZJl at u;rw[aO,aQ,aT] at u;exact u)
  (by have u:=ay;rw[a4,aQ] at u;exact u)
  (by have u:=az;rw[aQ,aT] at u;exact u)
  (by have u:=aA;rw[aY] at u;exact u)
  (by have u:=aB;unfold bZCU at u;rw[aO,aQ,aT,aY] at u;exact u)
  (by have u:=aC;unfold bZBv at u;rw[aN,aR,aP,aT,aY] at u;exact u)
  (by have u:=aD;unfold bZAe at u;rw[aN,aR,aP,aO,aQ,aT,aY] at u;exact u)
  (by have u:=aF;rw[aT,aY] at u;exact u)
  (by have u:=aG;rw[aT] at u;exact u)
  (by have u:=aH;rw[aN] at u;exact u)
  (by have u:=i;rw[aX,aN,aM,aQ,aT,aV] at u;exact u)
  (by have u:=no;rw[aU,aN,aS,aM,aR,aP,aO] at u;exact u)
  (by intro hh;apply ht;clear*-hh a c f d;omega)
