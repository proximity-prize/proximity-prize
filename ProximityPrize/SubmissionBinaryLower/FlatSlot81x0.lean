import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max t:max => ((by clear * - h;omega):t)
local notation:max "Q1" h:max g:max t:max => ((by clear * - h g;omega):t)
local notation:max "Q2" h:max g:max i:max t:max => ((by clear * - h g i;omega):t)
local notation:max "Q3" h:max g:max i:max u:max t:max => ((by clear * - h g i u;omega):t)
local notation:max "Q4" h:max => (by clear * - h;omega)
local notation:max "Q5" h:max g:max => (by clear * - h g;omega)
local notation:max "Q6" h:max g:max i:max u:max v:max => (by clear * - h g i u v;omega)
local notation:max "Q7" h:max g:max i:max u:max v:max w:max => (by clear * - h g i u v w;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
namespace fII
open tW
set_option maxHeartbeats 44000000
set_option maxRecDepth 10000
private abbrev Z0:=Int.Internal.Linear.Expr.add
private abbrev Z1:=tW.jE.le
private abbrev Z2:=Int.Internal.Linear.Expr.num 0
private abbrev Z3:=Int.Internal.Linear.Expr.mulL
private abbrev Z4:=Int.Internal.Linear.Expr.neg
private abbrev Z5:=@Lean.RArray.leaf tW.jE
private abbrev Z6:=@Lean.RArray.branch tW.jE
private abbrev Z7:=Int.Internal.Linear.Expr.num
private abbrev Z8:=tW.jE.alt
private abbrev Z9:=Int.Internal.Linear.Expr.var 3
private abbrev Za:=Int.Internal.Linear.Expr.var 5
private abbrev Zb:=Int.Internal.Linear.Expr.var 4
private abbrev Zc:=Int.Internal.Linear.Expr.var 2
private abbrev Zd:=Int.Internal.Linear.Expr.var 0
private abbrev Ze:=Int.Internal.Linear.Expr.var 1
private abbrev Zf:=Int.Internal.Linear.Expr.var 10
private abbrev Zg:=Int.Internal.Linear.Expr.var 11
private abbrev Zh:=Int.Internal.Linear.Expr.var 9
private abbrev Zi:=Int.Internal.Linear.Expr.var 13
private abbrev Zj:=Int.Internal.Linear.Expr.var 6
private abbrev Zk:=Int.Internal.Linear.Expr.var 19
private abbrev Zl:=Int.Internal.Linear.Expr.var 21
private abbrev Zm:=Int.Internal.Linear.Expr.var 14
private abbrev Zn:=Int.Internal.Linear.Expr.var 16
private abbrev Zo:=Int.Internal.Linear.Expr.var 15
private abbrev Zp:=Int.Internal.Linear.Expr.var 17
private abbrev Ya:=Z7 (-1)
private abbrev Yb:=Z7 (-2)
private abbrev Yc:=Z3 2 Zi
private abbrev Yd:=Z3 2 Z9
private abbrev Ye:=Z3 (-2) Z9
private abbrev Yf:=Z3 (-2) Zg
private abbrev Yg:=Z3 (-2) Za
private abbrev Yh:=Z3 (-2) Zd
private abbrev Yi:=Z3 (-2) Zb
private abbrev Yj:=Z3 (-4) (.var 8)
private abbrev Yk:=Z0 (Z7 1) (Z4 Zf)
private abbrev Yl:=Z0 (Z7 1) (Z4 Zg)
private def VS:Lean.RArray jE:= (Z6 47 (Z6 23 (Z6 11 (Z6 5 (Z6 2 (Z6 1 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z4 Zc) Ye) (Z3 2 Zb))) (Z1 Z2 (Z0 (Z0 (Z0 (Z3 (-3) Z9) (Z3 2 Zb)) Za) Yf)))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z7 1) Zd) (Z3 2 Za))) (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z7 7) Zd) (Z3 4 Ze)) (Z3 6 Za)) (Z4 Zh)))))) (Z6 3 (Z5 (Z8 (Z1 Z2 (Z0 Ya Zk)) (Z1 Z2 (Z4 Zk)))) (Z6 4 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z4 Zd) Yg) (Z4 Zk))) (Z1 Z2 (Z4 Zk)))) (Z5 (Z8 (Z1 Z2 (Z0 Ya (.var 23))) (Z1 Z2 (Z4 (.var 23)))))))) (Z6 8 (Z6 6 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 1) Za)) (Z1 Z2 (Z0 Yb (Z4 Za))))) (Z6 7 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 1) (.var 22))) (Z1 Z2 (Z0 Yb (Z4 (.var 22)))))) (Z5 (Z8 (Z1 Z2 (Z0 Ya (.var 22))) (Z1 Z2 (Z4 (.var 22))))))) (Z6 9 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 1) Zl)) (Z1 Z2 (Z0 Yb (Z4 Zl))))) (Z6 10 (Z5 (Z8 (Z1 Z2 (Z0 (Z4 Zf) (Z3 2 Zl))) (Z1 Z2 (Z0 (Z0 Ya Zf) (Z4 Zn))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 Yh Z9) (Z3 (-5) Za)) (Z3 2 Zg))) (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 (Z4 Ze) (Z4 Zc)) (Z3 3 Z9)) (Z4 Zb)) (Z3 (-3) Za)) (Z3 2 Zg))))))))) (Z6 17 (Z6 14 (Z6 12 (Z5 (Z8 (Z1 Z2 (Z0 Ya Ze)) (Z1 Z2 (Z4 Ze)))) (Z6 13 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 3) Za)) (Z1 Z2 (Z0 (Z7 (-4)) (Z4 Za))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z7 2) Z9)) (Z1 Z2 (Z0 (Z7 (-3)) (Z4 Z9))))))) (Z6 15 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 4) (.var 26))) (Z1 Z2 (Z0 (Z7 (-5)) (Z4 (.var 26)))))) (Z6 16 (Z5 (Z8 (Z1 Z2 (Z0 Yb Zf)) (Z1 Z2 Yk))) (Z5 (Z8 (Z1 Z2 (Z0 (Z7 1) Z9)) (Z1 Z2 (Z0 Yb (Z4 Z9)))))))) (Z6 20 (Z6 18 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z3 2 Zd) (Z4 Zc)) (Z3 4 Za))) (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z3 2 Zd) Zc) (Z4 Zb)) (Z3 4 Za)) (Z4 Zh))))) (Z6 19 (Z5 (Z8 (Z1 Z2 (Z0 Ya (.var 25))) (Z1 Z2 (Z4 (.var 25))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 Yh (Z4 Zc)) Zb) (Z3 (-4) Za)) Zh)) (Z1 Z2 (Z0 (Z0 (Z3 (-2) Zc) Zb) Zh)))))) (Z6 21 (Z5 (Z8 (Z1 Z2 (Z0 Yb (.var 24))) (Z1 Z2 (Z0 (Z7 1) (Z4 (.var 24)))))) (Z6 22 (Z5 (Z8 (Z1 Z2 (Z0 Ya Zi)) (Z1 Z2 (Z4 Zi)))) (Z5 (Z8 (Z1 Z2 (Z0 (Z7 (-4)) Zd)) (Z1 Z2 (Z0 (Z7 3) (Z4 Zd)))))))))) (Z6 35 (Z6 29 (Z6 26 (Z6 24 (Z5 (Z8 (Z1 Z2 Z9) (Z1 Z2 (Z0 Ya (Z4 Z9))))) (Z6 25 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z4 Ze) (Z4 Zc)) Zb) Yg)) (Z1 Z2 (Z0 (Z0 (Z0 Zc Ye) Zb) (Z4 Zh))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z4 Ze) Z9) Yi) Za) Zf)) (Z1 Z2 (Z0 (Z0 Zf (Z4 Zg)) (Z4 Zm))))))) (Z6 27 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 Yh (Z4 Ze)) Ye) Yi) Yg) Yc)) (Z8 (Z1 Z2 (Z0 (Z0 (Z0 Yh (Z3 (-4) Z9)) (Z4 Zb)) Yc)) (Z1 Z2 (Z0 (Z0 (Z0 (Z3 (-2) Ze) (Z4 Zc)) (Z3 (-3) Zb)) Yc))))) (Z6 28 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 Yh Ze) Zc) Ye) Zb) Yg)) (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 Ze Zc) (Z3 (-3) Z9)) Zb) (Z3 3 Za)) Yf)))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 (Z3 2 Zd) (Z4 Ze)) (Z4 Zc)) Yd) (Z4 Zb)) (Z3 2 Za))) (Z1 Z2 (Z0 (Z0 (Z0 (Z3 2 Zd) (Z4 Z9)) (Z3 5 Za)) Yf))))))) (Z6 32 (Z6 30 (Z5 (Z8 (Z1 Z2 (Z0 Ya Zh)) (Z1 Z2 (Z4 Zh)))) (Z6 31 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 (-3)) Zc)) (Z1 Z2 (Z0 (Z7 2) (Z4 Zc))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z4 Ze) (Z3 (-2) Zc)) Yd) Yg) Zh)) (Z1 Z2 (Z0 (Z0 (Z0 (Z4 Zc) Yd) (Z4 Zb)) Zh)))))) (Z6 33 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 1) Zb)) (Z1 Z2 (Z0 Yb (Z4 Zb))))) (Z6 34 (Z5 (Z8 (Z1 Z2 (Z0 Yb (.var 25))) (Z1 Z2 (Z0 (Z7 1) (Z4 (.var 25)))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z4 Z9) Za) Zn) (Z3 (-2) (.var 27)))) (Z1 Z2 (Z0 (Z0 (Z0 Z9 Za) Zn) (Z3 (-2) (.var 26)))))))))) (Z6 41 (Z6 38 (Z6 36 (Z5 (Z8 (Z1 Z2 (.var 28)) (Z1 Z2 (Z0 Ya (Z4 (.var 28)))))) (Z6 37 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 Zc (Z4 Z9)) Za) Yf)) (Z1 Z2 (Z0 (Z0 Zc Yd) Yi)))) (Z5 (Z8 (Z1 Z2 (Z0 Yb Zg)) (Z1 Z2 Yl))))) (Z6 39 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 Ze (Z4 Z9)) (Z3 2 Zb)) (Z4 Za)) (Z4 Zf))) (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 Ze (Z4 Z9)) (Z3 2 Zb)) (Z4 Za)) (Z4 Zg)) (Z4 Zm))))) (Z6 40 (Z5 (Z8 (Z1 Z2 (Z0 (Z4 Zo) (Z3 2 (.var 23)))) (Z1 Z2 (Z0 (Z0 Ya Zo) (Z4 Zp))))) (Z5 (Z8 (Z1 Z2 (Z0 Ya Zd)) (Z1 Z2 (Z4 Zd))))))) (Z6 44 (Z6 42 (Z5 (Z8 (Z1 Z2 (Z0 (Z7 2) Zl)) (Z1 Z2 (Z0 (Z7 (-3)) (Z4 Zl))))) (Z6 43 (Z5 (Z8 (Z1 Z2 (Z0 Ya (.var 27))) (Z1 Z2 (Z4 (.var 27))))) (Z5 (Z8 (Z1 Z2 (Z0 (Z0 Yh Zc) (Z3 (-4) Za))) (Z1 Z2 (Z0 (Z0 (Z3 2 Zc) (Z4 Zb)) (Z4 Zh))))))) (Z6 45 (Z5 (Z8 (Z1 Z2 (Z0 (Z0 (Z0 (Z4 Zc) Z9) (Z4 Za)) (Z3 2 Zg))) (Z1 Z2 (Z0 (Z0 (Z0 (Z3 3 Z9) Yi) (Z4 Za)) (Z3 2 Zg))))) (Z6 46 (Z5 (Z1 Z2 Zd)) (Z5 (Z1 Z2 Ze)))))))) (Z6 71 (Z6 59 (Z6 53 (Z6 50 (Z6 48 (Z5 (Z1 Z2 Zj)) (Z6 49 (Z5 (Z1 Z2 (Z0 (Z7 1) (Z4 Zj)))) (Z5 (Z1 Z2 (.var 7))))) (Z6 51 (Z5 (Z1 Z2 (.var 8))) (Z6 52 (Z5 (Z1 Z2 (Z0 Zc (Z3 (-2) (.var 24))))) (Z5 (Z1 Z2 (Z0 (Z4 Zc) (Z3 2 (.var 24)))))))) (Z6 56 (Z6 54 (Z5 (Z1 Z2 (Z0 Zh (Z3 (-2) (.var 25))))) (Z6 55 (Z5 (Z1 Z2 (Z0 (Z4 Zh) (Z3 2 (.var 25))))) (Z5 (Z1 Z2 (Z0 (Z0 Zc (Z3 2 Zj)) Yj))))) (Z6 57 (Z5 (Z1 Z2 (Z0 (Z0 Z9 (Z3 3 Zj)) Yj))) (Z6 58 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 Zd (Z3 2 Zb)) (Z3 8 Zj)) (Z4 (.var 7))) (Z3 (-8) (.var 8))))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 Zb (Z3 4 Zj)) Yj) Zk))))))) (Z6 65 (Z6 62 (Z6 60 (Z5 (Z1 Z2 (Z0 (Z0 (Z7 2) (Z4 Zd)) (Z3 2 Ze)))) (Z6 61 (Z5 (Z1 Z2 (Z0 Zh (Z4 (.var 20))))) (Z5 (Z1 Z2 (Z0 (Z0 (Z7 4) Zc) (Z3 (-2) Zk)))))) (Z6 63 (Z5 (Z1 Z2 (Z0 (Z0 Zj (Z4 Zk)) (.var 20)))) (Z6 64 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z4 Ze) Yd) (Z3 2 Zf)) (Z3 (-2) Zi)))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 Ze Ye) (Z3 (-2) Zf)) Yc)))))) (Z6 68 (Z6 66 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z3 8 Zj) (Z4 (.var 7))) (Z3 (-8) (.var 8))) Zi))) (Z6 67 (Z5 (Z1 Z2 (Z0 (.var 12) (Z3 (-2) (.var 22))))) (Z5 (Z1 Z2 (Z0 Yl (.var 12)))))) (Z6 69 (Z5 (Z1 Z2 (Z0 Zn (Z3 (-2) Zl)))) (Z6 70 (Z5 (Z1 Z2 (Z0 Yk Zn))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 Ye Zb) (Z3 (-2) Zi)) (Z3 2 (.var 18)))))))))) (Z6 83 (Z6 77 (Z6 74 (Z6 72 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 Yd (Z4 Zb)) Yc) (Z3 (-2) (.var 18))))) (Z6 73 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z4 Ze) (Z3 (-3) Z9)) (Z4 Zb)) (Z3 5 Za)) (Z3 2 Zm)))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 Ze (Z3 3 Z9)) Zb) (Z3 (-5) Za)) (Z3 (-2) Zm)))))) (Z6 75 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 (Z0 (Z0 (Z4 Ze) Z9) Yi) Za) Zf) (.var 12)) Zm) (Z4 Zn)))) (Z6 76 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 (Z0 (Z0 (Z0 Ze (Z4 Z9)) (Z3 2 Zb)) (Z4 Za)) (Z4 Zf)) (Z4 (.var 12))) (Z4 Zm)) Zn))) (Z5 (Z1 Z2 (Z0 (Z0 (Z4 Zf) Zm) (Z3 2 Zo))))))) (Z6 80 (Z6 78 (Z5 (Z1 Z2 (Z0 (Z0 Zf (Z4 Zm)) (Z3 (-2) Zo)))) (Z6 79 (Z5 (Z1 Z2 (Z0 (Z0 Zd (Z3 2 Za)) Zk))) (Z5 (Z1 Z2 (Z0 Zd (Z3 (-2) (.var 20))))))) (Z6 81 (Z5 (Z1 Z2 (Z0 (Z0 (Z7 1) (Z4 Zd)) (Z3 2 (.var 20))))) (Z6 82 (Z5 (Z1 Z2 (Z0 Zf (Z3 (-2) Zl)))) (Z5 (Z1 Z2 (Z0 Yk (Z3 2 Zl)))))))) (Z6 89 (Z6 86 (Z6 84 (Z5 (Z1 Z2 (Z0 Yl (Z3 2 (.var 22))))) (Z6 85 (Z5 (Z1 Z2 (Z0 (Z0 (Z7 1) (Z4 Zo)) (Z3 2 (.var 23))))) (Z5 (Z1 Z2 (Z0 (.var 18) (Z3 (-2) (.var 26))))))) (Z6 87 (Z5 (Z1 Z2 (Z0 (Z0 (Z7 1) (Z4 (.var 18))) (Z3 2 (.var 26))))) (Z6 88 (Z5 (Z1 Z2 (Z0 (Z0 Zd Z9) (Z3 (-2) (.var 27))))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z7 1) (Z4 Zd)) (Z4 Z9)) (Z3 2 (.var 27)))))))) (Z6 92 (Z6 90 (Z5 (Z1 Z2 (Z0 Zp (Z3 (-2) (.var 23))))) (Z6 91 (Z5 (Z1 Z2 (Z0 (Z0 (Z7 1) (Z4 Zo)) Zp))) (Z5 (Z1 Z2 (Z0 Zp (Z3 (-2) (.var 28))))))) (Z6 93 (Z5 (Z1 Z2 (Z0 (Z4 Zp) (Z3 2 (.var 28))))) (Z6 94 (Z5 (Z1 Z2 (Z0 (Z0 (Z0 Zg (Z4 (.var 12))) (Z4 Zo)) Zp))) (Z5 (Z1 Z2 (Z0 (Z0 (Z0 (Z0 Ya Ye) Za) (Z3 (-5) Zj)) (Z4 Zp)))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x8029802880278026802580248023802280218020801f801e00a01022801d0002801c801b1040801a80198018009e103244ba2cba047e005a1c728017801680150cb010748014507c243a04028013247880120c14342a08220022149c3ca8801180100c20800f347e800e800d081424224c9c800c800b800a3084043228121092800900b0009c80080866002c281e8007185e2c004c7c187c18bc48ac5c08681c541018703c9880061c62083c0cbc2402049200142c1404800c1a287e800580048003580c800264428001580e44b42898800028324c06000660281418140a44b80c7014bc04762ca6509e0c2e507838926424086e4c0438986c54246a045c44bc704610003cb42064 0x5132124cc5ea06500000e24de4cb09500000f26625af047040ca718cc30b4830915aa04c622908d020020054c38c4bd0082e324d419bc9905802c2eec0698bd05802005684f987d07126f26584aacbb038c66185a418c7100001011584aacbb00000100d419b8990c84a91ac20b807700000502c0018417028161174649a8330793312d7823cc05000008194c2f8c710e08f12dd445b899008ba424d84aacbb00000d1fce4180770092662f503288010000000010329c630993a61f625ebcb50b81312cde5aa8990297a11fc849805b000000003823c4b70e08f301625ca065069032237456c045000008194c38c4bd00001c11e25cbcb500000e24d419bcb5040ca618463894bd000000003212d80d00926a0cde4cc4b5000000001032986100000000184aacbb030be41d465e845d07126a0cde5a809d0e08f12e5e5aa899000000001419b899000008194c308c71
  (pC 20598 26 0xc4a22231599f0249babeb6b60f61fed59891accc3926073ca0f86a0cb59ca44b6dce33312191401a134599e62cc2d831288814534d9999de27f5453479999de2646640a5923761299f862d4311be927c0efb76773691c4c844f8774a1c066ff95d6a597798b6c25791744c5d7ca2fcb744e22917f2aa406f9099c8800818c4a220514d3666677895ed870c5ce826ebbe9089ef53cee6973e586b333b48e57f5453479999de24d211844faa420a333d5311bf02fad83e4665f83a981f46e384c8fa32362a182769221a89e96bac26f8191e2234854e044522fe55480df213391004b959b8d844eab49bae1de9176c0f32b46e571c25267e5d52019116e4fa94334411711a66240cae66b6e7193894522e6f79078bbb1d433a67ea322dfaa2333950110c3de8441434c5213eeaae1f9557666637891eec236c2fea8a68f3333bc49285055ed86b4bf2c206cc97d70fb3d56d91a5c755796ccf11195746cb54849b0538ea7d7c6d02d4ccb5f2493a4424d9017d7c6d1aaa3f10a6a08984cef6f36bc4ce3480609faa29a3ccccef124a14157b61ad2fcb064beb87fd40aff8da058d91a6ab5cb667888caba365aa424d829c753ebe36816a665af9249d22126c80bebe368d551f88535044c2677b79b5e2671a40304ac8b5aeadb2062b2a025d69338228d8a888544c2778504e81190dc9ed20ce9f85330f4a3275aeb2a49e3133bc9318202c5d79694cfa473e154ce67d47e0934920231a76503de53314d002825acd4cb180adb9c616d718d1859033ed5b1858dcd3b1a28214791d11a617f5453479999de2526657491bb094cf822ec9809b73afb7201d71bded20e69fa2dcf8361849e45d02321b93da419d3f0a3372227c6638e652d81e51beab749e9822f864ae02fbbc7633399c59fe31b8d303a31dea763990c75d29845ec9ace736cceb53ef79ba5d8f9d3582c70aaed8becee48075c6f52405977c257d22ed81e665d8d94dce1278d34611157500ea48b74d325e80e7493e95bf32751b8c48c70aa464d88c7e91029ea6327e93c48ea177a131c0efb89b29f964d6739b666e6e68b44b004819f6231c04ffa84c163734ec6a16f2a1520c61580a338450be6482964f2917caab333329cc4c077327d2a10cd0ad1291006fa07e667183895c67088983c90559804e88edeb4e7219cc4b808a1e7ea8a68f3333bc492850546c54442a2613bc282c166804603a7621845725019d7408f5d593c512919288049ba829ee0b04301624e1589058373eada5010cc53409844adb993857587580afca2b904d38e78298535044ebb63b3bd85f683238d411d4b6fae5e90ff3aca4f8b695af3270a358c826b9b69489c5053f399d76fad7cd41b560c8264d969f76e214d685d73bde0d1235f173b5d9c09c50539399ce6e2d7cd3c8067972ca4b1044a0b1533bd951262128b9f5a8c7c28ae4d916e0a8c9dc68912ed78c271d4b4b8f85b82e072789bcc489635d69261a6594cf039e81408318db9939523551e5cb123253cd0224c17062ca92bcd3d2671208a2d66a658c056dce30b6b8c68c2ce90a90fa8475fa15a252200df40fccce307122b059a01180e9d886115c940675d023d7564f144a464a20126ea0a7b82c10c058938562413ad26108ebf0511fe99d4a4f4eebeef3d7c64ed158919661e646910c27fa3874a3cccf577e6947c182544522fe55480df2133910062511028a69b3333bc4af6c3862e741375df4844f7a9e7734b9f2c35999da472bfaa29a3ccccef126908c227d52105199ea988df817d6c1f2332fc1d4c0fa371c2647d191b150c13b4910d44f4b5d6137c0c8f111a42a70222917f2aa406f9099c88025cacdc6c22755a4dd70ef48bb607995a372b8e12933f2ea900c8923a2dc9f528668822e234cc48195ccd6dce327128a45cdef20f17763a8674cfd4645bf5446672a022261ef5633b4a227f14c02ed4f3b9d55752c78ccdfab62601be3df6ea8405da4e65e773ad6a58f3993f6530f7611b614f3096d2915481dff5b78e967999f2d7c4dfa2907bb08db0a8b5aeadb2062b2a025d69338228d8a888544c2778504f337bc671453278eba473e15ece66637d89330f4a3275aeb2a49e3133bc9318202c5d79694cfa473e154ce67d47e0934920231a76503de53314d002825acd4cb180adb9c616d718d1859033ed5b1858dcd3b1a2823c909f180e1df284df3dad0257b49ce30ac8bc8e88d30a8b5aeadb2062b2a025d69338228d8a888544c27785058373eada5010cc53409844adb99385411d4b6fae5e90ff3aca4f8b695af3270a358c826b9b69489c5053f399d76fad7cd41b560c8264d969f76e214d685d73bde0d1235f173b5d9c09c50539399ce6e2d7cd3c8067972ca4b1044a0b1533bd95126215cfad463e145726c8b705464ee3448976bc6138ea5a5c7c2dc170393c4de6279635b52d2e3aa5017625af677be605d74b1f4551e5cb16b3532c602b6e7185b5c63460aa462993a44117cf51193a5062411640cfb56c6163734ec68a46c54442a2613bc28212c550b08be333ca81851189e61285b689623fc0efa72ffc99c471aa8b2067dab630b1b9a763454008a2cc3cc8d22184ff470e947999eaefcd7c99e2428611006849281d84df11ead270ac4f280342681db29026f9ea9270a5113a3088284eb0cc344f79026ff0aea77b99cccef1a01b322cf34ab28c873b58e906816052d4b308bc268454ce579a7850059e69565190e76b1d20d95390ac0a5a9661bab33cdb845e12495dc99385958d9e2006d08a69aeb3009624e14232d06c63585685aad130da6bacc2a254bb5648d9cc71ad04001c59e69565190e76b1d20d02c400da114d35d66012b49c2802cf34ab28c873b58e906816a8bc01a12a38d53a27297e8256979c894f0b2a1598a87278224033c1e728dd100e69ba24587d4a66722119683631ac2881cb4bce44a785950acc54333ce77569b9b73a000cf07b53278cf444587a2119683631ac2881cb4bce44a785950ac0a5a9661a2728dd01ae69b7b04ce24232d06c6358510396979c894f0b2a73bbabb2e97c2b3a6614232d06c6358511553d83d550dff30c86b9ce70b233238dc0a3cad54f0acd5547c00c2593c47399bf7a8ef75358908cb41b18d61445291955eba48fccb2a6e249c0a3a0730a700b118e6997a2051ce3585a11baabaa00cc321ae201ca6fba477cdf14fccdcdbc29a60c0e786a964a67a2f67bd3f82a32709ac4ce251aaa3c009c4d0cb01ae539d028323270a4073898da50002c462004e24c321ae6584a8b270a81a16ab44c369aeb30a83176a899b598e35a322cf34ab28c873b58e9068179b422b0a8be1554033c1eb4b1d2931202446)
  h (by decide +kernel)
lemma row {a o k p v r l i j q h w u c b g y d m:ℤ}
 (p0:0<=a)
 (p1:0<=o)
 (F:0<=l)
 (p4:l<=1)
 (p5:0<=i)
 (p7:0<=j)
 (Z:k%2=0)
 (s:q%2=0)
 (K:4*j-2*l<=k)
 (L:4*j-3*l<=p)
 (M:i+8*j<=2*v+8*l+a)
 (N:4*j-4*l<=v+max 0 (-(a+2*r)))
 (O:a<=2*o+2)
 (P:a-a%2<=2*q)
 (Q:2*max 0 (-(a+2*r))<=k+4)
 (R:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (S:a+2*r< -1->q-a-2*r<=4*o+4*r+7)
 (t:min (o+2*r) (q+2*(p-k))<=v-k/\min (v-k) (q+2*(p-k))<=o+2*r/\min (v-k) (o+2*r)<=q+2*(p-k))
 (e:min k (2*a+4*r)<=q+(v-k)/\min (q+(v-k)) (2*a+4*r)<=k/\min (q+(v-k)) k<=2*a+4*r)
 (f:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)<=2*w/\min (2*w-3*(r-p)) (2*a+2*r+2*p)<=k+o+v/\min (2*w-3*(r-p)) (k+o+v)<=2*a+2*r+2*p)
 (x:2*h=2*c+o-2*p)
 (T:k+2*o+3*v<=2*c\/2*a+4*p+v<=2*c\/2*a+2*p+o+2*r+2*v<=2*c)
 (U:i-8*l+8*j<=c)
 (z:w-w%2<=u)
 (A:h-h%2<=y)
 (wa:y%2=0)
 (B:2*m=2*c+2*p-v)
 (V:m-m%2<=y+r+p\/2*p+(a+p-(a+p)%2)<=y+r+p)
 (C:2*b=o+v+3*p-5*r)
 (D:u+b+h=o+2*v-r-p+y)
 (E:2*g=h-b)
 (G:min h (o+2*v-r-p)<=w+b/\min (w+b) (o+2*v-r-p)<=h/\min (w+b) h<=o+2*v-r-p)
 (W:h%2=1->y=h-1)
 (n:min (k+r-p) (r+2*v-3*p)<=2*w/\min (2*w) (r+2*v-3*p)<=k+r-p/\min (2*w) (k+r-p)<=r+2*v-3*p)
 (H:g-g%2<=d)
 (I:d%2=0)
 (X:g%2=1->d=g-1)
 (Y:u+g=d+w)
 :0<=2*p-r+5*l+d:=by
 by_contra! J
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf o) (.leaf k))) (.branch 5 (.branch 4 (.leaf p) (.leaf v)) (.branch 6 (.leaf r) (.leaf l)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf j) (.leaf q))) (.branch 12 (.branch 11 (.leaf h) (.leaf w)) (.branch 13 (.leaf u) (.leaf c))))) (.branch 21 (.branch 17 (.branch 15 (.leaf b) (.branch 16 (.leaf g) (.leaf y))) (.branch 19 (.branch 18 (.leaf d) (.leaf m)) (.branch 20 (.leaf (max 0 (-(a+2*r)))) (.leaf (a/2))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (h/2)) (.leaf (w/2))) (.branch 24 (.leaf (g/2)) (.leaf (k/2)))) (.branch 27 (.branch 26 (.leaf (q/2)) (.leaf (m/2))) (.branch 28 (.leaf ((a+p)/2)) (.leaf (d/2))))))) ⟨⟨⟨⟨⟨⟨(Q0 n (0<=(-k)+-2*p+2*v\/0<=(-3)*p+2*v+r+-2*w)),(Q0 S (0<=1+a+2*r\/0<=7+a+4*o+6*r+(-q)))⟩,⟨(Q1 a r (0<=(-1)+(max 0 (-(a+2*r)))\/0<=(-(max 0 (-(a+2*r)))))),⟨(Q1 a r (0<=(-a)+-2*r+(-(max 0 (-(a+2*r))))\/0<=(-(max 0 (-(a+2*r)))))),(Q0 g (0<=(-1)+(g/2)\/0<=(-(g/2))))⟩⟩⟩,⟨⟨(Q0 r (0<=1+r\/0<=(-2)+(-r))),⟨(Q0 w (0<=1+(w/2)\/0<=(-2)+(-(w/2)))),(Q0 w (0<=(-1)+(w/2)\/0<=(-(w/2))))⟩⟩,⟨(Q0 h (0<=1+(h/2)\/0<=(-2)+(-(h/2)))),⟨(Q0 W (0<=(-h)+2*(h/2)\/0<=(-1)+h+(-y))),(Q0 f (0<=(-2)*a+p+-5*r+2*w\/0<=(-o)+(-k)+3*p+(-v)+-3*r+2*w))⟩⟩⟩⟩,⟨⟨⟨(Q0 o (0<=(-1)+o\/0<=(-o))),⟨(Q0 r (0<=3+r\/0<=(-4)+(-r))),(Q0 p (0<=2+p\/0<=(-3)+(-p)))⟩⟩,⟨(Q0 m (0<=4+(m/2)\/0<=(-5)+(-(m/2)))),⟨(Q0 h (0<=(-2)+h\/0<=1+(-h))),(Q0 p (0<=1+p\/0<=(-2)+(-p)))⟩⟩⟩,⟨⟨(Q0 e (0<=2*a+(-k)+4*r\/0<=2*a+k+(-v)+4*r+(-q))),⟨(Q0 q (0<=(-1)+(q/2)\/0<=(-(q/2)))),(Q0 e (0<=(-2)*a+(-k)+v+-4*r+q\/0<=(-2)*k+v+q))⟩⟩,⟨(Q0 k (0<=(-2)+(k/2)\/0<=1+(-(k/2)))),⟨(Q0 c (0<=(-1)+c\/0<=(-c))),(Q0 a (0<=(-4)+a\/0<=3+(-a)))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(Q0 p (0<=p\/0<=(-1)+(-p))),⟨(Q0 t (0<=(-o)+(-k)+v+-2*r\/0<=k+-2*p+v+(-q))),(Q0 G (0<=(-o)+p+-2*v+r+h\/0<=h+(-w)+(-b)))⟩⟩,⟨(Q0 T (0<=(-2)*a+(-o)+-2*p+-2*v+-2*r+2*c\/0<=(-2)*a+-4*p+(-v)+2*c\/0<=(-2)*o+(-k)+-3*v+2*c)),⟨(Q0 f (0<=(-2)*a+o+k+-2*p+v+-2*r\/0<=o+k+-3*p+v+3*r+-2*w)),(Q0 f (0<=2*a+(-o)+(-k)+2*p+(-v)+2*r\/0<=2*a+(-p)+5*r+-2*w))⟩⟩⟩,⟨⟨(Q0 q (0<=(-1)+q\/0<=(-q))),⟨(Q0 k (0<=(-3)+k\/0<=2+(-k))),(Q0 t (0<=(-o)+-2*k+2*p+-2*r+q\/0<=(-k)+2*p+(-v)+q))⟩⟩,⟨(Q0 v (0<=1+v\/0<=(-2)+(-v))),⟨(Q0 q (0<=(-2)+(q/2)\/0<=1+(-(q/2)))),(Q0 V (0<=(-p)+r+y+-2*((a+p)/2)\/0<=p+r+y+-2*(m/2)))⟩⟩⟩⟩,⟨⟨⟨(Q0 d (0<=(d/2)\/0<=(-1)+(-(d/2)))),⟨(Q0 n (0<=k+(-p)+r+-2*w\/0<=k+2*p+-2*v)),(Q0 w (0<=(-2)+w\/0<=1+(-w)))⟩⟩,⟨(Q0 G (0<=o+(-p)+2*v+(-r)+(-h)\/0<=o+(-p)+2*v+(-r)+(-w)+(-b))),⟨(Q0 X (0<=(-g)+2*(g/2)\/0<=(-1)+g+(-d))),(Q0 a (0<=(-1)+a\/0<=(-a)))⟩⟩⟩,⟨⟨(Q0 h (0<=2+(h/2)\/0<=(-3)+(-(h/2)))),⟨(Q1 a p (0<=(-1)+((a+p)/2)\/0<=(-((a+p)/2)))),(Q0 e (0<=(-2)*a+k+-4*r\/0<=2*k+(-v)+(-q)))⟩⟩,⟨(Q0 n (0<=(-k)+p+(-r)+2*w\/0<=3*p+-2*v+(-r)+2*w)),⟨(Q0 p0 (0<=a)),(Q0 p1 (0<=o))⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(Q0 F (0<=l)),⟨(Q0 p4 (0<=1+(-l))),(Q0 p5 (0<=i))⟩⟩,⟨(Q0 p7 (0<=j)),⟨(Q0 Z (0<=k+-2*(k/2))),(Q0 Z (0<=(-k)+2*(k/2)))⟩⟩⟩,⟨⟨(Q0 s (0<=q+-2*(q/2))),⟨(Q0 s (0<=(-q)+2*(q/2))),(Q0 K (0<=k+2*l+-4*j))⟩⟩,⟨(Q0 L (0<=p+3*l+-4*j)),⟨(Q0 M (0<=a+2*v+8*l+(-i)+-8*j)),(Q0 N (0<=v+4*l+-4*j+(max 0 (-(a+2*r)))))⟩⟩⟩⟩,⟨⟨⟨(Q0 O (0<=2+(-a)+2*o)),⟨(Q0 P (0<=q+(-(a/2)))),(Q0 Q (0<=4+k+-2*(max 0 (-(a+2*r)))))⟩⟩,⟨(Q0 R (0<=l+(-(max 0 (-(a+2*r))))+(a/2))),⟨(Q0 x (0<=(-o)+2*p+2*h+-2*c)),(Q0 x (0<=o+-2*p+-2*h+2*c))⟩⟩⟩,⟨⟨(Q0 U (0<=8*l+(-i)+-8*j+c)),⟨(Q0 z (0<=u+-2*(w/2))),(Q0 z (0<=1+(-w)+u))⟩⟩,⟨(Q0 A (0<=y+-2*(h/2))),⟨(Q0 A (0<=1+(-h)+y)),(Q0 B (0<=(-2)*p+v+-2*c+2*m))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(Q0 B (0<=2*p+(-v)+2*c+-2*m)),⟨(Q0 C (0<=(-o)+-3*p+(-v)+5*r+2*b)),(Q0 C (0<=o+3*p+v+-5*r+-2*b))⟩⟩,⟨(Q0 D (0<=(-o)+p+-2*v+r+h+u+b+(-y))),⟨(Q0 D (0<=o+(-p)+2*v+(-r)+(-h)+(-u)+(-b)+y)),(Q0 E (0<=(-h)+b+2*g))⟩⟩⟩,⟨⟨(Q0 E (0<=h+(-b)+-2*g)),⟨(Q1 a r (0<=a+2*r+(max 0 (-(a+2*r))))),(Q0 a (0<=a+-2*(a/2)))⟩⟩,⟨(Q0 a (0<=1+(-a)+2*(a/2))),⟨(Q0 h (0<=h+-2*(h/2))),(Q0 h (0<=1+(-h)+2*(h/2)))⟩⟩⟩⟩,⟨⟨⟨(Q0 w (0<=1+(-w)+2*(w/2))),⟨(Q0 g (0<=1+(-g)+2*(g/2))),(Q0 m (0<=m+-2*(m/2)))⟩⟩,⟨(Q0 m (0<=1+(-m)+2*(m/2))),⟨(Q1 a p (0<=a+p+-2*((a+p)/2))),(Q1 a p (0<=1+(-a)+(-p)+2*((a+p)/2)))⟩⟩⟩,⟨⟨(Q0 H (0<=d+-2*(g/2))),⟨(Q0 H (0<=1+(-g)+d)),(Q0 I (0<=d+-2*(d/2)))⟩⟩,⟨(Q0 I (0<=(-d)+2*(d/2))),⟨(Q0 Y (0<=w+(-u)+(-g)+d)),(Q0 J (0<=(-1)+-2*p+r+-5*l+(-d)))⟩⟩⟩⟩⟩⟩⟩
end fII
