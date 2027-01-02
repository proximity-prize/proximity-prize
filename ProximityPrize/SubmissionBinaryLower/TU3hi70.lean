import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
local notation:max "Q2" h:max g:max i:max => (by clear * - h g i;omega)
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fMn
def Wa:=0xedc0a98106429f08320a70186029301e40a35ec30118c28a04340a201db8284014f0a082cb82810100
def Wl:=0x48700a949ba02a71bdc0a98632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300
def We:=0x7a00a941cf02a20bd00a9c2f4029c06180a64492028d04630a2810d0288039e0a180f4028405680a084d802810100
def Wh:=0x6180a9026202a10fa00a70186029705b80a44086828f12480a34118c28a05680a084d802810100
def Wm:=0x2f802a310640a883e8029c0fa00a60186029313700a44492028d04630a2810d028808320a1c15a02820100
def Wn:=0x7d002a40c300a88492029b06180a4c086828f0bd00a8c118c28a06180a1c3e8028405680a0896a02810100
def Wf:=0x4920a5c049829630150fa00a501860291021a0a3c0c3028e02180a300f3c286030c0a0f58081bf02810100
def Wc:=0x8400a6c0fc02970fa00a500a2029306180a4418e828f01860a39482c138c28601780a0819202810100
def Wb:=0x186029d04630a7010d029b0f800a680fc029707e00a500a2029306180a45482c1f0028401780a0838202810100
def Wo:=0x119031e011703130710010b010a
def Wd:=0xde602a01b700a7d388029e12580a6c79e029717400a49a044379828f18910a30541028b1bcc0a28379828617400a0ca6602810500
def Wp:=0x10220a21011f051e031d071b041903120111020f060c020605050303
def Wq:=0x53c80a9037982a20b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100
def Wg:=0xf402a50e780a90118c2a30bd00a883e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100
def Wi:=0xa3e80a9914bc2a33dc00a845e8029e1e780a5d6da02960bd00a54a3e82903cf00a24541028828fa0a1c7b802841b080a0897402810500
def Wr:=0xc4882a81b680a9c700c29f452f0a78097029b24900a5c34a429206da0a3c64e028b0db40a281b6828618910a1034a4283046d0a08f0e82810600
def Ws:=0x49c203b102bbd80ec1b6c02ae712c0a78db602970dba0a54a48829403740a492708290577b0a3a4e1028849c20a1c0dd028330a80a0902702810900
def Wj:=0xe7c2af0c4b0a7cacc029e12480a5c0760295016b0a5030502920c9c0a2c305028303ed0a085b9c2810300
def Wk:=0x25be02a710640a986dd02a101e60a781860297073e0a8c1248294073e0a4c20c829012df0a3810d028b08320a1c36e828405680a083b382810100
end fMn
open fMn
open ProximityPrize.SubmissionBinaryLower.ar2
private abbrev dy9:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2098 oJ) (_m 1902 oA)) (_m 4000 qE)) (_m 926 lT)) (_m 1123 rM)) (_m 6344 oD)) (_m 1384 oI)) (_m 4680 oW)) (_m 538 (_m 2 oH))) (_m 1560 pR))))
private abbrev dza:_F:=(_p (_s (_s oA qE) (_m 2 pI)))
private abbrev dzb:_F:=(_p (_g (_s (_s oA qE) (_m 2 pI))))
private abbrev dzc:_F:=(_p (_s (_s (_n 1) oD) oW))
private abbrev dzd:_F:=(_p (_s (_a (_s (_s (_m 2 oJ) lT) (_m 4 oW)) (_m 3 oD)) oI))
private abbrev erK:_F:=(_p (_g (_s rM (_m 8 rX))))
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ}{j:ℕ}
lemma lRX(P:2*w<=r+2*i\/w+e<=r+g+i)(wo:ads i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D)(hp:biJ g u n y)
 (F:g=0->u%4=3 -> -1<=y):
  0<=2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain⟨ms,mtr,mz,ml⟩:=wo
 obtain⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨Q,wi,zero,z3,zl⟩|⟨W,zz,ve,ht⟩
 ·have mt:=mtr Q
  have C:¬(r=1/\w=1):=fun p=>mz Q p.1 p.2
  have V:=h0z Q
  have wn:=F Q
  have E:0<=i:=Q0 ii
  have G:0<=i-b:=Q0 bi
  have S:0<=b:=Q0 bn
  have T:0<=v:=Q0 vn
  have M:0<=1-i-v:=Q0 iv
  have N:0<=1-e:=Q0 eu
  have h7:0<=r:=Q0 rn
  have U:0<=k+i:=Q0 ki
  have O:0<=2*k-w-4*v+3*i-b:=Q0 so
  have o:0<=a:=Q0 an
  have d:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=Q0 er
  have q:0<=2*(u-z/2)-k+r-w/\0<=-(2*(u-z/2)-k+r-w):=Q1 ord zd4
  have s:0<=D+1:=Q0 lo
  have h:0<=g/\0<=-(g):=Q0 Q
  have f:0<=r+i-w:=Q0 wi
  have A:0<=w\/0<=k+w:=Q0 zero
  have H:0<=-v\/0<=r-2/\0<=-w:=Q2 z3 iv ii
  have t:0<=2*D+k-r+w\/0<=2*D-k+r-w:=Q0 zl
  have I:0<=-v\/0<=k-1+2*w/\0<=1-2*w-k\/0<=2*k-2-r+2*w:=Q2 mt iv ii
  have x:0<=-r\/0<=r-2\/0<=-w\/0<=w-2:=Q0 C
  have J:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=Q0 ms
  have K:0<=y+2:=Q0 hl
  have m:0<=(u-z/2)-4*((u-z/2)/4)/\0<=3-(u-z/2)+4*((u-z/2)/4):=Q0 ii
  have L:0<=(u-z/2)-4*((u-z/2)/4)-1\/0<=y:=Q1 V zd4
  have wg:0<=r+2*i-2*w\/0<=r+i-w-e:=Q1 P Q
  have wh:0<=4*((u-z/2)/4)-(u-z/2)+2\/0<=y+1:=Q1 wn zd4
  have wj:0<=k-r+w-1\/0<=-1-k+r-w\/0<=y:=Q2 V zd4 ord
  by_contra! c
  have j:0<=-1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=Q0 c
  exact Hc 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (0:ℤ)) (_L u)) (_B 15 (_L (z/2)) (_L ((u-z/2)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L dy9) (_L (_p oD))) (_B 3 (_L (_p (_s oD oI))) (_B 4 (_L (_p sZ)) (_L dza)))) (_B 7 (_B 6 (_L dzb) (_L (_p (_s (_a (_s (_m 2 (_s tR Dl)) oJ) oA) lT)))) (_B 8 (_L (_p (_g (_s (_a (_s (_m 2 (_s tR Dl)) oJ) oA) lT)))) (_B 9 (_L (_p (_a oH (_n 1)))) (_L (_p rM)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_g rM))) (_L (_p (_s (_a oA oD) lT)))) (_B 13 (_L (jQ (_p lT) (_p (_a oJ lT)))) (_B 14 (_L (jQ (_p (_g oW)) (Bp (_p (_s oA (_n 2))) (_p (_g lT))))) (_L (_p oI))))) (_B 17 (_B 16 (_L (jQ (_p (_a (_s (_a (_m 2 oH) oJ) oA) lT)) (_p (_s (_a (_s (_m 2 oH) oJ) oA) lT)))) (_L (jQ (_p (_g oW)) (jQ (Bp (_p (_a (_s oJ (_n 1)) (_m 2 lT))) (_p (_s (_s (_n 1) (_m 2 lT)) oJ))) (_p (_a (_s (_s (_m 2 oJ) (_n 2)) oA) (_m 2 lT))))))) (_B 18 (_L (jQ (_p (_g oA)) (jQ (_p (_s oA (_n 2))) (jQ (_p (_g lT)) (_p (_s lT (_n 2))))))) (_B 19 (_L (jQ (_p (_a (_s (_s oJ sZ) (_m 2 rM)) (_m 2 lT))) (_p (_a (_s (_m 2 oJ) oA) (_m 2 lT))))) (_L (_p (_a pR (_n 2))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s tR Dl) (_m 4 tP)))) (_L (_p (_a (_s (_n 3) (_s tR Dl)) (_m 4 tP))))) (_B 23 (_L (_p oW)) (_B 24 (_L (jQ (_p (_s (_s (_s tR Dl) (_m 4 tP)) (_n 1))) (_p pR))) (_L (jQ (_p (_s (_a oA (_m 2 oD)) (_m 2 lT))) (_p (_s (_s (_a oA oD) lT) qE))))))) (_B 27 (_B 26 (_L (jQ (_p (_a (_s (_m 4 tP) (_s tR Dl)) (_n 2))) (_p (_a pR (_n 1))))) (_L (jQ (_p (_s (_a (_s oJ oA) lT) (_n 1))) (jQ (_p (_s (_a (_s (_n (-1)) oJ) oA) lT)) (_p pR))))) (_B 28 (_L dzc) (_B 29 (_L (_p (_s (_n 1) qE))) (_L (_p oA)))))) (_B 35 (_B 32 (_B 31 (_L (_p (_a oJ oD))) (_L dzd)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_C 10 (-1) (_V 4 0x220011d011c0105) (_C 2 0 (_J 23 (_C 15 (-1) (_J 12 (_V 8 0x8220121011e011b01160215010c0106) (_V 5 0x82201210215010c0106)) (_J 13 (_V 14 0x106402a20bd00a847d002a010640a5c186029312480a342f4028b04630a2810d028808320a1c3e8028405680a081e402810100) (_Z 13 33))) (_J 15 (_J 13 (_V 12 0x23102a11f400a800c3029f06180a5c086828f06180a340ab028b04630a283e80284025c0a082a702810100) (_Z 13 33)) (_J 13 (_V 12 0x29302a11f400a80061029f07440a781860297021a0a3c30e028d04630a283e8028403e40a0824502810100) (_Z 13 33)))) (_E (_s tR Dl) (-1) (_J 12 (_C 15 (-1) (_J 13 (_J 18 (_C 2 1 (_V 9 0x2240422011e011b01160112020902060103) (_C 10 0 (_V 4 0x2250124011c0105) (_J 25 (_C 10 1 (_V 15 0xc1300a8c85c02a605680a7c224029e20580a70c13029903580a5818602930cf80a48563428904340a20609828610b80a1433e02830100) (_V 12 Wa)) (_E (_s tR Dl) (-2) (_V 13 0x1db80a98249029f08950a787d0029c0c300a64118c29207fe0a3021a02880edc0a18118c28301ac0a082f8c2810200) (_C 1 0 (_V 13 Wl) (_V 13 We)))))) (_J 25 (_V 13 (kS Wa 166 0x1e5c02a303f0310c14e068514202aac31a048b0d8c0dd822f7981 31 0x4200004006e0000057)) (_V 12 (kS Wa 166 0x1e5c31f825a068605dc2ab831a04810d8c0dd822f7981 31 0x4200004006e0000057)))) (_C 10 0 (_V 4 0x225011c010d0105) (_J 25 (_C 10 1 (_V 14 0x7800a9965c02a304920a7c28f029e13600a70597029906180a4c308828c04630a2810d02880b2e0a180f00285d6020100) (_V 14 0x33e02a607900a8c124829f09240a70079029906180a4c079828c04630a2810d0288f206067c0a13580828f02810100)) (_E (_s tR Dl) (-2) (_V 12 (iY Wa 31 0x4580001c9c00104dc001e0ff800a39b707298dd21c3835e06a70bd416a8a400477)) (_C 5 0 (_V 12 (kS We 196 0x7a00a945d6000414900008666003b000000006660029 94 0x2eb00010c7)) (_V 12 0x3b702a20cf80a9c1f4029f0fa00a70186029902680a382e8028c04630a2810d0288076e0a1805602810100)))))) (_V 3 0x42301220114)) (_C 15 (-1) (_C 10 0 (_V 6 0x2240222011c010c01060105) (_C 5 0 (_J 25 (_C 10 1 (_V 7 0x2260823011c0219010c01060105) (_V 12 (kS Wa 174 0x69100e82f080030e2a003c1ff001e29 31 0x6e0000057))) (_E (_s tR Dl) (-2) (_V 12 0x3b702a602880a940fc029f0fa00a70186029907c00a30118c28a04340a201db828601780a082e002810100) (_C 1 0 (_V 13 (iY Wl 286 0x14eb00036e98000cf4d0001)) (_V 13 (iY We 198 0x57a0000009c001833b0005000000ec37200051450005))))) (_J 16 (_Z 16 37) (_J 16 (_C 3 (-1) (_V 12 (kS Wa 168 0x6dc0c7b04441aec1770aae1838120c31503770595e67 31 0x4084e0001743)) (_V 6 0x5270725011f031b0226010e)) (_V 12 (kS Wa 168 0x7970c7e09681a181770aae08f8120c31503770df5e67 31 0x4200004006e0000293)))))) (_V 3 0x42301220114))) (_J 13 (_J 24 (_C 4 0 (_C 1 0 (_V 6 0x22402230422012101180207) (_J 17 (_Z 17 33) (_J 17 (_C 10 0 (_V 4 0x225011c01110105) (_J 15 (_V 13 0x13700a9430c02a205e80a7017a029806180a4c086828f12480a34118c28a06180a1c26e028405680a081e402810100) (_V 13 0x13700a9452602a205e80a7017a029806180a4c086828f12480a34118c28a0a4c0a1c26e028405680a081e402810100))) (_J 17 (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a943e802a10fa00a70419029706180a4c2f4029112480a34118c28a04340a2020c828705680a084d802810100)) (_J 15 (_V 11 Wh) (_V 11 (kS Wh 272 0xc540000337 182 0x10f)))) (_V 12 Wm))))) (_C 1 (-1) (_V 7 0x22404220121021b011802160207) (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 (iY Wm 167 0x83201528638000033b80018000000014900000b3e00082ad0001))) (_V 11 0x8320a903f082a3059f0a843e8029c01cf0a60186029712480a34118c28a04340a2015a02820100)))) (_J 26 (_E (_s tR Dl) 0 (_V 3 0x223011a0106) (_V 12 (kS Wa 166 0x106431fc25206b809ac2ab806804800c540ddc61f7981 31 0x7ae0006084e000065f))) (_J 26 (_V 3 0x222011a0107) (_J 15 (_V 12 0x30c02a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28186028705680a081e402810100) (_V 12 0x52602a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28293028705680a081e402810100))))) (_C 10 0 (_V 4 0x224011c010d0105) (_J 15 (_V 12 Wn) (_V 12 (kS Wn 303 0x315 122 0x315)))))))) 32 ⟨⟨⟨⟨⟨j,E⟩,⟨G,⟨o,d.1⟩⟩⟩,⟨⟨d.2,q.1⟩,⟨q.2,⟨s,h.1⟩⟩⟩⟩,⟨⟨⟨h.2,f⟩,⟨A,⟨H,S⟩⟩⟩,⟨⟨t,I⟩,⟨x,⟨J,K⟩⟩⟩⟩⟩,⟨⟨⟨⟨m.1,m.2⟩,⟨T,⟨L,wg⟩⟩⟩,⟨⟨wh,wj⟩,⟨M,⟨N,h7⟩⟩⟩⟩,⟨⟨⟨U,O⟩,⟨iX,⟨iX,iX⟩⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel)
 rcases ht with ⟨gr,wa,fd,wf,wc⟩|⟨kn,lg,vr,un,np,wq⟩|⟨wm,wv,wp,va⟩
 ·have E:0<=i:=Q0 ii
  have G:0<=i-b:=Q0 bi
  have M:0<=1-i-v:=Q0 iv
  have N:0<=1-e:=Q0 eu
  have U:0<=k+i:=Q0 ki
  have O:0<=2*k-w-4*v+3*i-b:=Q0 so
  have d:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=Q0 er
  have s:0<=D+1:=Q0 lo
  have h:0<=g-8:=Q1 W gd0
  have f:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=Q0 gd0
  have l:0<=r-g:=Q0 gr
  have t:0<=w+r-2*g\/0<=r+i-2*g:=Q0 wa
  have m:0<=y+2:=Q0 hl
  by_contra! c
  have j:0<=-1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=Q0 c
  exact Hc 18 (_B 6 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L b) (_B 8 (_L g) (_L e))) (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L (0:ℤ)) (_L (g/8)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L dy9) (_L (_p oD))) (_B 3 (_L (_p (_s oD oI))) (_L dza))) (_B 6 (_B 5 (_L dzb) (_L (_p (_a oH (_n 1))))) (_B 7 (_L (_p (_s rM (_n 8)))) (_B 8 (_L (_p (_s rM (_m 8 rX)))) (_L erK))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s oA rM))) (_L (jQ (_p (_s (_a lT oA) (_m 2 rM))) (_p (_s (_a oA oD) (_m 2 rM)))))) (_B 12 (_L (_p (_a pR (_n 2)))) (_L dzc))) (_B 15 (_B 14 (_L (_p (_s (_n 1) qE))) (_L (_p (_a oJ oD)))) (_B 16 (_L dzd) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_C 10 3 (_V 5 0x210010d010901060104) (_C 12 1 (_V 13 0x6da02910de60a40106428f08ad0a34079028c06180a2dec280db428804340a141bcc283014f0a0834482810100) (_V 12 0x1c300a44106428f0fa00a34079028c06180a2dec281bcc28903860a1c10d0285014f0a0834482810100))) (_V 11 0xe7828ff60e0fa00a340f4028c06180a2c1db828a0a790a1810d028501ca0a081e402810100)) 16 ⟨⟨⟨⟨j,E⟩,⟨G,d.1⟩⟩,⟨⟨d.2,s⟩,⟨h,⟨f.1,f.2⟩⟩⟩⟩,⟨⟨⟨l,t⟩,⟨m,M⟩⟩,⟨⟨N,U⟩,⟨O,⟨iX,iX⟩⟩⟩⟩⟩ (by decide+kernel)
 ·have B:=hnu un np
  have E:0<=i:=Q0 ii
  have G:0<=i-b:=Q0 bi
  have S:0<=b:=Q0 bn
  have T:0<=v:=Q0 vn
  have M:0<=1-i-v:=Q0 iv
  have N:0<=1-e:=Q0 eu
  have h7:0<=r:=Q0 rn
  have U:0<=k+i:=Q0 ki
  have O:0<=2*k-w-4*v+3*i-b:=Q0 so
  have o:0<=a:=Q0 an
  have d:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=Q0 er
  have h:0<=g-8:=Q1 W gd0
  have f:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=Q0 gd0
  have H:0<=e-v:=by clear*-ve iv ii en;omega
  have l:0<=k-r+w/\0<=-(k-r+w):=Q0 kn
  have x:0<=-v\/0<=r-2:=Q2 vr iv ii
  have J:0<=2*n-a-2*g+w+r\/0<=4*n-2*g+r+i:=Q0 wq
  have wd:0<=r+i-g+2*D:=Q0 lg
  have wk:0<=y-n+2:=Q0 B
  have wl:0<=3-n\/0<=y-3:=Q0 B
  by_contra! c
  have j:0<=-1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=Q0 c
  exact Hc 19 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (g/8)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L n)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L dy9) (_L (_p oD))) (_B 3 (_L (_p (_s oD oI))) (_L (_p sZ)))) (_B 6 (_B 5 (_L dza) (_L dzb)) (_B 7 (_L (_p (_s rM (_n 8)))) (_L (_p (_s rM (_m 8 rX))))))) (_B 12 (_B 10 (_B 9 (_L erK) (_L (_p (_s qE oW)))) (_B 11 (_L (_p oI)) (_L (_p (_a (_s oJ oA) lT))))) (_B 14 (_B 13 (_L (_p (_g (_a (_s oJ oA) lT)))) (_L (jQ (_p (_g oW)) (_p (_s oA (_n 2)))))) (_B 15 (_L (jQ (_p (_a (_a (_s (_s (_m 2 tS) sZ) (_m 2 rM)) lT) oA)) (_p (_a (_a (_s (_m 4 tS) (_m 2 rM)) oA) oD)))) (_B 16 (_L (_p (_a (_s (_a oA oD) rM) (_m 2 oH)))) (_L (_p oW))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_a (_s pR tS) (_n 2)))) (_L (jQ (_p (_s (_n 3) tS)) (_p (_s pR (_n 3)))))) (_B 20 (_L dzc) (_L (_p (_s (_n 1) qE))))) (_B 23 (_B 22 (_L (_p oA)) (_L (_p (_a oJ oD)))) (_B 24 (_L dzd) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 14 (_V 13 Wf) (_J 18 (_C 1 0 (_V 12 0x4680a6015a02970fa00a52a04c598029206180a441000290021a0a3c1c7828e01ca0a2c2fcc2860100) (_C 4 0 (_C 10 1 (_V 7 0x21a011901140412010e02060105) (_C 0 1 (_V 12 Wc) (_C 7 8 (_C 16 2 (_V 12 (iY Wc 91 0x215000303e2001818a00018694000e09200010011003c0c8c000000007ff)) (_V 13 Wb)) (_V 12 (iY Wc 76 0x35d001c1f1000c0c50000c34a0007049000087b4801d079e007d572c3b6908d))))) (_V 12 0x21d80a642f402980fa00a504920293c01206180a44086828f01b60a380e7828c01230a1815a02820100))) (_C 10 (-1) (_V 4 0x218011501140105) (_J 13 (_C 2 0 (_C 12 1 (_V 13 (kS Wb 95 0xa28000e1b320028dba000618e000682f4000a0bf400d8000003ca8261018841843 31 0x3b7)) (_V 14 (kS Wb 95 0x30c0638123a1c0eeee072a02d60bb824104da011a1bb818904580036185a84d4886043 33 0x13d))) (_C 7 8 (_C 0 3 (_C 1 (-1) (_V 11 0x209a0a701b6c29a1bd00a645ab82972ee00a50492029223e00a40193828f0bd40a2c19d828a0300) (_C 10 0 (_V 12 0x2f4029c228c0a6c7c8029d1f300a50186029213600a3c492028d039e0a303bf42860f900a1415a02820100) (_V 12 0x2490a682d3029d03f00a5c27e829406180a48086828f02880a35482c169828401780a0825982810100))) (_C 1 0 (_C 4 0 (_V 7 0x31c0119031d01170410010b010a) (_V 11 0x10d029b04630a681f002990b800a740fc02970fa00a50186029202880a35482c05e02820100)) (_V 11 (iY Wh 77 0x6e400701b7801d05e1800c0b90007050c000a080400e800000000ffa003)))) (_C 12 1 (_V 3 0x81b011a0108) (_C 16 7 (_V 13 (kS Wf 273 0x21003072122077a1351941 32 0x1aa80000090000547100c6c18b0b77520014f)) (_C 0 7 (_C 1 (-1) (_V 7 Wo) (_C 4 0 (_C 10 0 (_V 8 0x81b0220011f021d0114010f01070105) (_C 12 2 (_V 14 0x6180a7049202a10b4c0a800fc029709fa0a501860291021a0a3c0a2028d520b02490a20169828401780a0825982810100) (_V 13 (kS Wf 273 0x4e30319810e07761351941 32 0x42000000a280000090000547103bec18b0b77520014f)))) (_V 12 0x6180a70375c29f0a170a78124829d93170fa00a50186029104630a3c3ff028d030b0a3013542820100))) (_C 1 (-1) (_V 7 Wo) (_C 4 0 (_C 1 0 (_V 7 0x1190320031f01170410010b010a) (_C 12 2 (_V 13 (iY We 78 0x6e003904ec00eca320006000000f008b00041de8006409ec01b167c0014000000a07b3003)) (_V 13 (kS Wf 272 0x348b0c440e1c06232b5 32 0xa2800010500004014400ac00b0f67520024f)))) (_V 12 0xf31910830a7c2f4029e01860a743e8029406180a44055c28f01860a38492028d039e0a3015a02820100)))))))) (_C 10 0 (_V 4 0x2190114010d0105) (_C 0 2 (_V 11 (iY (BH Wc 30 272 0xc30001) 3 0x603f400029c684b2211a0b36002039800060e9)) (_C 12 1 (_V 13 (iY Wb 106 0x25000018015c0060bb4000831c000d0410000c15a000704900005504c3899083)) (_C 1 2 (_C 5 0 (_C 0 6 (_V 13 (kS Wc 212 0x9c6029b0000001405e000a0c50000c34a0007 33 0x800000000b1)) (_C 16 7 (_V 13 0x163a029b18e80a7c10d029e02880a740fc02970fa00a50186029107c00a39482c2c7428701780a080f002810100) (_C 12 2 (_V 14 0xf800a648c602a006180a7c10d029e02880a740fc029707e00a501860291520b04630a201f0028401780a082e002810100) (_V 14 (kS Wb 95 0x420063e090a1dc600a072002d60bb848d04d0091e1b48047045a062a184284d488601f 33 0x13d))))) (_V 9 0x31c0219081d01170313010b010a01090104)) (_V 14 0xbd00a70186029b60190f700a50492029306180a44086828f01860a380e7828cc307300405680a0888202810100))))))))) 24 ⟨⟨⟨⟨⟨j,E⟩,⟨G,o⟩⟩,⟨⟨d.1,d.2⟩,⟨h,f.1⟩⟩⟩,⟨⟨⟨f.2,H⟩,⟨S,l.1⟩⟩,⟨⟨l.2,x⟩,⟨J,⟨wd,T⟩⟩⟩⟩⟩,⟨⟨⟨⟨wk,wl⟩,⟨M,N⟩⟩,⟨⟨h7,U⟩,⟨O,iX⟩⟩⟩,⟨⟨⟨iX,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel)
 ·have E:0<=i:=Q0 ii
  have G:0<=i-b:=Q0 bi
  have S:0<=b:=Q0 bn
  have T:0<=v:=Q0 vn
  have M:0<=1-i-v:=Q0 iv
  have N:0<=1-e:=Q0 eu
  have O:0<=2*k-w-4*v+3*i-b:=Q0 so
  have o:0<=a:=Q0 an
  have d:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=Q0 er
  have q:0<=2*u-z-k+r-w/\0<=-(2*u-z-k+r-w):=Q1 ord zd4
  have wb:0<=D+u-2*(u/2):=Q0 lo
  have R:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=Q0 ii
  have s:0<=D+1:=Q0 lo
  have h:0<=g-8:=Q1 W gd0
  have f:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=Q0 gd0
  have A:0<=z/\0<=-(z):=Q0 zz
  have l:0<=w-2*g-a+r/\0<=-(w-2*g-a+r):=Q0 wm
  have t:0<=2*r+i-4*v-w:=Q0 wv
  have I:0<=4*g+4*r-2*e+5*i+2-5*w:=Q0 wp
  have x:0<=-v\/0<=a-1/\0<=1-a:=Q2 va iv ii
  have K:0<=y+2:=Q0 hl
  have m:0<=u-4*(u/4)/\0<=3-u+4*(u/4):=Q0 ii
  have we:0<=u-4*(u/4)-1\/0<=y+1:=Q0 hu1
  have L:0<=y\/0<=g-9\/0<=-u\/0<=u-4*(u/4)-2\/0<=4*(u/4)-u:=Q2 hs W gd0
  by_contra! c
  have j:0<=-1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=Q0 c
  exact Hc 23 (_B 10 (_B 5 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_B 4 (_L w) (_L i)))) (_B 7 (_B 6 (_L v) (_L b)) (_B 8 (_L g) (_B 9 (_L e) (_L y))))) (_B 15 (_B 12 (_B 11 (_L ((r-e)/2)) (_L a)) (_B 13 (_L (g/8)) (_B 14 (_L u) (_L (0:ℤ))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (u/4)) (_B 19 (_L (u/2)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L dy9) (_B 2 (_L (_p oD)) (_L (_p (_s oD oI))))) (_B 4 (_L (_p sZ)) (_B 5 (_L dza) (_L dzb)))) (_B 9 (_B 7 (_L (_p (_s (_a (_s (_s (_m 2 tR) FS) oJ) oA) lT))) (_B 8 (_L (_p (_g (_s (_a (_s (_s (_m 2 tR) FS) oJ) oA) lT)))) (_L (_p (_s (_a oH tR) (_m 2 DO)))))) (_B 10 (_L (_p (_s tR (_m 2 DO)))) (_B 11 (_L (_p (_a (_s (_n 1) tR) (_m 2 DO)))) (_L (_p (_a oH (_n 1)))))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s rM (_n 8)))) (_B 14 (_L (_p (_s rM (_m 8 rX)))) (_L erK))) (_B 16 (_L (_p FS)) (_B 17 (_L (_p (_g FS))) (_L (_p oI))))) (_B 21 (_B 19 (_L (_p (_a (_s (_s lT (_m 2 rM)) sZ) oA))) (_B 20 (_L (_p (_g (_a (_s (_s lT (_m 2 rM)) sZ) oA)))) (_L (_p (_s (_s (_a (_m 2 oA) oD) (_m 4 oW)) lT))))) (_B 23 (_B 22 (_L (_p (_s (_a (_a (_s (_a (_m 4 rM) (_m 4 oA)) (_m 2 qE)) (_m 5 oD)) (_n 2)) (_m 5 lT)))) (_L (jQ (_p (_g oW)) (Bp (_p (_s sZ (_n 1))) (_p (_s (_n 1) sZ)))))) (_B 24 (_L (_p (_a pR (_n 2)))) (_L (_p (_s tR (_m 4 DP))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p (_a (_s (_n 3) tR) (_m 4 DP)))) (_B 27 (_L (jQ (_p (_s (_s tR (_m 4 DP)) (_n 1))) (_p (_a pR (_n 1))))) (_L (_p oW)))) (_B 29 (_L (jQ (_p pR) (jQ (_p (_s rM (_n 9))) (jQ (_p (_g tR)) (jQ (_p (_s (_s tR (_m 4 DP)) (_n 2))) (_p (_s (_m 4 DP) tR))))))) (_B 30 (_L dzc) (_L (_p (_s (_n 1) qE)))))) (_B 34 (_B 32 (_L dzd) (_B 33 (_L _0) (_L _0))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 18 0 (_V 15 Wd) (_C 10 2 (_C 17 0 (_V 14 Wp) (_C 17 1 (_J 28 (_C 1 4 (_V 12 0x3d082a40fd30a7c7d0029e0c300a708c6029b02170a502ab829205030a44325828c08680a2c2ab82830200) (_V 13 0x8320a9178a02a13eb40a78186029c3b380a6c4d802940fc20a486c8428c04340a2cbc502850fc20a0c15a02820100)) (_J 28 (_V 9 0x621031e011d021c051b0114011203050103) (_J 28 (_V 3 0x422011c0118) (_J 28 (_C 18 2 (_V 4 0x2240422011c010a) (_V 16 0x83202a43d600a84b94029e3b380a6c186029713600a501e4029208320a402af428c0c300a2410d028808320a1c7ac028507900a0c15a02820100)) (_V 14 (kS Wp 208 0x1 113 0x1838181)))))) (_V 16 0x419003a374a40a858d6029e161c0a6d064029818600a5c2af429517cf0a50790029220c80a40434028b20c80a1ce9482851e400a0c56802820400))) (_C 1 4 (_C 4 0 (_V 15 0x14f80a8c61a02a208680a803d0029f0fa00a78aae029b06180a5c262029209d80a4408682900ead0a3010d0288021a0a1c26202830100) (_C 12 1 (_V 16 0x23180a9038202a30f800a8405202a003f00a7c1f8029e02880a741860297521004630a380e4028ba408520707c00a1005e02820100) (_V 13 Wq))) (_J 22 (_C 7 8 (_C 18 1 (_C 2 7 (_V 9 0x225042401220112010f020c020a01060103) (_V 14 Wg)) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_J 28 (_V 15 (kS Wb 108 0x5202a405e508113a6320602fd08e7100023886e408e70dc023352b201030c369a64003 33 0xb1)) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_C 18 2 (_V 4 0x2260425011c010a) (_V 15 Wi)) (_Z 26 28))))) (_J 28 (_V 15 (kS Wb 108 0x5202a405e508113a6320602fd08e7100023886e408e70dc023352b201030c369a64003 33 0xb1)) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 15 (kS Wi 406 0x790e0103 136 0x4f8c002d144000c50b8000c8ca8005140a00640000003)) (_C 17 1 (_V 16 (kS Wb 108 0x39002a608680a90118c3250d1d0ee705b0392057b05f80428260048f0d8800702345083022c0064003 33 0xb1)) (_V 15 (kS Wi 414 0x790e01 136 0x342a7000e50b8000c8ca8005140a00640000003)))))))))) (_C 12 1 (_V 3 0x8240123010e) (_C 2 10 (_V 8 0x3251024011d051b01140112020d0103) (_C 1 9 (_V 13 0x18fa0a9821702a575980a90632029f2ee00a78b12029b12480a5c37b829208900a443acc28d0c9c0a2c37b82830300) (_C 18 4 (_C 10 5 (_V 12 0x126102404280427021e0112010f020d020a010602050103) (_V 16 Wr)) (_C 1 10 (_C 4 0 (_V 10 0x125032903280427011f041b0111011002090107) (_C 12 2 (_V 15 0x25202a525180aa821002a904b80aa021a02a705680a7c3e0029e03580a6c18602971015021a0a40128c28e04340a2008682870100) (_V 13 (iY Wq 317 0x1c0000005)))) (_C 8 0 (_V 12 0xe7c2a51f400aa420c829f09ec0a6c30c0297036d0a50118c29208680a2c118c283029e0a084bbc2810200) (_C 3 22 (_C 4 0 (_C 18 5 (_C 13 10 (_V 15 0x1d5a0ab462442a810d00a9c049829f1f400a7830c02971ff80a58118c2920a790a3c21a02880a790a18118c28309aa0a0891d02810200) (_C 7 16 (_C 1 11 (_V 9 0x125052f042e0a2d052b0229011505100507) (_V 14 (iY Wg 287 0xb500058000001a0b50007))) (_V 14 (iY Wg 76 0x643400b1e1c00247c4c009047000f026e00091450000477a00040bac007c00000000f0e003430f8005)))) (_V 15 0x189600eb15dec2aaaa560a79248029708950a54db602942b7c0a49896029092400a24c9c028862580a1cadf028340e00a0a1afc2810c00)) (_V 12 0x29e42a526c00aac2e7c2aa10640aa07d0029e0c300a5c924029604630a4821a028b04630a0c2b402820200)) (_C 2 11 (_V 12 0x10c1c2ab1b210aa841902a81f400a79d9c029b0c300a5c9b0029404630a4821a028b04630a0c2b402820200) (_C 10 5 (_V 4 0x22c012b011e0105) (_C 12 2 (_V 13 0x8c602ad0edc0ab1eca8106429f08320a78186029701e40a58118c28e04340a2c1db8284014f0a082cb82810100) (_C 0 (-1) (_C 7 26 (_C 12 3 (_C 18 7 (_V 16 (kS Wd 392 0x37980ac7cc4000d 166 0x1)) (_V 16 Ws)) (_V 3 0x830012f010d)) (_V 12 Wj)) (_V 13 (kS Wj 317 0x64e055c3ece001 107 0x1e06003)))))))))))))) (_C 18 1 (_C 10 3 (_V 11 0x42504240122021e01160112010f020c020a01060205) (_V 16 (kS Wr 406 0x340000003 76 0x40bf300747f88004148c00042db800c1e4b000856e0007))) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_C 13 6 (_C 18 2 (_C 12 1 (_J 28 (_V 17 0x3c80a9c12e02a8092c0a84124829f0b0a0a78186029c01e60a580798292f20f970e04340a2c079028af20604960a13580828f02810100) (_J 28 (_V 3 0x828011c010e) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 4 0x2270425011c010a) (_Z 26 28))))) (_V 16 (kS Wd 395 0x6f30153f988001 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005))) (_C 12 1 (_V 17 0x20c80a9e5be02a81b740a84079829e06180a5c1cf82a304920a501cf829308320a404b7c28e0c300a2410d028808320a1c36e828405680a083b382810100) (_V 16 0x2a080a9cc3402a6c4880aa06dc029f4e200a78496029b1e780a5c5d0029617400a49a044379828f18910a3454102880de60a18a6602810500))) (_C 12 1 (_V 16 Wk) (_C 18 4 (_V 16 (kS Wd 395 0x189101538000001 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005)) (_C 2 10 (_V 16 0x4a4a03a73a1c0aa421a02a8030c0a7c672029d13b00a6c186029724640a581f4029524640a48086829025250a3410d0288021a0a1c09702820100) (_C 18 5 (_C 4 0 (_C 10 5 (_V 9 0x3027122c052b071e051601150512060d0905) (_C 12 2 (_V 17 (iY Wg 62 0x137602ad18680ab021a02a800dc00e8345003a027b00f837200350d0c00f412d00041052001828940010000000c149800d0faa00081cd)) (_V 16 (kS Wd 393 0x6244055a0000005 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005)))) (_V 15 0x3c3a0aac6da02aa18910aa4700c29f5dc00a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a1811b42820600)) (_C 12 2 (_V 16 (kS Ws 316 0xe734001a039cd00068727003047f40024d6b0001 78 0xfe340005b05800f4ab6001)) (_V 13 (kS Wj 226 0x73e02ab0fd400c09dec001397800247970001 79 0x1e060030044001)))))))) (_C 13 4 (_V 16 0x9bb02a632700a90c4882a11c030a7d14bc29e025c0a6c924029a0d290a5834a429206da0a3c64e028806da0a186244284046d0a08f0e82810600) (_C 7 8 (_J 28 (_V 13 0x9ec2a70b100a84106429f0a180a78186029cf4167914f41204340a2c1620284014f0a082ad42810100) (_J 28 (_Z 28 39) (_J 28 (_Z 28 38) (_J 28 (_V 16 (kS Wk 406 0x8427000147d0003 167 0xb3e0016024c01c81d6006e07580038786000635da00f)) (_C 17 1 (_V 3 0x1260428011c) (_V 16 (kS Wk 407 0x42138000a3e8007 167 0x1a2eb401d81d6006e07580038786000635da00f))))))) (_C 12 1 (_V 3 0x1270828010e) (_C 10 5 (_V 14 0x225a82a9019eb80ea051f429f7d6b0a7879e029a3a4d0a582ad4295025d0a50e93429233d70a34541028b44b50a141a2c2820500) (_V 13 0x15ba0aa4625829f4ded0a78924029a121f0a5809ec29502d60a50487c29219380a2c2b7428407da0a08cf5c2810600)))))))))))) 32 ⟨⟨⟨⟨⟨j,⟨E,G⟩⟩,⟨o,⟨d.1,d.2⟩⟩⟩,⟨⟨q.1,⟨q.2,wb⟩⟩,⟨R.1,⟨R.2,s⟩⟩⟩⟩,⟨⟨⟨h,⟨f.1,f.2⟩⟩,⟨A.1,⟨A.2,S⟩⟩⟩,⟨⟨l.1,⟨l.2,t⟩⟩,⟨⟨I,x⟩,⟨K,m.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨m.2,⟨we,T⟩⟩,⟨L,⟨M,N⟩⟩⟩,⟨⟨O,⟨iX,iX⟩⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩,⟨⟨⟨iX,⟨iX,iX⟩⟩,⟨iX,⟨iX,iX⟩⟩⟩,⟨⟨iX,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel)
