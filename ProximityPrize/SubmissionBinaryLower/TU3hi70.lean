import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xedc0a98106429f08320a70186029301e40a35ec30118c28a04340a201db8284014f0a082cb82810100
private def _h1:=0x48700a949ba02a71bdc0a98632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300
private def _h2:=0x7a00a941cf02a20bd00a9c2f4029c06180a64492028d04630a2810d0288039e0a180f4028405680a084d802810100
private def _h3:=0x6180a9026202a10fa00a70186029705b80a44086828f12480a34118c28a05680a084d802810100
private def _h4:=0x2f802a310640a883e8029c0fa00a60186029313700a44492028d04630a2810d028808320a1c15a02820100
private def _h5:=0x7d002a40c300a88492029b06180a4c086828f0bd00a8c118c28a06180a1c3e8028405680a0896a02810100
private def _h6:=0x4920a5c049829630150fa00a501860291021a0a3c0c3028e02180a300f3c286030c0a0f58081bf02810100
private def _h7:=0x8400a6c0fc02970fa00a500a2029306180a4418e828f01860a39482c138c28601780a0819202810100
private def _h8:=0x186029d04630a7010d029b0f800a680fc029707e00a500a2029306180a45482c1f0028401780a0838202810100
private def _h9:=0x119031e011703130710010b010a
private def _ha:=0xde602a01b700a7d388029e12580a6c79e029717400a49a044379828f18910a30541028b1bcc0a28379828617400a0ca6602810500
private def _hb:=0x10220a21011f051e031d071b041903120111020f060c020605050303
private def _hc:=0x53c80a9037982a20b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100
private def _hd:=0xf402a50e780a90118c2a30bd00a883e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100
private def _he:=0xa3e80a9914bc2a33dc00a845e8029e1e780a5d6da02960bd00a54a3e82903cf00a24541028828fa0a1c7b802841b080a0897402810500
private def _hf:=0xc4882a81b680a9c700c29f452f0a78097029b24900a5c34a429206da0a3c64e028b0db40a281b6828618910a1034a4283046d0a08f0e82810600
private def _hg:=0x49c203b102bbd80ec1b6c02ae712c0a78db602970dba0a54a48829403740a492708290577b0a3a4e1028849c20a1c0dd028330a80a0902702810900
private def _hh:=0xe7c2af0c4b0a7cacc029e12480a5c0760295016b0a5030502920c9c0a2c305028303ed0a085b9c2810300
private def _hi:=0x25be02a710640a986dd02a101e60a781860297073e0a8c1248294073e0a4c20c829012df0a3810d028b08320a1c36e828405680a083b382810100
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqc01_0:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2098 _v1) (_m 1902 _v2)) (_m 4000 _v8)) (_m 926 _v3)) (_m 1123 _v7)) (_m 6344 _v4)) (_m 1384 _v6)) (_m 4680 _v5)) (_m 538 (_m 2 _v0))) (_m 1560 _v9))))
private abbrev _cqc01_1:_F:=(_p (_s (_s _v2 _v8) (_m 2 _v10)))
private abbrev _cqc01_2:_F:=(_p (_g (_s (_s _v2 _v8) (_m 2 _v10))))
private abbrev _cqc01_3:_F:=(_p (_s (_s (_n 1) _v4) _v5))
private abbrev _cqc01_4:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v5)) (_m 3 _v4)) _v6))
private abbrev _cqc01_5:_F:=(_p (_g (_s _v7 (_m 8 _v12))))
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
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem uCHJ (spill:2*w≤r+2*i ∨ w+e≤r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ r+2*i-2*w ∨ 0≤ r+i-w-e:=by clear * - spill g0;omega
  have h32: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h33: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (0:ℤ)) (_L u)) (_B 15 (_L (z/2)) (_L ((u-z/2)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqc01_0) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_B 4 (_L (_p _v11)) (_L _cqc01_1)))) (_B 7 (_B 6 (_L _cqc01_2) (_L (_p (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3)))) (_B 8 (_L (_p (_g (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3)))) (_B 9 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v7)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_g _v7))) (_L (_p (_s (_a _v2 _v4) _v3)))) (_B 13 (_L (_al (_p _v3) (_p (_a _v1 _v3)))) (_B 14 (_L (_al (_p (_g _v5)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3))))) (_L (_p _v6))))) (_B 17 (_B 16 (_L (_al (_p (_a (_s (_a (_m 2 _v0) _v1) _v2) _v3)) (_p (_s (_a (_s (_m 2 _v0) _v1) _v2) _v3)))) (_L (_al (_p (_g _v5)) (_al (_bo (_p (_a (_s _v1 (_n 1)) (_m 2 _v3))) (_p (_s (_s (_n 1) (_m 2 _v3)) _v1))) (_p (_a (_s (_s (_m 2 _v1) (_n 2)) _v2) (_m 2 _v3))))))) (_B 18 (_L (_al (_p (_g _v2)) (_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v3)) (_p (_s _v3 (_n 2))))))) (_B 19 (_L (_al (_p (_a (_s (_s _v1 _v11) (_m 2 _v7)) (_m 2 _v3))) (_p (_a (_s (_m 2 _v1) _v2) (_m 2 _v3))))) (_L (_p (_a _v9 (_n 2))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s _v13 _v14) (_m 4 _v15)))) (_L (_p (_a (_s (_n 3) (_s _v13 _v14)) (_m 4 _v15))))) (_B 23 (_L (_p _v5)) (_B 24 (_L (_al (_p (_s (_s (_s _v13 _v14) (_m 4 _v15)) (_n 1))) (_p _v9))) (_L (_al (_p (_s (_a _v2 (_m 2 _v4)) (_m 2 _v3))) (_p (_s (_s (_a _v2 _v4) _v3) _v8))))))) (_B 27 (_B 26 (_L (_al (_p (_a (_s (_m 4 _v15) (_s _v13 _v14)) (_n 2))) (_p (_a _v9 (_n 1))))) (_L (_al (_p (_s (_a (_s _v1 _v2) _v3) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v1) _v2) _v3)) (_p _v9))))) (_B 28 (_L _cqc01_3) (_B 29 (_L (_p (_s (_n 1) _v8))) (_L (_p _v2)))))) (_B 35 (_B 32 (_B 31 (_L (_p (_a _v1 _v4))) (_L _cqc01_4)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_C 10 (-1) (_V 4 0x220011d011c0105) (_C 2 0 (_J 23 (_C 15 (-1) (_J 12 (_V 8 0x8220121011e011b01160215010c0106) (_V 5 0x82201210215010c0106)) (_J 13 (_V 14 0x106402a20bd00a847d002a010640a5c186029312480a342f4028b04630a2810d028808320a1c3e8028405680a081e402810100) (_Z 13 33))) (_J 15 (_J 13 (_V 12 0x23102a11f400a800c3029f06180a5c086828f06180a340ab028b04630a283e80284025c0a082a702810100) (_Z 13 33)) (_J 13 (_V 12 0x29302a11f400a80061029f07440a781860297021a0a3c30e028d04630a283e8028403e40a0824502810100) (_Z 13 33)))) (_E (_s _v13 _v14) (-1) (_J 12 (_C 15 (-1) (_J 13 (_J 18 (_C 2 1 (_V 9 0x2240422011e011b01160112020902060103) (_C 10 0 (_V 4 0x2250124011c0105) (_J 25 (_C 10 1 (_V 15 0xc1300a8c85c02a605680a7c224029e20580a70c13029903580a5818602930cf80a48563428904340a20609828610b80a1433e02830100) (_V 12 _h0)) (_E (_s _v13 _v14) (-2) (_V 13 0x1db80a98249029f08950a787d0029c0c300a64118c29207fe0a3021a02880edc0a18118c28301ac0a082f8c2810200) (_C 1 0 (_V 13 _h1) (_V 13 _h2)))))) (_J 25 (_V 13 (_x2 _h0 166 0x1e5c02a303f0310c14e068514202aac31a048b0d8c0dd822f7981 31 0x4200004006e0000057)) (_V 12 (_x2 _h0 166 0x1e5c31f825a068605dc2ab831a04810d8c0dd822f7981 31 0x4200004006e0000057)))) (_C 10 0 (_V 4 0x225011c010d0105) (_J 25 (_C 10 1 (_V 14 0x7800a9965c02a304920a7c28f029e13600a70597029906180a4c308828c04630a2810d02880b2e0a180f00285d6020100) (_V 14 0x33e02a607900a8c124829f09240a70079029906180a4c079828c04630a2810d0288f206067c0a13580828f02810100)) (_E (_s _v13 _v14) (-2) (_V 12 (_x0 _h0 31 0x4580001c9c00104dc001e0ff800a39b707298dd21c3835e06a70bd416a8a400477)) (_C 5 0 (_V 12 (_x2 _h2 196 0x7a00a945d6000414900008666003b000000006660029 94 0x2eb00010c7)) (_V 12 0x3b702a20cf80a9c1f4029f0fa00a70186029902680a382e8028c04630a2810d0288076e0a1805602810100)))))) (_V 3 0x42301220114)) (_C 15 (-1) (_C 10 0 (_V 6 0x2240222011c010c01060105) (_C 5 0 (_J 25 (_C 10 1 (_V 7 0x2260823011c0219010c01060105) (_V 12 (_x2 _h0 174 0x69100e82f080030e2a003c1ff001e29 31 0x6e0000057))) (_E (_s _v13 _v14) (-2) (_V 12 0x3b702a602880a940fc029f0fa00a70186029907c00a30118c28a04340a201db828601780a082e002810100) (_C 1 0 (_V 13 (_x0 _h1 286 0x14eb00036e98000cf4d0001)) (_V 13 (_x0 _h2 198 0x57a0000009c001833b0005000000ec37200051450005))))) (_J 16 (_Z 16 37) (_J 16 (_C 3 (-1) (_V 12 (_x2 _h0 168 0x6dc0c7b04441aec1770aae1838120c31503770595e67 31 0x4084e0001743)) (_V 6 0x5270725011f031b0226010e)) (_V 12 (_x2 _h0 168 0x7970c7e09681a181770aae08f8120c31503770df5e67 31 0x4200004006e0000293)))))) (_V 3 0x42301220114))) (_J 13 (_J 24 (_C 4 0 (_C 1 0 (_V 6 0x22402230422012101180207) (_J 17 (_Z 17 33) (_J 17 (_C 10 0 (_V 4 0x225011c01110105) (_J 15 (_V 13 0x13700a9430c02a205e80a7017a029806180a4c086828f12480a34118c28a06180a1c26e028405680a081e402810100) (_V 13 0x13700a9452602a205e80a7017a029806180a4c086828f12480a34118c28a0a4c0a1c26e028405680a081e402810100))) (_J 17 (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a943e802a10fa00a70419029706180a4c2f4029112480a34118c28a04340a2020c828705680a084d802810100)) (_J 15 (_V 11 _h3) (_V 11 (_x2 _h3 272 0xc540000337 182 0x10f)))) (_V 12 _h4))))) (_C 1 (-1) (_V 7 0x22404220121021b011802160207) (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 (_x0 _h4 167 0x83201528638000033b80018000000014900000b3e00082ad0001))) (_V 11 0x8320a903f082a3059f0a843e8029c01cf0a60186029712480a34118c28a04340a2015a02820100)))) (_J 26 (_E (_s _v13 _v14) 0 (_V 3 0x223011a0106) (_V 12 (_x2 _h0 166 0x106431fc25206b809ac2ab806804800c540ddc61f7981 31 0x7ae0006084e000065f))) (_J 26 (_V 3 0x222011a0107) (_J 15 (_V 12 0x30c02a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28186028705680a081e402810100) (_V 12 0x52602a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28293028705680a081e402810100))))) (_C 10 0 (_V 4 0x224011c010d0105) (_J 15 (_V 12 _h5) (_V 12 (_x2 _h5 303 0x315 122 0x315)))))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11.1⟩⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,⟨h15,h16.1⟩⟩⟩⟩,⟨⟨⟨h16.2,h17⟩,⟨h18,⟨h19,h2⟩⟩⟩,⟨⟨h21,h22⟩,⟨h23,⟨h24,h27⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.1,h28.2⟩,⟨h3,⟨h30,h31⟩⟩⟩,⟨⟨h32,h33⟩,⟨h4,⟨h6,h7⟩⟩⟩⟩,⟨⟨⟨h8,h9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 18 (_B 6 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L b) (_B 8 (_L g) (_L e))) (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L (0:ℤ)) (_L (g/8)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqc01_0) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_L _cqc01_1))) (_B 6 (_B 5 (_L _cqc01_2) (_L (_p (_a _v0 (_n 1))))) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_B 8 (_L (_p (_s _v7 (_m 8 _v12)))) (_L _cqc01_5))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s _v2 _v7))) (_L (_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v4) (_m 2 _v7)))))) (_B 12 (_L (_p (_a _v9 (_n 2)))) (_L _cqc01_3))) (_B 15 (_B 14 (_L (_p (_s (_n 1) _v8))) (_L (_p (_a _v1 _v4)))) (_B 16 (_L _cqc01_4) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_C 10 3 (_V 5 0x210010d010901060104) (_C 12 1 (_V 13 0x6da02910de60a40106428f08ad0a34079028c06180a2dec280db428804340a141bcc283014f0a0834482810100) (_V 12 0x1c300a44106428f0fa00a34079028c06180a2dec281bcc28903860a1c10d0285014f0a0834482810100))) (_V 11 0xe7828ff60e0fa00a340f4028c06180a2c1db828a0a790a1810d028501ca0a081e402810100)) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h1,h11.1⟩⟩,⟨⟨h11.2,h15⟩,⟨h16,⟨h17.1,h17.2⟩⟩⟩⟩,⟨⟨⟨h20,h21⟩,⟨h28,h4⟩⟩,⟨⟨h6,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 19 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (g/8)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L n)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqc01_0) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_L (_p _v11)))) (_B 6 (_B 5 (_L _cqc01_1) (_L _cqc01_2)) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_L (_p (_s _v7 (_m 8 _v12))))))) (_B 12 (_B 10 (_B 9 (_L _cqc01_5) (_L (_p (_s _v8 _v5)))) (_B 11 (_L (_p _v6)) (_L (_p (_a (_s _v1 _v2) _v3))))) (_B 14 (_B 13 (_L (_p (_g (_a (_s _v1 _v2) _v3)))) (_L (_al (_p (_g _v5)) (_p (_s _v2 (_n 2)))))) (_B 15 (_L (_al (_p (_a (_a (_s (_s (_m 2 _v16) _v11) (_m 2 _v7)) _v3) _v2)) (_p (_a (_a (_s (_m 4 _v16) (_m 2 _v7)) _v2) _v4)))) (_B 16 (_L (_p (_a (_s (_a _v2 _v4) _v7) (_m 2 _v0)))) (_L (_p _v5))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_a (_s _v9 _v16) (_n 2)))) (_L (_al (_p (_s (_n 3) _v16)) (_p (_s _v9 (_n 3)))))) (_B 20 (_L _cqc01_3) (_L (_p (_s (_n 1) _v8))))) (_B 23 (_B 22 (_L (_p _v2)) (_L (_p (_a _v1 _v4)))) (_B 24 (_L _cqc01_4) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 14 (_V 13 _h6) (_J 18 (_C 1 0 (_V 12 0x4680a6015a02970fa00a52a04c598029206180a441000290021a0a3c1c7828e01ca0a2c2fcc2860100) (_C 4 0 (_C 10 1 (_V 7 0x21a011901140412010e02060105) (_C 0 1 (_V 12 _h7) (_C 7 8 (_C 16 2 (_V 12 (_x0 _h7 91 0x215000303e2001818a00018694000e09200010011003c0c8c000000007ff)) (_V 13 _h8)) (_V 12 (_x0 _h7 76 0x35d001c1f1000c0c50000c34a0007049000087b4801d079e007d572c3b6908d))))) (_V 12 0x21d80a642f402980fa00a504920293c01206180a44086828f01b60a380e7828c01230a1815a02820100))) (_C 10 (-1) (_V 4 0x218011501140105) (_J 13 (_C 2 0 (_C 12 1 (_V 13 (_x2 _h8 95 0xa28000e1b320028dba000618e000682f4000a0bf400d8000003ca8261018841843 31 0x3b7)) (_V 14 (_x2 _h8 95 0x30c0638123a1c0eeee072a02d60bb824104da011a1bb818904580036185a84d4886043 33 0x13d))) (_C 7 8 (_C 0 3 (_C 1 (-1) (_V 11 0x209a0a701b6c29a1bd00a645ab82972ee00a50492029223e00a40193828f0bd40a2c19d828a0300) (_C 10 0 (_V 12 0x2f4029c228c0a6c7c8029d1f300a50186029213600a3c492028d039e0a303bf42860f900a1415a02820100) (_V 12 0x2490a682d3029d03f00a5c27e829406180a48086828f02880a35482c169828401780a0825982810100))) (_C 1 0 (_C 4 0 (_V 7 0x31c0119031d01170410010b010a) (_V 11 0x10d029b04630a681f002990b800a740fc02970fa00a50186029202880a35482c05e02820100)) (_V 11 (_x0 _h3 77 0x6e400701b7801d05e1800c0b90007050c000a080400e800000000ffa003)))) (_C 12 1 (_V 3 0x81b011a0108) (_C 16 7 (_V 13 (_x2 _h6 273 0x21003072122077a1351941 32 0x1aa80000090000547100c6c18b0b77520014f)) (_C 0 7 (_C 1 (-1) (_V 7 _h9) (_C 4 0 (_C 10 0 (_V 8 0x81b0220011f021d0114010f01070105) (_C 12 2 (_V 14 0x6180a7049202a10b4c0a800fc029709fa0a501860291021a0a3c0a2028d520b02490a20169828401780a0825982810100) (_V 13 (_x2 _h6 273 0x4e30319810e07761351941 32 0x42000000a280000090000547103bec18b0b77520014f)))) (_V 12 0x6180a70375c29f0a170a78124829d93170fa00a50186029104630a3c3ff028d030b0a3013542820100))) (_C 1 (-1) (_V 7 _h9) (_C 4 0 (_C 1 0 (_V 7 0x1190320031f01170410010b010a) (_C 12 2 (_V 13 (_x0 _h2 78 0x6e003904ec00eca320006000000f008b00041de8006409ec01b167c0014000000a07b3003)) (_V 13 (_x2 _h6 272 0x348b0c440e1c06232b5 32 0xa2800010500004014400ac00b0f67520024f)))) (_V 12 0xf31910830a7c2f4029e01860a743e8029406180a44055c28f01860a38492028d039e0a3015a02820100)))))))) (_C 10 0 (_V 4 0x2190114010d0105) (_C 0 2 (_V 11 (_x0 (_xR _h7 30 272 0xc30001) 3 0x603f400029c684b2211a0b36002039800060e9)) (_C 12 1 (_V 13 (_x0 _h8 106 0x25000018015c0060bb4000831c000d0410000c15a000704900005504c3899083)) (_C 1 2 (_C 5 0 (_C 0 6 (_V 13 (_x2 _h7 212 0x9c6029b0000001405e000a0c50000c34a0007 33 0x800000000b1)) (_C 16 7 (_V 13 0x163a029b18e80a7c10d029e02880a740fc02970fa00a50186029107c00a39482c2c7428701780a080f002810100) (_C 12 2 (_V 14 0xf800a648c602a006180a7c10d029e02880a740fc029707e00a501860291520b04630a201f0028401780a082e002810100) (_V 14 (_x2 _h8 95 0x420063e090a1dc600a072002d60bb848d04d0091e1b48047045a062a184284d488601f 33 0x13d))))) (_V 9 0x31c0219081d01170313010b010a01090104)) (_V 14 0xbd00a70186029b60190f700a50492029306180a44086828f01860a380e7828cc307300405680a0888202810100))))))))) 24 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h16,h17.1⟩⟩⟩,⟨⟨⟨h17.2,h19⟩,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h23⟩,⟨h24,⟨h25,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h34,h35⟩,⟨h4,h6⟩⟩,⟨⟨h7,h8⟩,⟨h9,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 23 (_B 10 (_B 5 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_B 4 (_L w) (_L i)))) (_B 7 (_B 6 (_L v) (_L b)) (_B 8 (_L g) (_B 9 (_L e) (_L y))))) (_B 15 (_B 12 (_B 11 (_L ((r-e)/2)) (_L a)) (_B 13 (_L (g/8)) (_B 14 (_L u) (_L (0:ℤ))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (u/4)) (_B 19 (_L (u/2)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqc01_0) (_B 2 (_L (_p _v4)) (_L (_p (_s _v4 _v6))))) (_B 4 (_L (_p _v11)) (_B 5 (_L _cqc01_1) (_L _cqc01_2)))) (_B 9 (_B 7 (_L (_p (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3))) (_B 8 (_L (_p (_g (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3)))) (_L (_p (_s (_a _v0 _v13) (_m 2 _v18)))))) (_B 10 (_L (_p (_s _v13 (_m 2 _v18)))) (_B 11 (_L (_p (_a (_s (_n 1) _v13) (_m 2 _v18)))) (_L (_p (_a _v0 (_n 1)))))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s _v7 (_n 8)))) (_B 14 (_L (_p (_s _v7 (_m 8 _v12)))) (_L _cqc01_5))) (_B 16 (_L (_p _v19)) (_B 17 (_L (_p (_g _v19))) (_L (_p _v6))))) (_B 21 (_B 19 (_L (_p (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2))) (_B 20 (_L (_p (_g (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2)))) (_L (_p (_s (_s (_a (_m 2 _v2) _v4) (_m 4 _v5)) _v3))))) (_B 23 (_B 22 (_L (_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v8)) (_m 5 _v4)) (_n 2)) (_m 5 _v3)))) (_L (_al (_p (_g _v5)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))))) (_B 24 (_L (_p (_a _v9 (_n 2)))) (_L (_p (_s _v13 (_m 4 _v17))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p (_a (_s (_n 3) _v13) (_m 4 _v17)))) (_B 27 (_L (_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 1))) (_p (_a _v9 (_n 1))))) (_L (_p _v5)))) (_B 29 (_L (_al (_p _v9) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 2))) (_p (_s (_m 4 _v17) _v13))))))) (_B 30 (_L _cqc01_3) (_L (_p (_s (_n 1) _v8)))))) (_B 34 (_B 32 (_L _cqc01_4) (_B 33 (_L _0) (_L _0))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 18 0 (_V 15 _ha) (_C 10 2 (_C 17 0 (_V 14 _hb) (_C 17 1 (_J 28 (_C 1 4 (_V 12 0x3d082a40fd30a7c7d0029e0c300a708c6029b02170a502ab829205030a44325828c08680a2c2ab82830200) (_V 13 0x8320a9178a02a13eb40a78186029c3b380a6c4d802940fc20a486c8428c04340a2cbc502850fc20a0c15a02820100)) (_J 28 (_V 9 0x621031e011d021c051b0114011203050103) (_J 28 (_V 3 0x422011c0118) (_J 28 (_C 18 2 (_V 4 0x2240422011c010a) (_V 16 0x83202a43d600a84b94029e3b380a6c186029713600a501e4029208320a402af428c0c300a2410d028808320a1c7ac028507900a0c15a02820100)) (_V 14 (_x2 _hb 208 0x1 113 0x1838181)))))) (_V 16 0x419003a374a40a858d6029e161c0a6d064029818600a5c2af429517cf0a50790029220c80a40434028b20c80a1ce9482851e400a0c56802820400))) (_C 1 4 (_C 4 0 (_V 15 0x14f80a8c61a02a208680a803d0029f0fa00a78aae029b06180a5c262029209d80a4408682900ead0a3010d0288021a0a1c26202830100) (_C 12 1 (_V 16 0x23180a9038202a30f800a8405202a003f00a7c1f8029e02880a741860297521004630a380e4028ba408520707c00a1005e02820100) (_V 13 _hc))) (_J 22 (_C 7 8 (_C 18 1 (_C 2 7 (_V 9 0x225042401220112010f020c020a01060103) (_V 14 _hd)) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_J 28 (_V 15 (_x2 _h8 108 0x5202a405e508113a6320602fd08e7100023886e408e70dc023352b201030c369a64003 33 0xb1)) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_C 18 2 (_V 4 0x2260425011c010a) (_V 15 _he)) (_Z 26 28))))) (_J 28 (_V 15 (_x2 _h8 108 0x5202a405e508113a6320602fd08e7100023886e408e70dc023352b201030c369a64003 33 0xb1)) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 15 (_x2 _he 406 0x790e0103 136 0x4f8c002d144000c50b8000c8ca8005140a00640000003)) (_C 17 1 (_V 16 (_x2 _h8 108 0x39002a608680a90118c3250d1d0ee705b0392057b05f80428260048f0d8800702345083022c0064003 33 0xb1)) (_V 15 (_x2 _he 414 0x790e01 136 0x342a7000e50b8000c8ca8005140a00640000003)))))))))) (_C 12 1 (_V 3 0x8240123010e) (_C 2 10 (_V 8 0x3251024011d051b01140112020d0103) (_C 1 9 (_V 13 0x18fa0a9821702a575980a90632029f2ee00a78b12029b12480a5c37b829208900a443acc28d0c9c0a2c37b82830300) (_C 18 4 (_C 10 5 (_V 12 0x126102404280427021e0112010f020d020a010602050103) (_V 16 _hf)) (_C 1 10 (_C 4 0 (_V 10 0x125032903280427011f041b0111011002090107) (_C 12 2 (_V 15 0x25202a525180aa821002a904b80aa021a02a705680a7c3e0029e03580a6c18602971015021a0a40128c28e04340a2008682870100) (_V 13 (_x0 _hc 317 0x1c0000005)))) (_C 8 0 (_V 12 0xe7c2a51f400aa420c829f09ec0a6c30c0297036d0a50118c29208680a2c118c283029e0a084bbc2810200) (_C 3 22 (_C 4 0 (_C 18 5 (_C 13 10 (_V 15 0x1d5a0ab462442a810d00a9c049829f1f400a7830c02971ff80a58118c2920a790a3c21a02880a790a18118c28309aa0a0891d02810200) (_C 7 16 (_C 1 11 (_V 9 0x125052f042e0a2d052b0229011505100507) (_V 14 (_x0 _hd 287 0xb500058000001a0b50007))) (_V 14 (_x0 _hd 76 0x643400b1e1c00247c4c009047000f026e00091450000477a00040bac007c00000000f0e003430f8005)))) (_V 15 0x189600eb15dec2aaaa560a79248029708950a54db602942b7c0a49896029092400a24c9c028862580a1cadf028340e00a0a1afc2810c00)) (_V 12 0x29e42a526c00aac2e7c2aa10640aa07d0029e0c300a5c924029604630a4821a028b04630a0c2b402820200)) (_C 2 11 (_V 12 0x10c1c2ab1b210aa841902a81f400a79d9c029b0c300a5c9b0029404630a4821a028b04630a0c2b402820200) (_C 10 5 (_V 4 0x22c012b011e0105) (_C 12 2 (_V 13 0x8c602ad0edc0ab1eca8106429f08320a78186029701e40a58118c28e04340a2c1db8284014f0a082cb82810100) (_C 0 (-1) (_C 7 26 (_C 12 3 (_C 18 7 (_V 16 (_x2 _ha 392 0x37980ac7cc4000d 166 0x1)) (_V 16 _hg)) (_V 3 0x830012f010d)) (_V 12 _hh)) (_V 13 (_x2 _hh 317 0x64e055c3ece001 107 0x1e06003)))))))))))))) (_C 18 1 (_C 10 3 (_V 11 0x42504240122021e01160112010f020c020a01060205) (_V 16 (_x2 _hf 406 0x340000003 76 0x40bf300747f88004148c00042db800c1e4b000856e0007))) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_C 13 6 (_C 18 2 (_C 12 1 (_J 28 (_V 17 0x3c80a9c12e02a8092c0a84124829f0b0a0a78186029c01e60a580798292f20f970e04340a2c079028af20604960a13580828f02810100) (_J 28 (_V 3 0x828011c010e) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 4 0x2270425011c010a) (_Z 26 28))))) (_V 16 (_x2 _ha 395 0x6f30153f988001 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005))) (_C 12 1 (_V 17 0x20c80a9e5be02a81b740a84079829e06180a5c1cf82a304920a501cf829308320a404b7c28e0c300a2410d028808320a1c36e828405680a083b382810100) (_V 16 0x2a080a9cc3402a6c4880aa06dc029f4e200a78496029b1e780a5c5d0029617400a49a044379828f18910a3454102880de60a18a6602810500))) (_C 12 1 (_V 16 _hi) (_C 18 4 (_V 16 (_x2 _ha 395 0x189101538000001 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005)) (_C 2 10 (_V 16 0x4a4a03a73a1c0aa421a02a8030c0a7c672029d13b00a6c186029724640a581f4029524640a48086829025250a3410d0288021a0a1c09702820100) (_C 18 5 (_C 4 0 (_C 10 5 (_V 9 0x3027122c052b071e051601150512060d0905) (_C 12 2 (_V 17 (_x0 _hd 62 0x137602ad18680ab021a02a800dc00e8345003a027b00f837200350d0c00f412d00041052001828940010000000c149800d0faa00081cd)) (_V 16 (_x2 _ha 393 0x6244055a0000005 46 0x47f5107afaa7855dc0030d9500183b20001162a00306a98005)))) (_V 15 0x3c3a0aac6da02aa18910aa4700c29f5dc00a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a1811b42820600)) (_C 12 2 (_V 16 (_x2 _hg 316 0xe734001a039cd00068727003047f40024d6b0001 78 0xfe340005b05800f4ab6001)) (_V 13 (_x2 _hh 226 0x73e02ab0fd400c09dec001397800247970001 79 0x1e060030044001)))))))) (_C 13 4 (_V 16 0x9bb02a632700a90c4882a11c030a7d14bc29e025c0a6c924029a0d290a5834a429206da0a3c64e028806da0a186244284046d0a08f0e82810600) (_C 7 8 (_J 28 (_V 13 0x9ec2a70b100a84106429f0a180a78186029cf4167914f41204340a2c1620284014f0a082ad42810100) (_J 28 (_Z 28 39) (_J 28 (_Z 28 38) (_J 28 (_V 16 (_x2 _hi 406 0x8427000147d0003 167 0xb3e0016024c01c81d6006e07580038786000635da00f)) (_C 17 1 (_V 3 0x1260428011c) (_V 16 (_x2 _hi 407 0x42138000a3e8007 167 0x1a2eb401d81d6006e07580038786000635da00f))))))) (_C 12 1 (_V 3 0x1270828010e) (_C 10 5 (_V 14 0x225a82a9019eb80ea051f429f7d6b0a7879e029a3a4d0a582ad4295025d0a50e93429233d70a34541028b44b50a141a2c2820500) (_V 13 0x15ba0aa4625829f4ded0a78924029a121f0a5809ec29502d60a50487c29219380a2c2b7428407da0a08cf5c2810600)))))))))))) 32 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h11.1,h11.2⟩⟩⟩,⟨⟨h12.1,⟨h12.2,h13⟩⟩,⟨h14.1,⟨h14.2,h15⟩⟩⟩⟩,⟨⟨⟨h16,⟨h17.1,h17.2⟩⟩,⟨h18.1,⟨h18.2,h2⟩⟩⟩,⟨⟨h20.1,⟨h20.2,h21⟩⟩,⟨⟨h22,h23⟩,⟨h27,h28.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.2,⟨h29,h3⟩⟩,⟨h30,⟨h4,h6⟩⟩⟩,⟨⟨h9,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
