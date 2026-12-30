import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xbba0a8c24b02a20e480a8424b029708280a5814500e4829305dd0a3c513428e02210a2812582860a130a0c219c2810100
private def _h1:=0x2ee82a3176f0a640d3c29708280a580e4829501470a40883c28e04960a240bbc28303bc0a080d902810100
private def _h2:=0x650829f08cd0a785f8c29c2e6a0a6427b429718780a582ad829525e40a408cb828e0dc20a242cd02820300
private def _h3:=0xe480aa041402a625700a90284c29e06420a7020a0296189f0a500e482930ea90a4029cc28f06b70a2812582890100
private def _h4:=0x15b00a9c78482a60e480a9481b02a4c51d04960a6c20a029624b50a500e4829308670a403c2428f0b4d0a282b602840100
private def _h5:=0x15a02a7051c0a980bbc29e08280a580e482950a330a441e14290034f0a3c12582896d0275010100
private def _h6:=0x4d00a9c0bbc29ed21c01b40a6c20a029603920a540a4429109390a40140c28f01470a280b882890100
private def _h7:=0x5de02a012580a7c28cc29820a00a583920295512f0a445dbc28f0a0d087f0a2849602890bbc0a105da42810400
private def _h8:=0x1e140a8a6884125829d04360a6020a029603920a545dbc291133f0a341e1428c04960a240ef028275010100
private def _h9:=0x4360a9097902a70bbc0a98125829b08280a580e48295176f0a444cfc28e02ef0a300ef028275010100
private def _ha:=0x26802a525bc0a905b6c29e0dc20a6c61e029601470a5425bc2930a290a445b6c2900f090a3c0f5428a04d00a1009682810300
private def _hb:=0xbbc29e01340a74194429705630a581b8829503920a50120c28e02b40a371c241258288e2010100
private def _hc:=0x2ef0a7809a029b04f60a5c071029503920a50144c9c3c177428e04f60a30088428904960a200d282810100
private def _hd:=0xa860a80208029e0a150a6c10d829a289a0a5c724029428132ee80a38a26828c11080a2492c028805430a106a782810800
private def _he:=0xf3282a120740a80285429be41acb020a5e3b40294c813ea880a3b2c0828c55280a26ddc0288103a0a1214582812800
private def _hf:=0x50a82a202f90a84bc102a0012a0a686fdc29718fe0a50a1dc29333200a386fdc28c18fc0a24806828817820a107b682810700
private def _hg:=0x31582a30c080a883aac29e19430a5c26f829511da0a52d44c75e028e19430a302b3028916ee0a2043002810500
private def _hh:=0x3e400aa013902a70a3d0a7806e029b1a4b0a5c132c29610a10a5004e42921c180a38692c28c096c0a245bb828801f20a1c3ee02810500
private def _hi:=0x249882a5103a0a89250c29e0bc10a6c686b58ac2971fa70a5ba12028ed62b0a313cb0289bc060a2209502812900
private def _hj:=0x134029f08cd0a7809d829c1bab0a60147029707b30a587b782950ab60a5028e428e03d50a2437082880300
private def _hk:=0xeab0a7812f429d16ee0a6027b82a10e8e0a54476829413f50a4c892028e15a70a303e7028901470a0c39602810500
private def _hl:=0x1341029e111e0a74285429bcb020a5c85602958ed00a53204faa2028ecb020a3154a0289b7700a21cfe02812800
private def _hm:=0x2c010a78604029d44910a6050a82a23eea0a54d638294289f0a4d882028e44910a30a81028944ca0a2085a02810f00
private def _hn:=0x8cd0a78134029d09960a641b8429801480a8848582950ab60a500a7c293123b0a38265828c07070a240fb82810300
private def _ho:=0x11bf0a840bbc29e07850a7428cc29c06e20a540e48294034f0a38147028d04960a21b4082aa02810100
private def _hp:=0x1ee6c2a0b11d0a74495829a18ac0a61ee6c2903ffd0a3c488428e3e770a31f6c028927cc0a1916982811700
private def _hq:=0xea26062f0a94125829f0a880a7421fc2966d1403920a3c219c28a03bc0a240f5428775050100
private def _hr:=0x26802a60dc20a7c65a429d0a290a5814702940ab60a3c5b6c28a0f090a240f5428604d00a1009682810300
private def _hs:=0x7719c39f01700d0e7991a829b65b60a6007719c390b8d10a3c04242c38ed07a0a3009309c389da090a1b58f82817e00
private def _ht:=0x528c03a9e5060aa0e0502a5452d000ea90b4c29dd2e70a6c0f0829a72830a5c38142950545080e480f08290a5180a2808a5a038786700a0a91282812400
private def _hu:=0x12f000ea9079029f13dc0a76fd1029a80880a5ed05b4c50291b6b50a41329028da5180a3025e0286088f0a0dbce02812400
private def _hv:=0x4bc00afc41e42be088f0ab413dc29d2fd10a6880882972d1634c50a44bf4429013290a34a51828c025e0a186f382810900
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq552_0:_F:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 3002 _v1) (_m 1925 _v2)) (_m 751 _v5)) (_m 847 _v3)) (_m 2088 _v7)) (_m 6000 _v8)) (_m 956 _v9)) (_m 5999 _v6)) (_m 1174 _v0)) (_m 9700 _v10)) (_m 914 _v4))))
private abbrev _cq552_1:_F:=(_p (_s (_s _v2 _v5) (_m 2 _v11)))
private abbrev _cq552_2:_F:=(_p (_g (_s (_s _v2 _v5) (_m 2 _v11))))
private abbrev _cq552_3:_F:=(_p (_s (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9) (_m 3 _v10)))
private abbrev _cq552_4:_F:=(_al (_p (_g _v10)) (_p (_g _v6)))
private abbrev _cq552_5:_F:=(_p (_s (_s (_n 1) _v8) _v6))
private abbrev _cq552_6:_F:=(_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 4 _v13)))
private abbrev _cq552_7:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 4 _v13)))
private abbrev _cq552_8:_F:=(_p (_s (_a _v1 _v8) (_m 2 _v10)))
private abbrev _cq552_9:_F:=(_p (_s (_a _v2 _v8) (_m 3 _v10)))
private abbrev _cq552_10:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 2 _v12)))
private abbrev _cq552_11:_F:=(_p (_s (_a (_a _v4 (_m 2 (_a (_s _v1 _v2) _v3))) (_m 2 _v5)) (_m 4 _v12)))
private abbrev _cq552_12:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9))
private abbrev _cq552_13:_F:=(_p (_a (_s (_n 1) (_a (_s _v1 _v2) _v3)) (_m 2 _v14)))
private abbrev _cq552_14:_F:=(_al (_p (_g _v10)) (_al (_p (_s (_a _v1 _v8) (_n 3))) (_p (_s _v10 (_n 2)))))
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDd (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n)) :
  9700*c ≤ 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h32 : 0 ≤ r+i-w := by clear * - wi;omega
  have h33 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h34 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by clear * - z3 vn iv ii;omega
  have h36 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 21 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L y)) (_B 6 (_L e) (_L v)))) (_B 11 (_B 9 (_B 8 (_L g) (_L i)) (_B 10 (_L b) (_L c))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 14 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p (_s _v2 _v5))) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14))))) (_B 8 (_L (_p (_s (_a (_s _v1 _v2) _v3) (_m 2 _v14)))) (_B 9 (_L _cq552_13) (_L (_p (_a _v0 (_n 1)))))))) (_B 15 (_B 12 (_B 11 (_L (_p _v9)) (_L _cq552_6)) (_B 13 (_L _cq552_7) (_B 14 (_L _cq552_8) (_L _cq552_14)))) (_B 18 (_B 16 (_L _cq552_3) (_B 17 (_L _cq552_9) (_L _cq552_4))) (_B 19 (_L _cq552_10) (_B 20 (_L _cq552_11) (_L (_p _v6))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_g _v7)))) (_B 24 (_L (_p (_s (_a _v2 _v8) _v3))) (_B 25 (_L (_al (_p _v3) (_p (_a _v3 _v1)))) (_L (_al (_p (_g _v6)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3)))))))) (_B 29 (_B 27 (_L (_al (_p (_g _v6)) (_al (_p _v3) (_p (_s (_a _v1 _v3) (_n 1)))))) (_B 28 (_L (_al (_p (_a _v0 (_a (_s _v1 _v2) _v3))) (_p (_s _v0 (_a (_s _v1 _v2) _v3))))) (_L _cq552_5))) (_B 30 (_L (_p _v5)) (_B 31 (_L (_p (_s (_n 1) _v5))) (_L _0))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 2 1 (_J 25 (_J 24 (_C 13 (-1) (_V 13 0x24580a80064429f06270a74047029c07630a64260c29808280a580e4829503bc0a3c356028d09160a3012582890100) (_C 12 (-1) (_V 4 0x22104200112010b) (_C 14 (-1) (_V 14 0x1e3c0a8839202a1751f0a130a78457c299062f0a6020a029603920a4c061028f10ac0a3412582890f1e0a2008e02820100) (_J 14 (_E (_a _v1 _v8) 0 (_V 14 _h0) (_V 12 _h1)) (_J 14 (_V 12 _h2) (_V 5 0x11f011c01140110030e)))))) (_C 13 (-1) (_V 5 0x420011f011d0118010c) (_J 14 (_C 12 (-1) (_V 4 0x22104200112010b) (_E (_a _v1 _v8) 0 (_J 27 (_V 13 (_x0 (_xR _h0 30 273 0x83b2000615bc01d) 0 0xe85001409d00020967)) (_V 12 0x28e0a8839202a104960a6c20a0296051403920a4c177428f144d0a38088428a0a130a0c219c2810100)) (_V 12 (_x0 _h1 316 0x1)))) (_J 14 (_V 12 _h2) (_V 5 0x11f011c01140110030e))))) (_Z 25 31)) (_C 11 0 (_V 4 0x220011f011e0105) (_J 24 (_J 27 (_J 17 (_V 13 (_x2 _h1 258 0x17782a00df000f0503000502fb003 31 0x2f38000938600020ba20018006801402a60030457)) (_C 10 0 (_V 13 (_x2 _h1 258 0x5b6c2a10e64000c449400602fb003 30 0x890001270c00041744003000d0028054c0060b03)) (_J 14 (_Z 14 33) (_J 14 (_C 3 1 (_V 12 0xfca0a88177829e092c0a6c414029607240a54bb7829118360a4032d428e01930a341de0282ea010200) (_E (_s (_s (_a (_s (_m 2 _v1) _v3) (_m 3 _v8)) _v9) (_m 4 _v6)) 3 (_C 11 1 (_C 13 0 (_V 9 0x12304250224011c0311030e010c01050102) (_C 12 1 (_V 4 0x22604250112010b) (_V 13 0xb800a8cab602a61e390a7861e029718780a582ad82932ac90a444e0c29012610a3c370828904530a08057c2810300))) (_V 13 0x1bf70a8cb4782a40dc20a7461e02960ab60a547a6429125e40a3c3d5028e0dc20a245a3c28401470a085fb82810300)) (_C 10 1 (_C 14 0 (_V 13 0x10c42a308670a883c282a525e40a900bbc29e08280a580e4829506ab0a442b7428e750a04960a241e142880100) (_V 14 0x5030a8c0da02a50caf0a9006902a0021d0a7820a029603920a540d8c29108670a40051c28a02e20a2406d0286d2040100)) (_C 12 (-1) (_V 13 0x13402a211080a94165429d04960a6c20a029603920a54221029206ab0a440e5c29004310a3c1d1828d750a0100) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_V 14 0x8520aa009d02a7087e0a931470125829b08280a580e4829504290a481ee8291092c0a400ef028f03d50a3404e82850100) (_V 13 _h3)) (_V 14 _h4)) (_C 10 2 (_V 12 _h5) (_V 12 _h6))))))) (_C 12 (-1) (_V 13 0x21482a2013a0a74125829b08280a580e4829504290a4821fc29107f20a400ef028f04d00a380f5428d75010100) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_V 14 0x8520a9409d02a4c51c04960a6c20a029603920a5410a429207ba0a4424b029003bc0a3c21f828e03d50a3404e82850100) (_V 13 (_x0 _h3 76 0x3400000052f6300e831440020e6a002842dc0021b0d001c34ec00304da007cbc0c001))) (_V 14 (_x0 _h4 76 0x1bf800142e88002105a001b95c438147860cbe0034b2740022727001c2fd4003076e007cbd94001))) (_C 10 2 (_V 12 (_x0 _h5 258 0xc0000005)) (_V 12 (_x0 _h6 302 0x3))))))))) (_J 17 (_V 13 _h7) (_C 10 0 (_V 13 (_x0 _h7 184 0x1195c001052000fc61ac0072a930038bba00035f67001)) (_C 13 (-1) (_V 13 _h8) (_C 12 (-1) (_V 4 0x22304220112010b) (_C 3 0 (_V 14 0x17742a40e480a8c1c782a006840a78125829b08280a580e48293176f0a441a10290092c0a340e3c28403bc0a0810102810100) (_C 14 (-1) (_V 14 (_x2 _h5 228 0x13402a40e480a8c45380020f0f00e019e4005 39 0xc3e680004ec50c258384005e30f0483df)) (_C 13 0 (_J 14 (_Z 14 33) (_J 14 (_C 10 1 (_V 12 _h9) (_C 11 2 (_V 14 0x1d40aa031782a70a060a941b2029e04290a6c414029607240a5443f829110ce0a401de028f07aa0a34140c286ea050200) (_V 14 0x26802a812de0a940ff429e04530a6c61e02960ab60a5428a429116db0a403c2428f03d50a2825bc28604d00a1009682810300))) (_C 11 2 (_V 14 0x1d40a9c28182a506c80a7810a429b10500a581c9029510fe0a44433829007780a3c317828e07aa0a34140c286ea050200) (_V 14 0x26802a712de0a940ff429e04530a6c61e02960ab60a5428a429116db0a403c2428f03d50a2825bc28604d00a1009682810300)))) (_V 14 0x12de02a609a00a805b6c29e0dc20a6c61e02960ab60a5428a429116db0a403c2428f12de0a2c0f5428a04d00a1009682810300))))))))) (_E (_a _v1 _v8) 0 (_V 13 0x65950a84bbc02a024b00a7c519829841400a5872402952ede0a3d450c28d10fe0a2892c028917780a110ce02810800) (_J 27 (_C 10 0 (_V 13 (_x2 _h6 263 0x2db615102ef0ce019ac038048c21 19 0x3c9003c10fc00d03f0800c07500070494001)) (_C 13 (-1) (_V 13 (_x2 _h6 226 0xbbc0a8c01e4005018c000b5a282f60f83 19 0x5de8002187400f83f600060000000003e001)) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_C 11 1 (_C 3 1 (_V 12 (_x2 _h9 245 0x2d28000440200084a9807 63 0xf92003c0b96001)) (_E (_a _v1 _v8) 3 (_C 14 0 (_V 14 (_x2 _h8 243 0x12f2054823c00054f450706d1700ea4003 16 0x8b000c0c4c005036c0005dae426d7783)) (_C 13 0 (_V 5 0x4290228011d010c0107) (_C 12 1 (_V 4 0x22a04290112010b) (_V 14 0xab602aa0b9c0a9ce080787429e12aa0a5c61e02960ab60a4c4e4429119350a4032bc28f017b0a2837082891c040300)))) (_V 12 (_x2 _h9 214 0x75d00002e5e0000254c03807d9003 62 0x1709007819e4005)))) (_V 13 0x6fdc2a40f0a0a94125829d08280a580e482950a330a440d3c28f051c0a38125828907850a11b4081fe82810100))) (_C 12 (-1) (_V 4 0x42302250112010b) (_C 11 2 (_C 0 (-1) (_C 12 0 (_V 10 0x324022801270226011c011b0114011201100105) (_E (_a _v1 _v8) 4 (_V 13 (_x0 _h3 288 0x2b380030000000f2b38003)) (_V 13 0x6a402a4051c0aa455402a60d970a7828cc29c08280a580e48295122d0a400d3c28f04960a242aa02856d020100))) (_V 13 0x7eb02a404290a9c47a02a60be30a7821fc29c6d1b08280a580e4829510e60a400ef028f03d50a3423d02850100)) (_E (_a _v1 _v8) 4 (_V 14 (_x0 _h4 272 0x35dc000c00000011bf8000cb890001)) (_C 10 2 (_J 17 (_Z 17 36) (_V 13 (_x0 (_x0 (_xL _h5 44 275 0x5ae801e00000008398807) 166 0x313) 8 0x6fed7f10b5080d9028101))) (_J 17 (_Z 17 40) (_V 12 (_x0 _h6 302 0xf)))))))) (_C 12 (-1) (_V 4 0x22404230112010b) (_C 11 2 (_C 0 (-1) (_C 12 0 (_V 10 0x22701260225011c011b011401120110030e0105) (_E (_a _v1 _v8) 4 (_V 13 (_x0 _h3 76 0x1e18000078600012f6300e831440020e6a002842dc0021b0d001c34ec00304da007cbc0c001)) (_V 13 0x14702a815500a94365c29e0a330a7020a029603920a5448b4290034f0a3c6a4028e04960a242aa02856d020100))) (_V 13 0x10a42a611e80a942f8c29e087f0a71b46c20a029603920a54439829003bc0a3c7eb028e03d50a3423d02850100)) (_E (_a _v1 _v8) 4 (_V 14 (_x0 _h4 76 0x1bf8000c00000001bf8000395c438147860cbe0034b2740022727001c2fd4003076e007cbd94001)) (_C 10 2 (_J 17 (_Z 14 17) (_V 13 (_x0 (_x0 (_xL _h5 44 272 0x2d74000000000001cc403b) 166 0x313) 8 0x6fed7f10b5080d9028101))) (_J 17 (_Z 17 39) (_V 12 _h6)))))))))) (_C 10 0 (_J 26 (_V 13 0x25e40a883c242a105de0a80051c29f034f0a6c5dbc29a08280a580e4829501470a240bbc28403bc0a0812ac2810100) (_J 26 (_V 13 (_x0 _h7 137 0x8c760010c3c8e821126307111f803599a455ea9dc82062bf43aa6441)) (_V 13 (_x2 _h6 226 0x5b6c2a205de19c03828070091842000000001 19 0x3c9003c10fc00d00ca800c07500070494001)))) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_V 12 (_x2 _h8 242 0x78504f218820679000c1de4003 76 0x17090074223000205d1))) (_C 12 (-1) (_J 17 (_Z 17 35) (_V 13 (_x0 _h8 81 0xd6200033ffe1c0f143060f001c177400180be800e00000000b84803a1118000805))) (_C 11 2 (_V 14 0xfd602a323d00a9450302a421cc0a7843f829c092c0a6c414029602210a54140c29321cc0a401de028f07aa0a3447a02850200) (_J 17 (_Z 17 35) (_V 14 _ha))))) (_C 12 (-1) (_J 17 (_Z 14 17) (_V 13 (_x0 _h8 81 0xde50003f474197c00583d2001a158e0020a7e800826b20008bf780061118000805))) (_C 11 2 (_V 14 0x8f402a4140c0a8c873029e10fe0a7024b029b10500a58088429505030a4c873029007780a3cfd6028e07aa0a3447a02850200) (_J 17 (_Z 14 17) (_V 14 (_x0 _ha 346 0x40000007))))))))))))) 31 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h17⟩,⟨h18.1,⟨h18.2,h19⟩⟩⟩⟩,⟨⟨⟨h2,h20.1⟩,⟨h20.2,⟨h23,h24⟩⟩⟩,⟨⟨h25,⟨h26,h27⟩⟩,⟨h28.2,⟨h29,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30,h31.2⟩,⟨h32,⟨h33,h34⟩⟩⟩,⟨⟨h35,⟨h36,h4⟩⟩,⟨h5,⟨h6,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have large:=mid.large
  have ne : 2*g+3*c≤r+i ∨ a+2*g≤w+r ∨ (u=0 ∧ D-8≤y ∧ (a+2*g-w-r≤D+1 ∨ 2*g+3*c-r-i≤2*D+2)):=by
   by_cases h:2*g+3*c≤r+i
   ·exact .inl h
   right
   by_cases p:a+2*g≤w+r
   ·exact .inl p
   right
   have gp:0<g:=by omega
   obtain ⟨un,np,cv⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   clear * - lo1 un cv
   omega
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 ≤ a-4*c := by clear * - ca;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h32 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h34 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ (k-r+w) ∧ 0 ≤ -(k-r+w) := by clear * - ne ord zz;omega
  have h35 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ D+1-a-2*g+w+r ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  have h36 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ y-D+8 := by clear * - ne;omega
  have h38 : 0 ≤ r-g := by clear * - gr;omega
  have h39 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h40 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 23 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L v) (_L g)))) (_B 12 (_B 10 (_B 9 (_L i) (_L b)) (_B 11 (_L c) (_L ((r-e)/2)))) (_B 14 (_B 13 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (g/32)) (_L a)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p _v16)) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p (_s _v7 (_m 32 _v15))))) (_B 8 (_L (_p (_g (_s _v7 (_m 32 _v15))))) (_B 9 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v9)))))) (_B 15 (_B 12 (_B 11 (_L _cq552_6) (_L _cq552_7)) (_B 13 (_L (_p (_s _v16 (_m 4 _v10)))) (_B 14 (_L _cq552_8) (_L _cq552_3)))) (_B 17 (_B 16 (_L _cq552_9) (_L _cq552_4)) (_B 18 (_L _cq552_10) (_B 19 (_L _cq552_11) (_L (_p _v6))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_s _v7 (_n 32))))) (_B 23 (_L (_al (_p (_g _v6)) (_p (_s _v5 (_n 1))))) (_B 24 (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_bo (_p (_a (_s _v1 _v2) _v3)) (_p (_g (_a (_s _v1 _v2) _v3))))))) (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_al (_p (_a (_a (_s (_s (_a _v0 (_n 1)) _v16) (_m 2 _v7)) _v3) _v2)) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10)))))))))) (_B 27 (_B 26 (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_p (_a (_s _v4 _v0) (_n 8)))))) (_L (_p (_s _v2 _v7)))) (_B 28 (_L (_al (_p (_s (_a _v2 _v8) _v3)) (_al (_p (_s (_s (_a (_a _v2 (_m 2 _v7)) (_m 2 _v8)) (_m 2 _v3)) _v5)) (_p (_s (_s (_a (_a (_a (_m 8 _v2) (_m 8 _v7)) (_m 10 _v8)) (_n 4)) (_m 10 _v3)) (_m 4 _v5)))))) (_B 29 (_L _cq552_5) (_L (_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v8) (_m 2 _v7))))))))) (_B 35 (_B 32 (_B 31 (_L (_p (_s (_n 1) _v5))) (_L _cq552_12)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_C 11 15 (_V 5 0x220011e011a01150105) (_J 22 (_J 29 (_J 23 (_V 12 _hb) (_J 23 (_J 27 (_V 13 _hc) (_J 27 (_V 14 _hd) (_C 5 0 (_V 14 _he) (_E (_a _v1 _v8) 33 (_V 14 _hf) (_E (_a (_s _v1 _v2) _v3) 52 (_V 13 _hg) (_C 12 26 (_V 4 0x224012301210111) (_C 4 (-2) (_C 13 13 (_V 5 0x125042408260112020b) (_C 12 27 (_V 4 0x22704260111010a) (_C 15 1 (_V 15 _hh) (_V 14 (_x2 _he 279 0x40e81fb123c045d4012a4470db8cd 47 0x1))))) (_V 13 _hi)))))))) (_J 24 (_V 12 _hj) (_J 24 (_V 13 (_x2 _hg 94 0x3aacec80c883a547cbcc3303966f881348b2b1b8e4d38669f7803f3000003390000055 33 0x3d3)) (_J 24 (_V 13 _hk) (_J 25 (_V 12 (_x0 _hj 16 0xf6100040ff400f02af000465b400314680004023c01a09ec001c385c001)) (_J 25 (_V 13 (_x0 _hk 31 0x15c80003050000814c807217ac01a03300002045e0039440803a14b400100ad000a182c00503cd)) (_V 12 0x8cd0a780e7029d0e1c0ab60a6430f029802b40a5c152c29607380a5425ac28f103d0a3814242890300)))))))) (_C 10 11 (_V 12 (_x2 _hb 216 0x4d4003f03db000c075000a0f5 24 0x1f3000007a800030e7c3adef8a97)) (_J 23 (_V 12 (_x2 _hb 216 0x18fc03f03db000c07500000f5 24 0x1f3000007a800030e7c3adef8a97)) (_J 23 (_J 27 (_V 13 _hc) (_J 27 (_V 13 (_x0 (_xR _hd 30 213 0xfca01f00ac800600000001656001a4c4c001) 1 0x28cc002894f)) (_V 13 _hl))) (_J 24 (_V 12 (_x2 _h6 303 0x3 16 0x88d000c26700010103000c236c0040aab001000000010000000c19d0001)) (_J 24 (_V 13 _hm) (_J 24 (_V 13 (_xR _hm 14 2 0x7dc22b488fa4141)) (_J 25 (_V 12 (_x2 _h6 303 0x3 30 0x1d680020a63003808980020000001c0dcc0050691006c111000403a5)) (_J 25 (_V 13 _hn) (_V 12 0x233429e04d00a7409d829c0ab60a6430f0298051c0a5c1ecc29609a00a542a7c28f0f090a380f542890300)))))))))) (_J 29 (_J 23 (_V 12 (_x0 (_xL _hb 14 212 0x332002c0cc8001) 8 0x391102c101)) (_J 23 (_E (_a _v1 _v8) 33 (_V 14 (_x0 _hf 256 0x32dfd0004b8b803a1add00346438001)) (_J 16 (_V 13 0xf582a102ef0a781e9c29c06e20a6a8c5c0e4829417820a400fc828ea30c360904960a203dac2810100) (_J 27 (_V 13 _hc) (_J 27 (_V 13 (_x2 _hg 93 0x1c11dee18b274b06af186012d4dec88769652371c9a7065cef060dd000001f90000045 31 0xfc9)) (_E (_a (_s _v1 _v2) _v3) 52 (_V 13 (_x0 _hg 302 0x40000003)) (_C 12 26 (_V 4 0x223012201160111) (_C 4 (-2) (_C 13 13 (_V 5 0x124042308250112020b) (_C 12 27 (_V 4 0x22604250111010a) (_C 15 1 (_V 15 (_x2 _hh 376 0x3c0000001 197 0x28d400108cc000c0be4001)) (_V 14 (_x2 _he 279 0x40e81fb6a3c045d4012a4470db8cd 47 0x1))))) (_V 13 (_x2 _hi 302 0x40000003 167 0x3))))))))) (_J 24 (_V 12 (_x2 _hj 270 0x85f 16 0x196d000c51a0001008f006827b00070e17000429c4009)) (_J 24 (_V 13 (_x2 _hk 300 0xae40000349 46 0x5ea400b)) (_J 24 (_V 13 _hk) (_J 25 (_V 12 (_x2 _hj 166 0x85f00003d8400103fd003c0abc001 16 0x29c4009)) (_J 25 (_V 13 (_x0 _hk 31 0x15c80003050000814c807217ac01a03300002045e0039440803a14b400100ad000a182c00503cd)) (_V 12 0x233429e039c0a74156429c0ab60a6430f029802b40a5c1ce0295096b0a3c40f428e05090a24152c2810300)))))))) (_C 10 11 (_V 12 _ho) (_J 23 (_V 12 (_x2 _ho 316 0x156f 212 0xdb6000436d800b)) (_J 23 (_J 27 (_V 13 _hc) (_J 27 (_V 13 (_x0 (_xR _hd 30 213 0xfca01f00ac800600000001656001a4c4c001) 1 0x28cc002894f)) (_V 13 _hl))) (_J 24 (_V 12 (_x2 _hc 91 0x7b611b2169e479085d91801c5246607fe118e3c0d2cd0327803403ea00101b3 30 0x1db)) (_J 24 (_V 13 _hm) (_J 24 (_V 13 (_xR _hm 14 2 0x7dc22b488fa4141)) (_J 25 (_V 12 0x13402a102ef0a780d8c29c06ee0a64092c29801b40a5c292829503920a50140c28e01470a240a442810100) (_J 25 (_V 13 _hn) (_V 12 0x233429e04d00a7428a429c0ab60a6430f0298051c0a5c26802950a9f0a3c3c2428e03d50a241ecc2810300)))))))))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h12.1⟩⟩⟩,⟨⟨h12.2,h13.1⟩,⟨h13.2,⟨h19,h2⟩⟩⟩⟩,⟨⟨⟨h20.1,h20.2⟩,⟨h22,⟨h23,h25⟩⟩⟩,⟨⟨h26,h27⟩,⟨h28.2,⟨h29,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30,h31⟩,⟨h32,⟨h34,h35⟩⟩⟩,⟨⟨h36,h38⟩,⟨h39,⟨h4,h40⟩⟩⟩⟩,⟨⟨⟨h6,h9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have near:=ny un np (by omega)
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases p:a+2*g≤w+r
   ·left;omega
   exact (strong (by omega) (by omega) (by omega)).2.2
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h33 : 0 ≤ y-D+8 := by clear * - near;omega
  have h34 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h35 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h37 : 0 ≤ e-i := by clear * - no ge;omega
  have h42 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h46 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h47 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h52 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h53 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h54 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h61 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h62 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-2 ∨ 0 ≤ D-g := by clear * - ch ca near gd;omega
  have h63 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-6 ∨ 0 ≤ D-g+2 := by clear * - ch ca near gd;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 26 (_B 6 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L y) (_L e)))) (_B 9 (_B 7 (_L v) (_B 8 (_L g) (_L i))) (_B 10 (_L b) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p (_s _v2 _v5))) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p _v9))) (_B 8 (_L _cq552_8) (_B 9 (_L _cq552_14) (_L _cq552_3))))) (_B 15 (_B 12 (_B 11 (_L _cq552_9) (_L _cq552_4)) (_B 13 (_L (_p _v6)) (_B 14 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_a (_s _v4 _v0) (_n 8))))))) (_B 17 (_B 16 (_L (_al (_p (_a (_s _v4 _v7) (_m 2 _v5))) (_p (_s (_a (_s _v4 (_m 2 _v0)) _v7) (_m 2 _v5))))) (_L (_p (_s _v7 (_n 32))))) (_B 18 (_L (_al (_p (_g _v6)) (_p (_s _v5 (_n 1))))) (_B 19 (_L (_p (_s _v5 _v8))) (_L _cq552_5)))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_a (_s _v1 _v2) _v3))) (_L (_p (_g (_a (_s _v1 _v2) _v3))))) (_B 23 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 2))))) (_B 24 (_L (_p (_a (_s (_a _v2 _v8) _v7) _v0))) (_L (_p (_s (_a (_s (_m 2 _v2) (_m 3 _v3)) (_m 3 _v8)) (_m 4 _v6))))))) (_B 27 (_B 26 (_L (_p _v5)) (_L (_p (_s (_a _v1 _v8) _v5)))) (_B 28 (_L (_p (_s (_s (_a (_s (_m 3 _v1) _v2) (_m 3 _v8)) (_m 4 _v6)) _v9))) (_B 29 (_L (_p (_s (_a _v1 _v8) (_m 3 _v6)))) (_L (_p (_s (_n 1) _v5))))))) (_B 35 (_B 32 (_B 31 (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10))))) (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 2))) (_p (_s _v0 _v7)))))) (_B 33 (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 6))) (_p (_a (_s _v0 _v7) (_n 2)))))) (_B 34 (_L _cq552_12) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_J 30 (_V 12 0x3e40c29e84030a74495829b35da0a620bf82902aa50a39d81428db39d0a33b16028956a20a1a04602812d00) (_J 15 (_E (_a _v1 _v8) 0 (_V 11 0x7b0b0a890d0829a24b00a5c51982941c900a3c7a2028a2ede0a248ddc28710fe0a1835582830800) (_J 32 (_V 12 _hp) (_J 32 (_V 11 0x4b750a806e1029e78e40a745c6429c03da0a6c238c29402250a4cab6028f30970a241e842860c00) (_J 22 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_J 31 (_V 12 (_x0 _hp 316 0x3f)) (_J 31 (_V 7 0x323011f01140113050c01090106) (_C 10 0 (_V 3 0x12202240123) (_J 8 (_Z 8 36) (_J 8 (_C 10 1 (_V 3 0x22501230108) (_C 11 2 (_V 12 _hq) (_V 12 _hr))) (_C 11 2 (_V 12 (_x0 _hq 62 0xc0ae403a0e1e00080bdc00b656b09cbbe6c2fd40050bdb000c164c001)) (_V 12 (_x0 _hr 316 0x3)))))))) (_V 11 0xb46c2a306e10a7865a429d464d0a5827b42950ab60a3fc42813402830b340a0818bc2810300)) (_C 11 0 (_V 4 0x223011d01160105) (_C 10 0 (_V 12 0x1f1c02a455740a8c5bb82a007a50a7428a429c05210a50476828f15ac0a240c002862aba0a10a80c2810500) (_J 31 (_V 12 (_x0 _hp 316 0x3f)) (_J 31 (_V 11 0x4d00a901bb829f024b0a78284c29d01b40a500d8c29303920a3c140c28901470a180a442810100) (_J 8 (_Z 8 36) (_J 8 (_J 11 (_Z 11 36) (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_C 10 1 (_V 3 0x22601250108) (_C 11 2 (_V 12 (_x2 _hq 258 0x40000003 124 0x195ac272ef9b0bed001)) (_V 12 (_x2 _hr 316 0x1 168 0xf3500083ea801b009f001)))) (_V 11 0x32842a504960a7c284c29d034f0a540e4828f176f0a2c10d828a02680a200ef028275010100))) (_C 11 2 (_V 12 0x11e80a94125829f13070a75b45021fc29303920a3c439828a03bc0a247eb028803d50a1c23d02850100) (_J 11 (_Z 8 11) (_V 12 (_x2 _hr 316 0x3 168 0xf3500083ea801b009f001)))))))))))))) (_J 31 (_V 12 _hs) (_J 31 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_V 7 0x322011f01140113050c01090106) (_J 17 (_J 32 (_V 12 (_x0 _hs 348 0x3f)) (_J 32 (_V 11 0x28502a011970a78134029b0a290a65305009d82920a290a442ad828f0a390a240f542860300) (_V 11 0x2d1b0a883ae82a007d20a78327c29904d00a5c27b4295464d0a442ad828f0b340a08057c2810300))) (_J 22 (_V 11 0x78f02a203710a84465c29e015f0a60c9e4296023a0a54327c2910ab60a3c94241e782820300) (_J 32 (_V 12 (_x0 _hs 348 0x3f)) (_J 32 (_V 11 0x209d0a81197029e17190a700f6829b08e30a500894293327c0a44ab6028f30970a241e842860c00) (_C 11 0 (_V 4 0x223011d01160105) (_J 11 (_V 12 0x155d02a33aa20a8028a429c05210a50ff0c29111da0a3df1c028b15ac0a240c002862aba0a10a80c2810500) (_V 12 0xb46c2a209a00a8c4e282a007d20a7827b4295116f0a442ad828f464d0a2c13402840b340a0818bc2810300)))))))) (_V 11 0x22d00a7c1aac29c0c9f0a65785c0a982940ab60a3c635c28a0c930a26dc1c057c2860300))))) 34 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h2⟩,⟨h23,⟨h24,h25⟩⟩⟩⟩,⟨⟨⟨h26,h27⟩,⟨h3,⟨h30,h33⟩⟩⟩,⟨⟨h34,h35⟩,⟨h36,⟨h37,h4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h42.1,h42.2⟩,⟨h44,⟨h46,h47⟩⟩⟩,⟨⟨h5,h52⟩,⟨h53,⟨h54,h6⟩⟩⟩⟩,⟨⟨⟨h61,h62⟩,⟨h63,⟨h9,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 ≤ a-4*c := by clear * - ca;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ e-i := by clear * - no ge;omega
  have h38 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h39 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h40 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 26 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L v) (_B 8 (_L g) (_L i))))) (_B 13 (_B 11 (_B 10 (_L b) (_L c)) (_B 12 (_L ((r-e)/2)) (_L ((k-r+w+e)/2)))) (_B 15 (_B 14 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2))) (_B 16 (_L (g/32)) (_B 17 (_L a) (_L (a/2))))))) (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_L (_p _v16)))) (_B 6 (_B 5 (_L _cq552_1) (_L _cq552_2)) (_B 7 (_L (_p (_s _v7 (_m 32 _v15)))) (_L (_p (_g (_s _v7 (_m 32 _v15)))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_s _v16 (_m 2 _v17)))) (_L (_p (_s (_a (_n 1) (_m 2 _v17)) _v16)))) (_B 11 (_L (_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14)))) (_L _cq552_13))) (_B 14 (_B 13 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v9))) (_B 15 (_L _cq552_6) (_L _cq552_7))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_p (_s _v16 (_m 4 _v10)))) (_L _cq552_3)) (_B 19 (_L _cq552_4) (_L (_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 2 _v12)))))) (_B 22 (_B 21 (_L _cq552_10) (_L _cq552_11)) (_B 23 (_L (_p _v6)) (_L (_p (_a _v4 (_n 2))))))) (_B 28 (_B 26 (_B 25 (_L (_p (_s _v7 (_n 32)))) (_L (_p (_s _v5 _v8)))) (_B 27 (_L (_p (_a (_s (_s _v3 (_m 2 _v7)) _v16) _v2))) (_L (_p (_s (_s (_a (_m 2 _v2) _v8) (_m 4 _v6)) _v3))))) (_B 30 (_B 29 (_L _cq552_5) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v5)) (_m 5 _v8)) (_n 2)) (_m 5 _v3))))) (_B 31 (_L (_p _v5)) (_B 32 (_L (_p (_s (_n 1) _v5))) (_L _cq552_12))))))) (_B 50 (_B 41 (_B 37 (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_L _0))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0)))) (_B 45 (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_B 49 (_L _0) (_L _0)))))) (_B 58 (_B 54 (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))) (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0)))) (_B 62 (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_L _0))) (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0)))))))) (_E (_a _v1 _v8) 20 (_V 13 0x27b82a102ef0a7c1e1429a06e20a600e4829713e10a582b50291015a0a401c6028d04960a3018ac283e2010100) (_C 3 41 (_V 13 0x13e102a228212ef00a7de14029a6e200a60e4802975dbc0a45450c29021fc0a35258028c270d0a0d76902811000) (_C 12 20 (_V 14 0x17782a3018e0a8806842a104960a68041029803920a5c0a8429602ef0a501a1029104960a400b2028d04960a30090c2810100) (_C 13 10 (_V 15 0x300a02a447680a8c30202a102550a7c650c29a09be0a62d45847682951d780a44650c290300a0a3c2b3028d16ee0a3043002810500) (_C 12 21 (_V 4 0x22504240114010e) (_E (_a _v1 _v8) 21 (_V 14 0x1c0082a672600a94d81c2a030d80a7c33e429d326a0a69b708296156c0a54396029308900a44c9a8290282f0a346e1028c0600) (_C 4 (-1) (_E (_a (_s _v1 _v2) _v3) 43 (_V 5 0x22801270425021f0115) (_C 14 21 (_V 3 0x2290128010b) (_J 18 (_C 15 1 (_V 16 _ht) (_V 14 _hu)) (_C 10 0 (_C 15 1 (_V 16 (_x0 _ht 174 0x147960279e2976599e10ed63a6032159477895e492c34107)) (_V 14 0xe3400aac223c2a0316b0a7c3b9429d8f730a698198297871695c00a463dcc290397b0a35ef4828c071a0a194da82811b00)) (_E (_a _v1 _v8) 23 (_V 14 0x24b02a920dc0aad1a202aa02ef0a7c0ed029c0c1b0a68403829803920a5cf11429614000a44306c29010440a34125828a0100) (_C 3 44 (_V 14 0x24b02a914000ab01c902ab0a880aa80bbc29f0c1b0a68403829803920a5c5dbc2920c1b0a40125828a03bc0a0832402810100) (_C 10 1 (_C 17 1 (_V 4 0x22e042a01100109) (_C 15 1 (_C 12 22 (_V 14 0xf0a02b00414000ebd450c2ad28470ab078782ab0bad0a781aac2990e480a5c7850294176f0a4421fc28d12580a3082802870400) (_V 15 0x14a30a9f4c502b0114b400ebf12a02ad3f610a7c892029d24170a68d314295d2e70a48905c29029460a322968287219c0a0817b02810900)) (_V 15 (_x2 _hu 364 0x4bc003ae3e1e041 46 0x1f7003807dc005)))) (_C 11 12 (_V 10 0x122e142d071f011d051c051a0618051605100905) (_C 12 22 (_V 15 0x97a0aa475582af18100ab46eac29a0e8e0a60476829713f50a583aac29422480a446eac2900f9c0a3448c428c04bd0a2839602810500) (_C 13 11 (_V 5 0x1270830042f0115020f) (_C 12 23 (_V 4 0x23104300114010e) (_C 14 23 (_V 6 0x12704320431021f0115020b) (_C 0 (-1) (_E (_a _v1 _v8) 27 (_V 12 0xc3406330c32112d011d021a02190c1603110210030d060a) (_C 11 13 (_V 15 0xadae0ad548ec2b40a220ac944dc29f17590a759f2829a31fc0a5eb94829226700a459f282903b230a30144428a56d70a1437602820e00) (_E (_a _v1 _v8) 28 (_V 14 0xc302b606e20ad654b60878105029a03920a5c187429607630a44105029003a70a34125828c03710a10114c2810100) (_C 2 28 (_V 14 0x128142b73aa20ad869082b50cc80a74bd7429a18060a640b4829811da0a5dd4ac2922f5d0a405bb828c0d210a104ab02820500) (_C 3 48 (_V 14 0x62082b809c60adc1c902b317740ac80bbc29f09790a682b2829803920a5c5dbc29209790a402ee828a03bc0a084ed02810100) (_C 12 24 (_V 14 0x119a0ae420e02b801860adf4cd830f029a0ab60a5c400c29608cd0a5056502910c3c0a40298028d0dc20a3013042810300) (_C 13 12 (_V 5 0x127083a04390115020f) (_C 12 25 (_V 4 0x23b043a0114010e) (_E (_a (_s _v1 _v2) _v3) 51 (_V 5 0x127023c043b021f0115) (_C 14 25 (_V 3 0x23d013c010b) (_C 5 0 (_C 15 1 (_V 15 (_x0 _hh 77 0x2e065e00c876c804605900030000001a2a220008a35000c3a420018329803c264e0008e88000a2938001)) (_V 14 _hv)) (_C 12 26 (_V 6 0x23f013e023d01330114010a) (_C 13 13 (_V 5 0x1270840043f0115020f) (_C 12 27 (_V 4 0x24104400114010e) (_C 15 1 (_V 15 (_x0 _hh 78 0x6a00000198000000102c80018000000d146a0004466000105f20000000001f0000007000000040000001)) (_V 14 (_x0 _hv 303 0x3e8c7b002631ec019))))))))))))))))) (_V 14 0x4960acf28b84cb4061829f821d05180a680e48297051605dd0a44146029002210a3594100d3c2810100)))))))))))))) (_V 13 0xef3603a745680a9807e44839f8c910a74859429b056a2e0e6860e02980600a80e4415a8b83900217d80e3413342038c0361a60e040430280)))))))) 33 ⟨⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,h13.2⟩⟩⟩,⟨⟨⟨h14.1,h14.2⟩,⟨h17,h18.2⟩⟩,⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩⟩⟩,⟨⟨⟨⟨h22,h25⟩,⟨h27,h28.1⟩⟩,⟨⟨h28.2,h29⟩,⟨h3,h30⟩⟩⟩,⟨⟨⟨h31,h33⟩,⟨h38.1,h39⟩⟩,⟨⟨h4,h40⟩,⟨h5,⟨h6,h9⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
