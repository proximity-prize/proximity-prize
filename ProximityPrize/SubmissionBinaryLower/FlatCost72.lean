import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqfc72_0:_F:=(_le (_a _v0 _v1) (_n 1))
private abbrev _cqfc72_1:_F:=(_bo (_le _v8 (_a (_s (_a _v6 _v4) _v3) _v9)) (_le (_a (_s (_a _v6 _v4) _v3) _v9) _v8))
private abbrev _cqfc72_2:_F:=(_le (_a (_s (_m 4 _v1) (_m 3 _v0)) (_m 3 _v7)) (_s (_m 2 _v4) _v9))
private abbrev _cqfc72_3:_F:=(_al (_bo (_le _v7 (_n 0)) (_le (_n 0) _v7)) (_bo (_le _v1 (_n 0)) (_le (_n 0) _v1)))
private abbrev _cqfc72_4:_F:=(_bo (_le (_s _v3 _v2) (_m 2 _v10)) (_le (_m 2 _v10) (_s _v3 _v2)))
private abbrev _cqfc72_5:_F:=(_le (_s (_a (_s (_m 4 _v1) (_m 3 _v0)) (_m 4 _v7)) (_m 2 _v11)) (_s (_m 2 _v4) _v9))
private abbrev _cqfc72_6:_F:=(_bo (_le (_m 32 _v14) (_s _v15 _v6)) (_le (_s _v15 _v6) (_m 32 _v14)))
private abbrev _cqfc72_7:_F:=(_le (_m 2 _v16) (_a _v3 _v0))
private abbrev _cqfc72_8:_F:=(_le (_s (_g _v16) (_n 1)) _v18)
private abbrev _cqfc72_9:_F:=(_al (_bo (_bo (_le (_a _v12 _v8) (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17)) (_le (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17) (_a _v12 _v8))) (_le (_a _v12 _v8) (_a _v18 _v15))) (_al (_bo (_bo (_le (_a _v18 _v15) (_a _v12 _v8)) (_le (_a _v12 _v8) (_a _v18 _v15))) (_le (_a _v12 _v8) (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17))) (_bo (_bo (_le (_a _v18 _v15) (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17)) (_le (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17) (_a _v18 _v15))) (_le (_s (_s (_a (_s (_s (_a (_a _v6 _v5) (_m 2 _v15)) _v9) _v3) (_m 4 _v16)) _v2) _v17) (_a _v12 _v8)))))
private abbrev _cqfc72_10:_F:=(_le _v14 (_a (_m 2 _v19) (_n 1)))
private abbrev _cqfc72_11:_F:=(_le (_s (_a (_a (_a (_s (_a (_s (_s (_s (_a (_m 522 _v4) (_m 463 _v3)) (_m 140 _v2)) (_m 169 _v9)) (_m 422 _v15)) (_m 1219 _v0)) (_m 1198 _v1)) (_m 322 _v12)) (_m 264 _v18)) _v20) (_m 1946 _v7)) (_n (-1)))
private abbrev _cqfc72_12:_F:=(_le (_s (_m 5 _v7) (_m 2 _v11)) _v5)
private abbrev _cqfc72_13:_F:=(_le (_a (_s (_a (_m 3 _v7) _v2) _v7) (_m 2 _v11)) _v3)
private abbrev _cqfc72_14:_F:=(_le (_a (_s (_s (_g _v2) _v2) _v8) (_m 8 _v13)) _v12)
private abbrev _cqfc72_15:_F:=(_le (_s (_s (_a (_a _v2 _v2) _v8) (_m 8 _v13)) (_n 2)) _v12)
private abbrev _cqfc72_16:_F:=(_le (_a _v2 _v8) (_a (_m 8 _v13) (_n 1)))
private abbrev _cqfc72_17:_F:=(_bo (_le _v6 (_n 0)) (_le (_n 0) _v6))
private abbrev _cqfc72_18:_F:=(_le (_s (_m 4458 _v19) (_m 200 (_s (_a _v2 _v8) (_m 8 _v13)))) _v20)
private abbrev _cqfc72_19:_F:=(_al (_le _v16 (_n 0)) (_al (_le _v15 _v16) (_al (_bo (_le _v16 (_m 2 _v25)) (_le (_m 2 _v25) _v16)) (_bo (_le _v18 (_s (_g _v16) (_n 1))) (_le (_s (_g _v16) (_n 1)) _v18)))))
private abbrev _cqfc72_20:_F:=(_al (_le (_a _v12 _v8) (_a _v18 _v15)) (_al (_le (_a _v9 (_n 1)) (_s (_a (_m 2 _v15) _v5) _v3)) (_al (_le (_a (_s (_a (_m 2 _v15) _v5) _v3) (_n 1)) _v9) (_al (_le (_n 64) _v15) (_le (_m (-2) _v2) _v18)))))
variable {i b v k r e w g a z u n D c d χ : ℤ}

private theorem costCaseA (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl:-(k-r+w)≤D ∨ k-r+w≤D) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sm0:=mid.small g0
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a24 : 3*c+c-2*(c/2)-e ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : g = 0 := g0
 have a32 : w ≤ r+i := wi
 have a34 : v = 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn iv ii;omega
 have a36 : -(k-r+w) ≤ D ∨ k-r+w ≤ D := by clear * - zl;omega
 have a37 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have a38 : 0 ≤ xx := by clear * - xn;omega
 have a39 : 2*xx ≤ r+i := xu
 have a41 : y0 ≤ 1 := yu
 have a43 : -xx-1 ≤ χ := xl
 have a48 : 0 ≤ χ ∨ 2 ≤ r+i := by clear * - xe xl xu;omega
 have a49 : 0 ≤ χ ∨ 1 ≤ xx := by clear * - xe xl;omega
 have a50 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a51 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a52 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a53 : 4458*(((g-z)/32)/2)-4458*((g-z)/32)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay gd zd g0;omega
 have a54 : 0 ≤ d+200*(e+u-8*((e+u)/8)) := by clear * - pay gd zd g0 zn;omega
 have a55 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cqfc72_0))) (_B 5 (_B 4 (_L (_p _v2)) (_L (_le _v2 (_n 1)))) (_B 6 (_L (_p _v3)) (_L (_le (_g _v0) _v4))))) (_B 10 (_B 8 (_L (_p _v5)) (_B 9 (_L (_p _v6)) (_L (_le (_m 3 _v7) _v3)))) (_B 12 (_B 11 (_L _cqfc72_1) (_L _cqfc72_2)) (_B 13 (_L (_le (_m 4 _v7) _v5)) (_L (_le (_m 2 _v7) (_a _v4 _v0))))))) (_B 21 (_B 17 (_B 15 (_L _cqfc72_3) (_B 16 (_L _cqfc72_4) (_L (_le _v2 _v3)))) (_B 19 (_B 18 (_L (_le (_m 2 _v11) _v7)) (_L (_le _v7 (_a (_m 2 _v11) (_n 1))))) (_B 20 (_L _cqfc72_12) (_L (_le (_s (_m 3 _v7) (_m 2 _v11)) (_a _v4 _v0)))))) (_B 25 (_B 23 (_B 22 (_L _cqfc72_5) (_L _cqfc72_13)) (_B 24 (_L (_le (_s (_s (_a (_m 3 _v7) _v7) (_m 2 _v11)) _v2) _v3)) (_L (_le (_n (-1)) _v12)))) (_B 27 (_B 26 (_L _cqfc72_14) (_L _cqfc72_15)) (_B 28 (_L _cqfc72_16) (_L _cqfc72_6)))))) (_B 43 (_B 36 (_B 32 (_B 30 (_L (_bo (_le _v15 (_n 0)) (_le (_n 0) _v15))) (_B 31 (_L (_le _v9 (_a _v3 _v0))) (_L (_al (_bo (_le _v1 (_n 0)) (_le (_n 0) _v1)) (_bo (_le (_n 2) _v3) (_le _v9 (_n 0))))))) (_B 34 (_B 33 (_L (_al (_le (_g (_a (_s _v4 _v3) _v9)) _v12) (_le (_a (_s _v4 _v3) _v9) _v12))) (_L (_p (_a (_a _v4 _v9) _v0)))) (_B 35 (_L (_p _v16)) (_L _cqfc72_7)))) (_B 39 (_B 37 (_L (_le _v17 (_n 1))) (_B 38 (_L _cqfc72_8) (_L (_al (_p _v18) (_le (_n 2) (_a _v3 _v0)))))) (_B 41 (_B 40 (_L (_al (_p _v18) (_le (_n 1) _v16))) (_L _cqfc72_9)) (_B 42 (_L (_le (_m 2 _v19) _v14)) (_L _cqfc72_10))))) (_B 50 (_B 46 (_B 44 (_L (_le (_s (_s (_m 4458 _v19) (_m 4458 _v14)) (_m 200 (_s (_a _v2 _v8) (_m 8 _v13)))) _v20)) (_B 45 (_L (_p (_a _v20 (_m 200 (_s (_a _v2 _v8) (_m 8 _v13)))))) (_L _cqfc72_11))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0)))) (_B 54 (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))) (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))))))) (_U 10 (_U 15 (_U 28 (_U 29 (_C 13 (-1) (_J 40 (_V 18 0x108d025a02b2012d0a2004b404b1a81404202a5422401220a757c0c07d429b01000a6012b828202f50a350833acb8e02419f0280) (_J 40 (_J 14 (_V 16 0x2340a3805082a80f580acaa42004b404b0041409282a501250a8d9074057c28302b30a6c12b828202b30a36a4b81664280) (_V 16 0x12b828e343403a80acaa42004b404b350945c11a88c076829d013d0a6c05d829802b30a36a4baf0240698280)) (_V 18 0xc6330e800ac80740288032d032c03180a971892681004f82a103660a7410a029b03000a6008d8282c60c02f50a2c04282ae039d0a241988280))) (_J 31 (_J 38 (_C 19 (-1) (_C 13 3 (_V 17 0x3d00ad47a002b401080a980fc829f012d012c0f400aa9a81404b029d7a3001300a0c050829a02260a34bc2de8bbac240840280) (_C 19 (-2) (_V 15 0x45a82b601080a98082829f9f06012d012b116a0aa8069829d3c03c81a7a18190da90b01cf0a240840280) (_J 40 (_V 17 0x68002b70343e00ed804b0003b517800a98cf8029f0e9f0a20c0b4c0acaf80284833f0a74687c29c56600a604f802902b300a2c2e0028a4e700a258c00280) (_J 40 (_V 17 0x68002b80343e00ed804b0003b517800a98cf8029f0e9f0a20c0b4c0acaf80284833f0a74687c29c56600a604f802902b300a2c2e0028a4e700a258c00280) (_V 20 0x3ece140a82b40d269a1f012d012b30ca0aabec9228100fb02a29f1e5031fb30c81a7a1835163513c60c01050a2c0454280))))) (_C 20 (-1) (_C 11 0 (_J 32 (_C 2 0 (_C 10 0 (_V 18 0x3020ae01fd82b702840a801e682b6412c0ad008402a6095c0a7c32002b2022d022b0f2c0aa4159829e04dc0a74064029c03cd0a5c060428f01900a281080280) (_V 19 0x192402b809800aded9c02b60343e00ed0c6002a633e00a7d70002b20e9f0a20c0b4c0ada4fc29d1a1f0a70680029a22600a60c0202972b300a54c9202af0b800a298c00280)) (_C 13 0 (_V 18 0x8002b862500adc0d0f803b431800a998b8029f1a5f0a20c0b4c0ada4fc29d1a1f0a70970029a16a00a610ac02961f700a548d0029413e00a4100b98c00280) (_V 18 0x5c000ae0cd402b70343e00ed0c6002a633e00a7c3a7c288302d302b693f0a74687c29c1a000a6889802982b300a58acc029513e00a402e0028a23400a258c00280))) (_V 18 0x3ee402a0793528dc160ed339002a6019af00e7c1f59003b2c82d01410aac260c583a90244780e77eb2029c0115580e5a0d0029592180a514b40290fac80a2b2024067200380)) (_V 18 0x77400ad80d0f803b431800a98cf8029f5c000ac83a7c288302d302b693f0a74687c29c2fe00a0c680029a22600a60ee802962b300a2c2e0028a26b00a258c00280)) (_C 11 0 (_J 32 (_C 2 0 (_V 13 0x7e02b701420a800e802b6013501080a980c7829f012d01870a78069829d016c0a5d905478240840280) (_C 13 0 (_V 16 0x203803cd0adc0cd40c602a6062e0a7c10200cb413c829d041a03c20a6010ac29601f70a5408d0294013e0a4010b818c0280) (_V 18 0x28402b803a00ad804d542002b401080a980c7829f012d28400aa40c4028401870a780ba029d01420a70050829901d00a49902c050828a018a0a240840280))) (_V 13 0x1420a8004682b6013501080a9812b829f012d992101a60a74040e3458046829401990a3405dc280)) (_V 13 0x27c0ad804d404202a6020a0a7c04b4069829d01430a0c050829801cf0a5a44509c36a42c0840280)))) (_J 40 (_J 39 (_C 13 0 (_C 11 0 (_V 16 0x38e20adc3bc02b60d680a9c3b742a621fa0a7c07782880d2d0d2c156e0a74301829a04540a601b2029706b70a543bc829401de0ab82fcc280) (_V 14 0x9f02b701080a9c082829f012d012c01a60a74f00f2069e86004f8291b80da90b01cf0a240840280)) (_V 15 0x19002b601080ad00c2829f4008012d012c6a0501540a100ab829d024a0a6005e028d690b402e01250a240840280)) (_V 19 0x44702a705280ad00f402b5521f05280a236c1c14b414b00f402a4ee2305c60a75440c0fa029a03ba0a600bd429602f50a4c171428b01580ab81648280)) (_J 40 (_C 19 (-1) (_V 17 0xa9002b601080ad412b829f02f80ac804b404b054802aa6a05820402050a76a4c1a468078429802b30a36a4baf0240840280) (_C 0 0 (_C 11 0 (_C 10 0 (_V 5 0x239013701260104010f) (_J 32 (_V 19 0xf4002a064900ae6d9c02b80343e00ed8c6002b533e00a7d2e7c288302d302b9abf0a74687c29c0d800a0c960029a0b600a60c0202972b300a54c9202af31800ab98c00280) (_V 19 0x6800a8031e82b919020ae255b82b605280ad455a829f46d00ac814b414ac7cb82a90a4b0a10446029d03b20a7013c82997f150c020a5018f42af03b20a282940280))) (_V 18 0x27c00ae0045a803b610800ad4c28029f64000ac832d4288102d102b01600a10ce5429d08b50a70928029813e00a585e0028d06900a2c10002ae05100a248400280)) (_V 18 0x63000adc0d0f803b631800ad58b8029f018a000ec8697c288302d302bb0049abf0a74687c29c0bc00a65888029842b00a587dc029523400a504f80290402e))) (_C 13 0 (_J 39 (_C 11 0 (_V 16 0x38e20adc35a02a70ef00ad83b742a621fa0a7c07782880d2d0d2c156e0a74301829a04540a601b2029706b70a543bc829401de0ab82fcc280) (_V 14 0x9f02b701080a9c082829f012d012c01a60a74f00f2069e86004f8291b80da90b01cf0a240840280)) (_V 18 0x10800a9c3d002b604200ad418202882b075806042d042c01340a1410802a402780a76800c142029a03f50a30137028b01e80abae0041080280)) (_V 19 0x5f00adaf8d40ac029f022d022c120501520a96f89006982a201230a780a3829da703d21a01b20a6009a429601ab0a56f84ef8280d88280))))) (_C 19 (-1) (_C 13 3 (_J 14 (_V 18 0x2340a3829602b552c00ad004b404b0a5802aa01080a96108e88856c74052c2b002010a0f446c050829a04ae0a080acc28d014b0ab81660280) (_J 40 (_V 20 0x34e012b828e06180ad4c3002b4012d012c18600aa804202a50d246a23c91dc330015f0a0d586c04d429a02c00a343432d8ba88240664280) (_J 40 (_V 18 0xd0e012b828e03a80ad4a9002b4012d012c15200aab5095a88c04c429da93001260a0c04f429a391802b30a36a4baf0240698280) (_V 20 0x7cdca87828e21580ad4042b003b402040acc24b424b215802aa09480a947c9011982a30a6d0a7410ac2b00a530a0c2ccc29a16660a347c3010302ae07b60a24403c280)))) (_C 19 (-2) (_V 16 0x116a0ad938cc04b404ac45a82aa01080a96108c069829d3c03c81a7a1803420a08055028d5b0b014b0a241470280) (_J 14 (_J 40 (_V 17 0x4202b8079a0a380be02b53baa0ad0049829f02b30a1804b404ac9a282aa820402050a76a4c1a468078429804ae0a0aa4b81af8280) (_J 40 (_V 17 0x4202b9079a0a380be02b53baa0ad0049829f02b30a1804b404ac9a282aa820402050a76a4c1a468078429804ae0a0aa4b81af8280) (_V 19 0x4202b96b0e536a0ad2b0cf1c7c04b404acc9a82aa01080a93301010802a26a3101080ac32069e8626808042028c01050a2c0938280))) (_J 40 (_V 18 0x5280ae05d9828e1f400ad69c482b4020d0accc47c0f60286052d052b7f120aa8309829d01400ac3d80c2dc8298079a0a581e6829401400ab83174280) (_J 40 (_V 18 0x5280ae45d9828e1f400ad69c482b4020d0accc47c0f60286052d052b7f120aa8309829d01400ac3d80c2dc8298079a0a581e6829401400ab83174280) (_V 20 0x31800ae4118c8038e1053600ed81683603b501840b0ecf92e429ff02df02bc6000a94c6002a40161760e100772ec39d829b0a701d9429a01267b0e6004d51438d31800a32d06c28a014ff20e240d062c380)))))) (_C 13 0 (_J 14 (_J 40 (_J 39 (_V 17 0xc6002a7eb500a380d0f803b462500a7d70002b20e9f0a20c0b4c0ac2f00284693f0a74687c29c1a000a68898029833e00a08acc028b0b800a2a5b80280) (_V 20 0xd0000a9cc6002b734000ae2fd0028ea3000ad40d0f803b407f00acc43c029f5fff0a20d000287302d302b34000a90cafc29d1a1f0a70e78029a39e00a2c47802ae06e00a04dbc0280)) (_J 40 (_C 10 0 (_V 4 0x239011f0104010f) (_V 18 0xc4a00ae4c6002b8eb500a380d0f803b401e8000ec83a7c288302d302b0c700a126afc29d1a1f0a705e0029956600a60cf8028262500abcacc028b0b800a2a5b80280)) (_J 39 (_V 17 0xc6002a7eb500a380d0f803b462500a7d70002b20e9f0a20c0b4c0ac2f00284693f0a74687c29c1a000a68898029833e00a08acc028b0b800a2a5b80280) (_V 20 0xc6000a9cc6002b8b9d00a3ab0002b50343e00ed03f4029f611f0a20c600287302d302b31800a90defc29d1a1f0a7013002833b000a6805802983bb00a2c56002ae0e200a04c600280)))) (_C 11 0 (_C 10 0 (_V 4 0x238011f0104010f) (_J 32 (_V 20 0x1fa00a81b2c02b8d3300adf828028e0343e00ed120402b346000ac8457c288302d302b31800a9463002a3693f0a74687c29c1cc00a68c06029739800a50d9602af08c00a2a4940280) (_V 20 0xfd00a8066c02b850f00add2b8028e0116a00ed00bc02b341800aca142040b440ac42002a508400a8c8c5429d08b50a70114029a381728400a5033602af08300a286ec0280))) (_V 18 0x4ca0adc12b828e71160ad00acc2b310500ac804b404acbf582a901080a9405cc284842303b00a74082829c01420a640994296020a0a2bc02410fc280))) (_V 17 0xc3c02b50153420ed020642b302650a7c0cb40cae3e082a903180a942e20284018c0a8c2c4029d061e0a700f182990e0a0a08187828a079a0a246b1c280))))))))) 46 ⟨⟨⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a6⟩⟩⟩,⟨⟨a7,⟨a8,a10⟩⟩,⟨⟨⟨le_of_eq a11,le_of_eq (a11).symm⟩,a12⟩,⟨a13,a14⟩⟩⟩⟩,⟨⟨⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨⟨le_of_eq a16,le_of_eq (a16).symm⟩,a17⟩⟩,⟨⟨a18,a19⟩,⟨a20,a21⟩⟩⟩,⟨⟨⟨a22,a23⟩,⟨a24,a25⟩⟩,⟨⟨a26,a27⟩,⟨a29,⟨le_of_eq a30,le_of_eq (a30).symm⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨le_of_eq a31,le_of_eq (a31).symm⟩,⟨a32,((a34).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) id)⟩⟩,⟨⟨a36,a37⟩,⟨a38,a39⟩⟩⟩,⟨⟨a41,⟨a43,a48⟩⟩,⟨⟨a49,((a50).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a51,a52⟩⟩⟩⟩,⟨⟨⟨a53,⟨a54,a55⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem costCaseT (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 obtain ⟨nr,pt⟩:=near un np gp
 have ndi:=nd un np gp
 have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n := by
  by_cases h:2*g+3*c≤r+i
  ·right;clear * - h np;omega
  by_cases hp:a+2*g≤w+r
  ·left;clear * - hp np;omega
  exact (strong gp (by omega) (by omega)).2.2

 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a35 : u = 0 := un
 have a37 : g-D ≤ r+i := lg
 have a38 : 2*v ≤ r := by clear * - vr vn iv ii rn;omega
 have a39 : 1 ≤ n := by clear * - np;omega
 have a40 : e = 0 ∨ 1 ≤ e := by clear * - en;omega
 have a41 : n+e ≤ 8*((n+e)/8)+1 := by clear * - nr;omega
 have a42 : 8*((n+e)/8) ≤ n+e := by clear * - nr;omega
 have a43 : n-1 ≤ D := by clear * - ndi;omega
 have a47 : 0 ≤ D := by clear * - np ndi;omega
 have a49 : 8*((n+e)/8)-2*e ≤ D := by clear * - nr ndi en eu;omega
 have a50 : a+2*g-w-r ≤ n ∨ 2*g+3*c-r-i ≤ 2*n := ch
 have a52 : 4*c+2*g-w-r ≤ D+1 ∨ 2 ≤ r+i-3*c ∨ g ≤ D := by clear * - ch ndi ca gd;omega
 have a53 : ((e+u)/8) = 0 := by clear * - tw un en eu;omega
 have a58 : 2*(((n+e)/8)/2) ≤ ((n+e)/8) := by clear * - nr;omega
 have a59 : ((n+e)/8) ≤ 2*(((n+e)/8)/2)+1 := by clear * - nr;omega
 have a60 : 2229*(2*(((g-z)/32)/2)+2*((-((g-z)/32))+((g-z)/32)))+1600*(((n+e)/8)/2)-200*e ≤ d := by clear * - pt zz;omega
 have a61 : 0 ≤ xx := by clear * - xn;omega
 have a62 : 2*xx ≤ r+i := xu
 have a64 : y0 ≤ 1 := yu
 have a66 : -xx-1 ≤ χ := xl
 have a73 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a75 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a76 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a78 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a79 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 exact _go 20 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 31 (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cqfc72_0))) (_B 5 (_B 4 (_L (_p _v2)) (_L (_le _v2 (_n 1)))) (_B 6 (_L (_p _v3)) (_L (_p _v5))))) (_B 11 (_B 9 (_B 8 (_L (_p _v6)) (_L (_p _v7))) (_B 10 (_L (_le (_m 3 _v7) _v3)) (_L _cqfc72_1))) (_B 13 (_B 12 (_L _cqfc72_2) (_L (_le (_m 4 _v7) _v5))) (_B 14 (_L _cqfc72_3) (_L _cqfc72_4))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le _v2 _v3)) (_L (_le (_m 2 _v11) _v7))) (_B 18 (_L (_le (_s (_m 3 _v7) (_m 2 _v11)) (_a _v4 _v0))) (_L _cqfc72_5))) (_B 21 (_B 20 (_L _cqfc72_13) (_L _cqfc72_6)) (_B 22 (_L (_le (_n 32) _v15)) (_L _cqfc72_17)))) (_B 27 (_B 25 (_B 24 (_L (_bo (_le _v8 (_n 0)) (_le (_n 0) _v8))) (_L (_le (_s _v15 _v12) (_a _v3 _v0)))) (_B 26 (_L (_le (_m 2 _v1) _v3)) (_L (_le (_n 1) _v21)))) (_B 29 (_B 28 (_L (_al (_bo (_le _v2 (_n 0)) (_le (_n 0) _v2)) (_le (_n 1) _v2))) (_L (_le (_a _v21 _v2) (_a (_m 8 _v22) (_n 1))))) (_B 30 (_L (_le (_m 8 _v22) (_a _v21 _v2))) (_L (_le (_s _v21 (_n 1)) _v12))))))) (_B 46 (_B 38 (_B 34 (_B 32 (_L (_p _v12)) (_B 33 (_L (_le (_s (_m 8 _v22) (_m 2 _v2)) _v12)) (_L (_al (_le (_s (_s (_a _v5 (_m 2 _v15)) _v9) _v3) _v21) (_le (_s (_s (_a (_m 2 _v15) (_m 3 _v7)) _v3) _v0) (_m 2 _v21)))))) (_B 36 (_B 35 (_L (_al (_le (_s (_s (_a (_m 4 _v7) (_m 2 _v15)) _v9) _v3) (_a _v12 (_n 1))) (_al (_le (_n 2) (_s (_a _v3 _v0) (_m 3 _v7))) (_le _v15 _v12)))) (_L (_bo (_le _v13 (_n 0)) (_le (_n 0) _v13)))) (_B 37 (_L (_le (_m 2 _v23) _v22)) (_L (_le _v22 (_a (_m 2 _v23) (_n 1))))))) (_B 42 (_B 40 (_B 39 (_L (_le (_s (_a (_m 2229 (_a (_m 2 _v19) (_m 2 (_a (_g _v14) _v14)))) (_m 1600 _v23)) (_m 200 _v2)) _v20)) (_L (_p _v16))) (_B 41 (_L _cqfc72_7) (_L (_le _v17 (_n 1))))) (_B 44 (_B 43 (_L _cqfc72_8) (_L _cqfc72_9)) (_B 45 (_L _cqfc72_10) (_L _cqfc72_18))))) (_B 54 (_B 50 (_B 48 (_B 47 (_L (_le (_n 1) _v14)) (_L _cqfc72_11)) (_B 49 (_L _0) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0)))) (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_L _0))))))) (_U 10 (_U 14 (_U 20 (_U 22 (_U 23 (_U 35 (_J 33 (_J 43 (_V 21 0x34dfb885dc1c04bc22d42ae012d08b50ab004202aa0d296a2806400ad51c7fb8780584284013f0a5d4057ec3004e828b6a303a01ab00) (_J 43 (_V 20 0xd0dfec85a81c04bc22d42ae012d08b50ab350a9a8a019002b57b1ffb1e01540a13f85c7057ec3004e828b6a303a01ab00) (_V 21 0x34dbb885dc1c04bc22d42ae012d08b50ab004202aa0d296a2806400ad51c7fb8780584284013f0a5d4057ec3004e828b6a303a01ab00))) (_J 43 (_V 20 0x31282b712160a1c28bd5c482ae0a2d57120ab00c6c2860a500aa831282a926d80a9cfa002b54a1f19920a10679829708180a5424bc28c0d180a2c17302b005940a042158280) (_J 43 (_C 23 1 (_V 20 0x110002b89c3704e70a840cbc687c2ae1a1f0ab009f02aa013e0aa00c98ad802a504620a7815b029c01540ad2e058110029501700a0c0cf828202b30a2ee0280d24280) (_C 14 1 (_J 13 (_J 34 (_V 17 0x18942a21f400ae014a02b706360a200728287052f08090ab8ae242ac0526054d0a7c1a9028402420ad004702b2068c0a2c0b982b002ca0a0410ac280) (_J 34 (_C 10 0 (_C 9 1 (_V 18 0xacc2bc0b300aec1c9c2a203cb0ae419002b801080adc376c288012f08b50ab004981bb0284024a0a600c482b4026e0a5990c812b828205980a38082828a) (_V 11 0x33c043b03080207020402170302020e010b02300701)) (_C 1 0 (_V 20 0xcf82bc0c4a0aec3ad428de7210ae602802b803180adc0cbc687c2ac032636f00a901b7829e06de0a7412d428403d00ad02308296080a0ac818942b102b30a2ee02818c0280) (_C 9 0 (_V 20 0xacc2bd07b20aec1e6828d4d0b0ae4ab802b801080adc04bc22d42ac012612500a90092829e024a0a740c482b404b80a580ab82b23b0304ae0a080f642b1020a0a2825c4280) (_V 19 0x18942bd080d0af00ea428d9a160ae557002b802100adc08bc45a82ac022624a00a90125029e04940a741cf0284018e0a5c06f8296055c0ac8081428203d90a2c0e782b0)))) (_V 17 0x6de0a883ad428d0b610ae44b002b803180adc0cbc687c2ac032602290a640f402b401e40a5804b02b203fc0a3c0acc28bb80a01140a0418c0280))) (_J 27 (_V 19 0xc890a6c0cf828dbf610ae5b3002b803180adc0cbc687c2ac03262d000a9016802a0013e0a600f402b407840a581b302b202b30a4c0acc292b80a02340a2413c8280) (_C 10 0 (_C 9 1 (_J 34 (_V 17 0x3cd0a8824cc2bc095c0a3432002b802100adc08bdc8282ae116a0ab008980c7828502a80a131c6018902b4010f0a580c1429404140a2822fc280) (_J 34 (_V 18 0x1e682a208190af017682bb0ddb0a342d842b912c00ae00c602b7032f1a1f0ab00c981ba428406de0a6024d82b4074a0a5804b02b22f0202ed0a38187828a) (_V 18 0x1b782a2016d0a6c18b828d0b610ae44b002b803180adc0cbc687c2ac032603140ad004a0296012c0ac810ac29301f70a4808d0291013e0a3c10c018c0280))) (_V 11 0x33c043b03080207020402170302020e010b02300701)) (_J 34 (_V 17 0x18942a21f400ae014a02b706360a200728287052f08090ab8ae242ac0526054d0a7c1a9028402420ad004702b2068c0a2c0b982b002ca0a0410ac280) (_J 34 (_C 11 0 (_C 7 0 (_V 20 0x15982bc0c4a0aec0cf828de7210ae602802b803180adc30082bd032f1a1f0ab00c98dbc02a406de0a802e4c28403d00ad02308296080a0ac80acc29206250ac6e02818c0280) (_V 19 0x15982bc04ae0a340f2c2b906400ae004202b701250a840fb82bd4507012f08b50ab004980414092829e01540a117cd190c80acc291a930eb00)) (_V 19 0x1dd02bc02b60a880cf828d0b610ae44b002b803180adc0dbc2a1032f1a1f0ab00c981b7829e03fc0a100f402b401e40a5804b02b203ba0a400acc28bb80a0b00)) (_V 19 0x24a02a203500aec04fc29b0adc0a343cb02b919000ae010802b7042f22d40ab010980dcc2b4e31601900ac8139c29304e70a4406a02b101f70a2eb4c02100280)))))) (_V 18 0x687c2b903180adc10142a1032f1a1f0ab00c9825802a5013e0a141b7829e012c0a700b4028403d00ad2e0580cf828202b30a2ee02b882415a4280))) (_V 22 0x31282b61a2e0a1c28bc0568483ae57120ab00c6c2860a500aa831282a926d80a9c28987d002a54a1f03e80a7056a828403e80a68485829708180a5024bc28c0d180a2c17302b005940a042158280)))))))))) 48 ⟨⟨⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a7⟩⟩⟩,⟨⟨⟨a8,a9⟩,⟨a10,⟨le_of_eq a11,le_of_eq (a11).symm⟩⟩⟩,⟨⟨a12,a13⟩,⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨le_of_eq a16,le_of_eq (a16).symm⟩⟩⟩⟩⟩,⟨⟨⟨⟨a17,a18⟩,⟨a21,a22⟩⟩,⟨⟨a23,⟨le_of_eq a30,le_of_eq (a30).symm⟩⟩,⟨a31,⟨le_of_eq a32,le_of_eq (a32).symm⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a35,le_of_eq (a35).symm⟩,a37⟩,⟨a38,a39⟩⟩,⟨⟨((a40).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) id),a41⟩,⟨a42,a43⟩⟩⟩⟩⟩,⟨⟨⟨⟨a47,⟨a49,a50⟩⟩,⟨⟨a52,⟨le_of_eq a53,le_of_eq (a53).symm⟩⟩,⟨a58,a59⟩⟩⟩,⟨⟨⟨a60,a61⟩,⟨a62,a64⟩⟩,⟨⟨a66,((a73).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a75,a76⟩⟩⟩⟩,⟨⟨⟨⟨a78,a79⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem costCaseL (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a28 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : w = 2*g+a-r := wm
 have a36 : 5*w ≤ 4*g+4*r-2*e+5*i+2 := wp
 have a38 : 2*xx ≤ r+i := xu
 have a39 : 0 ≤ y0 := yn
 have a40 : y0 ≤ 1 := yu
 have a41 : χ = 2*(χ/2) := by clear * - xe;omega
 have a42 : -xx-1 ≤ χ := xl
 have a44 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a45 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a46 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a50 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a51 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a53 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a54 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a56 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a57 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 exact _go 28 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 37 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cqfc72_0) (_L (_p _v2)))) (_B 6 (_B 5 (_L (_le _v2 (_n 1))) (_L (_p _v3))) (_B 7 (_L (_p _v5)) (_B 8 (_L (_p _v6)) (_L (_p _v7)))))) (_B 13 (_B 11 (_B 10 (_L (_le (_m 3 _v7) _v3)) (_L _cqfc72_1)) (_B 12 (_L _cqfc72_2) (_L (_le (_m 4 _v7) _v5)))) (_B 15 (_B 14 (_L _cqfc72_3) (_L _cqfc72_4)) (_B 16 (_L (_le (_m 2 _v11) _v7)) (_B 17 (_L (_le _v7 (_a (_m 2 _v11) (_n 1)))) (_L _cqfc72_12)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqfc72_5) (_L _cqfc72_13)) (_B 21 (_L (_le (_n (-1)) _v12)) (_L _cqfc72_14))) (_B 24 (_B 23 (_L _cqfc72_15) (_L (_le (_m 8 _v13) (_a _v2 _v8)))) (_B 25 (_L _cqfc72_16) (_B 26 (_L _cqfc72_6) (_L (_le (_n 32) _v15)))))) (_B 32 (_B 29 (_B 28 (_L _cqfc72_17) (_L (_le _v0 _v2))) (_B 30 (_L (_le _v1 _v2)) (_B 31 (_L (_bo (_le _v9 (_s (_a (_m 2 _v15) _v5) _v3)) (_le (_s (_a (_m 2 _v15) _v5) _v3) _v9))) (_L (_le (_m 5 _v9) (_a (_a (_s (_a (_m 4 _v15) (_m 4 _v3)) (_m 2 _v2)) (_m 5 _v0)) (_n 2))))))) (_B 34 (_B 33 (_L _cqfc72_7) (_L (_p _v17))) (_B 35 (_L (_le _v17 (_n 1))) (_B 36 (_L (_bo (_le _v18 (_m 2 _v24)) (_le (_m 2 _v24) _v18))) (_L _cqfc72_8))))))) (_B 56 (_B 46 (_B 41 (_B 39 (_B 38 (_L (_le (_m 2 _v25) _v16)) (_L (_le _v16 (_a (_m 2 _v25) (_n 1))))) (_B 40 (_L _cqfc72_19) (_L _cqfc72_20))) (_B 43 (_B 42 (_L _cqfc72_9) (_L _cqfc72_10)) (_B 44 (_L _cqfc72_18) (_B 45 (_L (_le (_n 1) _v14)) (_L _cqfc72_11))))) (_B 51 (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_B 50 (_L _0) (_L _0)))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_B 55 (_L _0) (_L _0)))))) (_B 65 (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_B 64 (_L _0) (_L _0))))) (_B 70 (_B 67 (_B 66 (_L _0) (_L _0)) (_B 68 (_L _0) (_B 69 (_L _0) (_L _0)))) (_B 72 (_B 71 (_L _0) (_L _0)) (_B 73 (_L _0) (_B 74 (_L _0) (_L _0)))))))) (_U 10 (_U 14 (_U 25 (_U 27 (_U 30 (_U 35 (_J 41 (_V 20 0x21800ad012102b521800a1c3e1c286322d01b35a0eb0c8ac06cd683aa12100a9012102a238ee0ac81be029a07340a0c9c4029634d00a50b7ac28c41780a2c73f02ae1be40a04a6b8280) (_J 41 (_C 13 2 (_C 10 15 (_V 14 0xa37103603080207030603040332061a02180302050e010b022e0701) (_C 19 0 (_C 13 1 (_C 11 1 (_V 20 0x57a82ba37300ae419282a904140a1c14b66a242ac052b2b890aa82dc82a405b90a800ad82b201ca0a740de029902600a0c2b3829802b60a4420fc29005670a2e70b80784280) (_C 13 0 (_V 19 0x1b00aecd0d6181c04b430d42ac012b08b50aab5091a883ecc87066a00ff859e053ec3004e828b6a2e3a01ab00) (_C 10 23 (_C 2 0 (_V 20 0x3c10af427302bc1fe00ae830402b901080ad420c8287012dbdb50ab004ac22d42aa042b0ac8086c29c05a80a6409282960ff00a3c139828e042b0a30092828b028a0ab811e8281) (_C 20 (-139) (_V 20 0x891c0af40d06603bc0cae180eebe8002b90135600ed4086c2be0306380e1c04b02ad52bc330eb00d1c2ab1c89330ea809ab003b201b1980e640abae039606570c0e3c06833038e026ac00e300770b038b0154a00eb807d320381) (_C 0 0 (_V 19 0x36d02bc2b980ae849402b901080ad40d1c2bf013e0b520a1c04b40400003ac02d20a10155c2b208000a64092829615cc0a3c1b6828e05570a300ab828b03520ab81828281) (_V 20 0x4082bd3c3c03900ae420a634ff081c04b44ed42ac012b08b50aa804402a48820fb325819013a0a58783bec3004e828b6a2e3a01)))) (_C 11 2 (_J 13 (_V 19 0x40f82bc05b00ae4061c103b802260aa475a828d062d062bf7c00aa821582a4042b0a8024b829b07be0ac02bcc28305660a5819f0282081f0abc159828b01700a283ac4280) (_C 2 0 (_V 20 0x42360af497382bc81200aec15ba883b813980ad423b42bf04860a344cb44cac0d73003aa0c020ac85dc829b1ae60ac005302952a320a5054642920c020a444b9c2af03740ab86cb8280) (_V 21 0x211b02bd1ed20af190402b9059a0aa4c5542bf090c0a3498b4aa782ac262b014ade0ea8b3282a416650a8060102b2021a0a6c24082b02a320a58a8c829218040a443da42af06e80ab87fdc280))) (_V 19 0x31b02bd12100aec14a02b501ca0a1c14b420242ac052b2b890aa80d6028406250ac804702b001a60a58273029406360a3c189428c068c0a2c0b982ae02ca0a0410ac280))))) (_C 11 1 (_C 10 18 (_C 11 0 (_C 7 0 (_C 1 0 (_C 2 0 (_C 9 32 (_V 18 0x1e6800ef41890003b901526a0edd08002b5f9cb0b03432c2bf012b800ef9342c286402d402b022d400ea9342c2b293ea0a6c45a82b092800a56a4d42af82800a2804c300380) (_C 10 16 (_V 12 0x103604410340033f03080207031c0218020e010b022e0401) (_V 18 0x42b0af419002b99a160ae004202b5031e0b06f10068f804b404ad57002aa026e0a6c0ab82b03b03024a0a50063c2af01250a2d00b80550280))) (_C 0 0 (_C 25 7 (_V 21 0x4d7d43bdf9860adc0876403b650800aa40494003c19d750afd00702be03cb0a1900b500ac08b5003aa92800a9a4a002a403cb0ac878e029b116a0ac1d6c82987cc30abceb6428b0cce0a2a00d4280) (_J 39 (_V 19 0xeb50af70e082b80c4a0adc0b602b601130aa410ac2a7078f0afc0cf82be032d032b7be00aa810ac2a404970a6c0f7c2b002b30a5818942af02b30a2ee02818c0280) (_J 39 (_V 9 0x23b022701400207402c010401200219010e) (_J 39 (_C 25 8 (_C 24 (-9) (_V 5 0x2440243012701240123) (_V 19 0xeb50af70e082b80c4a0adc0b602b601130aa421582c4078f0afc0cf82be032d032b7be00aa810ac2b304970a6c0f7c2b002b30a5818942af02b30a2ee02818c0280)) (_V 19 0x3ad42bd1e800ae40739083b803180ad462502c3033e0af80cb40cac0405003aa0c4a0a941bb028406250a80230829b080a0ac005e029505660a500acc28bb80a0b00)) (_C 10 16 (_C 24 (-9) (_V 8 0x444024301400224022301040120010e) (_V 5 0x2440127024101250133)) (_V 18 0xeb50af47a002b901ce420ee00c602b50c4a0b0c0cf82be032d032b0101400eab1c10230829b080a0ac005e029505660a5018942af02b30a2ee02818c0280)))))) (_V 18 0xeb50af47a002b901ce420ee031282b703180ad418c02c0033e0af80cb40cac0405003aac70408c20a6c20282b001780a54159829406250abc0acc28bb80a))) (_C 10 16 (_C 24 (-9) (_V 18 0x836013502400a3f073e030807070306a02c012303040332051901160302050e010b022e) (_C 9 31 (_V 19 0x1e682bd06400ae40aa02b701420aa414e02c104940b000a7028702850a1804b675d42ac012b08b50aa809282b302850ac8129829904ae0a0805502af020a0a2825c4280) (_V 11 0x10360341043f073e0308020702180302020e010b022e))) (_V 18 0xeb50af47a002b901ce420ee00c602b50c4a0afc0cb40cac0405003aac70408c20a6c20282b001780a541598294033e0a0818942af02b30a2ee02825b8280))) (_V 20 0x2b7510ef40f07603bc02cf500ee440482b7c6000ad4df60287c02dc02b0687c00ea9fb2c284e7210ac8d0f82b03c160a5805eda8394f9cb0a4b9c8429108090abdb0582ae64ac0a06937c280)) (_V 16 0x1e3c0a3b10360807c02c030403320619021803020f0f050e030c010b022e0701)) (_J 13 (_V 18 0xeb50a3431282bb1e800ae40739083b803180ad40cb40cac0405003aac70408c20a6c20282b001780a541598294033e0a0818942af02b30a2ee02825b8280) (_C 7 2 (_V 19 0x30082bd033e0a3431282bb05660ae87a002b901ce420ee00c602b5032d032b0101400eab1c10230829b080a0ac005e029505660a500acc29206250abee02818c0280) (_V 19 0x4b9c2bd19620ae848402b905280ad40728287052d08090ab014acae242aa03580a1018942b2011c0ac0069829609cc0a501a3029206250a440b982ae02ca0a0410ac280)))) (_V 19 0x31b02ba12100ae414a02b501ca0a1c14b420242ac052b2b890aa80d6028406250ac804702b001a60a58273029406360a3c189428c068c0a2c0b982ae02ca0a0410ac280))) (_V 18 0x8b500ae00ee02b503b80a1f0c1820b420ac201412202a402440a8021d02b201e00a0c190029607880a501ec428c0a040a2c0ee02ae02a00a041720280))) (_V 18 0x24200ad829402b503940a1c0c6c2860a2d10120ab028ad5c482aa06b00a1031282b202380ac00d3029613980a5024bc28c0d180a2c17302ae05940a042158280)) (_J 40 (_V 20 0x1cfc0aa012102b528780a1c3e1c286322d02925a0eb0c8ac06cd683aa12100a9012102a238ee0ac81be029907340a0c9c4029634d00a50b7ac28c41780a2c73f02ae1be40a04a6b8280) (_J 40 (_Z 50 40) (_J 40 (_Z 30 40) (_J 40 (_C 19 0 (_V 5 0x40360128202a011b0130) (_C 14 2 (_V 19 0xf48003b70c3e880ed894802b506900a1c14b4286b42db42b94800a9094802a21cfc0a7eb1f02b23f080a747a402b08ca00a5957202942d400a0b31bc28cb7840a2f3b90280) (_C 13 15 (_V 20 0x2e600ae304002b7ae240ad808402b50de40a1c0c6c2860a2d0a2b08400a9008402a20a3a0ac82b6029d06080a6404202980c940a5824bc28c0d180a2c17302ae106c0a042158280) (_C 11 0 (_C 10 32 (_C 25 9 (_C 9 128 (_V 20 0xd180af2ba602bb20a00ae00e92003b722d40ad844302a908040a1c0f94286022d022b574c0a984c702a4110c0a8462f82b2095c0a74749029902840a540f3428c04140a282618280) (_V 21 0x16f7c2bc034b340eede8a82ba33ba0ae40414d83b6513a0aa43cb43cac0696683a660b20a9144e82a113690a7d6f302b23e7b0a7144e829b0bb80a581c982940f4b0a482a4829109060a08f45428e)) (_C 19 1 (_C 2 0 (_V 21 0x2085783bc0173400eee6cb82b92e680ad4c1c02bd01a40a1c52c42862d2d2d2b0598800eaae6802a52e680a881cfc29f05ff0ac86c4829d2cc40ac08ca029615720a50b7842921fb60a44a1a4280) (_C 13 16 (_V 22 0x14f282bc7bc00aecd4a02b90f780ad4e4c02be03340af444e82870a8d0a183cb43caeb2002aa3de00a943de02a26e1f02cb0ac815902b012de0a584b7829207b60a441c982ae05460a0432b4280) (_V 22 0x13d95e0ef005cd003bb94260ae4b9a02b50119400ef80ae42862d2d2d2b0b74800eaae6802a52e680a89209828411030a7c085c2b250640a6d6e902b0389a0a5071342922dc60a45858828223280a2a36cc280))) (_V 22 0x105360ef1ef002bb5ba40ae8c5882b95dc00ae03de02b503c00a1c69742860f2d0f2b3de00a943de02a23bb00a102b0c29f1a270ac84b78294096f0a483d0829120760a08b74828e0bb80a28571c280))) (_C 19 1 (_C 2 0 (_C 13 16 (_C 25 9 (_V 22 0x88a20aec97382ba42360ae49cc02be1ba00af44cb44cafa7002aa13980a984e602a40c020ac8121829d03da0a6c1d382b019bd0a0c4930296059a0a5054642920c020a444b9c2af03740ab86cb8280) (_V 21 0x27f02bc20240ad829402b552800af8b9802bd0de40a1c0c6c2860a2d0a2b47000aa8a5002a50a500a8807e82b202380ac036702980c940a5024bc28c0d180a2c17302ae05940a042158280)) (_V 22 0x5ef4a0eecf5c82ba93120ae40c602b51cc00af43cb43cac0de9003aa0c600a900c602a203180a7840d829d1c520a6c6f482b007bf0a0c20802960abe0a5035fc2923c0a0a407ae42af03980a287bc0280)) (_V 21 0x4610af00451b83bb0e7e0ae87c382b901080ad414b414aed7002aa04200a9004202a2c43203020a74129829b05ae0ac00fa029602620a50146429201cc0a442288290073f0abc2210280)) (_V 20 0x24d440eeede102b912900ad40d2028719870a1968b568ac07a4003aa4a400a904a402a20e7e0a7d58f82b20f480ac07e1028346500a58ab902945bc20a48d8902824f470a321bd8280))) (_C 19 1 (_C 13 16 (_C 10 34 (_V 16 0xa3c103b1e39c0370807030403320619021803020f0f050e030c010b022e0701) (_V 22 0x2940af04c402bb04b00ae4bc002b757120ad804202b504e20a1c14b414ac10802a401080a88115c2b201780a6418c8283064a0a58096028f014a0abc157c28c064a0a2c09882ae01c20a0413c4280)) (_C 13 20 (_C 11 8 (_C 13 19 (_C 11 6 (_C 13 18 (_C 11 4 (_C 13 17 (_C 11 2 (_C 10 36 (_C 2 0 (_V 20 0xa3200aec0e9d703ba02100ad558e42c522a60b1028b428ac08ab003aa08400a9008402a209330a7c43c42b22ecc0a748ea829b11560ac0325029511530a384c0428c14640a28067c280) (_C 25 9 (_V 9 0x203701290a46014505260124012101320119) (_V 21 0x3500aec059c683ba07380ad4e7002c6072d072bf0800aa873802a507380a880fb0284013e0a7f8ccad86c1e102b0050e0a580f00294050a0a08206c28c06ee0a2da8282d7c280))) (_C 25 9 (_C 7 4 (_V 21 0x5c00aec0421083ba0c020b1818c02c50c4a0b1015982c3032d032b9e400aa80c602a603180a9016a829b04f20ac015a428301a00a58089829402b30a480cf828206250abee02825b8280) (_V 21 0x81800add5c482b612e70b1829402c519620b0c5cc02c206f20a1c14b414ac14a02a605280a9018942b2040c0a6419d02838418064a0a581a3029206250a440b982ae02ca0a0410ac280)) (_V 23 0x10960aebc0e404202b508400b1611100f402c2fa07012d012b11000aa810802a501080a882cca20c1a80c0508296780f422f01130a30050828b7a2e5a01fd00))) (_V 21 0x60800add5c482b601080ad431b02c317300b081bc8287052d052b04200a9004202a2051d0ac80c10299056c0a0e1060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_C 10 40 (_C 11 3 (_J 13 (_V 3 0x239010d010f) (_V 21 0x2a45783ba09480ad5858828d7e5e0b100465003c22d2d2d2b06d0800ea894802a409480a888c1828411030a7c9cdc2b250640a6cda102b0389a0a50c1fc2910eb00a40713428b23280a28b144280)) (_V 13 0xc0372844124306070704011f053206190502140f090e050c0501)) (_C 2 0 (_C 25 9 (_C 10 41 (_V 21 0x2ac8983ba346a0b18ce402c5c5190b10065f403c24c040b0464b464ac18cb003aa19c80a9867202a415190a7c98082b274fe0a75924029b31960ac07dc829526020a4468d428e32fa0a283638280) (_V 22 0x3fd00ad833082c610800b1449982c110b00b03a01c20b420ac97002aa08400a9821002a406010ac804b82b00c6d0a0c215829601ba0a5024cc292a40206610abc180428c02160ab82c8c280)) (_V 23 0x740c03ba08400ad508002c50cc20b0c49982c110b00b03a01c20b420ac04b7003aa21000a9421002a2023f0a7825b82b0042d0a0c215829601ba0a5024cc292a40206610abc180428c02160ab82c8c280)) (_V 22 0xd0f00ae821002b535e10b10ff282c35bfe0b054dc02c004880a1ca0b4a0ac0713003aa21000a9021002a215c50ac838982b029ae0a5822882942dff0a480cd02821fe50abc781428c0a6e0ab8debc280)))) (_V 21 0x60800add5c482b601080ad431b02c117300b001bc8287052d052b04200a9004202a2051d0ac80c10299056c0a0e1060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_J 13 (_V 3 0x239010d010f) (_C 10 44 (_V 20 0x3a75c0ee808402b522a60b08bb3028da3200b0028b428ac08ab003aa08400a9008402a2276d0a1024cc29f10f10ac88ea829b11560ac0325029511530a384c0428c14640a28067c280) (_C 25 9 (_V 22 0x5cc60ae814982a9460c0b0c4de828d38400b0065182bf092d092b7cc00aa88c182a60e6e0a9014982a103670a7c3b642b210140a6c0f982b00b520a500bc029209b30a440ae428b07080a282374280) (_V 23 0x15ba883ba13980ad673002c325ce0b08121828d42360afc6e802be132d132b035cc00ea939802a513980a881e5829e03da0a6c6b982b00aab0a0c4930296059a0a5054642920c020a444b9c2af03740ab86cb8280))))) (_V 21 0x60800add5c482b601080ad431b02bf17300af81bc8287052d052b04200a9004202a2051d0ac80c10299056c0a0e1060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_J 13 (_V 3 0x239010d010f) (_C 11 7 (_V 21 0xfc5b103ba2f700ad40bbf083c00228300e3419dd403bee62de62b275e000eaaf7002a42f700a8b69582845e830a7f15a02b201da6a0e6c04ebc03b01b3a0a5404184839483090a4bd360291ceea0a2b9620280) (_C 0 0 (_C 10 49 (_V 16 0x103cc0370a4203411e40080703040332061902180f0f050e030c010b022e0401) (_V 22 0x6967680ee9bd802b501b4ac0f080cd73038d07c3d00ef81c51d83bd021c0ab408702ab4711800ea806f6003a46f600a8a0edc29f01708c0ec80b069839b02388c0ec2b59829601f9d20e5006a93c39201dfec0e4769582aff87a0a2809e750380)) (_V 21 0x2a45783ba09480ad4b1442c161620a340465003be7e5e0af4b4b4b4ac1b42003aa25200a9025202a223060a10440c29f27370ac9419029b36840ac0e2682940eb00a48c1fc2910d9d0a2c8ca028a))))) (_V 21 0x17300af182002b757120ad804202b50c6c0af41bc8287052d052b04200a9004202a2051d0ac80c10299056c0a0e1060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_J 13 (_V 3 0x239010d010f) (_V 20 0x10900af0d1f82b607380ad464c828d232d232b0116800ea873802a407380a8818d829f214f0ac80e3829b08b40ac0251028319460a584b0029428870a308a9828b02120a287ea4280)))) (_V 20 0x126a20ee829682b909480ad406902872d2d2d2bf4800aa894802a409480a881cfc29f2b1f0ac81e902b00fc20a0c8ca029615720a506c48282052d0a3cd19c28c2de10a2d0dec280)))))) (_C 19 0 (_C 13 5 (_C 2 0 (_V 18 0x7b80ae0b9802b70a500aa03790287031b0a1828b40568483ac0a2b57120aa831282b208180a6404202980c940a5824bc28c0d180a2c17302ae05940a042158280) (_C 13 4 (_V 18 0x2e600ae429402a80de40a1c0c6c2860a2d015a120eb028ad5c482aa07b80a1031282b208180a6404202980c940a5824bc28c0d180a2c17302ae05940a042158280) (_C 10 10 (_V 15 0xa3a1037030808070306c02c03040332061902180302050e010b022e0701) (_C 1 0 (_C 11 0 (_C 7 0 (_C 9 41 (_V 18 0x12b800eec0651a83ba0414000ee508002a8d8cb0af8079a003bd2c0b0a1900b500ac08b5003aaafcb0a10b02c2b293ea0a6c45a82b050800a5728d42af82800a2804c300380) (_V 18 0x2aa0ae9d4e00f402b758160ad804202a801130af80f502bd012d012b34c00aa804b029b01a60ac0050829601550abc050828b7a2e5a01fd00)) (_V 20 0x4aa0af210e80f402b701080aa00b342bdfa07012d18b50ab004ac22d42aa9e0401130aca0064050829601420a48044c291422f7a2e5a01fd00)) (_V 19 0xc6c0af05cc02b705280aa01bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a661060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_J 13 (_C 10 11 (_V 15 0x73b10370a3d0f080807c02c03040332061902180302050e030c010b022e) (_V 19 0xf5028d5a3b03d00adc04202a8843dfa0701130a1804b462d42ac012b08b50aaa7810044c2b2801901420a5908bc050828b7a2efd00)) (_Z 59 13)))))) (_J 13 (_V 17 0x111a828d92d00adc15b1183b609480aa021c4286092d092b0304800ea8a040284068c0a7c21c42b22a7e0a6c60902b00b520a54a878282125a0a28d0f4280) (_C 13 11 (_C 11 11 (_C 13 10 (_C 11 9 (_C 13 9 (_C 11 7 (_C 13 8 (_C 11 5 (_C 13 7 (_C 11 4 (_C 10 19 (_C 11 3 (_C 13 6 (_C 10 15 (_C 11 1 (_C 20 (-125) (_C 10 12 (_V 20 0x3a7f028d032fa00edc29c2883b633900aa1a3502c9a14898080b1cc8b74cac3196003aa898e0a10a8c829f4c040acb248029b632c0ac0fb902964c040a44d1a828e65f40a286c70280) (_C 7 2 (_V 18 0x3a7f028d032fa00edc84fa883b633900aa005f0503caa8d40b268520c8b74cac5f32003aa1f220a106bf829f0124580e6ef9902b03ee40a5951a82af65f40a299c80280) (_V 19 0x5280aa04b9c2ca19620b1c5cc02c506f20a1c14b6b4242ac052b2b890aa80f7028406250ac810302998418064a0a581a3029206250a440b982ae02ca0a0410ac280))) (_C 10 12 (_C 11 0 (_V 19 0x4de828d38400adc0699183b609480aa065182ca092d092b0121800ea85ed828403670a7c26cc2b210140a6c24302b00b520a5026cc29102f00a4016a428b07080a282374280) (_V 13 0x284a12490607c02c0704011f053206190502140f090e050c0501)) (_C 7 2 (_V 18 0x17660a3546402b704c2800ed814a02a826020b2843882c90548052d0261400ea83ec428402b30a7c74f029b130a0ac00fa0297064a0a5421c42af0a320a282940280) (_V 18 0x5280aa04b9c2ca054819620b1c5cc02c506f20a1c14b606002ac07400a1018942b2040c0a640b9829603640a501a3029206250a440b982ae02ca0a0410ac280)))) (_C 0 0 (_V 16 0x3481e470a4610450807c02c03040332061902180f0f050e030c010b022e0401) (_V 19 0x5280aa010ac2c80c6c0b1c5cc02c506f20a1c14b6b4242ac052b2b890aa80f7028406250ac810302998418064a0a5818d828f06250a301a3028b02e60ab80b28281))) (_V 19 0x4202a8d44603500b16e81c04b44ad42ac012b08b50aaa5813ecc9406404c829610146a2ffb0c013a0a2da8b8e8040454280)) (_C 11 2 (_V 20 0x361a0a34105e983b619c80aa0e4982c69c400b1417802c3192d192b02e5800ea9109828409c70a7c724c2b22ab40a6c5cb02b01f720a50724c29102f00a383ee428b13880a285bf4280) (_C 10 16 (_V 13 0x124728460607c02c0704011f053206190502140f090e050c0501) (_C 0 0 (_C 9 53 (_V 19 0x5d9828d05280aa054642c917460b1d46402c50f340b1014b40429243ac052b2b890aa84794284079a0ac80cf029b06f60a641928295079a0a442e8c2af0a320a285f3c280) (_C 10 17 (_V 10 0x4002b6084a05490548802a0204011f041b0430040e) (_V 20 0x4860a3622882b613980aa097382ca42360b106e802c1132d132be9c00aa823b42840c020ac80f6829b074e0ac04930296059a0a5054642920c020a444b9c2af03740ab86cb8280))) (_C 7 6 (_V 18 0x33e0a340421083b603180aa03ad42c906300b2031282c705c00b140cb40cae79002aac70405aa0a6c13c82b001a00a58089829406250abc0acc28bb80a) (_V 19 0x5280aa04b9c2c9042b0b2065882c417300b041bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a6610601928296068c0a48189429102e60ab80b28281)))))) (_V 16 0x1e440a4310410807c02c030403320619021803020f0f050e030c010b022e0701)) (_V 20 0x1f540a3718002a8015a120f0c08c4d83c20150b00f0700b700ac1a1f003aa5dcb0a1210842b20a280a6cd0f82b0c0160a58c5a8294947a0a4a1084291ad090abd114428b2a160ab8041f7c380)) (_V 19 0x5280aa031b02c217300b041bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a661060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_C 10 22 (_C 7 10 (_V 17 0xa87828d056c460ed825202a822a60b0e4b402c1092d092b0304800ea8a040284068c0a7c21c42b22a7e0a6c60902b00b520a5421c428c125a0a28287c280) (_V 19 0xb632438dc6000aa015644c3c3056c460f0830f0003c1046b6e0f0300b700ac1a1f003aa05728d0e13632c29f0235b70ec806eef839b343e0ac3c6002950235b70e46a6dc28202b6230e38061e0038a)) (_V 20 0x1f540a3718002a8015a120f0808c4d83c00150b00eff00b700ac1a1f003aa5dcb0a1210842b20a280a6cd0f82b0c0160a58c5a8294947a0a4a1084291ad090abd114428b2a160ab8041f7c380))) (_V 19 0x5280aa031b02c017300afc1bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a661060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_C 10 26 (_V 19 0x1d3f828d0ab2260ed867202a8346a0b00065f403bf4c040af864b464ac18cb003aa83ab0a10546429f26020ac9924029b31960ac07dc829526020a4468d428e32fa0a283638280) (_V 20 0x1f540a3718002a8015a120f0008c4d83be0150b00ef700b700ac1a1f003aa5dcb0a1210842b20a280a6cd0f82b0c0160a58c5a8294947a0a4a1084291ad090abd114428b2a160ab8041f7c380))) (_V 19 0x5280aa031b02be17300af41bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a661060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_V 19 0x259682bc6e700a3428fbd03b62f700aa0052c403bd2e2d2e2b06b0000eaa043828412e70a7cc3e02b25ee20a6cd6002b005720a54d1a82941a350a48c3e029129620a28b7a0280)) (_V 19 0xc6c0af05cc02bb05280aa01bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a661060192829606360a3c189428c068c0a2c0b982ae02ca0a0410ac280)) (_V 19 0x1637403bb02027e0ee80cc5d038d0318000ea00c002ad03000aac687c003aa0585620e12b42429f036a960ec8060ac839bd0f80ac0069918396021fba0e500404fc3910269570e300ad88c38bb1ba0a280b15a8380)) (_V 19 0x27c0ae80f402b901080aa3e81c04b462d42ac012b08b50aab8010044c2b2801901420a5804f828f01130a30050828b7a2e42095a01fd00)) (_V 19 0x16ccc03b904954c0e3415a8003a805400ab415002ab2db6400ea8209e34384ee800a7c15e79c3b20224180e6c05b6c83b003639a0e580cdb9839401013f0e4c0404fc3910478a80e3013fc3438bb6660a28156864380)))) (_V 17 0x45a80ad810802a80207042d402c042b350506120a127c7c122c2b2021903200a5807a029402680a08122c28c04140a2c1874280)))))))))))))) 46 ⟨⟨⟨⟨⟨⟨a0,a1⟩,⟨a2,a3⟩⟩,⟨⟨a4,a5⟩,⟨a7,⟨a8,a9⟩⟩⟩⟩,⟨⟨⟨a10,⟨le_of_eq a11,le_of_eq (a11).symm⟩⟩,⟨a12,a13⟩⟩,⟨⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨le_of_eq a16,le_of_eq (a16).symm⟩⟩,⟨a18,⟨a19,a20⟩⟩⟩⟩⟩,⟨⟨⟨⟨a22,a23⟩,⟨a25,a26⟩⟩,⟨⟨a27,a28⟩,⟨a29,⟨⟨le_of_eq a30,le_of_eq (a30).symm⟩,a31⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a32,le_of_eq (a32).symm⟩,a33⟩,⟨a34,⟨⟨le_of_eq a35,le_of_eq (a35).symm⟩,a36⟩⟩⟩,⟨⟨a38,a39⟩,⟨a40,⟨⟨le_of_eq a41,le_of_eq (a41).symm⟩,a42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a44,a45⟩,⟨((a46).imp id (fun _q0=>((_q0).imp id (fun _q1=>((_q1).imp (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩) (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩)))))),a50⟩⟩,⟨⟨((a51).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩)))),a53⟩,⟨a54,⟨a56,a57⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem costCaseB (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r)
 (wi:w≤r+i) (wc:w≤2*r+i) (away:2*g+3*c≤r+i ∨ a+2*g≤w+r) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : g ≤ r := gr
 have a36 : 2*g ≤ w+r ∨ 2*g-i ≤ r := far
 have a39 : 2*g+3*c ≤ r+i ∨ a+2*g ≤ w+r := away
 have a41 : 2*xx ≤ r+i := xu
 have a43 : y0 ≤ 1 := yu
 have a44 : χ = 2*(χ/2) := by clear * - xe;omega
 have a45 : -xx-1 ≤ χ := xl
 have a47 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a48 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a49 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a52 : D+u ≤ χ+g ∨ z+a+g-w-r-e-5 ≤ 5*χ := by clear * - tie xl yu;omega
 have a53 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a54 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a55 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a56 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a57 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a59 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a60 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 have a61 : w ≤ r+i := wi
 exact _go 28 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 37 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cqfc72_0) (_L (_p _v2)))) (_B 6 (_B 5 (_L (_le _v2 (_n 1))) (_L (_p _v3))) (_B 7 (_L (_le (_g _v0) _v4)) (_B 8 (_L (_p _v5)) (_L (_p _v6)))))) (_B 13 (_B 11 (_B 10 (_L (_p _v7)) (_L (_le (_m 3 _v7) _v3))) (_B 12 (_L _cqfc72_1) (_L _cqfc72_2))) (_B 15 (_B 14 (_L (_le (_m 4 _v7) _v5)) (_L (_le (_m 2 _v7) (_a _v4 _v0)))) (_B 16 (_L _cqfc72_3) (_B 17 (_L _cqfc72_4) (_L (_le (_m 2 _v11) _v7))))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_le _v7 (_a (_m 2 _v11) (_n 1)))) (_L _cqfc72_12)) (_B 21 (_L _cqfc72_5) (_L (_le (_n (-1)) _v12)))) (_B 24 (_B 23 (_L _cqfc72_14) (_L _cqfc72_15)) (_B 25 (_L _cqfc72_16) (_B 26 (_L _cqfc72_6) (_L (_le (_n 32) _v15)))))) (_B 32 (_B 29 (_B 28 (_L _cqfc72_17) (_L (_le _v0 _v2))) (_B 30 (_L (_le _v1 _v2)) (_B 31 (_L (_le _v15 _v3)) (_L (_al (_le (_m 2 _v15) (_a _v9 _v3)) (_le (_s (_m 2 _v15) _v0) _v3)))))) (_B 34 (_B 33 (_L (_al (_le (_a (_m 2 _v15) (_m 3 _v7)) (_a _v3 _v0)) (_le (_a _v5 (_m 2 _v15)) (_a _v9 _v3)))) (_L _cqfc72_7)) (_B 35 (_L (_le _v17 (_n 1))) (_B 36 (_L (_bo (_le _v18 (_m 2 _v24)) (_le (_m 2 _v24) _v18))) (_L _cqfc72_8))))))) (_B 55 (_B 46 (_B 41 (_B 39 (_B 38 (_L (_le (_m 2 _v25) _v16)) (_L (_le _v16 (_a (_m 2 _v25) (_n 1))))) (_B 40 (_L _cqfc72_19) (_L (_al (_le (_a _v12 _v8) (_a _v18 _v15)) (_le (_s (_s (_s (_s (_a (_a _v6 _v5) _v15) _v9) _v3) _v2) (_n 5)) (_m 5 _v18)))))) (_B 43 (_B 42 (_L _cqfc72_20) (_L _cqfc72_9)) (_B 44 (_L (_le (_m 2 _v19) _v14)) (_B 45 (_L _cqfc72_10) (_L _cqfc72_18))))) (_B 50 (_B 48 (_B 47 (_L (_le (_n 1) _v14)) (_L _cqfc72_11)) (_B 49 (_L (_le _v9 (_a _v3 _v0))) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_B 54 (_L _0) (_L _0)))))) (_B 64 (_B 59 (_B 57 (_B 56 (_L _0) (_L _0)) (_B 58 (_L _0) (_L _0))) (_B 61 (_B 60 (_L _0) (_L _0)) (_B 62 (_L _0) (_B 63 (_L _0) (_L _0))))) (_B 69 (_B 66 (_B 65 (_L _0) (_L _0)) (_B 67 (_L _0) (_B 68 (_L _0) (_L _0)))) (_B 71 (_B 70 (_L _0) (_L _0)) (_B 72 (_L _0) (_B 73 (_L _0) (_L _0)))))))) (_U 11 (_U 16 (_U 25 (_U 27 (_U 35 (_J 31 (_J 42 (_J 15 (_V 19 0x13b828f423742074930012f08b50ab804b422d42ac01080a9108881810061829e641ac8173815011e0a0b9031082c0bb0280) (_J 32 (_V 19 0xf982a0035a0a3f18df6cc00cbc687c2ae032d1a1f0ab00c602a4c6221204ac1e05120a680960297a815c60d02ac0a33182c0610280) (_V 20 0x16e00a802b9828f06d00ad812f82b706d00a203e1c2b0192fd9ad0ab864b766b42ac12f80a9012f82a207360a68047828313880a5c37f02951b9e0a346a1828c02120ac45fc8280))) (_J 42 (_C 13 2 (_C 11 1 (_C 10 18 (_C 11 0 (_C 13 1 (_V 19 0x1d500af06e582bb03c60aaba87c0cbc687c2ae032d1a1f0ab01b782a4036f0a8404c029e02060a74706c076029a06020a600c042940aca0a48702c075c280) (_J 32 (_V 8 0x120023a03090104021a010201100101) (_C 19 0 (_C 10 16 (_C 20 (-3) (_C 1 0 (_C 0 0 (_C 25 7 (_C 7 0 (_C 10 15 (_V 7 0x2440108202e0104011e01190110) (_V 21 0x16c20af43f802bc5c3b03c60aa81d002c416160b0c36f02c20d520b001e3c2b0032f032d25800ab01b782a606de0a901bb829b012c0acd7060b8500e802b205c20a2c18c0280)) (_V 16 0x320083b1038134303410a3e0808c02e03040619021801140313051002310401)) (_J 39 (_V 3 0x12702420125) (_J 39 (_V 9 0x2270141023e0208402e0121010402190110) (_J 39 (_C 25 8 (_C 7 0 (_C 20 (-139) (_C 10 15 (_V 16 0x320023b10380a470341040908080307c02e0304061902180114051002310401) (_C 2 0 (_V 17 0x268582bd18900af004202b704c20b2009302c7079a0b1412b82c002b30ac004bc04b557002ac04b80a6c0ab82b3024a0a5804982b2020a0a2c0840280) (_V 18 0x6bfcfa0ef42fa8003bc0135600edc0bcf703c804cce80f1c10ac2c605beb40f140510e03c0012c0abc155c2ad647d000eb00daf2039b0323e80ecc0abae03970266740ec80437b038c47e00a2c09ab00380))) (_C 24 (-9) (_V 5 0x2470244012701240123) (_C 2 0 (_V 17 0x73ea03bc074b0aa9b1a82c850960b1fcd002c595c00b0159802b0202f202d0116a00eb0a12c2b524c00a7927d429b08b50acc83d429641400a2d0800280) (_C 10 15 (_V 7 0x2490108202e0104011e01190110) (_V 17 0x61c02b803c60aa827c82c906630b2036f02c703460eb50b140cf82c0032f06de0ad404b029eb81b030e0a6013e42b202b30a32e02c18c0280))))) (_V 16 0x320083b1038134503410a3e0808c02e03040619021801140313051002310401)) (_V 7 0x4440141023e0225012101040110)) (_C 24 (-9) (_V 8 0x4440141023e02240223012101040110) (_V 5 0x2440127024201250135)))))) (_C 24 (-9) (_V 11 0x1e582bd03200af190df210804fc04b432002ac6423641b64336417) (_V 20 0xc020a8108d82bb32080ae00b342aa2cca0b08b0902c104860b004768288132f02722f0eb84cb695bc2ac16650ad44b9c29e10f60a70399829915190a5c54642940c020a4c0dd02b1))) (_C 24 (-8) (_C 9 31 (_C 24 (-9) (_V 18 0x32008380137024307400a3e030907080307a02e012303040519011703020510010c0231) (_V 18 0x7b20a8032002bc02840aa824a02c30d180b082a2028803e50a1c08bc0793a83ae022d116a0ab012502b502a80a103a70299095c0a080f3428d04140a2c4b88280)) (_V 18 0x120043b10380237054204410e400a3e0809040801070223010402170214060205100431)) (_V 21 0x6010a801e682bb30500ae00a102aa09280b041ee42c00bd20af83b0028806010a1c08bc05e2a83ae022d116a0ab012502b5f7040b3a0a641e6829803cd0a50078428205e90a400e182b1))) (_C 10 15 (_V 19 0x155c2a0055c0aec49402b801080adc36d02c0013f031e0a242d4828805570a1c04bc0400003ae02d20a102000299024a0a5c0ab829403470a081b6829003520ac42544281) (_C 1 0 (_C 24 (-9) (_C 7 0 (_V 21 0xc3820af415982bb02d80ae0044c2aa0c020b0c57982c201df0b040b502be032f032d7be00ab03c782a40af30a8c1e3c2a104970a6c0f7c2b302b30a5c0acc294015f0a0805a8290b80b) (_V 18 0x320203c083b063713430c420a3e020806230d0404160215011403130302051002310701)) (_C 2 0 (_V 18 0x1acc2a05b900af033702bb05280adc7d502c30f960b0414fc2da02be45070e560ac014bc192829b0b720a5819b829305b40a4007d028c064a0a2c0e74280) (_V 19 0xacc2a016080aec6e402b802d80aa827982c310000b0807382c10b7c0b0014fe682014bc20002b503720a5c159829402b30a4c0bac29205be0aca68c41e74280))) (_C 24 (-9) (_V 18 0x32008380137024207410a3e030907080307a02e012303040519011703020510010c0231) (_V 20 0xc020a8108d82bb6d680ae028e42aa3ba20b087d5c2c125ce0b004cfc197c288132f5d600ab877442b523dd0a740bac2990dad0a5c54642940c020a4c4b9c2b203740ac46cb8280))))) (_C 25 8 (_J 15 (_V 21 0x170420ef44b002bc05660aec06802b70c020a3c0bc02bf0c4a0af80cbc0cb749002ac01780a9805e02a4074a0a6c1a482b302290a0c159829502b30a500cf828206250acae02c25b8280) (_C 7 0 (_V 19 0x739083bd1e800af015982bb03180adc30082c1033e0a3c31282be032f032d0101400eb31c10230829b080a0acc05e029605660a540acc29406250acae02c18c0280) (_V 19 0x18942a012100af065882bb05280adc4b9c2c101ca0a2014bc20242ae052d2b890ab00d60284011c0acc069829709cc0a541a3029406250a4c0b982b102ca0a0410ac280))) (_V 21 0x15ba883bd0c020a8204802bc42360aec4e602b74b9c0afc4cbc4cb40d73003ac25ce0a944b9c2a11bd40a105dc829b1ae60acc05302962a320a5454642940c020a4c121828203740ac43334280))) (_V 8 0x403d023a0108202b0104011e01190110)))) (_J 32 (_V 11 0x120063b023a0208402e010402190102031101100101) (_V 20 0x42b0a807f802bb09cc0ae830402b801080adc20c8288012fbdb50ab804b422d42ac01a60a1016a0299024a0a5c086c2820ff00a441398290042b0a34092828c028a0ac41a54281))) (_C 19 0 (_J 32 (_V 18 0x4c42a03437bc08012f19b50ab804b422d42acd4246a218c048819c81801760a540b6828201540a39d430d0c40d3c280) (_C 13 1 (_V 20 0xdcc02bc02b60a8057a82b9064a0aa81050288052f9a890ab814b4ae242ac0b720a9016e42a103780a6410a82830ace0a60159c29402b60a4c072828202d80a4a70c40eac280) (_J 15 (_V 18 0xeb50a3c7a002bc01ce420eec31282ba03180adc0cbc0cb40405003acc70408c20a6c20282b301780a581598295033e0a0818942b202b30a32e02c25b8280) (_C 7 2 (_V 19 0xcf828f1e800af00739083bb0c4a0ae815982b903180adc30082be032f032d0101400eb31c10230829b080a0acc05e029605660a540acc29406250acae02c18c0280) (_V 19 0x48402bc06250a8065882b905280adc4b9c2be01ca0a2014bc20242ae052d2b890ab00d60284011c0acc069829709cc0a541a3029406250a4c0b982b102ca0a0410ac280))))) (_V 19 0xd0f82bb03140ae875a82b918700ae00f182aa032f032d06de0a900dbc2a1012c0a7ae06c0bd028305660a600acc294033e0a083008292018a0acae02c17fc280))) (_C 19 0 (_J 15 (_V 3 0x10f02390111) (_J 32 (_V 18 0x4c42a002da0a3cd0def02004bc66d42ae012d08b50ab35091a8862064f00f205eb854055028e750c34317500) (_C 13 0 (_V 19 0x1b00af3ec80d0de182004bc30d42ae012d08b50ab35091a8847066a00ff85de057ec3404e828c6a313a01ab00) (_C 10 23 (_C 13 1 (_C 2 0 (_V 20 0x9cc0af410ac2a01fe00ae404202b703c10afc30402be08320a2004bef6d42ae012d08b50ab0086c29c05a80a6409282970ff00a441398290042b0a34092828c028a0ac411e8281) (_C 0 0 (_V 16 0xa3d03201e390340103e0808c02e0304061902180f110510030d010c02310401) (_V 20 0xf0f7ec8020aa350004082bf03900afb082004bc4ed42ae012d08b50ab004402a488215819013a0a5c7843ec3404e828c6a313a01))) (_V 19 0x39c842a001dd000ee718002b702cf500ef8df60288c02fc02d0687c00eb21b50284343e0accf058297017b6a0e57ba00291e7210a37e72c28c6c160ac4202428a64ac0a06937c280)) (_C 11 2 (_C 2 0 (_V 20 0x25ce0af604802bc0c020a80121828f056ea20ee84e602b708ed0afd08d82be132f132d035cc00eb05dc829b1ae60acc05302962a320a5454642940c020a4c4b9c2b203740ac46cb8280) (_V 21 0x56a82bd0c020a80121828f0165a20ee80dd02b70f490afd08d82be132f132d0158400eb040902a408120a841d3829b0ac20acc3b602970c820a5454642940c020a4c2b542b203740ac44c70280)) (_V 19 0x48402bc06250a8014a02b70c6c0af80728288052f08090ab814b4ae242ac03580a1004702b301a60a5c273029506360a44189428d068c0a300b982b102ca0a0410ac280)))))) (_J 15 (_V 3 0x10f02390111) (_J 32 (_V 18 0x1310a800b6828f336a0ae8d0def02004bc04b444002abd4246a218c048819c81801760a54055028e750c34317500) (_V 19 0x8742a022d40ae806482b9ee37ee08022f022d01220a924485e00c064029701e20a572444087428d02810a33b8c4082aa00405c8280))))) (_J 32 (_V 17 0x6250a807a002b803180adc0ee828903880a200cbe887c2ae032d1a1f0ab01bb028404400a6405e029605660a540cf828202b30a32e02c0d24280) (_V 18 0x8a040a8008d5003b884000adc6a102880fa50a1e00be00b4116a003ac6f500a10809029e22d40acc75602970107a80e55e97c28da12c0a30f5602b12db00a05f7f0280))) (_J 15 (_V 19 0x640c28f01080adc075428801080a1c14bc062028645290ab814b4ae242ac04200a9004202a208030a7b3464900c0fa029702620a54184828204550a303d68280) (_J 32 (_V 19 0x14e30a8048d828f03180adc5cf02880f2f04980a180c1c6c3ae0f2d829b0ab00c982850c600a900c602a214240a65b00c2ee029707260a540c6028d0cff0a301bd4280) (_V 19 0xf7c2a003020a3c04202b701900a200c6c2b0052f3c890ab814b4ae242ac04200a9004202a28819240303e80a5c098829504e70a34146428c01090a2815a4280))))) (_J 41 (_J 32 (_V 18 0x1310a80d0a6f02004bc66d42ae012d08b50ab35091a884f0762067205eb8540a7828201540a39d430d0c40c4c280) (_V 19 0x3ec81a8a46c7e182004bc30d42ae012d08b50ab278913c84f0747067205f9057ec3404e828c6a317601ab00)) (_J 41 (_J 15 (_V 17 0x167c28f014b0a7fc02004bee0189ad42ae012d08b50ab004202a48421f0193c03c8177a15020a0a0aa430092c280) (_J 32 (_J 40 (_V 18 0xd0a004c42a002da0a3ef02004bc66d42ae012d08b50ab35091a8862064f00f205eb854055028e750c34317500) (_V 18 0xd0a01be42a00a320a3cd0a416d0288052fdb890ab814b4ae242ac04240a9008482a105800a67e00c0fa029702620a540e6028e034d0a300514280)) (_Z 41 32))) (_J 41 (_J 40 (_V 19 0x1a8a3eca46c7e182004bc30d42ae012d08b50ab278913c847064f00f205f9057ec3404e828c6a313a01ab00) (_V 17 0x4202a803df0aa40640288031b0ac014bcf2242ae052d2b890ab0907620640fa029702620a540b7828204e70a34146428c01090a28211c280)) (_J 41 (_C 19 0 (_V 5 0x40360129202c011b0133) (_J 40 (_J 32 (_V 17 0x4c42a03428116a0ada20a4d02004bc04b75091a884f077205eb8540a7828201540a39d430d0c40c4c280) (_V 18 0x8740a800ee02a88b500ad80ee0288c307082f082d080504880a9009102a101e00a74190029707880a541ec428d0a040a300ee02b104800a041720280)) (_J 32 (_V 16 0x538c2a003180aa00414d83b61a700aa40c9829f03180a203cbc12602860f2d6c1c0bb80a5c1c9829512360a080c6028d0cff0a3059c4280) (_V 16 0x3df0a8004202a857120ada20a40420288031b0ac014bc14b490740fa029702620a540b7828204e70a34146428c01090a28211c280)))) (_J 32 (_V 16 0x73c2a001080aa407e0288012f9f0647b50ab804b422d42ac01d40a1007e0299c8177a15020a0a08643aa430092c280) (_V 17 0xfb2001080aa540227cc004bc4ad42ae012d08b50ab007502845019c8177a159a02fb0d01050a30d42806bc280)))))))))))) 49 ⟨⟨⟨⟨⟨⟨a0,a1⟩,⟨a2,a3⟩⟩,⟨⟨a4,a5⟩,⟨a6,⟨a7,a8⟩⟩⟩⟩,⟨⟨⟨a9,a10⟩,⟨⟨le_of_eq a11,le_of_eq (a11).symm⟩,a12⟩⟩,⟨⟨a13,a14⟩,⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨⟨le_of_eq a16,le_of_eq (a16).symm⟩,a18⟩⟩⟩⟩⟩,⟨⟨⟨⟨a19,a20⟩,⟨a22,a25⟩⟩,⟨⟨a26,a27⟩,⟨a29,⟨⟨le_of_eq a30,le_of_eq (a30).symm⟩,a31⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a32,le_of_eq (a32).symm⟩,a33⟩,⟨a34,⟨a35,a36⟩⟩⟩,⟨⟨a39,a41⟩,⟨a43,⟨⟨le_of_eq a44,le_of_eq (a44).symm⟩,a45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a47,a48⟩,⟨((a49).imp id (fun _q0=>((_q0).imp id (fun _q1=>((_q1).imp (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩) (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩)))))),a52⟩⟩,⟨⟨a53,((a54).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a55,⟨a56,a57⟩⟩⟩⟩,⟨⟨⟨a59,a60⟩,⟨a61,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uAu7 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:ush i r e w g a z u D χ) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact costCaseA ft tw nd no ca cn ck cw cr cv mid strong pay near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help:=costCaseT ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact costCaseB ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np
 · exact help kn lg vr un np
 · exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp

set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
open ucl
variable {d₁ d₂ middle:ℤ}
namespace FC76A
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 5))) (.branch 8 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 3))) (.mulL (-2) (.var 7))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 3)) (.mulL (2) (.var 7))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 8) (.var 0)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.neg (.var 6))) (.var 10)))) (.branch 14 (.leaf (.le (.num 0) (.add (.num 1) (.var 11)))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 10)) (.mulL (-8) (.var 12))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 10))) (.mulL (8) (.var 12))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 11)) (.neg (.var 10))) (.mulL (8) (.var 12))))) (.leaf (.le (.num 0) (.var 13)))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 4) (.var 0)) (.mulL (-2) (.var 13))))) (.branch 20 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 16))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL (2) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 13))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 17))) (.neg (.var 11))) (.var 6)) (.var 5)) (.neg (.var 10))) (.mulL (4) (.var 13))) (.neg (.var 14)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.var 17)) (.var 6)) (.var 5)) (.neg (.var 15))) (.mulL (4) (.var 13))) (.neg (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.neg (.var 17))) (.neg (.var 6))) (.neg (.var 5))) (.var 15)) (.mulL (-4) (.var 13))) (.var 14))) (.le (.num 0) (.add (.add (.add (.var 17) (.neg (.var 11))) (.neg (.var 10))) (.var 15)))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.var 17))) (.branch 27 (.leaf (.le (.num 0) (.neg (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 9))) (.var 0)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.var 9)) (.le (.num 0) (.add (.var 8) (.var 9))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 4))) (.le (.num 0) (.neg (.var 9)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.var 11)))))))) (.branch 34 (.branch 32 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.var 0)) (.neg (.var 2)))))) (.leaf (.le (.num 0) (.var 18))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 9)) (.var 0)))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 11)) (.var 10)) (.mulL (-8) (.var 12))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-3) (.var 19))))))))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-4) (.var 19))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 0)) (.mulL (-2) (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 19))))))) (.branch 41 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 3))))) (.branch 42 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 8))) (.mulL (-14) (.var 4))) (.mulL (7) (.var 3))) (.mulL (16) (.var 9))) (.mulL (6) (.var 17))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 11))) (.mulL (-196) (.var 18))) (.mulL (-13) (.var 6))) (.mulL (-13) (.var 5))) (.mulL (-5) (.var 15))) (.mulL (-52) (.var 13))) (.mulL (13) (.var 14))) (.mulL (18) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 30 (.step 23 (.step 24 (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c3405060240b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111201388d264420dc1e0940e86f868078300d8170030801283c1b4180da070710104c8043d400)) (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c34050601a0b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111201388d264420dc1e0940e86f8680783009c170030801283c1b4180da070710104c8043d400))) (.step 24 (.step 31 (.step 29 (.step 42 (.step 43 (.sum 21 17 0x13005600a29013129888842c03e0381e0800e81e86415030442162610a84484c2240e0ee060710202c80420400) (.sum 13 3 0x41590a8c28)) (.sum 19 13 0x9054018a40d12312210383c20074150d84e1a0682e128140d0185a010b400)) (.sum 20 16 0x145204c4ac44420703c0e83b1d83a0ec340882e0dc2c04c2604c2204c0e01c06204041640240400)) (.step 31 (.sum 21 16 0x162902512806891ea4423f01f0460f04486c26c340bc170910b01284c0940e13a05019018a080837402) (.step 29 (.step 43 (.sum 22 19 0x1960560111480e44e01f12b104420be0f84803a0d50d81543400c0c0dc42c32d0a8374260710801c41c0dd0380340819900821400) (.sum 19 17 0xa056018a4051401a24624420807c0e0f0801d094360b8680a0b82a140442620844110385a0107400)) (.sum 20 16 0x145204c4ac44420703c0e83b1d83a0ec340882e0dc2c04c2604c2204c0e01c06204041640240400)))) (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c34120601a0b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111200a88d264420dc1e0940e86f8681b03009c17015080368301b40e04a030710104c8043d400)))) (.step 43 (.sum 20 18 0x720560145204c4ac44420703c02436064343e42c3942a0d42605424074160d40e08c0c07408044041d40208400) (.step 23 (.step 29 (.step 44 (.step 45 (.step 46 (.step 47 (.sum 22 18 0x88178320560151480445005b1284c444f511084203c0c00e85c43407c0b8194282210881f4180710584140e02f0308a402) (.step 28 (.step 48 (.sum 20 18 0xc0600a056014520445004c4ac44420a03c2003a0c4340302e054280a4262842203418204140d40e05c0c16402) (.sum 20 19 0x480601005e1485c3605a0a0560145204c4ac44422403c2003a4e038404341d02e05428204241d4180d40e1640616402)) (.sum 20 19 0xa05e0e85c2405a0a0560145204c4a0c444c44421e03c2003a30038344341702e0542814424174180d40e1040616402))) (.sum 19 18 0x202e05056018a4051401a2706444c4884180f0201d084340505c0b0a0221310422058301b038720101400)) (.step 49 (.sum 13 4 0x83121690b0c12) (.sum 20 20 0x1c0620a0560145204c4ac44420803a104340502e0542808426204220c41a05418064160e4100d40e03c0c0c4061c4020e400))) (.sum 21 18 0x1a0b00f05600e290111400289c0c44c036230851124c8841103c1601d0c10d02705c07c280361004f0602781c22402)) (.step 32 (.sum 19 18 0x282b00c520689d8910808200703a108680a0b81614044262084419068160c06c0e088181101072010b400) (.sum 22 19 0x1e05600d1481044e0071280a444931108200400a80e83c4340540b80f428049098484220a90681541809d03810c0c14900846400))) (.step 29 (.sum 21 15 0xd8158038a40944805a22499108150781c03a0e61a04e0b836850054160aa050250184c80416400) (.sum 23 19 0x3d815803e2901d44e01889405f11adf22100583c17207420b0d02ac1707b42801884c0c10880be1000c40e04280c1f101061201115400)))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl:-(k-r+w)≤D ∨ k-r+w≤D) :
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 have sz:uhd i v r w g=0:=by simp [uhd,g0]
 have mthree:=mid.three g0
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 ≤ e := by clear * - en;omega
 have f4 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f5 : 0 ≤ r := by clear * - rn;omega
 have f6 : 0 ≤ a := by clear * - an;omega
 have f7 : 0 ≤ z := by clear * - zn;omega
 have f8 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 ≤ k+i := by clear * - ki;omega
 have f11 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f12 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f13 : 0 ≤ (1)+D := by clear * - lo;omega
 have f14 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f15 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f16 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f17 : 0 ≤ xx := by clear * - xn;omega
 have f18 : 0 ≤ r+i+(-2)*xx := by clear * - xu;omega
 have f19 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f20 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f21 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f22 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f23 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f24 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f25 : 0 ≤ g := by clear * - g0;omega
 have f26 : 0 ≤ (-g) := by clear * - g0;omega
 have f27 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f28 : (0 ≤ w ∨ 0 ≤ k+w) := by clear * - zero;omega
 have f29 : (0 ≤ (-v) ∨ (0 ≤ (-2)+r ∧ 0 ≤ (-w))) := by clear * - z3 vn iv ii;omega
 have f30 : (0 ≤ k+(-r)+w+D ∨ 0 ≤ (-k)+r+(-w)+D) := by clear * - zl;omega
 have f31 : (0 ≤ (-w) ∨ (0 ≤ (-1)+i ∨ 0 ≤ (-2)+a)) := by clear * - pol g0;omega
 have f32 : (0 ≤ (-e) ∨ 0 ≤ (-i)+(-v)) := by clear * - src g0 eu;omega
 have f33 : 0 ≤ d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f34 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have f35 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f36 : 0 ≤ r+(-3)*c := by clear * - cr;omega
 have f37 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f38 : 0 ≤ k+i+(-2)*c := by clear * - ck;omega
 have f39 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f40 : 0 ≤ r+(-e) := by clear * - er en eu rn;omega
 have f41 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f42 : (0 ≤ (-1)+(-χ) ∨ 0 ≤ χ) := by clear * - ii;omega
 have f43 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f44 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := by clear * - ii;omega
 have f45 : (0 ≤ (-r) ∨ 0 ≤ (-1)+r) := by clear * - ii;omega
 have f46 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f47 : (0 ≤ (-y0) ∨ 0 ≤ (-1)+y0) := by clear * - ii;omega
 have f48 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := by clear * - ii;omega
 have f49 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf e) (.leaf r)))) (.branch 7 (.branch 6 (.leaf a) (.leaf z)) (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf D)) (.branch 13 (.leaf ((e+u)/8)) (.branch 14 (.leaf xx) (.leaf y0)))) (.branch 17 (.branch 16 (.leaf χ) (.leaf (χ/2))) (.branch 18 (.leaf g) (.branch 19 (.leaf d₁) (.leaf c)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
end FC76A
namespace FC76B
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 5))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.neg (.var 8)) (.mulL (32) (.var 9))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 6) (.neg (.var 10))) (.var 7)) (.var 5)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.var 10)) (.neg (.var 7))) (.neg (.var 5))) (.var 11))))) (.branch 13 (.leaf (.le (.num 0) (.add (.num 1) (.var 12)))) (.leaf (.le (.num 0) (.var 13))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 14))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.mulL (2) (.var 8))) (.neg (.var 12))) (.var 5)) (.var 4)) (.neg (.var 11))) (.mulL (4) (.var 13))) (.neg (.var 14)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.var 8)) (.var 5)) (.var 4)) (.neg (.var 15))) (.mulL (4) (.var 13))) (.neg (.var 14)))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 10) (.var 3)) (.var 7)) (.mulL (-2) (.var 8))) (.var 12)) (.neg (.var 5))) (.neg (.var 4))) (.var 11)) (.mulL (-4) (.var 13))) (.var 14))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 12)) (.var 11)) (.neg (.var 15)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 8))))) (.branch 20 (.leaf (.le (.num 0) (.neg (.var 5)))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.var 10) (.neg (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.neg (.var 7))) (.var 0))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 10) (.mulL (-2) (.var 8))) (.var 0)) (.mulL (-3) (.var 16)))) (.le (.num 0) (.add (.add (.add (.var 10) (.var 7)) (.mulL (-2) (.var 8))) (.neg (.var 4)))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 9))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 16)))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 6))) (.mulL (-14) (.var 10))) (.mulL (7) (.var 3))) (.mulL (16) (.var 7))) (.mulL (6) (.var 8))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 12))) (.mulL (-196) (.var 17))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 15))) (.mulL (-52) (.var 13))) (.mulL (13) (.var 14))) (.mulL (18) (.var 16))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 17 (.step 23 (.step 16 (.sum 22 19 0x44381810cb104300e00b848c240500801441e0810706c41a0c106014416063048184100d10382040c021028204061c100820400) (.sum 24 18 0x1443835a432f5043019602e03e42c030428272c240bc02012041e04841c08c41807ac1204641004840e04840c1384061fe402112400)) (.step 16 (.sum 24 19 0x14438078436f5043011802e08ac240d402006441e03041c05c41a1604180d441607ac1203841010440e14840c048408040404268402070400) (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c240700883c0201410781441c07105018c120090307c406161008c0400))) (.step 16 (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c240f0088200201410781441c07105018c120090307c406161008c0400) (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c24070088200201410781441c07105018c120090307c406161008c0400)))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r)
 (wi:w≤r+i) (wc:w≤2*r+i) (away:2*g+3*c≤r+i ∨ a+2*g≤w+r) :
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 ≤ e := by clear * - en;omega
 have f5 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f6 : 0 ≤ a := by clear * - an;omega
 have f7 : 0 ≤ z := by clear * - zn;omega
 have f8 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f9 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f10 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f11 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f12 : 0 ≤ (1)+D := by clear * - lo;omega
 have f13 : 0 ≤ xx := by clear * - xn;omega
 have f14 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f15 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f16 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f17 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f18 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f19 : 0 ≤ (-z) := by clear * - zz;omega
 have f20 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f21 : 0 ≤ r+(-g) := by clear * - gr;omega
 have f22 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f23 : (0 ≤ r+(-2)*g+i+(-3)*c ∨ 0 ≤ r+w+(-2)*g+(-a)) := by clear * - away;omega
 have f24 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f25 : 0 ≤ c := by clear * - cn;omega
 have f26 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f27 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f28 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.leaf D))) (.branch 15 (.branch 14 (.leaf xx) (.leaf y0)) (.branch 16 (.leaf χ) (.branch 17 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩
end FC76B
namespace FC76L
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.branch 8 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.neg (.var 3))) (.mulL (-2) (.var 7))))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 3)) (.mulL (2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-32) (.var 12))))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (32) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 6))) (.var 9)) (.var 5)) (.neg (.var 14))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 6)) (.neg (.var 9))) (.neg (.var 5))) (.var 14)))) (.leaf (.le (.num 0) (.add (.num 1) (.var 15))))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 14)) (.mulL (-8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 16)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 15)) (.neg (.var 14))) (.mulL (8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.var 18))) (.leaf (.le (.num 0) (.var 19)))) (.branch 25 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 19))))) (.branch 26 (.leaf (.le (.num 0) (.add (.var 20) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.mulL (2) (.var 21))))))))) (.branch 32 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.var 18)))) (.leaf (.le (.num 0) (.add (.var 18) (.mulL (-2) (.var 22)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 18))) (.mulL (2) (.var 22))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 18)) (.mulL (2) (.var 22)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 20))) (.neg (.var 18)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 15))) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 18))) (.neg (.var 19)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 5)) (.var 4)) (.neg (.var 20))) (.mulL (4) (.var 18))) (.neg (.var 19))))))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 5))) (.neg (.var 4))) (.var 20)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 15))) (.neg (.var 14))) (.var 20))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10))))) (.branch 35 (.leaf (.le (.num 0) (.neg (.var 5)))) (.branch 36 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 0))))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))))))))) (.branch 56 (.branch 46 (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 9))) (.mulL (2) (.var 10))) (.var 4)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 4)))))) (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (4) (.var 6))) (.mulL (-2) (.var 3))) (.mulL (-5) (.var 9))) (.mulL (4) (.var 10))) (.mulL (5) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 9))) (.var 0)) (.mulL (-4) (.var 2)))))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 4))) (.le (.num 0) (.add (.num 1) (.neg (.var 4)))))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 11)))))) (.branch 44 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 15)) (.var 14)) (.mulL (-8) (.var 16))))) (.branch 45 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 23))))))))) (.branch 51 (.branch 48 (.branch 47 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 8))) (.mulL (-14) (.var 6))) (.mulL (7) (.var 3))) (.mulL (16) (.var 9))) (.mulL (6) (.var 10))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 15))) (.mulL (-196) (.var 17))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 20))) (.mulL (-52) (.var 18))) (.mulL (13) (.var 19))) (.mulL (18) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 16)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 3) (.var 21))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 16)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.num 35) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 36)) (.var 10))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 8)))))))))) (.branch 65 (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.neg (.num 1)) (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num 34) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 35)) (.var 10)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 11))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 7)))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 22))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.num 62) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 63)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 127) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 128)) (.var 9))))))))) (.branch 70 (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 10) (.var 21)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 18)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 18))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 6)))))))) (.branch 72 (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 21)))) (.le (.num 0) (.var 21)))) (.branch 74 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 9))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 31 (.sum 24 19 0x1445c07845af5045411844c08ac420d403e06443603043005c42c1604220d442007ac1603841410440e14840c048408040404268402070400) (.step 47 (.sum 24 20 0x6a005e01445c07845af5045410044c146c420bc03e1204360484300d442608c4220d442007ac1603841411c40e14840c104408040404268402070400) (.step 48 (.step 32 (.step 49 (.step 50 (.step 53 (.step 54 (.step 56 (.sum 17 11 0x401c0a0c10454062502100486c2c34061803058181c0c0a) (.sum 25 17 0x16f807002c436007917010e8b004ec4e0c2226039512023407c1b043603621803490880d282806c40e0b4a0604dd0185fa804233c00)) (.step 57 (.sum 15 8 0xc0e521b10320c4e48945118e031c04) (.step 40 (.sum 12 5 0x86c86a864850c4a) (.step 56 (.sum 17 4 0x439401c208a80c16) (.sum 26 17 0x2df007003b01a803c45c0349168070c58084814015844c08d00f836043603610c01a442203610381bfc0c024102041040417e90082f8400))))) (.step 56 (.sum 17 4 0x8038021aa08a80c16) (.sum 25 18 0x37200e058806201222e01f91680878b006a44e11822606e11200188881e003e16221d0a510d801885c0fc4220f0606034101872c8041c4400))) (.step 56 (.sum 17 11 0x401c0a0c10454062502100486c2c34061803058181c0c0a) (.sum 25 18 0x37200e01e08642c403100911700fc8b4043c5803522708c113037089000c4440f001f0b110e852886c00c42e07e211034101872c8041c4400))) (.step 56 (.sum 17 12 0x80381018820c1045406250210048700c34061803058181c0c0a) (.step 40 (.sum 24 17 0xf5007001445c04645a025c581e0850005c4e022c4a03b448051c420bc03e12043604843008c42204840e12d4061fe4022bfc00) (.step 58 (.sum 23 18 0x3b03a7a80700148b80b51601bc28011c4e0e08981780f84821b02443008c84408d0501da0902440e0ce8180a90107fa01048400) (.step 59 (.sum 26 19 0x31e00760f041d0f50070005117004645a0097160005c4e008b12816844802f00f812043601210c008c422063d0581e0c1001210380b3c0807f9008192c00) (.step 60 (.sum 18 5 0x20078401d80c44410700c18) (.step 61 (.step 62 (.step 63 (.sum 24 19 0x3b07ef5007800a45c02d45804e85004d44c05e03e0904360244307a842a04642207ac1a040c1409ec0e04440c0184080fc40411cc02030400) (.sum 22 21 0xe07e1201f01e07ac401e00245c025160148500071381644c0680f82443a0910d98842a03908818c1a03d04818c0e035030124040b100824400)) (.sum 24 21 0x90007c24a07a01045c03845a01e458038456c40454051850034c4e04044c05004048043812043003842806241612541212040e14240c17c40a026404198402)) (.step 62 (.step 64 (.sum 22 21 0x120801201f04607ac401e00245c0251601344c0911201a03e0910e8244366210a80e4220630680741408d04018c0e0290300b4080cd0082b400) (.step 65 (.sum 26 20 0xbba0208660880014117016845808c115bd4045405cd130213c460bc00f848043604810c080d42617750801ea416101b0506fd40e04ad030259c081869010ae6c02) (.sum 21 23 0x1c0209bc0f80207ae803c009170128b00e4565022a074140308980ec441481f1bd0e86686c0f42e742150390781d8340541600a080d10105880423400))) (.step 66 (.sum 24 19 0x10708400c45c02a45a016c5893045406a05002ac4c05683e116436083c34045c30054422049c16045c0e059c0c002c080d0404132402098400) (.sum 24 20 0x12508422c07c00c45c03645893045406a05002ac4c05683e116438092c32045c30054422049c1602a414045c0e03a40c002c080d0404132402098400)))))))))) (.sum 24 20 0x4d0605d405e01445c07845af5045414844c18e84010403e026c340bac2421ac220d442007ac160384140d440e14840c042c0a040404268402070400)) (.step 67 (.sum 14 9 0x20864180c4c3110c4220f8c3230b8c08) (.step 32 (.step 40 (.sum 24 17 0x2d006001445c04645a025c58f504541e0850005c4e025c4c08344811444210403e16843208c42207ac160e54061fe402277c00) (.step 55 (.step 68 (.step 69 (.step 70 (.sum 16 13 0x808c288a1c4c14463442142614200c14140e1c0c0c062c040c02) (.sum 15 4 0x811822206120c0a)) (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 70 (.step 71 (.step 56 (.step 51 (.step 41 (.sum 22 22 0xe01b8a00621a0180a005e0111701845ac411508005205112838c420800f8504380d10c8144300510901c42205107818c160210501040a1e100820400) (.step 41 (.step 52 (.sum 24 21 0x6a0068b4006201445c07845af5045402044a026c420640405a043816843001c4280b84260704220d442007ac1603841423c40e14840c040404268402070400) (.sum 22 20 0x3801a0b00669001880445c0491601c456c411508005210113094c42050101204381210c01c41e0630582c40e1d90306840a16100880400)) (.sum 22 19 0x2406e16019a400620111701845ac411506c0520911305cc42050101204381210c01c422063058084141210383040a1e100820400))) (.step 50 (.step 72 (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 18 15 0x10920424300700219808641018b0454051280840090e00c34030c01c16030400c0e)) (.sum 13 3 0x424111cc32)) (.sum 22 20 0x4802302006e120192400620111701845ac4115010446053108140404810e0484300710a00842609108018c160610506c40e10101088402))) (.sum 22 21 0x7408c03a2224c0700381b9780620381800345c0371600544c020100bc43801d0c82f43003b0a006c220750802041413103826c0c08101062402)) (.sum 23 17 0x9008e14911417c1b80422e0244580608ad88115019e2606803e06084c02108818a0b04bc1401f8180b90107de0101dc00)) (.sum 15 4 0x811822206120c0a)))) (.step 56 (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 73 (.step 70 (.sum 17 11 0xc24a01182088042803130188c144212130704818182404) (.sum 15 11 0x424a046086e10a031106120c1e182450286032c04)) (.sum 22 21 0x2e092026221ee0700701b8480620031700345a9411500944a04511800c4400a100244380250c003c2202707812c160210501741007101016402))) (.sum 21 17 0x30086c403804c1b8600c00245c0622d03a1401a8980e03e0c2190310c01c84404c1406207065030788083cc02))) (.step 74 (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 70 (.step 41 (.sum 22 20 0x16251a00620a01800445c03916807c58c41150648520b31280c4423410e0144320d10c01c4220630583440e071028484061990089e400) (.step 41 (.sum 23 21 0x370945c81182521ba4003100845c0488b188115065c29014c4a0698900a01012021c0904300708500930982e6100314161d981c15f03058201100400) (.sum 25 21 0x108945c804602ec1ba4000c402045c06022d62011503dc0a405244a069224028010120087024043007021402490982e48400c4416005e0a0ec903871780419dc00))) (.step 41 (.sum 22 21 0x3a094380230e00621601800445c0491601c456c41150760520291284ac420600f8704380b10c81c43007107818c160f10288040616100900400) (.step 41 (.sum 22 20 0x2c0250e008c9001880445c0491601c456c411508005210113094c42050101204381210c01c41e0630582c40e1d90306840a16100880400) (.sum 22 20 0x140250e008c9001880445c049163104540d814820050053108140404810e0484300710901c42207107818c160b10384c40a16100860400))))) (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 56 (.step 50 (.step 70 (.sum 18 12 0x4250408c801c0086e021920454031280c26030801416030380c08) (.sum 24 21 0x3409403808cb5c07002286409006200145c004c58c2045402005003044a00504004843801243000742400742200741e06141600b40e01340a060404016402)) (.step 70 (.sum 26 21 0xd70941d70231f6a07003d01b8558062002717001d45a00551626b045402591280bc44800be1002ac43802ad0c0042c2802a50980ebc2004d7058196c0e03b90080d9400) (.step 69 (.sum 15 8 0x9114a1906272c4c288cd108e031c04) (.step 41 (.sum 24 20 0x8200620c806001445c04645a025c58f504541e0852005c4e0dec4a01044241043806443210443008c42207ac1610440e08140a1684061fe4022fac00) (.step 41 (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 25 22 0x16612411808ca760380b4018800a8b8016c5800be2b63011501400a400ec4e021e2500641002d087005a430005e12002f08804683c0c641602ce0800dd0380dc804057c00)) (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 23 21 0x60940681240e0232ee0380900620028b801316003a2b6a04540190a60201400d2250050400908700490c003a0f03541603482002d0380b201018400))))))) (.sum 24 17 0x8b00701b006000c45c02a45a016c5808045406a05007044c09c03e0d8432054422004416059c0c0484080d0404132402098400)))))) (.sum 24 19 0x4a005e01445c07845a094456f5045414844c026c4216804010403e1604220d442007ac160384140d440e14840c0b040a040404268402070400))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) (wv:g≤r ∨ w≤2*r+i-4*v) (va:g≤r ∨ (v=1 → a=1)) :
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 ≤ e := by clear * - en;omega
 have f5 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f6 : 0 ≤ a := by clear * - an;omega
 have f7 : 0 ≤ z := by clear * - zn;omega
 have f8 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f11 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f12 : 0 ≤ z+(-32)*(z/32) := by clear * - zd;omega
 have f13 : 0 ≤ (-z)+(32)*(z/32) := by clear * - zd;omega
 have f14 : 0 ≤ (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f15 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f16 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f17 : 0 ≤ (1)+D := by clear * - lo;omega
 have f18 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f19 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f21 : 0 ≤ d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 ≤ xx := by clear * - xn;omega
 have f23 : 0 ≤ y0 := by clear * - yn;omega
 have f24 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f25 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f28 : 0 ≤ xx+(-2)*(xx/2) := by clear * - xn;omega
 have f29 : 0 ≤ (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f30 : (0 ≤ (-xx) ∨ (0 ≤ (-g)+xx ∨ (0 ≤ (-xx)+(2)*(xx/2) ∨ 0 ≤ (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f31 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f32 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f33 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f34 : 0 ≤ (-z) := by clear * - zz;omega
 have f35 : 0 ≤ e+(-i) := by clear * - ge no;omega
 have f36 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 ≤ (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f38 : 0 ≤ r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f39 : 0 ≤ (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f40 : (0 ≤ r+(-g) ∨ 0 ≤ (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f41 : (0 ≤ r+(-g) ∨ (0 ≤ (-v) ∨ (0 ≤ (-1)+a ∧ 0 ≤ (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f42 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f43 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f44 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f45 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f46 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f47 : (0 ≤ (3)+(-((e+u)/8)) ∨ 0 ≤ (-4)+((e+u)/8)) := by clear * - ii;omega
 have f48 : (0 ≤ (-4)+(-(χ/2)) ∨ 0 ≤ (3)+(χ/2)) := by clear * - ii;omega
 have f49 : (0 ≤ (3)+(-(xx/2)) ∨ 0 ≤ (-4)+(xx/2)) := by clear * - ii;omega
 have f50 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f51 : (0 ≤ (41)+(-w) ∨ 0 ≤ (-42)+w) := by clear * - ii;omega
 have f52 : (0 ≤ (4)+(-((e+u)/8)) ∨ 0 ≤ (-5)+((e+u)/8)) := by clear * - ii;omega
 have f53 : (0 ≤ (35)+(-g) ∨ 0 ≤ (-36)+g) := by clear * - ii;omega
 have f54 : (0 ≤ (45)+(-w) ∨ 0 ≤ (-46)+w) := by clear * - ii;omega
 have f55 : (0 ≤ (21)+(-k) ∨ 0 ≤ (-22)+k) := by clear * - ii;omega
 have f56 : (0 ≤ (-d₁) ∨ 0 ≤ (-1)+d₁) := by clear * - ii;omega
 have f57 : (0 ≤ (34)+(-g) ∨ 0 ≤ (-35)+g) := by clear * - ii;omega
 have f58 : (0 ≤ (14)+(-((r-e)/2)) ∨ 0 ≤ (-15)+((r-e)/2)) := by clear * - ii;omega
 have f59 : (0 ≤ (1)+(-(g/32)) ∨ 0 ≤ (-2)+(g/32)) := by clear * - ii;omega
 have f60 : (0 ≤ (-(((g-z)/32)/2)) ∨ 0 ≤ (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f61 : (0 ≤ (31)+(-((r-e)/2)) ∨ 0 ≤ (-32)+((r-e)/2)) := by clear * - ii;omega
 have f62 : (0 ≤ (9)+(-(xx/2)) ∨ 0 ≤ (-10)+(xx/2)) := by clear * - ii;omega
 have f63 : (0 ≤ (62)+(-k) ∨ 0 ≤ (-63)+k) := by clear * - ii;omega
 have f64 : (0 ≤ (127)+(-w) ∨ 0 ≤ (-128)+w) := by clear * - ii;omega
 have f65 : (0 ≤ (15)+(-((e+u)/8)) ∨ 0 ≤ (-16)+((e+u)/8)) := by clear * - ii;omega
 have f66 : (0 ≤ (-11)+(-(χ/2)) ∨ 0 ≤ (10)+(χ/2)) := by clear * - ii;omega
 have f67 : (0 ≤ (6)+(-xx) ∨ 0 ≤ (-7)+xx) := by clear * - ii;omega
 have f68 : (0 ≤ (42)+(-u) ∨ 0 ≤ (-43)+u) := by clear * - ii;omega
 have f69 : (0 ≤ (21)+(-r) ∨ 0 ≤ (-22)+r) := by clear * - ii;omega
 have f70 : (0 ≤ (5)+(-((e+u)/8)) ∨ 0 ≤ (-6)+((e+u)/8)) := by clear * - ii;omega
 have f71 : (0 ≤ (-1)+(-χ) ∨ 0 ≤ χ) := by clear * - ii;omega
 have f72 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f73 : (0 ≤ (10)+(-((r-e)/2)) ∨ 0 ≤ (-11)+((r-e)/2)) := by clear * - ii;omega
 have f74 : (0 ≤ (42)+(-w) ∨ 0 ≤ (-43)+w) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf D) (.branch 17 (.leaf ((e+u)/8)) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 22 (.leaf (χ/2)) (.branch 23 (.leaf (xx/2)) (.leaf c)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩,⟨⟨f51,f52⟩,⟨f53,⟨f54,f55⟩⟩⟩⟩⟩,⟨⟨⟨⟨f56,f57⟩,⟨f58,f59⟩⟩,⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩⟩,⟨⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩,⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩⟩⟩⟩⟩
end FC76L
namespace FC76T
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 5))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.neg (.var 8)) (.mulL (32) (.var 9))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.var 10)) (.neg (.var 7))) (.neg (.var 5))) (.var 11)))) (.leaf (.le (.num 0) (.var 12)))) (.branch 12 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 14)) (.var 12)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.mulL (2) (.var 8))) (.neg (.var 15))) (.var 5)) (.var 4)) (.neg (.var 11))) (.mulL (4) (.var 12))) (.neg (.var 13)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.var 8)) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 12))) (.neg (.var 13)))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 10) (.var 3)) (.var 7)) (.mulL (-2) (.var 8))) (.var 15)) (.neg (.var 5))) (.neg (.var 4))) (.var 11)) (.mulL (-4) (.var 12))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 15)) (.var 11)) (.neg (.var 14)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 8)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 11)))) (.branch 19 (.leaf (.le (.num 0) (.neg (.var 11)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.neg (.var 16)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 8))) (.var 0)) (.var 15)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 10) (.var 7)) (.mulL (-2) (.var 8))) (.neg (.var 4))) (.var 16))) (.le (.num 0) (.add (.add (.add (.add (.var 10) (.mulL (-2) (.var 8))) (.var 0)) (.mulL (2) (.var 16))) (.mulL (-3) (.var 17)))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 18)) (.neg (.var 9))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 17)))))) (.branch 26 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 6))) (.mulL (-14) (.var 10))) (.mulL (7) (.var 3))) (.mulL (16) (.var 7))) (.mulL (6) (.var 8))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 15))) (.mulL (-196) (.var 18))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 14))) (.mulL (-52) (.var 12))) (.mulL (13) (.var 13))) (.mulL (18) (.var 17))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 14 (.step 21 (.step 13 (.sum 24 20 0x14434048432078430f5042c12f02a12f42601742208ac1e0eb01a0644180194160d441207ac1003840e0ed40c14840a05f406040404268402070400) (.sum 24 20 0x14434078430f5042c08c02a08c4260d44240d2c1e04801a0ac4180bc4162444140d441207ac1003840e19040c14840a044408040404268402070400)) (.sum 25 20 0xe21a01810c2ae085804802a04821305010901f783c03401c04620c0681058be882810c412055e0802210385588181a040a07c20400810106a0804080400)) (.sum 24 19 0xc43403642e93042c044428074424010420055c1e01001c04c41809c416224414064412049c1005c40e10040c06640a064408164402028400))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) (nv:a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n) :
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ e := by clear * - en;omega
 have f4 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f5 : 0 ≤ a := by clear * - an;omega
 have f6 : 0 ≤ z := by clear * - zn;omega
 have f7 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f8 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f9 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f10 : 0 ≤ xx := by clear * - xn;omega
 have f11 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f12 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f13 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f14 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f15 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f16 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f17 : 0 ≤ u := by clear * - un;omega
 have f18 : 0 ≤ (-u) := by clear * - un;omega
 have f19 : 0 ≤ (1)+D+(-n) := by clear * - nd1;omega
 have f20 : 0 ≤ r+(-g)+i+D := by clear * - lg;omega
 have f21 : (0 ≤ r+w+(-2)*g+(-a)+n ∨ 0 ≤ r+(-2)*g+i+(2)*n+(-3)*c) := by clear * - nv;omega
 have f22 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f23 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f24 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f25 : 0 ≤ D := by clear * - un lo;omega
 have f26 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.branch 13 (.leaf xx) (.leaf y0)))) (.branch 16 (.branch 15 (.leaf χ) (.leaf D)) (.branch 17 (.leaf n) (.branch 18 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
end FC76T
theorem uAu775 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle) :
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact FC76A.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by clear * - ge;omega
 have help0:=FC76T.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact FC76B.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 · exact help0 kn lg vr un np (by
     by_cases h:2*g+3*c≤r+i
     ·right;clear * - h np;omega
     by_cases hp:a+2*g≤w+r
     ·left;clear * - hp np;omega
     exact (strong gp (by omega) (by omega)).2.2)
 · exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
