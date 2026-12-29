import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x227f678270f3c0cb19e4bb7cfa4e1e7813873ebe7968c94cf11ea5cb6f9e599c32d6589685dbcf60
private def _h1:=0x2270e7a7cf2d6d59689c3cf6270e7a7cf2c671bcb3d3e796670cb6daa593e72cc7796076acf00
private def _h2:=0x23f79e9b752f3c09c39e9193cf4fde67d176f3c8f9f9f150cb42ede791d4b3d9fbc9edd1cb063e67828
private def _h3:=0x8dabfa62615cf4ea5e7a176f3f0bb79e9f3cb0270e7b5432c130a9e4dabcf85dbe781d4b3c130a9f06b3cf03cd67828
private def _h4:=0x1419f3c0a599e49c3cfccb059c7f2f3e7968fa13396a0ccb53865ea592c94b16041f0f00
private def _h5:=0x8b3a9e1193cf04e1e797c1db2c1674b8bcf9e5c7c1d13396a324b53865eb3a2c94b16043e4f00
private def _h6:=0x5008cf09c867a752f3c16c1fa61f934d9e744cb48e167b176f3c9c9d9ece4ecf17965a27213cad839e4752cf84e427d28
private def _h7:=0x11fd2c1df967238070a6387f969e3a5e1c758e1dc715c598b1723808
private def _h8:=0x4678b07f6593bf2ce4700e38070ff2f3a3b8e5cb0fe964598b02305808
private def _h9:=0x14b1c7f0e12877cb5bcbf8777a394b7a9959c9f10e0864b00
private def _ha:=0x46c4b2943be5ade5fc3bbd1ca5bd3fe1c655d81e710e0468b00
private def _hb:=0x12eb2c0d496477cb0902465afe1c0a61605d4b89083459e21dca0f2987a0
private def _hc:=0x67c71b0391df2d8fe9652238705c23a43c8e5eb153fe1cca0e208700
private def _hd:=0x12a1a2381c12c1bb96877cba962ce581c12ea53d28e1f340e848cb20
private def _he:=0x45d4b93e3a1a92d2409196ba8488f520d7cb0541e9ca0fae8760
private def _hf:=0x23be584f1c0ef968428b02b65948ee1d280f9207e4babe3aca75a39ae20
private def _hg:=0x23fa5813f2c47c8e01c700e0583fc97a09e3ace13c598b1903808
private def _hh:=0xde8e3288fe9607f4b03be584813f2c3f4f1ca419e976c070957f8760
private def _hi:=0x36238ca552381df2c244a8eaa4789e3948951ed72a0e634720
private def _hj:=0x994960704b0b02589f1c2457492a0f4a38743825c2c02c8919606d4b00
private def _hk:=0xdc8e127cb044e5d48951d0ad96444cb8912a38521623bab931cae0ea34720
private def _hl:=0x1591c278f9225475a23e48951c2907a75604a38c68e224700
private def _hm:=0x5b470fd2254758e3d2a0912a38520a4ebad8c68e24c700
private def _hn:=0xbd13bf2d0b0e01d64700e87f4bd949e3ace13c598b03525808
private def _ho:=0x2b23bc71d0ef979225475fc3e48951caa0eeacfa468e170700
private def _hp:=0x477cb09e38a91e8ef979225475523e48951ed5653541cc68e2c4700
private def _hq:=0x8db96ecc715d225475fc39591e244a8e1482a0eeaeda468e170700
private def _hr:=0xd38e13c763be5b4a1d243e0ebf872f512288e522213e98720
private def _hs:=0xe509f1d8ef96ff87491bcbf8749e3b4cbd1c268e27f10e056cb00
private def _ht:=0x8ef9753c78943a487c1d7f0e5ea24511ca44427d30e29c700
private def _hu:=0xf00e077cb4c7e5a3bf2f64700e87f4bd9427e5ba31de38f0598b1723808
private def _hv:=0xe509f1ca68f077cb65c9223875fc3a4f1da43c8e3bca0e2fc700
private def _hw:=0x8ef97089a78f0b924470ebf872f5121e4739433ca0e20c700
private def _hx:=0x4efcb027e583bf2d2f0e3807591c03a1fd2d4f8ef3739bb8f4598b03f25808
private def _hy:=0x227e583bf2e8b0e01d64700e87f4bd949e3ace6f54598b03525808
private def _hz:=0x11df2c278f477cb9fc3a48de5fc3e4cbd1c268ef2af10e056cb00
private def _hA:=0xb40e27c711c560b497fc3e492a0f44704b0e4278919606d4b00
private def _hB:=0x19f1cf18e077cb90c3a48681d7f0f929e8a90726556e8720
private def _hC:=0x638448e27c70fd225475fc3e48951c1507a7511e34720
private def _hD:=0x11df2c4d8e8b88ef961223875603c4f1ca43c8e23e534d1cca0e2fc700
private def _hE:=0xcf8e1fb901df2e172488e1d7f0f921e472f58aaca0e25c700
private def _hF:=0x33e38fee54b924470ebf87c90f2382a0f433ca0e25c700
private def _hG:=0xa78e0704b0288597c1c3f1df2c3f4bfe1cbd44aca44427891960684b00
private def _hH:=0x17a0382581622caf0e3fa5ff0e8a9a4a9052534278919606fcb00
private def _hI:=0x5e8520e4fa42f0ebf871e44a9a4a905253427e20e051cb00
private def _hJ:=0x110d2c0fe9604e8bb3e387e911c27a49507a7b03efe1cfb0e056cb00
private def _hK:=0x1951c2c8fa7c70fd225475a23e492a0f4eba38c68e224700
private def _hL:=0x7bc71c03b13f2c3fc8e01d0fe97b25e8278ee8c711c598b03525808
private def _hM:=0x6394f8e1fa44a8ebf87c912a382a0f4ea23c68e224700
private def _hN:=0xff0e618703be5848dc1e0d896d35347abe384f1c3f4d1c7b06a00
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s _v3 _v9))
private abbrev _q1:=(_p (_s (_a (_n 15) (_m 16 _v10)) _v7))
private abbrev _q2:=(_p (_s (_a (_s (_s (_m 2 _v8) _v0) (_m 4 _v2)) (_m 3 _v3)) _v9))
private abbrev _q3:=(_p (_s (_s _v1 _v6) (_m 2 _v11)))
private abbrev _q4:=(_p (_g (_s (_s _v1 _v6) (_m 2 _v11))))
private abbrev _q5:=(_p (_s (_n 1) _v6))
private abbrev _q6:=(_p (_a _v4 (_n 1)))
private abbrev _q7:=(_p (_s (_s (_n 1) _v3) _v2))
private abbrev _q8:=(_p (_s _v7 (_n 8)))
private abbrev _q9:=(_p (_s _v7 (_m 8 _v14)))
private abbrev _q10:=(_p (_g (_s _v7 (_m 8 _v14))))
private abbrev _q11:=(_p (_s (_a (_s (_s (_m 2 _v13) _v16) _v8) _v1) _v0))
private abbrev _q12:=(_p (_g (_s (_a (_s (_s (_m 2 _v13) _v16) _v8) _v1) _v0)))
private abbrev _q13:=(_p (_s (_a _v4 _v13) (_m 2 _v15)))
private abbrev _q14:=(_p (_a (_s (_n 1) _v13) (_m 2 _v15)))
private abbrev _q15:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 307 _v8) (_m 78 _v1)) (_m 255 _v6)) (_m 143 _v0)) (_m 60 _v7)) (_m 770 _v3)) (_m 292 _v9)) (_m 450 _v2)) (_m 40 (_m 2 _v4))) (_m 2 (_m 2 _v17))) (_m 30 (_m 16 _v10))) (_m 4 _v5))))
private abbrev _q16:=(_p (_s (_a (_n 1) (_m 2 _v17)) _v12))
private abbrev _q17:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 3250 _v8) (_m 2750 _v1)) (_m 6000 _v6)) (_m 1750 _v0)) (_m 2000 _v7)) (_m 9884 _v3)) (_m 2288 _v9)) (_m 7116 _v2)) (_m 1250 (_m 2 _v4))) (_m 7116 _v6)) (_m 625 (_m 16 _v10))) (_m 2000 _v5))))
private abbrev _q18:=(_p (_a (_s (_n 3) _v13) (_m 4 _v18)))
private abbrev _q19:=(_p (_g (_s (_a (_s (_m 2 (_s _v13 _v19)) _v8) _v1) _v0)))
private abbrev _q20:=(_al (_p (_g _v2)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v0))))
private abbrev _q21:=(_al (_p (_a (_s (_a (_m 2 _v4) _v8) _v1) _v0)) (_p (_s (_a (_s (_m 2 _v4) _v8) _v1) _v0)))
private abbrev _q22:=(_al (_p (_g _v1)) (_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v0)) (_p (_s _v0 (_n 2))))))
private abbrev _q23:=(_al (_p (_a (_s (_s _v8 _v12) (_m 2 _v7)) (_m 2 _v0))) (_p (_a (_s (_m 2 _v8) _v1) (_m 2 _v0))))
private abbrev _q24:=(_al (_p (_s (_a _v0 _v1) (_m 2 _v7))) (_p (_s (_a _v1 _v3) (_m 2 _v7))))
private abbrev _q25:=(_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 1))) (_p (_a _v5 (_n 1))))
private abbrev _q26:=(_al (_p _v5) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 2))) (_p (_s (_m 4 _v18) _v13))))))
private abbrev _q27:=(_al (_p (_a (_a (_s (_s (_m 2 _v21) _v12) (_m 2 _v7)) _v0) _v1)) (_p (_a (_a (_s (_m 4 _v21) (_m 2 _v7)) _v1) _v3)))
private abbrev _q28:=(_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v1)) (_m 2 _v6)) (_m 5 _v3)) (_n 2)) (_m 5 _v0)))
private abbrev _q29:=(_al (_p (_g _v2)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _q30:=(_al (_p (_g _v6)) (_al (_p (_g _v12)) (_al (_p (_s _v3 (_n 1))) (_al (_p (_s _v2 (_n 1))) (_p (_s _v5 (_n 1)))))))
section ProofsTU3lo70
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
theorem uCHK (spill:2*w<=r+2*i \/ w+e<=r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 -> u%4=3 -> -1<=y) :
  0<=3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*(if 0<g then e else 0)+625*(g-g%16)+2000*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have mt:=mtr g0
  have avoid:¬(r=1 /\ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  rw[if_neg (by omega:¬0<g)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*(u-z/2)-k+r-w /\ 0<= -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0<= (u-z/2)-2*((u-z/2)/2) /\ 0<= 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g /\ 0<= -(g):=by clear * - g0;omega
  have h17: 0<= r+i-w:=by clear * - wi;omega
  have h18: 0<= w \/ 0<= k+w:=by clear * - zero;omega
  have h19: 0<= -v \/ 0<= r-2 /\ 0<= -w:=by clear * - z3 iv ii;omega
  have h21: 0<= 2*D+k-r+w \/ 0<= 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0<= -v \/ 0<= k-1+2*w /\ 0<= 1-2*w-k \/ 0<= 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0<= -r \/ 0<= r-2 \/ 0<= -w \/ 0<= w-2:=by clear * - avoid;omega
  have h24: 0<= k-a-2*g+2*w \/ 0<= 2*k-r+2*w:=by clear * - ms;omega
  have h26: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0<= y+2:=by clear * - hl;omega
  have h28: 0<= (u-z/2)-4*((u-z/2)/4) /\ 0<= 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0<= (u-z/2)-4*((u-z/2)/4)-1 \/ 0<= y:=by clear * - hu0 zd4;omega
  have h31: 0<= r+2*i-2*w \/ 0<= r+i-w-e:=by clear * - spill g0;omega
  have h32: 0<= 4*((u-z/2)/4)-(u-z/2)+2 \/ 0<= y+1:=by clear * - hu3 zd4;omega
  have h33: 0<= k-r+w-1 \/ 0<= -1-k+r-w \/ 0<= y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0<= -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*0+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  exact _goL 21 6 [w,r,v,i,D,y,e,g,k,b,(g/16),((r-e)/2),a,u,(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(z/2),((u-z/2)/2),(0:ℤ),((u-z/2)/4)] [(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 3250 _v8) (_m 2750 _v1)) (_m 6000 _v6)) (_m 1750 _v0)) (_m 2000 _v7)) (_m 9884 _v3)) (_m 2288 _v9)) (_m 7116 _v2)) (_m 1250 (_m 2 _v4))) (_m 7116 (_n 0))) (_m 625 (_m 16 _v10))) (_m 2000 _v5)))),(_p _v3),_q0,(_p _v12),_q3,_q4,(_p (_s (_a (_s (_m 2 (_s _v13 _v19)) _v8) _v1) _v0)),_q19,(_p (_s (_a _v4 (_s _v13 _v19)) (_m 2 _v20))),(_p (_a (_s (_n 1) (_s _v13 _v19)) (_m 2 _v20))),_q6,(_p _v7),(_p (_g _v7)),(_p (_s (_a _v1 _v3) _v0)),(_al (_p _v0) (_p (_a _v8 _v0))),_q20,(_p _v9),_q21,(_al (_p (_g _v2)) (_al (_bo (_p (_a (_s _v8 (_n 1)) (_m 2 _v0))) (_p (_s (_s (_n 1) (_m 2 _v0)) _v8))) (_p (_a (_s (_s (_m 2 _v8) (_n 2)) _v1) (_m 2 _v0))))),_q22,_q23,_q1,(_p (_a _v5 (_n 2))),(_p (_s (_s _v13 _v19) (_m 4 _v22))),(_p (_a (_s (_n 3) (_s _v13 _v19)) (_m 4 _v22))),(_p _v2),(_al (_p (_s (_s (_s _v13 _v19) (_m 4 _v22)) (_n 1))) (_p _v5)),(_al (_p (_s (_a _v1 (_m 2 _v3)) (_m 2 _v0))) (_p (_s (_s (_a _v1 _v3) _v0) _v6))),(_al (_p (_a (_s (_m 4 _v22) (_s _v13 _v19)) (_n 2))) (_p (_a _v5 (_n 1)))),(_al (_p (_s (_a (_s _v8 _v1) _v0) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v8) _v1) _v0)) (_p _v5))),_q7,_q5,(_p _v1),(_p (_a _v8 _v3)),_q2] (_C 10 (-1) (_W 0x4686f04f05f) (_C 11 (-1) (_W 0x42c019e5) (_C 1 0 (_J 17 (_J 26 (_C 22 (-1) (_J 14 (_W 0x8c69fa60e5dcf05dbe78270f3c9cbb9e86f2cfac69e797cf2e27096897bcf2f9e5d31a73c8bb79e63bcb20) (_W 0x1c8067089e07e6)) (_J 15 (_W 0x4f9fcf0270e782edf3c13879e23fcf96df3cb89c2591bcb3c89c39e1f3cb8f9e5a176f3cc7796288cb00) (_Z 15 37))) (_J 15 (_W 0x7e7cb05dbe78270f3c1f3961fbe79623a709670acb2f9e587cf2c3f176f3ca8396382cb00) (_Z 15 37))) (_J 26 (_C 22 (-1) (_J 14 (_W 0x1c818880089e07e6) (_W 0x1c8067089e07e6)) (_J 15 (_W 0x6327cf0270e782edf3c13879e2391939edf3cb89c2591bcb3c89c39e1f3cb823267a176f3cc7796288cb00) (_Z 15 37))) (_J 15 (_W 0x88c99e0bb7cf04e1e781f32c6d5979f3cb11d384b227f67a7cf2c3f176f3cb7d96305cb00) (_Z 15 37)))) (_E (_s _v13 _v19) (-1) (_J 14 (_C 22 (-1) (_J 15 (_J 20 (_C 1 1 (_W 0x1094c110808e18143) (_C 11 0 (_W 0x21008e19e5) (_C 20 (-2) (_W 0x4abdcfc4e1e786f22c2d09645dbcf11df3cb27ce5d30a2dce196055ecf557a5a3e72c0fe16288cb00) (_E (_s _v13 _v19) (-2) (_W 0x47cfcf0270e7e270f3c379161684b22ede788ef9e593e72e98517670cb357a5a3e72c0fe16288cb00) (_C 8 0 (_C 3 0 (_J 28 (_W 0x11a4570e7) (_W _h0)) (_J 28 (_W 0x11a4570e7) (_W 0x131f33d9f3f9e87ccb4ea5e7813873d13879e85dbcf19d50cb42ede791d4b3dfc8e47cfcf2e8e5928))) (_J 28 (_W 0x11a4570e7) (_W _h1))))))) (_J 28 (_W _h2) (_W (_x0 _h2 176 0x23f79e240cb1a1420c9ce1746b2b2db76a0f123)))) (_C 11 0 (_W 0x1089e0fe09e5) (_C 20 (-2) (_W 0x12af73f13879e1bc8b131259176f3c477cf2c3fada2cbe796670cb02af67aabd2d8fe1618ecb00) (_E (_s _v13 _v19) (-2) (_W 0x11f3f3c09c39f89c3cf0de4589892c8bb79e23be7961fd6d165f3cb738659abd2d8fe1618ecb00) (_C 2 0 (_J 28 (_W 0x11a4570e7) (_W 0x11bcb3c0cb19e4bb7cf0270e7c270f3f3e7963fbe796670cb59625a176f3cc7796076acf00)) (_J 18 (_Z 18 44) (_J 18 (_W 0x84544f1946f0b477) (_W 0x113873ca22d9e89c3cf62ede781bcb3c3f7cf2d8bb79f5f3cb33865b222d3dc77960e5dcf00)))))))) (_W 0x1480770bf)) (_C 22 (-1) (_C 11 0 (_W 0x4243821c0fc05) (_C 20 (-2) (_W 0xc0739f5d4bcf0270e7a464f3c2a1961f8bb79e1f8f9f9e45dbcf23a967840733d101c9edd1cb06e6e7828) (_E (_s _v13 _v19) (-2) (_W 0xaedf9e0ea5cfaea5e7813873d23279e150cb0fc5dbcf0fc7cfcf22ede7b1d4b3c901c9edd1cb06e6e7828) (_C 2 0 (_C 8 0 (_C 3 0 (_J 28 (_W 0x1124570e7) (_W (_x0 _h0 217 0x4000000000001))) (_J 28 (_W 0x1124570e7) (_W 0x131f33caa1968f9fcf23e65a752f3c09c39e89c3cf42ede78fe2ede791d4b3dfc8e47cfcf2e8e5928))) (_J 28 (_W 0x1124570e7) (_W (_x0 _h1 135 0x4ce73d7d7dfdd52084d22002deebf69f8ba05)))) (_J 18 (_Z 18 43) (_J 18 (_C 1 3 (_W 0xb4d60131945f2904f6e) (_W 0x957b9e04e1cf280e67e270f3d8bb79e06f2cf0fdf3cb13df3cb33865a20393e477960e5dcf00)) (_W (_x2 _h2 129 0x11fbcf120658d0a1064e70ba359596d2b8707621a7339b4f827 19 0x1b1)))))))) (_W 0x1480770bf))) (_J 15 (_C 8 0 (_C 3 0 (_W 0x12828081023a44704703f) (_C 8 (-1) (_W 0x254102196544704703f) (_C 20 (-1) (_W 0x10b0e704f) (_E (_s _v13 _v19) 0 (_J 29 (_W 0x108de16e6) (_J 29 (_W 0x84470af03f) (_W 0x22ede7813873c09c39e076acf47ce59270f3d8bb79e5f3cb1bc6f2cf4f9e5b9c32cb6a96e3bcb20))) (_W 0x42c11c80be503f))))) (_C 20 (-1) (_W 0x1090e704f) (_C 0 0 (_J 26 (_C 22 (-1) (_W 0x14b06f0c7) (_W 0x9f3f9e04e1cf0270e7a176f3c93879ec5dbcf9f3e5b7cf2f0de59e9f3cb738658cb12e47796076acf00)) (_W 0x376e5813873c3e7967e7cb24e1e7b176f3e3e7962b8de59e9f3cb7386584e12e47796076acf00)) (_J 27 (_J 29 (_J 19 (_Z 19 37) (_J 19 (_E (_s _v13 _v19) 0 (_W 0x108ce16e6) (_W 0x232c67e270f3d8bb79ee70cb8f9e5adab2d8de59e9f3cb33865acb12e47796288cb00)) (_J 19 (_Z 19 41) (_W 0x44e1cf0f9e5b270f3d8bb79e064cb5f3e5c7cf2d09c39ec68dcf4f9e5b9c32c2709723bcb20)))) (_J 29 (_W 0x84470af03f) (_W 0x223e67813873c3e796724724e1e7b176f3cbe7967b54b17c6f2cf4f9e5b9c32c2709723bcb20))) (_J 26 (_C 22 (-1) (_W 0x14b06f0c7) (_W 0x27cfe783e72c09c39f09c3cf0fc5dbcf1f3e5b7cf2f0de59e9f3cb738658cb12e4779618ecb00)) (_W 0x27ce5813873c3e796c9c3cf6f9e5bf9f2c3e7962b8de59e9f3cb7386584e12e47796382cb00)))))) (_C 11 0 (_W 0x1088e0fe09e5) (_J 17 (_W 0x12edf3c09c39e3e7cb44e1e7c1bcb3c3f7cf2e270971f3cb8f9e5a176f3cc77960e5dcf00) (_W 0x12edf3c09c39e08c9cf44e1e7c1bcb3c3f7cf2e270971f3cb823267a176f3cc77960e5dcf00)))))))) 35 ⟨bad,h0,h1,h10,h11.1,h11.2,h12.1,h12.2,h13,h14.2,h15,h16.1,h16.2,h17,h18,h19,h2,h21,h22,h23,h24,h26.2,h27,h28.1,h28.2,h3,h30,h31,h32,h33,h4,h6,h7,h8,h9⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .rw[if_pos (show 0<g by omega)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h5: 0<= e:=by clear * - en;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*u-z-k+r-w /\ 0<= -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0<= z /\ 0<= -(z):=by clear * - zz;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= r-g:=by clear * - gr;omega
  have h21: 0<= w+r-2*g \/ 0<= r+i-2*g:=by clear * - far;omega
  have h24: 0<= 2*r+i-w:=by clear * - wc;omega
  have h26: 0<= r+i-w \/ 0<= r+2*g+2*i-2*w-e \/ 0<= 8*r+8*g+10*i+4-10*w-4*e:=by clear * - ml;omega
  have h27: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0<= y+2:=by clear * - hl;omega
  have h29: 0<= u-4*(u/4) /\ 0<= 3-u+4*(u/4):=by clear * - ii;omega
  have h30: 0<= u-4*(u/4)-1 \/ 0<= y+1:=by clear * - hu1;omega
  have h31: 0<= y \/ 0<= g-9 \/ 0<= -u \/ 0<= u-4*(u/4)-2 \/ 0<= 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0<= -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  exact _goL 21 6 [w,r,v,i,D,y,e,g,k,b,(g/16),((r-e)/2),(0:ℤ),u,(g/8),(u/2),z,(0:ℤ),(u/4)] [_q17,(_p _v3),_q0,_q3,_q4,_q11,_q12,_q13,_q14,_q6,_q8,_q9,_q10,(_p _v16),(_p (_g _v16)),(_p (_s _v6 _v2)),(_p _v9),(_p (_s _v1 _v7)),_q24,(_p (_s (_a (_m 2 _v1) _v3) _v0)),(_al (_p (_s (_a _v1 _v3) _v0)) (_al (_p (_s (_s (_a (_a _v1 (_m 2 _v7)) (_m 2 _v3)) (_m 2 _v0)) _v6)) (_p (_s (_s (_a (_a (_a (_m 8 _v1) (_m 8 _v7)) (_m 10 _v3)) (_n 4)) (_m 10 _v0)) (_m 4 _v6))))),_q1,(_p (_a _v5 (_n 2))),(_p (_s _v13 (_m 4 _v18))),_q18,(_p _v2),_q25,_q26,_q7,(_p _v6),_q5,_q2] (_J 18 (_C 10 (-1) (_W 0x46857057057) (_C 14 1 (_C 15 0 (_W 0x88fb9e49c3cf112e5945b2db49969f3cb6c7e5c47d2d25796270cb11f65a47d2d2b8e31ecb00) (_C 11 3 (_W 0x8603398a4) (_C 4 (-1) (_C 8 4 (_W 0x4e4ecf0dce5948673cba979e09a6cf3a265b470b3d0bb79f0c94cf17965912193d8d719e890ccf024327d28) (_C 1 8 (_C 13 3 (_W 0x76acb036ae7813873c976f9e89c3cf13df3cb8f9e591bcb3cb6a96e70cb6daa59176f3c47796076acf00) (_C 15 1 (_W 0x1080f7047) (_C 18 0 (_W 0x1480b05f08703f) (_J 27 (_W 0x93879e1960b23e6597cf2c3f7c1cce196499cb83e6589c32f14b16041f0f00) (_J 27 (_W 0x105704f08f) (_J 27 (_Z 27 39) (_J 27 (_J 20 (_W 0x1658f3d0dab9e8bb7cf44e1e7c19633e3e79645dbcf27ce5a1bcb3c65897270cb59625a176f3c4779618ecb00) (_J 20 (_W 0x1658f3d0dab9e86d5cf44e1e7c19633e3e796670cb436ae791bcb3c65897270cb59625adab2c47796288cb00) (_C 15 2 (_W 0x84246f097047) (_W 0x99639ec7cfcf3f3e581f3f3d13879e27be79647ccb42ede791bcb3c658978658cf19625af9f2c47796288cb00)))) (_J 26 (_Z 26 27) (_C 18 1 (_W 0x1490b04709f03f) (_J 20 (_W 0x3963e7b2ed2c4f2edf3cfcf968cb1cf29c2582c6e3caaf16a2dcb032c67c13873d0cb19ec477cf07b907808) (_J 20 (_W 0x1658f3d8dab9e86d5cf44e1e7d7cf2d0cb19ea70cb436ae791bcb3c65897270cb59625adab2c47796288cb00) (_W 0x1658f3d8f9f9e87cfcf44e1e7d7cf2d0cb19e87ccb42ede791bcb3c65897270cb59625af9f2c47796288cb00)))))))))))) (_W 0x33865c3e7f3c13879e1960b23e65e7cf2d3e0ec99cb4f9e5a9c32f14b16041f0f00))) (_W 0xce196c9c3cf0cb0591f32f3e7969f073386592672e0f9961f94b16041f0f00)))) (_W 0x2464e796582c8f9979f3cb04e0597c1cce196499cb68c8599c32f14b16041f0f00))) (_W 0x16582c8f9979f3cb04e0597c1c4e196899cb9c50589c32f14b161ae0b00)) 32 ⟨bad,h0,h1,h11.1,h11.2,h12.1,h12.2,h13,h14.2,h15,h16,h17.1,h17.2,h18.1,h18.2,h19,h2,h20,h21,h24,h26,h27.2,h28,h29.1,h29.2,h3,h30,h31,h4,h5,h6,h9⟩ (by decide +kernel)
 .rw[if_pos (show 0<g by omega)]
  have near:=hnu un np
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h5: 0<= e:=by clear * - en;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= k-r+w /\ 0<= -(k-r+w):=by clear * - kn;omega
  have h22: 0<= n-1:=by clear * - np;omega
  have h24: 0<= 2*n-a-2*g+w+r \/ 0<= 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0<= r+i-g+2*D:=by clear * - lg;omega
  have h29: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h34: 0<= y-n+2:=by clear * - near;omega
  have h35: 0<= 3-n \/ 0<= y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0<= -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  exact _goL 20 5 [w,r,v,i,D,y,e,g,k,b,(g/16),(0:ℤ),a,(0:ℤ),(g/8),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),n] [_q17,(_p _v3),_q0,(_p _v12),_q8,_q9,_q10,(_p (_s _v6 _v2)),(_p (_g (_a (_s _v8 _v1) _v0))),(_p (_s _v21 (_n 1))),_q27,(_p (_a (_s (_a _v1 _v3) _v7) (_m 2 _v4))),_q1,(_p _v2),(_p (_a (_s _v5 _v21) (_n 2))),(_al (_p (_s (_n 3) _v21)) (_p (_s _v5 (_n 3)))),(_p _v6),(_p _v1),_q2] (_J 10 (_C 10 (-1) (_W 0x11ac07e4) (_W 0x49c3cf0f3a5945b2cbe7960aacb29c2583512c095960a24b676a583512c0a8962634b00)) (_J 15 (_C 10 (-1) (_W 0x11ac07e4) (_W 0x1752f3c09c39e5f3cb055ee78176f3d7529604264f3f2385432d0c349e5d1cb025667828)) (_C 10 (-1) (_W 0x11ac07e4) (_C 14 1 (_W 0x1464f3c3a979e04e1cf02132787cf2c0bb79efa94b5f2385432c46496dd1cb0469a7828) (_W 0x2a40e7913873c55e961f3cb22ede797522c75296176cb3f2385432cd20169d1cb03ae27828))))) 19 ⟨bad,h0,h1,h10,h16,h17.1,h17.2,h19,h20.2,h22,h24,h25,h29.2,h3,h34,h35,h5,h7,h9⟩ (by decide +kernel)
 .rw[if_pos (show 0<g by omega)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h5: 0<= e:=by clear * - en;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*u-z-k+r-w /\ 0<= -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0<= z /\ 0<= -(z):=by clear * - zz;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0<= 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0<= 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0<= -v \/ 0<= a-1 /\ 0<= 1-a:=by clear * - va iv ii;omega
  have h26: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0<= y+2:=by clear * - hl;omega
  have h28: 0<= u-4*(u/4) /\ 0<= 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0<= u-4*(u/4)-1 \/ 0<= y+1:=by clear * - hu1;omega
  have h30: 0<= y \/ 0<= g-9 \/ 0<= -u \/ 0<= u-4*(u/4)-2 \/ 0<= 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0<= -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  exact _goL 23 6 [w,r,v,i,D,y,e,g,k,b,(g/16),((r-e)/2),a,u,(g/8),(u/2),z,(0:ℤ),(u/4)] [_q17,(_p _v3),_q0,(_p _v12),_q3,_q4,_q11,_q12,_q13,(_p (_s _v13 (_m 2 _v15))),_q14,_q6,_q8,_q9,_q10,(_p _v16),(_p (_g _v16)),(_p (_s _v6 _v2)),(_p _v9),(_p (_a (_s (_s _v0 (_m 2 _v7)) _v12) _v1)),(_p (_g (_a (_s (_s _v0 (_m 2 _v7)) _v12) _v1))),(_p (_s (_s (_a (_m 2 _v1) _v3) (_m 4 _v2)) _v0)),_q28,_q29,_q1,(_p (_a _v5 (_n 2))),(_p (_s _v13 (_m 4 _v18))),_q18,_q25,(_p _v2),_q26,_q7,(_p _v6),_q5,_q2] (_C 10 (-1) (_W 0x4685705f067) (_C 1 12 (_C 8 8 (_C 14 1 (_C 8 4 (_C 15 1 (_C 15 0 (_W 0x111f73e93879e225cb28b65a6932dbe79758fcb68fa5a4af2c4e19623ecb68fa5a63f2c2b8e31ecb00) (_C 3 0 (_W 0x12b6b3c09c39e4bb7cf64e1e781b573ca2d969464cf6f9e5df9f2c09339e5384b62ede7b9c32c27096fe7cb40) (_C 0 9 (_W 0x1176f3c0ed59e04e1cfa4e1e783e72d3e7975f3cbbf3e5945b2c27096c5dbcf7386584e12dfcf96141cb20) (_W 0x1f9f2c1b9964abdcf27cfe7a270f3c5db96516cb426267b7cf2f16396aaf4b0f9e5a9c32c0abd9eeaf4ba0)))) (_C 18 0 (_W 0xa4046708f04f) (_C 8 3 (_W 0x5a5342a24484f0048c282463) (_C 3 0 (_W 0xc5243606644f0048c282463) (_C 15 2 (_C 11 2 (_J 30 (_W 0x11a273c8b319efe24b6ea5e781acf3d8bb79e12f6cf0ff3fcb2269a7ef2b2c0ea59f744cb2269a7a28) (_J 30 (_W 0x810c89e0692888a89e5020c4b08692b) (_J 30 (_W 0x844f0a704f) (_J 30 (_W 0x85245709f057) (_C 18 1 (_W 0xe425023850457188340123) (_W 0xa4848f07f057)))))) (_J 28 (_W 0x10bc92c080a6a02278411c44) (_W 0x11f3f3c9b99684e1cf1f3e583e7f3d13879e2edcb227f67a13133c3e79627963965384b2f9e5d9c32c27096be7cb60))) (_W 0x1cc4c1248507e208724843f)))))) (_J 23 (_C 13 4 (_C 1 6 (_W 0x1080809f1883443) (_C 11 3 (_C 15 1 (_W 0x1484a2846f188242c0123) (_C 18 0 (_W 0xa4047f08f04f) (_J 28 (_W 0x14b05f0e7) (_W 0x9d4b9e0689cf058a6781f3f3cddbf9e9d4bcf0270e7d176f3e2a1961ffc8e05dbcfa3a9679f91c689969d1cb063e67828)))) (_C 15 1 (_W (_x0 _h1 105 0x8dab9e1f3cb4270e69060ceef411288b0a377a350f7c355befb614e02083830028d)) (_W 0x9d4b9e0f9fcf23e7e79bb7f3d3a979e04e1cf24e1e7e176f3c3f5432cfc8e05dbcfa3a9679f91c8f9f9e5d1cb063e67828)))) (_C 18 0 (_W 0x1480670df) (_C 1 5 (_C 15 2 (_W 0x1480a09f188242c43) (_W 0x132c73c17059f89c3cf48b65a5ae33dbe796c76acf34465acb12de3b96be7cb138658cb12dd119623bcb20)) (_C 3 0 (_C 8 5 (_W 0x4a0a021a448ae104703f) (_C 5 (-1) (_J 30 (_Z 30 45) (_J 30 (_W 0xe43f07f077) (_J 30 (_Z 30 40) (_J 30 (_C 15 2 (_W 0x86245709f057) (_C 8 6 (_W 0x2d0549a06b5422795a53008b43f) (_C 13 6 (_W 0x8bb79e04e1cf0270e7b3e72d9f3f9e89c3cf13df3cb22ede7d45b2cb6a961f3cbb386596d52dc7796076acf00) (_W 0x40a340d6836044f2b4a7343f)))) (_C 18 1 (_W 0x14d04f0f7) (_W 0x669462d08c0a4a0a60244a7443f)))))) (_C 15 2 (_W 0x123273c3e796055ecfa3e7e7a270f3c5f176f3d8f996516cb3192583e72d4e1960464cf71925a1f32c47796076acf00) (_W 0x99639e1f3cb4f9e5bbb7f3d13879e2ffcf960f9cb985658cb12c8bb79f3e7cb138658cb12e47796288cb00)))) (_J 30 (_W 0x220f878a592da0cf9e89c3cf0cb0592252cbe7961f9f42672d41996a70cb11ca58b20) (_J 30 (_W 0xe43f07f077) (_J 30 (_Z 30 40) (_J 30 (_C 15 2 (_W 0x85245709f057) (_C 8 5 (_W 0x5a0a88d6a8434b715a53008b43f) (_W 0xbe79604e1cf023e67863f2dc4bf9e89c3cf13df3cb2257e782572e485961384b2225e7d9c32c2709723bcb20))) (_C 18 1 (_W 0x14b04f0f7) (_W 0x89857a6079acf836afe9a752f3d0bb79f530acf02ede7a7cf2c09c39ed50cb04c2a7936af3d0ea59ec9854f8359e7928)))))))))) (_C 18 0 (_C 2 0 (_W 0x1176f3c23279e455ecf03e7e7a270f3c3f11933cbe79647ccb63e65945b2cc64960f9cb53865c8c92dc7796076acf00) (_W 0x1aef2c11f79f49c3cf112e5e8fb2cbe79658fcb6c7e5945b2ca3e9692bcb13865c47d2dab8e31ecb00)) (_C 18 1 (_C 15 1 (_W 0x84a47707f057) (_C 11 3 (_C 1 5 (_W 0x4a3785b42130467) (_C 8 5 (_C 3 0 (_J 28 (_W 0xc436670664060c01230c03f) (_W 0x1387f3c1bcb9e62dcb0270e787e4e1e781fb33e31819e1f3cb827f67b13fb3c0b619e5384b6404e7b9c32c27096516cb80)) (_J 30 (_W 0x1351b3c88c99f1b54b196258abdf3d13879ec5dbcf0f9e589edaa5a45b2d0abd9ea70cb11e3bcb20) (_J 30 (_W 0xe43f07f077) (_J 30 (_W 0x84670a704f) (_J 30 (_W 0x200bc808d07e113c610e03f) (_W 0x4e5dcf516e5813873c3f679e85ea4f64e1e7b1bcb3c0fd99f1f3cb28425b4212dd7b969cc7738659af72c22d96a3bcb20)))))) (_C 11 2 (_W 0x2120be1be5) (_C 15 2 (_C 1 6 (_W 0x108490b718c412166) (_J 30 (_W 0x7250b099e5b8b72e94b79e89c3cf0de45b7cf2f0a816c540b62665852d2d4e196099cb62665845b2d0fe163f14b00) (_J 30 (_W 0xe43f07f077) (_J 30 (_W 0x84670a704f) (_J 30 (_W 0x87245709f057) (_W 0x10a4e4470a0e18c41a00d)))))) (_W 0x2658e782edf3c89c39f04e1cf22edfe9a270f3c4f7cf2e09c39e86f2cf1962592edf3e7cf96270cb19625a176f3cc7796076acf00))))) (_W 0x557bcf0658e7a13873c8bb7fa689c3cf4270e7e7cf2e09c39e86f2cf1962592edf3e7cf96270cb19625a2af73cc7796076acf00))) (_W 0x91207a6c95efd303cd679752f3d136b9ebc0cb5120678176f3d6709606264f88902794af73d0ea59ed1204f8359e7928))))) (_W 0x4680404453513c04089e3)) (_J 23 (_C 15 3 (_C 14 1 (_W 0x9f3f9e2edcb1f3e59270f3c4f7cf2cbe7964f9cb68b6592ed2c3e796a70cb0bb65b2ed2dc77960670cf00) (_W 0x8d04800487184282c43)) (_C 14 1 (_W _h3) (_C 1 10 (_W 0x1281a0fc2d0fc25089e3) (_C 10 0 (_W 0x468e47705706f) (_C 8 10 (_W 0x127213c3a979e387cb0cc3e7c269b3ce899691c2cf62ede7d12193c5e597330cb23a96787e24327a28) (_C 11 5 (_C 7 16 (_W 0xea39638bcb196258270f3c62e963bbe79646f2cf02ba58af3865d7172d4779605b54f00) (_W 0x125db3c476f9e32c4b04e1e787e86267b5ae33dbe796c76acf22daa787f3865d476f3c8b6a9e23bcb20)) (_C 14 2 (_W _h4) (_W 0x11a0fcb02d0fc25089e3)))))))) (_C 14 1 (_W 0xa70f9e3e47196259270f3c4f7cf2daed963e4748b65a9c32d4e19623c779605f3cf00) (_C 10 0 (_W 0x468647705706f) (_C 14 2 (_C 11 5 (_W 0x2e856791116f4c766f9f0b1b8f11cdabcf28b6e78dc82c21a96516dcfa3b3679445b3e9d0a9e84880f05b6478a8) (_W _h5)) (_W 0x46a1605b4212846f)))))) (_C 8 7 (_W 0x18c92c36a9609c3cf157a5945b2d79596df3cba7ce581cd2f4e1961f9f3965984b00) (_J 23 (_C 11 6 (_C 7 16 (_C 14 1 (_W (_x2 _h4 167 0x169acdb231254d6f37d18718d60d219 51 0x70f803)) (_C 10 0 (_W 0x468647f05706f) (_W 0x24e1e798332c48d967b9cb2cb0588ef9e592672c1f0af3865d48d2d14b16041f0f00))) (_C 14 2 (_W 0x1c80c7077) (_W 0x234630a42d0fc25087e523))) (_C 8 10 (_C 10 0 (_C 14 1 (_W (_x0 _h4 210 0x4000003000003)) (_W 0x720687f05706f)) (_W 0x49c3cf119258dab2dd5e966cc4b5e565b7cf2e9f3960734bd3865e6d52c1f3965984b00)) (_C 0 21 (_C 10 0 (_W 0x155ef3c36a9632c4b02af678cef9e587cf2c658977c64bb3865eabd2cc7796076acf00) (_W 0x14e1f3c697162324b036ae7b84c2c47f9f2ebe7964598cfa270e7edab2c3e7962648b0557a7808)) (_C 8 11 (_C 14 1 (_W 0x880e7a646780fb96259ea52f7cf961384b2abc5c4cf2d101c9e84e1cf11d4b4b0e305808) (_C 10 0 (_W 0x468648f05706f) (_W 0x49c3cf31925adab2dd5e966cc4b5e565b7cf2e9f3960734bd3865e6d52c1f3965984b00))) (_C 18 2 (_C 14 1 (_W 0x480e7d33d4a582c6e3e89081e238f9f9e270cb357a5c26eb3d20399e89c3cf11c46b8f039ae7848) (_C 10 0 (_W 0x468649705706f) (_W 0x24e1e79176f3dbe796df3cb30865a3732caed965f3cba7ce5b2ed2dce1970bb4b27ce583e72c08f96382cb00))) (_C 10 0 (_W 0x8a7f7a61963cf7f3e58be32c6787cf2c0bb79e1f3cb07ce5c13fb3c65897270cb79625a7cf2cc7796288cb00) (_C 14 2 (_W (_x0 _h4 209 0xcef00a677805)) (_C 18 4 (_C 7 28 (_C 14 3 (_C 13 16 (_C 15 7 (_C 0 31 (_C 8 15 (_W 0x93909e387cba2903e98752f3c47269b3ce899691c2cf62ede7d20393c5e5970a40cf23a96787e40727a28) (_W 0x89c39e0f9cb036ae7d270f3c8f7cf2c8bb79ecf9cb28b6596d52dce19636acb6daa5a3e72c47796076acf00)) (_W 0xfcf960abdcf27cfe7b270f3c47bb72ca2d9684c4cf6f9e5e2c72d55e961f3cb538658157b3dd5e970dccb00)) (_C 18 3 (_W 0xa404af08f04f) (_J 28 (_W 0x14909f0e7) (_W 0x89c39e2edcb84e1e788edaa5945b2d5a1961f3cbc5da593e72dfc8fa70cb3f23a3e72c10c963444b00)))) (_W (_x0 _h3 83 0x11b57a7ce0dba832a278101e22900000235cefed120468f6bf935610885d01461c004000003))) (_W 0x1c810706f)) (_C 14 3 (_W 0x1c80ff077) (_C 11 11 (_W 0x180473c1896ba644e43d315c9a6cf0661e7b470b3ca7219e45dbcf0ea45c393b3c5e59689c84f2c4b4791d4b3e13909e1008cf272767a28) (_W 0xa3a49e9963cf15cb1b8f27b987aaf32c8cb19e4bb7cf1d4a5c101c3de5896cea5cf99625923a43c080e1e24c0b0b2527888)))) (_C 11 9 (_W 0x136af3c32c79e49c3cf13c42fcf639167a19633c3e7968c74b1c2a59a232d65897270cb7962591b573cd119623bcb20) (_C 14 3 (_W 0x1bb7f3c7cf961963cf24e1e790e32c6787cf2cbe7960f9cb827f678cb12c8bb79ea70cb79625a7cf2cc7796288cb00) (_C 4 (-1) (_C 18 5 (_C 15 10 (_C 10 1 (_W 0x469e4b705706f) (_W 0x93879e0f9cb1fdb54b28b65ab432dbe796cbb4b27ce5bf91dce19607ccb7f23a3e72c10c963444b00)) (_C 14 4 (_W (_x0 _h3 97 0x2698914b8b5ddb303d6def30ce67d8673bf741d844811a3dafe4d5842217405018302a8b)) (_W 0x139073c91f79e3bc4b96516cb4d26598fb2cbe79609c0b8c7e5b47d2cb9016670cb88fa5a63f2c2b8e31ecb00))) (_C 15 11 (_W 0x8424b707f057) (_C 10 1 (_W (_x0 _h3 97 0x46dc87d696886fba0ae6ec387d683c2e396d99a6fed859d262e8b3472e726f244123a8b)) (_C 15 15 (_C 14 5 (_W 0x8f9f9e5d4bcf21c4c28f3a265a25b33d8bb79eece8b33865c3e72d0ea59e1fce1961f10b04f647828) (_W 0x139073c08fb9e47c4b96516cb4d265b7cf2c1381718fcb68fa597202cce19623ecb68fa5a63f2c2b8e31ecb00)) (_C 14 6 (_W (_x0 _h3 97 0x2698914b8b5dda303d6def30ce67d8673bf741d844811a3dafe4d5842217405018302a8b)) (_W 0x8dab9e4b89851e744cb44b667b176f3c3a916ace8b33865d36a2c8ea59e1fce1961f10b04f647828)))))) (_C 10 1 (_W 0x468e4b705706f) (_W 0x4dabcf03a9678de261479d132d12d99ec5dbcf07ce5ab3a2cce1963fce1961f10b04f647828))))))))))))) (_C 15 2 (_W 0x89c39e576cb03e658270f3c2ed9623be7964f9cb67ce5945b2ca7096e70cb13865b4e12d98996047ccf00) (_C 11 6 (_C 18 1 (_C 14 1 (_W 0x34fee7a13873c3e79645dbcf27ce5a7cf2ebe79609c0b6f9e5a45b2c27096453f8fb386584e12e28396076acf00) (_W 0x2625ae981390f4c40239f49a6cf0661e7b470b3ca7219e45dbcf0ea458393b3d9c9d9e2f2cb44e4279625a3c8ea59f09c84f080467c28)) (_C 0 20 (_C 15 3 (_W 0x84a47707f057) (_C 10 0 (_W 0x8a7f7a604e1cf8f9e59176f3c9f3969f3cbaf9e58176f3dbe796916cb09c2587f386584e12e28396076acf00) (_W 0x24e1e794642c9f396e324b2cb0588ef9e593e72d9f396499cbb3865d1f32d14b16043e4f00))) (_C 13 12 (_C 14 2 (_W 0x23446107f28477) (_W 0x19a0940540d2535a56502098e086d)) (_C 14 2 (_W 0x882dba60658cf9b565919633c577cf2c13816976cb1b565a45b2c65896482d8f53865bcb12e4779605f3cf00) (_W 0x669916a9696d68136c43fed))))) (_C 18 1 (_C 10 0 (_W 0x114fef4c976f9e04e1cf0f9e5b3e72cfcf979f3cb02ede7b7cf2d615961384b0fe70cb09c25a176f3ca83960576cf00) (_W 0x24e1e78176f3c3e7975f3cb30865a3732caed965f3cb27ce5b3e72d97696e70cb85da593e72c88f96382cb00)) (_C 14 2 (_W 0x458ddd30cb1e7855ef3c89c39f44e1cfa32c6787cf2c13816c4e1cf4379678cb12c96371ea70cb79625a2af73cc7796076acf00) (_C 10 0 (_W 0x468648f05706f) (_C 11 10 (_C 14 3 (_C 13 16 (_C 1 16 (_W _h6) (_J 28 (_C 18 3 (_C 1 17 (_W (_x0 _h6 205 0x5008cf00f258e43b6c012c56646a99c9e91bdea7bb43023094801)) (_W 0x36745b464f3c93879f1f076cb0591f32f3e7971f0744ce5a8c92d4e1962394b16043e4f00)) (_W 0x14908f0e7)) (_W 0x1b3a2ca3279e49c3cf8f83b6582c8f996df3cb0fdf0744ce5a8c92d4e1962394b16043e4f00))) (_W (_x0 _h3 83 0x11b57a7ce0dba832a258101e22900000235cefed120468f6bf935610885d01461c004000003))) (_W 0x33408857a9696d68136c43fed)) (_C 14 3 (_W (_x0 _h5 232 0x281d00140e800000005)) (_C 10 1 (_W 0x46864a705706f) (_C 14 5 (_W 0xaedf9e057e3d317ce480f2742a7e464f3c98129e25b0b0ad25930253e5db9695f8cf11c5d38f0c87c78e8) (_C 1 32 (_W 0x127b23c6e6b9e33b2c16516cb482fe7b7cf2c13816041f0f221f279107c3e8dcd1e670cb11ca58b20) (_C 8 32 (_W 0x72c4b0203878de2614798b72d0a499efe7cb09c25855e2daaf1604a8bc270e789e282c7808) (_C 7 48 (_W 0x5d48b1f238bb72c4ff91daed9623be79609c0b7f23a45b2ece1962398996047ccf00) (_C 14 6 (_W 0x1c811f077) (_W 0xa9039e439c901e4e854fc8c9e7815f83c18129e25b0b0ad25930253ed201655f8cf11c5d38f0c87c78e8)))))))))))))))))) 35 ⟨bad,h0,h1,h10,h11.1,h11.2,h12.1,h12.2,h13,h14.1,h14.2,h15,h16,h17.1,h17.2,h18.1,h18.2,h19,h2,h20.1,h20.2,h21,h22,h23,h26.2,h27,h28.1,h28.2,h29,h3,h30,h4,h5,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTU3lo70
section ProofsTZ3high70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ3high70
