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
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _h0:=0x68002b70343e00ed804b0003b517800a98cf8029f0e9f0a20c0b4c0acaf80284833f0a74687c29c56600a604f802902b300a2c2e0028a4e700a258c00280
private def _h1:=0x38e20adc3bc02b60d680a9c3b742a621fa0a7c07782880d2d0d2c156e0a74301829a04540a601b2029706b70a543bc829401de0ab82fcc280
private def _h2:=0x4202b8079a0a380be02b53baa0ad0049829f02b30a1804b404ac9a282aa820402050a76a4c1a468078429804ae0a0aa4b81af8280
private def _h3:=0x5280ae05d9828e1f400ad69c482b4020d0accc47c0f60286052d052b7f120aa8309829d01400ac3d80c2dc8298079a0a581e6829401400ab83174280
private def _h4:=0xc6002a7eb500a380d0f803b462500a7d70002b20e9f0a20c0b4c0ac2f00284693f0a74687c29c1a000a68898029833e00a08acc028b0b800a2a5b80280
private def _h5:=0x34dfb885dc1c04bc22d42ae012d08b50ab004202aa0d296a2806400ad51c7fb8780584284013f0a5d4057ec3004e828b6a303a01ab00
private def _h6:=0x31282b712160a1c28bd5c482ae0a2d57120ab00c6c2860a500aa831282a926d80a9cfa002b54a1f19920a10679829708180a5424bc28c0d180a2c17302b005940a042158280
private def _h7:=0x18942a21f400ae014a02b706360a200728287052f08090ab8ae242ac0526054d0a7c1a9028402420ad004702b2068c0a2c0b982b002ca0a0410ac280
private def _h8:=0x33c043b03080207020402170302020e010b02300701
private def _h9:=0xcf82bc0c4a0aec3ad428de7210ae602802b803180adc0cbc687c2ac032636f00a901b7829e06de0a7412d428403d00ad02308296080a0ac818942b102b30a2ee02818c0280
private def _ha:=0x6de0a883ad428d0b610ae44b002b803180adc0cbc687c2ac032602290a640f402b401e40a5804b02b203fc0a3c0acc28bb80a01140a0418c0280
private def _hb:=0x21800ad012102b521800a1c3e1c286322d01b35a0eb0c8ac06cd683aa12100a9012102a238ee0ac81be029a07340a0c9c4029634d00a50b7ac28c41780a2c73f02ae1be40a04a6b8280
private def _hc:=0x42360af497382bc81200aec15ba883b813980ad423b42bf04860a344cb44cac0d73003aa0c020ac85dc829b1ae60ac005302952a320a5054642920c020a444b9c2af03740ab86cb8280
private def _hd:=0xeb50af70e082b80c4a0adc0b602b601130aa410ac2a7078f0afc0cf82be032d032b7be00aa810ac2a404970a6c0f7c2b002b30a5818942af02b30a2ee02818c0280
private def _he:=0xeb50af47a002b901ce420ee031282b703180ad418c02c0033e0af80cb40cac0405003aac70408c20a6c20282b001780a54159829406250abc0acc28bb80a
private def _hf:=0x1e3c0a3b10360807c02c030403320619021803020f0f050e030c010b022e0701
private def _hg:=0xa3200aec0e9d703ba02100ad558e42c522a60b1028b428ac08ab003aa08400a9008402a209330a7c43c42b22ecc0a748ea829b11560ac0325029511530a384c0428c14640a28067c280
private def _hh:=0xc0372844124306070704011f053206190502140f090e050c0501
private def _hi:=0x2ac8983ba346a0b18ce402c5c5190b10065f403c24c040b0464b464ac18cb003aa19c80a9867202a415190a7c98082b274fe0a75924029b31960ac07dc829526020a4468d428e32fa0a283638280
private def _hj:=0x3fd00ad833082c610800b1449982c110b00b03a01c20b420ac97002aa08400a9821002a406010ac804b82b00c6d0a0c215829601ba0a5024cc292a40206610abc180428c02160ab82c8c280
private def _hk:=0x103cc0370a4203411e40080703040332061902180f0f050e030c010b022e0401
private def _hl:=0x111a828d92d00adc15b1183b609480aa021c4286092d092b0304800ea8a040284068c0a7c21c42b22a7e0a6c60902b00b520a54a878282125a0a28d0f4280
private def _hm:=0x1f540a3718002a8015a120f0c08c4d83c20150b00f0700b700ac1a1f003aa5dcb0a1210842b20a280a6cd0f82b0c0160a58c5a8294947a0a4a1084291ad090abd114428b2a160ab8041f7c380
private def _hn:=0x320083b1038134303410a3e0808c02e03040619021801140313051002310401
private def _ho:=0x32008380137024307400a3e030907080307a02e012303040519011703020510010c0231
private def _hp:=0xc020a8108d82bb6d680ae028e42aa3ba20b087d5c2c125ce0b004cfc197c288132f5d600ab877442b523dd0a740bac2990dad0a5c54642940c020a4c4b9c2b203740ac46cb8280
private def _hq:=0x739083bd1e800af015982bb03180adc30082c1033e0a3c31282be032f032d0101400eb31c10230829b080a0acc05e029605660a540acc29406250acae02c18c0280
private def _hr:=0x4c42a002da0a3cd0def02004bc66d42ae012d08b50ab35091a8862064f00f205eb854055028e750c34317500
private def _hs:=0x1b00af3ec80d0de182004bc30d42ae012d08b50ab35091a8847066a00ff85de057ec3404e828c6a313a01ab00
private def _ht:=0x4202a803df0aa40640288031b0ac014bcf2242ae052d2b890ab0907620640fa029702620a540b7828204e70a34146428c01090a28211c280
namespace ProximityPrize.SubmissionBinaryLower
private abbrev _qb {α:Type} := @Lean.RArray.branch α
private abbrev _ql {α:Type} := @Lean.RArray.leaf α
private abbrev _qa := Int.Internal.Linear.Expr.add
private abbrev _qs := Int.Internal.Linear.Expr.sub
private abbrev _qn := Int.Internal.Linear.Expr.neg
private abbrev _qm := Int.Internal.Linear.Expr.mulL
private abbrev _qk := Int.Internal.Linear.Expr.num
private abbrev _qv := Int.Internal.Linear.Expr.var
private abbrev _qc (q:ℤ) (i:Nat) : Int.Internal.Linear.Expr := .mulL q (.var i)
private abbrev _qd (i:Nat) : Int.Internal.Linear.Expr := .neg (.var i)
private abbrev _qo := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.alt
private abbrev _qp := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.both
private abbrev _qg (e:Int.Internal.Linear.Expr) : ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .le (.num 0) e
private abbrev _qh (e:Int.Internal.Linear.Expr) : Lean.RArray ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .leaf (.le (.num 0) e)
private abbrev _qle := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.le
private abbrev _qlt := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.lt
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
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 1946*c <= 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sm0:=mid.small g0
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 <= i := ii
 have a1 : 0 <= v := vn
 have a2 : i+v <= 1 := iv
 have a3 : 0 <= e := en
 have a4 : e <= 1 := eu
 have a5 : 0 <= r := rn
 have a6 : -i <= k := ki
 have a7 : 0 <= a := an
 have a8 : 0 <= z := zn
 have a10 : 3*c <= r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c <= 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c <= a := by clear * - ca;omega
 have a14 : 2*c <= k+i := by clear * - ck;omega
 have a15 : c = 0 \/ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e <= r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) <= c := by clear * - cn;omega
 have a19 : c <= 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) <= a := by clear * - ca;omega
 have a21 : 3*c-2*(c/2) <= k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) <= 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) <= r := by clear * - er cr en eu;omega
 have a24 : 3*c+c-2*(c/2)-e <= r := by clear * - er cr en eu;omega
 have a25 : -1 <= D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) <= D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 <= D := by clear * - tw lo en eu;omega
 have a29 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : g = 0 := g0
 have a32 : w <= r+i := wi
 have a34 : v = 0 \/ 2 <= r /\ w <= 0 := by clear * - z3 vn iv ii;omega
 have a36 : -(k-r+w) <= D \/ k-r+w <= D := by clear * - zl;omega
 have a37 : 0 <= k+w+i := by clear * - zero ki ii;omega
 have a38 : 0 <= xx := by clear * - xn;omega
 have a39 : 2*xx <= r+i := xu
 have a41 : y0 <= 1 := yu
 have a43 : -xx-1 <= χ := xl
 have a48 : 0 <= χ \/ 2 <= r+i := by clear * - xe xl xu;omega
 have a49 : 0 <= χ \/ 1 <= xx := by clear * - xe xl;omega
 have a50 : D+u = (z+a+2*g-w-r+4*xx-e-y0) /\ D+u <= χ+g \/ χ+g = D+u /\ D+u <= (z+a+2*g-w-r+4*xx-e-y0) \/ χ+g = (z+a+2*g-w-r+4*xx-e-y0) /\ (z+a+2*g-w-r+4*xx-e-y0) <= D+u := tie
 have a51 : 2*(((g-z)/32)/2) <= ((g-z)/32) := by clear * - gd;omega
 have a52 : ((g-z)/32) <= 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a53 : 4458*(((g-z)/32)/2)-4458*((g-z)/32)-200*(e+u-8*((e+u)/8)) <= d := by clear * - pay gd zd g0;omega
 have a54 : 0 <= d+200*(e+u-8*((e+u)/8)) := by clear * - pay gd zd g0 zn;omega
 have a55 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c <= -1 := by clear * - bad;omega
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cqfc72_0))) (_B 5 (_B 4 (_L (_p _v2)) (_L (_le _v2 (_n 1)))) (_B 6 (_L (_p _v3)) (_L (_le (_g _v0) _v4))))) (_B 10 (_B 8 (_L (_p _v5)) (_B 9 (_L (_p _v6)) (_L (_le (_m 3 _v7) _v3)))) (_B 12 (_B 11 (_L _cqfc72_1) (_L _cqfc72_2)) (_B 13 (_L (_le (_m 4 _v7) _v5)) (_L (_le (_m 2 _v7) (_a _v4 _v0))))))) (_B 21 (_B 17 (_B 15 (_L _cqfc72_3) (_B 16 (_L _cqfc72_4) (_L (_le _v2 _v3)))) (_B 19 (_B 18 (_L (_le (_m 2 _v11) _v7)) (_L (_le _v7 (_a (_m 2 _v11) (_n 1))))) (_B 20 (_L _cqfc72_12) (_L (_le (_s (_m 3 _v7) (_m 2 _v11)) (_a _v4 _v0)))))) (_B 25 (_B 23 (_B 22 (_L _cqfc72_5) (_L _cqfc72_13)) (_B 24 (_L (_le (_s (_s (_a (_m 3 _v7) _v7) (_m 2 _v11)) _v2) _v3)) (_L (_le (_n (-1)) _v12)))) (_B 27 (_B 26 (_L _cqfc72_14) (_L _cqfc72_15)) (_B 28 (_L _cqfc72_16) (_L _cqfc72_6)))))) (_B 43 (_B 36 (_B 32 (_B 30 (_L (_bo (_le _v15 (_n 0)) (_le (_n 0) _v15))) (_B 31 (_L (_le _v9 (_a _v3 _v0))) (_L (_al (_bo (_le _v1 (_n 0)) (_le (_n 0) _v1)) (_bo (_le (_n 2) _v3) (_le _v9 (_n 0))))))) (_B 34 (_B 33 (_L (_al (_le (_g (_a (_s _v4 _v3) _v9)) _v12) (_le (_a (_s _v4 _v3) _v9) _v12))) (_L (_p (_a (_a _v4 _v9) _v0)))) (_B 35 (_L (_p _v16)) (_L _cqfc72_7)))) (_B 39 (_B 37 (_L (_le _v17 (_n 1))) (_B 38 (_L _cqfc72_8) (_L (_al (_p _v18) (_le (_n 2) (_a _v3 _v0)))))) (_B 41 (_B 40 (_L (_al (_p _v18) (_le (_n 1) _v16))) (_L _cqfc72_9)) (_B 42 (_L (_le (_m 2 _v19) _v14)) (_L _cqfc72_10))))) (_B 50 (_B 46 (_B 44 (_L (_le (_s (_s (_m 4458 _v19) (_m 4458 _v14)) (_m 200 (_s (_a _v2 _v8) (_m 8 _v13)))) _v20)) (_B 45 (_L (_p (_a _v20 (_m 200 (_s (_a _v2 _v8) (_m 8 _v13)))))) (_L _cqfc72_11))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0)))) (_B 54 (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))) (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))))))) (_U 10 (_U 15 (_U 28 (_U 29 (_C 13 (-1) (_J 40 (_V 18 0x108d025a02b2012d0a2004b404b1a81404202a5422401220a757c0c07d429b01000a6012b828202f50a350833acb8e02419f0280) (_J 40 (_J 14 (_V 16 0x2340a3805082a80f580acaa42004b404b0041409282a501250a8d9074057c28302b30a6c12b828202b30a36a4b81664280) (_V 16 0x12b828e343403a80acaa42004b404b350945c11a88c076829d013d0a6c05d829802b30a36a4baf0240698280)) (_V 18 0xc6330e800ac80740288032d032c03180a971892681004f82a103660a7410a029b03000a6008d8282c60c02f50a2c04282ae039d0a241988280))) (_J 31 (_J 38 (_C 19 (-1) (_C 13 3 (_V 17 0x3d00ad47a002b401080a980fc829f012d012c0f400aa9a81404b029d7a3001300a0c050829a02260a34bc2de8bbac240840280) (_C 19 (-2) (_V 15 0x45a82b601080a98082829f9f06012d012b116a0aa8069829d3c03c81a7a18190da90b01cf0a240840280) (_J 40 (_V 17 _h0) (_J 40 (_V 17 (_x0 _h0 468 0xf)) (_V 20 0x3ece140a82b40d269a1f012d012b30ca0aabec9228100fb02a29f1e5031fb30c81a7a1835163513c60c01050a2c0454280))))) (_C 20 (-1) (_C 11 0 (_J 32 (_C 2 0 (_C 10 0 (_V 18 0x3020ae01fd82b702840a801e682b6412c0ad008402a6095c0a7c32002b2022d022b0f2c0aa4159829e04dc0a74064029c03cd0a5c060428f01900a281080280) (_V 19 (_x2 _h0 332 0x192402b809800ab6d9eb5b540a3eed6d47600113246000e5bf8002d 30 0x42df00666480001001f0019d00000023e8001c000001e39c8009517c0003))) (_C 13 0 (_V 18 0x8002b862500adc0d0f803b431800a998b8029f1a5f0a20c0b4c0ada4fc29d1a1f0a70970029a16a00a610ac02961f700a548d0029413e00a4100b98c00280) (_V 18 0x5c000ae0cd402b70343e00ed0c6002a633e00a7c3a7c288302d302b693f0a74687c29c1a000a6889802982b300a58acc029513e00a402e0028a23400a258c00280))) (_V 18 0x3ee402a0793528dc160ed339002a6019af00e7c1f59003b2c82d01410aac260c583a90244780e77eb2029c0115580e5a0d0029592180a514b40290fac80a2b2024067200380)) (_V 18 0x77400ad80d0f803b431800a98cf8029f5c000ac83a7c288302d302b693f0a74687c29c2fe00a0c680029a22600a60ee802962b300a2c2e0028a26b00a258c00280)) (_C 11 0 (_J 32 (_C 2 0 (_V 13 0x7e02b701420a800e802b6013501080a980c7829f012d01870a78069829d016c0a5d905478240840280) (_C 13 0 (_V 16 0x203803cd0adc0cd40c602a6062e0a7c10200cb413c829d041a03c20a6010ac29601f70a5408d0294013e0a4010b818c0280) (_V 18 0x28402b803a00ad804d542002b401080a980c7829f012d28400aa40c4028401870a780ba029d01420a70050829901d00a49902c050828a018a0a240840280))) (_V 13 0x1420a8004682b6013501080a9812b829f012d992101a60a74040e3458046829401990a3405dc280)) (_V 13 0x27c0ad804d404202a6020a0a7c04b4069829d01430a0c050829801cf0a5a44509c36a42c0840280)))) (_J 40 (_J 39 (_C 13 0 (_C 11 0 (_V 16 _h1) (_V 14 0x9f02b701080a9c082829f012d012c01a60a74f00f2069e86004f8291b80da90b01cf0a240840280)) (_V 15 0x19002b601080ad00c2829f4008012d012c6a0501540a100ab829d024a0a6005e028d690b402e01250a240840280)) (_V 19 0x44702a705280ad00f402b5521f05280a236c1c14b414b00f402a4ee2305c60a75440c0fa029a03ba0a600bd429602f50a4c171428b01580ab81648280)) (_J 40 (_C 19 (-1) (_V 17 0xa9002b601080ad412b829f02f80ac804b404b054802aa6a05820402050a76a4c1a468078429802b30a36a4baf0240840280) (_C 0 0 (_C 11 0 (_C 10 0 (_V 5 0x239013701260104010f) (_J 32 (_V 19 0xf4002a064900ae6d9c02b80343e00ed8c6002b533e00a7d2e7c288302d302b9abf0a74687c29c0d800a0c960029a0b600a60c0202972b300a54c9202af31800ab98c00280) (_V 19 0x6800a8031e82b919020ae255b82b605280ad455a829f46d00ac814b414ac7cb82a90a4b0a10446029d03b20a7013c82997f150c020a5018f42af03b20a282940280))) (_V 18 0x27c00ae0045a803b610800ad4c28029f64000ac832d4288102d102b01600a10ce5429d08b50a70928029813e00a585e0028d06900a2c10002ae05100a248400280)) (_V 18 0x63000adc0d0f803b631800ad58b8029f018a000ec8697c288302d302bb0049abf0a74687c29c0bc00a65888029842b00a587dc029523400a504f80290402e))) (_C 13 0 (_J 39 (_C 11 0 (_V 16 (_x0 _h1 362 0x39800440e60011)) (_V 14 0x9f02b701080a9c082829f012d012c01a60a74f00f2069e86004f8291b80da90b01cf0a240840280)) (_V 18 0x10800a9c3d002b604200ad418202882b075806042d042c01340a1410802a402780a76800c142029a03f50a30137028b01e80abae0041080280)) (_V 19 0x5f00adaf8d40ac029f022d022c120501520a96f89006982a201230a780a3829da703d21a01b20a6009a429601ab0a56f84ef8280d88280))))) (_C 19 (-1) (_C 13 3 (_J 14 (_V 18 0x2340a3829602b552c00ad004b404b0a5802aa01080a96108e88856c74052c2b002010a0f446c050829a04ae0a080acc28d014b0ab81660280) (_J 40 (_V 20 0x34e012b828e06180ad4c3002b4012d012c18600aa804202a50d246a23c91dc330015f0a0d586c04d429a02c00a343432d8ba88240664280) (_J 40 (_V 18 0xd0e012b828e03a80ad4a9002b4012d012c15200aab5095a88c04c429da93001260a0c04f429a391802b30a36a4baf0240698280) (_V 20 0x7cdca87828e21580ad4042b003b402040acc24b424b215802aa09480a947c9011982a30a6d0a7410ac2b00a530a0c2ccc29a16660a347c3010302ae07b60a24403c280)))) (_C 19 (-2) (_V 16 0x116a0ad938cc04b404ac45a82aa01080a96108c069829d3c03c81a7a1803420a08055028d5b0b014b0a241470280) (_J 14 (_J 40 (_V 17 _h2) (_J 40 (_V 17 (_x0 _h2 396 0x1)) (_V 19 0x4202b96b0e536a0ad2b0cf1c7c04b404acc9a82aa01080a93301010802a26a3101080ac32069e8626808042028c01050a2c0938280))) (_J 40 (_V 18 _h3) (_J 40 (_V 18 (_x0 _h3 454 0x1)) (_V 20 0x31800ae4118c8038e1053600ed81683603b501840b0ecf92e429ff02df02bc6000a94c6002a40161760e100772ec39d829b0a701d9429a01267b0e6004d51438d31800a32d06c28a014ff20e240d062c380)))))) (_C 13 0 (_J 14 (_J 40 (_J 39 (_V 17 _h4) (_V 20 0xd0000a9cc6002b734000ae2fd0028ea3000ad40d0f803b407f00acc43c029f5fff0a20d000287302d302b34000a90cafc29d1a1f0a70e78029a39e00a2c47802ae06e00a04dbc0280)) (_J 40 (_C 10 0 (_V 4 0x239011f0104010f) (_V 18 (_x0 _h4 90 0x312802b931b18ae932ed68c8d40a3eeded6294012d529f00e8fac8e82f33132af917f0065cc800010d9f001531800021180006946c002d))) (_J 39 (_V 17 _h4) (_V 20 0xc6000a9cc6002b8b9d00a3ab0002b50343e00ed03f4029f611f0a20c600287302d302b31800a90defc29d1a1f0a7013002833b000a6805802983bb00a2c56002ae0e200a04c600280)))) (_C 11 0 (_C 10 0 (_V 4 0x238011f0104010f) (_J 32 (_V 20 0x1fa00a81b2c02b8d3300adf828028e0343e00ed120402b346000ac8457c288302d302b31800a9463002a3693f0a74687c29c1cc00a68c06029739800a50d9602af08c00a2a4940280) (_V 20 0xfd00a8066c02b850f00add2b8028e0116a00ed00bc02b341800aca142040b440ac42002a508400a8c8c5429d08b50a70114029a381728400a5033602af08300a286ec0280))) (_V 18 0x4ca0adc12b828e71160ad00acc2b310500ac804b404acbf582a901080a9405cc284842303b00a74082829c01420a640994296020a0a2bc02410fc280))) (_V 17 0xc3c02b50153420ed020642b302650a7c0cb40cae3e082a903180a942e20284018c0a8c2c4029d061e0a700f182990e0a0a08187828a079a0a246b1c280))))))))) 46 ⟨⟨⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a6⟩⟩⟩,⟨⟨a7,⟨a8,a10⟩⟩,⟨⟨⟨le_of_eq a11,le_of_eq (a11).symm⟩,a12⟩,⟨a13,a14⟩⟩⟩⟩,⟨⟨⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨⟨le_of_eq a16,le_of_eq (a16).symm⟩,a17⟩⟩,⟨⟨a18,a19⟩,⟨a20,a21⟩⟩⟩,⟨⟨⟨a22,a23⟩,⟨a24,a25⟩⟩,⟨⟨a26,a27⟩,⟨a29,⟨le_of_eq a30,le_of_eq (a30).symm⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨le_of_eq a31,le_of_eq (a31).symm⟩,⟨a32,((a34).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) id)⟩⟩,⟨⟨a36,a37⟩,⟨a38,a39⟩⟩⟩,⟨⟨a41,⟨a43,a48⟩⟩,⟨⟨a49,((a50).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a51,a52⟩⟩⟩⟩,⟨⟨⟨a53,⟨a54,a55⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem costCaseT (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) :
 1946*c <= 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 obtain ⟨nr,pt⟩:=near un np gp
 have ndi:=nd un np gp
 have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n := by
  by_cases h:2*g+3*c<=r+i
  .right;clear * - h np;omega
  by_cases hp:a+2*g<=w+r
  .left;clear * - hp np;omega
  exact (strong gp (by omega) (by omega)).2.2
 by_contra! bad
 have a0 : 0 <= i := ii
 have a1 : 0 <= v := vn
 have a2 : i+v <= 1 := iv
 have a3 : 0 <= e := en
 have a4 : e <= 1 := eu
 have a5 : 0 <= r := rn
 have a7 : 0 <= a := an
 have a8 : 0 <= z := zn
 have a9 : 0 <= c := by clear * - cn;omega
 have a10 : 3*c <= r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c <= 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c <= a := by clear * - ca;omega
 have a15 : c = 0 \/ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e <= r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) <= c := by clear * - cn;omega
 have a21 : 3*c-2*(c/2) <= k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) <= 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) <= r := by clear * - er cr en eu;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 <= g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a35 : u = 0 := un
 have a37 : g-D <= r+i := lg
 have a38 : 2*v <= r := by clear * - vr vn iv ii rn;omega
 have a39 : 1 <= n := by clear * - np;omega
 have a40 : e = 0 \/ 1 <= e := by clear * - en;omega
 have a41 : n+e <= 8*((n+e)/8)+1 := by clear * - nr;omega
 have a42 : 8*((n+e)/8) <= n+e := by clear * - nr;omega
 have a43 : n-1 <= D := by clear * - ndi;omega
 have a47 : 0 <= D := by clear * - np ndi;omega
 have a49 : 8*((n+e)/8)-2*e <= D := by clear * - nr ndi en eu;omega
 have a50 : a+2*g-w-r <= n \/ 2*g+3*c-r-i <= 2*n := ch
 have a52 : 4*c+2*g-w-r <= D+1 \/ 2 <= r+i-3*c \/ g <= D := by clear * - ch ndi ca gd;omega
 have a53 : ((e+u)/8) = 0 := by clear * - tw un en eu;omega
 have a58 : 2*(((n+e)/8)/2) <= ((n+e)/8) := by clear * - nr;omega
 have a59 : ((n+e)/8) <= 2*(((n+e)/8)/2)+1 := by clear * - nr;omega
 have a60 : 2229*(2*(((g-z)/32)/2)+2*((-((g-z)/32))+((g-z)/32)))+1600*(((n+e)/8)/2)-200*e <= d := by clear * - pt zz;omega
 have a61 : 0 <= xx := by clear * - xn;omega
 have a62 : 2*xx <= r+i := xu
 have a64 : y0 <= 1 := yu
 have a66 : -xx-1 <= χ := xl
 have a73 : D+u = (z+a+2*g-w-r+4*xx-e-y0) /\ D+u <= χ+g \/ χ+g = D+u /\ D+u <= (z+a+2*g-w-r+4*xx-e-y0) \/ χ+g = (z+a+2*g-w-r+4*xx-e-y0) /\ (z+a+2*g-w-r+4*xx-e-y0) <= D+u := tie
 have a75 : ((g-z)/32) <= 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a76 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) <= d := by clear * - pay zz;omega
 have a78 : 1 <= ((g-z)/32) := by clear * - gd ge zz;omega
 have a79 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c <= -1 := by clear * - bad;omega
 exact _go 20 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 31 (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cqfc72_0))) (_B 5 (_B 4 (_L (_p _v2)) (_L (_le _v2 (_n 1)))) (_B 6 (_L (_p _v3)) (_L (_p _v5))))) (_B 11 (_B 9 (_B 8 (_L (_p _v6)) (_L (_p _v7))) (_B 10 (_L (_le (_m 3 _v7) _v3)) (_L _cqfc72_1))) (_B 13 (_B 12 (_L _cqfc72_2) (_L (_le (_m 4 _v7) _v5))) (_B 14 (_L _cqfc72_3) (_L _cqfc72_4))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le _v2 _v3)) (_L (_le (_m 2 _v11) _v7))) (_B 18 (_L (_le (_s (_m 3 _v7) (_m 2 _v11)) (_a _v4 _v0))) (_L _cqfc72_5))) (_B 21 (_B 20 (_L _cqfc72_13) (_L _cqfc72_6)) (_B 22 (_L (_le (_n 32) _v15)) (_L _cqfc72_17)))) (_B 27 (_B 25 (_B 24 (_L (_bo (_le _v8 (_n 0)) (_le (_n 0) _v8))) (_L (_le (_s _v15 _v12) (_a _v3 _v0)))) (_B 26 (_L (_le (_m 2 _v1) _v3)) (_L (_le (_n 1) _v21)))) (_B 29 (_B 28 (_L (_al (_bo (_le _v2 (_n 0)) (_le (_n 0) _v2)) (_le (_n 1) _v2))) (_L (_le (_a _v21 _v2) (_a (_m 8 _v22) (_n 1))))) (_B 30 (_L (_le (_m 8 _v22) (_a _v21 _v2))) (_L (_le (_s _v21 (_n 1)) _v12))))))) (_B 46 (_B 38 (_B 34 (_B 32 (_L (_p _v12)) (_B 33 (_L (_le (_s (_m 8 _v22) (_m 2 _v2)) _v12)) (_L (_al (_le (_s (_s (_a _v5 (_m 2 _v15)) _v9) _v3) _v21) (_le (_s (_s (_a (_m 2 _v15) (_m 3 _v7)) _v3) _v0) (_m 2 _v21)))))) (_B 36 (_B 35 (_L (_al (_le (_s (_s (_a (_m 4 _v7) (_m 2 _v15)) _v9) _v3) (_a _v12 (_n 1))) (_al (_le (_n 2) (_s (_a _v3 _v0) (_m 3 _v7))) (_le _v15 _v12)))) (_L (_bo (_le _v13 (_n 0)) (_le (_n 0) _v13)))) (_B 37 (_L (_le (_m 2 _v23) _v22)) (_L (_le _v22 (_a (_m 2 _v23) (_n 1))))))) (_B 42 (_B 40 (_B 39 (_L (_le (_s (_a (_m 2229 (_a (_m 2 _v19) (_m 2 (_a (_g _v14) _v14)))) (_m 1600 _v23)) (_m 200 _v2)) _v20)) (_L (_p _v16))) (_B 41 (_L _cqfc72_7) (_L (_le _v17 (_n 1))))) (_B 44 (_B 43 (_L _cqfc72_8) (_L _cqfc72_9)) (_B 45 (_L _cqfc72_10) (_L _cqfc72_18))))) (_B 54 (_B 50 (_B 48 (_B 47 (_L (_le (_n 1) _v14)) (_L _cqfc72_11)) (_B 49 (_L _0) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0)))) (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_L _0))))))) (_U 10 (_U 14 (_U 20 (_U 22 (_U 23 (_U 35 (_J 33 (_J 43 (_V 21 _h5) (_J 43 (_V 20 (_x0 _h5 104 0x34dfb885dc110942ea8eab205912a61205016f0a1f079a3a81aee013d537280987b4643d00b2cf2013)) (_V 21 (_x0 _h5 418 0x1)))) (_J 43 (_V 20 _h6) (_J 43 (_C 23 1 (_V 20 0x110002b89c3704e70a840cbc687c2ae1a1f0ab009f02aa013e0aa00c98ad802a504620a7815b029c01540ad2e058110029501700a0c0cf828202b30a2ee0280d24280) (_C 14 1 (_J 13 (_J 34 (_V 17 _h7) (_J 34 (_C 10 0 (_C 9 1 (_V 18 0xacc2bc0b300aec1c9c2a203cb0ae419002b801080adc376c288012f08b50ab004981bb0284024a0a600c482b4026e0a5990c812b828205980a38082828a) (_V 11 _h8)) (_C 1 0 (_V 20 _h9) (_C 9 0 (_V 20 0xacc2bd07b20aec1e6828d4d0b0ae4ab802b801080adc04bc22d42ac012612500a90092829e024a0a740c482b404b80a580ab82b23b0304ae0a080f642b1020a0a2825c4280) (_V 19 0x18942bd080d0af00ea428d9a160ae557002b802100adc08bc45a82ac022624a00a90125029e04940a741cf0284018e0a5c06f8296055c0ac8081428203d90a2c0e782b0)))) (_V 17 _ha))) (_J 27 (_V 19 (_x2 _h9 427 0x19f0578018601006c58000b080000763 15 0x37e000001bf007c0fc000283b2806008a8011070700481572010824b004775721035d418161)) (_C 10 0 (_C 9 1 (_J 34 (_V 17 0x3cd0a8824cc2bc095c0a3432002b802100adc08bdc8282ae116a0ab008980c7828502a80a131c6018902b4010f0a580c1429404140a2822fc280) (_J 34 (_V 18 0x1e682a208190af017682bb0ddb0a342d842b912c00ae00c602b7032f1a1f0ab00c981ba428406de0a6024d82b4074a0a5804b02b22f0202ed0a38187828a) (_V 18 (_x2 _ha 422 0x6de0a881ecc039089b 30 0x4f402d02f80088032002405070084082c01d0087006ae4d02ca06b1)))) (_V 11 _h8)) (_J 34 (_V 17 _h7) (_J 34 (_C 11 0 (_C 7 0 (_V 20 (_x0 (_x0 (_x0 (_x0 _h9 545 0xcb) 482 0xd8b) 211 0x79688758306327278800c118170074000001e8793) 47 0x24b0046092c01d)) (_V 19 0x15982bc04ae0a340f2c2b906400ae004202b701250a840fb82bd4507012f08b50ab004980414092829e01540a117cd190c80acc291a930eb00)) (_V 19 0x1dd02bc02b60a880cf828d0b610ae44b002b803180adc0dbc2a1032f1a1f0ab00c981b7829e03fc0a100f402b401e40a5804b02b203ba0a400acc28bb80a0b00)) (_V 19 0x24a02a203500aec04fc29b0adc0a343cb02b919000ae010802b7042f22d40ab010980dcc2b4e31601900ac8139c29304e70a4406a02b101f70a2eb4c02100280)))))) (_V 18 0x687c2b903180adc10142a1032f1a1f0ab00c9825802a5013e0a141b7829e012c0a700b4028403d00ad2e0580cf828202b30a2ee02b882415a4280))) (_V 22 (_x0 _h6 150 0xc4a0ad868b82870a234b50ce46e17438883540900a001f576e8ee609bf9178033088c130a0031b31c25d3c1c1f7f226c69e801e0bf000000000001))))))))))) 48 ⟨⟨⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a7⟩⟩⟩,⟨⟨⟨a8,a9⟩,⟨a10,⟨le_of_eq a11,le_of_eq (a11).symm⟩⟩⟩,⟨⟨a12,a13⟩,⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨le_of_eq a16,le_of_eq (a16).symm⟩⟩⟩⟩⟩,⟨⟨⟨⟨a17,a18⟩,⟨a21,a22⟩⟩,⟨⟨a23,⟨le_of_eq a30,le_of_eq (a30).symm⟩⟩,⟨a31,⟨le_of_eq a32,le_of_eq (a32).symm⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a35,le_of_eq (a35).symm⟩,a37⟩,⟨a38,a39⟩⟩,⟨⟨((a40).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) id),a41⟩,⟨a42,a43⟩⟩⟩⟩⟩,⟨⟨⟨⟨a47,⟨a49,a50⟩⟩,⟨⟨a52,⟨le_of_eq a53,le_of_eq (a53).symm⟩⟩,⟨a58,a59⟩⟩⟩,⟨⟨⟨a60,a61⟩,⟨a62,a64⟩⟩,⟨⟨a66,((a73).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a75,a76⟩⟩⟩⟩,⟨⟨⟨⟨a78,a79⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem costCaseL (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
 1946*c <= 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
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
 have a0 : 0 <= i := ii
 have a1 : 0 <= v := vn
 have a2 : i+v <= 1 := iv
 have a3 : 0 <= e := en
 have a4 : e <= 1 := eu
 have a5 : 0 <= r := rn
 have a7 : 0 <= a := an
 have a8 : 0 <= z := zn
 have a9 : 0 <= c := by clear * - cn;omega
 have a10 : 3*c <= r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c <= 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c <= a := by clear * - ca;omega
 have a15 : c = 0 \/ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) <= c := by clear * - cn;omega
 have a19 : c <= 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) <= a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) <= 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) <= r := by clear * - er cr en eu;omega
 have a25 : -1 <= D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) <= D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 <= D := by clear * - tw lo en eu;omega
 have a28 : 8*((e+u)/8) <= e+u := by clear * - tw;omega
 have a29 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 <= g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i <= e := ni
 have a34 : v <= e := by clear * - ve vn iv ii en;omega
 have a35 : w = 2*g+a-r := wm
 have a36 : 5*w <= 4*g+4*r-2*e+5*i+2 := wp
 have a38 : 2*xx <= r+i := xu
 have a39 : 0 <= y0 := yn
 have a40 : y0 <= 1 := yu
 have a41 : χ = 2*(χ/2) := by clear * - xe;omega
 have a42 : -xx-1 <= χ := xl
 have a44 : 2*(xx/2) <= xx := by clear * - xn;omega
 have a45 : xx <= 2*(xx/2)+1 := by clear * - xn;omega
 have a46 : xx <= 0 \/ g <= xx \/ xx = 2*(xx/2) \/ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a50 : D+u <= χ+g \/ w+1 <= 2*g+a-r \/ 2*g+a-r+1 <= w \/ 64 <= g \/ -2*e <= χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a51 : D+u = (z+a+2*g-w-r+4*xx-e-y0) /\ D+u <= χ+g \/ χ+g = D+u /\ D+u <= (z+a+2*g-w-r+4*xx-e-y0) \/ χ+g = (z+a+2*g-w-r+4*xx-e-y0) /\ (z+a+2*g-w-r+4*xx-e-y0) <= D+u := tie
 have a53 : ((g-z)/32) <= 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a54 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) <= d := by clear * - pay zz;omega
 have a56 : 1 <= ((g-z)/32) := by clear * - gd ge zz;omega
 have a57 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c <= -1 := by clear * - bad;omega
 exact _go 28 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 37 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cqfc72_0) (_L (_p _v2)))) (_B 6 (_B 5 (_L (_le _v2 (_n 1))) (_L (_p _v3))) (_B 7 (_L (_p _v5)) (_B 8 (_L (_p _v6)) (_L (_p _v7)))))) (_B 13 (_B 11 (_B 10 (_L (_le (_m 3 _v7) _v3)) (_L _cqfc72_1)) (_B 12 (_L _cqfc72_2) (_L (_le (_m 4 _v7) _v5)))) (_B 15 (_B 14 (_L _cqfc72_3) (_L _cqfc72_4)) (_B 16 (_L (_le (_m 2 _v11) _v7)) (_B 17 (_L (_le _v7 (_a (_m 2 _v11) (_n 1)))) (_L _cqfc72_12)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqfc72_5) (_L _cqfc72_13)) (_B 21 (_L (_le (_n (-1)) _v12)) (_L _cqfc72_14))) (_B 24 (_B 23 (_L _cqfc72_15) (_L (_le (_m 8 _v13) (_a _v2 _v8)))) (_B 25 (_L _cqfc72_16) (_B 26 (_L _cqfc72_6) (_L (_le (_n 32) _v15)))))) (_B 32 (_B 29 (_B 28 (_L _cqfc72_17) (_L (_le _v0 _v2))) (_B 30 (_L (_le _v1 _v2)) (_B 31 (_L (_bo (_le _v9 (_s (_a (_m 2 _v15) _v5) _v3)) (_le (_s (_a (_m 2 _v15) _v5) _v3) _v9))) (_L (_le (_m 5 _v9) (_a (_a (_s (_a (_m 4 _v15) (_m 4 _v3)) (_m 2 _v2)) (_m 5 _v0)) (_n 2))))))) (_B 34 (_B 33 (_L _cqfc72_7) (_L (_p _v17))) (_B 35 (_L (_le _v17 (_n 1))) (_B 36 (_L (_bo (_le _v18 (_m 2 _v24)) (_le (_m 2 _v24) _v18))) (_L _cqfc72_8))))))) (_B 56 (_B 46 (_B 41 (_B 39 (_B 38 (_L (_le (_m 2 _v25) _v16)) (_L (_le _v16 (_a (_m 2 _v25) (_n 1))))) (_B 40 (_L _cqfc72_19) (_L _cqfc72_20))) (_B 43 (_B 42 (_L _cqfc72_9) (_L _cqfc72_10)) (_B 44 (_L _cqfc72_18) (_B 45 (_L (_le (_n 1) _v14)) (_L _cqfc72_11))))) (_B 51 (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_B 50 (_L _0) (_L _0)))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_B 55 (_L _0) (_L _0)))))) (_B 65 (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_B 64 (_L _0) (_L _0))))) (_B 70 (_B 67 (_B 66 (_L _0) (_L _0)) (_B 68 (_L _0) (_B 69 (_L _0) (_L _0)))) (_B 72 (_B 71 (_L _0) (_L _0)) (_B 73 (_L _0) (_B 74 (_L _0) (_L _0)))))))) (_U 10 (_U 14 (_U 25 (_U 27 (_U 30 (_U 35 (_J 41 (_V 20 _hb) (_J 41 (_C 13 2 (_C 10 15 (_V 14 0xa37103603080207030603040332061a02180302050e010b022e0701) (_C 19 0 (_C 13 1 (_C 11 1 (_V 20 0x57a82ba37300ae419282a904140a1c14b66a242ac052b2b890aa82dc82a405b90a800ad82b201ca0a740de029902600a0c2b3829802b60a4420fc29005670a2e70b80784280) (_C 13 0 (_V 19 0x1b00aecd0d6181c04b430d42ac012b08b50aab5091a883ecc87066a00ff859e053ec3004e828b6a2e3a01ab00) (_C 10 23 (_C 2 0 (_V 20 0x3c10af427302bc1fe00ae830402b901080ad420c8287012dbdb50ab004ac22d42aa042b0ac8086c29c05a80a6409282960ff00a3c139828e042b0a30092828b028a0ab811e8281) (_C 20 (-139) (_V 20 0x891c0af40d06603bc0cae180eebe8002b90135600ed4086c2be0306380e1c04b02ad52bc330eb00d1c2ab1c89330ea809ab003b201b1980e640abae039606570c0e3c06833038e026ac00e300770b038b0154a00eb807d320381) (_C 0 0 (_V 19 0x36d02bc2b980ae849402b901080ad40d1c2bf013e0b520a1c04b40400003ac02d20a10155c2b208000a64092829615cc0a3c1b6828e05570a300ab828b03520ab81828281) (_V 20 0x4082bd3c3c03900ae420a634ff081c04b44ed42ac012b08b50aa804402a48820fb325819013a0a58783bec3004e828b6a2e3a01)))) (_C 11 2 (_J 13 (_V 19 0x40f82bc05b00ae4061c103b802260aa475a828d062d062bf7c00aa821582a4042b0a8024b829b07be0ac02bcc28305660a5819f0282081f0abc159828b01700a283ac4280) (_C 2 0 (_V 20 _hc) (_V 21 0x211b02bd1ed20af190402b9059a0aa4c5542bf090c0a3498b4aa782ac262b014ade0ea8b3282a416650a8060102b2021a0a6c24082b02a320a58a8c829218040a443da42af06e80ab87fdc280))) (_V 19 (_x2 _h7 121 0x18d815e89080576061a00b8f45007e000a05aa24d07859650916c2fc8546864ed27617583cb027580121ed0008023a00760e7201f 61 0xf)))))) (_C 11 1 (_C 10 18 (_C 11 0 (_C 7 0 (_C 1 0 (_C 2 0 (_C 9 32 (_V 18 0x1e6800ef41890003b901526a0edd08002b5f9cb0b03432c2bf012b800ef9342c286402d402b022d400ea9342c2b293ea0a6c45a82b092800a56a4d42af82800a2804c300380) (_C 10 16 (_V 12 0x103604410340033f03080207031c0218020e010b022e0401) (_V 18 0x42b0af419002b99a160ae004202b5031e0b06f10068f804b404ad57002aa026e0a6c0ab82b03b03024a0a50063c2af01250a2d00b80550280))) (_C 0 0 (_C 25 7 (_V 21 0x4d7d43bdf9860adc0876403b650800aa40494003c19d750afd00702be03cb0a1900b500ac08b5003aa92800a9a4a002a403cb0ac878e029b116a0ac1d6c82987cc30abceb6428b0cce0a2a00d4280) (_J 39 (_V 19 _hd) (_J 39 (_V 9 0x23b022701400207402c010401200219010e) (_J 39 (_C 25 8 (_C 24 (-9) (_V 5 0x2440243012701240123) (_V 19 (_x2 _hd 348 0x31f4063 196 0x17))) (_V 19 0x3ad42bd1e800ae40739083b803180ad462502c3033e0af80cb40cac0405003aa0c4a0a941bb028406250a80230829b080a0ac005e029505660a500acc28bb80a0b00)) (_C 10 16 (_C 24 (-9) (_V 8 0x444024301400224022301040120010e) (_V 5 0x2440127024101250133)) (_V 18 (_x0 _hd 107 0x1d6a15efcab1098ec9442982f08171c23ed51e80d11581707e5afd995f7a505804d6ea962d70674807e193a0158153804a0faa001))))))) (_V 18 _he))) (_C 10 16 (_C 24 (-9) (_V 18 0x836013502400a3f073e030807070306a02c012303040332051901160302050e010b022e) (_C 9 31 (_V 19 0x1e682bd06400ae40aa02b701420aa414e02c104940b000a7028702850a1804b675d42ac012b08b50aa809282b302850ac8129829904ae0a0805502af020a0a2825c4280) (_V 11 0x10360341043f073e0308020702180302020e010b022e))) (_V 18 (_x0 _he 1 0x1ea400107a900140a3a10561bf2d7dd33984526307b60d422da04dd001c1ad80120123002e068601d824b004975720681d45)))) (_V 20 0x2b7510ef40f07603bc02cf500ee440482b7c6000ad4df60287c02dc02b0687c00ea9fb2c284e7210ac8d0f82b03c160a5805eda8394f9cb0a4b9c8429108090abdb0582ae64ac0a06937c280)) (_V 16 _hf)) (_J 13 (_V 18 0xeb50a3431282bb1e800ae40739083b803180ad40cb40cac0405003aac70408c20a6c20282b001780a541598294033e0a0818942af02b30a2ee02825b8280) (_C 7 2 (_V 19 (_x0 (_xL _he 30 312 0xadc0001dbe00d03611238bd6a40e2a60c4bbb4c87205e0009800b) 7 0x24b007a092c0120000031805)) (_V 19 (_x0 _h7 61 0x25ce15e8cb10574286a00d8d34001a09c4018018d811486cc1e6e7e6a55184f0521a192a3ca0228805e0e0400905c700400f2001000548034000000f))))) (_V 19 (_x2 _h7 121 0x18d815d09080572061a00b8f45007e000a05aa24d07859650916c2fc8546864ed27617583cb027580121ed0008023a00760e7201f 61 0xf)))) (_V 18 0x8b500ae00ee02b503b80a1f0c1820b420ac201412202a402440a8021d02b201e00a0c190029607880a501ec428c0a040a2c0ee02ae02a00a041720280))) (_V 18 (_x2 _h6 150 0xc4a0adc4858b8f08995d42006c26e574381b7090322ac690800606615db691c830b3c04069f22b46ea80341aaa00046e00001 61 0xf))) (_J 40 (_V 20 (_x0 (_x0 (_x0 _hb 515 0x7af800e0000000013f) 436 0x321) 240 0x3)) (_J 40 (_Z 50 40) (_J 40 (_Z 30 40) (_J 40 (_C 19 0 (_V 5 0x40360128202a011b0130) (_C 14 2 (_V 19 0xf48003b70c3e880ed894802b506900a1c14b4286b42db42b94800a9094802a21cfc0a7eb1f02b23f080a747a402b08ca00a5957202942d400a0b31bc28cb7840a2f3b90280) (_C 13 15 (_V 20 (_x2 _h6 150 0xb980ef2cbdc428690e08995502006c1f2574381b7090322ac01ec0ba0eee08b491e8029bc32000d22087e6801d18ee003c1230003 47 0x3c2bf)) (_C 11 0 (_C 10 32 (_C 25 9 (_C 9 128 (_V 20 0xd180af2ba602bb20a00ae00e92003b722d40ad844302a908040a1c0f94286022d022b574c0a984c702a4110c0a8462f82b2095c0a74749029902840a540f3428c04140a282618280) (_V 21 0x16f7c2bc034b340eede8a82ba33ba0ae40414d83b6513a0aa43cb43cac0696683a660b20a9144e82a113690a7d6f302b23e7b0a7144e829b0bb80a581c982940f4b0a482a4829109060a08f45428e)) (_C 19 1 (_C 2 0 (_V 21 0x2085783bc0173400eee6cb82b92e680ad4c1c02bd01a40a1c52c42862d2d2d2b0598800eaae6802a52e680a881cfc29f05ff0ac86c4829d2cc40ac08ca029615720a50b7842921fb60a44a1a4280) (_C 13 16 (_V 22 0x14f282bc7bc00aecd4a02b90f780ad4e4c02be03340af444e82870a8d0a183cb43caeb2002aa3de00a943de02a26e1f02cb0ac815902b012de0a584b7829207b60a441c982ae05460a0432b4280) (_V 22 0x13d95e0ef005cd003bb94260ae4b9a02b50119400ef80ae42862d2d2d2b0b74800eaae6802a52e680a89209828411030a7c085c2b250640a6d6e902b0389a0a5071342922dc60a45858828223280a2a36cc280))) (_V 22 0x105360ef1ef002bb5ba40ae8c5882b95dc00ae03de02b503c00a1c69742860f2d0f2b3de00a943de02a23bb00a102b0c29f1a270ac84b78294096f0a483d0829120760a08b74828e0bb80a28571c280))) (_C 19 1 (_C 2 0 (_C 13 16 (_C 25 9 (_V 22 (_x0 _hc 167 0x1114415d92e7811891853bb96e1073c22983e9d891f9b2c4f5ad134f67f5a05d86dd1709d4d8ac23026e1fb0014881e005606b6019898000065f5)) (_V 21 (_x2 _h6 150 0x9fc0af08090efc008c428d62708917972004c1f2574381b7090322ac01ed36a0ee023e491f40333c220b2f22b46ea8034147a003c1230001 61 0xf))) (_V 22 0x5ef4a0eecf5c82ba93120ae40c602b51cc00af43cb43cac0de9003aa0c600a900c602a203180a7840d829d1c520a6c6f482b007bf0a0c20802960abe0a5035fc2923c0a0a407ae42af03980a287bc0280)) (_V 21 0x4610af00451b83bb0e7e0ae87c382b901080ad414b414aed7002aa04200a9004202a2c43203020a74129829b05ae0ac00fa029602620a50146429201cc0a442288290073f0abc2210280)) (_V 20 0x24d440eeede102b912900ad40d2028719870a1968b568ac07a4003aa4a400a904a402a20e7e0a7d58f82b20f480ac07e1028346500a58ab902945bc20a48d8902824f470a321bd8280))) (_C 19 1 (_C 13 16 (_C 10 34 (_V 16 (_x0 _hf 176 0x14001a000e0fc830c82b)) (_V 22 0x2940af04c402bb04b00ae4bc002b757120ad804202b504e20a1c14b414ac10802a401080a88115c2b201780a6418c8283064a0a58096028f014a0abc157c28c064a0a2c09882ae01c20a0413c4280)) (_C 13 20 (_C 11 8 (_C 13 19 (_C 11 6 (_C 13 18 (_C 11 4 (_C 13 17 (_C 11 2 (_C 10 36 (_C 2 0 (_V 20 _hg) (_C 25 9 (_V 9 0x203701290a46014505260124012101320119) (_V 21 0x3500aec059c683ba07380ad4e7002c6072d072bf0800aa873802a507380a880fb0284013e0a7f8ccad86c1e102b0050e0a580f00294050a0a08206c28c06ee0a2da8282d7c280))) (_C 25 9 (_C 7 4 (_V 21 0x5c00aec0421083ba0c020b1818c02c50c4a0b1015982c3032d032b9e400aa80c602a603180a9016a829b04f20ac015a428301a00a58089829402b30a480cf828206250abee02825b8280) (_V 21 (_x0 _h7 61 0x40c0056eae2415b0973858c14a01a62de00a262b101c4022286150f4a09c21e683c4869080145b5800f0095079489d6195434e020400440f2001000548034000000f))) (_V 23 0x10960aebc0e404202b508400b1611100f402c2fa07012d012b11000aa810802a501080a882cca20c1a80c0508296780f422f01130a30050828b7a2e5a01fd00))) (_V 21 (_x2 _h7 121 0x3040056eae2415b0084056a18d81a52ac90a2408941e683cd018e870006dc16283c6868a0038511a01a802507a18d0e01dc009023a00760e7201f 61 0xf))) (_C 10 40 (_C 11 3 (_J 13 (_V 3 0x239010d010f) (_V 21 0x2a45783ba09480ad5858828d7e5e0b100465003c22d2d2d2b06d0800ea894802a409480a888c1828411030a7c9cdc2b250640a6cda102b0389a0a50c1fc2910eb00a40713428b23280a28b144280)) (_V 13 _hh)) (_C 2 0 (_C 25 9 (_C 10 41 (_V 21 _hi) (_V 22 _hj)) (_V 23 (_x0 _hj 246 0x1d0300ee821ff6b7f40cc91f2b4a2c1d7746d0f4682ec228ef0f2525232a08000400a5000030000001810f802c0840000021))) (_V 22 0xd0f00ae821002b535e10b10ff282c35bfe0b054dc02c004880a1ca0b4a0ac0713003aa21000a9021002a215c50ac838982b029ae0a5822882942dff0a480cd02821fe50abc781428c0a6e0ab8debc280)))) (_V 21 (_x2 _h7 121 0x3040056eae2415b0084056a18d81a42ac90a2008941e683cd018e870006dc16283c6868a0038511a01a802507a18d0e01dc009023a00760e7201f 61 0xf))) (_J 13 (_V 3 0x239010d010f) (_C 10 44 (_V 20 (_x2 _hg 432 0xa08756e2e6953010f20b601dde3d40488186001 210 0xb97801b19c200b4f8f402f)) (_C 25 9 (_V 22 0x5cc60ae814982a9460c0b0c4de828d38400b0065182bf092d092b7cc00aa88c182a60e6e0a9014982a103670a7c3b642b210140a6c0f982b00b520a500bc029209b30a440ae428b07080a282374280) (_V 23 (_x0 _hc 167 0x2b7510774273015ace6005022789ff3e5467c18c479cdd3a81020c016a33fe41d1d7fdc2b246dd34fa94d0adab02681fb001486ca0056209a019898000065f5)))))) (_V 21 (_x2 _h7 121 0x3040056eae2415b0084056a18d819b2ac90adc08941e683cd018e870006dc16283c6868a0038511a01a802507a18d0e01dc009023a00760e7201f 61 0xf))) (_J 13 (_V 3 0x239010d010f) (_C 11 7 (_V 21 0xfc5b103ba2f700ad40bbf083c00228300e3419dd403bee62de62b275e000eaaf7002a42f700a8b69582845e830a7f15a02b201da6a0e6c04ebc03b01b3a0a5404184839483090a4bd360291ceea0a2b9620280) (_C 0 0 (_C 10 49 (_V 16 _hk) (_V 22 0x6967680ee9bd802b501b4ac0f080cd73038d07c3d00ef81c51d83bd021c0ab408702ab4711800ea806f6003a46f600a8a0edc29f01708c0ec80b069839b02388c0ec2b59829601f9d20e5006a93c39201dfec0e4769582aff87a0a2809e750380)) (_V 21 0x2a45783ba09480ad4b1442c161620a340465003be7e5e0af4b4b4b4ac1b42003aa25200a9025202a223060a10440c29f27370ac9419029b36840ac0e2682940eb00a48c1fc2910d9d0a2c8ca028a))))) (_V 21 (_x2 _h7 121 0xb980578c10015bab89056c021019e27670ada08941e683cd018e870006dc16283c6868a0038511a01a802507a18d0e01dc009023a00760e7201f 61 0xf))) (_J 13 (_V 3 0x239010d010f) (_V 20 0x10900af0d1f82b607380ad464c828d232d232b0116800ea873802a407380a8818d829f214f0ac80e3829b08b40ac0251028319460a584b0029428870a308a9828b02120a287ea4280)))) (_V 20 0x126a20ee829682b909480ad406902872d2d2d2bf4800aa894802a409480a881cfc29f2b1f0ac81e902b00fc20a0c8ca029615720a506c48282052d0a3cd19c28c2de10a2d0dec280)))))) (_C 19 0 (_C 13 5 (_C 2 0 (_V 18 (_x2 _h6 150 0xc4a0adc4846c85b2013718d691689fdc966a61f17663049e2fab56580414b3cd763bc2a069f22b4462801d18ee003c1230003 61 0xf)) (_C 13 4 (_V 18 (_x2 _h6 150 0xc4a0adc48e1a85b3250718aa8fb89d2c799a61b33be1d410810606615db691c83493c04069f22b4462801d18ee003c1230003 61 0xf)) (_C 10 10 (_V 15 0xa3a1037030808070306c02c03040332061902180302050e010b022e0701) (_C 1 0 (_C 11 0 (_C 7 0 (_C 9 41 (_V 18 0x12b800eec0651a83ba0414000ee508002a8d8cb0af8079a003bd2c0b0a1900b500ac08b5003aaafcb0a10b02c2b293ea0a6c45a82b050800a5728d42af82800a2804c300380) (_V 18 0x2aa0ae9d4e00f402b758160ad804202a801130af80f502bd012d012b34c00aa804b029b01a60ac0050829601550abc050828b7a2e5a01fd00)) (_V 20 0x4aa0af210e80f402b701080aa00b342bdfa07012d18b50ab004ac22d42aa9e0401130aca0064050829601420a48044c291422f7a2e5a01fd00)) (_V 19 (_x2 _h7 121 0x63605782e6019f23c50af008941e683cd559f804809c2432a3c285ea80545b5800f009507958d0e01dc009023a00760e7201f 61 0xf))) (_J 13 (_C 10 11 (_V 15 0x73b10370a3d0f080807c02c03040332061902180302050e030c010b022e) (_V 19 0xf5028d5a3b03d00adc04202a8843dfa0701130a1804b462d42ac012b08b50aaa7810044c2b2801901420a5908bc050828b7a2efd00)) (_Z 59 13)))))) (_J 13 (_V 17 _hl) (_C 13 11 (_C 11 11 (_C 13 10 (_C 11 9 (_C 13 9 (_C 11 7 (_C 13 8 (_C 11 5 (_C 13 7 (_C 11 4 (_C 10 19 (_C 11 3 (_C 13 6 (_C 10 15 (_C 11 1 (_C 20 (-125) (_C 10 12 (_V 20 0x3a7f028d032fa00edc29c2883b633900aa1a3502c9a14898080b1cc8b74cac3196003aa898e0a10a8c829f4c040acb248029b632c0ac0fb902964c040a44d1a828e65f40a286c70280) (_C 7 2 (_V 18 0x3a7f028d032fa00edc84fa883b633900aa005f0503caa8d40b268520c8b74cac5f32003aa1f220a106bf829f0124580e6ef9902b03ee40a5951a82af65f40a299c80280) (_V 19 (_x0 _h7 61 0x294055025ce1a1ade00a2e2b101c7822286150f4b5986015800211c0000850aa014018187c28d26198434e020400440f2001000548034000000f)))) (_C 10 12 (_C 11 0 (_V 19 0x4de828d38400adc0699183b609480aa065182ca092d092b0121800ea85ed828403670a7c26cc2b210140a6c24302b00b520a5026cc29102f00a4016a428b07080a282374280) (_V 13 (_x0 _hh 144 0xe87d3a0d1444c62b))) (_C 7 2 (_V 18 0x17660a3546402b704c2800ed814a02a826020b2843882c90548052d0261400ea83ec428402b30a7c74f029b130a0ac00fa0297064a0a5421c42af0a320a282940280) (_V 18 (_x0 _h7 61 0x294055029840340d0409c10fde3bd82798669069a1e632a7855286fc521a192a3ca00a0800c0884009009300400f2001000548034000000f))))) (_C 0 0 (_V 16 (_x0 _hk 160 0x1374de70000413041647c82b)) (_V 19 0x5280aa010ac2c80c6c0b1c5cc02c506f20a1c14b6b4242ac052b2b890aa80f7028406250ac810302998418064a0a5818d828f06250a301a3028b02e60ab80b28281))) (_V 19 0x4202a8d44603500b16e81c04b44ad42ac012b08b50aaa5813ecc9406404c829610146a2ffb0c013a0a2da8b8e8040454280)) (_C 11 2 (_V 20 0x361a0a34105e983b619c80aa0e4982c69c400b1417802c3192d192b02e5800ea9109828409c70a7c724c2b22ab40a6c5cb02b01f720a50724c29102f00a383ee428b13880a285bf4280) (_C 10 16 (_V 13 (_x0 _hh 144 0xd27000021444c62b)) (_C 0 0 (_C 9 53 (_V 19 0x5d9828d05280aa054642c917460b1d46402c50f340b1014b40429243ac052b2b890aa84794284079a0ac80cf029b06f60a641928295079a0a442e8c2af0a320a285f3c280) (_C 10 17 (_V 10 0x4002b6084a05490548802a0204011f041b0430040e) (_V 20 (_x0 _hc 167 0x846c1ce53a1c128072c32e83e343e075b3b479be67b557b8b2a4e4ecebb194d4aa16825c00000000a5400003b50000098000065f5)))) (_C 7 6 (_V 18 (_x0 _he 96 0xeb634fe4e040a982784116ea9112ff5ca1e3adf38f1042c43bcaf318b8b8a0aa7c0010000000d68000033e000000d8000c1d)) (_V 19 0x5280aa04b9c2c9042b0b2065882c417300b041bc8287052dad090ab014acae242aa03dc0a1018942b2040c0a6610601928296068c0a48189429102e60ab80b28281)))))) (_V 16 (_x0 _hf 208 0x7800780077))) (_V 20 _hm)) (_V 19 (_x2 _h7 121 0x294055018d81a5aac90a2208941e683cd559f804809c2432a3c285ea80545b5800f009507958d0e01dc009023a00760e7201f 61 0xf))) (_C 10 22 (_C 7 10 (_V 17 (_x2 _hl 340 0x1b9d000097bc4cd2cd943811e2bee01ae6a84047 15 0x1137801c00000001f11)) (_V 19 0xb632438dc6000aa015644c3c3056c460f0830f0003c1046b6e0f0300b700ac1a1f003aa05728d0e13632c29f0235b70ec806eef839b343e0ac3c6002950235b70e46a6dc28202b6230e38061e0038a)) (_V 20 (_x0 _hm 439 0x800000000400000003f)))) (_V 19 (_x2 _h7 121 0x294055018d81a4aac90ade08941e683cd559f804809c2432a3c285ea80545b5800f009507958d0e01dc009023a00760e7201f 61 0xf))) (_C 10 26 (_V 19 (_x0 _hi 210 0xab2260ee8d1a82b2cd9a3f3ddcfc172185fdaafd8983c2c08efd17d63622ebef3ab6b29a02b08043a5ac801b331b00b54bf002f)) (_V 20 (_x0 _hm 440 0xc00000007c00000001f)))) (_V 19 (_x2 _h7 121 0x294055018d819baac90ada08941e683cd559f804809c2432a3c285ea80545b5800f009507958d0e01dc009023a00760e7201f 61 0xf))) (_V 19 0x259682bc6e700a3428fbd03b62f700aa0052c403bd2e2d2e2b06b0000eaa043828412e70a7cc3e02b25ee20a6cd6002b005720a54d1a82941a350a48c3e029129620a28b7a0280)) (_V 19 (_x2 _h7 121 0x63605782e6019923c50af008941e683cd559f804809c2432a3c285ea80545b5800f009507958d0e01dc009023a00760e7201f 61 0xf))) (_V 19 0x1637403bb02027e0ee80cc5d038d0318000ea00c002ad03000aac687c003aa0585620e12b42429f036a960ec8060ac839bd0f80ac0069918396021fba0e500404fc3910269570e300ad88c38bb1ba0a280b15a8380)) (_V 19 0x27c0ae80f402b901080aa3e81c04b462d42ac012b08b50aab8010044c2b2801901420a5804f828f01130a30050828b7a2e42095a01fd00)) (_V 19 0x16ccc03b904954c0e3415a8003a805400ab415002ab2db6400ea8209e34384ee800a7c15e79c3b20224180e6c05b6c83b003639a0e580cdb9839401013f0e4c0404fc3910478a80e3013fc3438bb6660a28156864380)))) (_V 17 0x45a80ad810802a80207042d402c042b350506120a127c7c122c2b2021903200a5807a029402680a08122c28c04140a2c1874280)))))))))))))) 46 ⟨⟨⟨⟨⟨⟨a0,a1⟩,⟨a2,a3⟩⟩,⟨⟨a4,a5⟩,⟨a7,⟨a8,a9⟩⟩⟩⟩,⟨⟨⟨a10,⟨le_of_eq a11,le_of_eq (a11).symm⟩⟩,⟨a12,a13⟩⟩,⟨⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨le_of_eq a16,le_of_eq (a16).symm⟩⟩,⟨a18,⟨a19,a20⟩⟩⟩⟩⟩,⟨⟨⟨⟨a22,a23⟩,⟨a25,a26⟩⟩,⟨⟨a27,a28⟩,⟨a29,⟨⟨le_of_eq a30,le_of_eq (a30).symm⟩,a31⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a32,le_of_eq (a32).symm⟩,a33⟩,⟨a34,⟨⟨le_of_eq a35,le_of_eq (a35).symm⟩,a36⟩⟩⟩,⟨⟨a38,a39⟩,⟨a40,⟨⟨le_of_eq a41,le_of_eq (a41).symm⟩,a42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a44,a45⟩,⟨((a46).imp id (fun _q0=>((_q0).imp id (fun _q1=>((_q1).imp (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩) (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩)))))),a50⟩⟩,⟨⟨((a51).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩)))),a53⟩,⟨a54,⟨a56,a57⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem costCaseB (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g+3*c<=r+i \/ a+2*g<=w+r) :
 1946*c <= 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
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
 have a0 : 0 <= i := ii
 have a1 : 0 <= v := vn
 have a2 : i+v <= 1 := iv
 have a3 : 0 <= e := en
 have a4 : e <= 1 := eu
 have a5 : 0 <= r := rn
 have a6 : -i <= k := ki
 have a7 : 0 <= a := an
 have a8 : 0 <= z := zn
 have a9 : 0 <= c := by clear * - cn;omega
 have a10 : 3*c <= r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c <= 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c <= a := by clear * - ca;omega
 have a14 : 2*c <= k+i := by clear * - ck;omega
 have a15 : c = 0 \/ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) <= c := by clear * - cn;omega
 have a19 : c <= 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) <= a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) <= 2*k-w := by clear * - cw bn;omega
 have a25 : -1 <= D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) <= D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 <= D := by clear * - tw lo en eu;omega
 have a29 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 <= g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i <= e := ni
 have a34 : v <= e := by clear * - ve vn iv ii en;omega
 have a35 : g <= r := gr
 have a36 : 2*g <= w+r \/ 2*g-i <= r := far
 have a39 : 2*g+3*c <= r+i \/ a+2*g <= w+r := away
 have a41 : 2*xx <= r+i := xu
 have a43 : y0 <= 1 := yu
 have a44 : χ = 2*(χ/2) := by clear * - xe;omega
 have a45 : -xx-1 <= χ := xl
 have a47 : 2*(xx/2) <= xx := by clear * - xn;omega
 have a48 : xx <= 2*(xx/2)+1 := by clear * - xn;omega
 have a49 : xx <= 0 \/ g <= xx \/ xx = 2*(xx/2) \/ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a52 : D+u <= χ+g \/ z+a+g-w-r-e-5 <= 5*χ := by clear * - tie xl yu;omega
 have a53 : D+u <= χ+g \/ w+1 <= 2*g+a-r \/ 2*g+a-r+1 <= w \/ 64 <= g \/ -2*e <= χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a54 : D+u = (z+a+2*g-w-r+4*xx-e-y0) /\ D+u <= χ+g \/ χ+g = D+u /\ D+u <= (z+a+2*g-w-r+4*xx-e-y0) \/ χ+g = (z+a+2*g-w-r+4*xx-e-y0) /\ (z+a+2*g-w-r+4*xx-e-y0) <= D+u := tie
 have a55 : 2*(((g-z)/32)/2) <= ((g-z)/32) := by clear * - gd;omega
 have a56 : ((g-z)/32) <= 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a57 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) <= d := by clear * - pay zz;omega
 have a59 : 1 <= ((g-z)/32) := by clear * - gd ge zz;omega
 have a60 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c <= -1 := by clear * - bad;omega
 have a61 : w <= r+i := wi
 exact _go 28 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L r) (_B 5 (_L k) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L c) (_L u))) (_B 11 (_B 10 (_L w) (_L ((r-e)/2))) (_B 12 (_L (c/2)) (_L D))))) (_B 19 (_B 16 (_B 14 (_L ((e+u)/8)) (_B 15 (_L ((g-z)/32)) (_L g))) (_B 17 (_L xx) (_B 18 (_L y0) (_L χ)))) (_B 22 (_B 20 (_L (((g-z)/32)/2)) (_B 21 (_L d) (_L n))) (_B 24 (_B 23 (_L ((n+e)/8)) (_L (((n+e)/8)/2))) (_B 25 (_L (χ/2)) (_L (xx/2))))))) (_B 37 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cqfc72_0) (_L (_p _v2)))) (_B 6 (_B 5 (_L (_le _v2 (_n 1))) (_L (_p _v3))) (_B 7 (_L (_le (_g _v0) _v4)) (_B 8 (_L (_p _v5)) (_L (_p _v6)))))) (_B 13 (_B 11 (_B 10 (_L (_p _v7)) (_L (_le (_m 3 _v7) _v3))) (_B 12 (_L _cqfc72_1) (_L _cqfc72_2))) (_B 15 (_B 14 (_L (_le (_m 4 _v7) _v5)) (_L (_le (_m 2 _v7) (_a _v4 _v0)))) (_B 16 (_L _cqfc72_3) (_B 17 (_L _cqfc72_4) (_L (_le (_m 2 _v11) _v7))))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_le _v7 (_a (_m 2 _v11) (_n 1)))) (_L _cqfc72_12)) (_B 21 (_L _cqfc72_5) (_L (_le (_n (-1)) _v12)))) (_B 24 (_B 23 (_L _cqfc72_14) (_L _cqfc72_15)) (_B 25 (_L _cqfc72_16) (_B 26 (_L _cqfc72_6) (_L (_le (_n 32) _v15)))))) (_B 32 (_B 29 (_B 28 (_L _cqfc72_17) (_L (_le _v0 _v2))) (_B 30 (_L (_le _v1 _v2)) (_B 31 (_L (_le _v15 _v3)) (_L (_al (_le (_m 2 _v15) (_a _v9 _v3)) (_le (_s (_m 2 _v15) _v0) _v3)))))) (_B 34 (_B 33 (_L (_al (_le (_a (_m 2 _v15) (_m 3 _v7)) (_a _v3 _v0)) (_le (_a _v5 (_m 2 _v15)) (_a _v9 _v3)))) (_L _cqfc72_7)) (_B 35 (_L (_le _v17 (_n 1))) (_B 36 (_L (_bo (_le _v18 (_m 2 _v24)) (_le (_m 2 _v24) _v18))) (_L _cqfc72_8))))))) (_B 55 (_B 46 (_B 41 (_B 39 (_B 38 (_L (_le (_m 2 _v25) _v16)) (_L (_le _v16 (_a (_m 2 _v25) (_n 1))))) (_B 40 (_L _cqfc72_19) (_L (_al (_le (_a _v12 _v8) (_a _v18 _v15)) (_le (_s (_s (_s (_s (_a (_a _v6 _v5) _v15) _v9) _v3) _v2) (_n 5)) (_m 5 _v18)))))) (_B 43 (_B 42 (_L _cqfc72_20) (_L _cqfc72_9)) (_B 44 (_L (_le (_m 2 _v19) _v14)) (_B 45 (_L _cqfc72_10) (_L _cqfc72_18))))) (_B 50 (_B 48 (_B 47 (_L (_le (_n 1) _v14)) (_L _cqfc72_11)) (_B 49 (_L (_le _v9 (_a _v3 _v0))) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_B 54 (_L _0) (_L _0)))))) (_B 64 (_B 59 (_B 57 (_B 56 (_L _0) (_L _0)) (_B 58 (_L _0) (_L _0))) (_B 61 (_B 60 (_L _0) (_L _0)) (_B 62 (_L _0) (_B 63 (_L _0) (_L _0))))) (_B 69 (_B 66 (_B 65 (_L _0) (_L _0)) (_B 67 (_L _0) (_B 68 (_L _0) (_L _0)))) (_B 71 (_B 70 (_L _0) (_L _0)) (_B 72 (_L _0) (_B 73 (_L _0) (_L _0)))))))) (_U 11 (_U 16 (_U 25 (_U 27 (_U 35 (_J 31 (_J 42 (_J 15 (_V 19 0x13b828f423742074930012f08b50ab804b422d42ac01080a9108881810061829e641ac8173815011e0a0b9031082c0bb0280) (_J 32 (_V 19 0xf982a0035a0a3f18df6cc00cbc687c2ae032d1a1f0ab00c602a4c6221204ac1e05120a680960297a815c60d02ac0a33182c0610280) (_V 20 0x16e00a802b9828f06d00ad812f82b706d00a203e1c2b0192fd9ad0ab864b766b42ac12f80a9012f82a207360a68047828313880a5c37f02951b9e0a346a1828c02120ac45fc8280))) (_J 42 (_C 13 2 (_C 11 1 (_C 10 18 (_C 11 0 (_C 13 1 (_V 19 0x1d500af06e582bb03c60aaba87c0cbc687c2ae032d1a1f0ab01b782a4036f0a8404c029e02060a74706c076029a06020a600c042940aca0a48702c075c280) (_J 32 (_V 8 0x120023a03090104021a010201100101) (_C 19 0 (_C 10 16 (_C 20 (-3) (_C 1 0 (_C 0 0 (_C 25 7 (_C 7 0 (_C 10 15 (_V 7 0x2440108202e0104011e01190110) (_V 21 0x16c20af43f802bc5c3b03c60aa81d002c416160b0c36f02c20d520b001e3c2b0032f032d25800ab01b782a606de0a901bb829b012c0acd7060b8500e802b205c20a2c18c0280)) (_V 16 _hn)) (_J 39 (_V 3 0x12702420125) (_J 39 (_V 9 0x2270141023e0208402e0121010402190110) (_J 39 (_C 25 8 (_C 7 0 (_C 20 (-139) (_C 10 15 (_V 16 (_x0 _hn 48 0xa000000190400000e370000c329c32a051d0401030c0207)) (_C 2 0 (_V 17 0x268582bd18900af004202b704c20b2009302c7079a0b1412b82c002b30ac004bc04b557002ac04b80a6c0ab82b3024a0a5804982b2020a0a2c0840280) (_V 18 0x6bfcfa0ef42fa8003bc0135600edc0bcf703c804cce80f1c10ac2c605beb40f140510e03c0012c0abc155c2ad647d000eb00daf2039b0323e80ecc0abae03970266740ec80437b038c47e00a2c09ab00380))) (_C 24 (-9) (_V 5 0x2470244012701240123) (_C 2 0 (_V 17 0x73ea03bc074b0aa9b1a82c850960b1fcd002c595c00b0159802b0202f202d0116a00eb0a12c2b524c00a7927d429b08b50acc83d429641400a2d0800280) (_C 10 15 (_V 7 0x2490108202e0104011e01190110) (_V 17 0x61c02b803c60aa827c82c906630b2036f02c703460eb50b140cf82c0032f06de0ad404b029eb81b030e0a6013e42b202b30a32e02c18c0280))))) (_V 16 (_x0 _hn 193 0x3))) (_V 7 0x4440141023e0225012101040110)) (_C 24 (-9) (_V 8 0x4440141023e02240223012101040110) (_V 5 0x2440127024201250135)))))) (_C 24 (-9) (_V 11 0x1e582bd03200af190df210804fc04b432002ac6423641b64336417) (_V 20 0xc020a8108d82bb32080ae00b342aa2cca0b08b0902c104860b004768288132f02722f0eb84cb695bc2ac16650ad44b9c29e10f60a70399829915190a5c54642940c020a4c0dd02b1))) (_C 24 (-8) (_C 9 31 (_C 24 (-9) (_V 18 _ho) (_V 18 0x7b20a8032002bc02840aa824a02c30d180b082a2028803e50a1c08bc0793a83ae022d116a0ab012502b502a80a103a70299095c0a080f3428d04140a2c4b88280)) (_V 18 0x120043b10380237054204410e400a3e0809040801070223010402170214060205100431)) (_V 21 0x6010a801e682bb30500ae00a102aa09280b041ee42c00bd20af83b0028806010a1c08bc05e2a83ae022d116a0ab012502b5f7040b3a0a641e6829803cd0a50078428205e90a400e182b1))) (_C 10 15 (_V 19 0x155c2a0055c0aec49402b801080adc36d02c0013f031e0a242d4828805570a1c04bc0400003ae02d20a102000299024a0a5c0ab829403470a081b6829003520ac42544281) (_C 1 0 (_C 24 (-9) (_C 7 0 (_V 21 0xc3820af415982bb02d80ae0044c2aa0c020b0c57982c201df0b040b502be032f032d7be00ab03c782a40af30a8c1e3c2a104970a6c0f7c2b302b30a5c0acc294015f0a0805a8290b80b) (_V 18 0x320203c083b063713430c420a3e020806230d0404160215011403130302051002310701)) (_C 2 0 (_V 18 0x1acc2a05b900af033702bb05280adc7d502c30f960b0414fc2da02be45070e560ac014bc192829b0b720a5819b829305b40a4007d028c064a0a2c0e74280) (_V 19 0xacc2a016080aec6e402b802d80aa827982c310000b0807382c10b7c0b0014fe682014bc20002b503720a5c159829402b30a4c0bac29205be0aca68c41e74280))) (_C 24 (-9) (_V 18 (_x0 _ho 208 0x10001)) (_V 20 _hp))))) (_C 25 8 (_J 15 (_V 21 0x170420ef44b002bc05660aec06802b70c020a3c0bc02bf0c4a0af80cbc0cb749002ac01780a9805e02a4074a0a6c1a482b302290a0c159829502b30a500cf828206250acae02c25b8280) (_C 7 0 (_V 19 _hq) (_V 19 (_x0 _h7 60 0x18942a012100af07d1c0191a68003c5f3c07607fc0000139408547810d242131a49427a07a2045100b01c080130b8e00841e4002600a900600000001)))) (_V 21 0x15ba883bd0c020a8204802bc42360aec4e602b74b9c0afc4cbc4cb40d73003ac25ce0a944b9c2a11bd40a105dc829b1ae60acc05302962a320a5454642940c020a4c121828203740ac43334280))) (_V 8 0x403d023a0108202b0104011e01190110)))) (_J 32 (_V 11 0x120063b023a0208402e010402190102031101100101) (_V 20 0x42b0a807f802bb09cc0ae830402b801080adc20c8288012fbdb50ab804b422d42ac01a60a1016a0299024a0a5c086c2820ff00a441398290042b0a34092828c028a0ac41a54281))) (_C 19 0 (_J 32 (_V 18 0x4c42a03437bc08012f19b50ab804b422d42acd4246a218c048819c81801760a540b6828201540a39d430d0c40d3c280) (_C 13 1 (_V 20 0xdcc02bc02b60a8057a82b9064a0aa81050288052f9a890ab814b4ae242ac0b720a9016e42a103780a6410a82830ace0a60159c29402b60a4c072828202d80a4a70c40eac280) (_J 15 (_V 18 0xeb50a3c7a002bc01ce420eec31282ba03180adc0cbc0cb40405003acc70408c20a6c20282b301780a581598295033e0a0818942b202b30a32e02c25b8280) (_C 7 2 (_V 19 (_x0 _hq 329 0x5e090651cf457d7b964808007a9001a12c803c00130070009)) (_V 19 (_x0 _h7 60 0x48402bc06250a807d1c01b1a68003c5f3c00907fc0000139408547810d242131a49427a07a2045100b01c080130b8e00841e4002600a900600000001)))))) (_V 19 0xd0f82bb03140ae875a82b918700ae00f182aa032f032d06de0a900dbc2a1012c0a7ae06c0bd028305660a600acc294033e0a083008292018a0acae02c17fc280))) (_C 19 0 (_J 15 (_V 3 0x10f02390111) (_J 32 (_V 18 _hr) (_C 13 0 (_V 19 _hs) (_C 10 23 (_C 13 1 (_C 2 0 (_V 20 0x9cc0af410ac2a01fe00ae404202b703c10afc30402be08320a2004bef6d42ae012d08b50ab0086c29c05a80a6409282970ff00a441398290042b0a34092828c028a0ac411e8281) (_C 0 0 (_V 16 0xa3d03201e390340103e0808c02e0304061902180f110510030d010c02310401) (_V 20 0xf0f7ec8020aa350004082bf03900afb082004bc4ed42ae012d08b50ab004402a488215819013a0a5c7843ec3404e828c6a313a01))) (_V 19 0x39c842a001dd000ee718002b702cf500ef8df60288c02fc02d0687c00eb21b50284343e0accf058297017b6a0e57ba00291e7210a37e72c28c6c160ac4202428a64ac0a06937c280)) (_C 11 2 (_C 2 0 (_V 20 (_x0 _hp 151 0x4b9c0de81c024631d72cfd031f00028f893359c68c3aeeb939189ec1129aff09db367c5803400810551805c727601701d3801e4f3e001)) (_V 21 0x56a82bd0c020a80121828f0165a20ee80dd02b70f490afd08d82be132f132d0158400eb040902a408120a841d3829b0ac20acc3b602970c820a5454642940c020a4c2b542b203740ac44c70280)) (_V 19 (_x0 _h7 60 0x48402bc06250a800c34015132c0018138803f031902290d903cc4fcd4aa509e0a4342eb079504eb00203da0011047400941ce403f0000001c0000001))))))) (_J 15 (_V 3 0x10f02390111) (_J 32 (_V 18 (_x0 _hr 85 0x98872210b402a9cab6d1b107f7a4e3134172a2b6850f6f4b9d581241543e9c0b909459)) (_V 19 0x8742a022d40ae806482b9ee37ee08022f022d01220a924485e00c064029701e20a572444087428d02810a33b8c4082aa00405c8280))))) (_J 32 (_V 17 0x6250a807a002b803180adc0ee828903880a200cbe887c2ae032d1a1f0ab01bb028404400a6405e029605660a540cf828202b30a32e02c0d24280) (_V 18 0x8a040a8008d5003b884000adc6a102880fa50a1e00be00b4116a003ac6f500a10809029e22d40acc75602970107a80e55e97c28da12c0a30f5602b12db00a05f7f0280))) (_J 15 (_V 19 0x640c28f01080adc075428801080a1c14bc062028645290ab814b4ae242ac04200a9004202a208030a7b3464900c0fa029702620a54184828204550a303d68280) (_J 32 (_V 19 0x14e30a8048d828f03180adc5cf02880f2f04980a180c1c6c3ae0f2d829b0ab00c982850c600a900c602a214240a65b00c2ee029707260a540c6028d0cff0a301bd4280) (_V 19 0xf7c2a003020a3c04202b701900a200c6c2b0052f3c890ab814b4ae242ac04200a9004202a28819240303e80a5c098829504e70a34146428c01090a2815a4280))))) (_J 41 (_J 32 (_V 18 0x1310a80d0a6f02004bc66d42ae012d08b50ab35091a884f0762067205eb8540a7828201540a39d430d0c40c4c280) (_V 19 (_x0 (_x0 (_x0 _hs 301 0xd9f33922125e5) 104 0x1280094008012d068d8027) 26 0x13))) (_J 41 (_J 15 (_V 17 0x167c28f014b0a7fc02004bee0189ad42ae012d08b50ab004202a48421f0193c03c8177a15020a0a0aa430092c280) (_J 32 (_J 40 (_V 18 (_x0 _hr 285 0x6a32176203d04736d7)) (_V 18 0xd0a01be42a00a320a3cd0a416d0288052fdb890ab814b4ae242ac04240a9008482a105800a67e00c0fa029702620a540e6028e034d0a300514280)) (_Z 41 32))) (_J 41 (_J 40 (_V 19 (_x2 _hs 301 0xd8d12800125e5 104 0x12800940000025000d8027)) (_V 17 _ht)) (_J 41 (_C 19 0 (_V 5 0x40360129202c011b0133) (_J 40 (_J 32 (_V 17 0x4c42a03428116a0ada20a4d02004bc04b75091a884f077205eb8540a7828201540a39d430d0c40c4c280) (_V 18 0x8740a800ee02a88b500ad80ee0288c307082f082d080504880a9009102a101e00a74190029707880a541ec428d0a040a300ee02b104800a041720280)) (_J 32 (_V 16 0x538c2a003180aa00414d83b61a700aa40c9829f03180a203cbc12602860f2d6c1c0bb80a5c1c9829512360a080c6028d0cff0a3059c4280) (_V 16 (_x0 _ht 212 0x4202a80000002402600205409001a3418f604026063621491e0c84c2b01))))) (_J 32 (_V 16 0x73c2a001080aa407e0288012f9f0647b50ab804b422d42ac01d40a1007e0299c8177a15020a0a08643aa430092c280) (_V 17 0xfb2001080aa540227cc004bc4ad42ae012d08b50ab007502845019c8177a159a02fb0d01050a30d42806bc280)))))))))))) 49 ⟨⟨⟨⟨⟨⟨a0,a1⟩,⟨a2,a3⟩⟩,⟨⟨a4,a5⟩,⟨a6,⟨a7,a8⟩⟩⟩⟩,⟨⟨⟨a9,a10⟩,⟨⟨le_of_eq a11,le_of_eq (a11).symm⟩,a12⟩⟩,⟨⟨a13,a14⟩,⟨((a15).imp (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩) (fun _q0=>⟨le_of_eq _q0,le_of_eq (_q0).symm⟩)),⟨⟨le_of_eq a16,le_of_eq (a16).symm⟩,a18⟩⟩⟩⟩⟩,⟨⟨⟨⟨a19,a20⟩,⟨a22,a25⟩⟩,⟨⟨a26,a27⟩,⟨a29,⟨⟨le_of_eq a30,le_of_eq (a30).symm⟩,a31⟩⟩⟩⟩,⟨⟨⟨⟨le_of_eq a32,le_of_eq (a32).symm⟩,a33⟩,⟨a34,⟨a35,a36⟩⟩⟩,⟨⟨a39,a41⟩,⟨a43,⟨⟨le_of_eq a44,le_of_eq (a44).symm⟩,a45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a47,a48⟩,⟨((a49).imp id (fun _q0=>((_q0).imp id (fun _q1=>((_q1).imp (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩) (fun _q2=>⟨le_of_eq _q2,le_of_eq (_q2).symm⟩)))))),a52⟩⟩,⟨⟨a53,((a54).imp (fun _q0=>⟨⟨le_of_eq (_q0).1,le_of_eq ((_q0).1).symm⟩,(_q0).2⟩) (fun _q0=>((_q0).imp (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩) (fun _q1=>⟨⟨le_of_eq (_q1).1,le_of_eq ((_q1).1).symm⟩,(_q1).2⟩))))⟩,⟨a55,⟨a56,a57⟩⟩⟩⟩,⟨⟨⟨a59,a60⟩,⟨a61,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uAu7 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ) :
 1946*c <= 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact costCaseA ft tw nd no ca cn ck cw cr cv mid strong pay near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help:=costCaseT ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g+3*c<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact costCaseB ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np
 . exact help kn lg vr un np
 . exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
open ucl
variable {d₁ d₂ middle:ℤ}
namespace FC76A
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_qb 25 (_qb 12 (_qb 6 (_qb 3 (_qb 1 (_qh (_qv 0)) (_qb 2 (_qh (_qv 1)) (_qh (_qa (_qa (_qk 1) (_qd 0)) (_qd 2))))) (_qb 4 (_qh (_qv 3)) (_qb 5 (_qh (_qa (_qk 1) (_qd 3))) (_qh (_qv 4))))) (_qb 9 (_qb 7 (_qh (_qv 5)) (_qb 8 (_qh (_qv 6)) (_qh (_qa (_qa (_qv 4) (_qd 3)) (_qc (-2) 7))))) (_qb 10 (_qh (_qa (_qa (_qd 4) (_qv 3)) (_qc 2 7))) (_qb 11 (_qh (_qa (_qv 8) (_qv 0))) (_qh (_qa (_qa (_qa (_qa (_qc 2 8) (_qd 9)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2))))))) (_qb 18 (_qb 15 (_qb 13 (_qh (_qa (_qa (_qa (_qa (_qd 8) (_qv 4)) (_qd 9)) (_qd 6)) (_qv 10))) (_qb 14 (_qh (_qa (_qk 1) (_qv 11))) (_qh (_qa (_qa (_qv 3) (_qv 10)) (_qc (-8) 12))))) (_qb 16 (_qh (_qa (_qa (_qa (_qk 1) (_qd 3)) (_qd 10)) (_qc 8 12))) (_qb 17 (_qh (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 3)) (_qv 11)) (_qd 10)) (_qc 8 12))) (_qh (_qv 13))))) (_qb 21 (_qb 19 (_qh (_qa (_qa (_qv 4) (_qv 0)) (_qc (-2) 13))) (_qb 20 (_qh (_qa (_qk 1) (_qd 14))) (_qh (_qa (_qv 15) (_qc (-2) 16))))) (_qb 23 (_qb 22 (_qh (_qa (_qd 15) (_qc 2 16))) (_qh (_qa (_qa (_qk 1) (_qv 15)) (_qv 13)))) (_qb 24 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 4) (_qd 3)) (_qd 9)) (_qc 2 17)) (_qd 11)) (_qv 6)) (_qv 5)) (_qd 10)) (_qc 4 13)) (_qd 14))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 4) (_qd 3)) (_qd 9)) (_qv 17)) (_qv 6)) (_qv 5)) (_qd 15)) (_qc 4 13)) (_qd 14))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qv 4) (_qv 3)) (_qv 9)) (_qd 17)) (_qd 6)) (_qd 5)) (_qv 15)) (_qc (-4) 13)) (_qv 14))) (_qg (_qa (_qa (_qa (_qv 17) (_qd 11)) (_qd 10)) (_qv 15)))))))))) (_qb 37 (_qb 31 (_qb 28 (_qb 26 (_qh (_qv 17)) (_qb 27 (_qh (_qd 17)) (_qh (_qa (_qa (_qv 4) (_qd 9)) (_qv 0))))) (_qb 29 (_ql (_qo (_qg (_qv 9)) (_qg (_qa (_qv 8) (_qv 9))))) (_qb 30 (_ql (_qo (_qg (_qd 2)) (_qp (_qg (_qa (_qn (_qk 2)) (_qv 4))) (_qg (_qd 9))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qv 8) (_qd 4)) (_qv 9)) (_qv 11))) (_qg (_qa (_qa (_qa (_qd 8) (_qv 4)) (_qd 9)) (_qv 11)))))))) (_qb 34 (_qb 32 (_ql (_qo (_qg (_qd 9)) (_qo (_qg (_qa (_qn (_qk 1)) (_qv 0))) (_qg (_qa (_qn (_qk 2)) (_qv 5)))))) (_qb 33 (_ql (_qo (_qg (_qd 3)) (_qg (_qa (_qd 0) (_qd 2))))) (_qh (_qv 18)))) (_qb 35 (_qh (_qa (_qa (_qv 8) (_qv 9)) (_qv 0))) (_qb 36 (_qh (_qa (_qa (_qa (_qc 2 3) (_qv 11)) (_qv 10)) (_qc (-8) 12))) (_qh (_qa (_qv 4) (_qc (-3) 19))))))) (_qb 43 (_qb 40 (_qb 38 (_qh (_qa (_qv 5) (_qc (-4) 19))) (_qb 39 (_qh (_qa (_qa (_qv 8) (_qv 0)) (_qc (-2) 19))) (_qh (_qa (_qa (_qa (_qa (_qa (_qc 2 8) (_qd 9)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2)) (_qc (-3) 19))))) (_qb 41 (_qh (_qa (_qv 4) (_qd 3))) (_qb 42 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-7) 8)) (_qc (-14) 4)) (_qc 7 3)) (_qc 16 9)) (_qc 6 17)) (_qc (-32) 0)) (_qc (-22) 1)) (_qc 32 2)) (_qc (-7) 11)) (_qc (-196) 18)) (_qc (-13) 6)) (_qc (-13) 5)) (_qc (-5) 15)) (_qc (-52) 13)) (_qc 13 14)) (_qc 18 19))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) (_qd 15))) (_qg (_qv 15))))))) (_qb 46 (_qb 44 (_ql (_qo (_qg (_qa (_qn (_qk 1)) (_qd 16))) (_qg (_qv 16)))) (_qb 45 (_ql (_qo (_qg (_qd 3)) (_qg (_qa (_qn (_qk 1)) (_qv 3))))) (_ql (_qo (_qg (_qd 4)) (_qg (_qa (_qn (_qk 1)) (_qv 4))))))) (_qb 48 (_qb 47 (_ql (_qo (_qg (_qd 5)) (_qg (_qa (_qn (_qk 1)) (_qv 5))))) (_ql (_qo (_qg (_qd 14)) (_qg (_qa (_qn (_qk 1)) (_qv 14)))))) (_qb 49 (_ql (_qo (_qg (_qa (_qn (_qk 1)) (_qd 8))) (_qg (_qv 8)))) (_ql (_qo (_qg (_qd 7)) (_qg (_qa (_qn (_qk 1)) (_qv 7)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x242e1c620c5880052060385e20163046143e204e103680033c2c243b3c540c080c462c1a2044145c105a0044484234223c2a103c2c3c0c2e4c4a4056342c0c06142e800b800a28188002140c3826203c4c4e243680093c30800880078006103a8004443480010000180e8000 0x805cc490908710d602bbc290000080f4c07a819000000001c13b423000000002625c8430000000044028403000000000c07a819000000000603942f000000000402840300000000202bbc29000000002421c43500000000041d8403
  (pC 22374 11 0xcaa3e1b21165ec95738a8574e0b7b95a18d226804434b5472d380cbc4ba2268a0e107e8364a226048094b62cb2f92892888058383caa0ceed1e82b54e16008c42635e5067370d15028a640cf86d0c8a24a2023ec888648470915802b834fae93228b1a31385c48911344621292520d1e82b4068c4a10e745416a5cb6252465cbf80281a53a1a7c949250d814b9e1514b62465abf0012ed0d38544a1446212023a3c014002bb034f15f1381c010404943604e44621252b0199a3b9978dbd72d5874b80494c426be1d2112f8697d2d12cbc34e16b32c32f2ed1a82a92ccc9c06879a226262d45010a70ae9072cbe6113150e3961a587402c84ea46d299c9cf780600d18975253109af8746775a1c0471136bb34f8b1e326d6748f0e905e07fe04a871a56d9193c97c83965f30898a871cb0d2c388997498e28085385215d114c280c22cf2135f0ea5fe259231f8023834e16b5474f9832caaed1a82a82ccc9c0867fa2226262d45010a70ae99655768c2b4416664e0433fd1113131655008538574c173c)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 have sz:uhd i v r w g=0:=by simp [uhd,g0]
 have mthree:=mid.three g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= e := by clear * - en;omega
 have f4 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f5 : 0 <= r := by clear * - rn;omega
 have f6 : 0 <= a := by clear * - an;omega
 have f7 : 0 <= z := by clear * - zn;omega
 have f8 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 <= k+i := by clear * - ki;omega
 have f11 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f12 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f13 : 0 <= (1)+D := by clear * - lo;omega
 have f14 : 0 <= e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f15 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f16 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f17 : 0 <= xx := by clear * - xn;omega
 have f18 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f19 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f20 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f21 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f22 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f23 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f24 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f25 : 0 <= g := by clear * - g0;omega
 have f26 : 0 <= (-g) := by clear * - g0;omega
 have f27 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f28 : (0 <= w \/ 0 <= k+w) := by clear * - zero;omega
 have f29 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f30 : (0 <= k+(-r)+w+D \/ 0 <= (-k)+r+(-w)+D) := by clear * - zl;omega
 have f31 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f32 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f33 : 0 <= d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f34 : 0 <= k+w+i := by clear * - zero ki ii;omega
 have f35 : 0 <= (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f36 : 0 <= r+(-3)*c := by clear * - cr;omega
 have f37 : 0 <= a+(-4)*c := by clear * - ca;omega
 have f38 : 0 <= k+i+(-2)*c := by clear * - ck;omega
 have f39 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f40 : 0 <= r+(-e) := by clear * - er en eu rn;omega
 have f41 : 0 <= (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f42 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f43 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f44 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f45 : (0 <= (-r) \/ 0 <= (-1)+r) := by clear * - ii;omega
 have f46 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ii;omega
 have f47 : (0 <= (-y0) \/ 0 <= (-1)+y0) := by clear * - ii;omega
 have f48 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f49 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf e) (.leaf r)))) (.branch 7 (.branch 6 (.leaf a) (.leaf z)) (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf D)) (.branch 13 (.leaf ((e+u)/8)) (.branch 14 (.leaf xx) (.leaf y0)))) (.branch 17 (.branch 16 (.leaf χ) (.leaf (χ/2))) (.branch 18 (.leaf g) (.branch 19 (.leaf d₁) (.leaf c)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
end FC76A
namespace FC76B
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_qb 14 (_qb 7 (_qb 3 (_qb 1 (_qh (_qv 0)) (_qb 2 (_qh (_qv 1)) (_qh (_qv 2)))) (_qb 5 (_qb 4 (_qh (_qa (_qa (_qk 1) (_qd 0)) (_qd 2))) (_qh (_qv 3))) (_qb 6 (_qh (_qa (_qk 1) (_qd 3))) (_qh (_qv 4))))) (_qb 10 (_qb 8 (_qh (_qv 5)) (_qb 9 (_qh (_qa (_qa (_qa (_qa (_qc 2 6) (_qd 7)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2))) (_qh (_qa (_qd 8) (_qc 32 9))))) (_qb 12 (_qb 11 (_qh (_qa (_qa (_qa (_qa (_qv 6) (_qd 10)) (_qv 7)) (_qv 5)) (_qd 11))) (_qh (_qa (_qa (_qa (_qa (_qd 6) (_qv 10)) (_qd 7)) (_qd 5)) (_qv 11)))) (_qb 13 (_qh (_qa (_qk 1) (_qv 12))) (_qh (_qv 13)))))) (_qb 21 (_qb 17 (_qb 15 (_qh (_qa (_qk 1) (_qd 14))) (_qb 16 (_qh (_qa (_qa (_qk 1) (_qv 15)) (_qv 13))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 10) (_qd 3)) (_qd 7)) (_qc 2 8)) (_qd 12)) (_qv 5)) (_qv 4)) (_qd 11)) (_qc 4 13)) (_qd 14))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 10) (_qd 3)) (_qd 7)) (_qv 8)) (_qv 5)) (_qv 4)) (_qd 15)) (_qc 4 13)) (_qd 14))))))) (_qb 19 (_qb 18 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qv 10) (_qv 3)) (_qv 7)) (_qc (-2) 8)) (_qv 12)) (_qd 5)) (_qd 4)) (_qv 11)) (_qc (-4) 13)) (_qv 14))) (_qg (_qa (_qa (_qa (_qd 8) (_qv 12)) (_qv 11)) (_qd 15))))) (_qh (_qa (_qn (_qk 32)) (_qv 8)))) (_qb 20 (_qh (_qd 5)) (_qh (_qa (_qv 3) (_qd 2)))))) (_qb 25 (_qb 23 (_qb 22 (_qh (_qa (_qv 10) (_qd 8))) (_qh (_qa (_qa (_qv 10) (_qd 7)) (_qv 0)))) (_qb 24 (_ql (_qo (_qg (_qa (_qa (_qa (_qv 10) (_qc (-2) 8)) (_qv 0)) (_qc (-3) 16))) (_qg (_qa (_qa (_qa (_qv 10) (_qv 7)) (_qc (-2) 8)) (_qd 4))))) (_qh (_qa (_qa (_qk 1) (_qv 17)) (_qd 9))))) (_qb 27 (_qb 26 (_qh (_qv 16)) (_qh (_qa (_qv 4) (_qc (-4) 16)))) (_qb 28 (_qh (_qa (_qa (_qa (_qa (_qa (_qc 2 6) (_qd 7)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2)) (_qc (-3) 16))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-7) 6)) (_qc (-14) 10)) (_qc 7 3)) (_qc 16 7)) (_qc 6 8)) (_qc (-32) 0)) (_qc (-22) 1)) (_qc 32 2)) (_qc (-7) 12)) (_qc (-196) 17)) (_qc (-13) 5)) (_qc (-13) 4)) (_qc (-5) 15)) (_qc (-52) 13)) (_qc 13 14)) (_qc 18 16))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 20821 4 0x449298e1ce6bd55000f62cc431d09086971328218679d3a4a2494c70e735eb8aaa001ec598863a1210d19410c33ce9d260449298e1ce6bd55000f62cc431d09086971328218679d3a4b5ac6224431ee210420019053ad6323a094c710dbdf179f3c03f76260865ce6bd12001573d8a72187010d298e18c084c883cf9e01fd3130cb9cd6b1889000ab8861099053ad6430e094c70f7c73ce33b260ba2)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g+3*c<=r+i \/ a+2*g<=w+r) :
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= e := by clear * - en;omega
 have f5 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f6 : 0 <= a := by clear * - an;omega
 have f7 : 0 <= z := by clear * - zn;omega
 have f8 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f9 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f10 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f11 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f12 : 0 <= (1)+D := by clear * - lo;omega
 have f13 : 0 <= xx := by clear * - xn;omega
 have f14 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f15 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f16 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f17 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f18 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f19 : 0 <= (-z) := by clear * - zz;omega
 have f20 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f21 : 0 <= r+(-g) := by clear * - gr;omega
 have f22 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f23 : (0 <= r+(-2)*g+i+(-3)*c \/ 0 <= r+w+(-2)*g+(-a)) := by clear * - away;omega
 have f24 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f25 : 0 <= c := by clear * - cn;omega
 have f26 : 0 <= a+(-4)*c := by clear * - ca;omega
 have f27 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f28 : 0 <= (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.leaf D))) (.branch 15 (.branch 14 (.leaf xx) (.leaf y0)) (.branch 16 (.leaf χ) (.branch 17 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩
end FC76B
namespace FC76L
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_qb 37 (_qb 18 (_qb 9 (_qb 4 (_qb 2 (_qb 1 (_qh (_qv 0)) (_qh (_qv 1))) (_qb 3 (_qh (_qv 2)) (_qh (_qa (_qa (_qk 1) (_qd 0)) (_qd 2))))) (_qb 6 (_qb 5 (_qh (_qv 3)) (_qh (_qa (_qk 1) (_qd 3)))) (_qb 7 (_qh (_qv 4)) (_qb 8 (_qh (_qv 5)) (_qh (_qa (_qa (_qv 6) (_qd 3)) (_qc (-2) 7))))))) (_qb 13 (_qb 11 (_qb 10 (_qh (_qa (_qa (_qd 6) (_qv 3)) (_qc 2 7))) (_qh (_qa (_qa (_qa (_qa (_qc 2 8) (_qd 9)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2)))) (_qb 12 (_qh (_qa (_qd 10) (_qc 32 11))) (_qh (_qa (_qv 5) (_qc (-32) 12))))) (_qb 15 (_qb 14 (_qh (_qa (_qd 5) (_qc 32 12))) (_qh (_qa (_qa (_qa (_qk 1) (_qd 11)) (_qv 12)) (_qc 2 13)))) (_qb 16 (_qh (_qa (_qa (_qa (_qa (_qv 8) (_qd 6)) (_qv 9)) (_qv 5)) (_qd 14))) (_qb 17 (_qh (_qa (_qa (_qa (_qa (_qd 8) (_qv 6)) (_qd 9)) (_qd 5)) (_qv 14))) (_qh (_qa (_qk 1) (_qv 15)))))))) (_qb 27 (_qb 22 (_qb 20 (_qb 19 (_qh (_qa (_qa (_qv 3) (_qv 14)) (_qc (-8) 16))) (_qh (_qa (_qa (_qa (_qk 1) (_qd 3)) (_qd 14)) (_qc 8 16)))) (_qb 21 (_qh (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 3)) (_qv 15)) (_qd 14)) (_qc 8 16))) (_qh (_qa (_qa (_qv 17) (_qc (-2) 12)) (_qc (-2) 13))))) (_qb 24 (_qb 23 (_qh (_qv 18)) (_qh (_qv 19))) (_qb 25 (_qh (_qa (_qk 1) (_qd 19))) (_qb 26 (_qh (_qa (_qv 20) (_qc (-2) 21))) (_qh (_qa (_qd 20) (_qc 2 21))))))) (_qb 32 (_qb 29 (_qb 28 (_qh (_qa (_qa (_qk 1) (_qv 20)) (_qv 18))) (_qh (_qa (_qv 18) (_qc (-2) 22)))) (_qb 30 (_qh (_qa (_qa (_qk 1) (_qd 18)) (_qc 2 22))) (_qb 31 (_ql (_qo (_qg (_qd 18)) (_qo (_qg (_qa (_qd 10) (_qv 18))) (_qo (_qg (_qa (_qd 18) (_qc 2 22))) (_qg (_qa (_qa (_qn (_qk 1)) (_qd 20)) (_qd 18))))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 6) (_qd 3)) (_qd 9)) (_qc 2 10)) (_qd 15)) (_qv 5)) (_qv 4)) (_qd 14)) (_qc 4 18)) (_qd 19))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 6) (_qd 3)) (_qd 9)) (_qv 10)) (_qv 5)) (_qv 4)) (_qd 20)) (_qc 4 18)) (_qd 19)))))))) (_qb 34 (_qb 33 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qv 6) (_qv 3)) (_qv 9)) (_qd 10)) (_qd 5)) (_qd 4)) (_qv 20)) (_qc (-4) 18)) (_qv 19))) (_qg (_qa (_qa (_qa (_qv 10) (_qd 15)) (_qd 14)) (_qv 20))))) (_qh (_qa (_qn (_qk 32)) (_qv 10)))) (_qb 35 (_qh (_qd 5)) (_qb 36 (_qh (_qa (_qv 3) (_qd 0))) (_qh (_qa (_qv 3) (_qd 2))))))))) (_qb 56 (_qb 46 (_qb 41 (_qb 39 (_qb 38 (_qh (_qa (_qa (_qa (_qd 6) (_qd 9)) (_qc 2 10)) (_qv 4))) (_qh (_qa (_qa (_qa (_qv 6) (_qv 9)) (_qc (-2) 10)) (_qd 4)))) (_qb 40 (_qh (_qa (_qa (_qa (_qa (_qa (_qk 2) (_qc 4 6)) (_qc (-2) 3)) (_qc (-5) 9)) (_qc 4 10)) (_qc 5 0))) (_ql (_qo (_qg (_qa (_qv 6) (_qd 10))) (_qg (_qa (_qa (_qa (_qc 2 6) (_qd 9)) (_qv 0)) (_qc (-4) 2))))))) (_qb 43 (_qb 42 (_ql (_qo (_qg (_qa (_qv 6) (_qd 10))) (_qo (_qg (_qd 2)) (_qp (_qg (_qa (_qn (_qk 1)) (_qv 4))) (_qg (_qa (_qk 1) (_qd 4))))))) (_qh (_qa (_qa (_qk 1) (_qv 17)) (_qd 11)))) (_qb 44 (_qh (_qa (_qa (_qa (_qc 2 3) (_qv 15)) (_qv 14)) (_qc (-8) 16))) (_qb 45 (_qh (_qa (_qv 4) (_qc (-4) 23))) (_qh (_qa (_qa (_qa (_qa (_qa (_qc 2 8) (_qd 9)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2)) (_qc (-3) 23))))))) (_qb 51 (_qb 48 (_qb 47 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-7) 8)) (_qc (-14) 6)) (_qc 7 3)) (_qc 16 9)) (_qc 6 10)) (_qc (-32) 0)) (_qc (-22) 1)) (_qc 32 2)) (_qc (-7) 15)) (_qc (-196) 17)) (_qc (-13) 5)) (_qc (-13) 4)) (_qc (-5) 20)) (_qc (-52) 18)) (_qc 13 19)) (_qc 18 23))) (_ql (_qo (_qg (_qa (_qk 3) (_qd 16))) (_qg (_qa (_qn (_qk 4)) (_qv 16)))))) (_qb 49 (_ql (_qo (_qg (_qa (_qn (_qk 4)) (_qd 21))) (_qg (_qa (_qk 3) (_qv 21))))) (_qb 50 (_ql (_qo (_qg (_qa (_qk 3) (_qd 22))) (_qg (_qa (_qn (_qk 4)) (_qv 22))))) (_ql (_qo (_qg (_qd 4)) (_qg (_qa (_qn (_qk 1)) (_qv 4)))))))) (_qb 53 (_qb 52 (_ql (_qo (_qg (_qa (_qk 41) (_qd 9))) (_qg (_qa (_qn (_qk 42)) (_qv 9))))) (_ql (_qo (_qg (_qa (_qk 4) (_qd 16))) (_qg (_qa (_qn (_qk 5)) (_qv 16)))))) (_qb 54 (_ql (_qo (_qg (_qa (_qk 35) (_qd 10))) (_qg (_qa (_qn (_qk 36)) (_qv 10))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk 45) (_qd 9))) (_qg (_qa (_qn (_qk 46)) (_qv 9))))) (_ql (_qo (_qg (_qa (_qk 21) (_qd 8))) (_qg (_qa (_qn (_qk 22)) (_qv 8)))))))))) (_qb 65 (_qb 60 (_qb 58 (_qb 57 (_ql (_qo (_qg (_qd 17)) (_qg (_qa (_qn (_qk 1)) (_qv 17))))) (_ql (_qo (_qg (_qa (_qk 34) (_qd 10))) (_qg (_qa (_qn (_qk 35)) (_qv 10)))))) (_qb 59 (_ql (_qo (_qg (_qa (_qk 14) (_qd 7))) (_qg (_qa (_qn (_qk 15)) (_qv 7))))) (_ql (_qo (_qg (_qa (_qk 1) (_qd 11))) (_qg (_qa (_qn (_qk 2)) (_qv 11))))))) (_qb 62 (_qb 61 (_ql (_qo (_qg (_qd 13)) (_qg (_qa (_qn (_qk 1)) (_qv 13))))) (_ql (_qo (_qg (_qa (_qk 31) (_qd 7))) (_qg (_qa (_qn (_qk 32)) (_qv 7)))))) (_qb 63 (_ql (_qo (_qg (_qa (_qk 9) (_qd 22))) (_qg (_qa (_qn (_qk 10)) (_qv 22))))) (_qb 64 (_ql (_qo (_qg (_qa (_qk 62) (_qd 8))) (_qg (_qa (_qn (_qk 63)) (_qv 8))))) (_ql (_qo (_qg (_qa (_qk 127) (_qd 9))) (_qg (_qa (_qn (_qk 128)) (_qv 9))))))))) (_qb 70 (_qb 67 (_qb 66 (_ql (_qo (_qg (_qa (_qk 15) (_qd 16))) (_qg (_qa (_qn (_qk 16)) (_qv 16))))) (_ql (_qo (_qg (_qa (_qn (_qk 11)) (_qd 21))) (_qg (_qa (_qk 10) (_qv 21)))))) (_qb 68 (_ql (_qo (_qg (_qa (_qk 6) (_qd 18))) (_qg (_qa (_qn (_qk 7)) (_qv 18))))) (_qb 69 (_ql (_qo (_qg (_qa (_qk 42) (_qd 14))) (_qg (_qa (_qn (_qk 43)) (_qv 14))))) (_ql (_qo (_qg (_qa (_qk 21) (_qd 6))) (_qg (_qa (_qn (_qk 22)) (_qv 6)))))))) (_qb 72 (_qb 71 (_ql (_qo (_qg (_qa (_qk 5) (_qd 16))) (_qg (_qa (_qn (_qk 6)) (_qv 16))))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) (_qd 20))) (_qg (_qv 20))))) (_qb 73 (_ql (_qo (_qg (_qa (_qn (_qk 1)) (_qd 21))) (_qg (_qv 21)))) (_qb 74 (_ql (_qo (_qg (_qa (_qk 10) (_qd 7))) (_qg (_qa (_qn (_qk 11)) (_qv 7))))) (_ql (_qo (_qg (_qa (_qk 42) (_qd 9))) (_qg (_qa (_qn (_qk 43)) (_qv 9))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x284a2450508e54900c10406808141058483e5484104c4c2e408200463c562480207e24142c761c740c12103e184c286a2872246c202038200000105224661812085008482c5400143c2808520c26185238248005244c1c7a301a442a1444181080008007000654604836405e801880173888587c3478801680154470185008040c4680145034188a8013284c8012801150403856143e8010800f0c48800e3826800d4c3e8001483c8003201e800c800b1064800a80090c0824941c9280088002104a2014100c4886800604025c5a206e80045c58140e3c22408c58620c0a2842 0xc25940f0a8c340ce618c83900000000241dd037000000000a078c3f000017166238bc23000000000402840300000b05e22abc23000000000c26940f0000020140009851000000000806a84d000000002618c8370000020142018001000000000a07982100001410560bc45500000000000088070000111c562aa817000000000806dc59000000002238bc23000000000201a05b00000000162aa81700001618e618c839000000002a30d033000000000201800100000000160bc455000000002618c839
  (pS 31 (pC 20833 1 0x92dd003de6984231139951be6ad79dde01fb189) (pS 47 (pC 4449 1 0x56834c222735282159ec9958f3bb9023b1f01f958d) (pS 48 (pC 20839 12 0xb1a940b74f784a9abb22ecd5af3bb9a3f6b120b3259d19f7aa2d2cb4e46ace7776c920a59baa2a8b4b2da35273bbb6498495c5cdc9d9512ad933225193637fac94d34629bb09189ad26c4504836d24f84a9a72c3522dd4047bb900aec6260816664483d111c16951ccae6e4a3e407914dd85807c12ce8807ad504fff59337aa21b396777c07ea7307f0d0599915169d150b6732b9b9281ee8f4e2cfe4a28f67a39c2a6c6b25737250c29dde6724bf3e3d4a8d6c3be2906615e1146b517c6311c150a6f3f2028b7b1e78167b72f9aed5aa29a31a85b3979a71453ccb9ffcd8f35d11410aa194914de6c979e059edcbe6a812c5d6f4555e1210615c0744b194961246e6caaaf9ed423c39c5ce6bfa362ea8a2aaf08e830ae1a12c65258491b9b2aabe7b508f0e71739afe8c4fa8863178570514d458d79b1bb04fde07f779013e4d89f50ec62f0ae0218670a3a44b85500ec331d34be06d5f4e9f0ae55ba6119493979a7136247dbe4f4e91e7fb04763d1b1754515578474185706c6a646240) (pS 67 (pC 4433 1 0xb4a3c0314ab113bf85) (pS 32 (pS 40 (pC 4449 1 0xb40cb0a61ea8cd925554f3c0b9fc9) (pS 55 (pC 20855 11 0x836f8c8b6663e2e6153635695d859d804b6f8bee0947f93857cba87176458930b74240381b53ce18aa0fc29a74013ca01c092679e944d858c922dc087b0a4c087b0a7840188c770a7862143c29e31381a744312c2f29160a75c0f4737169355558cd763323892509913b025d0ca7520ec896df174576034d89836f8c9c67d410128e90f6b72bb0a719d6219c290e375bd1502c247694db51061425c44309c2c9483201700132e4e0026c22214332bb0a0ae0016c222134d64a7a405995d8534d003de6a9423e5938858f35ddcca625a148943520870f864baa809972656e577798feb3b354999c23a30b7021ec293021ec29e1006231dc29e18850f0a78c469d10c4b0a681b57d41038eb55415d1815858c8a88) (pC 18295 10 0x296dca8b4d84557d52735de45e2529f63854342694db5d32c94837fb4786e61c25c44309c2c91906af8a84e083729ff98e52e94f4d20035d9ac962425c44309c2c92912851b3c261ca5e3365096f3c0bab343e6a901c4775606d5f4e4f858a89306c00496f4941d925f3977b5c4b606b313183ac70a86d28974c8dd296d051dc15d8589308a0ec86c07695221858c64702dc087b0a4c087b0a7840188c770a7862143c29e31026c700d4c816e86a99072906ff690caec282b801ac222132c94f480b32bb0aa400de1f309426a612caa948cd1f95d855271a1cbf2032b7928267d90f6b1772bd9aecd62b1a0ae374a4a086c094fb21ed0168cd76154801bc3e612859466ca1332bb0aa5185b810f6149810f614f0803118ee14f0c4287853c6294))) (pC 4449 1 0x54a04b27bc254d92e9766ac79ddcd1fc389))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= e := by clear * - en;omega
 have f5 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f6 : 0 <= a := by clear * - an;omega
 have f7 : 0 <= z := by clear * - zn;omega
 have f8 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f11 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f12 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f13 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f14 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f15 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f16 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f17 : 0 <= (1)+D := by clear * - lo;omega
 have f18 : 0 <= e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f19 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f21 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 <= xx := by clear * - xn;omega
 have f23 : 0 <= y0 := by clear * - yn;omega
 have f24 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f25 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f28 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f29 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f30 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (-xx)+(2)*(xx/2) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f31 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f32 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f33 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f38 : 0 <= r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f39 : 0 <= (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f40 : (0 <= r+(-g) \/ 0 <= (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f41 : (0 <= r+(-g) \/ (0 <= (-v) \/ (0 <= (-1)+a /\ 0 <= (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f42 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f43 : 0 <= (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f44 : 0 <= a+(-4)*c := by clear * - ca;omega
 have f45 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f46 : 0 <= (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f47 : (0 <= (3)+(-((e+u)/8)) \/ 0 <= (-4)+((e+u)/8)) := by clear * - ii;omega
 have f48 : (0 <= (-4)+(-(χ/2)) \/ 0 <= (3)+(χ/2)) := by clear * - ii;omega
 have f49 : (0 <= (3)+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f50 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ii;omega
 have f51 : (0 <= (41)+(-w) \/ 0 <= (-42)+w) := by clear * - ii;omega
 have f52 : (0 <= (4)+(-((e+u)/8)) \/ 0 <= (-5)+((e+u)/8)) := by clear * - ii;omega
 have f53 : (0 <= (35)+(-g) \/ 0 <= (-36)+g) := by clear * - ii;omega
 have f54 : (0 <= (45)+(-w) \/ 0 <= (-46)+w) := by clear * - ii;omega
 have f55 : (0 <= (21)+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f56 : (0 <= (-d₁) \/ 0 <= (-1)+d₁) := by clear * - ii;omega
 have f57 : (0 <= (34)+(-g) \/ 0 <= (-35)+g) := by clear * - ii;omega
 have f58 : (0 <= (14)+(-((r-e)/2)) \/ 0 <= (-15)+((r-e)/2)) := by clear * - ii;omega
 have f59 : (0 <= (1)+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f60 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f61 : (0 <= (31)+(-((r-e)/2)) \/ 0 <= (-32)+((r-e)/2)) := by clear * - ii;omega
 have f62 : (0 <= (9)+(-(xx/2)) \/ 0 <= (-10)+(xx/2)) := by clear * - ii;omega
 have f63 : (0 <= (62)+(-k) \/ 0 <= (-63)+k) := by clear * - ii;omega
 have f64 : (0 <= (127)+(-w) \/ 0 <= (-128)+w) := by clear * - ii;omega
 have f65 : (0 <= (15)+(-((e+u)/8)) \/ 0 <= (-16)+((e+u)/8)) := by clear * - ii;omega
 have f66 : (0 <= (-11)+(-(χ/2)) \/ 0 <= (10)+(χ/2)) := by clear * - ii;omega
 have f67 : (0 <= (6)+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f68 : (0 <= (42)+(-u) \/ 0 <= (-43)+u) := by clear * - ii;omega
 have f69 : (0 <= (21)+(-r) \/ 0 <= (-22)+r) := by clear * - ii;omega
 have f70 : (0 <= (5)+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f71 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f72 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f73 : (0 <= (10)+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f74 : (0 <= (42)+(-w) \/ 0 <= (-43)+w) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf D) (.branch 17 (.leaf ((e+u)/8)) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 22 (.leaf (χ/2)) (.branch 23 (.leaf (xx/2)) (.leaf c)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩,⟨⟨f51,f52⟩,⟨f53,⟨f54,f55⟩⟩⟩⟩⟩,⟨⟨⟨⟨f56,f57⟩,⟨f58,f59⟩⟩,⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩⟩,⟨⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩,⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩⟩⟩⟩⟩
end FC76L
namespace FC76T
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_qb 13 (_qb 6 (_qb 3 (_qb 1 (_qh (_qv 0)) (_qb 2 (_qh (_qv 1)) (_qh (_qv 2)))) (_qb 4 (_qh (_qv 3)) (_qb 5 (_qh (_qa (_qk 1) (_qd 3))) (_qh (_qv 4))))) (_qb 9 (_qb 7 (_qh (_qv 5)) (_qb 8 (_qh (_qa (_qa (_qa (_qa (_qc 2 6) (_qd 7)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2))) (_qh (_qa (_qd 8) (_qc 32 9))))) (_qb 11 (_qb 10 (_qh (_qa (_qa (_qa (_qa (_qd 6) (_qv 10)) (_qd 7)) (_qd 5)) (_qv 11))) (_qh (_qv 12))) (_qb 12 (_qh (_qa (_qk 1) (_qd 13))) (_qh (_qa (_qa (_qk 1) (_qv 14)) (_qv 12))))))) (_qb 20 (_qb 16 (_qb 14 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 10) (_qd 3)) (_qd 7)) (_qc 2 8)) (_qd 15)) (_qv 5)) (_qv 4)) (_qd 11)) (_qc 4 12)) (_qd 13))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qd 10) (_qd 3)) (_qd 7)) (_qv 8)) (_qv 5)) (_qv 4)) (_qd 14)) (_qc 4 12)) (_qd 13))))) (_qb 15 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qv 10) (_qv 3)) (_qv 7)) (_qc (-2) 8)) (_qv 15)) (_qd 5)) (_qd 4)) (_qv 11)) (_qc (-4) 12)) (_qv 13))) (_qg (_qa (_qa (_qa (_qd 8) (_qv 15)) (_qv 11)) (_qd 14))))) (_qh (_qa (_qn (_qk 32)) (_qv 8))))) (_qb 18 (_qb 17 (_qh (_qa (_qv 3) (_qd 2))) (_qh (_qv 11))) (_qb 19 (_qh (_qd 11)) (_qh (_qa (_qa (_qk 1) (_qv 15)) (_qd 16)))))) (_qb 23 (_qb 21 (_qh (_qa (_qa (_qa (_qv 10) (_qd 8)) (_qv 0)) (_qv 15))) (_qb 22 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qv 10) (_qv 7)) (_qc (-2) 8)) (_qd 4)) (_qv 16))) (_qg (_qa (_qa (_qa (_qa (_qv 10) (_qc (-2) 8)) (_qv 0)) (_qc 2 16)) (_qc (-3) 17))))) (_qh (_qa (_qa (_qk 1) (_qv 18)) (_qd 9))))) (_qb 25 (_qb 24 (_qh (_qa (_qv 4) (_qc (-4) 17))) (_qh (_qa (_qa (_qa (_qa (_qa (_qc 2 6) (_qd 7)) (_qc 3 0)) (_qd 1)) (_qc (-4) 2)) (_qc (-3) 17)))) (_qb 26 (_qh (_qv 15)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-7) 6)) (_qc (-14) 10)) (_qc 7 3)) (_qc 16 7)) (_qc 6 8)) (_qc (-32) 0)) (_qc (-22) 1)) (_qc 32 2)) (_qc (-7) 15)) (_qc (-196) 18)) (_qc (-13) 5)) (_qc (-13) 4)) (_qc (-5) 14)) (_qc (-52) 12)) (_qc 13 13)) (_qc 18 17))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 20821 4 0x2e4320a0108006394ca4a1efa314e62512b10b1bb57139eb59bb121080023c70b914ca4a1f0abe6d5b14428c8944ace646e7af40fddece1ac5398d5ae48794c428c87699221042002512b4710abe7279ebe03f3e25f984d0f214f510821000c7299694a2568e1ab18d8d7324f3d7238e25aa9c)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n) :
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= e := by clear * - en;omega
 have f4 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f5 : 0 <= a := by clear * - an;omega
 have f6 : 0 <= z := by clear * - zn;omega
 have f7 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f8 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f9 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f10 : 0 <= xx := by clear * - xn;omega
 have f11 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f12 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f13 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f14 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f15 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f16 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f17 : 0 <= u := by clear * - un;omega
 have f18 : 0 <= (-u) := by clear * - un;omega
 have f19 : 0 <= (1)+D+(-n) := by clear * - nd1;omega
 have f20 : 0 <= r+(-g)+i+D := by clear * - lg;omega
 have f21 : (0 <= r+w+(-2)*g+(-a)+n \/ 0 <= r+(-2)*g+i+(2)*n+(-3)*c) := by clear * - nv;omega
 have f22 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f23 : 0 <= a+(-4)*c := by clear * - ca;omega
 have f24 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f25 : 0 <= D := by clear * - un lo;omega
 have f26 : 0 <= (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.branch 13 (.leaf xx) (.leaf y0)))) (.branch 16 (.branch 15 (.leaf χ) (.leaf D)) (.branch 17 (.leaf n) (.branch 18 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
end FC76T
theorem uAu775 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle) :
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact FC76A.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by clear * - ge;omega
 have help0:=FC76T.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g+3*c<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact FC76B.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 . exact help0 kn lg vr un np (by
     by_cases h:2*g+3*c<=r+i
     .right;clear * - h np;omega
     by_cases hp:a+2*g<=w+r
     .left;clear * - hp np;omega
     exact (strong gp (by omega) (by omega)).2.2)
 . exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
