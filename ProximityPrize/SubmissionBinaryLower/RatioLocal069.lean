import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _h0:=0x27e458107f3c475972ca68e66dcb683e5c6f52c09b161fdeb960d24b057858c8
private def _h1:=0xeb096098cb23de5b3e32d2189605384f4e925a27e2c4c0ed74cb15debcb0f265888
private def _h2:=0x19c52d1ff1750c4b04305b3092c8ba96cc5cb82ba584752ca71164ce4b02085888
private def _h3:=0x5c8cb9943c176f3c9009613dcb24545e2cc2c3f1c62c441161718b00
private def _h4:=0x128ad3d9c89605874f8f90599582cedc96057ecf04545e2cc2c3f14563ccac1613c0b20
private def _h5:=0x4ebfcf0c0e5b3912c89e17463cb124e5a22a2f16617475cb46065818f2c278161f20b00
private def _h6:=0x1fff2e55a961550b8606597b32c7b3969a00bd0cc5e7f1d3d9963b48b028ac7828
private def _h7:=0x97f961b00b19c5dbcf2658583762d1a497a383f1c92c40c1615a0b00
private def _h8:=0x243887837ff3c3f1e973c0f4b9e2618b27a5e7c1e973c2069607354fa5e687876763c010
private def _h9:=0xcc316a08cb09925d4f62d33b16247cb06925d0611c27a7b166228b00
private def _ha:=0x2e7e5a9932c576c02e196164e4cb2e4e5a6932f2c8fb091c99625c0b1bfc5808
private def _hb:=0x19862ce76f9e47c11961324ba9ec5b91f2c1a4974184766762d27b166228b00
private def _hc:=0x2e7e5913db3ca76c02c3ba9656c4b021c5a5b12e349979647d84e5c0b17c05808
private def _hd:=0x2e7e59bed80589932c393960e4cb2658593932e349979647d84e5c0b02a4c7808
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s _v6 _v7))
private abbrev _q1:=(_p (_a _v9 (_n 2)))
private abbrev _q2:=(_p (_s (_s (_n 1) _v6) _v8))
private abbrev _q3:=(_p (_s (_n 1) _v2))
private abbrev _q4:=(_p (_s (_s _v3 _v2) (_m 2 _v10)))
private abbrev _q5:=(_p (_g (_s (_s _v3 _v2) (_m 2 _v10))))
private abbrev _q6:=(_p (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7))
private abbrev _q7:=(_p (_s _v3 _v2))
private abbrev _q8:=(_p (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5))
private abbrev _q9:=(_p (_g (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5)))
private abbrev _q10:=(_p (_a _v0 (_n 1)))
private abbrev _q11:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 4 _v12)))
private abbrev _q12:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 4 _v12)))
private abbrev _q13:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 2 _v11)))
private abbrev _q14:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 2 _v11)))
private abbrev _q15:=(_p (_s (_a (_a _v9 (_m 2 (_a (_s _v4 _v3) _v5))) (_m 2 _v2)) (_m 4 _v11)))
private abbrev _q16:=(_p (_s _v1 (_n 32)))
private abbrev _q17:=(_al (_p (_g _v8)) (_p (_s _v2 (_n 1))))
private abbrev _q18:=(_p (_s (_a _v0 (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _q19:=(_p (_s (_a (_s _v4 _v3) _v5) (_m 2 _v13)))
private abbrev _q20:=(_p (_a (_s (_n 1) (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _q21:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 443 _v4) (_m 294 _v3)) (_m 115 _v2)) (_m 128 _v5)) (_m 311 _v1)) (_m 900 _v6)) (_m 328 _v7)) (_m 891 _v8)) (_m 179 _v0)) (_m 746 _v14)) (_m 132 _v9))))
private abbrev _q22:=(_p (_s (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7) (_m 3 _v14)))
private abbrev _q23:=(_al (_p _v5) (_p (_a _v5 _v4)))
private abbrev _q24:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v5))))
private abbrev _q25:=(_al (_p (_a _v0 (_a (_s _v4 _v3) _v5))) (_p (_s _v0 (_a (_s _v4 _v3) _v5))))
private abbrev _q26:=(_al (_p (_a (_s _v9 _v1) (_m 2 _v2))) (_p (_s (_a (_s _v9 (_m 2 _v0)) _v1) (_m 2 _v2))))
private abbrev _q27:=(_al (_p (_g _v8)) (_p (_s _v3 (_n 2))))
private abbrev _q28:=(_p (_a (_s (_a _v3 _v6) _v1) _v0))
private abbrev _q29:=(_p (_s (_a (_s (_m 2 _v3) (_m 3 _v5)) (_m 3 _v6)) (_m 4 _v8)))
private abbrev _q30:=(_al (_p (_a (_a (_s _v15 (_m 2 _v1)) _v5) _v3)) (_p (_a (_a (_s (_m 2 _v15) (_m 2 _v1)) _v3) _v6)))
private abbrev _q31:=(_al (_p (_s (_a _v3 _v6) (_n 6))) (_p (_a (_s _v0 _v1) (_n 2))))
private abbrev _q32:=(_p (_s (_s (_a (_s (_m 3 _v4) _v3) (_m 3 _v6)) (_m 4 _v8)) _v7))
private abbrev _q33:=(_p (_s (_a _v4 _v6) (_m 3 _v8)))
private abbrev _q34:=(_p (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3))
private abbrev _q35:=(_p (_g (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3)))
private abbrev _q36:=(_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5))
private abbrev _q37:=(_p (_s (_a (_a (_s (_a (_m 4 _v1) (_m 4 _v3)) (_m 2 _v2)) (_m 5 _v6)) (_n 2)) (_m 5 _v5)))
private abbrev _q38:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1828 _v4) (_m 1172 _v3)) (_m 455 _v2)) (_m 514 _v5)) (_m 1272 _v1)) (_m 6000 _v6)) (_m 2179 _v7)) (_m 6000 _v8)) (_m 717 _v0)) (_m 555 _v9))))
private abbrev _q39:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1729 _v4) (_m 1271 _v3)) (_m 1226 _v2)) (_m 813 _v5)) (_m 887 _v1)) (_m 6000 _v6)) (_m 2073 _v7)) (_m 6000 _v8)) (_m 45 _v0)) (_m 842 _v9))))
private abbrev _q40:=(_al (_p (_g _v8)) (_bo (_p (_s _v17 (_n 1))) (_p (_s (_n 1) _v17))))
section ProofsRatioLocal069
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDc (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  746*c <= 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _goL 19 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),(0:ℤ),c] [_q21,(_p _v6),_q0,_q7,_q4,_q5,_q8,_q9,_q10,_q11,_q12,(_p (_s (_a _v4 _v6) (_m 2 _v14))),_q22,(_p (_s (_a _v3 _v6) (_m 3 _v14))),(_al (_p (_g _v14)) (_p (_g _v8))),_q13,_q14,_q15,_q1,(_p _v8),(_p _v1),(_p (_g _v1)),(_p (_s (_a _v3 _v6) _v5)),_q23,_q24,_q25,_q2,(_p _v2),_q3,(_p _v3),(_p (_a _v4 _v6)),_q6] (_C 3 1 (_J 24 (_J 25 (_C 5 (-1) (_W 0x4e60b462e581472d90c1629c0b47485a18b2e17496278ac160f5cb1623828) (_C 11 (-1) (_W 0x4737cf14f8592bc2cbdd96642cb30c65be932d3179679bcb6f66585ed2c474ee2c850) (_C 14 0 (_E (_a _v4 _v6) 0 (_W 0x16f52c608e20fcb11cb2cb4ae0584db2d90796dd81bd1623af5960690b06ae5848) (_W 0x46e8b05cc5da286f4597f1c09b16a0c784b21e390e051cb20)) (_W 0x9514c506f)))) (_J 23 (_C 12 (-1) (_W 0x3fde582d52ca20968e20b06f45a37b2c89b16a0c7c2e8583fb2cd90f451cb20) (_C 11 (-1) (_W 0x108490e604f) (_C 4 0 (_W _h0) (_W _h1)))) (_C 12 (-1) (_W 0x52083067057) (_C 11 (-1) (_W 0x108490e604f) (_C 4 0 (_W (_x0 _h0 242 0x3d9)) (_W _h1)))))) (_Z 24 32)) (_C 10 0 (_W 0x420616e5) (_J 23 (_W 0x558cb071c5d524460597492d18b9728870a605b4312d9589649f8b05005888) (_J 14 (_W 0x12b12c10c174610b574393a42d0c596c830b24745b2182d8ac164670b07845828) (_W 0xf28e2c8711d244d8b5063b16a2cc18e2b875643b721ce18e210700))))) 32 ⟨bad,h0,h1,h11,h12.1,h12.2,h16.1,h16.2,h19,h20.1,h20.2,h23,h24,h25,h26,h27.1,h27.2,h28,h29,h3,h30.1,h30.2,h31,h32,h33,h35,h4,h5,h6,h7,h8,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h24,h25,h29,h30,h33,h34,h4,h6];linarith only[bad,h0,h1,h19,h23,h24,h29,h30,h34,h4,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _goL 20 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),(0:ℤ),(0:ℤ),(0:ℤ),c,n] [_q21,(_p _v6),_q0,_q7,_q4,_q5,_q22,(_p (_s (_a _v3 _v6) (_m 3 _v14))),(_al (_p (_g _v14)) (_p (_g _v8))),_q1,(_p _v8),(_p (_a (_s _v9 _v0) (_n 8))),_q26,_q16,_q17,(_p (_s _v2 _v6)),(_p (_a (_s _v4 _v3) _v5)),(_p (_g (_a (_s _v4 _v3) _v5))),_q27,_q2,_q28,_q29,_q30,(_p (_s (_a _v0 (_n 1)) _v15)),_q31,(_p (_s (_a _v4 _v6) _v2)),_q32,_q33,(_p (_s _v3 (_m 3 _v8))),_q3] (_J 22 (_W 0xb5e177218b190c58c11d99716db50b24125891a2c2d896ba44b694a582192c0b0) (_J 12 (_C 2 0 (_W 0x388c591842c3f64a2d918160674b49465c20c2c358168aa4b09ac59e8) (_J 18 (_C 14 0 (_W 0x25d258468474594201c660726f4587f1cd20ea0c713c51cb20) (_C 10 0 (_W 0x84148278238825) (_W _h2))) (_C 10 0 (_W 0x2120ae0ce5) (_J 8 (_W 0x89689e5590b26125b6fd2c1bf1745acb6a4e5b9df2cb359665a0b2cc6582f62c010) (_W (_x2 _h2 239 0x3 115 0xc4f8022620000f01)))))) (_E (_a _v4 _v6) 0 (_W 0x133b2daa0e26a29816c5a4b03dc5a18b2c94516cba4b7303928) (_J 14 (_C 14 0 (_J 24 (_W 0xa0c978ca0b14c2585302d2f8e85d4b06fa582a92c98b9751d4b66725988) (_W 0x12e92c11d174450b74a381a2fe39941c1b51660c713c51cb20)) (_J 24 (_W 0x8e5162984b0a605a5f1d0ba960df4b0552593172e0ae9611d4b66725988) (_C 10 0 (_W 0x84148278238825) (_W 0x6685189794c0b0fee8703ac581842c8c5971050b0474593a23385928)))) (_C 8 0 (_J 24 (_W 0x954978728b14c2585302d2f8e85d4b06fa5a3172e0ae9611d4b66725988) (_C 14 0 (_W 0x12e92c1b51608e8ba2285ba51c0d17f1cca0ea0c713c51cb20) (_C 10 0 (_W 0x84150278238825) (_W 0x4f74b0958581842f298161fdd0e4eb4b23165c23d2c11d1647b8b23385928)))) (_J 8 (_W 0xac516cca0b66ea581ba2d0a49664074252591072da43165b8764405908) (_Z 8 31))))))) 30 ⟨bad,h0,h1,h11,h12.1,h12.2,h24,h25,h26,h29,h3,h32,h33,h34,h35,h36,h37.1,h37.2,h39,h4,h41,h42,h43,h44,h46,h50,h51,h52,h53,h6⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h22 : 0 <= a-4*c := by clear * - ca;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _goL 23 6 [D,g,e,r,k,w,i,b,v,y,(0:ℤ),((k-r+w+e)/2),((k-r+w+e)/4),(0:ℤ),c,(0:ℤ),(g/32),a] [_q21,(_p _v6),_q0,(_p _v17),(_p (_s _v1 (_m 32 _v16))),(_p (_g (_s _v1 (_m 32 _v16)))),_q8,_q9,_q10,(_p _v7),_q11,_q12,(_p (_s _v17 (_m 4 _v14))),_q22,_q13,_q14,_q15,_q1,(_p _v8),_q16,_q34,_q35,_q36,_q37,_q2,_q3,_q6] (_E (_a _v4 _v6) 20 (_W 0x14b22c103960560b86e25833e2c4ab16062cb65d25b1192c10c170dc4b2d03828) (_C 8 0 (_C 11 20 (_W 0x1e51c3d0e2b4716a3db21c4b1831cb90e408590eec87b0e381200) (_C 9 (-1) (_C 12 10 (_W 0x1c8024672045f) (_C 11 21 (_W 0x10848fe4057) (_C 16 1 (_W 0x300bfe9862ff3d8fa89e8b6f4f0ad258ca82c7e61645984f6317e7a10c73c0b309ec863cf4805e7a2cb73ccd0) (_W 0x4adfcfc3e4a78a052c989162388e589e84a3cf834727b192b3d8ad9609dcb1df2582972c350)))) (_W 0x2251e7b1f253c502964c48b11c472c4f02b65e1a393d8c959f09dcb1df2582972c350))) (_W 0x8c4b9eab1cb4c8659f072c738e717cb62986781e82d88639f3478b13f6585d32c1d0))) 27 ⟨bad,h0,h1,h10,h13.1,h13.2,h16.1,h16.2,h19,h2,h20.1,h20.2,h22,h24,h27.1,h27.2,h28,h29,h3,h30,h33.1,h33.2,h34,h35,h4,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal069
section ProofsRatioLocal269
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFx (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _goL 19 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2)] [_q38,(_p _v6),_q0,_q7,_q4,_q5,_q8,_q9,_q18,_q19,_q20,_q10,(_p _v7),_q11,_q12,_q13,_q14,_q15,_q1,(_p _v1),(_p (_g _v1)),(_p (_s (_a _v3 _v6) _v5)),_q23,_q24,_q25,_q2,(_p _v2),_q3,(_p _v3),_q6] (_J 22 (_C 12 (-1) (_W 0x4493cf0bb65a2cc2dc369653dcb24545b4932d1661623953160cd0b00) (_C 11 (-1) (_W 0x10848de206f) (_C 13 (-1) (_W 0x88e99e22acb2bb65961c2e4369653dcb44545d2cc2c474961f953160cd0b00) (_E (_a _v4 _v6) 0 (_W 0x1bb62c2cc9622acb2bb6582502f1a41613dcb4454588e5985c61c2c153162e88b00) (_J 23 (_W _h3) (_C 10 0 (_W 0x210fc611e5) (_W 0x118733c09241e6cccb022ae791976d9e6cccb53de5a4552c475992de1c9644410f099667808))))))) (_J 24 (_J 23 (_E (_a _v4 _v6) 0 (_C 11 (-1) (_W 0x4b114f324a5a10cd3cc3316086dcf021b679ee72cb401645888f1bc4188f034f47828) (_W 0xc55962ed8b0bb6582502d966168d20b09ee5a22a2c6f61c2c153162e88b00)) (_W (_x0 _h3 201 0x5))) (_C 10 0 (_W 0x42c611e5) (_E (_a _v4 _v6) 2 (_C 3 2 (_C 12 (-1) (_W 0x520c303f077) (_C 11 (-1) (_W 0x108491e206f) (_W 0x18ab2d5db1630e4b0690585db2e166161664b49ee5a22a2c6761c2c953163bacb00))) (_W 0x5d80b0a8c5a4ce2c8e31650ccb05985b4f72c915163f9d9963b24b00)) (_W 0x17232c1c6960804b82ede792cc2d27b9648a8bc5985e1c62cc411607ce0f00)))) (_E (_a _v4 _v6) 0 (_C 11 (-1) (_C 10 0 (_W 0x210111ca0ae5) (_W 0x19272cc3696176cb45985b3d92ca7b9648a8bc5985e4932c953162e88b00)) (_W 0x62acb10da585db2e166164940b29ee5a22a2c6f61c2c153162e88b00)) (_J 23 (_W 0x324a5d2cc2c0bb79e328729ee5922a2c771c62c441161718b00) (_C 10 0 (_W 0x430611e5) (_C 8 0 (_W 0x1176f3c1c6966494ba40258ca1d27b9648a8bd943e1c62cc41161718b00) (_E (_a _v4 _v6) 1 (_W 0x25096604f067) (_C 12 (-1) (_W 0x4493cf124a587e59858176f3d1489653dcb24545b4932d1661623c4116074d8f00) (_C 11 (-1) (_W 0x108492e206f) (_W 0x4455cf630e67817a2cacd16c61ccf0b325b9ef2d22a9633e1c966da8b0562e7808)))))))))) 30 ⟨bad,h0,h1,h11,h12.1,h12.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h30.1,h30.2,h31,h32,h33,h35,h4,h5,h6,h7,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h29,h30,h33,h34,h4,h6,h9];linarith only[bad,h0,h1,h19,h29,h30,h34,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _goL 20 5 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),n] [_q38,(_p _v6),_q0,_q7,_q4,_q5,_q1,(_p (_a (_s _v9 _v0) (_n 8))),_q26,_q16,_q17,(_p (_s _v2 _v6)),(_p (_a (_s _v4 _v3) _v5)),(_p (_g (_a (_s _v4 _v3) _v5))),_q27,_q2,_q28,_q29,_q30,(_p (_s (_a _v0 (_n 1)) _v15)),_q31,(_p _v2),(_p (_s (_a _v4 _v6) _v2)),_q32,_q33,(_p (_s _v3 (_m 3 _v8))),_q3,_q6] (_J 18 (_W 0x88ec9e2388bc21b67810db3c18196486dcfb1be592da2c3fd96c62d0f07f307868) (_J 8 (_J 14 (_W 0x28ca5911053e100962198b2622a7d6802e0a81606620f11da5828) (_J 20 (_W 0x702cb0495a7a63f2d0ca81e04334f10cc5a436f3f6809748314f0ad5a7888) (_C 8 0 (_W 0x274567c1062c092b1f0804b10cc592572eb401746204f13e85828) (_W 0x6edcb2c38582912c49296cb30bc4025c22a2ec41161718b00)))) (_E (_a _v4 _v6) 0 (_W 0x112d23c3029694acb0f58597ac2e0ab41e1fb40176f54b133c5828) (_C 6 0 (_J 20 (_J 10 (_W 0x38165b63f2cfac963138b055a27815683c3f436f3ce809748314f0267a7888) (_C 10 2 (_W 0x8408a0ee5) (_E (_a _v4 _v6) 3 (_W 0x99499e0e954fc3e467b2ad13c0ab41e100cbc590879d012d8e951e44fb4f058c87888) (_W 0x249d8787e3f05b2ad13c0ab41e100cb2e9567cf592ce80974c460f107ca7888)))) (_J 10 (_W 0x6494bc51c584902d948968804b42ede7922a2ec41160cd0b00) (_C 8 0 (_W 0x22ede799252c3f4902d948968804b451c5922a2ec41160cd0b00) (_W 0x6edcb8522589252db91178804b451c5922a2ec41161718b00)))) (_W 0x264d678c4e2c0ff161ff22961c88b44dc6792042ca8e969154bbe0c5908))))) 28 ⟨bad,h0,h1,h11,h12.1,h12.2,h29,h32,h33,h34,h35,h36,h37.1,h37.2,h39,h4,h41,h42,h43,h44,h46,h5,h50,h51,h52,h53,h6,h9⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _goL 20 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2),(0:ℤ),(0:ℤ),(g/32),a] [_q38,(_p _v6),_q0,(_p _v17),_q4,_q5,(_p (_s _v1 (_m 32 _v16))),(_p (_g (_s _v1 (_m 32 _v16)))),_q8,_q9,_q18,_q19,_q20,_q10,(_p _v7),_q11,_q12,_q13,_q14,_q15,_q1,(_p _v8),_q16,_q17,_q34,_q35,_q36,_q37,_q40,_q2,(_p _v2),_q3,_q6] (_C 5 38 (_W 0x981960e44b038c599272e2499650bcb24545e2cc2c4f4932c27816043c0f00) (_C 11 17 (_W 0x142f2c11b961274b2a0384f72e13d96c8a8b242e5c2cc2c4f27b2c1f2162aa0b00) (_C 5 39 (_W 0x1dda2c455964598b0c385911d33e47496736cb44545d2cc2c4f8e92c38d96077c8f00) (_J 23 (_C 10 10 (_W _h4) (_C 16 1 (_W _h5) (_W _h6))) (_C 10 10 (_W _h4) (_J 28 (_C 16 1 (_W (_x0 _h5 161 0xa06c0c0000081b)) (_W (_x0 _h6 134 0x36320012c0031a801))) (_C 8 0 (_E (_a _v4 _v6) 22 (_W 0x11d72c2bb9650bcb68fa5b27b2d93d96140744545e2cc2c472172ca02161f20b00) (_W 0x6fc7039ee7da552c19e16a62cb02165a98b2db4017a198b15fcc8b0243c7828)) (_E (_a (_s _v4 _v3) _v5) 36 (_W 0x90b96c8dcb493a581c62ca7b9609ecb64f65b22a2f166162b9f2162aa0b00) (_C 12 9 (_W 0x2900fe6087) (_C 11 19 (_W 0x108495e207f) (_E (_a _v4 _v6) 22 (_W 0x11bb53c455968965cfbe825861c2d47496e3a4b39b65a22a2e35f160b30b17d57cb00) (_C 5 41 (_W 0x5a54b0e4658ae38c59176f3c24996d24cb285e5922a2f166162bc411607ce0f00) (_C 13 19 (_W 0x1cdb2c11b9662acb11d274b0c38594f72c13d96c9ecb84545d2cc2c33696279f2162aa0b00) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 12 10 (_W 0x113933cacc9608dcb15d274b49ee5827b2d93d960c74b44545b4e42e966161f9f2162aa0b00) (_C 11 21 (_W 0x10849be207f) (_C 3 23 (_W 0xf0396391cb11c5c5cfd1d45a27b2cdd09649ecb8454592cd2d966162bc41160d28b00) (_C 10 11 (_W 0x21010e19e5) (_E (_a _v4 _v6) 24 (_W 0x1ed92c66d9662acb11ef7cbb1a65b27b2d93d96140764545c501c1661623b3696af34b00) (_C 16 1 (_W 0x768040581f81fa5841fc282049) (_C 3 44 (_W 0x128da19da23802108f0e) (_C 16 2 (_W 0x13aff3c181964f9c8960718b324e5818f2d8c796c8a8bc5985d1d72e27816043c0f00) (_W 0xfff9653d5a961550b3ece587b32c981965eccb6d005e8662f3f8efb48b0477c7828))))))))) (_W 0x13912cad0be38c594f72c13d96442cb24f65b22a2f166162ba78162ed0b00))))))))))))))) 33 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h3,h30,h31,h33.1,h33.2,h34,h35,h36,h4,h5,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal269
section ProofsRatioLocal169
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFw (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _goL 19 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2)] [_q39,(_p _v6),_q0,_q7,_q4,_q5,_q8,_q9,_q18,_q19,_q20,_q10,(_p _v7),_q11,_q12,_q13,_q14,_q15,_q1,(_p _v8),(_p _v1),(_p (_g _v1)),(_p (_s (_a _v3 _v6) _v5)),_q23,_q24,_q25,_q2,(_p _v2),_q3,(_p _v3),(_p (_a _v4 _v6)),_q6] (_C 6 0 (_C 10 1 (_J 23 (_C 12 (-1) (_W 0x44f6cf4bb65b8e6f4a593762d1a496d3d8b51c2391e160e78b00) (_C 11 (-1) (_W 0x108491e206f) (_C 13 (-1) (_W 0x22e2a78d272daed96ad74b8f4a593762d9a4976385c5161f91e160e78b00) (_E (_a _v4 _v6) 0 (_W 0x44c9cf0b238d272dcc99623ac8e0dd8b3dbe593492e0bd16e3a5ae967604b00) (_C 2 0 (_J 24 (_W _h7) (_W 0x19ed2c5ae9656471a4e588e2ede79bb72d1bb16cd24b11e3ac0c1609b18f00)) (_J 24 (_C 11 0 (_W (_x0 _h7 68 0x2d6658591530ff7a64c0e00000060b40203f0180801bc44b)) (_W (_x0 _h7 86 0x1d2573228e330a3c0000005760000000200003))) (_C 10 0 (_W 0x2117c612e5) (_W 0x22ede789ed2c2c8e56471a4e588e2ede7c3762d9a49623c73bb72cc0c1609b18f00)))))))) (_C 12 (-1) (_W 0x148089e08e08e5) (_C 11 (-1) (_W 0x108491e206f) (_J 25 (_E (_a _v4 _v6) 0 (_W 0x2264e78d272dcc9976392c8e0dd8b3dbe593492e0bd1623dae967604b00) (_C 2 0 (_J 24 (_W (_x0 _h7 177 0x7)) (_W 0xcf6962d74b3a4e588e2ede788e176e5a3762d9a4963bc0c1609b18f00)) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 3 1 (_C 11 0 (_J 24 (_W 0x8400002b03f487e0de2) (_Z 24 39)) (_J 24 (_W (_x0 _h7 86 0x1d25722281330a3c0000005760000000200003)) (_Z 24 39))) (_C 10 0 (_W 0x2100ae16e5) (_J 24 (_W 0x23d2e7aed1ecf697598703d2e7aa642d4ee9796b7a5967970b034507828) (_W 0x19ed2c0bb79e96473a4e588e2ede788e66ec5b3492c67bb72cc0c1609b18f00)))) (_J 24 (_W 0x67b4b1da38becc381e973d53216a774bcb41ffa5963970b034507828) (_C 10 0 (_W 0x2117c612e5) (_W 0x691cb0340d24b0b238af48e588e66ec5a3492c6f5232ca671604c28f00)))))) (_E (_a _v4 _v6) 0 (_W 0x112cd3c69396e64cbb1ccdd8b3dbe593492e0bd1623dae967604b00) (_J 24 (_C 11 0 (_W (_x0 _h7 71 0x7000079680184cb6e8bf610b784887fb70a28b)) (_W (_x0 _h7 72 0x1d2725531804cc28f665b745fbe3cfc643dffa33145))) (_C 10 0 (_W 0x2113c612e5) (_W 0x8b5d9e2598b3a4e5b8e82d76788e66ec5b3492c67b5d2cbf596096e0f00)))))))) (_W 0x19ed2c99616198751c2aecb86ec5a3492f4764f62ca759604d44f00)) (_W 0x44d44f065858661c472abb2e1bb168d24bd1c1fa649613acb20)) 32 ⟨bad,h0,h1,h11,h12.1,h12.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h3,h30.1,h30.2,h31,h32,h33,h35,h4,h5,h6,h7,h8,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 linarith only[bad,h0,h1,h19,h29,h30,h33,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h45 : 0 <= r+i-2 \/ 0 <= D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _goL 21 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),n] [_q39,(_p _v6),_q0,_q7,_q4,_q5,(_p _v7),_q1,(_p (_a (_s _v9 _v0) (_n 8))),_q26,_q16,_q17,(_p (_a (_s _v4 _v3) _v5)),(_p (_g (_a (_s _v4 _v3) _v5))),_q27,_q2,_q28,_q29,_q30,(_p (_s (_a _v0 (_n 1)) _v15)),(_al (_p (_s (_a _v3 _v6) (_n 2))) (_p (_s _v0 _v1))),_q31,(_p _v2),(_p (_s (_a _v4 _v6) _v2)),_q32,_q33,(_p (_s _v3 (_m 3 _v8))),_q3,_q6] (_J 9 (_J 14 (_W 0x89aa1f6382c8e4b8acf0ba45b6932e9b316040c4f14ee5808) (_J 18 (_W _h8) (_C 10 0 (_W 0x2120ce08e5) (_J 21 (_W 0x132c2c38d59e4f4bcf63b6c791c12c700e2618b0fc838cfc9b98781aae3c010) (_C 8 0 (_W 0x23d2e781e973c89669e9b00b50c3b32c2c3f9dd2e7a59644624f02df67828) (_W 0x16592c1c996664cb33da5b8e0fccb0b66925c1c92cc0c1615a0b00)))))) (_J 18 (_W (_x2 _h8 246 0x607 61 0x20f005701ff31b021)) (_J 21 (_J 11 (_W 0x44c34f79a39abb2c52a164a214f028847e3d2f3c89dd9f872e4f02b727888) (_C 8 0 (_W 0x4f4bcf0261a7bcd1d52a164a214f028847eabb2c89dd9f872e4f02b727888) (_E (_a _v4 _v6) 3 (_W 0x943608a08e6) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 10 3 (_W 0x8400a817d240fc4029) (_W 0x8a549ec4c34f79a3c28853c0a211e8f4bcf62a207913bb3e52a16472e4f0ba7c7888)) (_W 0x265858a542c57d812c36016888acf2658593932cb4997b410b052d27808))))) (_C 5 1 (_J 20 (_J 11 (_W 0x67b4bc392594f62db6016db00b02ede793492f40c160e78b00) (_C 8 0 (_W 0x45dbcf06585d6c02c8e49713d8b9114593492f40c160e78b00) (_W 0x376e5b1c92c4f696db00b0fccb0b2392593492f40c1615a0b00))) (_W 0x23d2e7810e2cc7896449e0f4a9458f4b2f08389f89db4f199e5868)) (_W 0xfa5961b00ba72658d812da7b161fb4997a5c0b048c5808))))) 29 ⟨bad,h0,h1,h11,h12.1,h12.2,h2,h29,h32,h33,h34,h35,h37.1,h37.2,h39,h4,h41,h42,h43,h44,h45,h46,h5,h50,h51,h52,h53,h6,h9⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h32 : 0 <= e-i := by clear * - no ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _goL 23 6 [D,g,e,r,k,w,i,b,v,y,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2),(0:ℤ),(0:ℤ),(g/32),a] [_q39,(_p _v6),_q0,(_p _v17),_q4,_q5,(_p (_s _v1 (_m 32 _v16))),(_p (_g (_s _v1 (_m 32 _v16)))),_q8,_q9,_q18,_q19,_q20,_q10,(_p _v7),_q11,_q12,_q13,_q14,_q15,_q1,(_p _v8),_q16,_q17,(_p (_s _v2 _v6)),_q34,_q35,_q36,_q37,_q40,_q2,_q3,_q6] (_C 5 38 (_W 0x6618b0d80589932c09ed9f27b4b59da596932f2c8e27cf69625c0b04a0e7808) (_E (_a (_s _v4 _v3) _v5) 35 (_W 0x73b4b1a885813f83c09939e376cb8dda5cd272f598e27b769631a8b0468a7848) (_E (_a _v4 _v6) 20 (_W _h9) (_C 13 17 (_W 0x1090af067) (_C 5 39 (_W 0x45694f0b2396932d2649605dbcf976e5a13f83c9a49627c76bb72c40c1609b18f00) (_C 11 18 (_W 0x11b433c6a216059cb627f0785852c6ed971bb4b9a4e59da12c3fb31f3769631a8b0468a7848) (_C 13 18 (_W 0x14e7b3c1a4f9e3510b827f0782d773c6ed971bb4bba4e5db31c139e9e23b769631a8b0468a7848) (_C 12 9 (_W 0x6d77cf18e658349f3c6a21704fe0f3bb65c6ed2ee93968b5dcf8b0a58b31f3769631a8b0468a7848) (_C 11 19 (_W 0x108495e207f) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 2 0 (_C 3 21 (_W 0x9403f840108491e3) (_E (_a _v4 _v6) 21 (_W 0x14f62c123961324b15d76cbc55c5a1e62c9a497a384f2ae2c11e162254b00) (_C 16 1 (_J 23 (_W 0x50dbfd306682799392c60f1637a7b17238ecf5a4e5eb31e90db9f0b208f13085848) (_Z 23 43)) (_J 23 (_W _ha) (_Z 23 43))))) (_C 11 20 (_C 3 22 (_W 0x3dc658112b3c1e5961f9cf16976cbd6885a13123c9a4966254b91c27da21608f0b20) (_C 16 1 (_J 29 (_W 0x4a64fd303d2e7b19b2c4713db3c0ec49e4f4bcf11c4d50f0cc3d10d2e8a649f072e4f068a27888) (_C 10 11 (_W 0x7d2cb73da58bebb6587782cbd296de94b57a8593492ca7b172383f7a52d11e160e78b00) (_W 0xaa6a9e04d50f0b65fe9a13ae3c8d279e23c712e2b3d89aa1f9a4cbab23d2d973d15351e44010f098fe7808))) (_W 0x11a89f4c89869e2f8ad29e39a8b03d2e7cf4b2e08389e6618b9c03ed442d7a59604b58f07ffc7868))) (_C 12 10 (_W 0x14809ae0087) (_C 11 21 (_W 0x10849ae207f) (_E (_a _v4 _v6) 21 (_W 0x440045302017e98de9ab478646d3d0bc61e8d81cf7af5679d272cb3079e8b3d8f166389e6c0e7a48) (_C 10 10 (_W 0xa9089e3c3cb0349e7b75a2c573fc43d8f299e4dd8b65a06796932eac8e1f94841e4dd8b02f187908) (_E (_a _v4 _v6) 22 (_W 0x96cb9e09cf4f2349e78de2df07831c2e9bb16cb40cf2d265c6c62c2c8e2389cf1e0dd8b22f187808) (_J 29 (_C 16 1 (_W 0x286dfe9833413f60f162bc9c96638ecf09ec587fa4e5eb31e90db9f0b208f13085848) (_C 6 0 (_E (_a _v4 _v6) 42 (_W _hb) (_C 17 1 (_C 1 64 (_W 0x85048220d0fc23a33b500a4bfea) (_C 16 2 (_W 0xad017703f) (_C 10 31 (_W 0x910bf1db49faa1349788e96b) (_C 16 3 (_W 0x70ffcf0261a797ed80580e227b67b661e349979647ac3e5a9862c330e25c0b022567808) (_W (_x0 _ha 121 0x18bf5607fa981502c0017e004b403)))))) (_W 0x121b73c104964f93c01e0b224f2f676786762d10db9f09ddcfc43658ae73547846b43c050))) (_W 0x3bfc5873f2c8f6c02c4c9965c9cb2658593932e349979647d848e4cb12e05908))) (_C 1 32 (_W 0x210010582b8c008e0ee2) (_C 16 1 (_W 0xad015f03f) (_C 8 0 (_E (_a _v4 _v6) 42 (_W (_x0 _hb 26 0x2000000000020000037a4074ac05328331ad05850005)) (_C 16 2 (_W 0x635a7d30d5d078107774d4c2161f92489e2bb6296a254b33085d10713f700f51ad0f89a1c7968) (_W _hc))) (_E (_a _v4 _v6) 43 (_W 0x19862c48f9633b7cf27e08cb0992594f62da7b170d24ba0c23b33b172228b00) (_C 3 44 (_W 0x252d1b45780210970e) (_C 11 41 (_W 0x73b4b3a88595e6b25831c2c10bb9e0dd8b66ec5c6932cb3b17164715f35cb058587808) (_E (_a _v4 _v6) 44 (_W 0x4b65cf0349e78139e3c96819e538b7c1e05aecf26ec5b3762eb49971b18b0b238be2f187808) (_C 16 2 (_W 0x3b4024807e0be9612e18049) (_C 10 32 (_W 0x311b51a57940021097082d) (_C 16 3 (_W 0x70ffcf0261a79aed80580e027b678661db30f1a4cbcb23d61f2d4c31665c0b04a0e7808) (_W _hd))))))))))))))))))) (_E (_a _v4 _v6) 21 (_W (_x0 _h9 181 0x336a403736a0f)) (_C 13 19 (_W 0xaa6a9e45694f0838e789e71aa781e973e7a596b510b420e27de01c15351e23fa59604b58f07ffc7868) (_J 29 (_C 3 21 (_W 0x1119d3cb60162fa6496e254b2ad05a75a2c573960d24bd1c27ab4162060b20) (_C 10 10 (_W 0x2100de19e5) (_E (_a _v4 _v6) 22 (_W 0x587cb19da5b9d02c5731c2cbcd96cdd8b8d265e591c476762c1bb161980b022567808) (_C 16 1 (_W 0x4f037d30438878183d3c775782cba979e0cb0b0fc41c4fdc03d1e063d60f164a1f0f036187868) (_E (_a _v4 _v6) 43 (_W (_x0 _hb 174 0x20000049d36a0f)) (_C 16 2 (_W 0x4d2afd30510a791e33ea795c233c0b1163078bc27767e10d2e8d2a9f0c254f040ea7888) (_W (_x0 _ha 121 0xb88a932fa980007a981502c0017e004b403)))))))) (_C 10 10 (_W 0x4dab4f6d8058ae40107911923c1381613d8b223247a12733cb499796470fc6d58f52e05908) (_E (_a _v4 _v6) 22 (_W 0x29ec5848f2daed962b940964ab8b655c5a1e62c9a497a38472472c91e162254b00) (_C 8 0 (_C 16 1 (_W 0x16135f4c52079e0bd18f06b46785782c873592cabc1745c14fc2745d309a3d0d689e4e2b8f056ae78a8) (_W (_x0 _hc 183 0x200000422dac0f))) (_C 10 11 (_C 11 21 (_W 0xa4010ad05728282b2a8b0b0476d) (_W 0x8d819e0d564f05cd6790e6384793762c8ba91e4dd8bad2659591dac8e1f8d561e840c4f0eb45808)) (_E (_a (_s _v4 _v3) _v5) 40 (_W 0xb969606a24f84365917523c57f762c17a99e2990b74c85c13bb3c4f10d2eea21646508f0b96e7888) (_J 23 (_Z 23 48) (_C 11 20 (_W 0x2101ae4097) (_C 16 1 (_W 0xad97fa60693cf2a9aa7b13543d470be5c567b13543d09d71eda4cbab23d2d973d15351e44010f098fe7808) (_C 3 44 (_W 0x251b4da4780210970e) (_C 16 2 (_W 0x70ffcf130c58aed8058af3265813db3c330ed9878d265e591eb0f9725c0b04a0e7808) (_W (_x0 _hd 208 0x17115206d2dac0f))))))))))))))))))))))))) 33 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h3,h30,h31,h32,h33.1,h33.2,h34,h35,h36,h4,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal169
