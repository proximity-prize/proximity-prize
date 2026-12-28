import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqe3b_0:_F:=(_p (_s _v6 _v7))
private abbrev _cqe3b_1:_F:=(_p (_a _v9 (_n 2)))
private abbrev _cqe3b_2:_F:=(_p (_s (_s (_n 1) _v6) _v8))
private abbrev _cqe3b_3:_F:=(_p (_s (_n 1) _v2))
private abbrev _cqe3b_4:_F:=(_p (_s (_s _v3 _v2) (_m 2 _v10)))
private abbrev _cqe3b_5:_F:=(_p (_g (_s (_s _v3 _v2) (_m 2 _v10))))
private abbrev _cqe3b_6:_F:=(_p (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7))
private abbrev _cqe3b_7:_F:=(_p (_s _v3 _v2))
private abbrev _cqe3b_8:_F:=(_p (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5))
private abbrev _cqe3b_9:_F:=(_p (_g (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5)))
private abbrev _cqe3b_10:_F:=(_p (_a _v0 (_n 1)))
private abbrev _cqe3b_11:_F:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 4 _v12)))
private abbrev _cqe3b_12:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 4 _v12)))
private abbrev _cqe3b_13:_F:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 2 _v11)))
private abbrev _cqe3b_14:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 2 _v11)))
private abbrev _cqe3b_15:_F:=(_p (_s (_a (_a _v9 (_m 2 (_a (_s _v4 _v3) _v5))) (_m 2 _v2)) (_m 4 _v11)))
private abbrev _cqe3b_16:_F:=(_p (_s _v1 (_n 32)))
private abbrev _cqe3b_17:_F:=(_al (_p (_g _v8)) (_p (_s _v2 (_n 1))))
private abbrev _cqe3b_18:_F:=(_p (_s (_a _v0 (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _cqe3b_19:_F:=(_p (_s (_a (_s _v4 _v3) _v5) (_m 2 _v13)))
private abbrev _cqe3b_20:_F:=(_p (_a (_s (_n 1) (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _cqe3b_21:_F:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 443 _v4) (_m 294 _v3)) (_m 115 _v2)) (_m 128 _v5)) (_m 311 _v1)) (_m 900 _v6)) (_m 328 _v7)) (_m 891 _v8)) (_m 179 _v0)) (_m 746 _v14)) (_m 132 _v9))))
private abbrev _cqe3b_22:_F:=(_p (_s (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7) (_m 3 _v14)))
private abbrev _cqe3b_23:_F:=(_al (_p _v5) (_p (_a _v5 _v4)))
private abbrev _cqe3b_24:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v5))))
private abbrev _cqe3b_25:_F:=(_al (_p (_a _v0 (_a (_s _v4 _v3) _v5))) (_p (_s _v0 (_a (_s _v4 _v3) _v5))))
private abbrev _cqe3b_26:_F:=(_al (_p (_a (_s _v9 _v1) (_m 2 _v2))) (_p (_s (_a (_s _v9 (_m 2 _v0)) _v1) (_m 2 _v2))))
private abbrev _cqe3b_27:_F:=(_al (_p (_g _v8)) (_p (_s _v3 (_n 2))))
private abbrev _cqe3b_28:_F:=(_p (_a (_s (_a _v3 _v6) _v1) _v0))
private abbrev _cqe3b_29:_F:=(_p (_s (_a (_s (_m 2 _v3) (_m 3 _v5)) (_m 3 _v6)) (_m 4 _v8)))
private abbrev _cqe3b_30:_F:=(_al (_p (_a (_a (_s _v15 (_m 2 _v1)) _v5) _v3)) (_p (_a (_a (_s (_m 2 _v15) (_m 2 _v1)) _v3) _v6)))
private abbrev _cqe3b_31:_F:=(_al (_p (_s (_a _v3 _v6) (_n 6))) (_p (_a (_s _v0 _v1) (_n 2))))
private abbrev _cqe3b_32:_F:=(_p (_s (_s (_a (_s (_m 3 _v4) _v3) (_m 3 _v6)) (_m 4 _v8)) _v7))
private abbrev _cqe3b_33:_F:=(_p (_s (_a _v4 _v6) (_m 3 _v8)))
private abbrev _cqe3b_34:_F:=(_p (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3))
private abbrev _cqe3b_35:_F:=(_p (_g (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3)))
private abbrev _cqe3b_36:_F:=(_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5))
private abbrev _cqe3b_37:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v1) (_m 4 _v3)) (_m 2 _v2)) (_m 5 _v6)) (_n 2)) (_m 5 _v5)))
private abbrev _cqe3b_38:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1828 _v4) (_m 1172 _v3)) (_m 455 _v2)) (_m 514 _v5)) (_m 1272 _v1)) (_m 6000 _v6)) (_m 2179 _v7)) (_m 6000 _v8)) (_m 717 _v0)) (_m 555 _v9))))
private abbrev _cqe3b_39:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1729 _v4) (_m 1271 _v3)) (_m 1226 _v2)) (_m 813 _v5)) (_m 887 _v1)) (_m 6000 _v6)) (_m 2073 _v7)) (_m 6000 _v8)) (_m 45 _v0)) (_m 842 _v9))))
private abbrev _cqe3b_40:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v17 (_n 1))) (_p (_s (_n 1) _v17))))
section ProofsRatioLocal069
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDc (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  746*c ≤ 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
 have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
 have h26 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h31 : 0 ≤ r+i-w := by clear * - wi;omega
 have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
 have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L y) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))) (_B 14 (_L (0:ℤ)) (_L c))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_8) (_B 8 (_L _cqe3b_9) (_L _cqe3b_10))))) (_B 13 (_B 11 (_B 10 (_L _cqe3b_11) (_L _cqe3b_12)) (_B 12 (_L (_p (_s (_a _v4 _v6) (_m 2 _v14)))) (_L _cqe3b_22))) (_B 15 (_B 14 (_L (_p (_s (_a _v3 _v6) (_m 3 _v14)))) (_L (_al (_p (_g _v14)) (_p (_g _v8))))) (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqe3b_1) (_L (_p _v8))) (_B 21 (_L (_p _v1)) (_L (_p (_g _v1))))) (_B 24 (_B 23 (_L (_p (_s (_a _v3 _v6) _v5))) (_L _cqe3b_23)) (_B 25 (_L _cqe3b_24) (_B 26 (_L _cqe3b_25) (_L _cqe3b_2))))) (_B 32 (_B 29 (_B 28 (_L (_p _v2)) (_L _cqe3b_3)) (_B 30 (_L (_p _v3)) (_B 31 (_L (_p (_a _v4 _v6))) (_L _cqe3b_6)))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_C 3 1 (_J 24 (_J 25 (_C 5 (-1) (_V 12 0x3990a840c6029e01480a7408642990a710a600e94295018c0a480ba828d01590a0c0f60282b2010300) (_C 11 (-1) (_V 13 0x1ce00a8829f42a102bd0a7c1ef029d090c0a6c21902990e940a5418c02920e700a401ed028c05ee0a2c13bc2820c00) (_C 14 0 (_E (_a _v4 _v6) 0 (_V 13 0x6f60a93088c21002a202cc0a6415c429604dc0a540840291270d037b0a3017b028301a50a080d602810400) (_V 12 0x6ec2a402e70a8cc8740dec298801601370a5610480436cc21cc0c05202820100)) (_V 5 0x3230120011a0113010d)))) (_J 23 (_C 12 (-1) (_V 13 0xff00a840b582a004420a780e2429b037b0a680df029701370a56104805d428b03fc0a2acc2005202820100) (_C 11 (-1) (_V 4 0x222042101100109) (_C 4 0 (_V 12 0x3f30a8c42002a205980a65385c26e029504200a441bd828c01370a2c2f60283034a0a080af42810800) (_V 13 0x35882a302640a8807c02a003e40a7010c829914e20a601d28295027f0a4a6444175028d07b00a081e502810600)))) (_C 12 (-1) (_V 5 0x4210120011b0117010a) (_C 11 (-1) (_V 4 0x222042101100109) (_C 4 0 (_V 12 0x4410a8c42002a205980a65385c26e029504200a441bd828c01370a2c2f60283034a0a080af42810800) (_V 13 0x35882a302640a8807c02a003e40a7010c829914e20a601d28295027f0a4a6444175028d07b00a081e502810600)))))) (_Z 24 32)) (_C 10 0 (_V 4 0x2210120011c0105) (_J 23 (_V 13 0x5640a840e3c2a01e1a02310a5c1d2829503180a4a8c3414c428c04320a200ac8284027f0a080a042810600) (_J 14 (_V 13 0xac82a102190a80061429abb1703a50a540630292020d0a3808ec28c02190a200564284019d0a080f0c2810300) (_V 13 0xe621b320041701370a56104805ac28e840caf0bb3087304c40285010100))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h19⟩⟩⟩⟩,⟨⟨⟨h20.1,h20.2⟩,⟨h23,h24⟩⟩,⟨⟨h25,h26⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30.1,h30.2⟩⟩,⟨⟨h31,h32⟩,⟨h33,⟨h35,h4⟩⟩⟩⟩,⟨⟨⟨h5,h6⟩,⟨h7,⟨h8,h9⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
 have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h33 : 0 ≤ r-g := by clear * - gr;omega
 have h34 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h24,h25,h29,h30,h33,h34,h4,h6];linarith only[bad,h0,h1,h19,h23,h24,h29,h30,h34,h4,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
 have h26 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h32 : 0 ≤ y-D+8 := by clear * - near;omega
 have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 ≤ e-i := by clear * - no ge;omega
 have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
 have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
 have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 ≤ D+1-n := by clear * - near;omega
 have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L c) (_L n))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_22) (_L (_p (_s (_a _v3 _v6) (_m 3 _v14))))))) (_B 12 (_B 10 (_B 9 (_L (_al (_p (_g _v14)) (_p (_g _v8)))) (_L _cqe3b_1)) (_B 11 (_L (_p _v8)) (_L (_p (_a (_s _v9 _v0) (_n 8)))))) (_B 14 (_B 13 (_L _cqe3b_26) (_L _cqe3b_16)) (_B 15 (_L _cqe3b_17) (_B 16 (_L (_p (_s _v2 _v6))) (_L (_p (_a (_s _v4 _v3) _v5)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_g (_a (_s _v4 _v3) _v5)))) (_L _cqe3b_27)) (_B 20 (_L _cqe3b_2) (_L _cqe3b_28))) (_B 23 (_B 22 (_L _cqe3b_29) (_L _cqe3b_30)) (_B 24 (_L (_p (_s (_a _v0 (_n 1)) _v15))) (_L _cqe3b_31)))) (_B 29 (_B 27 (_B 26 (_L (_p (_s (_a _v4 _v6) _v2))) (_L _cqe3b_32)) (_B 28 (_L _cqe3b_33) (_L (_p (_s _v3 (_m 3 _v8)))))) (_B 31 (_B 30 (_L _cqe3b_3) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 22 (_V 13 0x1af429d0c870a5c321c296c215032f0a441b5428d020a0a2c246c28a05b20a243a4828604a60a0808682810f00) (_J 12 (_C 2 0 (_V 11 0xc470a78061429c064b0a5008c4290019e0a3c129028c020d0a1c1ac428602aa0a0c135c2820900) (_J 18 (_C 14 0 (_V 12 0x2ea0a7c6c7808ec2991a170d169914037b0a4a0046943e103005202820100) (_C 10 0 (_V 7 0x220031f011d0113010a01070105) (_V 13 0x9c60a800ffc29d04320a5c0864296030a0a4805d829003180a30057828704760a18138c284033a0a0804142810600))) (_C 10 0 (_V 4 0x21f011d01120105) (_J 8 (_V 13 0x12d20a7c159429d030a0a6c1bf8297037f0a5805b029005280a302780288066c0a1825a428406640a080bdc2810a00) (_V 13 0x9c60a7c0ffc29d04320a5c086429601760a400c6028c030a0a20057828704760a18138c284033a0a0804142810600))))) (_E (_a _v4 _v6) 0 (_V 11 0xcf029e551a301905310a5005a829001ef0a3c063028c028b0a280ba828699020300) (_J 14 (_C 14 0 (_J 24 (_V 12 0x41a0a7c0ca42980a620a5c14c4296601301760a400df828f02aa0a380c6028c04760a180ce82820600) (_V 11 0xba829f023b0a780454298a61410138011950f036b0a3a103005202820100)) (_J 24 (_V 12 0x1cb0a60298829705310a59804c05d8290037e0a3c0aa828e03180a30057828704760a180ce82820600) (_C 10 0 (_V 7 0x31f0220011d0113010a01070105) (_V 12 0xa320a7cc08014c4298bb1001d70a3c061428e018c0a301054287023b0a18601006742820300)))) (_C 8 0 (_J 24 (_V 12 0x2aa0a7c072c2980a620a5c14c4296601301760a400df828f03180a30057828704760a180ce82820600) (_C 14 0 (_V 11 0xdac29f023b0a780ba82a001150a629850404e0046543e103005202820100) (_C 10 0 (_V 7 0x2210320011d0113010a01070105) (_V 12 0x1850a7c0f782a104ad0a8014c4298bb1003ae0a38063028c023e0a1c08ec28601ef0a1006742820300)))) (_J 8 (_V 12 0x162c29f03290a6c0dd829701bb0a5805282939111012a0a38042028c04870a21bc1808842820200) (_Z 8 31))))))) 30 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h24,h25⟩⟩⟩,⟨⟨⟨h26,h29⟩,⟨h3,h32⟩⟩,⟨⟨h33,h34⟩,⟨h35,⟨h36,h37.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h37.2,h39⟩,⟨h4,h41⟩⟩,⟨⟨h42,h43⟩,⟨h44,h46⟩⟩⟩,⟨⟨⟨h50,h51⟩,⟨h52,h53⟩⟩,⟨⟨h6,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h22 : 0 ≤ a-4*c := by clear * - ca;omega
 have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L (0:ℤ))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L (0:ℤ)) (_L c)) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L (_p _v17)))) (_B 6 (_B 5 (_L (_p (_s _v1 (_m 32 _v16)))) (_L (_p (_g (_s _v1 (_m 32 _v16)))))) (_B 7 (_L _cqe3b_8) (_L _cqe3b_9)))) (_B 12 (_B 10 (_B 9 (_L _cqe3b_10) (_L (_p _v7))) (_B 11 (_L _cqe3b_11) (_L _cqe3b_12))) (_B 14 (_B 13 (_L (_p (_s _v17 (_m 4 _v14)))) (_L _cqe3b_22)) (_B 15 (_L _cqe3b_13) (_B 16 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L _cqe3b_1) (_L (_p _v8))) (_B 20 (_L _cqe3b_16) (_L _cqe3b_34))) (_B 23 (_B 22 (_L _cqe3b_35) (_L _cqe3b_36)) (_B 24 (_L _cqe3b_37) (_L _cqe3b_2)))) (_B 29 (_B 27 (_B 26 (_L _cqe3b_3) (_L _cqe3b_6)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_E (_a _v4 _v6) 20 (_V 13 0x12cc29b02080a68056429903720a500cfc29309570a48063029102ea0a34046828902190a200dc828369010300) (_C 8 0 (_C 11 20 (_V 14 0xe61d7b1cae1bb61ab3142f138411730f0a0db30cb30888020e010100) (_C 9 (-1) (_C 12 10 (_V 5 0x81f011e041d0110020b) (_C 11 21 (_V 4 0x220041f010f010a) (_C 16 1 (_V 15 0x806000e858c002a01f520a70b6f8299056a0a6032a42970fcd0a58598829418c00a40432028d16620a30864028840300a14b2e02823000) (_V 14 0x2b800a847c9829a0a060a640c4c2972d161cb20a504a402911a3a0a3064b0288015c0a1009e02830efa0a080a602812400)))) (_V 13 0x4a4029e1f260a68281829903130a5cb45872c8294015c0a4c68e828c192c0a2009e02830efa0a080a602812400))) (_V 13 0x626029c0ac80a6419102960f080a53a04c318029114c40a3407a428c10c80a20347c28309fc0a0817502811800))) 27 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h13.1,h13.2⟩,⟨h16.1,h16.2⟩⟩⟩,⟨⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩,⟨⟨h22,h24⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30,h33.1⟩⟩,⟨⟨h33.2,h34⟩,⟨h35,h4⟩⟩⟩,⟨⟨⟨h6,h9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal069

section ProofsRatioLocal269
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFx (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h31 : 0 ≤ r+i-w := by clear * - wi;omega
 have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
 have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 10 (_B 8 (_L b) (_B 9 (_L v) (_L y))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 13 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe3b_38) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_8) (_B 8 (_L _cqe3b_9) (_L _cqe3b_18))))) (_B 13 (_B 11 (_B 10 (_L _cqe3b_19) (_L _cqe3b_20)) (_B 12 (_L _cqe3b_10) (_L (_p _v7)))) (_B 15 (_B 14 (_L _cqe3b_11) (_L _cqe3b_12)) (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqe3b_1) (_L (_p _v1))) (_B 21 (_L (_p (_g _v1))) (_L (_p (_s (_a _v3 _v6) _v5))))) (_B 24 (_B 23 (_L _cqe3b_23) (_L _cqe3b_24)) (_B 25 (_L _cqe3b_25) (_B 26 (_L _cqe3b_2) (_L (_p _v2)))))) (_B 32 (_B 29 (_B 28 (_L _cqe3b_3) (_L (_p _v3))) (_B 30 (_L _cqe3b_6) (_B 31 (_L _0) (_L _0)))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_J 22 (_C 12 (-1) (_V 11 0x12500a78177029d02cd0a6821b829604f80a5008ac29204940a380b3428b02a70a080cd42810100) (_C 11 (-1) (_V 4 0x21f041e0110010d) (_C 13 (-1) (_V 12 0x47502a008ac0a7c177029d061d0a6c21b829604f80a5008ac29102cd0a2c23a828a02a70a080cd42810100) (_E (_a _v4 _v6) 0 (_V 13 0xbb70a8416682a008ac0a7c177029d02510a700d2429504f80a5008ac29102cd0a20187428302a70a082e8c2810100) (_J 23 (_V 11 0x1c902a1cb1c17700a5c080829504f80a5008ac29202cd0a2c071c28308830a08171c2810100) (_C 10 0 (_V 4 0x223011b01170105) (_V 14 0xb340a80456029f18740a8c0474bb7029912490a882cd029709f00a501158291059a0a2030e828411050a0932d02810200))))))) (_J 24 (_J 23 (_E (_a _v4 _v6) 0 (_C 11 (-1) (_V 12 0xb11829f09260a74433829a08670a6086e029710dc0a583ba029406810a48588c29010630a0869ec2810300) (_V 12 0x22b029f0bb70a78177029d02510a700b3429803490a5413e0294022b0a44187428302a70a082e8c2810100)) (_V 11 0x1c9029ecb1c17700a5c080829504f80a5008ac29202cd0a2c071c28308830a08171c2810100)) (_C 10 0 (_V 4 0x21f011b01170105) (_E (_a _v4 _v6) 2 (_C 3 2 (_C 12 (-1) (_V 5 0x1210422011a0116010e) (_C 11 (-1) (_V 4 0x22304220110010d) (_V 13 0xbb70a8030e829f08ac0a8c177029d02cd0a600d2429e059a0a5c13e0294022b0a44187428402a70a083bb02810100))) (_V 11 0x7610a84151c2a004cf0a74071c29b04340a640b3429804f80a5008ac29203b40a083b282810100)) (_V 12 0x1c902a0038e0a7c5dc029902020a780b3429704f80a5008ac29202cd0a2c071c28408830a087ce42810100)))) (_E (_a _v4 _v6) 0 (_C 11 (-1) (_C 10 0 (_V 5 0x220021f011601100105) (_V 12 0x24a02a0086e0a78177029d02cd0a680f6829604f80a5008ac29202cd0a2c125028402a70a082e8c2810100)) (_V 11 0x8ac0a7c21b829e05dc0a740b3429802510a5813e0294022b0a44187428302a70a082e8c2810100)) (_J 23 (_V 10 0x9260a780b3429817700a5f2c5813e0294022b0a48071c28308830a08171c2810100) (_C 10 0 (_V 4 0x220011b01170105) (_C 8 0 (_V 12 0x5dc02a1038e0a80249829e02020a632c5c13e0294022b0a4b2c2c071c28408830a08171c2810100) (_E (_a _v4 _v6) 1 (_V 5 0x4210322011d0116010c) (_C 12 (-1) (_V 12 0x49402a309260a880b3429a17700a640a4829604f80a5008ac29204940a380b3428b08830a0874dc2810100) (_C 11 (-1) (_V 4 0x22404230110010d) (_V 12 0x61d02a011580a90166c29d18740a641668298017b0a7c27c029404560a4430e82840b6b0a08ac602810200)))))))))) 30 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h17⟩⟩⟩⟩,⟨⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h30.1⟩,⟨h30.2,h31⟩⟩,⟨⟨h32,h33⟩,⟨h35,⟨h4,h5⟩⟩⟩⟩,⟨⟨⟨h6,h7⟩,⟨h9,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h33 : 0 ≤ r-g := by clear * - gr;omega
 have h34 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h29,h30,h33,h34,h4,h6,h9];linarith only[bad,h0,h1,h19,h29,h30,h34,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h32 : 0 ≤ y-D+8 := by clear * - near;omega
 have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 ≤ e-i := by clear * - no ge;omega
 have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
 have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
 have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 ≤ D+1-n := by clear * - near;omega
 have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L n))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_38) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_1) (_L (_p (_a (_s _v9 _v0) (_n 8))))))) (_B 12 (_B 10 (_B 9 (_L _cqe3b_26) (_L _cqe3b_16)) (_B 11 (_L _cqe3b_17) (_L (_p (_s _v2 _v6))))) (_B 14 (_B 13 (_L (_p (_a (_s _v4 _v3) _v5))) (_L (_p (_g (_a (_s _v4 _v3) _v5))))) (_B 15 (_L _cqe3b_27) (_L _cqe3b_2))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe3b_28) (_L _cqe3b_29)) (_B 19 (_L _cqe3b_30) (_L (_p (_s (_a _v0 (_n 1)) _v15))))) (_B 22 (_B 21 (_L _cqe3b_31) (_L (_p _v2))) (_B 23 (_L (_p (_s (_a _v4 _v6) _v2))) (_L _cqe3b_32)))) (_B 28 (_B 26 (_B 25 (_L _cqe3b_33) (_L (_p (_s _v3 (_m 3 _v8))))) (_B 27 (_L _cqe3b_3) (_L _cqe3b_6))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 18 (_V 12 0x476829b08e30a68437029310dc0a480c1029121b80a3c238028902db0a1c1ff028618b50a08fe642810500) (_J 8 (_J 14 (_V 10 0x119829811060a58080829108670a40c45828e06810a20054428319890a0823b82810300) (_J 20 (_V 11 0xc0c0a6c92b829a06400a5c654429410ce0a4c219c29243700a3c340828820c60a095ab82810600) (_C 8 0 (_V 10 0xe8b029c01070a5c495c29602020a44219c29002580a381a0428818820a0827d42810300) (_V 10 0x2ee029c061d0a680a4829909260a600b3429402020a3408ac28808830a08171c2810100)))) (_E (_a _v4 _v6) 0 (_V 10 0x4b4c29c06060a6c14b029807ad0a5c1eb429515690a401a042880bd60a08267c2810300) (_C 6 0 (_J 20 (_J 10 (_V 11 0xc0c0a6c19002970f5a0a54313c2942ad20a4c55a429243700a28340828820c60a084cf82810600) (_C 10 2 (_V 5 0x21e011d011a01140105) (_E (_a _v4 _v6) 3 (_V 12 0xe95829e32940a7c7c902972ad20a4c55a429204040a44b21428a0d020a2074ac28413ee0a08b1942810600) (_V 11 0x24ed0a7c07e42972ad20a4c55a429204040a45d2b028f0f5a0a28340828831190a0a0f982810600)))) (_J 10 (_V 10 0x249829c028f0a54124429402920a40080828d17700a2808ac28808830a080cd42810100) (_C 8 0 (_V 10 0x5dc029e09260a70124429402920a40080828d028f0a2808ac28808830a080cd42810100) (_V 10 0x2ee029e02920a64249829807230a50080828d028f0a2808ac28808830a08171c2810100)))) (_V 11 0x326c0a74313c29c01ff0a6c391829307230a489b9028f02050a34147828b04560a203c1c2820200))))) 28 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h29,h32⟩⟩⟩,⟨⟨⟨h33,h34⟩,⟨h35,h36⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨⟨h41,h42⟩,⟨h43,h44⟩⟩,⟨⟨h46,h5⟩,⟨h50,h51⟩⟩⟩,⟨⟨⟨h52,h53⟩,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 ≤ i := by clear * - ii;omega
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
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
 have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 20 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L ((k-r+w)/2)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe3b_38) (_B 2 (_L (_p _v6)) (_L _cqe3b_0))) (_B 4 (_L (_p _v17)) (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)))) (_B 9 (_B 7 (_L (_p (_s _v1 (_m 32 _v16)))) (_B 8 (_L (_p (_g (_s _v1 (_m 32 _v16))))) (_L _cqe3b_8))) (_B 11 (_B 10 (_L _cqe3b_9) (_L _cqe3b_18)) (_B 12 (_L _cqe3b_19) (_L _cqe3b_20))))) (_B 20 (_B 16 (_B 14 (_L _cqe3b_10) (_B 15 (_L (_p _v7)) (_L _cqe3b_11))) (_B 18 (_B 17 (_L _cqe3b_12) (_L _cqe3b_13)) (_B 19 (_L _cqe3b_14) (_L _cqe3b_15)))) (_B 23 (_B 21 (_L _cqe3b_1) (_B 22 (_L (_p _v8)) (_L _cqe3b_16))) (_B 25 (_B 24 (_L _cqe3b_17) (_L _cqe3b_34)) (_B 26 (_L _cqe3b_35) (_L _cqe3b_36)))))) (_B 40 (_B 33 (_B 30 (_B 28 (_L _cqe3b_37) (_B 29 (_L _cqe3b_40) (_L _cqe3b_2))) (_B 31 (_L (_p _v2)) (_B 32 (_L _cqe3b_3) (_L _cqe3b_6)))) (_B 36 (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))) (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))))) (_B 47 (_B 43 (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))) (_B 45 (_B 44 (_L _0) (_L _0)) (_B 46 (_L _0) (_L _0)))) (_B 50 (_B 48 (_L _0) (_B 49 (_L _0) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))))))) (_C 5 38 (_V 12 0xc102a103920a80071c29f09280a74125029804300a5808ac29402cd0a34125028304f10a0843c42810100) (_C 11 17 (_V 13 0x10c02a202380a8412782a0511e04f80a7409f0298022b0a50086029202cd0a3409f028303e50a082aa42810100) (_C 5 39 (_V 13 0xddb0a8c22b02a201670a80187429f11d40a7423a82980cdc0a5808ac29302cd0a3423a8283071c0a0877cc2810100) (_J 23 (_C 10 10 (_V 13 0x28ae0a900e482a0161e0a7c1f2429a09590a6036e829615fc0a5408ac29402cd0a34515c28509590a0c13c42820100) (_C 16 1 (_V 14 0xec002a506080a900e482a0013d0a78064029809280a5c08ac29402cd0a34076028703040a10064028304f10a081f242810100) (_V 13 0x40002a50ab60a80155429f03040a681ed02980f680a5c1a0429408670a3600181ed02830ed30a08515c2810300))) (_C 10 10 (_V 13 0x28ae0a900e482a0161e0a7c1f2429a09590a6036e829615fc0a5408ac29402cd0a34515c28509590a0c13c42820100) (_J 28 (_C 16 1 (_V 14 0xec002a506080a900e482a009280a700640298013d0a5c08ac29402cd0a34076028703040a10064028304f10a081f242810100) (_V 13 0x40002a50ab60a80155429f0f680a700c1029a07b40a601a0429408670a3600181ed02830ed30a08515c2810300)) (_C 8 0 (_E (_a _v4 _v6) 22 (_V 13 0x7602a705780a9810c02a4047e0a8009f029c027c0a61445c08ac29402cd0a34086028404050a081f242810100) (_V 12 0xc0271cf80a9829582a0033d0a7c263029c010c0a6c263029806810a50219c28d0f330a08487c2810300)) (_E (_a (_s _v4 _v3) _v5) 36 (_V 12 0x8602a702380a8c12782a001c70a7c13e029d027c0a7009f0298022b0a500b3428d03e50a082aa42810100) (_C 12 9 (_V 4 0x127042801170110) (_C 11 19 (_V 4 0x22904280112010f) (_E (_a _v4 _v6) 22 (_V 13 0x25980a986ed82aa08ac0aa43d082a0061d0a7c23a829c08ea0a603370296022b0a4c1afc28e02cd0a3415802810100) (_C 5 41 (_V 12 0x1a582ab07240aa8071c29f17700a74125029c04940a6010c0296022b0a500b3428d08830a087ce42810100) (_C 13 19 (_V 14 0x33702ac02380aac22b02a9049e0a80187429f04f80a7409f029c027c0a6008ac29302cd0a3419b828c03e50a082aa42810100) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 12 10 (_V 14 0x4e502ae059a0ab008e02ab049e0a8013e029d027c0a7009f0298031e0a5c08ac29404e50a400b3428a03e50a082aa42810100) (_C 11 21 (_V 4 0x22f042e0112010f) (_C 3 23 (_V 13 0x17180a9838202b00e480abc23ac29f027c0a702e8829a027c0a6008ac29302ce0a440b3428d08830a080d2c2810100) (_C 10 11 (_V 4 0x2310130011f0105) (_E (_a _v4 _v6) 24 (_V 14 0x2f802a60eda0ac833702b108ac0abc23502a0027c0a7009f02985117022b0a4d44380b3428d066e0a102f382810100) (_C 16 1 (_V 12 0x403302320231012d041d0125011901170207010401020401) (_C 3 44 (_V 8 0x52603344033011d011c011a01180206) (_C 16 2 (_V 13 0x3b000ad40c102b403920a80071c29f09280a74064029c01900a6008ac29402cd0a34076028704f10a0843c42810100) (_V 13 0x40002b50ab60a80155429f0f680a741ed029c03040a681ed029806810a50219c28d80060ed30a088efc2810300))))))))) (_V 12 0x3920ab480ac071c29f04f80a7409f029c010c0a6809f0298022b0a500b3428d04f10a082ed42810100))))))))))))))) 33 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h12.1,h12.2⟩⟩⟩,⟨⟨h13.1,⟨h13.2,h16.1⟩⟩,⟨⟨h16.2,h17⟩,⟨h18.1,h18.2⟩⟩⟩⟩,⟨⟨⟨h19,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h27.1⟩,⟨h27.2,h28⟩⟩⟩,⟨⟨h29,⟨h3,h30⟩⟩,⟨⟨h31,h33.1⟩,⟨h33.2,h34⟩⟩⟩⟩⟩,⟨⟨⟨⟨h35,⟨h36,h4⟩⟩,⟨h5,⟨h6,h9⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal269

section ProofsRatioLocal169
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFw (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h31 : 0 ≤ r+i-w := by clear * - wi;omega
 have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
 have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 10 (_B 8 (_L b) (_B 9 (_L v) (_L y))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 13 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqe3b_39) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_B 4 (_L _cqe3b_7) (_L _cqe3b_4)))) (_B 7 (_B 6 (_L _cqe3b_5) (_L _cqe3b_8)) (_B 8 (_L _cqe3b_9) (_B 9 (_L _cqe3b_18) (_L _cqe3b_19))))) (_B 15 (_B 12 (_B 11 (_L _cqe3b_20) (_L _cqe3b_10)) (_B 13 (_L (_p _v7)) (_B 14 (_L _cqe3b_11) (_L _cqe3b_12)))) (_B 18 (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15))) (_B 19 (_L _cqe3b_1) (_B 20 (_L (_p _v8)) (_L (_p _v1))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_p (_g _v1))) (_L (_p (_s (_a _v3 _v6) _v5)))) (_B 24 (_L _cqe3b_23) (_B 25 (_L _cqe3b_24) (_L _cqe3b_25)))) (_B 28 (_B 27 (_L _cqe3b_2) (_L (_p _v2))) (_B 29 (_L _cqe3b_3) (_B 30 (_L (_p _v3)) (_L (_p (_a _v4 _v6))))))) (_B 36 (_B 33 (_B 32 (_L _cqe3b_6) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 6 0 (_C 10 1 (_J 23 (_C 12 (-1) (_V 11 0x13dc0a88177029f2d1b07a60a5c0ddc295034a0a4813dc28e2d0b023d0a080e7c2810100) (_C 11 (-1) (_V 4 0x22304220110010d) (_C 13 (-1) (_V 12 0x17160a9034a02a305dc0a7c2d7829c07a60a5c0ddc295034a0a44b42c2e2c28a023d0a080e7c2810100) (_E (_a _v4 _v6) 0 (_V 13 0x4ca02a55a240d280a8c265029f5a1603770a543b80293034a0a4405ec28c2d080b5e0a0c36082810100) (_C 2 0 (_J 24 (_V 11 0xc002a606c10a945dc0298032d0a580ddc295034a0a48b42c072828308190a0815a42810100) (_V 12 0x2d782a65a240d280a8c5dc029a09ee0a9c2ee029803770a540d282912d0808190a089b1c2810100)) (_J 24 (_C 11 0 (_V 13 0x1689827b82a55a2406b40a9c5dc029803770a540d28292035a0a40b420072828308190a0815a42810100) (_V 12 0xb49434a02a709940a705dc029809c10a580ddc295034a0a44b42c072828308190a0815a42810100)) (_C 10 0 (_V 4 0x228011c01180105) (_V 13 0x16899689034a02a317700aa05dc029a09ee0a9c0ddc295034a0a44b4202ee028408190a089b1c2810100)))))))) (_C 12 (-1) (_V 5 0x42202210117010e0105) (_C 11 (-1) (_V 4 0x22304220110010d) (_J 25 (_E (_a _v4 _v6) 0 (_V 12 0x4ca02a40d280a8c265029f2d195a1603770a543b80293034a0a4405ec28c0b5e0a0c36082810100) (_C 2 0 (_J 24 (_V 11 0xc002a506c10a905dc0298032d0a580ddc295034a0a48b42c072828308190a0815a42810100) (_V 11 0x2d782a50d280a8c5dc029a2d1909ee0a982ee029803770a540d2829108190a089b1c2810100)) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 3 1 (_C 11 0 (_J 24 (_V 9 0x12601250324022801270120041801100102) (_Z 24 39)) (_J 24 (_V 12 0xb49034a02a809940a705dc029809c10a580ddc295034a0a44b42c072828308190a0815a42810100) (_Z 24 39))) (_C 10 0 (_V 4 0x2280127011c0105) (_J 24 (_V 12 0xee251e980aa027b829f67191e980a60299429509de0a48802c3d302840e5d0a0868a42810300) (_V 12 0x1689434a02a317700aa05dc029a2d1909ee0aa40ddc295034a0a442ee028408190a089b1c2810100)))) (_J 24 (_V 11 0x27b82a6ee2567191e980a60299429509de0a48802c3d302830e5d0a0868a42810300) (_C 10 0 (_V 4 0x228011c01180105) (_V 12 0x34a0a99689429202a80a480a68b464409c0ddc295034a0a48149028404cf0a084c2c2810100)))))) (_E (_a _v4 _v6) 0 (_V 11 0x4b382a40d280a8c265029f2d1903770a543b80293034a0a4405ec28c0b5e0a0c36082810100) (_J 24 (_C 11 0 (_V 11 0x18002a509ee0a90b4645dc029803770a540d2829203000a40072828308190a0815a42810100) (_V 12 0x34a02a55a2409940a70b4645dc029809940a580ddc295034a0a44072828308190a0815a42810100)) (_C 10 0 (_V 4 0x226011c01180105) (_V 12 0x5af02a60d280a8cb47c5af029a2d1909670a940ddc295034a0a442d7828407ec0a0896e42810100)))))))) (_V 12 0x9ee0a840cb429f671e2d1b0abc0a680ddc295034a0a48b42c13dc28404ec0a084d482810100)) (_V 11 0x4d482a0032d0a7d9c78b4742af029a03770a540d282922d0b04ca0a0c13b02820100)) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h16.1⟩,⟨h16.2,⟨h17,h18.1⟩⟩⟩⟩,⟨⟨⟨h18.2,h19⟩,⟨h2,⟨h20.1,h20.2⟩⟩⟩,⟨⟨h27.1,⟨h27.2,h28⟩⟩,⟨h29,⟨h3,h30.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30.2,h31⟩,⟨h32,⟨h33,h35⟩⟩⟩,⟨⟨h4,h5⟩,⟨h6,⟨h7,h8⟩⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h33 : 0 ≤ r-g := by clear * - gr;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 linarith only[bad,h0,h1,h19,h29,h30,h33,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h32 : 0 ≤ y-D+8 := by clear * - near;omega
 have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
 have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
 have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
 have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 ≤ D+1-n := by clear * - near;omega
 have h45 : 0 ≤ r+i-2 ∨ 0 ≤ D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 21 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L n))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_39) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L (_p _v7)) (_L _cqe3b_1)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a (_s _v9 _v0) (_n 8)))) (_L _cqe3b_26)) (_B 11 (_L _cqe3b_16) (_L _cqe3b_17))) (_B 14 (_B 13 (_L (_p (_a (_s _v4 _v3) _v5))) (_L (_p (_g (_a (_s _v4 _v3) _v5))))) (_B 15 (_L _cqe3b_27) (_L _cqe3b_2))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe3b_28) (_L _cqe3b_29)) (_B 19 (_L _cqe3b_30) (_L (_p (_s (_a _v0 (_n 1)) _v15))))) (_B 22 (_B 21 (_L (_al (_p (_s (_a _v3 _v6) (_n 2))) (_p (_s _v0 _v1)))) (_L _cqe3b_31)) (_B 23 (_L (_p _v2)) (_L (_p (_s (_a _v4 _v6) _v2)))))) (_B 28 (_B 26 (_B 25 (_L _cqe3b_32) (_L _cqe3b_33)) (_B 27 (_L (_p (_s _v3 (_m 3 _v8)))) (_L _cqe3b_3))) (_B 30 (_B 29 (_L _cqe3b_6) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 9 (_J 14 (_V 10 0x4d542972d115a102e2c0a38174c28d06940a240d9c28310320a0829e02810200) (_J 18 (_V 12 0x871429c38000a6c7a602931e980a48261c2913d300a3c7a6028a040e0a2473582882f350a09d9dc2810a00) (_C 10 0 (_V 4 0x21d011b010e0105) (_J 21 (_V 11 0xcb429c71ac0a6cf4c02991db70a540708293e11209870a4483902894dcd0a086abc2810a00) (_C 8 0 (_V 11 0x7a6029e1e980a744b3829b06c10a621c540cb429109de0a243d30284118a0a085bf02810300) (_V 11 0x196829e03940a74265029b09ee0a64b4540cb428d034a0a24072828408190a0815a42810100)))))) (_J 18 (_V 12 0x871429c2fe40a6c7a602931e980a48261c2913d300a3c6a2828a1cd60a2010382872f350a09d9dc2810a00) (_J 21 (_J 11 (_V 11 0x4c3829cce180abc0a58295429528860a4c510c2923d300a2c4ef02891cba0a0856e82810600) (_C 8 0 (_V 11 0xf4c029d130e0a733860295429528860a4c510c2920abc0a2c4ef02891cba0a0856e82810600) (_E (_a _v4 _v6) 3 (_V 6 0x31e051d01180115010f0106) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 10 3 (_V 9 0x31e0220011f011b040f010d010501020301) (_V 12 0x14aa0a804c3829cce1828860a4c510c2923d300a3c544428b13bc0a2429542841cba0a0974fc2810600)) (_V 11 0xa550a780cb429f0d820a4c1b04292222c0a3c0cb428d03940a2c1a502890d050a08a5a82810200))))) (_C 5 1 (_J 20 (_J 11 (_V 10 0x27b829d01ca0a5813dc29406c10a401b0428c17700a2c0d2828908190a080e7c2810100) (_C 8 0 (_V 10 0x5dc029e032d0a741b0429701ca0a5413dc290088b0a2c0d2828908190a080e7c2810100) (_V 10 0x2ee029e01ca0a6827b829906c10a540cb428d01ca0a2c0d2828908190a0815a42810100))) (_V 10 0x7a60299010f0a6023c829612790a50152c2910f4c0a4041c8289276e0a0833402810500)) (_V 9 0xf4c0a741b0429c03940a58360829504f70a441a5028909710a08091c2810200))))) 29 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h2,h29⟩⟩⟩,⟨⟨⟨h32,h33⟩,⟨h34,h35⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨⟨h41,h42⟩,⟨h43,h44⟩⟩,⟨⟨h45,h46⟩,⟨h5,h50⟩⟩⟩,⟨⟨⟨h51,h52⟩,⟨h53,h6⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
 have h32 : 0 ≤ e-i := by clear * - no ge;omega
 have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L ((k-r+w)/2)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqe3b_39) (_B 2 (_L (_p _v6)) (_L _cqe3b_0))) (_B 5 (_B 4 (_L (_p _v17)) (_L _cqe3b_4)) (_B 6 (_L _cqe3b_5) (_L (_p (_s _v1 (_m 32 _v16))))))) (_B 11 (_B 9 (_B 8 (_L (_p (_g (_s _v1 (_m 32 _v16))))) (_L _cqe3b_8)) (_B 10 (_L _cqe3b_9) (_L _cqe3b_18))) (_B 13 (_B 12 (_L _cqe3b_19) (_L _cqe3b_20)) (_B 14 (_L _cqe3b_10) (_L (_p _v7)))))) (_B 22 (_B 18 (_B 16 (_L _cqe3b_11) (_B 17 (_L _cqe3b_12) (_L _cqe3b_13))) (_B 20 (_B 19 (_L _cqe3b_14) (_L _cqe3b_15)) (_B 21 (_L _cqe3b_1) (_L (_p _v8))))) (_B 26 (_B 24 (_B 23 (_L _cqe3b_16) (_L _cqe3b_17)) (_B 25 (_L (_p (_s _v2 _v6))) (_L _cqe3b_34))) (_B 28 (_B 27 (_L _cqe3b_35) (_L _cqe3b_36)) (_B 29 (_L _cqe3b_37) (_L _cqe3b_40)))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L _cqe3b_2) (_B 32 (_L _cqe3b_3) (_L _cqe3b_6))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_L _0)))) (_B 41 (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))) (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))))) (_B 53 (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0)))) (_B 57 (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))) (_B 59 (_B 58 (_L _0) (_L _0)) (_B 60 (_L _0) (_L _0))))))) (_C 5 38 (_V 12 0x9870a841b042a009940a7c4f7029e09ee0a6433b829606940a51683427b828309710a0894202810200) (_E (_a (_s _v4 _v3) _v5) 35 (_V 12 0xcee0a8835142a113f90a804ca029f0ddc0a781bb82990d280a52d0341bb82830c6b0a088d182810400) (_E (_a _v4 _v6) 20 (_V 12 0x261c2a308240a80132829f04f70a6419dc29609200a540d282940b0e2d0d04f70a0c222c2810100) (_C 13 17 (_V 3 0x2240122010c) (_C 5 39 (_V 13 0x15a60a9568901a502a204ca0a7c5dc029e0bb80a644fe4296034a0a50b4282ee028308190a089b1c2810100) (_C 11 18 (_V 14 0x1b440a9835142a501680a904fe42a005860a7c377029e06ee0a6434a02940da20a4ad0281bb82830c6b0a088d182810400) (_C 13 18 (_V 14 0x4e7c0a9cd2802a60d450a944fe42a02d780a7c377029e06ee0a6434a0293b40d273e0a301bb82830c6b0a088d182810400) (_C 12 9 (_V 15 0x2d7802a80c740a9cd2802a60d450a944fe42a00ddc0a781bb82990d280a4cb5e029005860a2ed0281bb82830c6b0a088d182810400) (_C 11 19 (_V 4 0x22904280112010f) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 2 0 (_C 3 21 (_V 8 0x32c012b011b01190118021604150103) (_E (_a _v4 _v6) 21 (_V 12 0x4f70ab409202ac04ca0aac17702a002af0a64079c296034a0a50b4340abc283023d0a0822582810100) (_C 16 1 (_J 23 (_V 12 0xc1f0aa810dc003ae33420ab424e82ab04f70a7238f02970d280a52d03486e02872c830a0826142810400) (_Z 23 43)) (_J 23 (_V 13 0x7400ab826502ab06c10a800cb429b03940a641ca029706940a516834e8180e5028309710a0837fc2810200) (_Z 23 43))))) (_C 11 20 (_C 3 22 (_V 13 0xe7c2a30ee40ab444b02ac03cc0aac17702a00b450a644c4c296034a0a5022582922d0d0b450a0c08f42820100) (_C 16 1 (_J 29 (_V 13 0x6702a90299400eb87a602ad13dc0a80762829f3d300a744d542946713010e0a3453282871cba0a08d1482810600) (_C 10 11 (_V 14 0xf4c0ac027b82ac05dc0a801de429f07a60a741e982990bd50a580d2829404f70a48b4341e98285023d0a080e7c2810100) (_V 15 0x1a500aa553582b005b3000eb84ebc2ab2d202e2c0a784d542af13550a681a502935a0d2d980a1ca9ac28410050a0932002810200))) (_V 14 0x1a8a00eb84c382ac15a60a8039ac29f1e980a783d3029910720a50261c292e10d0d450a183d3028312d70a08fffc2810500))) (_C 12 10 (_V 4 0x42d022c01110110) (_C 11 21 (_V 4 0x22e042d0112010f) (_E (_a _v4 _v6) 21 (_V 13 0x400483af0100c00eb9356c2a0646e0a7c5e3429c36080a675eb02950d280a4d98402912cf70a3ad034d8202830400) (_C 10 10 (_V 14 0x75b0aa948482b00f100abc69402ae3fc50a7c795029b03770a64b41029506940a4d6834a42428503770a0c5e342820200) (_E (_a _v4 _v6) 22 (_V 14 0x2d980ac49cf82b01a500ab85be42a0031d0a7c0ddc2992d040a541a5029306c70a3968344e7c28403770a0c5e342810200) (_J 29 (_C 16 1 (_V 12 0xc1f0aa810dc003b233420ac424e829f8e3c0a7413dc29c0d280a52d03486e02872c830a0826142810400) (_C 6 0 (_E (_a _v4 _v6) 42 (_V 13 0x9870ad33b802b208240a80132829f04f70a642480295034a0a502c38b43419dc28604f70a0c222c2810100) (_C 17 1 (_C 1 64 (_V 10 0x92a0c36043512340533022b241d011c041a0902) (_C 16 2 (_V 3 0x203701360107) (_C 10 31 (_V 9 0x1238c0370533071f011c0519060609050503) (_C 16 3 (_V 14 0x310002b9130e0ae01b042a00d1f13dc0a759c641a502945a0d06200a1c261c284670309710a0844b02810200) (_V 13 0x7400ae41b042a009940a7c1ca029d032d0a6c0e5029906940a516834e8180e5028309710a0837fc2810200))))) (_V 12 0x86e02b5020a0ad09e042a02c8a0a7decf029d06770a7086e029927780a50087028d39ab0a091ad42810c00))) (_V 13 0xdff0acc1d002b206c10a80265029f07280a740cb429b03940a641a502945a0d3a0603940a0c25c42820200))) (_C 1 32 (_V 10 0x12a02330131022e011f0132011b011a01110102) (_C 16 1 (_V 3 0x203401330107) (_C 8 0 (_E (_a _v4 _v6) 42 (_V 13 0x9870adb3b802b408240a80132829f04f70a7413dc29909200a540d282940b0e2d0d06770a18222c2810100) (_C 16 2 (_V 13 0x92482aa08d6a00eddaba42b60107780ed41b1829f09850ac8225829c09850a6841c8294e10d46b50a1d343c2820500) (_V 13 0x7400adc4f702b506c10a801dd829f05b20a74043c29c05b20a641a502945a0d3a0609710a082f842810200))) (_E (_a _v4 _v6) 43 (_V 13 0x9870ad824802b5cee00ad020902a004ca0a7c13dc29d04f70a640d282940b0e2d0d06770a18222c2810100) (_C 3 44 (_V 8 0x33705354034011e011d011b01190206) (_C 11 41 (_V 13 0x33b82b80d450ad80d682a0031d0a7c85e029e03770a740ddc29906940a5019dc2925a0d0cd80a08b0b42810200) (_E (_a _v4 _v6) 44 (_V 13 0xb6602b91a500ae04e7c2b72d040ad45be42a016bc0a7c0ddc29d03770a641a5029306c70a3968345e342810200) (_C 16 2 (_V 10 0x12a403a02390137041e0132011a020701020401) (_C 10 32 (_V 10 0x63b403a0535031f011e011d011b011902060305) (_C 16 3 (_V 14 0x310002bc130e0aec1b042a00d1f13dc0a799c759c641a502945a0d06200a1c261c28409710a0894202810200) (_V 13 0x7400af01b042a009940a7c1ca029e03940a740cb429b03940a641a502945a0d3a0609710a08549c2810200))))))))))))))))))) (_E (_a _v4 _v6) 21 (_V 12 0x20902aa09870aac132829f04f70a6419dc29609200a540d282940b0e2d0d04f70a0c222c2810100) (_C 13 19 (_V 14 0x15a60aa907202a954d60ab0e35829f1e980a783d302990d450a5841c8293e10d2a6b0a303d3028312d70a08fffc2810500) (_J 29 (_C 3 21 (_V 12 0x119e0ab41b042ab04ca0a7c225829b05690a641d6c2960ae80a540d282942d0d05690a0c20642820100) (_C 10 10 (_V 4 0x22e012d011f0105) (_E (_a _v4 _v6) 22 (_V 13 0x27442aa06200abc33b82ae031d0a7c1e7029d03770a641a502945a0d06770a100ddc28306610a0844b02810200) (_C 16 1 (_V 13 0xf03803b021c50abc60f82ae05790a7dd4c029d032d0a7041c8294e10d1e070a1c307c284287d0a086c342810500) (_E (_a _v4 _v6) 43 (_V 13 0x8240aa8261c2b1cee00ac0132829f04f70a642480295034a0a502c38b43419dc28604f70a0c222c2810100) (_C 16 2 (_V 12 0xd2b003b228860ac467d829f5c240a74058c29c0c1f0a6c4ef0294010e0a34695828730960a0881d82810600) (_V 13 0x6c10aa81d002b209940a7c1ca029d032d0a6c0e5029906940a516834e8180e5028309710a0837fc2810200))))))) (_C 10 10 (_V 13 0x1b042aa36ae0ab8802429f11930a7409c429c04f70a6c464c29912740a581a502945a0d1b570a1425c42820200) (_E (_a _v4 _v6) 22 (_V 13 0x17702aa04f70abc12402ae02820a7c0abc29d02af0a64079c296034a0a50b4340920284023d0a0822582810100) (_C 8 0 (_C 16 1 (_V 14 0x184d803b1a4100ac0bd1c2af35a40ab815e42ad035a0a7015e429a17060a5004ec28d309b0a1c6b4828438af0a08ad602810700) (_V 13 0x6c10aa81d002b113dc0ac01dd829f05b20a74043c29c05b20a641a502945a0d3a0609710a082f842810200)) (_C 10 11 (_C 11 21 (_V 12 0x12a04320a310730031f031e031d031906160212010e0505) (_V 14 0x6c102b2355a0ac4b9b02b031c30a7c0ddc29d17530a6c0ddc29906940a4d684568346ab428510320a081d6c2810200)) (_E (_a (_s _v4 _v3) _v5) 40 (_V 14 0x5d4c2aa072e0ac86a282b1021c0ab03ddc29f2f540a78299429d0a650a644ef0294010e0a28351428419430a0972e02810600) (_J 23 (_Z 23 48) (_C 11 20 (_V 4 0x233013201170112) (_C 16 1 (_V 15 0x2d2a05b3000ed069402b354d60ac4b8b029e13550ab44d5429a13af0a5c1a502935a0d2d980a1ca9ac28410050a0932002810200) (_C 3 44 (_V 8 0x33540340530011e011d011b01190206) (_C 16 2 (_V 13 0x1b042aac4000ad8261c2b509940a7c4f7029e671d671906940a516834188028709710a0894202810200) (_V 13 0x6c10aa81d002b609940a7c1ca029e03940a740cb429b03940a641a502945a0d3a0609710a08549c2810200)))))))))))))))))))))))) 33 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h12.1⟩,⟨h12.2,h13.1⟩⟩⟩,⟨⟨⟨h13.2,h16.1⟩,⟨h16.2,h17⟩⟩,⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩⟩⟩,⟨⟨⟨h20.1,⟨h20.2,h27.1⟩⟩,⟨⟨h27.2,h28⟩,⟨h29,h3⟩⟩⟩,⟨⟨⟨h30,h31⟩,⟨h32,h33.1⟩⟩,⟨⟨h33.2,h34⟩,⟨h35,h36⟩⟩⟩⟩⟩,⟨⟨⟨⟨h4,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal169
