import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqfe8_0:_F:=(_p (_s _v0 (_m 8 _v1)))
private abbrev _cqfe8_1:_F:=(_p (_s (_a (_n 7) (_m 8 _v1)) _v0))
private abbrev _cqfe8_2:_F:=(_p (_s _v10 (_m 2 _v9)))
private abbrev _cqfe8_3:_F:=(_p (_s (_a (_n 1) (_m 2 _v9)) _v10))
private abbrev _cqfe8_4:_F:=(_p (_s (_a (_s (_s (_m 2 _v2) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7))
private abbrev _cqfe8_5:_F:=(_p (_a _v14 _v6))
private abbrev _cqfe8_6:_F:=(_p (_s _v6 _v7))
private abbrev _cqfe8_7:_F:=(_p (_s (_s _v3 _v4) (_m 2 _v12)))
private abbrev _cqfe8_8:_F:=(_p (_g (_s (_s _v3 _v4) (_m 2 _v12))))
private abbrev _cqfe8_9:_F:=(_p (_s (_n 1) _v4))
private abbrev _cqfe8_10:_F:=(_p (_a _v13 (_n 1)))
private abbrev _cqfe8_11:_F:=(_p (_s _v0 (_n 4)))
private abbrev _cqfe8_12:_F:=(_p (_s _v0 (_m 4 _v11)))
private abbrev _cqfe8_13:_F:=(_p (_g (_s _v0 (_m 4 _v11))))
private abbrev _cqfe8_14:_F:=(_p (_s (_a (_s (_s (_m 1 _v15) _v17) _v2) _v3) _v5))
private abbrev _cqfe8_15:_F:=(_p (_g (_s (_a (_s (_s (_m 1 _v15) _v17) _v2) _v3) _v5)))
private abbrev _cqfe8_16:_F:=(_p (_s (_a _v13 _v15) (_m 2 _v16)))
private abbrev _cqfe8_17:_F:=(_p (_s _v15 (_m 2 _v16)))
private abbrev _cqfe8_18:_F:=(_p (_a (_s (_n 1) _v15) (_m 2 _v16)))
private abbrev _cqfe8_19:_F:=(_al (_p (_s _v4 (_n 1))) (_al (_p (_s _v6 (_n 1))) (_al (_p (_s (_n 1) _v10)) (_al (_p (_s _v10 (_n 3))) (_p (_s _v14 (_n 2)))))))
private abbrev _cqfe8_20:_F:=(_al (_p (_g _v4)) (_al (_p (_s (_n 2) _v3)) (_al (_p (_s _v10 (_n 2))) (_al (_bo (_p (_s _v6 (_n 1))) (_p (_g _v10))) (_p (_s _v14 (_n 2)))))))
private abbrev _cqfe8_21:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 24 _v2) (_m 6 _v3)) (_m (-6) _v4)) (_m (-14) _v5)) (_m (-4) _v0)) (_m 56 _v6)) (_m (-15) _v7)) (_m (-39) _v8)) (_m 4 (_m 1 _v13))) (_m 3 (_m 2 _v9))) (_m 4 (_m 8 _v1))) (_m 2 _v14))))
private abbrev _cqfe8_22:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 22 _v2) (_m 11 _v3)) (_m 2 _v4)) (_m (-14) _v5)) (_m (-8) _v0)) (_m 56 _v6)) (_m (-11) _v7)) (_m (-44) _v8)) (_m 8 (_m 1 _v13))) (_m 4 (_m 2 _v9))) (_m 7 (_m 8 _v1))) (_m 3 _v14))))
private abbrev _cqfe8_23:_F:=(_al (_p (_g _v8)) (_p (_s _v4 (_n 1))))
private abbrev _cqfe8_24:_F:=(_al (_p (_s (_n 2) _v3)) (_al (_p (_g _v4)) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s _v6 (_n 1))) (_p (_s _v14 (_n 3)))))))
private abbrev _cqfe8_25:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v5))))
private abbrev _cqfe8_26:_F:=(_al (_p (_a (_s (_a (_m 1 _v13) _v2) _v3) _v5)) (_p (_s (_a (_s (_m 1 _v13) _v2) _v3) _v5)))
private abbrev _cqfe8_27:_F:=(_al (_p (_s _v2 (_n 1))) (_al (_p (_s (_n (-1)) _v2)) (_al (_p (_s _v3 (_n 2))) (_al (_p (_g _v3)) (_al (_p (_s _v5 (_n 1))) (_al (_p (_s (_n (-1)) _v5)) (_al (_p (_s _v6 (_n 1))) (_p (_s _v14 (_n 2))))))))))
private abbrev _cqfe8_28:_F:=(_al (_p (_s (_a _v5 _v3) (_m 2 _v0))) (_p (_s (_a _v3 _v6) (_m 2 _v0))))
private abbrev _cqfe8_29:_F:=(_al (_p (_s (_a _v3 _v6) _v5)) (_bo (_p (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)) (_p (_s (_a (_a (_g _v5) (_m 2 _v0)) _v10) _v3))))
private abbrev _cqfe8_30:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v0) (_m 4 _v3)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v5)))
private abbrev _cqfe8_31:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10))))
section ProofsTLocalF2Nosingle73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGp (ng73:g=4→e=1) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-4*w-2*g+12*i-2*b-11*v+1*(a-a%2)+3*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0≤ i := by omega
 have h2: 0≤ b := by omega
 have h5: 0≤ e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h13: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h19: 0≤ g ∧ 0≤ -(g) := by omega
 have h20: 0≤ r+i-w := by omega
 by_contra! neg73
 have bad: 0≤ -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 exact _go 12 (_B 5 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_B 4 (_L r) (_L e)))) (_B 8 (_B 6 (_L w) (_B 7 (_L i) (_L b))) (_B 9 (_L v) (_B 10 (_L (a/2)) (_L a))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v2) (_m 3 _v3)) (_m 1 _v4)) (_m (-4) _v5)) (_m (-2) _v0)) (_m 12 _v6)) (_m (-2) _v7)) (_m (-11) _v8)) (_m 1 (_m 2 _v9))) (_m 3 (_m 8 _v1)))))) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqfe8_0))) (_B 6 (_B 5 (_L _cqfe8_1) (_L _cqfe8_2)) (_B 7 (_L _cqfe8_3) (_L (_p _v0))))) (_B 12 (_B 10 (_B 9 (_L (_p (_g _v0))) (_L (_p _v7))) (_B 11 (_L (_p (_s (_a _v3 _v6) _v5))) (_L (_p _v4)))) (_B 14 (_B 13 (_L (_p _v3)) (_L (_p (_a _v2 _v6)))) (_B 15 (_L _cqfe8_4) (_B 16 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x20f01060102) (_C 1 (-1) (_V 3 0x81001070104) (_V 11 0x6010080f0b0e020d070c040b050a0309080808010400))) 15 ⟨⟨⟨⟨bad,h0⟩,⟨h10,h13.1⟩⟩,⟨⟨h13.2,h14.1⟩,⟨h14.2,h19.1⟩⟩⟩,⟨⟨⟨h19.2,h2⟩,⟨h20,h5⟩⟩,⟨⟨h7,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0≤ i := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h5: 0≤ e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h21: 0≤ g-4 := by omega
 have h24: 0≤ r-g := by omega
 have h27: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r := by omega
 have ng: 0≤ g-5 ∨ 0≤ e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0≤ -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain h27|h27:=h27;linarith only[bad,h0,h2,h24,h27,h3,h5,h9,hh0,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];linarith only[bad,h0,h13,h14,h15,h2,h24,h27,h3,h5,h9,hh4];linarith only[bad,h0,h15,h2,h24,h27,h3,h9,hh1,ng]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h4: 0≤ 1-i-v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h21: 0≤ g-4 := by omega
 have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
 have h27: 0≤ -v ∨ 0≤ r-2 := by omega
 have ng: 0≤ g-5 ∨ 0≤ e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0≤ -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];obtain hh5|hh5:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh4,hh5];obtain hh6|hh6:=lt_or_ge (g/4) 4;linarith only[bad,h0,h13,h2,h24,h5,h7,h8,h9,hh0,hh5,hh6];obtain hh7|hh7:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh6,hh7];linarith only[bad,h0,h14,h2,h24,h5,h7,h8,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh4];obtain hh6|hh6:=lt_or_ge k 1;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h12,h2,h24,h3,h9,hh4,hh6,hh7,ng];obtain hh8|hh8:=lt_or_ge k 0;linarith only[h12,h2,h24,h3,h4,h9,hh4,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h1,h13,h24,h4,h9,hh0,hh1,hh7,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh9];linarith only[bad,h1,h14,h24,h4,h9,hh0,hh10,hh7,hh8,ng];obtain h27|h27:=h27;obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h13,h24,h27,h9,hh0,hh1,hh6,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];linarith only[bad,h0,h1,h14,h24,h27,h9,hh0,hh6,hh9,ng];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h27,h6,hh8];obtain hh9|hh9:=lt_or_ge g 5
 linarith only[bad,h0,h12,h2,h24,h9,hh0,hh1,hh6,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[bad,h0,h12,h14,h2,h24,h9,hh0,hh11,hh6,hh8,ng]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h4: 0≤ 1-i-v := by omega
 have h5: 0≤ e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
 have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h21: 0≤ g-4 := by omega
 have h22: 0≤ z ∧ 0≤ -(z) := by omega
 have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
 have h25: 0≤ 2*r+i-4*v-w := by omega
 have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
 have ng: 0≤ g-5 ∨ 0≤ e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0≤ -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain hh2|hh2:=lt_or_ge r 3;linarith only[h10,h21,h24,h25,h3,h4,hh2];rcases ng with ng|ng;obtain hh6|hh6:=lt_or_ge (g/4) 2;linarith only[h13,hh6,ng];obtain hh7|hh7:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh6,hh7];linarith only[bad,h0,h10,h14,h2,h24,h25,h3,h5,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge (u/2) 2;linarith only[bad,h0,h10,h11,h17,h19,h2,h21,h24,h3,h9,hh0,hh1,hh4,ng];obtain hh5|hh5:=lt_or_ge w 5;linarith only[bad,h0,h10,h17,h19,h2,h21,h22,h24,h9,hh0,hh1,hh4,hh5,ng];obtain hh6|hh6:=lt_or_ge k 3;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge k 2;linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh8];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h13,h15,h24,h26,h4,h9,hh1,hh2,hh7,hh8,hh9,ng];linarith only[bad,h10,h13,h14,h2,h24,h3,h4,h9,hh0,hh6,hh9,ng];obtain hh7|hh7:=lt_or_ge (u/2) 3;obtain hh8|hh8:=lt_or_ge v 1;obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h24,hh0,hh1,hh6,hh7,hh8,hh9,ng];linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h24,h3,h9,hh0,hh7,hh9,ng];linarith only[bad,h0,h10,h11,h17,h19,h2,h24,h25,h9,hh0,hh1,hh7,hh8,ng];obtain hh8|hh8:=lt_or_ge w 6
 linarith only[bad,h0,h1,h10,h17,h19,h22,h24,h25,hh0,hh1,hh2,hh7,hh8,ng];obtain hh9|hh9:=lt_or_ge g 5;obtain h27|h27:=h27;linarith only[bad,h1,h17,h19,h22,h26,h27,hh0,hh1,hh6,hh7,hh8,hh9,ng];obtain hh11|hh11:=lt_or_ge i 1;linarith only[h24,h26,h27,hh11,hh8,hh9,ng];linarith only[bad,h1,h15,h24,h25,h27,h4,hh1,hh11,hh6,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[bad,h0,h10,h14,h2,h24,h26,h3,h9,hh0,hh11,ng]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Nosingle73

section ProofsTLocalF2Final73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGn (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 22*k+11*r-9*e-14*w-8*g+56*i-11*b-44*v+8*D+4*(a-a%2)+7*(g-g%8)+11*(if 0<g then e else 0)+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h18: 0≤ D+1 := by omega
 have h19: 0≤ g ∧ 0≤ -(g) := by omega
 have h20: 0≤ r+i-w := by omega
 have h22: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
 have h24: 0≤ 1*D+k-r+w ∨ 0≤ 1*D-k+r-w := by omega
 have my0: 0≤ y+i := by exact mi0
 have my4: 0≤ k-1 ∨ 0≤ -1-k ∨ 0≤ r-2 ∨ 0≤ -r ∨ 0≤ w-1 ∨ 0≤ -1-w ∨ 0≤ i-1 ∨ 0≤ y-2 := by clear * - mi4 g0 ii;omega
 by_contra! neg73
 have bad: 0≤ -1-((22)*k+(11)*r+(-9)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 exact _go 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 14 (_L D) (_L y))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 22 _v2) (_m 11 _v3)) (_m (-9) _v4)) (_m (-14) _v5)) (_m (-8) _v0)) (_m 56 _v6)) (_m (-11) _v7)) (_m (-44) _v8)) (_m 8 (_m 1 _v13))) (_m 4 (_m 2 _v9))) (_m 7 (_m 8 _v1))) (_m 3 _v14))))) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfe8_7)) (_B 6 (_L _cqfe8_8) (_L _cqfe8_0)))) (_B 10 (_B 8 (_L _cqfe8_1) (_B 9 (_L _cqfe8_2) (_L _cqfe8_3))) (_B 12 (_B 11 (_L _cqfe8_10) (_L (_p _v0))) (_B 13 (_L (_p (_g _v0))) (_L (_p _v7)))))) (_B 21 (_B 17 (_B 15 (_L (_p (_s (_a _v3 _v6) _v5))) (_B 16 (_L _cqfe8_25) (_L _cqfe8_26))) (_B 19 (_B 18 (_L (_p _v8)) (_L _cqfe8_9)) (_B 20 (_L (_p _v3)) (_L (_p (_a _v2 _v6)))))) (_B 25 (_B 23 (_B 22 (_L _cqfe8_4) (_L _cqfe8_5)) (_B 24 (_L _cqfe8_27) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21801090103) (_C 1 (-1) (_V 3 0x819010b0107) (_J 15 (_C 12 (-1) (_V 4 0x21a011301120105) (_J 16 (_C 2 0 (_V 14 0x3160a1b121a381908180c15041108100a0e010d080c090407010100) (_C 12 0 (_V 14 0x316061c0e1b381908180c1208102c0f160e080c03050b0214010100) (_V 12 0x316101c381908180b150112030e080c080a080411010100))) (_J 23 (_V 13 0x1817031638190818031509120810200f030e080c080221010100) (_J 23 (_V 13 0x11170316101a381908180b15141401120310080c050a08040100) (_J 23 (_V 13 0x9170316381908180c15091204110210010d080c060a11010100) (_J 23 (_V 14 0x6170316121a38190818061512140810140f080c090405020c010100) (_J 23 (_V 13 0xc170316381908180f15091210110810030e040d080c05010100) (_J 23 (_V 14 0xc170316121a38190818181402102c0f080c060a09040b0212010100) (_J 23 (_V 13 0x11170316101a381908180b15031401120310080c050a08040100) (_V 13 0x317101a381908180b15031401120310080c050a080414010100)))))))))) (_V 11 0x316381908180b150912031a0b0f080c080a14010100)))) 24 ⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11.1⟩,⟨h11.2,h13.1⟩⟩⟩,⟨⟨h13.2,⟨h14.1,h14.2⟩⟩,⟨⟨h18,h19.1⟩,⟨h19.2,h2⟩⟩⟩⟩,⟨⟨⟨h20,⟨h22,h24⟩⟩,⟨⟨h3,h6⟩,⟨h7,h8⟩⟩⟩,⟨⟨⟨h9,my0⟩,⟨my4,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
 have h18: 0≤ D+u-2*(u/2) := by omega
 have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h20: 0≤ D+1 := by omega
 have h21: 0≤ g-4 := by omega
 have h22: 0≤ z ∧ 0≤ -(z) := by omega
 have h23: 0≤ -v ∨ 0≤ e-1 := by omega
 have h24: 0≤ r-g := by omega
 have h25: 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
 have h27: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r := by omega
 have h28: 0≤ 2*r+i-w := by omega
 have my0: 0≤ y+i := by exact mi0
 have my3: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0≤ -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 exact _go 13 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqfe8_22) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 4 (_L (_p _v10)) (_B 5 (_L (_p _v17)) (_L _cqfe8_7)))) (_B 9 (_B 7 (_L _cqfe8_8) (_B 8 (_L _cqfe8_12) (_L _cqfe8_13))) (_B 10 (_L _cqfe8_0) (_B 11 (_L _cqfe8_1) (_L _cqfe8_2))))) (_B 18 (_B 15 (_B 13 (_L _cqfe8_3) (_B 14 (_L _cqfe8_14) (_L _cqfe8_15))) (_B 16 (_L _cqfe8_16) (_B 17 (_L _cqfe8_17) (_L _cqfe8_18)))) (_B 21 (_B 19 (_L (_p _v7)) (_B 20 (_L _cqfe8_10) (_L _cqfe8_11))) (_B 22 (_L (_p _v17)) (_B 23 (_L (_p (_g _v17))) (_L _cqfe8_23)))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_p (_s _v3 _v0))) (_B 26 (_L _cqfe8_28) (_L _cqfe8_29))) (_B 28 (_L (_p (_s (_a (_m 2 _v3) _v6) _v5))) (_B 29 (_L (_p _v8)) (_L (_p _v4))))) (_B 33 (_B 31 (_L _cqfe8_9) (_B 32 (_L _cqfe8_4) (_L _cqfe8_5))) (_B 34 (_L _cqfe8_19) (_B 35 (_L _0) (_L _0))))) (_B 42 (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x222010c0103) (_C 1 (-1) (_V 3 0x8230114010a) (_J 26 (_J 25 (_C 6 0 (_C 5 3 (_V 11 0x3200e25382308220b1f021d0b190e14081314010100) (_C 3 4 (_C 16 0 (_V 10 0x427022603250324011f041c01120211020d0204) (_J 23 (_V 16 0x3201027042638230822071f021d131a041910170816080f080e040209010100) (_C 12 1 (_V 5 0x228011e011801140106) (_V 4 0x228012601170105)))) (_C 0 4 (_V 11 0x32008270826382308220b1f021d031a081311010100) (_C 11 1 (_V 3 0x42801270108) (_C 1 0 (_V 4 0x8290428010a0107) (_V 10 0x320382908220b1f021d071a041908130d010100)))))) (_V 10 0x3201124382308220b1f021d031a081808130100)) (_V 11 0x320382308220b1f021d031a08190814081309010100)) (_C 6 0 (_C 5 3 (_V 12 0x3200e26382308220b1f021d0b1a0e1408130b0314010100) (_C 16 0 (_C 0 4 (_V 16 0x62010282c271b2670231022211f041d2c1c10130b121611160d160407010200) (_V 17 0x3c8038a0e09c04602a32822451f0a1d381c1b1a28130e121c111c0d1c041b033a010500)) (_C 15 2 (_V 16 0x3200a281027382308220c1f021d041c091801140112080f020d020411010100) (_C 2 2 (_V 10 0x32901280325011f041c0118011601140112010e) (_J 23 (_C 5 5 (_V 14 0x3200b2a162938230222021d03240e182c170813030c0b022a010100) (_C 11 1 (_C 2 3 (_C 3 4 (_C 9 0 (_V 6 0x12a022e012d01240218010c) (_J 33 (_C 12 1 (_V 5 0x22f011e011801140106) (_V 4 0x121022f012d0105)) (_J 33 (_Z 37 33) (_J 33 (_V 3 0x121022e010b) (_J 33 (_V 9 0x1210325012d022c011f041c011a02140112) (_V 13 0x321082e062c38230e1f021d0c1c0b180314081303120e010100)))))) (_V 13 0x320012a0f2d402b38230b1f021d04240813040c100814010100)) (_C 16 3 (_V 18 0x320142d202c2c2b3823021d042405182c1708130a110a0d040c0b080a040b022a010100) (_V 18 0x320102d3c2b3823071f021d0b1b0424011810170816080f080e040c0f08040211010100))) (_C 1 0 (_V 4 0x82c042b010a0107) (_V 11 0x320382c02220b1f021d03240e180813030c14010100)))) (_C 12 1 (_V 5 0x22a011e011801140106) (_C 0 4 (_V 13 0x3200e2b1c2a382302220b1f032410170813030c0e0514010100) (_C 11 1 (_V 3 0x42c012b0108) (_C 12 3 (_V 6 0x22d042c011e011801070106) (_V 13 0x3200e2d02220b1f0324071809170813030c070a070514010100)))))))))) (_V 11 0x3201425382302220b1f021d03240e180813030c0100))))) 34 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,⟨h13.1,h13.2⟩⟩,⟨h14.1,⟨h14.2,h15.1⟩⟩⟩⟩,⟨⟨⟨h15.2,⟨h17.1,h17.2⟩⟩,⟨h18,⟨h19.1,h19.2⟩⟩⟩,⟨⟨h2,⟨h20,h21⟩⟩,⟨h22.1,⟨h22.2,h23⟩⟩⟩⟩⟩,⟨⟨⟨⟨h24,⟨h25,h27⟩⟩,⟨h28,⟨h3,h5⟩⟩⟩,⟨⟨h6,⟨h9,my0⟩⟩,⟨my3,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0: 0≤ i := by omega
 have h5: 0≤ e := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h21: 0≤ g-4 := by omega
 have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
 have h29: 0≤ r+i-g+1*D := by omega
 have my0: 0≤ y+i := by exact mi0
 by_contra! neg73
 have bad: 0≤ -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 exact _go 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L (0:ℤ))) (_B 14 (_L D) (_L y))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqfe8_22) (_L (_p _v6))) (_B 3 (_L (_p _v10)) (_L _cqfe8_0))) (_B 6 (_B 5 (_L _cqfe8_1) (_L _cqfe8_2)) (_B 7 (_L _cqfe8_3) (_L _cqfe8_11)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a (_s _v2 _v3) _v5))) (_L (_p (_g (_a (_s _v2 _v3) _v5))))) (_B 11 (_L (_p (_a (_s (_a _v3 _v6) _v0) (_m 1 _v13)))) (_L (_p _v4)))) (_B 14 (_B 13 (_L (_p (_a _v2 _v6))) (_L _cqfe8_4)) (_B 15 (_L _cqfe8_5) (_B 16 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x20f01060102) (_C 1 (-1) (_V 3 0x81001070104) (_V 10 0x30e3810080f0b0d030c020b080a030909010100))) 15 ⟨⟨⟨⟨bad,h0⟩,⟨h10,h14.1⟩⟩,⟨⟨h14.2,h15.1⟩,⟨h15.2,h21⟩⟩⟩,⟨⟨⟨h24.1,h24.2⟩,⟨h29,h5⟩⟩,⟨⟨h8,h9⟩,⟨my0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h4: 0≤ 1-i-v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
 have h18: 0≤ D+u-2*(u/2) := by omega
 have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h20: 0≤ D+1 := by omega
 have h21: 0≤ g-4 := by omega
 have h22: 0≤ z ∧ 0≤ -(z) := by omega
 have h23: 0≤ -v ∨ 0≤ e-1 := by omega
 have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
 have h25: 0≤ 2*r+i-4*v-w := by omega
 have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
 have my0: 0≤ y+i := by exact mi0
 have my1: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0≤ 2-r ∨ 0≤ -e ∨ 0≤ a-1 ∨ 0≤ i-1 ∨ 0≤ y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0≤ -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 exact _go 14 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqfe8_22) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 5 (_B 4 (_L (_p _v10)) (_L (_p _v17))) (_B 6 (_L _cqfe8_7) (_L _cqfe8_8)))) (_B 11 (_B 9 (_B 8 (_L _cqfe8_12) (_L _cqfe8_13)) (_B 10 (_L _cqfe8_0) (_L _cqfe8_1))) (_B 13 (_B 12 (_L _cqfe8_2) (_L _cqfe8_3)) (_B 14 (_L _cqfe8_14) (_L _cqfe8_15))))) (_B 22 (_B 18 (_B 16 (_L _cqfe8_16) (_B 17 (_L _cqfe8_17) (_L _cqfe8_18))) (_B 20 (_B 19 (_L (_p _v7)) (_L _cqfe8_10)) (_B 21 (_L _cqfe8_11) (_L (_p _v17))))) (_B 26 (_B 24 (_B 23 (_L (_p (_g _v17))) (_L _cqfe8_23)) (_B 25 (_L (_p (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3))) (_L (_p (_g (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)))))) (_B 28 (_B 27 (_L (_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5))) (_L _cqfe8_30)) (_B 29 (_L _cqfe8_31) (_L (_p _v8))))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L (_p (_s (_s (_n 1) _v6) _v8))) (_B 32 (_L (_p _v4)) (_L _cqfe8_9))) (_B 35 (_B 34 (_L _cqfe8_4) (_L _cqfe8_5)) (_B 36 (_L _cqfe8_20) (_L _cqfe8_24)))) (_B 41 (_B 39 (_B 38 (_L _cqfe8_19) (_L _0)) (_B 40 (_L _0) (_L _0))) (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))))) (_B 52 (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0)))) (_B 56 (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0))) (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x226010c0103) (_C 1 (-1) (_V 3 0x8270114010a) (_C 3 2 (_V 7 0x328011e051d011a011802140103) (_C 12 1 (_J 35 (_V 4 0x123022901280106) (_J 35 (_Z 40 35) (_J 35 (_V 13 0x152303222c2938270b210c20041b11180a140813040c16060100) (_J 35 (_C 11 1 (_V 14 0x32a14230322382b04291028382708260b21031908130e0802060100) (_V 10 0x82b06290320011e051d011a0118020703060103)) (_C 6 0 (_J 36 (_Z 40 36) (_J 36 (_V 4 0x124022901280106) (_J 36 (_V 8 0x524052a12290720011b051806140906) (_J 36 (_Z 42 36) (_C 2 2 (_V 11 0x22b032a022901210120041d01180214011201060103) (_C 0 4 (_C 5 5 (_J 28 (_V 15 0x324162b04290928122d382708262c1c04180813020604030b022d010100) (_V 7 0x229012d0120011c011802140106)) (_V 7 0x42c052a0829052d0220011b0406)) (_V 8 0x62c052a12290720011b051809060503))))))) (_C 11 1 (_V 14 0x323382b172a04291028382702260b2103190813030c0e0802060100) (_V 10 0x82b06290320011e051d011a0118020703060103))))))) (_C 16 0 (_J 35 (_C 12 2 (_V 18 0x34230922742b502aa82718263521501d33184e14181314122811280d3a06280433030300) (_V 18 0x9220e2b1c2aa827182628210d1f1c1d0c18181307120e110e0d07050e040c0327010300)) (_J 35 (_Z 40 35) (_J 35 (_V 17 0xbc8c3c88e0a804602a745210a1f381d1b180e1428130e121c111c0d140c1c043a010500) (_J 35 (_V 18 0x272309221c2a0e29a827182628210d1f1c1d0c18181307120e110e0d07050e040c030300) (_V 17 0x3c8ce0a804602a7282645210a1f381d1b180e1428130e121c111c0d1c041b0349010500))))) (_C 2 2 (_C 5 4 (_V 17 0x3220f2c082b102a1e29382708260b21111f04180816080f080e0f05040314010100) (_C 6 0 (_V 6 0x32d012c022b0121041d0112) (_C 11 1 (_V 14 0x322382e142d1c29382702260b21101f03190813030c0e080e050100) (_V 15 0x322542e1c2b08261921021f161e4e1d0b1808130e12070a15070b030100)))) (_J 23 (_C 0 4 (_C 5 5 (_V 14 0x322082c162b16290e2d382708260d1f2c1708130b050b022a010100) (_C 6 0 (_C 2 3 (_J 37 (_V 13 0x11250322102c1e29012d38270b2104190813040c0f0514010100) (_J 37 (_Z 46 37) (_J 37 (_V 7 0x125022c0229012d011f01190105) (_J 37 (_V 14 0xf2503221c2f162e38271921021f381d0b180e1408130e12040c0100) (_C 9 0 (_V 8 0x22c02290230012d011f0119010c0105) (_V 14 0x325082c16290830062f38270e210d1f0c1d081303120b050e010100)))))) (_V 15 0x322182c0e29162f38270d1f021b04192c170813040c07050b0220010100)) (_V 15 0x322102c022b1e29162e38270a21111f041904170813040c0f0501020100))) (_C 11 1 (_V 3 0x12c042d0108) (_C 1 0 (_V 4 0x82e042d010a0107) (_C 0 10 (_V 13 0x9220e2fa82e18262121061f381d0e1a0518181305032e010300) (_C 5 14 (_V 12 0x3220e300e2f382e08260b21021f0b1808130b0314010100) (_C 3 7 (_V 13 0x32221310d30382e08260b21021f501d141a0418081304030100) (_C 2 7 (_V 14 0x6221a320c31702e10262321041f381d011a081810130d1208030200) (_C 16 7 (_C 0 12 (_V 16 0x322083416331b32382e08260321021f201708130b110b0d0b04080224010100) (_V 17 0x3c8838d0e0cc04602ae282645210a1f381d1b1828130e121c111c0d1c041b033a010500)) (_C 5 16 (_V 17 0x3220f3410330731382e08260721021f041a04180816080f080e0403040218010100) (_C 3 8 (_V 14 0x3224d3518341632382e0826021f7c1d2a1a0418081304030b020100) (_C 0 12 (_V 17 0x92230362f350433a82e2021061f0c19041702161613020f020e0c0c01023e010300) (_C 11 3 (_V 3 0x43701360108) (_C 1 1 (_V 4 0x8380437010a0107) (_C 0 22 (_V 13 0x9220e39a83818262121061f381d0e1a0518181305032e010300) (_C 11 5 (_V 3 0x43a01390108) (_C 16 15 (_V 18 0xf22383bc43a282645210a1f381d1b1828130e121c111c0d230a31071c041b033a010500) (_V 17 0x18221c3b40265121101fa81d311a04180e1632130e0f0e0e380a040307027d010800))))))))))))))))) (_C 0 4 (_V 13 0x3220e2c1c29382702260b21031910170813030c0e0514010100) (_C 11 1 (_V 3 0x42d012c0108) (_C 6 0 (_C 1 0 (_V 4 0x42d082f010a0107) (_C 5 14 (_V 12 0x488854c005402af30264221071b26181a173013260355010600) (_J 35 (_Z 23 35) (_J 35 (_V 7 0x6230330052e011b021802170203) (_J 35 (_C 9 0 (_V 3 0x1230231010c) (_C 11 3 (_V 13 0xac8c6c8aa0c920c407e02af63210e1b2b182e1748132a086e010900) (_V 13 0x2b231b225432483163210e1b2b182e1748133f0a15076e010900))) (_J 35 (_Z 46 35) (_C 11 3 (_V 13 0x6c8ea0c407e02af482663210e1b2b182e1748132a082b0389010900) (_C 1 1 (_V 4 0x8320431010a0107) (_V 12 0x1b23a832482663210e1b2b182e1748132a0a2b0389010900))))))))) (_C 1 0 (_V 4 0x42d082f010a0107) (_C 5 19 (_V 13 0x6220730702f212e102616211c1d071a08180417101308030200) (_C 12 4 (_V 7 0x43101300220011e051d011a0206) (_V 14 0x6220e31212e102616211c1d071a01180b1710130e0a070501030200)))))))))))))) 38 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11⟩,⟨h12.1,h12.2⟩⟩⟩,⟨⟨⟨h13.1,h13.2⟩,⟨h14.1,h14.2⟩⟩,⟨⟨h15.1,h15.2⟩,⟨h17.1,h17.2⟩⟩⟩⟩,⟨⟨⟨h18,⟨h19.1,h19.2⟩⟩,⟨⟨h2,h20⟩,⟨h21,h22.1⟩⟩⟩,⟨⟨⟨h22.2,h23⟩,⟨h24.1,h24.2⟩⟩,⟨⟨h25,h26⟩,⟨h27,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h4,⟨h5,h6⟩⟩,⟨⟨h9,my0⟩,⟨my1,my2⟩⟩⟩,⟨⟨⟨my3,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final73

section ProofsTLocalShort72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalShort72

section ProofsTLocalF2Wide73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGq (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 24*k+6*r-6*e-14*w-4*g+56*i-15*b-39*v+4*D+3*(a-a%2)+4*(g-g%8)+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h3: 0≤ v := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h18: 0≤ D+1 := by omega
 have h19: 0≤ g ∧ 0≤ -(g) := by omega
 have h20: 0≤ r+i-w := by omega
 have h22: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
 have h24: 0≤ 1*D+k-r+w ∨ 0≤ 1*D-k+r-w := by omega
 have my0: 0≤ y+i := by exact mi0
 have my4: 0≤ k-1 ∨ 0≤ -1-k ∨ 0≤ r-2 ∨ 0≤ -r ∨ 0≤ w-1 ∨ 0≤ -1-w ∨ 0≤ i-1 ∨ 0≤ y-2 := by clear * - mi4 g0 ii;omega
 by_contra! neg73
 have bad: 0≤ -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 exact _go 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 14 (_L D) (_L y))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqfe8_21) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfe8_7)) (_B 6 (_L _cqfe8_8) (_L _cqfe8_0)))) (_B 10 (_B 8 (_L _cqfe8_1) (_B 9 (_L _cqfe8_2) (_L _cqfe8_3))) (_B 12 (_B 11 (_L _cqfe8_10) (_L (_p _v0))) (_B 13 (_L (_p (_g _v0))) (_L (_p (_s (_a _v3 _v6) _v5))))))) (_B 21 (_B 17 (_B 15 (_L _cqfe8_25) (_B 16 (_L _cqfe8_26) (_L (_p _v8)))) (_B 19 (_B 18 (_L _cqfe8_9) (_L (_p _v3))) (_B 20 (_L (_p (_a _v2 _v6))) (_L _cqfe8_4)))) (_B 24 (_B 22 (_L _cqfe8_5) (_B 23 (_L _cqfe8_27) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21701090103) (_C 1 (-1) (_V 3 0x818010b0107) (_C 12 (-1) (_V 4 0x219011201110105) (_J 15 (_J 14 (_C 2 0 (_V 14 0x215081a0c19201806170e141110040f040d040c0604010207010100) (_C 12 0 (_V 14 0x215101b141a201806170e11040f270e120d040c08050f0215010100) (_V 14 0x215081b201806170c1402110910020d040c040a040403020d010100))) (_V 13 0x81580181817271402131811100f211a280e100c15024c010400)) (_J 22 (_V 14 0x221608150e198018181727141111100f010d100c070415024d010400) (_J 22 (_V 13 0xf1602150c19201806170e140b131110040c040a060401020100) (_J 22 (_V 13 0xe16061560181217261412112310040f0c0c080a070229010300) (_J 22 (_V 14 0x1116081530198018181727142213100f010d100c180415022b010400) (_J 22 (_V 13 0x6160215201806170e1406111110040f020d040c010209010100) (_J 22 (_V 13 0x1116081530198018181727141213100c100a180415023c010400) (_J 22 (_V 14 0x291606151c1960181217261404112310040f0c0c080a0e0407020300) (_V 14 0x2160419201806170a14081304110110040f040c020405020d010100)))))))))))) 23 ⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11.1⟩,⟨h11.2,h13.1⟩⟩⟩,⟨⟨h13.2,⟨h14.1,h14.2⟩⟩,⟨⟨h18,h19.1⟩,⟨h19.2,h20⟩⟩⟩⟩,⟨⟨⟨h22,⟨h24,h3⟩⟩,⟨⟨h6,h7⟩,⟨h8,h9⟩⟩⟩,⟨⟨my0,⟨my4,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
 have h18: 0≤ D+u-2*(u/2) := by omega
 have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h20: 0≤ D+1 := by omega
 have h21: 0≤ g-4 := by omega
 have h22: 0≤ z ∧ 0≤ -(z) := by omega
 have h23: 0≤ -v ∨ 0≤ e-1 := by omega
 have h24: 0≤ r-g := by omega
 have h25: 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
 have h27: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r := by omega
 have h28: 0≤ 2*r+i-w := by omega
 have my0: 0≤ y+i := by exact mi0
 have my1: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0≤ 2-r ∨ 0≤ -e ∨ 0≤ a-1 ∨ 0≤ i-1 ∨ 0≤ y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0≤ -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 exact _go 14 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqfe8_21) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 4 (_L (_p _v10)) (_B 5 (_L (_p _v17)) (_L _cqfe8_7)))) (_B 9 (_B 7 (_L _cqfe8_8) (_B 8 (_L _cqfe8_12) (_L _cqfe8_13))) (_B 10 (_L _cqfe8_0) (_B 11 (_L _cqfe8_1) (_L _cqfe8_2))))) (_B 18 (_B 15 (_B 13 (_L _cqfe8_3) (_B 14 (_L _cqfe8_14) (_L _cqfe8_15))) (_B 16 (_L _cqfe8_16) (_B 17 (_L _cqfe8_17) (_L _cqfe8_18)))) (_B 21 (_B 19 (_L (_p _v7)) (_B 20 (_L _cqfe8_10) (_L _cqfe8_11))) (_B 23 (_B 22 (_L (_p _v17)) (_L (_p (_g _v17)))) (_B 24 (_L _cqfe8_23) (_L (_p (_s _v3 _v0)))))))) (_B 38 (_B 31 (_B 28 (_B 26 (_L _cqfe8_28) (_B 27 (_L _cqfe8_29) (_L (_p (_s (_a (_m 2 _v3) _v6) _v5))))) (_B 29 (_L (_p _v8)) (_B 30 (_L (_p _v4)) (_L _cqfe8_9)))) (_B 34 (_B 32 (_L _cqfe8_4) (_B 33 (_L _cqfe8_5) (_L _cqfe8_20))) (_B 36 (_B 35 (_L _cqfe8_24) (_L _cqfe8_19)) (_B 37 (_L _0) (_L _0))))) (_B 44 (_B 41 (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))) (_B 42 (_L _0) (_B 43 (_L _0) (_L _0)))) (_B 47 (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x224010c0103) (_C 1 (-1) (_V 3 0x8250114010a) (_J 26 (_J 25 (_C 12 1 (_V 5 0x226011e011801140106) (_C 5 2 (_V 13 0x2200827202506240c1f061e091c06190814041303020f010100) (_C 2 1 (_V 14 0x2200c280227082620250624121f021e211c02190413031204050100) (_J 33 (_C 15 1 (_V 15 0x621022004290428202506240c1f091c02190413040d040403020f010100) (_C 16 0 (_V 3 0x129022a0111) (_C 13 (-1) (_J 23 (_C 11 1 (_V 17 0x6210220102c042b102a20250624081f0e1a07170816080f080e0408070209010100) (_V 14 0x6210220102c06240c1f091c041a02190413040a040703020b010100)) (_Z 23 33)) (_V 12 0x6210220042b202506240c1f091c041a021903020b010100)))) (_J 33 (_V 3 0x12101180114) (_J 33 (_C 9 0 (_V 3 0x1210229010c) (_C 11 1 (_V 15 0x22006290826102a20250c1f021e091c021a04130408040503020d010100) (_V 14 0x2200629102a0c1f061e091c041a02190413040a040703020b010100))) (_J 33 (_V 12 0xd210220202506240c1f061e091c021a0418041303020100) (_C 0 4 (_C 16 0 (_V 17 0x6210c291c26082a60251224261f041e231c0c130411040d0e05040407022f010300) (_V 17 0x22104290426082a202506240a1f041e011c081a0416040f040e020505020d010100)) (_C 11 1 (_V 3 0x129042a0108) (_C 12 3 (_V 6 0x22b042a011e011801070106) (_V 13 0x221082b06240c1f021e091c021a0413040a040503020f010100))))))))))) (_V 13 0x220202506240c1f061e091c021a041904140413030209010100)) (_C 12 1 (_V 5 0x227011e011801140106) (_C 16 0 (_J 33 (_V 17 0x1e210a202028a0251e24441f4d1c0e1a081414131011100d10040e0307023b010500) (_J 33 (_V 3 0x12101180114) (_J 33 (_V 17 0x1d210a202028a025441f1e1e4d1c0e1a081414131011100d0f0c100407023b010500) (_J 33 (_V 18 0x252106201028082760251224281f0e1e2b1c061a0c130811080d04050804060305020300) (_J 34 (_V 3 0x12201180114) (_J 34 (_V 17 0x1e220a212028a0251e24441f4d1c0e1a081414131011100d10040e03070245010500) (_J 34 (_V 18 0x62206211028082760251224281f0e1e2b1c061a0c130811080d0405080405022b010300) (_J 34 (_V 17 0x2f2206210828042760251224261f101e231c0c180c130411040d0205040407020300) (_V 18 0x6221028082760251224281f0e1e2b1c061a0c130811080d04050804060305022b010300))))))))) (_C 2 2 (_V 15 0x220102908280c2720250624121f211c041804160312040f040e06050100) (_C 5 5 (_J 23 (_V 14 0x2200e2a1829042720250624041e04182717041302050f0227010100) (_C 11 1 (_V 16 0x820a02b052a122948278025271f0c260c1710130c0c2808240515024e010400) (_V 18 0x208005402ab4d2a24281824271f181e2a1a12160210100f120e100a54072a0315024e010400))) (_C 9 0 (_C 11 1 (_V 7 0x42c022b012a01260118010c0108) (_C 1 0 (_V 4 0x82d042c010a0107) (_V 13 0x220202d02240c1f061e091c022608180413020c03020f010100))) (_J 35 (_C 16 1 (_V 17 0x220082c0a2b042920250c1f061e091c021a04130411040d020b040403020f010100) (_C 15 4 (_V 18 0x620182c1e2b0827142d6025281f0e1e2b1c061a0c0f080d060b04050804050225010300) (_C 5 6 (_V 17 0xa230820282b44272b2e122d8025271f081a12161013120e080b220515024e010400) (_C 2 3 (_C 6 0 (_V 6 0x330022f012e011f041c0112) (_V 13 0x220022b0f3020250c1f061e091c022608180413020c03020100)) (_C 11 1 (_V 16 0x323022012272830022f20250b1f051c03260413030c0a080905040211010100) (_C 1 0 (_V 4 0x8310430010a0107) (_V 13 0x220022b20310c1f061e091c022608180413020c03020f010100))))))) (_J 35 (_V 13 0xf230220022b20250c1f061e091c022608180413020c03020100) (_J 35 (_V 3 0x123022b010b) (_J 35 (_C 2 3 (_C 16 1 (_V 17 0x2230220062b0429082d20250c1f061e091c021a04130411040d040403020f010100) (_V 17 0x22302200e2c062b0c27042d2025121f211c021a021602130312020f020e06050100)) (_C 9 1 (_C 12 2 (_J 23 (_C 11 1 (_V 16 0x220182c0c27482f162d20250e260e18271704130e0c120806050f0227010100) (_V 6 0x42f022e011e011801070106)) (_C 11 1 (_V 16 0x820122c5227c82f0a2d8025271f112611171013110c3208290515024e010400) (_V 6 0x42f022e011e011801070106))) (_C 5 7 (_V 15 0x8230820122c182b192f202e8025271f081e081a1013100515024e010400) (_C 0 5 (_V 8 0x230012f022e022d011d0126010c0105) (_C 11 1 (_V 3 0x43101300108) (_C 1 0 (_V 4 0x8320431010a0107) (_V 13 0x220022b20320c1f061e091c022608180413020c03020f010100)))))) (_C 3 4 (_V 14 0x2200c27082e062d20250c1f091c021b04180413060503020d010100) (_C 0 4 (_V 14 0x220082f082e022d20250c1f061e091c02260413020c03020f010100) (_C 11 1 (_V 3 0x430012f0108) (_C 12 3 (_V 6 0x2310430011e011801070106) (_V 15 0x2200831022d0c1f021e091c022604180413020c040a040503020f010100))))))) (_C 4 0 (_V 13 0x223062c022b20250c1f091c022608180413020c030211010100) (_C 0 4 (_V 15 0x223022c022b1027082d20250c1f091c02260413020c0805030211010100) (_C 11 1 (_V 3 0x42e012d0108) (_C 12 3 (_V 6 0x22f042e011e011801070106) (_V 15 0x223022b082f0c1f021e091c022604180413020c040a0405030211010100))))))))))))))))) 36 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,⟨h13.1,h13.2⟩⟩,⟨h14.1,⟨h14.2,h15.1⟩⟩⟩⟩,⟨⟨⟨h15.2,⟨h17.1,h17.2⟩⟩,⟨h18,⟨h19.1,h19.2⟩⟩⟩,⟨⟨h2,⟨h20,h21⟩⟩,⟨⟨h22.1,h22.2⟩,⟨h23,h24⟩⟩⟩⟩⟩,⟨⟨⟨⟨h25,⟨h27,h28⟩⟩,⟨h3,⟨h5,h6⟩⟩⟩,⟨⟨h9,⟨my0,my1⟩⟩,⟨⟨my2,my3⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h21: 0≤ g-4 := by omega
 have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
 have h29: 0≤ r+i-g+1*D := by omega
 have my0: 0≤ y+i := by exact mi0
 have my1: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
 by_contra! neg73
 have bad: 0≤ -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 exact _go 12 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L (g/8)) (_L k))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L (a/2)) (_L a))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 14 (_L D) (_L y))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqfe8_21) (_B 2 (_L (_p _v6)) (_L _cqfe8_6))) (_B 5 (_B 4 (_L (_p _v10)) (_L _cqfe8_7)) (_B 6 (_L _cqfe8_8) (_L _cqfe8_0)))) (_B 11 (_B 9 (_B 8 (_L _cqfe8_1) (_L _cqfe8_2)) (_B 10 (_L _cqfe8_3) (_L (_p _v7)))) (_B 13 (_B 12 (_L _cqfe8_11) (_L (_p (_a (_s _v2 _v3) _v5)))) (_B 14 (_L (_p (_g (_a (_s _v2 _v3) _v5)))) (_L (_p (_a (_s (_a _v3 _v6) _v0) (_m 1 _v13)))))))) (_B 22 (_B 18 (_B 16 (_L (_p _v8)) (_B 17 (_L _cqfe8_9) (_L (_p _v3)))) (_B 20 (_B 19 (_L (_p (_a _v2 _v6))) (_L _cqfe8_4)) (_B 21 (_L _cqfe8_5) (_L _cqfe8_20)))) (_B 26 (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21601090103) (_C 1 (-1) (_V 3 0x817010b0107) (_C 12 (-1) (_V 4 0x218011101100105) (_C 6 0 (_C 4 0 (_V 12 0x214061a201706160c130212090f040e020d030209010100) (_C 2 0 (_V 9 0x31b011a031902180113040f010c010a0104) (_C 12 0 (_V 13 0x814231b8017121c181627132110100e110d090515023e010400) (_J 21 (_Z 26 21) (_J 21 (_V 4 0x115011a021c0104) (_J 21 (_C 9 0 (_V 3 0x115021d0109) (_V 12 0x214021b2017061d0c130610090f040e020d03020b010100)) (_J 21 (_Z 25 21) (_V 12 0x215021b201706160c130610090f040e020d03020d010100)))))))) (_V 13 0x6141d1904186017121626131010230f0c0e040d020407020300))))) 22 ⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h12.1⟩,⟨h12.2,h14.1⟩⟩⟩,⟨⟨⟨h14.2,h15.1⟩,⟨h15.2,h2⟩⟩,⟨⟨h21,h24.1⟩,⟨h24.2,h29⟩⟩⟩⟩,⟨⟨⟨h3,⟨h6,h7⟩⟩,⟨⟨h8,h9⟩,⟨my0,my1⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h4: 0≤ 1-i-v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
 have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
 have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
 have h18: 0≤ D+u-2*(u/2) := by omega
 have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h20: 0≤ D+1 := by omega
 have h21: 0≤ g-4 := by omega
 have h22: 0≤ z ∧ 0≤ -(z) := by omega
 have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
 have h25: 0≤ 2*r+i-4*v-w := by omega
 have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
 have my0: 0≤ y+i := by exact mi0
 have my1: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0≤ 2-r ∨ 0≤ -e ∨ 0≤ a-1 ∨ 0≤ i-1 ∨ 0≤ y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0≤ -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 exact _go 15 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L (g/8))) (_B 3 (_L k) (_L r))) (_B 6 (_B 5 (_L e) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L (a/2)) (_L a)) (_B 12 (_L (g/4)) (_L ((r-e)/2)))) (_B 15 (_B 14 (_L D) (_L y)) (_B 16 (_L u) (_B 17 (_L (u/2)) (_L z)))))) (_B 32 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqfe8_21) (_L (_p _v6))) (_B 3 (_L _cqfe8_6) (_L (_p _v10)))) (_B 6 (_B 5 (_L (_p _v17)) (_L _cqfe8_7)) (_B 7 (_L _cqfe8_8) (_L _cqfe8_12)))) (_B 12 (_B 10 (_B 9 (_L _cqfe8_13) (_L _cqfe8_0)) (_B 11 (_L _cqfe8_1) (_L _cqfe8_2))) (_B 14 (_B 13 (_L _cqfe8_3) (_L _cqfe8_14)) (_B 15 (_L _cqfe8_15) (_L _cqfe8_16))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqfe8_17) (_L _cqfe8_18)) (_B 19 (_L (_p _v7)) (_L _cqfe8_10))) (_B 22 (_B 21 (_L _cqfe8_11) (_L (_p _v17))) (_B 23 (_L (_p (_g _v17))) (_L (_p (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)))))) (_B 28 (_B 26 (_B 25 (_L (_p (_g (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)))) (_L (_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5)))) (_B 27 (_L _cqfe8_30) (_L _cqfe8_31))) (_B 30 (_B 29 (_L (_p _v8)) (_L (_p (_s (_s (_n 1) _v6) _v8)))) (_B 31 (_L (_p _v4)) (_L _cqfe8_9)))))) (_B 48 (_B 40 (_B 36 (_B 34 (_B 33 (_L _cqfe8_4) (_L _cqfe8_5)) (_B 35 (_L _cqfe8_20) (_L _cqfe8_24))) (_B 38 (_B 37 (_L _cqfe8_19) (_L _0)) (_B 39 (_L _0) (_L _0)))) (_B 44 (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0))))) (_B 56 (_B 52 (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))) (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0)))) (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_B 64 (_L _0) (_L _0)))))))) (_C 9 (-1) (_V 3 0x225010c0103) (_C 1 (-1) (_V 3 0x8260114010a) (_C 3 2 (_V 7 0x327011d051c0119011702140103) (_C 12 1 (_J 34 (_V 4 0x122022801270106) (_J 34 (_Z 39 34) (_J 34 (_V 9 0x5221228071f051d051c011a051706140906) (_J 34 (_C 2 1 (_V 14 0x6220221082a0427202606251020061f191c02170413011202030100) (_C 11 1 (_V 15 0xe294e220221802b182a142720260625061f271d0e18041320080f020100) (_V 10 0x82b0628031f011d051c01190117020703060103))) (_C 6 0 (_J 35 (_Z 39 35) (_J 35 (_V 4 0x123022801270106) (_J 35 (_V 8 0x52305291228071f011a051706140906) (_J 35 (_Z 41 35) (_C 2 2 (_V 11 0x22a032902280120011f041c01170214011201060103) (_C 0 4 (_C 5 5 (_J 27 (_V 14 0x223182a0427102c20260625061f271b0217041302030f0229010100) (_V 7 0x228012c011f011b011702140106)) (_V 7 0x42b05290828052c021f011a0406)) (_V 8 0x62b05291228071f011a051709060503))))))) (_C 11 1 (_V 15 0x222202a11290827202602250c20061f091c02180413020c080803020100) (_V 10 0x82a0628031f011d051c01190117020703060103))))))) (_C 16 0 (_J 34 (_V 17 0x1e220a212029a0261e2544204d1c0e17081414131011100d10040e0307023b010500) (_J 34 (_Z 39 34) (_J 34 (_V 17 0x1d220a212029a02644201e1f4d1c0e17081414131011100d0f0c100407023b010500) (_J 34 (_V 18 0x25220621102908286026122528200e1f2b1c06170c130811080d04050804060305020300) (_J 35 (_Z 39 35) (_J 35 (_V 17 0x1e230a222029a0261e2544204d1c0e17081414131011100d10040e03070245010500) (_J 35 (_V 18 0xf23062210290828602628200e1f2b1c06170c130811080d090c0405080405022b010300) (_J 35 (_V 18 0x2b230622102908286026122528200e1f2b1c06170c130811080d04050804060305020300) (_V 18 0x623102908286026122528200e1f2b1c06170c130811080d04050804060305022b010300))))))))) (_C 5 4 (_V 18 0x2210a2a08291028202606250a20021e011c02170416040f040e08050203050213010100) (_C 2 2 (_C 6 0 (_V 6 0x32c022b012a0120041c0112) (_V 15 0x221062c082b0828202606251020021f191c021704130112040502030100)) (_C 0 4 (_C 8 0 (_C 5 5 (_V 13 0x2210e2e272d042c182b0c2820260625041306050f0227010100) (_C 6 0 (_C 2 3 (_C 9 1 (_C 9 0 (_V 8 0x12e022c02280232011e0118010c0105) (_C 13 (-1) (_J 36 (_C 16 1 (_V 10 0x22e022c012b0234023101180111010d010c0104) (_V 13 0x224022c0428023401330231013001180116010f010e010c0205)) (_J 36 (_Z 47 36) (_J 36 (_V 3 0x1240232010b) (_J 36 (_C 16 1 (_V 10 0x22e022c012b0234023101180111010d010c0104) (_V 13 0x124023401330530062f0220081c0117011602140212010f010e)) (_V 13 0x224042c0c280632043020260e20111c0413060501020d010100))))) (_V 13 0x221042c0c2804330632043020260e20111c060501020b010100))) (_V 14 0x22112311030062f20261420061f291c0617081404130512060b0100)) (_V 15 0xa21c32d5e2c02287830a026071f0b1a0f1814130f0c01054b028c010500)) (_V 15 0x8212c2c122b4028492f802627200a1e011a0c1810130c0c200515020400))) (_V 15 0x4211e2d142c052a182840261820031906180813060c0c0506021b010200)) (_C 11 1 (_V 3 0x42d012c0108) (_C 1 0 (_V 4 0x82e042d010a0107) (_C 5 11 (_V 14 0x621602e062f122524200e1f1b1c021a0a170c130a03090223010300) (_C 12 2 (_V 15 0x221202e34300b2f06250c20201f451c0f19021704131a06020303020100) (_C 2 6 (_V 15 0x221202e0831083006251020021f191c0217041301120405020306010100) (_C 8 0 (_C 0 10 (_V 14 0x122101200abaa0cc057c2b2d83102250e1f141a1a1824131a0c8702fb010900) (_C 3 7 (_V 14 0x221202e61342e3318310625061f751c27191917041319030f020100) (_C 11 2 (_V 3 0x43501330108) (_C 16 7 (_J 34 (_V 18 0x1e220a21a02e203620351e2544204d1c0e1714131011100d080710040e0307023b010500) (_J 34 (_Z 52 34) (_J 34 (_V 18 0x1d220a21a02e2036203544201e1f4d1c0e1714131011100d0f0c0807100407023b010500) (_J 34 (_V 17 0x25220621602e1036043412252820121f2b1c06170c130811080d0804060305020300) (_J 35 (_Z 52 35) (_J 35 (_V 18 0x1e230a22a02e203620351e2544204d1c0e1714131011100d080710040e03070245010500) (_J 35 (_V 18 0xe230a22a02e203620351e2544201e1f4d1c0e1714131011100d08071004070245010500) (_J 35 (_V 17 0x2b230622602e1036043412252820121f2b1c06170c130811080d0804060305020300) (_V 18 0xa23a02e203620351e2544201e1f4d1c0e1714131011100d080710040e03070245010500))))))))) (_C 12 3 (_V 4 0x2370134011f0106) (_C 5 16 (_V 18 0x221202e0a380c370836023406250a20011c02170416040f040e06050203050213010100) (_C 11 3 (_V 18 0x208600b805c02b92d3820362820021e041c0d1a0c181016100f100e0c0c5c0814020b010400) (_C 1 1 (_V 4 0x83a0439010a0107) (_C 5 27 (_V 14 0x621063b603a122524200e1f1b1c021a0a170c130a03090223010300) (_C 12 6 (_V 15 0x221343c0b3b203a06250c20201f451c0f19021704131a06020303020100) (_C 2 14 (_V 15 0x221083d083c203a06251020021f191c0217041301120405020306010100) (_C 0 22 (_V 14 0x1221a83ed83d01200ae8057c2b202250e1f141a1a1824131a0c8702fb010900) (_C 11 5 (_V 3 0x43f013e0108) (_C 1 2 (_V 4 0x840043f010a0107) (_V 14 0x1221604036256c20261f511c081a16172413180a16031b025f010900))))))))))))))) (_V 14 0x621202e3b3212252420121f081902170c13080a0203090225010300))))))))))))))) 37 ⟨⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h11,h12.1⟩,⟨h12.2,h13.1⟩⟩⟩,⟨⟨⟨h13.2,h14.1⟩,⟨h14.2,h15.1⟩⟩,⟨⟨h15.2,h17.1⟩,⟨h17.2,h18⟩⟩⟩⟩,⟨⟨⟨⟨h19.1,h19.2⟩,⟨h2,h20⟩⟩,⟨⟨h21,h22.1⟩,⟨h22.2,h24.1⟩⟩⟩,⟨⟨⟨h24.2,h25⟩,⟨h26,h27⟩⟩,⟨⟨h3,h4⟩,⟨h5,h6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨h9,my0⟩,⟨my1,my2⟩⟩,⟨⟨my3,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide73
