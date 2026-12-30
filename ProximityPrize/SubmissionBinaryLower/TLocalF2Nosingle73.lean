import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s _v0 (_m 8 _v1)))
private abbrev _q1:=(_p (_s (_a (_n 7) (_m 8 _v1)) _v0))
private abbrev _q2:=(_p (_s _v10 (_m 2 _v9)))
private abbrev _q3:=(_p (_s (_a (_n 1) (_m 2 _v9)) _v10))
private abbrev _q4:=(_p (_s (_a (_s (_s (_m 2 _v2) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7))
private abbrev _q5:=(_p (_a _v14 _v6))
private abbrev _q6:=(_p (_s _v6 _v7))
private abbrev _q7:=(_p (_s (_s _v3 _v4) (_m 2 _v12)))
private abbrev _q8:=(_p (_g (_s (_s _v3 _v4) (_m 2 _v12))))
private abbrev _q9:=(_p (_s (_n 1) _v4))
private abbrev _q10:=(_p (_a _v13 (_n 1)))
private abbrev _q11:=(_p (_s _v0 (_n 4)))
private abbrev _q12:=(_p (_s _v0 (_m 4 _v11)))
private abbrev _q13:=(_p (_g (_s _v0 (_m 4 _v11))))
private abbrev _q14:=(_p (_s (_a (_s (_s (_m 1 _v15) _v17) _v2) _v3) _v5))
private abbrev _q15:=(_p (_g (_s (_a (_s (_s (_m 1 _v15) _v17) _v2) _v3) _v5)))
private abbrev _q16:=(_p (_s (_a _v13 _v15) (_m 2 _v16)))
private abbrev _q17:=(_p (_s _v15 (_m 2 _v16)))
private abbrev _q18:=(_p (_a (_s (_n 1) _v15) (_m 2 _v16)))
private abbrev _q19:=(_al (_p (_s _v4 (_n 1))) (_al (_p (_s _v6 (_n 1))) (_al (_p (_s (_n 1) _v10)) (_al (_p (_s _v10 (_n 3))) (_p (_s _v14 (_n 2)))))))
private abbrev _q20:=(_al (_p (_g _v4)) (_al (_p (_s (_n 2) _v3)) (_al (_p (_s _v10 (_n 2))) (_al (_bo (_p (_s _v6 (_n 1))) (_p (_g _v10))) (_p (_s _v14 (_n 2)))))))
private abbrev _q21:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 24 _v2) (_m 6 _v3)) (_m (-6) _v4)) (_m (-14) _v5)) (_m (-4) _v0)) (_m 56 _v6)) (_m (-15) _v7)) (_m (-39) _v8)) (_m 4 (_m 1 _v13))) (_m 3 (_m 2 _v9))) (_m 4 (_m 8 _v1))) (_m 2 _v14))))
private abbrev _q22:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 22 _v2) (_m 11 _v3)) (_m 2 _v4)) (_m (-14) _v5)) (_m (-8) _v0)) (_m 56 _v6)) (_m (-11) _v7)) (_m (-44) _v8)) (_m 8 (_m 1 _v13))) (_m 4 (_m 2 _v9))) (_m 7 (_m 8 _v1))) (_m 3 _v14))))
private abbrev _q23:=(_al (_p (_g _v8)) (_p (_s _v4 (_n 1))))
private abbrev _q24:=(_al (_p (_s (_n 2) _v3)) (_al (_p (_g _v4)) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s _v6 (_n 1))) (_p (_s _v14 (_n 3)))))))
private abbrev _q25:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v5))))
private abbrev _q26:=(_al (_p (_a (_s (_a (_m 1 _v13) _v2) _v3) _v5)) (_p (_s (_a (_s (_m 1 _v13) _v2) _v3) _v5)))
private abbrev _q27:=(_al (_p (_s _v2 (_n 1))) (_al (_p (_s (_n (-1)) _v2)) (_al (_p (_s _v3 (_n 2))) (_al (_p (_g _v3)) (_al (_p (_s _v5 (_n 1))) (_al (_p (_s (_n (-1)) _v5)) (_al (_p (_s _v6 (_n 1))) (_p (_s _v14 (_n 2))))))))))
private abbrev _q28:=(_al (_p (_s (_a _v5 _v3) (_m 2 _v0))) (_p (_s (_a _v3 _v6) (_m 2 _v0))))
private abbrev _q29:=(_al (_p (_s (_a _v3 _v6) _v5)) (_bo (_p (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)) (_p (_s (_a (_a (_g _v5) (_m 2 _v0)) _v10) _v3))))
private abbrev _q30:=(_p (_s (_a (_a (_s (_a (_m 4 _v0) (_m 4 _v3)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v5)))
private abbrev _q31:=(_al (_p (_g _v8)) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10))))
section ProofsTLocalF2Nosingle73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem rateAE5x78 (ng73:g=4→e=1) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 9*k+3*r+18*e-6*w-6*g+18*i-3*b-18*v+(a-a%2)+9*(g-g%8):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs gd zd ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩ <;> try omega
 all_goals
  have h8 : g%8=0 ∨ g%8=4 := by omega
  rcases h8 with h8|h8 <;> rw[h8] <;> try omega
 all_goals
  have h1 : v=1 ∨ i=1 ∨ (i=0 ∧ v=0) := by omega
  rcases h1 with h1|h1|h1 <;> try omega
 all_goals
  have h2 : e=1 ∨ e=0 := by omega
  rcases h2 with h2|h2 <;> try omega
 all_goals
  by_cases small : r<=3
  · interval_cases r <;> try omega
    all_goals have ww : w<=7 := by omega
    all_goals have wl : 0<=w := by omega
    all_goals interval_cases w <;> omega
  · by_cases w1 : w=2*k-4*v+3*i-b <;> try omega
    all_goals by_cases small2 : r<=8
    all_goals first | omega | interval_cases r <;> omega
lemma uCGp (d:g=4→e=1)(f:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 6*k+3*r+1*e-4*w-2*g+12*i-2*b-11*v+1*(a-a%2)+3*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=f;obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0<= i:=by omega
 have h2: 0<= b:=by omega
 have h5: 0<= e:=by omega
 have h7: 0<= r:=by omega
 have h8: 0<= k+i:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h13: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h14: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h19: 0<= g /\ 0<= -(g):=by omega
 have h20: 0<= r+i-w:=by omega
 by_contra! neg73
 have c: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=by clear*-neg73;omega
 exact _goL 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a] [(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v2) (_m 3 _v3)) (_m 1 _v4)) (_m (-4) _v5)) (_m (-2) _v0)) (_m 12 _v6)) (_m (-2) _v7)) (_m (-11) _v8)) (_m 1 (_m 2 _v9))) (_m 3 (_m 8 _v1))))),(_p _v6),(_p _v10),_q0,_q1,_q2,_q3,(_p _v0),(_p (_g _v0)),(_p _v7),(_p (_s (_a _v3 _v6) _v5)),(_p _v4),(_p _v3),(_p (_a _v2 _v6)),_q4] (_C 9 (-1) (_W 0x2111c62) (_C 1 (-1) (_W 0x3911c44) (_W 0x15f1c6403008a8486828cec848))) 15 ⟨c,h0,h10,h13.1,h13.2,h14.1,h14.2,h19.1,h19.2,h2,h20,h5,h7,h8,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0<= i:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h5: 0<= e:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h21: 0<= g-4:=by omega
 have h24: 0<= r-g:=by omega
 have h27: 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r:=by omega
 have ng: 0<= g-5 \/ 0<= e-1:=by clear*-d ge;omega
 by_contra! neg73
 have c: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=by clear*-neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain h27|h27:=h27;linarith only[c,h0,h2,h24,h27,h3,h5,h9,hh0,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];linarith only[c,h0,h13,h14,h15,h2,h24,h27,h3,h5,h9,hh4];linarith only[c,h0,h15,h2,h24,h27,h3,h9,hh1,ng]
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h4: 0<= 1-i-v:=by omega
 have h5: 0<= e:=by omega
 have h6: 0<= 1-e:=by omega
 have h7: 0<= r:=by omega
 have h8: 0<= k+i:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h21: 0<= g-4:=by omega
 have h24: 0<= k-r+w /\ 0<= -(k-r+w):=by omega
 have h27: 0<= -v \/ 0<= r-2:=by omega
 have ng: 0<= g-5 \/ 0<= e-1:=by clear*-d ge;omega
 by_contra! neg73
 have c: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=by clear*-neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];obtain hh5|hh5:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh4,hh5];obtain hh6|hh6:=lt_or_ge (g/4) 4;linarith only[c,h0,h13,h2,h24,h5,h7,h8,h9,hh0,hh5,hh6];obtain hh7|hh7:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh6,hh7];linarith only[c,h0,h14,h2,h24,h5,h7,h8,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh4];obtain hh6|hh6:=lt_or_ge k 1;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h12,h2,h24,h3,h9,hh4,hh6,hh7,ng];obtain hh8|hh8:=lt_or_ge k 0;linarith only[h12,h2,h24,h3,h4,h9,hh4,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[c,h1,h13,h24,h4,h9,hh0,hh1,hh7,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh9];linarith only[c,h1,h14,h24,h4,h9,hh0,hh10,hh7,hh8,ng];obtain h27|h27:=h27;obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[c,h0,h1,h13,h24,h27,h9,hh0,hh1,hh6,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];linarith only[c,h0,h1,h14,h24,h27,h9,hh0,hh6,hh9,ng];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h27,h6,hh8];obtain hh9|hh9:=lt_or_ge g 5
 linarith only[c,h0,h12,h2,h24,h9,hh0,hh1,hh6,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[c,h0,h12,h14,h2,h24,h9,hh0,hh11,hh6,hh8,ng]
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h4: 0<= 1-i-v:=by omega
 have h5: 0<= e:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h11: 0<= z:=by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w):=by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by omega
 have h21: 0<= g-4:=by omega
 have h22: 0<= z /\ 0<= -(z):=by omega
 have h24: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r):=by omega
 have h25: 0<= 2*r+i-4*v-w:=by omega
 have h26: 0<= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h27: 0<= -v \/ 0<= a-1 /\ 0<= 1-a:=by omega
 have ng: 0<= g-5 \/ 0<= e-1:=by clear*-d ge;omega
 by_contra! neg73
 have c: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=by clear*-neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain hh2|hh2:=lt_or_ge r 3;linarith only[h10,h21,h24,h25,h3,h4,hh2];rcases ng with ng|ng;obtain hh6|hh6:=lt_or_ge (g/4) 2;linarith only[h13,hh6,ng];obtain hh7|hh7:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh6,hh7];linarith only[c,h0,h10,h14,h2,h24,h25,h3,h5,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge (u/2) 2;linarith only[c,h0,h10,h11,h17,h19,h2,h21,h24,h3,h9,hh0,hh1,hh4,ng];obtain hh5|hh5:=lt_or_ge w 5;linarith only[c,h0,h10,h17,h19,h2,h21,h22,h24,h9,hh0,hh1,hh4,hh5,ng];obtain hh6|hh6:=lt_or_ge k 3;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge k 2;linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh8];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[c,h13,h15,h24,h26,h4,h9,hh1,hh2,hh7,hh8,hh9,ng];linarith only[c,h10,h13,h14,h2,h24,h3,h4,h9,hh0,hh6,hh9,ng];obtain hh7|hh7:=lt_or_ge (u/2) 3;obtain hh8|hh8:=lt_or_ge v 1;obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[c,h0,h1,h11,h13,h15,h17,h19,h24,hh0,hh1,hh6,hh7,hh8,hh9,ng];linarith only[c,h0,h10,h11,h13,h14,h17,h19,h2,h24,h3,h9,hh0,hh7,hh9,ng];linarith only[c,h0,h10,h11,h17,h19,h2,h24,h25,h9,hh0,hh1,hh7,hh8,ng];obtain hh8|hh8:=lt_or_ge w 6
 linarith only[c,h0,h1,h10,h17,h19,h22,h24,h25,hh0,hh1,hh2,hh7,hh8,ng];obtain hh9|hh9:=lt_or_ge g 5;obtain h27|h27:=h27;linarith only[c,h1,h17,h19,h22,h26,h27,hh0,hh1,hh6,hh7,hh8,hh9,ng];obtain hh11|hh11:=lt_or_ge i 1;linarith only[h24,h26,h27,hh11,hh8,hh9,ng];linarith only[c,h1,h15,h24,h25,h27,h4,hh1,hh11,hh6,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[c,h0,h10,h14,h2,h24,h26,h3,h9,hh0,hh11,ng]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Nosingle73
section ProofsTLocalF2Final73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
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
lemma uCGq (l:Mid72 i k r e w g a y)(o:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 24*k+6*r-6*e-14*w-4*g+56*i-15*b-39*v+4*D+3*(a-a%2)+4*(g-g%8)+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=o;obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=l;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h3: 0<= v:=by omega
 have h6: 0<= 1-e:=by omega
 have h7: 0<= r:=by omega
 have h8: 0<= k+i:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have h13: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h14: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h18: 0<= D+1:=by omega
 have h19: 0<= g /\ 0<= -(g):=by omega
 have h20: 0<= r+i-w:=by omega
 have h22: 0<= -v \/ 0<= r-2 /\ 0<= -w:=by omega
 have h24: 0<= 1*D+k-r+w \/ 0<= 1*D-k+r-w:=by omega
 have d: 0<= y+i:=by exact mi0
 have m: 0<= k-1 \/ 0<= -1-k \/ 0<= r-2 \/ 0<= -r \/ 0<= w-1 \/ 0<= -1-w \/ 0<= i-1 \/ 0<= y-2:=by clear*-mi4 g0 ii;omega
 by_contra! neg73
 have c: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-neg73;omega
 exact _goL 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(0:ℤ),((r-e)/2),D,y] [_q21,(_p _v6),_q6,(_p _v10),_q7,_q8,_q0,_q1,_q2,_q3,_q10,(_p _v0),(_p (_g _v0)),(_p (_s (_a _v3 _v6) _v5)),_q25,_q26,(_p _v8),_q9,(_p _v3),(_p (_a _v2 _v6)),_q4,_q5,_q27] (_C 9 (-1) (_W 0x211bca3) (_C 1 (-1) (_W 0x1c8ce303f) (_C 12 (-1) (_W 0x43800be5) (_J 15 (_J 14 (_C 2 0 (_W 0x3901416844840931e0929090fe241500) (_C 12 0 (_W 0x2340a8ad0890b12290ec08827650b02e00) (_W 0x72968448405208ea08494d49280e00))) (_W 0x2bc5fc7074721d8049d11a0f44684f2e0963848)) (_J 22 (_W 0x4483f8e0e8310c87643c46880683fa92e0983848) (_J 22 (_W 0x10a0b422058040900643cd25362420) (_J 22 (_W 0x2be3822024221c91106609414721fd43f028) (_J 22 (_W 0xcd07f1c1d01e190ec1898d100d07e744b843048) (_J 22 (_W 0x568444404092881e09210913c1d00) (_J 22 (_W 0xcd07f1c1d01e190ec08b0d11aa744b865048) (_J 22 (_W 0x5282f8e0883f08872490cc12828e6891a928) (_W 0x521684404810c948025243f09680e00)))))))))))) 23 ⟨c,h0,h1,h10,h11.1,h11.2,h13.1,h13.2,h14.1,h14.2,h18,h19.1,h19.2,h20,h22,h24,h3,h6,h7,h8,h9,d,m⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h5: 0<= e:=by omega
 have h6: 0<= 1-e:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h11: 0<= z:=by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w):=by omega
 have h18: 0<= D+u-2*(u/2):=by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by omega
 have h20: 0<= D+1:=by omega
 have h21: 0<= g-4:=by omega
 have h22: 0<= z /\ 0<= -(z):=by omega
 have h23: 0<= -v \/ 0<= e-1:=by omega
 have h24: 0<= r-g:=by omega
 have h25: 0<= w+r-2*g \/ 0<= r+i-2*g:=by omega
 have h27: 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r:=by omega
 have h28: 0<= 2*r+i-w:=by omega
 have d: 0<= y+i:=by exact mi0
 have f: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2:=by clear*-mi1 ge ii an eu;omega
 have h: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3:=by clear*-mi2 ge ii an eu;omega
 have j: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2:=by clear*-mi3 ii en;omega
 by_contra! neg73
 have c: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-neg73;omega
 exact _goL 14 6 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(g/4),((r-e)/2),D,y,u,(u/2),z] [_q21,(_p _v6),_q6,(_p _v10),(_p _v17),_q7,_q8,_q12,_q13,_q0,_q1,_q2,_q3,_q14,_q15,_q16,_q17,_q18,(_p _v7),_q10,_q11,(_p _v17),(_p (_g _v17)),_q23,(_p (_s _v3 _v0)),_q28,_q29,(_p (_s (_a (_m 2 _v3) _v6) _v5)),(_p _v8),(_p _v4),_q9,_q4,_q5,_q20,_q24,_q19] (_C 9 (-1) (_W 0x1097e08e3) (_C 1 (-1) (_W 0xe48704f057) (_J 26 (_J 25 (_C 12 1 (_W 0x421f9460de6) (_C 5 2 (_W 0x392b422c202844f546642487281600) (_C 2 1 (_W 0x10a01190b422c208804af20d4828ce980) (_J 33 (_C 15 1 (_W 0x29094b422a2020297506a6a44749281600) (_C 16 0 (_W 0x1080bf08f) (_C 13 (-1) (_J 23 (_C 11 1 (_W 0x2341206a2d08a8808cc125519d919a9b51d00) (_W 0x11a0fe2a20202974a406a4474a4c280600)) (_Z 23 33)) (_W 0x29ab422a20202974a404b7280600)))) (_J 33 (_W 0x208e30a7) (_J 33 (_C 9 0 (_W 0x843f0a7067) (_C 11 1 (_W 0x11a11590b50202804f48724574a4a280e00) (_W 0x11a1111c202844f4a406a4474a4c280600))) (_J 33 (_W 0x2b4228380405089e9094c490e520) (_C 0 4 (_C 16 0 (_W 0xe40524a0be3822512e412598470a29690fc4824d44b028) (_W 0x7212921684504810490e5a72424470a680e00)) (_C 11 1 (_W 0x148107047) (_C 12 3 (_W 0x42122f9421c06) (_W 0x73a28242804f48724474c4a281600))))))))))) (_W 0x568458405089e9084c48490e51d00)) (_C 12 1 (_W 0x42239460de6) (_C 16 0 (_J 33 (_W 0x2b4a7c70a4948010ea4983912b90544698d08e340485463068) (_J 33 (_W 0x208e30a7) (_J 33 (_W 0x2b4a7c769c008750522983912b90544698d0160fc68d463068) (_J 33 (_W 0x2343257c70449b8443d01230c63828e5e43f48c8886928) (_J 34 (_W 0x209e30a7) (_J 34 (_W 0x2b4a7c70a4548011ea4983912b90544698d08e340485477068) (_J 34 (_W 0x2343257c704462225e80918631c1472f21fa464b443028) (_J 34 (_W 0x39092be382232c225c80d166615028a5a43f0849a928) (_W 0x2343257c7044629e80918631c1472f21fa464443443028))))))))) (_C 2 2 (_W 0x8d0c80a2b422c20892f3494b2a48488f180) (_C 5 5 (_J 23 (_W 0x4481d1495a116129a90ecd237850b07600) (_C 11 1 (_W 0x19f1c34111fa0141fc7990ec1f8531ac14de93522e09a3848) (_W 0x229e584c1cb533a790ec0e9c1322a10340898d2531dc102e09a3848))) (_C 9 0 (_C 11 1 (_W 0x5202060de0be3047) (_C 1 0 (_W 0x1c84a1e203f) (_W 0x2b58242c202844f5e627044f281600))) (_J 35 (_C 16 1 (_W 0x3900452d6a0405089e90e494b490e49281600) (_C 15 4 (_W 0x12a074149e4af8f221e8091863115c28e4c6a464b437028) (_C 5 6 (_W 0xc30222f4fa8bf8e409643b4cb2243508966b122e09a3848) (_C 2 3 (_C 6 0 (_W 0x128080771244f097) (_W 0x22d030216a0405089ebcc4e089e520)) (_C 11 1 (_W 0x2f4021f910285a254100c9a23a715812ea481e00) (_C 1 0 (_W 0x1c84a5e203f) (_W 0x2b543034202844f5e627044f281600))))))) (_J 35 (_W 0x21810b44590405089ebcc4e089e520) (_J 35 (_W 0x843f0bf05f) (_J 35 (_C 2 3 (_C 16 1 (_W 0x3931296b4428202844f48724a5a44749281600) (_W 0xa40908b0a2b442820892f10b0a082a08088f180)) (_C 9 1 (_C 12 2 (_J 23 (_C 11 1 (_W 0x1fa2640ea050120b5021f8907669c24c89450b07600) (_W 0x52023f9421c06)) (_C 11 1 (_W 0x38e3902045144703c1fc7990ec1f8f31ac3ce893f22e09a3848) (_W 0x52023f9421c06))) (_C 5 7 (_W 0x27c1689103aafe39cac8761979c34378d22e09a3848) (_C 0 5 (_W 0x8400203811c21cc5) (_C 11 1 (_W 0x14813f047) (_C 1 0 (_W 0x1c84a6e203f) (_W 0x2b583034202844f5e627044f281600)))))) (_C 3 4 (_W 0x1c88d0a2b502029740526246f8a280e00) (_C 0 4 (_W 0x1c8c80e085a81014227a23a7044f281600) (_C 11 1 (_W 0x148137047) (_C 12 3 (_W 0x4212479421c06) (_W 0xe587068405009eb4c4e094c4a281600))))))) (_C 4 0 (_W 0x3101810b442c2975e627044f281e00) (_C 0 4 (_W 0x1c8080b1a010b442c2974474e0eca281e00) (_C 11 1 (_W 0x148127047) (_C 12 3 (_W 0x42123f9421c06) (_W 0xe586050585009eb4c4e094c4a281e00))))))))))))))))) 36 ⟨c,h0,h1,h10,h11,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h17.1,h17.2,h18,h19.1,h19.2,h2,h20,h21,h22.1,h22.2,h23,h24,h25,h27,h28,h3,h5,h6,h9,d,f,h,j⟩ (by decide +kernel)
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h6: 0<= 1-e:=by omega
 have h7: 0<= r:=by omega
 have h8: 0<= k+i:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h21: 0<= g-4:=by omega
 have h24: 0<= k-r+w /\ 0<= -(k-r+w):=by omega
 have h29: 0<= r+i-g+1*D:=by omega
 have d: 0<= y+i:=by exact mi0
 have f: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2:=by clear*-mi1 ge ii an eu;omega
 by_contra! neg73
 have c: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-neg73;omega
 exact _goL 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(0:ℤ),((r-e)/2),D,y] [_q21,(_p _v6),_q6,(_p _v10),_q7,_q8,_q0,_q1,_q2,_q3,(_p _v7),_q11,(_p (_a (_s _v2 _v3) _v5)),(_p (_g (_a (_s _v2 _v3) _v5))),(_p (_a (_s (_a _v3 _v6) _v0) (_m 1 _v13))),(_p _v8),_q9,(_p _v3),(_p (_a _v2 _v6)),_q4,_q5,_q20] (_C 9 (-1) (_W 0x2119ca3) (_C 1 (-1) (_W 0x1c8be303f) (_C 12 (-1) (_W 0x43800ae5) (_C 6 0 (_C 4 0 (_W 0x6296844840500ae84808ae51d00) (_C 2 0 (_W 0x2500280c1a504a4) (_C 12 0 (_W 0x910666fe383a390ec9788d01e0ffa8b869048) (_J 21 (_Z 26 21) (_J 21 (_W 0x424810e4) (_J 21 (_C 9 0 (_W 0x843f05f04f) (_W 0x31216b4820294474240457280600)) (_J 21 (_Z 25 21) (_W 0x216b422024294474240457280e00)))))))) (_W 0x538242f8e088c43921a0cc028244709a928))))) 22 ⟨c,h0,h1,h10,h12.1,h12.2,h14.1,h14.2,h15.1,h15.2,h2,h21,h24.1,h24.2,h29,h3,h6,h7,h8,h9,d,f⟩ (by decide +kernel)
 have h0: 0<= i:=by omega
 have h1: 0<= i-b:=by omega
 have h2: 0<= b:=by omega
 have h3: 0<= v:=by omega
 have h4: 0<= 1-i-v:=by omega
 have h5: 0<= e:=by omega
 have h6: 0<= 1-e:=by omega
 have h9: 0<= 2*k-w-4*v+3*i-b:=by omega
 have h10: 0<= a:=by omega
 have h11: 0<= z:=by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)):=by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g:=by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a:=by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w):=by omega
 have h18: 0<= D+u-2*(u/2):=by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by omega
 have h20: 0<= D+1:=by omega
 have h21: 0<= g-4:=by omega
 have h22: 0<= z /\ 0<= -(z):=by omega
 have h24: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r):=by omega
 have h25: 0<= 2*r+i-4*v-w:=by omega
 have h26: 0<= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h27: 0<= -v \/ 0<= a-1 /\ 0<= 1-a:=by omega
 have d: 0<= y+i:=by exact mi0
 have f: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2:=by clear*-mi1 ge ii an eu;omega
 have h: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3:=by clear*-mi2 ge ii an eu;omega
 have j: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2:=by clear*-mi3 ii en;omega
 by_contra! neg73
 have c: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=by clear*-neg73;omega
 exact _goL 15 7 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(g/4),((r-e)/2),D,y,u,(u/2),z] [_q21,(_p _v6),_q6,(_p _v10),(_p _v17),_q7,_q8,_q12,_q13,_q0,_q1,_q2,_q3,_q14,_q15,_q16,_q17,_q18,(_p _v7),_q10,_q11,(_p _v17),(_p (_g _v17)),(_p (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3)),(_p (_g (_a (_s (_s _v5 (_m 2 _v0)) _v10) _v3))),(_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5)),_q30,_q31,(_p _v8),(_p (_s (_s (_n 1) _v6) _v8)),(_p _v4),_q9,_q4,_q5,_q20,_q24,_q19] (_C 9 (-1) (_W 0x1098e08e3) (_C 1 (-1) (_W 0xe48f04f057) (_C 3 2 (_W 0x4a2781a822090e3) (_C 12 1 (_J 34 (_W 0x42081be6) (_J 34 (_Z 39 34) (_J 34 (_W 0x9156aa96869135446fee) (_J 34 (_C 2 1 (_W 0x72921684544040d08a3e816900ee140) (_C 11 1 (_W 0x5fc70740489505a1149a38098976825122bad51620) (_W 0x72a2239481a820fe10543))) (_C 6 0 (_J 35 (_Z 39 35) (_J 35 (_W 0x42061ce6) (_J 35 (_W 0xb41146bac135446fee) (_J 35 (_Z 41 35) (_C 2 2 (_W 0x10828087e0126082417c43) (_C 0 4 (_C 5 5 (_J 27 (_W 0x4689d2485a1121716ecc2d23f840b07e00) (_W 0x8c2238c6208de6)) (_W 0xb424b464470c09f4e)) (_W 0x625a08847ac13487ea6b))))))) (_C 11 1 (_W 0x2b4078e42d00a090a115d6189c179a520) (_W 0x7262239481a820fe10543))))))) (_C 16 0 (_J 34 (_W 0x2b4a7c70a4948010ea6983c12590544698d08e340485463068) (_J 34 (_Z 39 34) (_J 34 (_W 0x2b4a7c769c008750524983c12590544698d0160fc68d463068) (_J 34 (_W 0x2343257c70449b8443d01250d22c28e5e43f48c8886928) (_J 35 (_Z 39 35) (_J 35 (_W 0x2b4a7c70a4548011ea6983c12590544698d08e340485477068) (_J 35 (_W 0x46864af8e85844bd01250d22c28e5e4772464b443028) (_J 35 (_W 0x2343257c704461844bd01250d22c28e5e43f48c8886928) (_W 0x2343257c7044629e8092869161472f21fa464443443028))))))))) (_C 5 4 (_W 0x1021903456845840110920427242447c908682600) (_C 2 2 (_C 6 0 (_W 0x1280804f1a44f097) (_W 0x6232b256845840d00a3e816900ce92140)) (_C 0 4 (_C 8 0 (_C 5 5 (_W 0x1120ec120e90515a11611bd237c50b07600) (_C 6 0 (_C 2 3 (_C 9 1 (_C 9 0 (_W 0x85842c2279417cc5) (_C 13 (-1) (_J 36 (_C 16 1 (_W 0x10a0a090809730c007e4) (_W 0x42021030b4b08be1300260d)) (_J 36 (_Z 47 36) (_J 36 (_W 0x846f0c705f) (_J 36 (_C 16 1 (_W 0x10a0a090809730c007e4) (_W 0x1081344457185e600212140077)) (_W 0xc4a5a58515a21624c784748df1400e00))))) (_W 0x148894b4b0a2b5020498f16f1400600))) (_W 0x4880d0888eb5020a8453f48ac8486e88ae0)) (_W 0x5dc7584385d1d84cf8f008d60311685585b092871163868)) (_W 0xff28a044b68bf8f321d881308541ac1596917148))) (_W 0x2a40a8b49d1da890758a2333a38294423008)) (_C 11 1 (_W 0x14811f047) (_C 1 0 (_W 0x1c84a2e203f) (_C 5 11 (_W 0xc42f8e23913886a024918850130a1fc087433028) (_C 12 2 (_W 0xd50060b423c5840505a5dc85885a46742410520) (_C 2 6 (_W 0x39192b423c5840d00a3e816900ce9213100) (_C 8 0 (_C 0 10 (_W 0x69c702bc58d71d08f9623859111285450a3564213e1871f438e8) (_C 3 7 (_W 0x58071244e92d08f161314e83a7627cd23f9f01620) (_C 11 2 (_W 0x149157047) (_C 16 7 (_J 34 (_W 0x15a0b5a7c711d49290021d4d307824ca88d31ab94340485463068) (_J 34 (_Z 52 34) (_J 34 (_W 0x15a0b5a7c717d38010ea0a49307824ca88d31a02d32868d463068) (_J 34 (_W 0x11a29abe388e449b8443d02250d22c28e5e447c8886928) (_J 35 (_Z 52 35) (_J 35 (_W 0x15a0b5a7c711d48a90023d4d307824ca88d31ab94340485477068) (_J 35 (_W 0x15a0b5a7c711d48890023d4149260f0499511a63572868d477068) (_J 35 (_W 0x11a29abe388e4461844bd02250d22c28e5e447c8886928) (_W 0x15a0b5a7c711d48812ea0a49307824ca88d31ab94340485477068))))))))) (_C 12 3 (_W 0x21414e18e6) (_C 5 16 (_W 0x8100a1921ab423c584013204272424478908682600) (_C 11 3 (_W 0x45bcb11c5683f7f1c67c87a212921c4288d61a034429ad8f4a803048) (_C 1 1 (_W 0x1c84aee203f) (_C 5 27 (_W 0xc42f8e53913886a024918850130a1fc087433028) (_C 12 6 (_W 0xd50060b453c5840505a5dc85885a46742410520) (_C 2 14 (_W 0x39192b453c5840d00a3e816900ce9213100) (_C 0 22 (_W 0x34e38d71d08f961f8af1633859111285450a3564213e1871f438e8) (_C 11 5 (_W 0x1481af047) (_C 1 2 (_W 0x1c84b4e203f) (_W 0x57c735ec99106b1c392501ce51936a11ceb190460bc38e8))))))))))))))) (_W 0xe335a11c89c435022b92161423e7047437028))))))))))))))) 37 ⟨c,h0,h1,h10,h11,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h17.1,h17.2,h18,h19.1,h19.2,h2,h20,h21,h22.1,h22.2,h24.1,h24.2,h25,h26,h27,h3,h4,h5,h6,h9,d,f,h,j⟩ (by decide +kernel)
