import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTLocalF2Nosingle73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGp (ng73:g=4->e=1) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 6*k+3*r+1*e-4*w-2*g+12*i-2*b-11*v+1*(a-a%2)+3*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0<= i := by omega
 have h2: 0<= b := by omega
 have h5: 0<= e := by omega
 have h7: 0<= r := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h13: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h14: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h19: 0<= g /\ 0<= -(g) := by omega
 have h20: 0<= r+i-w := by omega
 by_contra! neg73
 have bad: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h14,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h13,h19,hh1];linarith only[bad,h0,h19,h2,h20,h5,h7,h8,h9,hh0,hh1];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0<= i := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h5: 0<= e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h21: 0<= g-4 := by omega
 have h24: 0<= r-g := by omega
 have h27: 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r := by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain h27|h27:=h27;linarith only[bad,h0,h2,h24,h27,h3,h5,h9,hh0,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];linarith only[bad,h0,h13,h14,h15,h2,h24,h27,h3,h5,h9,hh4];linarith only[bad,h0,h15,h2,h24,h27,h3,h9,hh1,ng]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h4: 0<= 1-i-v := by omega
 have h5: 0<= e := by omega
 have h6: 0<= 1-e := by omega
 have h7: 0<= r := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h21: 0<= g-4 := by omega
 have h24: 0<= k-r+w /\ 0<= -(k-r+w) := by omega
 have h27: 0<= -v \/ 0<= r-2 := by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];rcases ng with ng|ng;obtain hh4|hh4:=lt_or_ge (g/4) 2;linarith only[h13,hh4,ng];obtain hh5|hh5:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh4,hh5];obtain hh6|hh6:=lt_or_ge (g/4) 4;linarith only[bad,h0,h13,h2,h24,h5,h7,h8,h9,hh0,hh5,hh6];obtain hh7|hh7:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh6,hh7];linarith only[bad,h0,h14,h2,h24,h5,h7,h8,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh4];obtain hh6|hh6:=lt_or_ge k 1;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h12,h2,h24,h3,h9,hh4,hh6,hh7,ng];obtain hh8|hh8:=lt_or_ge k 0;linarith only[h12,h2,h24,h3,h4,h9,hh4,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h1,h13,h24,h4,h9,hh0,hh1,hh7,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh9];linarith only[bad,h1,h14,h24,h4,h9,hh0,hh10,hh7,hh8,ng];obtain h27|h27:=h27;obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h13,h24,h27,h9,hh0,hh1,hh6,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];linarith only[bad,h0,h1,h14,h24,h27,h9,hh0,hh6,hh9,ng];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h27,h6,hh8];obtain hh9|hh9:=lt_or_ge g 5
 linarith only[bad,h0,h12,h2,h24,h9,hh0,hh1,hh6,hh8,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[bad,h0,h12,h14,h2,h24,h9,hh0,hh11,hh6,hh8,ng]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h4: 0<= 1-i-v := by omega
 have h5: 0<= e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= z := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w) := by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have h21: 0<= g-4 := by omega
 have h22: 0<= z /\ 0<= -(z) := by omega
 have h24: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r) := by omega
 have h25: 0<= 2*r+i-4*v-w := by omega
 have h26: 0<= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0<= -v \/ 0<= a-1 /\ 0<= 1-a := by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - ng73 ge;omega
 by_contra! neg73
 have bad: 0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain hh2|hh2:=lt_or_ge r 3;linarith only[h10,h21,h24,h25,h3,h4,hh2];rcases ng with ng|ng;obtain hh6|hh6:=lt_or_ge (g/4) 2;linarith only[h13,hh6,ng];obtain hh7|hh7:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh6,hh7];linarith only[bad,h0,h10,h14,h2,h24,h25,h3,h5,h9,hh0,hh7];obtain hh4|hh4:=lt_or_ge (u/2) 2;linarith only[bad,h0,h10,h11,h17,h19,h2,h21,h24,h3,h9,hh0,hh1,hh4,ng];obtain hh5|hh5:=lt_or_ge w 5;linarith only[bad,h0,h10,h17,h19,h2,h21,h22,h24,h9,hh0,hh1,hh4,hh5,ng];obtain hh6|hh6:=lt_or_ge k 3;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge k 2;linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh8];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h13,h15,h24,h26,h4,h9,hh1,hh2,hh7,hh8,hh9,ng];linarith only[bad,h10,h13,h14,h2,h24,h3,h4,h9,hh0,hh6,hh9,ng];obtain hh7|hh7:=lt_or_ge (u/2) 3;obtain hh8|hh8:=lt_or_ge v 1;obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h24,hh0,hh1,hh6,hh7,hh8,hh9,ng];linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h24,h3,h9,hh0,hh7,hh9,ng];linarith only[bad,h0,h10,h11,h17,h19,h2,h24,h25,h9,hh0,hh1,hh7,hh8,ng];obtain hh8|hh8:=lt_or_ge w 6
 linarith only[bad,h0,h1,h10,h17,h19,h22,h24,h25,hh0,hh1,hh2,hh7,hh8,ng];obtain hh9|hh9:=lt_or_ge g 5;obtain h27|h27:=h27;linarith only[bad,h1,h17,h19,h22,h26,h27,hh0,hh1,hh6,hh7,hh8,hh9,ng];obtain hh11|hh11:=lt_or_ge i 1;linarith only[h24,h26,h27,hh11,hh8,hh9,ng];linarith only[bad,h1,h15,h24,h25,h27,h4,hh1,hh11,hh6,hh9,ng];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[bad,h0,h10,h14,h2,h24,h26,h3,h9,hh0,hh11,ng]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Nosingle73
section ProofsTLocalF2Final73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGn (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 22*k+11*r-9*e-14*w-8*g+56*i-11*b-44*v+8*D+4*(a-a%2)+7*(g-g%8)+11*(if 0<g then e else 0)+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h6: 0<= 1-e := by omega
 have h7: 0<= r := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h14: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h18: 0<= D+1 := by omega
 have h19: 0<= g /\ 0<= -(g) := by omega
 have h20: 0<= r+i-w := by omega
 have h22: 0<= -v \/ 0<= r-2 /\ 0<= -w := by omega
 have h24: 0<= 1*D+k-r+w \/ 0<= 1*D-k+r-w := by omega
 have my0: 0<= y+i := by exact mi0
 have my4: 0<= k-1 \/ 0<= -1-k \/ 0<= r-2 \/ 0<= -r \/ 0<= w-1 \/ 0<= -1-w \/ 0<= i-1 \/ 0<= y-2 := by clear * - mi4 g0 ii;omega
 by_contra! neg73
 have bad: 0<= -1-((22)*k+(11)*r+(-9)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h14,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h13,h19,hh1];obtain h22|h22:=h22;obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0;linarith only[h11,h6,h7,hh3];obtain h24|h24:=h24;obtain hh5|hh5:=lt_or_ge k 1;linarith only[bad,h0,h11,h19,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh5,my0];obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1;linarith only[bad,h0,h1,h11,h19,h20,h22,h24,h6,hh0,hh1,hh5,hh6,my0];linarith only[bad,h0,h11,h18,h19,h20,h6,h9,hh0,hh1,hh6,my0];obtain my4|my4|my4|my4|my4|my4|my4|my4:=my4;linarith only[bad,h0,h1,h19,h20,h22,h24,h6,h9,hh0,hh1,my0,my4];linarith only[bad,h11,h18,h19,h24,h6,h8,h9,hh0,hh1,hh3,my0,my4];linarith only[bad,h0,h18,h19,h2,h24,h3,h6,h9,hh0,hh1,my0,my4];linarith only[bad,h0,h1,h11,h19,h22,h24,h8,h9,hh0,hh1,hh3,my0,my4];linarith only[bad,h0,h19,h2,h20,h24,h3,h6,h9,hh0,hh1,my0,my4];linarith only[bad,h0,h1,h11,h18,h19,h22,h24,h8,hh0,hh1,hh3,my0,my4];linarith only[bad,h11,h18,h19,h24,h6,h8,h9,hh0,hh1,hh3,my0,my4];linarith only[bad,h0,h11,h18,h19,h24,h6,h8,h9,hh0,hh1,hh3,my4];linarith only[bad,h0,h18,h19,h22,h6,h9,hh0,hh1,my0];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h5: 0<= e := by omega
 have h6: 0<= 1-e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= z := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w) := by omega
 have h18: 0<= D+u-2*(u/2) := by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have h20: 0<= D+1 := by omega
 have h21: 0<= g-4 := by omega
 have h22: 0<= z /\ 0<= -(z) := by omega
 have h23: 0<= -v \/ 0<= e-1 := by omega
 have h24: 0<= r-g := by omega
 have h25: 0<= w+r-2*g \/ 0<= r+i-2*g := by omega
 have h27: 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r := by omega
 have h28: 0<= 2*r+i-w := by omega
 have my0: 0<= y+i := by exact mi0
 have my3: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0<= -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain h27|h27:=h27;obtain h25|h25:=h25;obtain hh4|hh4:=lt_or_ge i 1;obtain hh5|hh5:=lt_or_ge w 4;linarith only[bad,h0,h20,h21,h25,h5,h9,hh0,hh1,hh5,my0];obtain hh6|hh6:=lt_or_ge r 5;obtain hh7|hh7:=lt_or_ge (u/2) 1;linarith only[h11,h17,h19,h2,h3,h9,hh4,hh5,hh6,hh7];obtain h23|h23:=h23;linarith only[bad,h0,h1,h17,h18,h22,h23,h25,h27,h5,h9,hh0,hh1,hh6,hh7,my0];obtain hh9|hh9:=lt_or_ge ((r-e)/2) 2;linarith only[h12,h21,h24,h6,hh9];linarith only[h12,h23,hh6,hh9];obtain hh7|hh7:=lt_or_ge g 5;linarith only[bad,h0,h20,h27,h5,h9,hh0,hh1,hh6,hh7,my0];obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[h13,hh7,hh8];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];linarith only[bad,h0,h20,h25,h27,h5,h9,hh0,hh9,my0];linarith only[bad,h20,h24,h27,h5,h9,hh0,hh1,hh4,my0];linarith only[bad,h0,h20,h21,h25,h27,h5,h9,hh0,hh1,my0];obtain hh3|hh3:=lt_or_ge i 1;obtain hh4|hh4:=lt_or_ge w 4;linarith only[bad,h0,h10,h20,h21,h27,h5,h9,hh0,hh1,hh4,my0];obtain hh5|hh5:=lt_or_ge (u/2) 1;obtain hh6|hh6:=lt_or_ge g 5;linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h5,h9,hh0,hh1,hh4,hh5,hh6,my0];linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h27,h3,h5,h9,hh0,hh1,hh5,hh6,my0]
 obtain hh6|hh6:=lt_or_ge u 3;linarith only[bad,h0,h11,h17,h18,h2,h21,h24,h3,h5,h9,hh0,hh1,hh5,hh6,my0];obtain hh7|hh7:=lt_or_ge k 3;linarith only[h17,h2,h21,h22,h24,h3,h9,hh3,hh6,hh7];obtain h23|h23:=h23;obtain hh9|hh9:=lt_or_ge w 6;linarith only[bad,h0,h1,h15,h20,h23,h24,h27,h5,hh0,hh1,hh7,hh9,my0];obtain hh10|hh10:=lt_or_ge (g/4) 2;obtain hh11|hh11:=lt_or_ge k 4;obtain hh12|hh12:=lt_or_ge r 5;obtain hh13|hh13:=lt_or_ge (a/2) 1;linarith only[h15,h24,h27,hh12,hh13,hh9];obtain my3|my3|my3|my3|my3:=my3;obtain hh15|hh15:=lt_or_ge ((r-e)/2) 2;linarith only[h12,h21,h24,h6,hh15];linarith only[h12,hh12,hh15,my3];linarith only[hh3,my3];linarith only[h15,hh13,my3];linarith only[h2,h21,h27,h3,h9,hh11,hh12,hh3,my3];linarith only[bad,h0,h2,h20,h21,h24,h3,h5,h9,hh1,hh11,hh13,my3];linarith only[bad,h0,h13,h15,h20,h27,h5,h9,hh1,hh10,hh12,hh9,my0];obtain hh12|hh12:=lt_or_ge (u/2) 4;linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h20,h23,h24,h27,h5,hh1,hh10,hh11,hh12,my0];linarith only[bad,h0,h1,h13,h15,h17,h18,h22,h23,h24,h27,h28,h5,h9,hh1,hh10,hh12,my0];obtain hh11|hh11:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh11];linarith only[bad,h0,h15,h20,h24,h27,h5,h9,hh0,hh11,my0];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 2;linarith only[h12,h21,h24,h6,hh10];obtain hh11|hh11:=lt_or_ge g 5
 linarith only[bad,h0,h12,h15,h20,h23,h27,h9,hh0,hh1,hh10,hh11,my0];obtain hh12|hh12:=lt_or_ge (g/4) 2;linarith only[h13,hh11,hh12];obtain hh13|hh13:=lt_or_ge ((r-e)/2) 4;linarith only[h12,h13,h24,h6,hh12,hh13];linarith only[bad,h0,h12,h14,h15,h20,h23,h24,h27,h9,hh0,hh13,my0];linarith only[bad,h15,h20,h24,h27,h5,h9,hh0,hh1,hh3,my0];rw[if_pos (by omega : 0<g)]
 have h0: 0<= i := by omega
 have h5: 0<= e := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h21: 0<= g-4 := by omega
 have h24: 0<= k-r+w /\ 0<= -(k-r+w) := by omega
 have h29: 0<= r+i-g+1*D := by omega
 have my0: 0<= y+i := by exact mi0
 by_contra! neg73
 have bad: 0<= -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];linarith only[bad,h0,h24,h29,h5,h8,h9,hh0,hh1,my0];rw[if_pos (by omega : 0<g)]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h4: 0<= 1-i-v := by omega
 have h5: 0<= e := by omega
 have h6: 0<= 1-e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= z := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w) := by omega
 have h18: 0<= D+u-2*(u/2) := by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have h20: 0<= D+1 := by omega
 have h21: 0<= g-4 := by omega
 have h22: 0<= z /\ 0<= -(z) := by omega
 have h23: 0<= -v \/ 0<= e-1 := by omega
 have h24: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r) := by omega
 have h25: 0<= 2*r+i-4*v-w := by omega
 have h26: 0<= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0<= -v \/ 0<= a-1 /\ 0<= 1-a := by omega
 have my0: 0<= y+i := by exact mi0
 have my1: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0<= -1-((22)*k+(11)*r+(2)*e+(-14)*w+(-8)*g+(56)*i+(-11)*b+(-44)*v+(8)*(1*D)+(4)*(2*(a/2))+(7)*(8*(g/8))+(3)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain hh2|hh2:=lt_or_ge r 3;linarith only[h10,h21,h24,h25,h3,h4,hh2];obtain hh3|hh3:=lt_or_ge ((r-e)/2) 2;obtain my1|my1|my1|my1|my1:=my1;linarith only[h12,hh2,hh3,my1];linarith only[hh2,my1];linarith only[bad,h12,h15,h20,h21,h24,h26,h6,h9,hh1,hh3,my0,my1];obtain hh5|hh5:=lt_or_ge (g/4) 2;linarith only[bad,h12,h13,h20,h24,h9,hh0,hh1,hh2,hh3,hh5,my0,my1];linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh5];obtain hh6|hh6:=lt_or_ge i 1;obtain my2|my2|my2|my2|my2:=my2;linarith only[hh2,my2];linarith only[h12,hh2,hh3,my2];linarith only[h12,h21,h24,h26,h6,hh3,hh6,my2];linarith only[hh6,my2];obtain hh8|hh8:=lt_or_ge k 3;linarith only[h10,h12,h2,h21,h24,h3,h6,h9,hh3,hh6,hh8];obtain hh9|hh9:=lt_or_ge g 5;obtain hh10|hh10:=lt_or_ge w 6;obtain h27|h27:=h27;linarith only[bad,h0,h1,h10,h12,h20,h24,h27,hh0,hh1,hh10,hh2,hh3,hh8,my2];linarith only[h12,h21,h24,h27,h6,hh10,hh3];linarith only[h12,h26,h6,hh10,hh3,hh6,hh9];linarith only[h10,h12,h24,h26,h6,hh3,hh6,hh9];obtain hh7|hh7:=lt_or_ge (g/4) 2;linarith only[bad,h12,h13,h15,h20,h24,h9,hh0,hh1,hh2,hh3,hh6,hh7,my1];linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7];obtain hh4|hh4:=lt_or_ge (u/2) 1
 obtain my1|my1|my1|my1|my1:=my1;obtain hh6|hh6:=lt_or_ge ((r-e)/2) 3;linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh4,hh6,my0,my1];linarith only[bad,h0,h10,h11,h12,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh4,hh6,my0];linarith only[hh2,my1];linarith only[bad,h0,h11,h15,h17,h19,h2,h20,h21,h24,h3,h5,h9,hh1,hh4,my0,my1];linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh3,hh4,my0,my1];linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh4,my1];obtain hh5|hh5:=lt_or_ge k 3;obtain hh6|hh6:=lt_or_ge w 5;linarith only[bad,h0,h10,h12,h17,h18,h22,h24,h5,h9,hh0,hh1,hh3,hh4,hh5,hh6,my0];obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[bad,h12,h13,h15,h20,h24,h5,h9,hh0,hh1,hh3,hh7,hh8,my0];linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh5,hh8,my0];obtain h23|h23:=h23;obtain hh9|hh9:=lt_or_ge g 5;obtain hh10|hh10:=lt_or_ge w 6;linarith only[bad,h0,h1,h12,h20,h23,h5,hh0,hh1,hh10,hh3,hh5,hh9,my0];obtain hh11|hh11:=lt_or_ge i 1;obtain hh12|hh12:=lt_or_ge k 4;obtain my3|my3|my3|my3|my3:=my3;linarith only[bad,h0,h12,h15,h20,h24,h9,hh1,hh10,hh3,hh9,my0,my3];linarith only[hh11,my3];linarith only[h12,h24,h5,hh10,hh3,hh9,my3];linarith only[bad,h15,h2,h20,h21,h24,h3,h5,h9,hh1,hh11,hh12,my0,my3]
 obtain hh14|hh14:=lt_or_ge (a/2) 1;linarith only[h12,h15,h24,h5,hh10,hh14,hh3,hh9];linarith only[bad,h0,h12,h2,h20,h3,h5,h9,hh1,hh12,hh14,hh3,hh9,my3];linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h26,h5,hh1,hh12,hh3,hh9,my0];linarith only[bad,h1,h12,h15,h20,h23,h24,h5,h9,hh1,hh11,hh3,hh5,hh9,my0];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh14|hh14:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh10,hh14];obtain hh15|hh15:=lt_or_ge g 11;linarith only[bad,h0,h10,h20,h24,h25,h3,h5,h9,hh0,hh14,hh15,my0];obtain hh16|hh16:=lt_or_ge w 15;linarith only[bad,h0,h10,h20,h24,h5,h9,hh0,hh14,hh15,hh16,my0];obtain hh17|hh17:=lt_or_ge r 8;linarith only[bad,h10,h20,h24,h25,h3,h5,h9,hh0,hh14,hh16,hh17,my0];obtain hh19|hh19:=lt_or_ge k 8;linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh17,hh19,my0];obtain hh20|hh20:=lt_or_ge (u/2) 8;obtain hh21|hh21:=lt_or_ge g 13;linarith only[bad,h0,h1,h11,h17,h19,h20,h23,h5,h9,hh0,hh14,hh19,hh20,hh21,my0];linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh14,hh20,hh21,my0];obtain hh21|hh21:=lt_or_ge w 17;linarith only[bad,h0,h1,h10,h17,h18,h22,h24,h25,h5,h9,hh0,hh14,hh17,hh20,hh21,my0];obtain hh22|hh22:=lt_or_ge r 9;linarith only[bad,h1,h10,h20,h24,h25,h3,h5,hh0,hh14,hh19,hh21,hh22,my0];obtain hh23|hh23:=lt_or_ge g 13
 linarith only[bad,h0,h1,h15,h17,h18,h20,h22,h23,h24,h5,h9,hh14,hh20,hh22,hh23,my0];obtain hh24|hh24:=lt_or_ge (g/4) 4;linarith only[h13,hh23,hh24];obtain hh25|hh25:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh24,hh25];obtain hh26|hh26:=lt_or_ge g 23;linarith only[bad,h0,h10,h20,h24,h25,h3,h5,h9,hh0,hh25,hh26,my0];obtain hh27|hh27:=lt_or_ge (g/4) 6;linarith only[h13,hh26,hh27];obtain hh28|hh28:=lt_or_ge (u/2) 16;linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh27,hh28,my0];linarith only[bad,h0,h1,h10,h14,h17,h18,h20,h22,h24,h25,h3,h5,h9,hh0,hh28,my0];obtain hh8|hh8:=lt_or_ge g 5;linarith only[bad,h0,h12,h15,h20,h23,h24,h9,hh0,hh1,hh3,hh8,my0];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[h13,hh8,hh9];obtain hh16|hh16:=lt_or_ge i 1;obtain hh17|hh17:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh17,hh9];obtain hh18|hh18:=lt_or_ge w 15;linarith only[bad,h0,h10,h20,h23,h24,h26,h9,hh0,hh17,hh18,my0];obtain my1|my1|my1|my1|my1:=my1;linarith only[h23,my1];linarith only[h10,h23,h24,h26,hh16,hh18,my1];obtain hh21|hh21:=lt_or_ge (a/2) 1;linarith only[h15,hh21,my1];obtain hh22|hh22:=lt_or_ge (g/4) 4;linarith only[bad,h0,h13,h20,h23,h24,h26,h9,hh17,hh21,hh22,my0,my1];linarith only[bad,h0,h13,h14,h20,h23,h24,h26,h9,hh21,hh22,my0,my1];linarith only[hh16,my1]
 obtain hh21|hh21:=lt_or_ge (g/4) 4;linarith only[bad,h0,h10,h13,h20,h23,h24,h26,h9,hh0,hh17,hh21,my1];obtain hh25|hh25:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh21,hh25];linarith only[bad,h0,h10,h14,h20,h23,h24,h26,h9,hh0,hh25,my1];obtain hh17|hh17:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh17,hh9];obtain hh18|hh18:=lt_or_ge w 20;linarith only[bad,h10,h20,h23,h24,h25,h3,h9,hh0,hh16,hh17,hh18,my0];obtain hh20|hh20:=lt_or_ge ((r-e)/2) 5;linarith only[h12,h25,h3,h4,h6,hh18,hh20];linarith only[bad,h10,h12,h14,h20,h23,h24,h25,h3,h9,hh0,hh16,hh20,my0]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final73
section ProofsTLocalShort72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalShort72
section ProofsTLocalF2Wide73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGq (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 24*k+6*r-6*e-14*w-4*g+56*i-15*b-39*v+4*D+3*(a-a%2)+4*(g-g%8)+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h3: 0<= v := by omega
 have h6: 0<= 1-e := by omega
 have h7: 0<= r := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h14: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h18: 0<= D+1 := by omega
 have h19: 0<= g /\ 0<= -(g) := by omega
 have h20: 0<= r+i-w := by omega
 have h22: 0<= -v \/ 0<= r-2 /\ 0<= -w := by omega
 have h24: 0<= 1*D+k-r+w \/ 0<= 1*D-k+r-w := by omega
 have my0: 0<= y+i := by exact mi0
 have my4: 0<= k-1 \/ 0<= -1-k \/ 0<= r-2 \/ 0<= -r \/ 0<= w-1 \/ 0<= -1-w \/ 0<= i-1 \/ 0<= y-2 := by clear * - mi4 g0 ii;omega
 by_contra! neg73
 have bad: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h14,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h13,h19,hh1];obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0;linarith only[h11,h6,h7,hh2];obtain h24|h24:=h24;obtain h22|h22:=h22;obtain hh5|hh5:=lt_or_ge k 1;linarith only[bad,h0,h1,h11,h19,h20,h24,h3,h9,hh0,hh1,hh2,hh5,my0];obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1;linarith only[bad,h0,h1,h11,h19,h20,h22,h24,h6,hh0,hh1,hh5,hh6,my0];linarith only[bad,h0,h1,h11,h18,h19,h20,h3,h6,h9,hh0,hh1,hh6,my0];linarith only[bad,h0,h1,h19,h22,h24,h6,h8,h9,hh0,hh1,my0];obtain my4|my4|my4|my4|my4|my4|my4|my4:=my4;linarith only[bad,h0,h1,h11,h19,h20,h24,h6,h9,hh0,hh1,hh2,my0,my4];linarith only[bad,h1,h11,h18,h19,h3,h8,h9,hh0,hh1,hh2,my0,my4];linarith only[bad,h0,h1,h18,h19,h24,h3,h6,h9,hh0,hh1,my0,my4];linarith only[bad,h0,h1,h11,h19,h20,h24,h8,h9,hh0,hh1,hh2,my0,my4];linarith only[bad,h0,h1,h19,h20,h24,h3,h6,h9,hh0,hh1,my0,my4];linarith only[bad,h0,h1,h11,h18,h19,h8,h9,hh0,hh1,hh2,my0,my4];linarith only[bad,h1,h11,h18,h19,h24,h3,h6,h9,hh0,hh1,hh2,my0,my4];linarith only[bad,h0,h1,h11,h19,h24,h3,h6,h8,h9,hh0,hh1,hh2,my4];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h5: 0<= e := by omega
 have h6: 0<= 1-e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= z := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w) := by omega
 have h18: 0<= D+u-2*(u/2) := by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have h20: 0<= D+1 := by omega
 have h21: 0<= g-4 := by omega
 have h22: 0<= z /\ 0<= -(z) := by omega
 have h23: 0<= -v \/ 0<= e-1 := by omega
 have h24: 0<= r-g := by omega
 have h25: 0<= w+r-2*g \/ 0<= r+i-2*g := by omega
 have h27: 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r := by omega
 have h28: 0<= 2*r+i-w := by omega
 have my0: 0<= y+i := by exact mi0
 have my1: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain h27|h27:=h27;obtain h25|h25:=h25;obtain hh4|hh4:=lt_or_ge ((r-e)/2) 2;linarith only[h12,h21,h24,h6,hh4];obtain hh5|hh5:=lt_or_ge w 3;linarith only[bad,h0,h1,h20,h21,h25,h3,h6,h9,hh0,hh1,hh5,my0];obtain hh6|hh6:=lt_or_ge k 2;linarith only[bad,h12,h2,h20,h25,h3,h6,h9,hh0,hh1,hh4,hh5,hh6,my0];obtain my1|my1|my1|my1|my1:=my1;obtain hh9|hh9:=lt_or_ge u 2;linarith only[bad,h0,h1,h11,h17,h20,h25,h3,h9,hh0,hh1,hh6,hh9,my0,my1];obtain hh10|hh10:=lt_or_ge (u/2) 1;linarith only[h19,hh10,hh9];obtain hh11|hh11:=lt_or_ge D 0;obtain h23|h23:=h23;obtain hh13|hh13:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h13,h17,h18,h22,h23,h27,h9,hh0,hh1,hh10,hh11,hh13,my0,my1];linarith only[bad,h0,h1,h13,h14,h20,h25,h27,h3,h9,hh0,hh13,my0,my1];linarith only[h23,my1];linarith only[bad,h0,h1,h25,h27,h3,h9,hh0,hh1,hh11,my0,my1];linarith only[h21,h24,my1];obtain hh9|hh9:=lt_or_ge (a/2) 1;linarith only[h15,hh9,my1];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h12,h13,h20,h27,h3,h6,h9,hh1,hh10,hh4,hh9,my0];linarith only[bad,h0,h1,h13,h14,h20,h25,h27,h3,h6,h9,hh10,hh9,my0];linarith only[bad,h1,h20,h24,h27,h3,h6,h9,hh0,hh1,my0,my1]
 obtain hh9|hh9:=lt_or_ge g 5;obtain hh10|hh10:=lt_or_ge (u/2) 1;linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h3,h6,h9,hh0,hh1,hh10,hh4,hh9,my1];linarith only[bad,h0,h1,h12,h17,h18,h22,h27,h3,h6,h9,hh0,hh1,hh10,hh4,hh9,my1];obtain hh10|hh10:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh9];obtain hh11|hh11:=lt_or_ge ((r-e)/2) 4;linarith only[h12,h13,h24,h6,hh10,hh11];linarith only[bad,h0,h1,h12,h14,h20,h27,h3,h6,h9,hh0,hh11,my1];linarith only[bad,h0,h1,h20,h21,h25,h27,h3,h6,h9,hh0,hh1,my0];obtain hh3|hh3:=lt_or_ge ((r-e)/2) 2;linarith only[h12,h21,h24,h6,hh3];obtain hh4|hh4:=lt_or_ge (u/2) 1;obtain my1|my1|my1|my1|my1:=my1;linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h27,h3,h9,hh0,hh1,hh4,my0,my1];linarith only[h21,h24,my1];linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h21,h27,h3,h6,h9,hh1,hh4,my0,my1];linarith only[bad,h1,h10,h11,h12,h17,h19,h20,h27,h3,h6,h9,hh0,hh1,hh3,hh4,my0,my1];obtain my2|my2|my2|my2|my2:=my2;linarith only[h21,h24,my2];linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h27,h3,h9,hh0,hh1,hh4,my1,my2];linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h27,h3,h6,h9,hh0,hh1,hh3,hh4,my1,my2];linarith only[bad,h1,h11,h12,h17,h19,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4,my1,my2];linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h27,h3,h6,h9,hh0,hh1,hh3,hh4,my2];obtain hh5|hh5:=lt_or_ge k 3
 linarith only[bad,h12,h17,h18,h2,h22,h24,h3,h9,hh0,hh1,hh3,hh4,hh5,my0];obtain hh6|hh6:=lt_or_ge w 6;obtain h23|h23:=h23;linarith only[bad,h0,h1,h12,h20,h23,h24,h6,hh0,hh1,hh3,hh5,hh6,my0];obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h12,h13,h15,h20,h23,h27,h9,hh1,hh3,hh5,hh6,hh8,my0];linarith only[bad,h0,h1,h10,h13,h14,h17,h18,h19,h22,h27,h6,h9,hh0,hh4,hh6,hh8,my0];obtain hh7|hh7:=lt_or_ge (a/2) 1;obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[h13,h15,h24,h27,hh6,hh7,hh8];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];linarith only[bad,h0,h1,h15,h20,h24,h27,h3,h6,h9,hh0,hh9,my0];obtain my3|my3|my3|my3|my3:=my3;obtain hh9|hh9:=lt_or_ge (u/2) 2;linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h27,h3,h6,h9,hh1,hh5,hh7,hh9,my0];obtain hh10|hh10:=lt_or_ge u 5;linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h27,h3,h6,h9,hh1,hh10,hh3,hh7,hh9,my0];obtain hh11|hh11:=lt_or_ge w 7;linarith only[bad,h0,h1,h12,h15,h17,h20,h22,h27,h9,hh1,hh10,hh11,hh3,hh7,my0,my3];obtain hh12|hh12:=lt_or_ge k 4;obtain hh13|hh13:=lt_or_ge i 1;linarith only[h2,h3,h9,hh11,hh12,hh13];linarith only[bad,h1,h15,h20,h24,h27,h3,h6,h9,hh1,hh13,hh7,my0];obtain hh13|hh13:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h12,h13,h15,h20,h27,h3,h9,hh1,hh12,hh13,hh3,my0,my3]
 obtain hh14|hh14:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh13,hh14];linarith only[bad,h0,h1,h15,h20,h24,h27,h3,h6,h9,hh14,hh7,my0];linarith only[bad,h1,h15,h20,h24,h27,h3,h6,h9,hh1,hh7,my0,my3];linarith only[h15,hh7,my3];obtain hh9|hh9:=lt_or_ge k 4;obtain hh10|hh10:=lt_or_ge (u/2) 2;linarith only[bad,h0,h1,h11,h17,h19,h20,h27,h3,h6,h9,hh1,hh10,hh5,hh7,my0,my3];linarith only[bad,h12,h17,h18,h2,h20,h22,h27,h3,h9,hh1,hh10,hh3,hh7,hh9,my0,my3];obtain hh10|hh10:=lt_or_ge (a/2) 2;obtain hh11|hh11:=lt_or_ge ((r-e)/2) 3;obtain h23|h23:=h23;obtain hh13|hh13:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h12,h13,h15,h20,h23,h24,h27,hh1,hh10,hh13,hh3,hh9,my0];linarith only[h12,h13,h24,h6,hh11,hh13];obtain hh13|hh13:=lt_or_ge (g/4) 2;linarith only[bad,h0,h1,h12,h13,h15,h20,h23,h27,h9,hh1,hh10,hh13,hh3,hh9,my0];linarith only[h12,h13,h24,h6,hh11,hh13];obtain hh12|hh12:=lt_or_ge w 8;linarith only[bad,h0,h1,h12,h20,h27,h6,h9,hh1,hh11,hh12,hh7,hh9,my0,my3];obtain hh13|hh13:=lt_or_ge g 6;linarith only[h12,h15,h27,h5,hh10,hh11,hh12,hh13];obtain hh14|hh14:=lt_or_ge (g/4) 2;linarith only[h13,hh13,hh14];obtain hh15|hh15:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh14,hh15];linarith only[bad,h0,h1,h15,h20,h24,h27,h3,h6,h9,hh15,hh7,my0];obtain hh11|hh11:=lt_or_ge r 5
 linarith only[bad,h0,h1,h12,h20,h24,h28,h3,h9,hh1,hh10,hh11,hh3,my0];obtain hh12|hh12:=lt_or_ge g 5;linarith only[bad,h0,h1,h15,h20,h27,h3,h6,h9,hh1,hh10,hh11,hh12,my0];obtain hh13|hh13:=lt_or_ge (g/4) 2;linarith only[h13,hh12,hh13];obtain hh14|hh14:=lt_or_ge ((r-e)/2) 4;linarith only[h12,h13,h24,h6,hh13,hh14];linarith only[bad,h0,h1,h12,h14,h15,h20,h24,h27,h3,h6,h9,hh10,hh14,my0];obtain hh9|hh9:=lt_or_ge e 1;linarith only[bad,h0,h1,h15,h20,h24,h27,h3,h9,hh1,hh7,hh9,my3];obtain hh10|hh10:=lt_or_ge g 5;linarith only[bad,h0,h1,h12,h15,h20,h27,h3,h9,hh1,hh10,hh3,hh7,hh9,my3];obtain hh11|hh11:=lt_or_ge (g/4) 2;linarith only[h13,hh10,hh11];obtain hh12|hh12:=lt_or_ge ((r-e)/2) 4;linarith only[h12,h13,h24,h6,hh11,hh12];linarith only[bad,h0,h1,h12,h14,h15,h20,h24,h27,h3,h6,h9,hh12,hh7,my3]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h6: 0<= 1-e := by omega
 have h7: 0<= r := by omega
 have h8: 0<= k+i := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h21: 0<= g-4 := by omega
 have h24: 0<= k-r+w /\ 0<= -(k-r+w) := by omega
 have h29: 0<= r+i-g+1*D := by omega
 have my0: 0<= y+i := by exact mi0
 have my1: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 by_contra! neg73
 have bad: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh2|hh2:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh2];obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh3];obtain hh4|hh4:=lt_or_ge i 1;obtain hh8|hh8:=lt_or_ge e 1;linarith only[bad,h0,h1,h24,h29,h3,h8,h9,hh0,hh2,hh8,my0];obtain hh9|hh9:=lt_or_ge k 1;linarith only[h12,h2,h24,h3,h9,hh3,hh4,hh8,hh9];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 1;linarith only[bad,h0,h1,h12,h24,h29,h6,h9,hh0,hh10,hh2,hh9,my0];obtain my1|my1|my1|my1|my1:=my1;linarith only[hh8,my1];linarith only[h12,hh10,hh8,my1];obtain hh12|hh12:=lt_or_ge (a/2) 1;linarith only[h15,hh12,my1];linarith only[bad,h0,h1,h24,h29,h3,h6,h9,hh12,hh2,hh9,my0];linarith only[hh4,my1];linarith only[bad,h0,h1,h24,h29,h3,h6,h9,hh0,hh2,hh9,my1];linarith only[bad,h1,h12,h24,h29,h3,h6,h9,hh0,hh2,hh3,hh4,my0]
 have h0: 0<= i := by omega
 have h1: 0<= i-b := by omega
 have h2: 0<= b := by omega
 have h3: 0<= v := by omega
 have h4: 0<= 1-i-v := by omega
 have h5: 0<= e := by omega
 have h6: 0<= 1-e := by omega
 have h9: 0<= 2*k-w-4*v+3*i-b := by omega
 have h10: 0<= a := by omega
 have h11: 0<= z := by omega
 have h12: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by omega
 have h13: 0<= g-4*(g/4) /\ 0<= -(g-4*(g/4)) := by omega
 have h14: 0<= g-8*(g/8) /\ 0<= 7+8*(g/8)-g := by omega
 have h15: 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have h17: 0<= 1*u-z-k+r-w /\ 0<= -(1*u-z-k+r-w) := by omega
 have h18: 0<= D+u-2*(u/2) := by omega
 have h19: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have h20: 0<= D+1 := by omega
 have h21: 0<= g-4 := by omega
 have h22: 0<= z /\ 0<= -(z) := by omega
 have h24: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r) := by omega
 have h25: 0<= 2*r+i-4*v-w := by omega
 have h26: 0<= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27: 0<= -v \/ 0<= a-1 /\ 0<= 1-a := by omega
 have my0: 0<= y+i := by exact mi0
 have my1: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 have my2: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3 := by clear * - mi2 ge ii an eu;omega
 have my3: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have bad: 0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y) := by clear * - neg73;omega
 obtain hh0|hh0:=lt_or_ge (a/2) 0;linarith only[h10,h15,hh0];obtain hh1|hh1:=lt_or_ge (g/8) 0;linarith only[h14,h21,hh1];obtain hh2|hh2:=lt_or_ge r 3;linarith only[h10,h21,h24,h25,h3,h4,hh2];obtain hh3|hh3:=lt_or_ge ((r-e)/2) 2;obtain my1|my1|my1|my1|my1:=my1;linarith only[h12,hh2,hh3,my1];linarith only[hh2,my1];linarith only[h12,h21,h24,h26,h3,h4,h6,hh3,my1];obtain hh6|hh6:=lt_or_ge k 2;linarith only[bad,h10,h2,h20,h24,h3,h6,h9,hh0,hh1,hh2,hh6,my0,my1];obtain hh7|hh7:=lt_or_ge (g/4) 2;linarith only[bad,h1,h13,h20,h24,h4,h6,hh0,hh1,hh2,hh6,hh7,my0,my1];linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7];obtain hh6|hh6:=lt_or_ge i 1;obtain my2|my2|my2|my2|my2:=my2;linarith only[hh2,my2];linarith only[h12,hh2,hh3,my2];linarith only[h12,h21,h24,h26,h6,hh3,hh6,my2];linarith only[hh6,my2];obtain hh8|hh8:=lt_or_ge k 3;linarith only[h10,h12,h2,h21,h24,h3,h6,h9,hh3,hh6,hh8];obtain hh9|hh9:=lt_or_ge g 5;obtain hh10|hh10:=lt_or_ge w 6;obtain h27|h27:=h27;linarith only[bad,h0,h1,h10,h20,h24,h27,h6,hh0,hh1,hh10,hh2,hh8,my2];linarith only[h12,h21,h24,h27,h6,hh10,hh3];linarith only[h12,h26,h6,hh10,hh3,hh6,hh9];linarith only[h10,h12,h24,h26,h6,hh3,hh6,hh9];obtain hh7|hh7:=lt_or_ge (g/4) 2;linarith only[bad,h1,h13,h15,h20,h24,h3,h6,h9,hh0,hh1,hh2,hh6,hh7,my1]
 linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7];obtain hh4|hh4:=lt_or_ge (u/2) 1;obtain my1|my1|my1|my1|my1:=my1;linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h24,h3,h9,hh0,hh1,hh4,my0,my1];linarith only[hh2,my1];linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h21,h24,h3,h6,h9,hh1,hh4,my0,my1];linarith only[bad,h1,h10,h11,h12,h17,h19,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4,my0,my1];obtain my2|my2|my2|my2|my2:=my2;linarith only[hh2,my2];linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h24,h3,h9,hh0,hh1,hh4,my1,my2];linarith only[bad,h0,h1,h11,h12,h15,h17,h19,h20,h24,h3,h6,h9,hh1,hh3,hh4,my1,my2];linarith only[bad,h1,h10,h11,h12,h17,h19,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4,my1,my2];linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4,my2];obtain hh5|hh5:=lt_or_ge w 5;linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh5,my0];obtain hh6|hh6:=lt_or_ge k 3;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];linarith only[bad,h10,h12,h2,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh6,hh7,my0];obtain hh7|hh7:=lt_or_ge g 5;obtain hh8|hh8:=lt_or_ge v 1;obtain hh9|hh9:=lt_or_ge w 6;linarith only[bad,h0,h1,h12,h20,hh0,hh1,hh3,hh6,hh7,hh8,hh9,my0];obtain hh10|hh10:=lt_or_ge i 1;obtain hh11|hh11:=lt_or_ge k 4;obtain hh12|hh12:=lt_or_ge (a/2) 2
 obtain hh13|hh13:=lt_or_ge (a/2) 1;linarith only[h12,h15,h24,h5,hh13,hh3,hh7,hh9];obtain hh14|hh14:=lt_or_ge D 0;obtain my3|my3|my3|my3|my3:=my3;obtain hh16|hh16:=lt_or_ge (u/2) 2;linarith only[h11,h15,h17,h19,h24,hh12,hh16,hh6,hh7,hh9];linarith only[h12,h15,h17,h18,h22,h24,hh11,hh12,hh14,hh16,hh3,hh7,my3];linarith only[hh10,my3];linarith only[h15,hh13,my3];obtain hh16|hh16:=lt_or_ge (u/2) 2;linarith only[h11,h15,h17,h19,h24,hh12,hh16,hh6,hh7,hh9];linarith only[h17,h18,h2,h21,h22,h24,h3,h9,hh10,hh11,hh14,hh16,my3];linarith only[bad,h0,h1,h12,h20,h3,h9,hh1,hh11,hh13,hh3,hh7,my3];linarith only[bad,h0,h1,h12,h3,h9,hh1,hh11,hh13,hh14,hh3,hh7,my0];linarith only[bad,h15,h2,h20,h21,h24,h3,h6,h9,hh1,hh10,hh11,hh12,my0];linarith only[bad,h0,h1,h12,h15,h20,h24,h26,h6,hh1,hh11,hh3,hh7,hh8,my0];linarith only[bad,h1,h12,h15,h20,h24,h26,h5,h9,hh1,hh10,hh3,hh6,hh7,my0];linarith only[bad,h0,h1,h12,h15,h20,h24,h25,h9,hh1,hh3,hh5,hh7,hh8,my0];obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[h13,hh7,hh8];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[h13,h14,hh8,hh9];obtain hh10|hh10:=lt_or_ge w 12;linarith only[bad,h0,h1,h10,h20,h24,h26,h3,h6,h9,hh0,hh10,hh9,my0];obtain hh11|hh11:=lt_or_ge ((r-e)/2) 3;linarith only[bad,h1,h10,h12,h20,h24,h25,h3,h6,h9,hh0,hh10,hh11,hh9,my0];obtain hh12|hh12:=lt_or_ge k 7
 linarith only[bad,h0,h10,h12,h2,h20,h24,h3,h6,h9,hh0,hh11,hh12,hh9,my0];obtain hh13|hh13:=lt_or_ge v 1;obtain hh14|hh14:=lt_or_ge g 11;linarith only[bad,h0,h1,h15,h20,h24,h26,h6,hh0,hh12,hh13,hh14,hh9,my0];obtain hh15|hh15:=lt_or_ge r 8;linarith only[bad,h1,h10,h20,h24,h25,h3,h6,hh0,hh12,hh14,hh15,hh9,my0];obtain hh16|hh16:=lt_or_ge (g/4) 3;linarith only[h13,hh14,hh16];obtain hh17|hh17:=lt_or_ge (u/2) 8;obtain my1|my1|my1|my1|my1:=my1;linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h24,h3,h9,hh0,hh16,hh17,hh9,my0,my1];linarith only[hh15,my1];linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h20,h24,h3,h6,h9,hh16,hh17,hh9,my0,my1];linarith only[bad,h1,h10,h11,h17,h19,h20,h24,h3,h6,h9,hh0,hh15,hh17,hh9,my0,my1];obtain my2|my2|my2|my2|my2:=my2;linarith only[hh15,my2];linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h24,h3,h9,hh0,hh16,hh17,hh9,my1,my2];linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h24,h3,h6,h9,hh0,hh16,hh17,hh9,my1,my2];linarith only[bad,h1,h10,h11,h17,h19,h20,h24,h3,h6,h9,hh0,hh15,hh17,hh9,my1,my2];linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h24,h3,h6,h9,hh0,hh16,hh17,hh9,my2];obtain hh18|hh18:=lt_or_ge ((r-e)/2) 4;linarith only[h12,h6,hh15,hh18];obtain hh19|hh19:=lt_or_ge w 17;linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h3,h9,hh0,hh15,hh17,hh18,hh19,hh9,my0]
 obtain hh20|hh20:=lt_or_ge (g/4) 4;linarith only[bad,h0,h1,h13,h15,h17,h18,h22,h24,h26,h3,h5,h9,hh17,hh19,hh20,hh9,my0];obtain hh22|hh22:=lt_or_ge (g/8) 2;linarith only[h13,h14,hh20,hh22];obtain hh23|hh23:=lt_or_ge w 28;linarith only[bad,h0,h1,h10,h20,h24,h26,h3,h6,h9,hh0,hh22,hh23,my0];obtain hh24|hh24:=lt_or_ge ((r-e)/2) 7;linarith only[bad,h1,h10,h12,h20,h24,h25,h3,h6,h9,hh0,hh22,hh23,hh24,my0];obtain hh25|hh25:=lt_or_ge k 15;linarith only[bad,h0,h10,h12,h2,h20,h24,h3,h6,h9,hh0,hh22,hh24,hh25,my0];obtain hh26|hh26:=lt_or_ge g 23;linarith only[bad,h0,h1,h15,h20,h24,h26,h6,hh0,hh13,hh22,hh25,hh26,my0];obtain hh27|hh27:=lt_or_ge (g/4) 6;linarith only[h13,hh26,hh27];obtain hh28|hh28:=lt_or_ge (g/8) 3;linarith only[h13,h14,hh27,hh28];linarith only[bad,h0,h1,h10,h14,h20,h24,h26,h3,h6,h9,hh0,hh28,my0];linarith only[bad,h0,h1,h10,h14,h20,h24,h25,h6,h9,hh0,hh13,hh9,my0]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide73
