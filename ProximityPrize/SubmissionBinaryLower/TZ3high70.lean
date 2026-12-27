import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Round71
set_option Elab.async false

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
structure Once71 (b k r w g a M:ℤ):Prop where
  get:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤M
structure Five72 (i b v e k r w g a Fm:ℤ):Prop where
  get:i=0 → b=0 → v=0 → e=1 → k=7 → r=7 → w=12 → g=8 → a=3 → 1≤Fm
structure Out72 (i b v e k r w g a U:ℤ):Prop where
  get:i=0 → b=0 → v=0 → e=0 → k=7 → r=6 → w=11 → g=8 → a=1 → 1≤U
theorem frthin369 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 67*k+31*r-9*e-48*w-11*g+142*i-16*b-119*v+11*(4*D)+1*(a-a%2)+16*(g-g%16)+25*y+16*M+29*Fm+5*U:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 4*(u-z/4)-k+r-w ∧ 0 ≤ -(4*(u-z/4)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have kcut72 : 0 ≤ 2*k-w-4*v+3*i-b+r+i-w+b-e := by clear * - so wi er bi bn iv eu ii en vn;omega
  have h21 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h22 : 0 ≤ r+i-w := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h26 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  have h28 : 0 ≤ y := yn
  have mn71 : 0 ≤ M := by omega
  have fn72 : 0 ≤ Fm := fn
  have un72 : 0 ≤ U := nu72
  by_contra! bad64
  have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h21,hh1]
   ·rcases lt_or_ge (u-z/4) (0) with hh2|hh2
    ·linarith only[bad,fn72,h0,h15,h18,h2,h21,h28,h6,h7,h8,h9,hh0,hh1,hh2,mn71,un72]
    ·rcases h26 with h26|h26
     ·rcases h24 with h24|h24
      ·linarith only[bad,fn72,h0,h21,h22,h24,h26,h28,h5,h7,h9,hh0,hh1,kcut72,mn71,un72]
      ·linarith only[bad,fn72,h0,h2,h21,h24,h26,h28,h4,h6,h9,hh0,hh1,mn71,un72]
     ·linarith only[bad,fn72,h0,h15,h2,h21,h26,h28,h7,h8,h9,hh0,hh1,hh2,kcut72,mn71,un72]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  have h33 : 0 ≤ y := yn
  have h34 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  have mn71 : 0 ≤ M := by omega
  have fn72 : 0 ≤ Fm := fn
  have un72 : 0 ≤ U := nu72
  by_contra! bad64
  have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h23,hh1]
   ·rcases h31 with h31|h31
    ·rcases ktwo72 with ktwo72|ktwo72
     ·linarith only[h31,ktwo72]
     ·linarith only[bad,fn72,h0,h2,h20,h23,h28,h3,h33,h5,h9,hh0,hh1,ktwo72,mn71,un72]
    ·rcases ktwo72 with ktwo72|ktwo72
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h23,h28,h6,hh4]
      ·rcases lt_or_ge u (2) with hh5|hh5
       ·linarith only[h11,h17,h2,h23,h28,h3,h9,hh5,ktwo72]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·linarith only[h19,hh5,hh6]
        ·rcases lt_or_ge a (3) with hh7|hh7
         ·linarith only[bad,fn72,h0,h15,h17,h18,h2,h24,h28,h31,h33,h4,h6,h9,hh1,hh6,hh7,mn71,un72]
         ·rcases lt_or_ge k (6) with hh8|hh8
          ·linarith only[bad,fn72,h12,h15,h17,h18,h2,h24,h28,h3,h31,h33,h4,h9,hh1,hh4,hh6,hh8,mn71,node69,un72]
          ·rcases lt_or_ge u (3) with hh9|hh9
           ·linarith only[bad,fn72,h0,h11,h12,h15,h17,h18,h2,h31,h33,h6,h9,hh1,hh4,hh6,hh7,hh8,hh9,mn71,un72]
           ·rcases thin69 with thin69|thin69|thin69
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·linarith only[h14,hh12,thin69]
             ·rcases lt_or_ge (g/8) (4) with hh13|hh13
              ·linarith only[bad,fn72,h0,h13,h15,h2,h20,h28,h3,h31,h32,h33,h6,h9,hh12,hh13,mn71,un72]
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·linarith only[h13,h14,hh13,hh15]
               ·linarith only[bad,fn72,h0,h14,h15,h2,h20,h28,h3,h31,h32,h33,h6,h9,hh15,mn71,un72]
            ·linarith only[h23,h28,thin69]
            ·rcases lt_or_ge (a/2) (5) with hh12|hh12
             ·rcases three68 with three68|three68
              ·rcases lt_or_ge r (11) with hh14|hh14
               ·linarith only[bad,fn72,h0,h1,h15,h17,h20,h24,h28,h31,h33,h6,hh1,hh14,hh9,mn71,thin69,three68,un72]
               ·rcases lt_or_ge w (15) with hh15|hh15
                ·linarith only[bad,fn72,h0,h1,h15,h17,h20,h24,h28,h31,h33,h6,hh1,hh14,hh15,hh9,mn71,three68,un72]
                ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                 ·linarith only[h13,h15,h31,hh12,hh14,hh15,hh16]
                 ·rcases h34 with h34|h34|h34|h34|h34
                  ·linarith only[bad,fn72,h0,h13,h14,h15,h2,h20,h28,h3,h31,h33,h34,h9,hh16,mn71,thin69,un72]
                  ·linarith only[h34,hh7]
                  ·linarith only[bad,fn72,h13,h14,h15,h2,h20,h28,h3,h31,h33,h34,h6,h9,hh16,mn71,thin69,un72]
                  ·linarith only[h34,three68]
                  ·linarith only[bad,fn72,h0,h13,h14,h15,h2,h20,h28,h3,h31,h34,h6,h9,hh16,mn71,thin69,un72]
              ·linarith only[hh7,three68]
             ·rcases h34 with h34|h34|h34|h34|h34
              ·linarith only[bad,fn72,h0,h15,h17,h2,h20,h23,h24,h31,h33,h34,h9,hh1,hh12,hh9,mn71,thin69,un72]
              ·linarith only[h15,h34,hh12]
              ·linarith only[bad,fn72,h15,h17,h2,h20,h24,h31,h33,h34,h4,h6,h9,hh1,hh12,hh9,mn71,thin69,un72]
              ·linarith only[bad,fn72,h0,h15,h2,h20,h23,h31,h33,h34,h6,h9,hh1,hh12,mn71,thin69,un72]
              ·linarith only[bad,fn72,h0,h15,h17,h2,h20,h23,h24,h31,h34,h6,h9,hh1,hh12,hh9,mn71,thin69,un72]
     ·linarith only[bad,fn72,h0,h10,h20,h23,h28,h3,h31,h33,h5,h9,hh0,hh1,ktwo72,mn71,un72]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have h23 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h32 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h33 : 0 ≤ D-2*(n/2) := by omega
  have h34 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  have h35 : 0 ≤ y := yn
  have mn71 : 0 ≤ M := by omega
  have fn72 : 0 ≤ Fm := fn
  have un72 : 0 ≤ U := nu72
  by_contra! bad64
  have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
  rcases ktwo72 with ktwo72|ktwo72
  ·linarith only[h28,h8,ktwo72]
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h15,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h14,h23,hh2]
    ·rcases h32 with h32|h32
     ·linarith only[bad,fn72,h0,h10,h2,h23,h28,h3,h32,h33,h34,h35,h9,hh1,hh2,ktwo72,mn71,un72]
     ·rcases lt_or_ge (n/2) (1) with hh6|hh6
      ·linarith only[bad,fn72,h0,h2,h23,h28,h3,h32,h33,h34,h35,h6,h9,hh1,hh2,hh6,mn71,un72]
      ·rcases lt_or_ge g (9) with hh7|hh7
       ·linarith only[bad,fn72,h0,h1,h33,h35,h5,h7,h8,h9,hh1,hh2,hh6,hh7,ktwo72,mn71,un72]
       ·rcases lt_or_ge (g/8) (2) with hh8|hh8
        ·linarith only[h13,hh7,hh8]
        ·rcases lt_or_ge (n/2) (2) with hh9|hh9
         ·linarith only[bad,fn72,h0,h13,h14,h2,h28,h3,h32,h33,h34,h35,h6,h9,hh1,hh8,hh9,mn71,un72]
         ·linarith only[bad,fn72,h0,h1,h13,h14,h33,h35,h5,h7,h8,h9,hh1,hh8,hh9,ktwo72,mn71,un72]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h32 : 0 ≤ y := yn
  have h33 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  have mn71 : 0 ≤ M := by omega
  have fn72 : 0 ≤ Fm := fn
  have un72 : 0 ≤ U := nu72
  have spot72 : 0 ≤ i-1 ∨ 0 ≤ -i-1 ∨ 0 ≤ b-1 ∨ 0 ≤ -b-1 ∨ 0 ≤ v-1 ∨ 0 ≤ -v-1 ∨ 0 ≤ -e ∨ 0 ≤ e-2 ∨ 0 ≤ 6-k ∨ 0 ≤ k-8 ∨ 0 ≤ 6-r ∨ 0 ≤ r-8 ∨ 0 ≤ 11-w ∨ 0 ≤ w-13 ∨ 0 ≤ 7-g ∨ 0 ≤ g-9 ∨ 0 ≤ 2-a ∨ 0 ≤ a-4 ∨ 0 ≤ Fm-1 := by clear * - five;have rule:=five.get;clear five;omega
  have out72 : 0 ≤ i-1 ∨ 0 ≤ -i-1 ∨ 0 ≤ b-1 ∨ 0 ≤ -b-1 ∨ 0 ≤ v-1 ∨ 0 ≤ -v-1 ∨ 0 ≤ -e-1 ∨ 0 ≤ e-1 ∨ 0 ≤ 6-k ∨ 0 ≤ k-8 ∨ 0 ≤ 5-r ∨ 0 ≤ r-7 ∨ 0 ≤ 10-w ∨ 0 ≤ w-12 ∨ 0 ≤ 7-g ∨ 0 ≤ g-9 ∨ 0 ≤ -a ∨ 0 ≤ a-2 ∨ 0 ≤ U-1 := by clear * - out;have rule:=out.get;clear out;omega
  have spot71 : 0 ≤ -b ∨ 0 ≤ b-2 ∨ 0 ≤ 5-k ∨ 0 ≤ k-7 ∨ 0 ≤ 6-r ∨ 0 ≤ r-8 ∨ 0 ≤ 12-w ∨ 0 ≤ w-14 ∨ 0 ≤ 7-g ∨ 0 ≤ g-9 ∨ 0 ≤ 3-a ∨ 0 ≤ a-5 ∨ 0 ≤ M-1 := by clear * - spot;have rule:=spot.get;clear spot;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h23,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h23,h28,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,fn72,h1,h10,h12,h17,h20,h23,h24,h28,h29,h3,h32,h6,hh0,hh1,hh2,hh3,mn71,un72]
    ·rcases ktwo72 with ktwo72|ktwo72
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·linarith only[h0,h10,h23,h28,hh4,ktwo72]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·linarith only[h11,h17,h19,h2,h3,h4,h9,hh4,hh5,ktwo72]
       ·rcases three68 with three68|three68
        ·rcases lt_or_ge w (10) with hh7|hh7
         ·linarith only[bad,fn72,h0,h1,h10,h12,h17,h18,h19,h23,h24,h28,h32,hh0,hh1,hh2,hh5,hh7,mn71,three68,un72]
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases lt_or_ge k (5) with hh10|hh10
            ·linarith only[bad,fn72,h12,h13,h15,h17,h18,h19,h2,h24,h28,h3,h32,h9,hh1,hh10,hh2,hh5,hh9,mn71,node69,un72]
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge k (8) with hh12|hh12
              ·rcases lt_or_ge u (3) with hh13|hh13
               ·rcases h33 with h33|h33|h33|h33|h33
                ·linarith only[h11,h12,h17,h33,hh10,hh13,hh7,hh8]
                ·linarith only[h11,h13,h17,h28,h33,hh10,hh13,hh7,hh9]
                ·linarith only[h33,hh11]
                ·linarith only[h33,three68]
                ·linarith only[bad,fn72,h0,h11,h12,h13,h17,h18,h2,h33,h9,hh0,hh1,hh10,hh13,hh2,hh5,hh7,hh9,mn71,un72]
               ·rcases lt_or_ge k (7) with hh14|hh14
                ·linarith only[h12,h13,h17,h24,h30,hh11,hh13,hh14,hh2,hh9,node69]
                ·rcases out72 with out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72
                 ·linarith only[hh11,out72]
                 ·linarith only[h0,out72]
                 ·linarith only[h1,hh11,out72]
                 ·linarith only[h2,out72]
                 ·linarith only[out72,three68]
                 ·linarith only[h3,out72]
                 ·linarith only[h5,out72]
                 ·rcases spot72 with spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72
                  ·linarith only[hh11,spot72]
                  ·linarith only[h0,spot72]
                  ·linarith only[h1,hh11,spot72]
                  ·linarith only[h2,spot72]
                  ·linarith only[spot72,three68]
                  ·linarith only[h3,spot72]
                  ·linarith only[out72,spot72]
                  ·linarith only[h6,spot72]
                  ·linarith only[hh14,spot72]
                  ·linarith only[hh12,spot72]
                  ·linarith only[h12,hh2,out72,spot72]
                  ·linarith only[h12,h6,hh8,spot72]
                  ·linarith only[h12,h17,h24,hh12,hh13,hh2,out72,spot72]
                  ·linarith only[h12,h13,h30,h6,hh11,hh8,hh9,spot72]
                  ·linarith only[h23,spot72]
                  ·linarith only[h13,hh9,spot72]
                  ·linarith only[h12,h13,h17,h24,h28,hh12,hh13,hh2,hh9,out72,spot72]
                  ·linarith only[h12,h23,h28,h30,h6,hh11,hh8,spot72]
                  ·linarith only[bad,h0,h1,h12,h13,h15,h20,h28,h30,h32,hh1,hh14,hh8,hh9,mn71,out72,spot72,three68,un72]
                 ·linarith only[hh14,out72]
                 ·linarith only[hh12,out72]
                 ·linarith only[h12,h5,hh2,out72]
                 ·rcases spot72 with spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72
                  ·linarith only[hh11,spot72]
                  ·linarith only[h0,spot72]
                  ·linarith only[h1,hh11,spot72]
                  ·linarith only[h2,spot72]
                  ·linarith only[spot72,three68]
                  ·linarith only[h3,spot72]
                  ·linarith only[h12,hh8,out72,spot72]
                  ·linarith only[h6,spot72]
                  ·linarith only[hh14,spot72]
                  ·linarith only[hh12,spot72]
                  ·linarith only[out72,spot72]
                  ·linarith only[h12,h6,hh8,spot72]
                  ·linarith only[h17,h24,hh12,hh13,out72,spot72]
                  ·linarith only[h12,h13,h30,h6,hh11,hh8,hh9,spot72]
                  ·linarith only[h23,spot72]
                  ·linarith only[h13,hh9,spot72]
                  ·linarith only[h13,h17,h24,h28,hh12,hh13,hh9,out72,spot72]
                  ·linarith only[h12,h23,h28,h30,h6,hh11,hh8,spot72]
                  ·linarith only[bad,h0,h1,h12,h13,h15,h20,h28,h30,h32,hh1,hh14,hh8,hh9,mn71,out72,spot72,three68,un72]
                 ·linarith only[h12,h17,h24,h5,hh12,hh13,hh2,out72]
                 ·rcases spot72 with spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72
                  ·linarith only[hh11,spot72]
                  ·linarith only[h0,spot72]
                  ·linarith only[h1,hh11,spot72]
                  ·linarith only[h2,spot72]
                  ·linarith only[spot72,three68]
                  ·linarith only[h3,spot72]
                  ·linarith only[h12,h13,h30,hh11,hh8,hh9,out72,spot72]
                  ·linarith only[h6,spot72]
                  ·linarith only[hh14,spot72]
                  ·linarith only[hh12,spot72]
                  ·linarith only[h13,h30,hh11,hh9,node69,out72,spot72]
                  ·linarith only[h12,h6,hh8,spot72]
                  ·linarith only[out72,spot72]
                  ·linarith only[h12,h13,h30,h6,hh11,hh8,hh9,spot72]
                  ·linarith only[h23,spot72]
                  ·linarith only[h13,hh9,spot72]
                  ·linarith only[h12,h13,h28,h30,hh11,hh8,hh9,out72,spot72]
                  ·linarith only[h12,h23,h28,h30,h6,hh11,hh8,spot72]
                  ·linarith only[bad,h0,h1,h12,h13,h15,h20,h28,h30,h32,hh1,hh14,hh8,hh9,mn71,out72,spot72,three68,un72]
                 ·linarith only[h23,out72]
                 ·linarith only[h13,hh9,out72]
                 ·linarith only[h12,h13,h17,h24,h28,h5,hh12,hh13,hh2,hh9,out72]
                 ·rcases h33 with h33|h33|h33|h33|h33
                  ·linarith only[h12,h23,h28,h30,h33,hh11,hh8,out72]
                  ·linarith only[h33,out72]
                  ·linarith only[h33,hh11]
                  ·linarith only[h33,three68]
                  ·rcases lt_or_ge (a/2) (1) with hh18|hh18
                   ·linarith only[h15,hh18,out72]
                   ·rcases lt_or_ge r (7) with hh19|hh19
                    ·linarith only[h23,h28,h30,hh11,hh19,node69,out72]
                    ·rcases spot72 with spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72|spot72
                     ·linarith only[hh11,spot72]
                     ·linarith only[h0,spot72]
                     ·linarith only[h1,hh11,spot72]
                     ·linarith only[h2,spot72]
                     ·linarith only[spot72,three68]
                     ·linarith only[h3,spot72]
                     ·linarith only[h12,hh19,hh8,spot72]
                     ·linarith only[h6,spot72]
                     ·linarith only[hh14,spot72]
                     ·linarith only[hh12,spot72]
                     ·linarith only[hh19,spot72]
                     ·linarith only[h12,h6,hh8,spot72]
                     ·linarith only[h17,h24,hh12,hh13,hh19,spot72]
                     ·linarith only[h12,h13,h30,h6,hh11,hh8,hh9,spot72]
                     ·linarith only[h23,spot72]
                     ·linarith only[h13,hh9,spot72]
                     ·linarith only[h13,h17,h24,h28,hh12,hh13,hh19,hh9,spot72]
                     ·linarith only[h12,h23,h28,h30,h6,hh11,hh8,spot72]
                     ·linarith only[bad,h0,h1,h12,h13,h20,h30,h33,hh1,hh14,hh18,hh19,hh8,hh9,mn71,spot72,three68,un72]
                 ·rcases lt_or_ge u (4) with hh17|hh17
                  ·rcases h33 with h33|h33|h33|h33|h33
                   ·linarith only[bad,fn72,h0,h1,h11,h12,h13,h17,h20,h32,h33,hh0,hh1,hh14,hh17,hh8,hh9,mn71,out72,three68]
                   ·linarith only[h12,h13,h17,h24,h28,h33,h5,hh12,hh13,hh2,hh9]
                   ·linarith only[h33,hh11]
                   ·linarith only[h33,three68]
                   ·linarith only[bad,fn72,h0,h1,h11,h12,h13,h15,h17,h20,h28,h30,h33,hh1,hh14,hh17,hh8,hh9,mn71,out72,three68]
                  ·linarith only[h13,h17,h24,h29,h3,h30,hh11,hh12,hh17,hh9,node69]
              ·linarith only[bad,fn72,h0,h1,h12,h13,h15,h20,h28,h30,h32,h5,hh1,hh12,hh8,hh9,mn71,three68,un72]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·linarith only[bad,fn72,h1,h11,h12,h13,h17,h18,h32,h6,hh0,hh1,hh10,hh11,hh12,hh5,hh8,hh9,mn71,three68,un72]
              ·rcases lt_or_ge k (7) with hh13|hh13
               ·rcases lt_or_ge (a/2) (2) with hh14|hh14
                ·linarith only[h12,h13,h15,h17,h24,h28,hh11,hh12,hh13,hh14,hh2,hh9,node69]
                ·rcases spot71 with spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71
                 ·linarith only[bad,fn72,h12,h13,h15,h17,h20,h24,h28,h30,h32,h4,hh1,hh12,hh14,hh8,hh9,mn71,spot71,three68,un72]
                 ·linarith only[h1,h3,h4,spot71]
                 ·linarith only[h13,h15,h17,h24,h28,h3,h30,h4,hh12,hh14,hh9,node69,spot71]
                 ·linarith only[hh13,spot71]
                 ·linarith only[h12,h15,h23,h28,h30,hh14,hh2,node69,spot71]
                 ·linarith only[h12,h6,hh8,spot71]
                 ·linarith only[h15,h17,h23,h24,h28,hh12,hh13,hh14,spot71]
                 ·linarith only[h12,h13,h3,h30,h4,h6,hh8,hh9,spot71]
                 ·linarith only[h23,spot71]
                 ·linarith only[h13,hh9,spot71]
                 ·linarith only[h15,hh14,spot71]
                 ·linarith only[h12,h23,h28,h3,h30,h4,h6,hh8,spot71]
                 ·linarith only[bad,fn72,h1,h12,h13,h15,h17,h20,h24,h28,h30,h32,h4,hh1,hh12,hh14,hh8,hh9,spot71,three68,un72]
               ·linarith only[bad,fn72,h1,h12,h13,h15,h20,h28,h30,h32,hh1,hh11,hh13,hh8,hh9,mn71,node69,three68,un72]
           ·linarith only[h10,h12,h13,h28,h3,h30,h4,h6,hh8,hh9]
          ·rcases lt_or_ge w (11) with hh9|hh9
           ·linarith only[bad,fn72,h0,h1,h10,h12,h17,h18,h19,h24,h28,h32,h5,hh0,hh1,hh5,hh8,hh9,mn71,three68,un72]
           ·rcases lt_or_ge k (6) with hh10|hh10
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,fn72,h12,h13,h15,h17,h18,h2,h24,h28,h3,h32,h9,hh1,hh10,hh11,hh5,hh8,hh9,mn71,node69,un72]
             ·linarith only[bad,fn72,h10,h13,h14,h17,h18,h2,h24,h28,h3,h32,h4,h6,h9,hh0,hh10,hh11,hh5,mn71,un72]
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·linarith only[bad,fn72,h0,h10,h11,h17,h18,h2,h28,h32,h6,h9,hh0,hh1,hh10,hh11,hh5,mn71,three68,un72]
             ·rcases thin69 with thin69|thin69|thin69
              ·rcases lt_or_ge (g/16) (1) with hh13|hh13
               ·linarith only[h14,hh13,thin69]
               ·rcases lt_or_ge w (29) with hh14|hh14
                ·linarith only[bad,fn72,h0,h10,h2,h20,h28,h3,h30,h32,h6,h9,hh0,hh13,hh14,mn71,un72]
                ·rcases lt_or_ge k (15) with hh15|hh15
                 ·linarith only[bad,fn72,h10,h2,h20,h28,h29,h3,h32,h6,h9,hh0,hh13,hh14,hh15,mn71,un72]
                 ·rcases lt_or_ge g (23) with hh16|hh16
                  ·linarith only[bad,fn72,h0,h2,h20,h29,h30,h32,h9,hh0,hh13,hh15,hh16,mn71,three68,un72]
                  ·rcases lt_or_ge w (31) with hh17|hh17
                   ·linarith only[bad,fn72,h0,h10,h2,h20,h28,h3,h32,h6,h9,hh0,hh13,hh16,hh17,mn71,un72]
                   ·rcases lt_or_ge r (16) with hh18|hh18
                    ·linarith only[bad,fn72,h1,h10,h20,h28,h29,h3,h32,h6,hh0,hh13,hh15,hh17,hh18,mn71,un72]
                    ·rcases lt_or_ge u (8) with hh19|hh19
                     ·linarith only[bad,fn72,h0,h10,h11,h17,h2,h20,h28,h3,h32,h6,h9,hh0,hh13,hh17,hh19,mn71,un72]
                     ·rcases lt_or_ge (u/2) (4) with hh20|hh20
                      ·linarith only[h19,hh19,hh20]
                      ·rcases lt_or_ge g (25) with hh21|hh21
                       ·linarith only[bad,fn72,h0,h17,h18,h2,h24,h29,h3,h30,h32,h9,hh0,hh13,hh18,hh20,hh21,mn71,un72]
                       ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                        ·linarith only[h13,hh21,hh23]
                        ·rcases lt_or_ge (g/16) (2) with hh26|hh26
                         ·linarith only[h13,h14,hh23,hh26]
                         ·linarith only[bad,fn72,h0,h10,h14,h2,h20,h28,h29,h3,h30,h32,h9,hh0,hh26,mn71,un72]
              ·linarith only[h12,h5,hh8,thin69]
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,fn72,h0,h1,h13,h15,h17,h20,h24,h28,h32,h6,h9,hh1,hh11,hh14,mn71,thin69,three68,un72]
               ·rcases lt_or_ge (g/16) (1) with hh15|hh15
                ·linarith only[h13,h14,hh14,hh15]
                ·linarith only[bad,fn72,h0,h10,h13,h2,h20,h28,h3,h32,h6,h9,hh0,hh14,hh15,mn71,thin69,un72]
        ·rcases lt_or_ge w (10) with hh7|hh7
         ·linarith only[bad,fn72,h0,h17,h18,h2,h23,h24,h28,h32,h4,h6,h9,hh0,hh1,hh5,hh7,mn71,three68,un72]
         ·rcases h25 with h25|h25
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·rcases lt_or_ge k (8) with hh10|hh10
            ·rcases lt_or_ge w (11) with hh11|hh11
             ·rcases h33 with h33|h33|h33|h33|h33
              ·linarith only[h12,h23,h28,h33,hh11,hh9,three68]
              ·linarith only[h33,three68]
              ·linarith only[bad,fn72,h12,h15,h17,h18,h19,h24,h25,h28,h32,h33,h9,hh1,hh11,hh2,hh5,mn71,node69,three68,un72]
              ·linarith only[h25,h33]
              ·linarith only[bad,fn72,h0,h12,h17,h18,h2,h23,h24,h25,h28,h33,h9,hh0,hh1,hh11,hh2,hh5,mn71,three68,un72]
             ·rcases lt_or_ge r (7) with hh12|hh12
              ·rcases lt_or_ge k (6) with hh13|hh13
               ·linarith only[h12,h2,h3,h9,hh11,hh12,hh13,hh2,node69]
               ·rcases lt_or_ge u (3) with hh14|hh14
                ·linarith only[h11,h17,hh11,hh12,hh13,hh14]
                ·rcases lt_or_ge g (9) with hh15|hh15
                 ·rcases out72 with out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72|out72
                  ·linarith only[h12,hh12,hh2,node69,out72]
                  ·linarith only[h0,out72]
                  ·linarith only[h1,h12,hh12,hh2,node69,out72]
                  ·linarith only[h2,out72]
                  ·linarith only[h25,out72]
                  ·linarith only[h3,out72]
                  ·linarith only[h5,out72]
                  ·linarith only[h12,hh12,hh2,out72]
                  ·linarith only[h12,h17,h24,h28,h5,hh14,hh15,hh2,out72,three68]
                  ·linarith only[hh10,out72]
                  ·linarith only[h12,h23,h28,h30,hh2,node69,out72,three68]
                  ·linarith only[hh12,out72]
                  ·linarith only[hh11,out72]
                  ·linarith only[h12,h28,h30,hh15,hh2,node69,out72,three68]
                  ·linarith only[h23,out72]
                  ·linarith only[hh15,out72]
                  ·linarith only[out72,three68]
                  ·linarith only[out72,three68]
                  ·linarith only[bad,fn72,h0,h1,h12,h15,h17,h20,h24,h25,h28,h32,h5,hh1,hh14,hh15,hh2,mn71,out72,three68]
                 ·linarith only[h12,h28,h30,hh12,hh15,hh2,node69,three68]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[h13,h28,hh11,hh12,hh13,three68]
               ·linarith only[h12,h13,h28,h3,h30,h4,h6,hh13,hh9,three68]
            ·rcases lt_or_ge (u/2) (2) with hh11|hh11
             ·linarith only[bad,fn72,h0,h1,h11,h12,h15,h17,h19,h20,h25,h28,h32,h6,hh1,hh10,hh11,hh9,mn71,three68,un72]
             ·linarith only[bad,fn72,h1,h12,h15,h17,h18,h19,h24,h25,h28,h30,h32,h6,hh1,hh10,hh11,hh9,mn71,three68,un72]
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·linarith only[h12,h28,h5,hh10,hh7,hh9,three68]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·rcases lt_or_ge r (16) with hh13|hh13
               ·linarith only[bad,fn72,h0,h15,h2,h20,h28,h3,h30,h32,h5,h9,hh12,hh13,mn71,three68,un72]
               ·rcases lt_or_ge ((r-e)/2) (8) with hh14|hh14
                ·linarith only[h12,h6,hh13,hh14]
                ·rcases lt_or_ge k (16) with hh15|hh15
                 ·linarith only[bad,fn72,h12,h15,h2,h20,h28,h3,h32,h4,h9,hh12,hh14,hh15,mn71,node69,three68,un72]
                 ·rcases lt_or_ge g (24) with hh16|hh16
                  ·linarith only[bad,fn72,h0,h1,h12,h15,h20,h25,h28,h32,hh12,hh13,hh14,hh15,hh16,mn71,three68,un72]
                  ·rcases lt_or_ge r (17) with hh17|hh17
                   ·linarith only[h12,h28,h30,hh14,hh16,hh17,node69,three68]
                   ·rcases lt_or_ge w (33) with hh18|hh18
                    ·linarith only[bad,fn72,h0,h15,h2,h20,h28,h3,h32,h6,h9,hh12,hh17,hh18,mn71,three68,un72]
                    ·rcases lt_or_ge g (25) with hh19|hh19
                     ·linarith only[h28,hh17,hh18,hh19,three68]
                     ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                      ·linarith only[h13,hh19,hh20]
                      ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                       ·linarith only[h13,h14,hh20,hh23]
                       ·linarith only[bad,fn72,h0,h14,h15,h2,h20,h28,h3,h30,h32,h5,h9,hh23,mn71,three68,un72]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases h33 with h33|h33|h33|h33|h33
             ·linarith only[h25,h33]
             ·linarith only[h33,three68]
             ·linarith only[h33,hh10]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·linarith only[h11,h12,h17,h2,h33,h6,h9,hh10,hh12,hh7,hh9]
              ·linarith only[bad,fn72,h0,h1,h12,h15,h17,h20,h24,h28,h29,h32,h33,h6,hh1,hh12,hh9,mn71,three68,un72]
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·rcases lt_or_ge u (3) with hh13|hh13
               ·linarith only[bad,fn72,h0,h11,h12,h15,h17,h18,h2,h25,h28,h3,h33,h9,hh1,hh13,hh2,hh5,mn71,three68,un72]
               ·linarith only[bad,fn72,h0,h1,h12,h13,h15,h17,h20,h24,h25,h28,h29,h33,hh1,hh12,hh13,hh2,mn71,three68,un72]
              ·linarith only[h12,h13,h28,h30,h6,hh10,hh12,hh9,three68]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,fn72,h12,h13,h15,h17,h18,h19,h24,h25,h28,h32,h4,h9,hh1,hh10,hh11,hh2,hh5,mn71,three68,un72]
             ·linarith only[h12,h13,h28,h30,h6,hh11,hh9,node69,three68]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[h12,h13,h25,h28,hh10,hh7,hh9,three68]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·rcases lt_or_ge g (23) with hh12|hh12
              ·linarith only[bad,fn72,h0,h15,h2,h20,h25,h28,h3,h30,h32,h9,hh11,hh12,mn71,three68,un72]
              ·rcases lt_or_ge (g/8) (3) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge w (33) with hh14|hh14
                ·linarith only[bad,fn72,h0,h13,h15,h2,h20,h28,h3,h32,h6,h9,hh11,hh13,hh14,mn71,three68,un72]
                ·rcases lt_or_ge (u/2) (4) with hh15|hh15
                 ·linarith only[bad,fn72,h0,h11,h15,h17,h19,h2,h20,h28,h3,h32,h6,h9,hh11,hh14,hh15,mn71,three68,un72]
                 ·rcases lt_or_ge u (9) with hh16|hh16
                  ·linarith only[bad,fn72,h0,h11,h15,h17,h18,h2,h28,h3,h32,h6,h9,hh11,hh14,hh15,hh16,mn71,three68,un72]
                  ·rcases lt_or_ge w (36) with hh17|hh17
                   ·linarith only[bad,fn72,h0,h1,h15,h17,h20,h24,h25,h28,h29,h30,h32,hh11,hh16,hh17,mn71,three68,un72]
                   ·rcases lt_or_ge g (27) with hh18|hh18
                    ·linarith only[h28,h3,h30,h4,hh17,hh18,node69,three68]
                    ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                     ·linarith only[h13,hh18,hh19]
                     ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                      ·linarith only[h13,h14,hh19,hh23]
                      ·linarith only[bad,fn72,h0,h14,h15,h2,h20,h25,h28,h3,h30,h32,h9,hh23,mn71,three68,un72]
     ·linarith only[bad,fn72,h0,h1,h10,h20,h23,h28,h3,h32,h5,h9,hh0,hh1,ktwo72,mn71,un72]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3hi70 (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y:=by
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
  have h13: 0≤ D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z/2)-2*((u-z/2)/2) ∧ 0≤ 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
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
  have h29: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y+1:=by clear * - hu1 zd4;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h32: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases h18 with h18|h18
   ·rcases h21 with h21|h21
    ·rcases h19 with h19|h19
     ·rcases h31 with h31|h31
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
        ·linarith only[bad,h0,h1,h12,h16,h18,h21,h27,h31,h6,h8,h9,hh7]
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·linarith only[bad,h0,h1,h12,h16,h17,h18,h19,h21,h27,h29,hh7,hh8]
         ·rcases lt_or_ge k (3) with hh9|hh9
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·rcases lt_or_ge r (3) with hh11|hh11
            ·rcases lt_or_ge D (0) with hh12|hh12
             ·rcases h23 with h23|h23|h23|h23
              ·linarith only[h11,h23,hh0,hh8]
              ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
               ·linarith only[h11,h23,h6,hh14]
               ·linarith only[h11,hh11,hh14,hh8]
              ·linarith only[h11,h21,h23,hh0,hh12,hh8,hh9]
              ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
               ·linarith only[h11,h17,h23,h6,hh10,hh14]
               ·linarith only[h11,hh11,hh14,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h27,h29,h6,hh0,hh12,hh7]
            ·linarith only[bad,h0,h1,h12,h16,h17,h19,h21,h27,h29,h6,hh11,hh7]
           ·linarith only[bad,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh10,hh7]
          ·linarith only[bad,h0,h1,h11,h15,h16,h17,h19,h27,h6,hh0,hh9]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·rcases lt_or_ge D (0) with hh8|hh8
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h29,h6,hh0,hh8]
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·rcases lt_or_ge ((u-z/2)/2) (0) with hh10|hh10
           ·linarith only[h11,h12,h14,h18,h6,h8,hh10,hh7,hh9]
           ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
            ·rcases h32 with h32|h32|h32
             ·linarith only[h12,h32,hh11]
             ·linarith only[h12,h14,h32,hh10]
             ·rcases h23 with h23|h23|h23|h23
              ·linarith only[bad,h0,h1,h11,h16,h19,h21,h23,h32,h9,hh0,hh8]
              ·linarith only[h11,h23,h6,hh7]
              ·linarith only[bad,h0,h1,h11,h16,h19,h21,h23,h32,h9,hh0]
              ·linarith only[bad,h11,h12,h16,h2,h23,h3,h32,h6,h9,hh11,hh7,hh8]
            ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h29,h6,hh0,hh11,hh8]
          ·linarith only[bad,h1,h11,h16,h19,h21,h29,h6,h9,hh0,hh8,hh9]
        ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h29,h6,h9,hh7]
      ·rcases lt_or_ge D (0) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h31,h6,hh0,hh5]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h14,h16,h18,h21,h31,h6,h8,h9,hh6]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·linarith only[h14,h28,hh6,hh7]
         ·rcases h30 with h30|h30
          ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h30,h31,h6,hh0,hh5,hh7]
          ·rcases h23 with h23|h23|h23|h23
           ·linarith only[bad,h0,h1,h11,h16,h19,h21,h23,h30,h9,hh0,hh5]
           ·linarith only[bad,h0,h1,h16,h19,h21,h23,h30,h6,h9,hh5]
           ·linarith only[bad,h0,h1,h11,h16,h19,h21,h23,h30,h9,hh0]
           ·linarith only[bad,h0,h1,h16,h17,h23,h30,h6,h9,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[h11,h19,h6,hh4]
      ·linarith only[bad,h0,h1,h11,h16,h19,h21,h27,h4,h9,hh4]
    ·rcases h31 with h31|h31
     ·rcases h29 with h29|h29
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h27,h6,h8,h9,hh6]
        ·linarith only[bad,h0,h1,h12,h13,h16,h18,h27,h31,h6,h8,h9,hh5,hh6]
       ·rcases h19 with h19|h19
        ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh5]
        ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h29,h4,h6,hh5]
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·linarith only[bad,h0,h1,h12,h15,h16,h18,h29,h31,h6,h8,h9,hh5]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·linarith only[h14,h28,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h30,h6,hh0,hh5]
           ·linarith only[h11,h19,h6,hh7]
          ·rcases h23 with h23|h23|h23|h23
           ·linarith only[bad,h0,h1,h11,h16,h18,h21,h23,h30,h8,h9,hh0]
           ·linarith only[h11,h23,h6,hh7]
           ·rcases h19 with h19|h19
            ·linarith only[bad,h0,h1,h11,h12,h13,h16,h19,h23,h30,h9,hh0,hh6]
            ·linarith only[h11,h19,h6,hh7]
           ·linarith only[bad,h11,h16,h17,h21,h23,h3,h30,h6,h9,hh7]
         ·linarith only[bad,h0,h1,h11,h12,h13,h16,h21,h29,h4,h6,h9,hh6,hh7]
     ·rcases lt_or_ge r (3) with hh4|hh4
      ·rcases h24 with h24|h24
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h10,h11,h12,h14,h16,h24,h3,h4,h6,h8,hh6,hh7]
         ·linarith only[bad,h0,h1,h10,h11,h15,h16,h21,h24,h31,h9,hh4,hh7]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·linarith only[h14,h28,hh6,hh7]
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h30,h31,h6,hh0,hh7]
           ·linarith only[bad,h0,h1,h12,h16,h19,h21,h30,h31,h4,h6,hh7]
          ·rcases h23 with h23|h23|h23|h23
           ·linarith only[bad,h0,h1,h10,h11,h16,h21,h23,h24,h30,h8,h9,hh0]
           ·linarith only[bad,h0,h1,h12,h13,h16,h18,h21,h23,h30,h6,h9,hh6]
           ·rcases h19 with h19|h19
            ·linarith only[bad,h0,h1,h11,h12,h13,h16,h19,h23,h30,h9,hh0,hh6]
            ·linarith only[bad,h0,h1,h12,h13,h16,h18,h19,h21,h30,h6,h9,hh6]
           ·linarith only[bad,h0,h16,h17,h21,h23,h3,h30,h6,h9]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·linarith only[h12,h14,h24,hh4,hh6]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·linarith only[h14,h28,hh6,hh7]
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h30,h31,h6,hh0,hh7]
           ·linarith only[bad,h0,h1,h12,h16,h19,h21,h30,h31,h4,h6,hh7]
          ·rcases h23 with h23|h23|h23|h23
           ·linarith only[bad,h0,h1,h11,h16,h18,h21,h23,h24,h30,h9,hh0]
           ·linarith only[bad,h0,h1,h12,h13,h16,h18,h21,h23,h30,h6,h9,hh6]
           ·rcases h19 with h19|h19
            ·linarith only[bad,h0,h1,h11,h12,h13,h16,h19,h23,h30,h9,hh0,hh6]
            ·linarith only[bad,h0,h1,h12,h13,h16,h18,h19,h21,h30,h6,h9,hh6]
           ·linarith only[bad,h0,h16,h17,h21,h23,h3,h30,h6,h9]
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases lt_or_ge D (0) with hh7|hh7
        ·rcases lt_or_ge (u-z/2) (-1) with hh8|hh8
         ·linarith only[bad,h0,h1,h12,h15,h16,h18,h31,h6,h8,h9,hh8]
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·linarith only[h12,h2,h3,h9,hh4,hh6,hh8,hh9]
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·linarith only[bad,h0,h1,h16,h21,h31,h6,hh10,hh4,hh9]
           ·linarith only[bad,h0,h16,h18,h2,h21,h31,h6,h9,hh10,hh7]
        ·linarith only[bad,h0,h1,h16,h18,h31,h6,h9,hh4,hh7]
       ·linarith only[bad,h1,h15,h16,h18,h31,h6,h9,hh4,hh6]
   ·rcases h19 with h19|h19
    ·rcases lt_or_ge k (3) with hh3|hh3
     ·rcases h31 with h31|h31
      ·rcases h21 with h21|h21
       ·rcases lt_or_ge r (1) with hh7|hh7
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
          ·linarith only[h12,h18,h31,hh7,hh9]
          ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h27,h30,hh0,hh7,hh9]
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h30,h9,hh0,hh7]
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[h11,hh7,hh8,hh9]
          ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h27,h9,hh8,hh9]
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·rcases h29 with h29|h29
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h16,h18,h19,h21,h27,h31,h6,h9,hh11]
            ·rcases lt_or_ge r (3) with hh12|hh12
             ·rcases lt_or_ge D (0) with hh13|hh13
              ·rcases h23 with h23|h23|h23|h23
               ·linarith only[h23,hh7]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                ·linarith only[h11,h23,h6,hh15]
                ·linarith only[h11,hh12,hh15,hh8]
               ·linarith only[h21,h23,hh13,hh3,hh7]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                ·linarith only[h11,h17,h23,h6,hh15,hh9]
                ·linarith only[h11,hh12,hh15,hh8]
              ·linarith only[bad,h0,h1,h12,h16,h17,h19,h27,h29,h6,hh11,hh13,hh7]
             ·linarith only[bad,h0,h1,h12,h16,h17,h19,h21,h27,h29,h6,hh11,hh12]
           ·rcases lt_or_ge k (2) with hh11|hh11
            ·rcases lt_or_ge (u-z/2) (1) with hh12|hh12
             ·rcases lt_or_ge k (1) with hh13|hh13
              ·rcases lt_or_ge (u-z/2) (0) with hh14|hh14
               ·linarith only[bad,h0,h1,h12,h16,h18,h21,h29,h6,h9,hh13,hh14]
               ·linarith only[h12,h2,h3,h9,hh13,hh14,hh7,hh9]
              ·linarith only[bad,h0,h1,h12,h16,h19,h21,h29,h6,hh12,hh13,hh7]
             ·linarith only[h12,h17,hh11,hh12,hh9]
            ·linarith only[bad,h0,h1,h16,h17,h19,h21,h29,h6,hh11,hh7]
          ·rcases h29 with h29|h29
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·linarith only[bad,h1,h12,h16,h18,h19,h21,h27,h31,h6,h9,hh11,hh9]
            ·linarith only[bad,h1,h12,h16,h17,h19,h21,h27,h29,h6,hh11,hh7,hh9]
           ·linarith only[bad,h1,h16,h17,h19,h21,h29,h6,h9,hh7,hh9]
       ·rcases lt_or_ge k (2) with hh7|hh7
        ·rcases h29 with h29|h29
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (2) with hh10|hh10
           ·linarith only[h11,h12,h18,h31,h6,hh10,hh9]
           ·linarith only[bad,h0,h1,h11,h15,h16,h18,h19,h27,h6,h9,hh10]
          ·linarith only[bad,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh7,hh9]
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·rcases h30 with h30|h30
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h15,h16,h18,h29,h31,h6,h9,hh11,hh9]
            ·linarith only[bad,h1,h11,h12,h16,h17,h21,h29,h30,h6,h9,hh0,hh11,hh9]
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h15,h16,h18,h30,h31,h6,h9,hh11,hh9]
            ·linarith only[bad,h0,h11,h12,h16,h21,h28,h3,h30,h9,hh0,hh11,hh9]
          ·linarith only[bad,h0,h1,h11,h16,h19,h21,h29,h6,hh0,hh9]
        ·linarith only[bad,h0,h1,h11,h16,h19,h21,h27,h6,hh0,hh7]
      ·rcases lt_or_ge k (2) with hh5|hh5
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·rcases h21 with h21|h21
         ·rcases lt_or_ge w (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h16,h18,h19,h21,h31,hh0,hh8]
          ·rcases lt_or_ge ((u-z/2)/2) (0) with hh9|hh9
           ·linarith only[bad,h0,h1,h12,h14,h16,h18,h21,h31,h6,h9,hh8,hh9]
           ·rcases h32 with h32|h32|h32
            ·linarith only[h12,h32,hh6]
            ·linarith only[h12,h14,h32,hh9]
            ·rcases h23 with h23|h23|h23|h23
             ·linarith only[bad,h0,h1,h11,h12,h16,h19,h21,h23,h32,h9,hh0,hh6]
             ·linarith only[bad,h0,h1,h12,h16,h19,h21,h23,h32,h6,h9,hh6]
             ·linarith only[bad,h0,h1,h11,h16,h19,h21,h23,h32,h9,hh0]
             ·linarith only[bad,h0,h12,h16,h2,h21,h23,h3,h32,h6,h9,hh6]
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·rcases lt_or_ge ((u-z/2)/2) (0) with hh10|hh10
            ·linarith only[h11,h12,h14,h18,h6,hh10,hh9]
            ·rcases h32 with h32|h32|h32
             ·linarith only[h12,h32,hh6]
             ·linarith only[h12,h14,h32,hh10]
             ·linarith only[bad,h0,h11,h12,h13,h16,h3,h32,h9,hh0,hh10,hh8]
           ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h15,h16,h18,h31,h6,h9,hh10,hh8]
            ·linarith only[bad,h0,h11,h12,h15,h16,h3,h31,h9,hh10,hh8,hh9]
          ·linarith only[bad,h0,h1,h11,h16,h19,h21,h31,h6,hh0,hh8]
        ·linarith only[bad,h1,h11,h12,h15,h16,h17,h19,h31,h6,hh0,hh5,hh6]
       ·linarith only[bad,h0,h1,h11,h15,h16,h17,h19,h31,h6,hh0,hh5]
     ·linarith only[bad,h0,h1,h11,h15,h16,h17,h19,h27,h6,hh0,hh3]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
     ·linarith only[h11,h19,h6,hh3]
     ·rcases h21 with h21|h21
      ·linarith only[bad,h0,h1,h11,h16,h19,h21,h27,h4,h9,hh3]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h27,h4,h6,h9,hh6]
        ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·rcases h31 with h31|h31
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
            ·linarith only[h11,h12,h18,h31,h6,hh10,hh7]
            ·linarith only[h28,hh10,hh8]
           ·rcases h22 with h22|h22|h22
            ·linarith only[bad,h0,h1,h11,h12,h13,h16,h19,h22,h31,h9,hh3,hh6]
            ·rcases lt_or_ge v (1) with hh11|hh11
             ·linarith only[bad,h0,h1,h11,h16,h19,h21,h22,h31,h6,hh11,hh3]
             ·linarith only[h11,h12,h2,h22,h6,h9,hh11,hh5,hh7,hh8]
            ·linarith only[h11,h12,h22,h6,hh7,hh8]
          ·linarith only[bad,h0,h1,h11,h12,h16,h19,h21,h27,h4,h9,hh3,hh8]
         ·linarith only[bad,h0,h1,h11,h12,h13,h16,h19,h27,h4,h9,hh6,hh7]
       ·linarith only[bad,h1,h11,h15,h16,h18,h19,h27,h4,h6,hh3,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge w (7) with hh2|hh2
   ·linarith only[bad,h0,h1,h15,h16,h21,h28,h6,h9,hh2]
   ·rcases lt_or_ge u (1) with hh3|hh3
    ·linarith only[bad,h0,h12,h15,h18,h2,h21,h28,h3,h6,h9,hh2,hh3]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
     ·linarith only[h11,h16,h20,h6,hh5]
     ·rcases lt_or_ge e (1) with hh6|hh6
      ·linarith only[bad,h0,h1,h11,h15,h20,h21,h28,h9,hh5,hh6]
      ·rcases lt_or_ge v (1) with hh7|hh7
       ·rcases lt_or_ge k (4) with hh8|hh8
        ·linarith only[bad,h11,h12,h15,h18,h2,h21,h28,h3,h6,h9,hh3,hh5,hh8]
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·rcases lt_or_ge (u/2) (1) with hh10|hh10
          ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h21,h28,h6,hh10,hh7,hh8,hh9]
          ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h28,h6,h9,hh10,hh5,hh7,hh9]
         ·linarith only[bad,h0,h1,h15,h17,h20,h21,h28,h6,h9,hh9]
       ·rcases lt_or_ge k (6) with hh8|hh8
        ·linarith only[h2,h4,h9,hh2,hh7,hh8]
        ·rcases lt_or_ge w (8) with hh9|hh9
         ·linarith only[bad,h0,h1,h11,h15,h21,h28,h4,h6,hh5,hh8,hh9]
         ·rcases lt_or_ge (u/2) (1) with hh10|hh10
          ·linarith only[bad,h0,h1,h12,h14,h15,h18,h21,h28,h6,h9,hh10,hh8,hh9]
          ·rcases lt_or_ge u (3) with hh11|hh11
           ·linarith only[bad,h0,h1,h12,h13,h18,h21,h28,h6,h9,hh10,hh11,hh8,hh9]
           ·rcases lt_or_ge k (7) with hh12|hh12
            ·linarith only[h11,h12,h18,h2,h4,h9,hh11,hh12,hh5,hh6,hh7]
            ·rcases lt_or_ge (g/8) (2) with hh15|hh15
             ·linarith only[bad,h0,h1,h11,h15,h17,h19,h28,h6,h9,hh12,hh15,hh5]
             ·linarith only[bad,h0,h1,h15,h17,h20,h21,h28,h6,h9,hh15]
  ·linarith only[bad,h0,h1,h15,h16,h21,h28,h4,h6,h8,h9]
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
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
  have h26: 0≤ D:=by clear * - lo un;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h1,h10,h16,h20,h24,h25,h26,h3,h34,h6,h9]
  ·rcases lt_or_ge n (3) with hh2|hh2
   ·linarith only[bad,h0,h1,h16,h20,h24,h25,h34,h4,h6,h9,hh2]
   ·rcases lt_or_ge D (2) with hh3|hh3
    ·linarith only[bad,h0,h1,h16,h19,h20,h25,h34,h6,h9,hh2,hh3]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
     ·rcases h35 with h35|h35
      ·rcases lt_or_ge k (1) with hh6|hh6
       ·linarith only[bad,h16,h20,h24,h25,h3,h34,h35,h4,h6,h9,hh6]
       ·linarith only[bad,h1,h11,h16,h20,h24,h25,h34,h35,h4,h6,hh4,hh6]
      ·rcases lt_or_ge ((r-e)/2) (0) with hh8|hh8
       ·linarith only[h11,h6,h7,hh8]
       ·rcases lt_or_ge r (1) with hh9|hh9
        ·rcases lt_or_ge (g/8) (2) with hh10|hh10
         ·linarith only[bad,h0,h1,h11,h17,h19,h20,h25,h35,h9,hh10,hh8,hh9]
         ·linarith only[bad,h0,h1,h11,h17,h19,h20,h24,h25,h34,h9,hh10,hh8,hh9]
        ·rcases lt_or_ge D (4) with hh10|hh10
         ·rcases lt_or_ge k (1) with hh11|hh11
          ·linarith only[bad,h1,h16,h20,h25,h3,h35,h6,h9,hh10,hh11]
          ·rcases lt_or_ge v (1) with hh12|hh12
           ·linarith only[bad,h0,h1,h20,h25,h35,h6,h9,hh10,hh11,hh12]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
            ·linarith only[h11,h16,h25,h4,h6,hh10,hh12,hh13]
            ·rcases lt_or_ge k (3) with hh14|hh14
             ·linarith only[h11,h19,h2,h20,h4,h9,hh12,hh13,hh14]
             ·linarith only[bad,h0,h1,h11,h20,h25,h35,h4,h6,hh10,hh14,hh4]
         ·rcases lt_or_ge w (1) with hh11|hh11
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·linarith only[bad,h0,h1,h17,h20,h23,h35,h6,hh10,hh11,hh13,hh9]
            ·linarith only[bad,h0,h1,h17,h20,h23,h24,h25,h34,h6,hh11,hh13,hh9]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
            ·linarith only[h11,h23,h6,hh13]
            ·linarith only[bad,h0,h1,h11,h19,h20,h24,h25,h34,h35,h4,hh11,hh13]
          ·rcases lt_or_ge g (9) with hh12|hh12
           ·linarith only[bad,h0,h2,h20,h3,h35,h6,h9,hh10,hh11,hh12]
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·linarith only[h17,hh12,hh13]
            ·rcases lt_or_ge n (8) with hh14|hh14
             ·linarith only[bad,h1,h11,h17,h20,h24,h25,h34,h4,h6,h9,hh13,hh14,hh4]
             ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
              ·rcases lt_or_ge i (1) with hh16|hh16
               ·linarith only[h11,h2,h20,h3,h6,h9,hh11,hh15,hh16]
               ·linarith only[bad,h1,h20,h24,h25,h34,h4,h6,h9,hh14,hh16,hh9]
              ·rcases lt_or_ge v (1) with hh16|hh16
               ·linarith only[bad,h0,h1,h11,h20,h24,h25,h34,h6,h9,hh14,hh15,hh16]
               ·linarith only[h11,h2,h20,h4,h6,h9,hh11,hh16,hh4]
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·linarith only[bad,h0,h1,h11,h17,h20,h34,h4,h6,h9,hh2,hh3,hh4,hh5]
      ·linarith only[bad,h0,h1,h11,h17,h20,h24,h25,h34,h4,h6,h9,hh4,hh5]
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
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (1) with hh0|hh0
  ·rcases lt_or_ge (u/2) (3) with hh1|hh1
   ·rcases lt_or_ge w (7) with hh2|hh2
    ·linarith only[bad,h0,h1,h10,h15,h16,h20,h27,h6,h9,hh2]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·linarith only[h10,h11,h12,h16,h18,h2,h20,h28,h3,h4,h6,h9,hh3,hh4]
      ·rcases h30 with h30|h30|h30|h30|h30
       ·linarith only[bad,h10,h11,h12,h14,h15,h16,h18,h2,h20,h3,h30,h6,h9,hh1,hh3]
       ·linarith only[h10,h11,h12,h14,h18,h2,h20,h3,h30,h4,h6,h9,hh1,hh3]
       ·linarith only[h28,h30,hh4]
       ·linarith only[h14,h30,hh1,hh4]
       ·rcases lt_or_ge (u/4) (2) with hh6|hh6
        ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h30,h4,h6,h9,hh3,hh6]
        ·linarith only[h14,h28,hh1,hh6]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·rcases lt_or_ge k (5) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·linarith only[h10,h11,h16,h2,h20,h3,h6,h9,hh6,hh7,hh8]
          ·rcases lt_or_ge k (4) with hh9|hh9
           ·linarith only[h2,h3,h9,hh2,hh7,hh9]
           ·rcases lt_or_ge r (9) with hh10|hh10
            ·linarith only[bad,h0,h1,h10,h11,h15,h20,h27,h3,h9,hh10,hh6,hh8]
            ·rcases lt_or_ge u (2) with hh11|hh11
             ·rcases lt_or_ge v (1) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h27,h6,hh11,hh13,hh4,hh9]
              ·linarith only[h2,h9,hh13,hh2,hh6,hh7]
             ·linarith only[h12,h18,h2,h3,h9,hh10,hh11,hh6,hh7]
         ·rcases lt_or_ge e (1) with hh8|hh8
          ·linarith only[bad,h1,h10,h12,h15,h16,h18,h20,h27,h28,h3,h9,hh5,hh7,hh8]
          ·rcases lt_or_ge w (9) with hh9|hh9
           ·linarith only[bad,h1,h10,h15,h16,h20,h27,h6,h9,hh7,hh9]
           ·rcases lt_or_ge w (10) with hh10|hh10
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·linarith only[bad,h12,h15,h17,h18,h2,h27,h3,h6,h9,hh11,hh4,hh7,hh9]
             ·linarith only[bad,h1,h10,h11,h12,h15,h18,h20,h27,h4,hh10,hh11,hh3,hh7,hh8]
            ·linarith only[bad,h12,h15,h17,h18,h2,h27,h28,h3,h6,h9,hh10,hh4,hh5,hh7]
        ·rcases lt_or_ge r (8) with hh7|hh7
         ·linarith only[h10,h12,h16,h18,h20,h28,hh5,hh6,hh7]
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·linarith only[h11,h6,hh7,hh8]
          ·rcases h23 with h23|h23
           ·linarith only[bad,h0,h1,h11,h15,h17,h23,h27,h6,h9,hh4,hh6,hh8]
           ·rcases lt_or_ge v (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h15,h17,h20,h23,h27,hh10,hh4,hh6,hh8]
            ·rcases lt_or_ge (u/2) (1) with hh11|hh11
             ·linarith only[bad,h0,h12,h14,h15,h18,h2,h20,h23,h27,h6,h9,hh10,hh11,hh2]
             ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h19,h20,h23,h27,h4,h9,hh11,hh4,hh8]
       ·rcases h29 with h29|h29
        ·rcases h30 with h30|h30|h30|h30|h30
         ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h29,h30,h4,h6,h9,hh3,hh4,hh5]
         ·linarith only[h17,h30,hh4]
         ·linarith only[h29,h30,hh5]
         ·linarith only[h14,h30,hh1,hh5]
         ·linarith only[h29,h30]
        ·rcases lt_or_ge (u/2) (2) with hh7|hh7
         ·linarith only[h14,h28,hh5,hh7]
         ·rcases h30 with h30|h30|h30|h30|h30
          ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h21,h30,h6,h9,hh3,hh4,hh7]
          ·linarith only[h17,h30,hh4]
          ·linarith only[h14,h30,hh7]
          ·linarith only[h14,h30,hh1,hh5]
          ·rcases lt_or_ge (u/4) (2) with hh9|hh9
           ·rcases h23 with h23|h23
            ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h23,h29,h30,h6,h9,hh3,hh4,hh7,hh9]
            ·linarith only[bad,h0,h1,h11,h12,h13,h18,h20,h23,h29,h3,h30,h6,h9,hh3,hh7,hh9]
           ·linarith only[h14,h28,hh1,hh9]
      ·linarith only[bad,h0,h1,h10,h12,h14,h15,h17,h18,h20,h27,h3,h6,h9,hh1,hh4]
   ·rcases lt_or_ge r (6) with hh3|hh3
    ·linarith only[bad,h1,h10,h12,h13,h14,h16,h18,h20,h21,h27,h3,h6,hh1,hh3]
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h1,h12,h13,h14,h17,h18,h22,h23,h27,h6,hh1,hh3,hh4]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
       ·linarith only[h11,h6,hh3,hh7]
       ·linarith only[bad,h0,h1,h11,h12,h13,h14,h17,h18,h19,h20,h23,h27,hh1,hh4,hh7]
     ·linarith only[h17,h26,hh0,hh4]
  ·rcases lt_or_ge r (11) with hh1|hh1
   ·linarith only[h10,h20,h21,h26,h3,h4,hh0,hh1]
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge u (10) with hh3|hh3
     ·linarith only[h10,h11,h12,h18,h2,h20,h26,h3,h4,h6,h9,hh0,hh2,hh3]
     ·rcases lt_or_ge (u/2) (5) with hh4|hh4
      ·linarith only[h14,hh3,hh4]
      ·rcases lt_or_ge (u/4) (3) with hh6|hh6
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases lt_or_ge k (11) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·linarith only[h12,h18,h2,h3,h9,hh1,hh10,hh3,hh9]
          ·rcases lt_or_ge (g/8) (3) with hh11|hh11
           ·linarith only[bad,h12,h13,h17,h18,h27,h3,h6,h9,hh1,hh10,hh11,hh4,hh9]
           ·linarith only[h10,h11,h17,h2,h20,h3,h4,h6,h9,hh11,hh2,hh9]
         ·rcases lt_or_ge u (11) with hh10|hh10
          ·linarith only[bad,h0,h1,h10,h11,h12,h13,h18,h20,h27,h6,hh10,hh2,hh4,hh7,hh9]
          ·rcases lt_or_ge w (22) with hh11|hh11
           ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h27,h6,hh1,hh10,hh11,hh7]
           ·rcases lt_or_ge (g/8) (3) with hh12|hh12
            ·rcases lt_or_ge i (1) with hh13|hh13
             ·linarith only[h11,h17,h22,h6,hh11,hh12,hh13,hh2]
             ·linarith only[bad,h1,h12,h15,h17,h18,h27,h28,h6,hh1,hh12,hh13,hh6,hh7,hh9]
            ·linarith only[h10,h11,h17,h20,h22,h3,h4,h6,hh12,hh2]
        ·linarith only[bad,h0,h1,h10,h11,h12,h13,h18,h20,h21,h27,h6,hh2,hh3,hh4,hh7]
       ·linarith only[bad,h1,h10,h11,h12,h15,h18,h20,h21,h22,h27,h28,h3,h6,hh2,hh6]
    ·rcases lt_or_ge (u/2) (4) with hh3|hh3
     ·rcases lt_or_ge w (19) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h15,h20,h26,h27,h6,h9,hh0,hh4]
      ·linarith only[bad,h0,h10,h12,h14,h15,h18,h2,h20,h27,h3,h6,h9,hh3,hh4]
     ·rcases lt_or_ge u (9) with hh5|hh5
      ·linarith only[bad,h0,h1,h10,h11,h12,h13,h18,h20,h27,h3,h6,h9,hh2,hh3,hh5]
      ·rcases lt_or_ge r (13) with hh6|hh6
       ·rcases lt_or_ge (g/8) (3) with hh7|hh7
        ·linarith only[bad,h0,h1,h10,h11,h15,h17,h20,h27,h9,hh2,hh6,hh7]
        ·linarith only[h10,h17,h20,h21,h3,h4,hh6,hh7]
       ·rcases lt_or_ge e (1) with hh7|hh7
        ·rcases lt_or_ge (g/8) (3) with hh8|hh8
         ·linarith only[bad,h0,h1,h10,h15,h17,h20,h27,h9,hh6,hh7,hh8]
         ·linarith only[bad,h0,h1,h10,h15,h17,h20,h21,h27,h3,h9,hh7,hh8]
        ·rcases lt_or_ge g (17) with hh8|hh8
         ·rcases lt_or_ge k (11) with hh9|hh9
          ·linarith only[bad,h12,h15,h18,h2,h27,h3,h6,h9,hh5,hh6,hh8,hh9]
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·linarith only[bad,h0,h1,h15,h27,h6,h9,hh10,hh6,hh8,hh9]
           ·rcases h23 with h23|h23
            ·linarith only[h23,hh10]
            ·rcases lt_or_ge k (12) with hh12|hh12
             ·linarith only[h12,h18,h2,h4,h9,hh10,hh12,hh5,hh6]
             ·rcases lt_or_ge u (10) with hh13|hh13
              ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h6,hh12,hh13,hh8]
              ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h6,hh13,hh6,hh8]
         ·rcases lt_or_ge (g/8) (3) with hh9|hh9
          ·linarith only[h17,hh8,hh9]
          ·rcases lt_or_ge w (31) with hh10|hh10
           ·linarith only[bad,h0,h1,h10,h15,h17,h20,h27,h6,h9,hh10,hh9]
           ·rcases lt_or_ge r (16) with hh11|hh11
            ·linarith only[h10,h17,h20,h21,h3,h4,hh11,hh9]
            ·rcases lt_or_ge ((r-e)/2) (8) with hh12|hh12
             ·linarith only[h11,h6,hh11,hh12]
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases lt_or_ge k (16) with hh14|hh14
               ·linarith only[h2,h3,h9,hh10,hh13,hh14]
               ·rcases lt_or_ge w (32) with hh15|hh15
                ·rcases h23 with h23|h23
                 ·linarith only[bad,h0,h1,h10,h11,h15,h20,h23,h27,h6,hh12,hh14,hh15]
                 ·linarith only[bad,h0,h1,h15,h17,h20,h23,h27,h6,h9,hh15,hh9]
                ·rcases lt_or_ge g (25) with hh16|hh16
                 ·rcases lt_or_ge (u/2) (8) with hh17|hh17
                  ·linarith only[bad,h0,h1,h12,h14,h15,h18,h27,h6,h9,hh14,hh15,hh16,hh17]
                  ·linarith only[bad,h0,h1,h11,h12,h13,h18,h21,h22,h27,h6,h9,hh12,hh16,hh17]
                 ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                  ·linarith only[h17,hh16,hh17]
                  ·rcases lt_or_ge r (22) with hh18|hh18
                   ·linarith only[h10,h17,h20,h22,hh13,hh17,hh18,hh7]
                   ·rcases lt_or_ge (g/8) (5) with hh19|hh19
                    ·linarith only[bad,h0,h1,h10,h15,h17,h20,h27,h6,h9,hh18,hh19]
                    ·linarith only[bad,h0,h1,h10,h15,h17,h20,h22,h27,h6,h9,hh19]
              ·linarith only[bad,h1,h10,h11,h15,h20,h21,h27,h3,h6,h9,hh12,hh13]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3lo70 (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤26*k+22*r-19*e-14*w-16*g+79*i-19*b-57*v+10*(2*D)+28*(if 0<g then e else 0)+5*(g-g%16)+16*y:=by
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
  rw[if_neg (by omega:¬0<g)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z/2)-2*((u-z/2)/2) ∧ 0≤ 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h29: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y+1:=by clear * - hu1 zd4;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h32: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(26*k+22*r-19*e-14*w-16*g+79*i-19*b-57*v+10*(2*D)+28*0+5*(16*(g/16))+16*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h26,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h21 with h21|h21
    ·rcases h19 with h19|h19
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh4|hh4
      ·linarith only[bad,h0,h1,h11,h12,h16,h19,h21,h27,h28,h6,h8,hh0,hh1,hh4]
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge e (1) with hh9|hh9
        ·linarith only[bad,h0,h1,h12,h16,h17,h19,h21,h27,h29,h7,hh0,hh4,hh9]
        ·rcases lt_or_ge k (3) with hh10|hh10
         ·rcases lt_or_ge i (1) with hh11|hh11
          ·rcases lt_or_ge D (0) with hh12|hh12
           ·rcases h23 with h23|h23|h23|h23
            ·linarith only[h11,h23,hh1,hh9]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
             ·linarith only[h11,h23,h6,hh14]
             ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h27,h6,hh0,hh12,hh14]
            ·linarith only[h11,h21,h23,hh1,hh10,hh12,hh9]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
             ·linarith only[h11,h17,h23,h6,hh11,hh14]
             ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h27,h6,hh0,hh12,hh14]
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h27,h29,h6,hh0,hh1,hh12,hh4]
          ·linarith only[bad,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh1,hh11,hh4]
         ·linarith only[bad,h0,h1,h11,h15,h16,h17,h19,h27,h6,hh0,hh1,hh10]
       ·rcases h30 with h30|h30
        ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h30,h6,hh0,hh1,hh4]
        ·rcases h23 with h23|h23|h23|h23
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h23,h30,h9,hh0,hh1]
         ·linarith only[bad,h0,h1,h16,h17,h19,h21,h23,h30,h6,h9,hh0]
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h23,h30,h9,hh0,hh1]
         ·linarith only[bad,h0,h1,h16,h17,h19,h21,h23,h30,h6,h9,hh0]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[h11,h19,h6,hh4]
      ·linarith only[bad,h0,h1,h11,h16,h19,h21,h27,h4,h9,hh0,hh4]
    ·rcases h18 with h18|h18
     ·rcases h31 with h31|h31
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·linarith only[bad,h0,h1,h12,h15,h16,h18,h27,h31,h6,h8,h9,hh0,hh5]
       ·rcases h30 with h30|h30
        ·rcases h19 with h19|h19
         ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h27,h30,h6,hh0,hh1,hh5]
         ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h30,h4,h6,hh0,hh5]
        ·linarith only[bad,h0,h1,h11,h12,h16,h18,h21,h28,h30,h8,h9,hh0,hh1,hh5]
      ·rcases lt_or_ge r (3) with hh5|hh5
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·rcases h32 with h32|h32|h32
         ·linarith only[bad,h1,h11,h16,h17,h21,h31,h32,h7,h9,hh0,hh1,hh6]
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·linarith only[bad,h1,h11,h12,h16,h18,h21,h31,h6,h8,h9,hh0,hh8,hh9]
           ·linarith only[bad,h0,h1,h11,h15,h16,h18,h21,h31,h8,h9,hh0,hh9]
          ·linarith only[h12,h32,hh8]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h14,h16,h18,h21,h32,h6,h8,h9,hh0,hh8]
          ·linarith only[bad,h0,h1,h11,h12,h13,h16,h18,h21,h32,h8,h9,hh0,hh1,hh8]
        ·rcases h19 with h19|h19
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h31,h6,hh0,hh1,hh6]
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·linarith only[h12,h18,hh5,hh6,hh8]
          ·linarith only[bad,h0,h1,h12,h16,h18,h19,h21,h31,h6,h9,hh0,hh8]
       ·linarith only[bad,h0,h1,h15,h16,h18,h21,h31,h6,h9,hh0,hh5]
     ·rcases h24 with h24|h24
      ·rcases h31 with h31|h31
       ·rcases h29 with h29|h29
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h15,h18,h24,h27,h31,h6,h8,h9,hh0,hh7]
         ·rcases h19 with h19|h19
          ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh1,hh7]
          ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h29,h4,h6,hh0,hh7]
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h12,h15,h18,h24,h29,h31,h6,h8,h9,hh0,hh8]
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h30,h6,hh0,hh1,hh8]
           ·linarith only[bad,h0,h1,h12,h16,h19,h21,h29,h30,h4,h6,hh0,hh8]
         ·rcases lt_or_ge D (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h18,h21,h24,h30,h6,h8,h9,hh0,hh8]
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h10,h11,h16,h19,h21,h24,h30,h9,hh0,hh1,hh8]
           ·linarith only[bad,h0,h1,h16,h19,h21,h30,h4,h6,h9,hh0,hh8]
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·linarith only[h11,h12,h14,h18,h6,hh7,hh8]
          ·rcases h32 with h32|h32|h32
           ·linarith only[bad,h1,h11,h16,h17,h21,h31,h32,h7,h9,hh0,hh1,hh6]
           ·linarith only[h12,h14,h32,hh8]
           ·linarith only[bad,h0,h1,h10,h11,h12,h13,h16,h21,h24,h32,h9,hh0,hh1,hh6,hh8]
         ·linarith only[bad,h0,h1,h10,h11,h15,h16,h21,h24,h31,h9,hh0,hh6,hh7]
        ·rcases h19 with h19|h19
         ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h31,h6,hh0,hh1,hh6]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[h11,h19,h6,hh8]
          ·linarith only[bad,h0,h1,h10,h11,h15,h16,h21,h24,h31,h4,h9,hh0,hh8]
      ·rcases lt_or_ge D (0) with hh5|hh5
       ·linarith only[bad,h0,h1,h16,h21,h24,h27,h4,h6,h9,hh0,hh5]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h14,h16,h24,h27,h4,h6,h9,hh0,hh5,hh6]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·linarith only[h14,h28,hh6,hh7]
         ·rcases h29 with h29|h29
          ·rcases h19 with h19|h19
           ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h27,h29,h6,hh0,hh1,hh7]
           ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h29,h4,h6,hh0,hh7]
          ·rcases h30 with h30|h30
           ·rcases h19 with h19|h19
            ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h30,h6,hh0,hh1,hh7]
            ·linarith only[bad,h0,h1,h12,h16,h19,h21,h29,h30,h4,h6,hh0,hh7]
           ·rcases h19 with h19|h19
            ·linarith only[bad,h0,h1,h11,h16,h19,h21,h24,h30,h9,hh0,hh1,hh5]
            ·linarith only[bad,h0,h1,h16,h19,h21,h30,h4,h6,h9,hh0,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (show 0<g by omega)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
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
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h23: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r:=by clear * - wf;omega
  have h26: 0≤ r+i-w ∨ 0≤ r+2*g+2*i-2*w-e ∨ 0≤ 8*r+8*g+10*i+4-10*w-4*e:=by clear * - ml;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  have h29: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h30: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h31: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(26*k+22*r-19*e-14*w-16*g+79*i-19*b-57*v+10*(2*D)+28*e+5*(16*(g/16))+16*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h27,hh0]
  ·rcases h23 with h23|h23
   ·rcases h21 with h21|h21
    ·rcases lt_or_ge (u/2) (1) with hh3|hh3
     ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h21,h28,h3,h5,h9,hh0,hh3]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h11,h16,h20,h6,hh4]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h12,h13,h18,h19,h21,h23,h28,h9,hh0,hh3,hh5]
       ·rcases lt_or_ge k (7) with hh6|hh6
        ·linarith only[bad,h11,h12,h13,h18,h19,h2,h21,h28,h4,h9,hh0,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h1,h15,h19,h21,h23,h28,h4,h9,hh0,hh6]
    ·linarith only[bad,h0,h1,h15,h16,h19,h21,h23,h27,h28,h5,h9]
   ·rcases lt_or_ge (u/4) (2) with hh2|hh2
    ·rcases lt_or_ge k (8) with hh3|hh3
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge u (7) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h14,h15,h16,h18,h23,h28,h3,h5,h9,hh0,hh7]
         ·rcases lt_or_ge k (5) with hh8|hh8
          ·linarith only[h12,h13,h16,h18,h2,h20,h3,h9,hh4,hh6,hh7,hh8]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·linarith only[h11,h16,h20,h6,hh9]
           ·rcases h30 with h30|h30
            ·rcases h31 with h31|h31|h31|h31|h31
             ·linarith only[bad,h0,h1,h12,h15,h16,h18,h19,h20,h31,h5,h9,hh0,hh5]
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·linarith only[h17,h31,hh12]
              ·linarith only[bad,h0,h1,h10,h15,h17,h20,h23,h27,h28,h5,h9,hh12,hh3]
             ·linarith only[h13,h31,hh6,hh7]
             ·rcases lt_or_ge a (2) with hh12|hh12
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h19,h23,h28,hh0,hh12,hh13,hh7,hh8,hh9]
               ·linarith only[bad,h0,h1,h10,h15,h17,h20,h23,h27,h28,h5,h9,hh13,hh3]
              ·rcases lt_or_ge u (4) with hh13|hh13
               ·rcases lt_or_ge r (9) with hh14|hh14
                ·linarith only[h12,h16,h18,h23,hh12,hh13,hh14,hh8]
                ·linarith only[bad,h0,h1,h12,h15,h18,h23,h28,h3,h5,h9,hh0,hh12,hh13,hh14]
               ·rcases lt_or_ge (u/2) (2) with hh14|hh14
                ·linarith only[h14,hh13,hh14]
                ·rcases lt_or_ge (u/4) (1) with hh15|hh15
                 ·linarith only[h13,h29,hh14,hh15,hh6]
                 ·rcases lt_or_ge (u/2) (3) with hh16|hh16
                  ·linarith only[h14,h31,hh15,hh16]
                  ·linarith only[h13,hh16,hh5,hh6]
             ·linarith only[h30,h31]
            ·rcases lt_or_ge k (7) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h16,h19,h20,h30,h5,h9,hh0,hh11]
             ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h30,h9,hh0,hh11,hh5,hh9]
        ·linarith only[bad,h0,h1,h12,h16,h18,h19,h20,h28,h5,h9,hh0,hh5,hh6]
       ·linarith only[h12,h16,h18,h2,h20,h3,h9,hh3,hh4,hh5]
      ·linarith only[bad,h1,h12,h15,h16,h18,h19,h20,h28,h29,h5,h9,hh0,hh2,hh4]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h11,h16,h20,h6,hh4]
      ·rcases lt_or_ge r (9) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h28,h29,hh0,hh2,hh3,hh4,hh5]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h28,h29,h9,hh0,hh2,hh3,hh5,hh6]
        ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h20,h27,h28,h29,h5,h9,hh2,hh6]
    ·rcases h26 with h26|h26|h26
     ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h26,h27,h28,h29,h4,h9,hh2]
     ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h26,h28,h29,h9,hh0,hh2]
     ·rcases h30 with h30|h30
      ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h26,h28,h30,h9,hh0,hh2]
      ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h26,h29,h30,h9,hh0,hh2]
 ·rw[if_pos (show 0<g by omega)]
  have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h22: 0≤ n-1:=by clear * - np;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h29: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(26*k+22*r-19*e-14*w-16*g+79*i-19*b-57*v+10*(2*D)+28*e+5*(16*(g/16))+16*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h29,hh0]
  ·rcases h24 with h24|h24
   ·linarith only[bad,h0,h1,h10,h16,h20,h22,h24,h25,h3,h34,h5,h9,hh0]
   ·rcases h35 with h35|h35
    ·linarith only[bad,h0,h1,h16,h19,h20,h24,h25,h34,h35,h5,h9,hh0]
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·linarith only[bad,h0,h1,h17,h19,h20,h25,h35,h5,h7,h9,hh0,hh3]
     ·linarith only[bad,h0,h1,h17,h19,h20,h24,h25,h29,h34,h5,h7,h9,hh3]
 ·rw[if_pos (show 0<g by omega)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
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
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(26*k+22*r-19*e-14*w-16*g+79*i-19*b-57*v+10*(2*D)+28*e+5*(16*(g/16))+16*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h26,hh0]
  ·rcases lt_or_ge ((r-e)/2) (3) with hh1|hh1
   ·rcases lt_or_ge (u/4) (1) with hh2|hh2
    ·linarith only[h10,h11,h12,h16,h18,h2,h20,h28,h3,h4,h6,h9,hh1,hh2]
    ·rcases lt_or_ge k (6) with hh3|hh3
     ·rcases lt_or_ge (u/4) (2) with hh4|hh4
      ·rcases h30 with h30|h30|h30|h30|h30
       ·rcases lt_or_ge k (5) with hh6|hh6
        ·linarith only[bad,h10,h11,h15,h16,h2,h20,h21,h3,h30,h9,hh0,hh1,hh6]
        ·linarith only[bad,h1,h10,h11,h15,h16,h20,h21,h3,h30,h6,hh0,hh1,hh6]
       ·linarith only[h10,h11,h20,h21,h3,h30,h4,h6,hh1]
       ·linarith only[h28,h30,hh2]
       ·linarith only[h11,h12,h18,h21,h3,h30,h4,h6,hh1,hh2,hh3]
       ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h30,h4,h6,h9,hh1,hh4]
      ·linarith only[h11,h12,h18,h21,h28,h3,h4,h6,hh1,hh3,hh4]
     ·linarith only[bad,h1,h10,h11,h15,h16,h20,h21,h27,h3,h6,hh0,hh1,hh3]
   ·rcases lt_or_ge u (6) with hh2|hh2
    ·rcases lt_or_ge (u/4) (1) with hh3|hh3
     ·rcases lt_or_ge r (7) with hh4|hh4
      ·linarith only[h10,h12,h16,h18,h2,h20,h28,h3,h4,h9,hh3,hh4]
      ·rcases lt_or_ge w (9) with hh5|hh5
       ·rcases h23 with h23|h23
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h14,h15,h16,h18,h20,h27,h3,h5,h9,hh0,hh7]
         ·linarith only[bad,h0,h1,h10,h12,h13,h16,h18,h19,h20,h23,h27,h9,hh0,hh5,hh7]
        ·linarith only[bad,h0,h1,h15,h16,h19,h20,h23,h27,h5,h9,hh0,hh5]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases lt_or_ge k (5) with hh8|hh8
          ·linarith only[h2,h3,h9,hh5,hh7,hh8]
          ·rcases lt_or_ge v (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h27,h28,hh0,hh3,hh5,hh6,hh8,hh9]
           ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h27,h28,h9,hh0,hh3,hh5,hh6,hh9]
         ·omega
        ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h26,h27,h28,h3,h5,h9,hh3,hh6]
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[h14,h28,hh3,hh4]
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge k (5) with hh7|hh7
        ·linarith only[h11,h12,h18,h2,h29,h3,h4,h5,h9,hh1,hh3,hh7]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·rcases h30 with h30|h30|h30|h30|h30
          ·rcases lt_or_ge w (11) with hh10|hh10
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h19,h29,h30,hh0,hh1,hh10,hh3,hh4,hh8]
           ·rcases lt_or_ge e (1) with hh11|hh11
            ·rcases lt_or_ge i (1) with hh12|hh12
             ·rcases lt_or_ge k (6) with hh13|hh13
              ·linarith only[h2,h3,h9,hh10,hh12,hh13]
              ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h30,hh0,hh10,hh11,hh13,hh2,hh8]
             ·linarith only[bad,h1,h11,h12,h15,h17,h18,h19,h30,h4,hh0,hh1,hh12,hh2,hh7,hh8]
            ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h30,h9,hh0,hh1,hh10,hh11,hh2,hh8]
          ·linarith only[h17,h30,hh8]
          ·linarith only[h14,h30,hh4]
          ·linarith only[h30,hh2,hh3]
          ·linarith only[h29,h30]
         ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h26,h27,h3,h5,h9,hh2,hh8]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·rcases lt_or_ge k (5) with hh8|hh8
         ·linarith only[h10,h12,h14,h16,h18,h2,h20,h3,h9,hh4,hh7,hh8]
         ·rcases lt_or_ge u (5) with hh10|hh10
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
            ·linarith only[bad,h0,h1,h10,h11,h12,h13,h16,h18,h20,h23,h29,hh0,hh10,hh12,hh4,hh8]
            ·linarith only[bad,h0,h1,h10,h11,h12,h13,h18,h20,h29,h3,h5,h9,hh0,hh10,hh12,hh4]
           ·linarith only[bad,h0,h1,h12,h13,h16,h18,h20,h23,h29,h3,h5,h9,hh0,hh10,hh4]
          ·rcases lt_or_ge k (6) with hh11|hh11
           ·linarith only[h11,h12,h18,h2,h3,h5,h9,hh1,hh10,hh11,hh7]
           ·rcases h30 with h30|h30|h30|h30|h30
            ·rcases lt_or_ge r (7) with hh13|hh13
             ·linarith only[bad,h0,h1,h10,h11,h12,h15,h18,h19,h20,h30,hh0,hh1,hh11,hh13,hh2]
             ·rcases lt_or_ge (g/8) (2) with hh14|hh14
              ·rcases h23 with h23|h23
               ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h23,h30,hh0,hh11,hh13,hh14,hh2]
               ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h20,h23,h30,h9,hh0,hh10,hh13,hh14]
              ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h26,h3,h30,h5,h9,hh14,hh2]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·linarith only[h17,h30,hh13]
             ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h26,h29,h3,h5,h9,hh13,hh2]
            ·linarith only[h30,hh10]
            ·linarith only[h30,hh2,hh3]
            ·rcases lt_or_ge (u/4) (2) with hh13|hh13
             ·linarith only[h30,hh10,hh13]
             ·linarith only[h28,hh13,hh2]
        ·rcases lt_or_ge D (0) with hh8|hh8
         ·rcases lt_or_ge k (5) with hh9|hh9
          ·linarith only[h11,h12,h13,h18,h2,h3,h4,h5,h9,hh1,hh4,hh8,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[bad,h1,h11,h12,h15,h17,h18,h19,h29,h4,hh0,hh1,hh10,hh2,hh7,hh9]
           ·linarith only[bad,h1,h10,h12,h15,h17,h18,h20,h26,h29,h3,h5,h9,hh10,hh2,hh7]
         ·linarith only[bad,h1,h10,h11,h12,h18,h20,h29,h3,h5,h9,hh0,hh1,hh2,hh7,hh8]
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·linarith only[h14,hh2,hh3]
     ·rcases lt_or_ge a (2) with hh4|hh4
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·linarith only[bad,h0,h1,h11,h12,h13,h18,h19,h20,h27,h5,hh0,hh1,hh2,hh3,hh4,hh6]
       ·rcases h29 with h29|h29
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·linarith only[h17,hh6,hh8]
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·linarith only[h17,h26,hh8,hh9]
          ·rcases lt_or_ge k (11) with hh10|hh10
           ·linarith only[bad,h10,h15,h17,h2,h20,h21,h27,h3,h5,h9,hh10,hh8,hh9]
           ·rcases lt_or_ge r (11) with hh11|hh11
            ·linarith only[bad,h1,h10,h15,h17,h20,h21,h27,h3,h5,hh10,hh11,hh8,hh9]
            ·rcases lt_or_ge u (11) with hh12|hh12
             ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h19,h20,h27,h9,hh10,hh12,hh8,hh9]
             ·rcases lt_or_ge g (17) with hh13|hh13
              ·rcases lt_or_ge ((r-e)/2) (6) with hh14|hh14
               ·linarith only[bad,h0,h1,h11,h12,h15,h18,h21,h22,h27,hh11,hh12,hh13,hh14,hh9]
               ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h27,h5,hh12,hh13,hh14,hh4,hh9]
              ·rcases lt_or_ge (g/8) (3) with hh14|hh14
               ·linarith only[h17,hh13,hh14]
               ·rcases lt_or_ge w (31) with hh15|hh15
                ·linarith only[bad,h0,h1,h10,h15,h17,h19,h20,h27,h5,h9,hh14,hh15,hh9]
                ·rcases lt_or_ge u (15) with hh16|hh16
                 ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h27,h3,h5,h9,hh15,hh16,hh9]
                 ·rcases lt_or_ge (u/2) (8) with hh17|hh17
                  ·rcases lt_or_ge r (17) with hh18|hh18
                   ·linarith only[bad,h10,h12,h14,h15,h17,h18,h2,h20,h27,h3,h5,h9,hh14,hh17,hh18,hh9]
                   ·rcases lt_or_ge k (16) with hh19|hh19
                    ·linarith only[bad,h10,h12,h15,h18,h2,h20,h27,h3,h5,h9,hh16,hh18,hh19,hh9]
                    ·rcases lt_or_ge v (1) with hh20|hh20
                     ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                      ·linarith only[bad,h0,h1,h10,h12,h14,h15,h17,h18,h19,h20,h27,hh17,hh19,hh20,hh21,hh9]
                      ·linarith only[bad,h0,h1,h10,h12,h14,h15,h17,h18,h20,h26,h27,h3,h5,h9,hh17,hh21]
                     ·linarith only[bad,h0,h10,h12,h14,h15,h18,h19,h2,h20,h27,h9,hh15,hh17,hh20,hh9]
                  ·rcases lt_or_ge (u/4) (4) with hh18|hh18
                   ·linarith only[h14,h28,hh17,hh18]
                   ·rcases lt_or_ge g (25) with hh19|hh19
                    ·linarith only[bad,h0,h1,h12,h13,h18,h19,h21,h22,h27,h29,h5,hh17,hh18,hh19,hh9]
                    ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                     ·linarith only[h17,hh19,hh20]
                     ·rcases lt_or_ge (g/16) (2) with hh22|hh22
                      ·linarith only[h17,h26,hh20,hh22]
                      ·rcases lt_or_ge w (55) with hh23|hh23
                       ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h3,h5,h9,hh22,hh23]
                       ·rcases lt_or_ge g (42) with hh24|hh24
                        ·linarith only[bad,h0,h1,h15,h21,h27,h3,h5,h9,hh22,hh23,hh24]
                        ·rcases lt_or_ge (g/8) (6) with hh25|hh25
                         ·linarith only[h17,hh24,hh25]
                         ·rcases lt_or_ge (g/16) (3) with hh27|hh27
                          ·linarith only[h17,h26,hh25,hh27]
                          ·linarith only[bad,h0,h1,h10,h15,h20,h21,h26,h27,h3,h5,h9,hh27]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·linarith only[h17,hh6,hh8]
         ·rcases lt_or_ge r (11) with hh10|hh10
          ·linarith only[h10,h17,h20,h21,h3,h4,hh10,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·linarith only[h17,h26,hh11,hh8]
           ·rcases lt_or_ge w (23) with hh12|hh12
            ·linarith only[bad,h0,h1,h10,h15,h20,h21,h29,h5,h9,hh10,hh11,hh12]
            ·rcases lt_or_ge g (18) with hh13|hh13
             ·linarith only[bad,h0,h1,h15,h21,h29,h3,h5,h9,hh11,hh12,hh13]
             ·rcases lt_or_ge (g/8) (3) with hh14|hh14
              ·linarith only[h17,hh13,hh14]
              ·rcases lt_or_ge k (16) with hh15|hh15
               ·linarith only[bad,h10,h15,h17,h2,h20,h21,h29,h3,h5,h9,hh11,hh14,hh15]
               ·rcases lt_or_ge w (32) with hh16|hh16
                ·linarith only[bad,h0,h1,h10,h15,h17,h19,h20,h29,h9,hh11,hh14,hh15,hh16]
                ·rcases lt_or_ge (u/2) (8) with hh17|hh17
                 ·linarith only[bad,h0,h1,h10,h12,h14,h15,h18,h20,h29,h5,h9,hh11,hh15,hh16,hh17]
                 ·rcases lt_or_ge g (25) with hh18|hh18
                  ·linarith only[bad,h0,h1,h12,h13,h18,h21,h29,h3,h5,h9,hh11,hh17,hh18]
                  ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                   ·linarith only[h17,hh18,hh21]
                   ·rcases lt_or_ge (g/16) (2) with hh26|hh26
                    ·linarith only[h17,h26,hh21,hh26]
                    ·rcases lt_or_ge w (63) with hh27|hh27
                     ·linarith only[bad,h0,h1,h10,h15,h20,h21,h29,h3,h5,h9,hh26,hh27]
                     ·linarith only[bad,h0,h1,h10,h15,h20,h21,h26,h29,h3,h5,h9,hh27]
      ·rcases lt_or_ge r (7) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[h16,h20,h22,h5,hh4,hh5,hh7]
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·rcases lt_or_ge k (6) with hh9|hh9
          ·linarith only[h11,h12,h18,h22,h3,h4,h5,hh1,hh2,hh8,hh9]
          ·linarith only[bad,h1,h11,h12,h13,h18,h19,h22,h27,h4,hh0,hh1,hh3,hh7,hh8,hh9]
         ·linarith only[h20,h22,h3,h4,h5,hh4,hh5,hh8]
       ·rcases h23 with h23|h23
        ·rcases h29 with h29|h29
         ·rcases lt_or_ge w (13) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h18,h19,h20,h23,h27,hh0,hh2,hh3,hh4,hh5,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h22,h23,h27,hh0,hh10,hh2,hh3,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh12|hh12
            ·linarith only[h17,h26,hh10,hh12]
            ·rcases lt_or_ge k (13) with hh13|hh13
             ·linarith only[bad,h0,h1,h15,h20,h22,h27,h3,h5,h9,hh12,hh13,hh4]
             ·rcases lt_or_ge g (19) with hh14|hh14
              ·linarith only[bad,h0,h1,h15,h19,h20,h22,h23,h27,hh12,hh13,hh14,hh4]
              ·rcases lt_or_ge (g/8) (3) with hh15|hh15
               ·linarith only[h17,hh14,hh15]
               ·rcases lt_or_ge w (33) with hh16|hh16
                ·linarith only[bad,h0,h1,h15,h17,h19,h20,h27,h5,h9,hh12,hh15,hh16,hh4]
                ·rcases lt_or_ge u (16) with hh17|hh17
                 ·linarith only[bad,h0,h12,h15,h18,h2,h20,h27,h3,h5,h9,hh12,hh16,hh17,hh4]
                 ·rcases lt_or_ge (u/2) (8) with hh18|hh18
                  ·linarith only[h14,hh17,hh18]
                  ·rcases lt_or_ge (u/4) (4) with hh19|hh19
                   ·linarith only[h28,hh17,hh19]
                   ·rcases lt_or_ge g (25) with hh20|hh20
                    ·linarith only[bad,h0,h1,h12,h13,h18,h19,h20,h22,h23,h27,h29,hh12,hh18,hh19,hh20,hh4]
                    ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                     ·linarith only[h17,hh20,hh21]
                     ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                      ·linarith only[h17,h26,hh21,hh23]
                      ·linarith only[bad,h0,h1,h15,h19,h20,h22,h26,h27,h5,h9,hh23,hh4]
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h18,h19,h22,h23,h29,hh0,hh2,hh3,hh5,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[h17,hh10,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·linarith only[h17,h26,hh10,hh11]
            ·rcases lt_or_ge k (17) with hh12|hh12
             ·linarith only[bad,h0,h1,h15,h20,h22,h29,h3,h5,h9,hh11,hh12,hh4]
             ·rcases lt_or_ge g (25) with hh13|hh13
              ·linarith only[bad,h0,h1,h15,h19,h20,h22,h23,h29,hh11,hh12,hh13,hh4]
              ·rcases lt_or_ge (g/8) (4) with hh14|hh14
               ·linarith only[h17,hh13,hh14]
               ·rcases lt_or_ge (g/16) (2) with hh15|hh15
                ·linarith only[h17,h26,hh14,hh15]
                ·linarith only[bad,h0,h1,h15,h19,h20,h22,h26,h29,h5,h9,hh15,hh4]
        ·linarith only[h23,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y : ℤ}
theorem lightCost72 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (zr:(e+u)%2=0 ∨ (e+u-1)%8=0)
 (yl: -((e+u)%8) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D+e-4 ≤ y ∧ (g-e ≤ y ∨ 2*D-g+3*e ≤ y))
 (no:0<g → i≤e)
 (mid:Middle69 i v k r e w g a) :
 0 ≤ 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have small:=mid.small
 have yl1:-4≤y:=by clear * - tw zr yl;omega
 have dl:-1≤D:=by clear * - lo;omega
 have bad' : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y < 0 → False:=by
  intro hx
  have bad : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y≤-1:=by clear * - hx;omega
  rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : 0≤w ∨ -w≤k := by clear * - zero;omega
   have p17 : v=0 ∨ (2≤r ∧ w≤0) := by clear * - vn iv ii z3;omega
   have p19 : v=0 ∨ k=1-2*w ∨ 2+r-2*w≤2*k := by clear * - vn iv ii g0 three;omega
   have p20 : r≤0 ∨ 2≤r ∨ w≤0 ∨ 2≤w := by by_contra! h;exact small g0 (by omega) (by omega)
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   rcases p24 with ⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩
   ·rcases zl with u1p0|u1p0
    ·rcases p17 with u2p0|⟨u2p0,u2p1⟩
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·rcases p16 with u2p0|u2p0
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·rcases p17 with u4p0|⟨u4p0,u4p1⟩
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·rcases p20 with u6p0|u6p0|u6p0|u6p0
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0,u7p0]
         ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u6p0]
        ·linarith only[eu,rn,ki,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0,u5p0]
       ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
         ·linarith only[eu,u3p0,u5p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·have u3p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·rcases p16 with u4p0|u4p0
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
      ·rcases p20 with u4p0|u4p0|u4p0|u4p0
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,p5,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u3p0,u4p0]
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,en,p5,bad,g0,p23,u0p0,u0p1,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,vn,p8,bad,g0,wi,p23,u0p0,u0p1,u3p0,u4p0]
     ·linarith only[rn,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·rcases p16 with u2p0|u2p0
     ·linarith only[ii,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
     ·linarith only[ii,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·rcases p16 with u3p0|u3p0
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
     ·have u3p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[eu,p5,rn,p22,u0p0,u3p0]
      ·linarith only[ii,eu,p5,bad,g0,wi,p23,u0p0,u0p1,u1p0,u2p0,u3p0]
    ·rcases p19 with u2p0|u2p0|u2p0
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p16 with u5p0|u5p0
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
       ·linarith only[ii,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u2p0,u4p0]
      ·linarith only[eu,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0,u5p0]
        ·have u6p : ((r-e)/2)≤0 ∨ 1≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
         ·linarith only[ii,eu,p5,dl,yl1,bad,g0,p22,u0p0,u1p1,u2p0,u4p0,u5p0,u6p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p8,p22,u0p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,rn,dl,bad,g0,p23,u0p0,u1p0,u2p0,u4p0,u6p0]
        ·linarith only[ii,iv,p5,p8,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p22,u0p0,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u4p0,u6p0]
        ·linarith only[ii,iv,en,p5,yl1,bad,g0,p22,u0p0,u0p1,u1p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
  have gp:32≤g:=by clear * - gd ge;omega
  specialize no (by omega)
  rcases cs with ⟨gr,g1,g2,g3,g4⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  ·have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p18 : 2*g≤w+r ∨ 2*g-i≤r := by clear * - g1;omega
   rcases p16 with u0p0|u0p0
   ·rcases p18 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u1p0]
    ·linarith only[ii,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
   ·rcases p18 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u0p0,u1p0]
    ·linarith only[ii,iv,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
  ·obtain ⟨nd,ne,ng⟩:=ny hu hn (by omega)
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p19 : v=0 ∨ 2≤r := by clear * - vr vn iv ii;omega
   have p21 : a+2*g-w-r≤n ∨ 2*g-r-i≤2*n := by clear * - alt;omega
   have p23 : n-2*(n/2)≤1 := by clear * - hn;omega
   have p24 : 2*(n/2)≤D := by clear * - nd;omega
   have p27 : -e≤y := by clear * - yl hu en eu;omega
   rcases p16 with u0p0|u0p0
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u1p0]
    ·rcases ng with u2p0|u2p0
     ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u2p0]
     ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u1p0,u2p0]
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u0p0,u1p0]
    ·rcases p19 with u2p0|u2p0
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,ki,p8,bad,gp,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,p8,bad,no,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p10 : g=32*(g/32) := by clear * - gd;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p20 : v=0 ∨ a=1 := by clear * - va vn iv ii;omega
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   have u0p : ((r-e)/2)≤11 ∨ 12≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
   rcases u0p with u0p0|u0p0
   ·have u1p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
    rcases u1p with u1p0|u1p0
    ·rcases p24 with ⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩
     ·linarith only[ii,vn,eu,p8,an,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·linarith only[ii,vn,p8,an,dl,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·rcases p16 with u3p0|u3p0
      ·have u4p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·have u6p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,p5,p10,yl1,bad,gp,ww,p22,u0p0,u2p0,u2p1,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[vn,p5,an,p10,wr,wl,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
      ·rcases p20 with u4p0|u4p0
       ·have u5p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u3p0,u5p0,u6p0,u7p0]
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,gp,wr,ww,p22,u1p0,u2p0,u3p0,u4p0,u6p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·linarith only[vn,eu,p5,p8,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u8p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[eu,p5,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u7p0]
        ·have u6p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,eu,p5,p8,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p5,dl,yl1,bad,wr,wl,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
    ·have u2p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·linarith only[vn,eu,p5,p8,an,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0]
     ·have u3p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[vn,iv,eu,p5,p8,an,dl,bad,gp,wr,wl,p23,u1p0,u2p0,u3p0]
      ·have u4p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[p5,p8,p10,dl,yl1,bad,no,gp,wl,ww,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
       ·linarith only[vn,iv,eu,p5,an,p10,wr,wl,u0p0,u1p0,u3p0,u4p0]
   ·rcases p24 with ⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩
    ·linarith only[ii,vn,eu,p5,p8,an,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·linarith only[ii,vn,p5,p8,an,dl,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·rcases p16 with u2p0|u2p0
     ·have u3p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,vn,p5,p8,an,p10,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u3p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u4p0,u5p0]
        ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u3p0,u4p0,u5p0]
      ·have u4p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u3p0,u4p0]
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p5,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u3p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p8,an,p10,yl1,bad,wr,wl,p22,u1p0,u1p1,u7p0]
        ·linarith only[vn,eu,p5,p8,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u5p0]
     ·rcases p20 with u3p0|u3p0
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u2p0,u6p0]
         ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
        ·have u6p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·have u9p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
            rcases u9p with u9p0|u9p0
            ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u2p0,u4p0,u5p0,u6p0,u8p0,u9p0]
            ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u2p0,u5p0,u7p0,u9p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,ww,p22,u1p0,u2p0,u3p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[ii,vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u7p0]
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·linarith only[vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u4p0,u5p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·linarith only[ii,vn,eu,p8,p10,dl,yl1,bad,wr,ww,p22,u1p0,u2p0,u3p0,u6p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p8,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·linarith only[vn,eu,p5,p8,dl,yl1,bad,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0]
 exact le_of_not_gt bad'
end ProximityPrize.SubmissionBinaryLower.T60
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frz3high70 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (evD:u=0→D%2=0) (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y) :
  0≤307*k+78*r-255*e-143*w-60*g+770*i-292*b-450*v+40*(2*D)+2*(a-a%2)+30*(g-g%16)+4*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 unfold HFlat at hf
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have pl:=pol g0
  have sc:=src g0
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
  have h13: 0≤ D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z/2)-2*((u-z/2)/2) ∧ 0≤ 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -w ∨ 0≤ i-1 ∨ 0≤ a-2:=by clear * - pl;omega
  have h29: 0≤ -e ∨ 0≤ -i-v:=by clear * - sc eu;omega
  have h30: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0≤ -1-(307*k+78*r-255*e-143*w-60*g+770*i-292*b-450*v+40*(2*D)+2*(2*(a/2))+30*(16*(g/16))+4*y):=by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h30,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h16,h26,hh2]
    ·rcases h18 with h18|h18
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh0,hh2,hh5]
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases h29 with h29|h29
          ·linarith only[h29,hh5]
          ·rcases h24 with h24|h24
           ·rcases lt_or_ge (u-z/2) (0) with hh10|hh10
            ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
             ·linarith only[h10,h11,h12,h16,h24,h29,h3,h6,h8,hh10,hh11]
             ·linarith only[bad,h0,h1,h11,h16,h21,h27,h3,h6,h9,hh0,hh11,hh2,hh7]
            ·linarith only[h11,h12,h2,h29,h3,h9,hh1,hh10,hh5,hh7]
           ·linarith only[h11,h2,h24,h29,h3,h9,hh1,hh5,hh7]
         ·rcases h19 with h19|h19
          ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h6,h9,hh0,hh2,hh6,hh7]
          ·linarith only[bad,h0,h1,h16,h19,h21,h27,h6,h9,hh0,hh2,hh7]
        ·rcases h19 with h19|h19
         ·linarith only[bad,h0,h1,h12,h16,h17,h19,h21,h27,h6,h9,hh0,hh2,hh6]
         ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h4,h6,hh0,hh2,hh6]
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
       ·rcases h29 with h29|h29
        ·linarith only[bad,h0,h1,h12,h14,h16,h18,h21,h27,h29,h8,h9,hh0,hh2,hh5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h11,h12,h14,h18,h29,h3,h6,h8,hh5,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h15,h16,h21,h27,h8,h9,hh0,hh2,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·rcases h24 with h24|h24
            ·rcases lt_or_ge (u-z/2) (-1) with hh12|hh12
             ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h12,h14,h15,h16,h24,h27,h6,h8,h9,hh0,hh13,hh2]
              ·linarith only[bad,h0,h1,h10,h12,h13,h16,h24,h27,h6,h8,h9,hh0,hh12,hh13,hh2]
             ·linarith only[h12,h2,h29,h3,h9,hh10,hh12,hh8]
            ·linarith only[h2,h24,h29,h3,h9,hh10,hh8]
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h27,h29,h6,h9,hh0,hh10,hh2,hh5]
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh0,hh2,hh6]
        ·rcases h28 with h28|h28|h28
         ·rcases h19 with h19|h19
          ·linarith only[bad,h0,h1,h11,h12,h13,h14,h16,h19,h27,h28,hh0,hh1,hh2,hh5,hh6]
          ·linarith only[bad,h0,h1,h12,h13,h14,h16,h19,h27,h28,h6,h9,hh0,hh2,hh5]
         ·linarith only[bad,h1,h11,h12,h13,h16,h21,h27,h28,h3,h6,h9,hh0,hh1,hh2,hh5]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[h28,h30,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·rcases h23 with h23|h23|h23|h23
            ·linarith only[h11,h23,hh1,hh6]
            ·linarith only[bad,h1,h12,h13,h14,h16,h23,h27,h3,h6,h9,hh2,hh5,hh8,hh9]
            ·linarith only[h11,h12,h14,h23,hh1,hh5,hh6,hh9]
            ·linarith only[bad,h1,h16,h17,h21,h23,h27,h3,h6,h9,hh2,hh8,hh9]
           ·rcases h29 with h29|h29
            ·linarith only[h29,hh6]
            ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h16,h21,h27,h29,h6,h9,hh11,hh2,hh8,hh9]
             ·linarith only[bad,h0,h1,h12,h16,h17,h21,h27,h29,h6,h9,hh11,hh2,hh8]
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h16,h17,h21,h27,h7,h8,h9,hh0,hh2,hh5]
       ·rcases h29 with h29|h29
        ·linarith only[h29,hh5]
        ·rcases lt_or_ge D (0) with hh8|hh8
         ·linarith only[bad,h0,h1,h16,h17,h21,h27,h29,h6,h9,hh0,hh2,hh8]
         ·rcases h28 with h28|h28|h28
          ·rcases lt_or_ge D (1) with hh10|hh10
           ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h29,hh0,hh1,hh10,hh2,hh5]
           ·rcases lt_or_ge k (1) with hh12|hh12
            ·rcases lt_or_ge (u-z/2) (0) with hh13|hh13
             ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
              ·linarith only[h11,h12,h18,h6,hh13,hh14]
              ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h6,h8,h9,hh0,hh14,hh2]
             ·linarith only[h11,h12,h28,hh1,hh12,hh13,hh5]
            ·linarith only[bad,h0,h1,h11,h16,h27,h28,h29,h6,hh0,hh1,hh10,hh12,hh2]
          ·linarith only[h28,h29,h3]
          ·rcases lt_or_ge (a/2) (1) with hh10|hh10
           ·linarith only[h28,h30,hh10]
           ·rcases lt_or_ge ((u-z/2)/2) (0) with hh11|hh11
            ·rcases h24 with h24|h24
             ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h28,h3,h6,h9,hh10,hh11,hh2]
             ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h3,h6,h9,hh10,hh11,hh2]
            ·rcases lt_or_ge k (1) with hh12|hh12
             ·linarith only[h11,h12,h14,h2,h29,h3,h9,hh1,hh11,hh12,hh5]
             ·rcases lt_or_ge (u-z/2) (1) with hh13|hh13
              ·linarith only[bad,h0,h1,h12,h16,h27,h29,h6,h9,hh10,hh12,hh13,hh2,hh8]
              ·linarith only[bad,h0,h1,h12,h16,h17,h27,h29,h6,h9,hh10,hh13,hh2,hh8]
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
       ·rcases lt_or_ge r (5) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h11,h12,h14,h18,h6,hh5,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h15,h16,h21,h27,h8,h9,hh0,hh2,hh7,hh8]
          ·rcases h28 with h28|h28|h28
           ·rcases h24 with h24|h24
            ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh11|hh11
             ·linarith only[h12,h14,h18,hh11,hh6]
             ·rcases lt_or_ge (u-z/2) (-1) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h12,h13,h16,h24,h27,h6,h8,h9,hh0,hh11,hh13,hh2]
              ·rcases h29 with h29|h29
               ·linarith only[bad,h0,h1,h12,h15,h16,h27,h28,h29,h9,hh0,hh13,hh2,hh8]
               ·linarith only[bad,h0,h1,h12,h15,h16,h27,h28,h29,h6,hh0,hh13,hh2,hh8]
            ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h28,h6,h9,hh0,hh2,hh5]
           ·linarith only[bad,h1,h15,h16,h18,h27,h28,h3,h6,h9,hh0,hh2,hh8]
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h28,h30,hh10]
            ·rcases h24 with h24|h24
             ·rcases h29 with h29|h29
              ·linarith only[bad,h0,h1,h16,h21,h24,h27,h28,h29,h3,h9,hh10,hh2,hh8]
              ·rcases lt_or_ge k (1) with hh13|hh13
               ·linarith only[h16,h2,h24,h28,h29,h3,h9,hh13]
               ·linarith only[bad,h0,h1,h12,h14,h16,h21,h27,h29,h6,hh10,hh13,hh2,hh5,hh6]
             ·rcases lt_or_ge ((r-e)/2) (2) with hh12|hh12
              ·linarith only[h11,h12,h14,h24,h6,hh12,hh5]
              ·linarith only[bad,h0,h1,h11,h15,h16,h24,h27,h3,h9,hh10,hh12,hh2,hh6]
        ·linarith only[bad,h0,h1,h15,h16,h27,h3,h6,h8,h9,hh0,hh2,hh6]
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh0,hh2,hh6]
        ·rcases h29 with h29|h29
         ·linarith only[h29,hh6]
         ·rcases h28 with h28|h28|h28
          ·linarith only[bad,h0,h1,h11,h12,h13,h14,h16,h27,h28,h29,hh0,hh1,hh2,hh5,hh6]
          ·linarith only[h28,h29,h3]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·linarith only[h28,h30,hh9]
           ·rcases lt_or_ge k (1) with hh10|hh10
            ·linarith only[h11,h12,h14,h2,h29,h3,h9,hh1,hh10,hh5,hh6]
            ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h16,h21,h27,h29,h6,h9,hh10,hh11,hh2,hh9]
             ·linarith only[bad,h0,h1,h12,h16,h17,h21,h27,h29,h6,h9,hh11,hh2,hh9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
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
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h23: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r:=by clear * - wf;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ y:=by clear * - yn;omega
  have h29: 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1:=by clear * - ex ge eu ii vn;omega
  have h32: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0≤ -1-(307*k+78*r-255*e-143*w-60*g+770*i-292*b-450*v+40*(2*D)+2*(2*(a/2))+30*(16*(g/16))+4*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h32,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h16,h27,hh2]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
     ·linarith only[h11,h16,h20,h6,hh3]
     ·rcases lt_or_ge k (4) with hh4|hh4
      ·linarith only[bad,h0,h1,h15,h16,h21,h28,h3,h6,h9,hh1,hh2,hh4]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge w (8) with hh6|hh6
        ·linarith only[bad,h0,h1,h11,h15,h21,h28,h6,h9,hh1,hh2,hh3,hh4,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·rcases lt_or_ge r (9) with hh10|hh10
          ·linarith only[bad,h0,h1,h11,h15,h20,h21,h28,h3,h9,hh1,hh10,hh2,hh3]
          ·rcases lt_or_ge e (1) with hh11|hh11
           ·linarith only[bad,h0,h1,h15,h20,h21,h28,h3,h9,hh1,hh10,hh11,hh2]
           ·rcases lt_or_ge u (2) with hh12|hh12
            ·linarith only[bad,h0,h1,h12,h15,h17,h18,h28,h6,h9,hh1,hh12,hh2,hh4,hh6,hh8]
            ·rcases lt_or_ge (u/2) (1) with hh13|hh13
             ·linarith only[h14,hh12,hh13]
             ·rcases h23 with h23|h23
              ·linarith only[bad,h0,h1,h12,h13,h17,h18,h23,h28,h3,h6,h9,hh1,hh10,hh13,hh2,hh8]
              ·rcases h29 with h29|h29|h29|h29|h29
               ·linarith only[h29,hh11]
               ·linarith only[bad,h0,h1,h12,h13,h17,h18,h23,h28,h29,h6,h9,hh1,hh10,hh12,hh13,hh2,hh8]
               ·linarith only[h29,hh5]
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h28,h29,h6,h9,hh1,hh10,hh13,hh2,hh8]
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h23,h29,h3,h32,h6,h9,hh10,hh13,hh2,hh8]
         ·linarith only[bad,h0,h1,h15,h17,h20,h21,h27,h28,h3,h6,h9,hh1,hh8]
       ·linarith only[bad,h1,h11,h15,h20,h28,h3,h6,h9,hh1,hh2,hh3,hh4,hh5]
  ·linarith only[bad,h0,h1,h10,h15,h16,h21,h27,h28,h3,h32,h6,h8,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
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
  have h29: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h30: 0≤ y:=by clear * - yn;omega
  have h34: 0≤ g-9 ∨ 0≤ D-2:=by clear * - hf zz un np ge gd0;omega
  have h35: 0≤ g-9 ∨ 0≤ 3-n ∨ 0≤ D-6:=by clear * - hf zz un np ge gd0;omega
  have h36: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a:=by clear * - ii;omega
  have h37: 0≤ D-2*(D/2) ∧ 0≤ -(D-2*(D/2)):=by clear * - evD un;omega
  by_contra! bad64
  have bad: 0≤ -1-(307*k+78*r-255*e-143*w-60*g+770*i-292*b-450*v+40*(2*D)+2*(2*(a/2))+30*(16*(g/16))+4*y):=by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h36,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h16,h29,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases lt_or_ge (D/2) (2) with hh5|hh5
       ·linarith only[bad,h16,h20,h25,h3,h30,h37,h4,h6,h9,hh0,hh1,hh4,hh5]
       ·rcases h35 with h35|h35|h35
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h17,h35,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h17,h29,hh7,hh8]
          ·rcases lt_or_ge D (16) with hh10|hh10
           ·rcases lt_or_ge r (1) with hh14|hh14
            ·rcases lt_or_ge (g/8) (4) with hh15|hh15
             ·linarith only[bad,h0,h1,h11,h17,h25,h3,h30,h8,h9,hh0,hh14,hh15,hh2,hh8]
             ·linarith only[h17,h25,h3,h4,hh10,hh14,hh15]
            ·rcases lt_or_ge i (1) with hh15|hh15
             ·linarith only[h2,h20,h3,h9,hh14,hh15,hh4]
             ·rcases lt_or_ge k (0) with hh16|hh16
              ·linarith only[h2,h20,h3,h4,h9,hh14,hh16]
              ·rcases lt_or_ge ((r-e)/2) (1) with hh19|hh19
               ·rcases lt_or_ge g (28) with hh20|hh20
                ·linarith only[bad,h1,h11,h20,h25,h30,h4,h6,hh0,hh15,hh16,hh19,hh20,hh8]
                ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                 ·linarith only[h17,hh20,hh21]
                 ·rcases lt_or_ge (D/2) (8) with hh22|hh22
                  ·linarith only[h11,h17,h25,h3,h37,h4,h6,hh19,hh21,hh22]
                  ·linarith only[h37,hh10,hh22]
               ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh19,hh4,hh8]
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·linarith only[bad,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh10,hh11,hh2,hh4,hh8]
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·linarith only[h17,h29,hh11,hh12]
             ·rcases lt_or_ge e (1) with hh13|hh13
              ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh0,hh12,hh13]
              ·rcases lt_or_ge i (1) with hh14|hh14
               ·linarith only[h11,h2,h20,h3,h9,hh13,hh14,hh2,hh4]
               ·rcases lt_or_ge k (0) with hh15|hh15
                ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh12,hh15,hh2]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh16|hh16
                 ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh0,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh12,hh16,hh4]
        ·linarith only[bad,h10,h16,h20,h24,h3,h30,h35,h37,h4,h6,h9,hh0,hh1,hh4,hh5]
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·linarith only[bad,h11,h2,h20,h3,h30,h35,h9,hh0,hh1,hh2,hh4,hh8,hh9]
          ·linarith only[bad,h1,h11,h20,h3,h30,h35,h6,h9,hh0,hh1,hh2,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h17,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h17,h29,hh10,hh9]
           ·rcases lt_or_ge D (16) with hh12|hh12
            ·rcases lt_or_ge r (1) with hh16|hh16
             ·rcases lt_or_ge (g/8) (4) with hh17|hh17
              ·linarith only[bad,h0,h1,h11,h17,h25,h3,h30,h8,h9,hh0,hh10,hh16,hh17,hh2]
              ·linarith only[h17,h25,h3,h4,hh12,hh16,hh17]
             ·rcases lt_or_ge i (1) with hh17|hh17
              ·linarith only[h2,h20,h3,h9,hh16,hh17,hh4]
              ·rcases lt_or_ge k (0) with hh18|hh18
               ·linarith only[h2,h20,h3,h4,h9,hh16,hh18]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                ·rcases lt_or_ge g (28) with hh22|hh22
                 ·linarith only[bad,h1,h11,h20,h25,h30,h4,h6,hh0,hh10,hh17,hh18,hh21,hh22]
                 ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                  ·linarith only[h17,hh22,hh23]
                  ·rcases lt_or_ge (D/2) (8) with hh24|hh24
                   ·linarith only[h11,h17,h25,h3,h37,h4,h6,hh21,hh23,hh24]
                   ·linarith only[h37,hh12,hh24]
                ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh10,hh21,hh4]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·linarith only[bad,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh10,hh12,hh13,hh2,hh4]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·linarith only[h17,h29,hh13,hh14]
              ·rcases lt_or_ge e (1) with hh15|hh15
               ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh0,hh14,hh15]
               ·rcases lt_or_ge i (1) with hh16|hh16
                ·linarith only[h11,h2,h20,h3,h9,hh15,hh16,hh2,hh4]
                ·rcases lt_or_ge k (0) with hh17|hh17
                 ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh14,hh17,hh2]
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
                  ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh0,hh14,hh16,hh17,hh18]
                  ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh14,hh18,hh4]
      ·rcases lt_or_ge r (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh1,hh2,hh4,hh5]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases lt_or_ge (D/2) (2) with hh7|hh7
         ·rcases h34 with h34|h34
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·linarith only[h17,h34,hh11]
           ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
            ·linarith only[bad,h1,h11,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh11,hh12,hh7]
            ·linarith only[bad,h0,h1,h11,h17,h20,h25,h29,h3,h30,h6,h9,hh0,hh11,hh12]
          ·rcases h35 with h35|h35|h35
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·linarith only[h17,h35,hh12]
            ·rcases lt_or_ge ((r-e)/2) (6) with hh13|hh13
             ·linarith only[bad,h1,h11,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh12,hh13,hh7]
             ·linarith only[bad,h0,h1,h11,h20,h25,h29,h3,h30,h34,h6,h9,hh0,hh13]
           ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
            ·linarith only[h10,h11,h16,h20,h24,h35,h6,hh12,hh4]
            ·rcases lt_or_ge k (3) with hh13|hh13
             ·linarith only[bad,h1,h10,h11,h20,h24,h3,h30,h34,h35,h6,h9,hh0,hh1,hh12,hh13]
             ·linarith only[bad,h0,h1,h10,h20,h24,h3,h30,h34,h35,h6,h9,hh0,hh1,hh13]
           ·linarith only[h35,hh6]
         ·linarith only[h37,hh6,hh7]
        ·rcases h35 with h35|h35|h35
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h17,h35,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h17,h29,hh8,hh9]
           ·rcases lt_or_ge (D/2) (8) with hh10|hh10
            ·rcases lt_or_ge g (18) with hh11|hh11
             ·linarith only[bad,h0,h1,h20,h25,h30,h6,h9,hh0,hh11,hh4,hh5,hh9]
             ·rcases lt_or_ge (g/8) (3) with hh12|hh12
              ·linarith only[h17,hh11,hh12]
              ·rcases h23 with h23|h23
               ·rcases lt_or_ge (D/2) (6) with hh14|hh14
                ·rcases lt_or_ge i (1) with hh15|hh15
                 ·rcases lt_or_ge ((r-e)/2) (2) with hh16|hh16
                  ·linarith only[h11,h17,h25,h37,h6,hh12,hh14,hh15,hh16]
                  ·rcases lt_or_ge D (10) with hh17|hh17
                   ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh12,hh17,hh9]
                   ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                    ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh16,hh17,hh18,hh9]
                    ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh14,hh18]
                 ·linarith only[bad,h1,h20,h25,h3,h30,h37,h6,h9,hh0,hh14,hh15,hh4,hh9]
                ·rcases lt_or_ge g (25) with hh15|hh15
                 ·linarith only[bad,h0,h1,h20,h23,h30,h37,h6,h9,hh0,hh14,hh15,hh4,hh9]
                 ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                  ·linarith only[h17,hh15,hh16]
                  ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                   ·linarith only[h17,h29,hh16,hh17]
                   ·linarith only[bad,h0,h1,h20,h25,h3,h30,h37,h6,h9,hh0,hh10,hh17,hh4]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
                ·linarith only[h11,h23,h6,hh14]
                ·rcases lt_or_ge r (3) with hh15|hh15
                 ·linarith only[bad,h0,h1,h11,h19,h20,h25,h30,h37,hh0,hh10,hh14,hh15,hh4,hh9]
                 ·rcases lt_or_ge D (11) with hh16|hh16
                  ·rcases lt_or_ge w (3) with hh17|hh17
                   ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh12,hh16,hh17,hh9]
                   ·rcases lt_or_ge ((r-e)/2) (2) with hh18|hh18
                    ·linarith only[h11,h20,h6,hh17,hh18,hh4]
                    ·rcases lt_or_ge D (10) with hh19|hh19
                     ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh12,hh19,hh9]
                     ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                      ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh18,hh19,hh20,hh9]
                      ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h6,h9,hh0,hh16,hh20]
                  ·rcases lt_or_ge (D/2) (6) with hh17|hh17
                   ·linarith only[h37,hh16,hh17]
                   ·rcases lt_or_ge g (25) with hh18|hh18
                    ·linarith only[bad,h0,h1,h3,h30,h37,h6,h9,hh0,hh15,hh17,hh18,hh4,hh9]
                    ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                     ·linarith only[h17,hh18,hh19]
                     ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                      ·linarith only[h17,h29,hh19,hh20]
                      ·linarith only[bad,h0,h1,h25,h3,h30,h37,h6,h9,hh0,hh10,hh15,hh20,hh4]
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·linarith only[bad,h0,h1,h17,h20,h30,h37,h6,h9,hh0,hh10,hh11,hh4,hh5,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh12|hh12
              ·linarith only[h17,h29,hh11,hh12]
              ·rcases lt_or_ge (g/8) (6) with hh13|hh13
               ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh12,hh13,hh4,hh5]
               ·rcases lt_or_ge (g/16) (3) with hh14|hh14
                ·linarith only[h17,h29,hh13,hh14]
                ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh0,hh14,hh4,hh5]
         ·linarith only[bad,h0,h1,h10,h16,h20,h24,h3,h30,h35,h6,h9,hh0,hh1,hh6]
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge g (9) with hh9|hh9
           ·linarith only[bad,h0,h1,h20,h23,h30,h35,h6,h9,hh0,hh1,hh4,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[h17,hh10,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h17,h29,hh10,hh11]
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge g (29) with hh17|hh17
               ·rcases lt_or_ge D (8) with hh18|hh18
                ·linarith only[bad,h0,h1,h20,h25,h3,h30,h6,h9,hh0,hh11,hh18,hh4]
                ·rcases lt_or_ge g (19) with hh19|hh19
                 ·linarith only[bad,h0,h1,h20,h23,h30,h6,h9,hh0,hh11,hh18,hh19,hh4]
                 ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                  ·linarith only[h17,hh19,hh20]
                  ·rcases lt_or_ge D (12) with hh22|hh22
                   ·rcases lt_or_ge (D/2) (6) with hh23|hh23
                    ·rcases lt_or_ge ((r-e)/2) (2) with hh24|hh24
                     ·linarith only[h11,h17,h25,h37,h6,hh15,hh20,hh23,hh24]
                     ·rcases lt_or_ge D (10) with hh25|hh25
                      ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh11,hh20,hh25]
                      ·rcases lt_or_ge (g/8) (4) with hh26|hh26
                       ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh11,hh24,hh25,hh26]
                       ·linarith only[h17,hh17,hh26]
                    ·linarith only[h37,hh22,hh23]
                   ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                    ·linarith only[bad,h0,h1,h17,h20,h23,h30,h6,h9,hh0,hh11,hh22,hh23,hh4]
                    ·linarith only[h17,hh17,hh23]
               ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                ·linarith only[h17,hh17,hh18]
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·linarith only[h17,h29,hh18,hh19]
                 ·rcases lt_or_ge w (2) with hh20|hh20
                  ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h6,hh0,hh19,hh20,hh4]
                  ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                   ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh19,hh20,hh21,hh4]
                   ·rcases lt_or_ge (g/16) (3) with hh22|hh22
                    ·linarith only[h17,h29,hh21,hh22]
                    ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh0,hh20,hh22,hh4]
              ·rcases lt_or_ge r (6) with hh16|hh16
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·linarith only[bad,h1,h17,h20,h23,h25,h30,h6,h9,hh0,hh11,hh15,hh17,hh4]
                ·rcases lt_or_ge (D/2) (7) with hh18|hh18
                 ·linarith only[h17,h25,h3,h37,h4,hh16,hh17,hh18]
                 ·rcases lt_or_ge (g/8) (5) with hh19|hh19
                  ·linarith only[bad,h1,h17,h20,h23,h29,h30,h37,h6,h9,hh0,hh15,hh18,hh19,hh4]
                  ·linarith only[bad,h1,h17,h20,h23,h25,h29,h30,h6,h9,hh0,hh15,hh19,hh4]
               ·linarith only[bad,h1,h20,h25,h29,h3,h30,h6,h9,hh0,hh11,hh15,hh16]
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·linarith only[h11,h23,h6,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h17,h3,h30,h35,h6,h9,hh0,hh1,hh10,hh4,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h17,h29,hh10,hh11]
             ·rcases lt_or_ge r (3) with hh12|hh12
              ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh11,hh12,hh4,hh9]
              ·rcases lt_or_ge i (1) with hh13|hh13
               ·rcases lt_or_ge r (9) with hh14|hh14
                ·rcases lt_or_ge w (6) with hh15|hh15
                 ·rcases lt_or_ge r (8) with hh16|hh16
                  ·rcases lt_or_ge w (5) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (3) with hh18|hh18
                    ·rcases lt_or_ge w (4) with hh19|hh19
                     ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                      ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh0,hh11,hh12,hh20,hh4]
                      ·rcases lt_or_ge k (2) with hh23|hh23
                       ·rcases lt_or_ge D (11) with hh24|hh24
                        ·linarith only[h17,h2,h20,h25,h3,h9,hh13,hh20,hh23,hh24]
                        ·rcases lt_or_ge (D/2) (6) with hh25|hh25
                         ·linarith only[h37,hh24,hh25]
                         ·rcases lt_or_ge g (25) with hh26|hh26
                          ·linarith only[bad,h0,h1,h3,h30,h37,h6,h9,hh0,hh11,hh12,hh25,hh26,hh4]
                          ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                           ·linarith only[h17,hh26,hh27]
                           ·rcases lt_or_ge (g/16) (2) with hh28|hh28
                            ·linarith only[h17,h29,hh27,hh28]
                            ·rcases lt_or_ge (g/8) (6) with hh29|hh29
                             ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh0,hh12,hh28,hh29,hh4]
                             ·rcases lt_or_ge (g/16) (3) with hh30|hh30
                              ·linarith only[h17,h29,hh29,hh30]
                              ·linarith only[bad,h0,h1,h25,h29,h3,h30,h6,h9,hh0,hh12,hh30,hh4]
                       ·rcases lt_or_ge v (1) with hh25|hh25
                        ·rcases lt_or_ge (D/2) (7) with hh26|hh26
                         ·linarith only[bad,h0,h1,h20,h25,h30,h37,h6,hh0,hh11,hh19,hh23,hh25,hh26]
                         ·linarith only[bad,h0,h1,h20,h25,h29,h30,h37,h6,hh0,hh19,hh23,hh25,hh26]
                        ·rcases lt_or_ge k (3) with hh26|hh26
                         ·linarith only[h2,h20,h9,hh12,hh13,hh25,hh26]
                         ·rcases lt_or_ge (D/2) (7) with hh27|hh27
                          ·linarith only[bad,h0,h1,h20,h25,h30,h37,h6,h9,hh0,hh11,hh25,hh26,hh27]
                          ·linarith only[bad,h0,h1,h20,h25,h29,h30,h37,h4,h6,h9,hh0,hh26,hh27]
                     ·linarith only[h11,h2,h20,h3,h6,h9,hh13,hh18,hh19]
                    ·rcases lt_or_ge v (1) with hh19|hh19
                     ·linarith only[bad,h0,h1,h11,h20,h25,h29,h30,h9,hh0,hh11,hh17,hh18,hh19]
                     ·linarith only[bad,h0,h1,h11,h20,h25,h29,h30,h6,h9,hh0,hh11,hh18,hh19]
                   ·linarith only[h2,h20,h3,h9,hh13,hh16,hh17]
                  ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh0,hh11,hh15,hh16]
                 ·linarith only[h2,h20,h3,h9,hh13,hh14,hh15]
                ·linarith only[bad,h0,h1,h20,h25,h29,h3,h30,h6,h9,hh0,hh11,hh14]
               ·rcases lt_or_ge r (6) with hh14|hh14
                ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                 ·linarith only[bad,h1,h17,h20,h25,h30,h4,h6,h9,hh0,hh11,hh13,hh16,hh4]
                 ·rcases lt_or_ge (D/2) (7) with hh17|hh17
                  ·linarith only[h17,h25,h3,h37,h4,hh14,hh16,hh17]
                  ·rcases lt_or_ge (g/8) (5) with hh18|hh18
                   ·linarith only[bad,h1,h17,h20,h29,h30,h37,h4,h6,h9,hh0,hh13,hh17,hh18,hh4]
                   ·linarith only[bad,h1,h17,h20,h25,h29,h30,h4,h6,h9,hh0,hh13,hh18,hh4]
                ·linarith only[bad,h1,h20,h25,h29,h3,h30,h6,h9,hh0,hh11,hh13,hh14]
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases lt_or_ge (D/2) (2) with hh5|hh5
       ·linarith only[bad,h16,h20,h25,h3,h30,h37,h4,h6,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge n (4) with hh6|hh6
        ·linarith only[bad,h16,h20,h24,h3,h30,h37,h4,h6,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases h35 with h35|h35|h35
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h17,h35,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h17,h29,hh8,hh9]
           ·rcases lt_or_ge D (16) with hh11|hh11
            ·rcases lt_or_ge r (1) with hh15|hh15
             ·rcases lt_or_ge (g/8) (4) with hh16|hh16
              ·linarith only[bad,h0,h1,h11,h17,h25,h3,h30,h8,h9,hh0,hh15,hh16,hh2,hh9]
              ·linarith only[h17,h25,h3,h4,hh11,hh15,hh16]
             ·rcases lt_or_ge i (1) with hh16|hh16
              ·linarith only[h2,h20,h3,h9,hh15,hh16,hh4]
              ·rcases lt_or_ge k (0) with hh17|hh17
               ·linarith only[h2,h20,h3,h4,h9,hh15,hh17]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh20|hh20
                ·rcases lt_or_ge g (28) with hh21|hh21
                 ·linarith only[bad,h1,h11,h20,h25,h30,h4,h6,hh0,hh16,hh17,hh20,hh21,hh9]
                 ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                  ·linarith only[h17,hh21,hh22]
                  ·rcases lt_or_ge (D/2) (8) with hh23|hh23
                   ·linarith only[h11,h17,h25,h3,h37,h4,h6,hh20,hh22,hh23]
                   ·linarith only[h37,hh11,hh23]
                ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh20,hh4,hh9]
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·linarith only[bad,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh11,hh12,hh2,hh4,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·linarith only[h17,h29,hh12,hh13]
              ·rcases lt_or_ge e (1) with hh14|hh14
               ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh0,hh13,hh14]
               ·rcases lt_or_ge i (1) with hh15|hh15
                ·linarith only[h11,h2,h20,h3,h9,hh14,hh15,hh2,hh4]
                ·rcases lt_or_ge k (0) with hh16|hh16
                 ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh13,hh16,hh2]
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh17|hh17
                  ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh0,hh13,hh15,hh16,hh17]
                  ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh13,hh17,hh4]
         ·linarith only[h35,hh6]
         ·rcases lt_or_ge g (9) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[bad,h11,h2,h20,h3,h30,h35,h9,hh0,hh1,hh2,hh4,hh8,hh9]
           ·linarith only[bad,h1,h11,h20,h3,h30,h35,h6,h9,hh0,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[h17,hh8,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·linarith only[h17,h29,hh10,hh9]
            ·rcases lt_or_ge D (16) with hh12|hh12
             ·rcases lt_or_ge r (1) with hh16|hh16
              ·rcases lt_or_ge (g/8) (4) with hh17|hh17
               ·linarith only[bad,h0,h1,h11,h17,h25,h3,h30,h8,h9,hh0,hh10,hh16,hh17,hh2]
               ·linarith only[h17,h25,h3,h4,hh12,hh16,hh17]
              ·rcases lt_or_ge i (1) with hh17|hh17
               ·linarith only[h2,h20,h3,h9,hh16,hh17,hh4]
               ·rcases lt_or_ge k (0) with hh18|hh18
                ·linarith only[h2,h20,h3,h4,h9,hh16,hh18]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                 ·rcases lt_or_ge g (28) with hh22|hh22
                  ·linarith only[bad,h1,h11,h20,h25,h30,h4,h6,hh0,hh10,hh17,hh18,hh21,hh22]
                  ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                   ·linarith only[h17,hh22,hh23]
                   ·rcases lt_or_ge (D/2) (8) with hh24|hh24
                    ·linarith only[h11,h17,h25,h3,h37,h4,h6,hh21,hh23,hh24]
                    ·linarith only[h37,hh12,hh24]
                 ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh10,hh21,hh4]
             ·rcases lt_or_ge (g/8) (4) with hh13|hh13
              ·linarith only[bad,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh10,hh12,hh13,hh2,hh4]
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·linarith only[h17,h29,hh13,hh14]
               ·rcases lt_or_ge e (1) with hh15|hh15
                ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh0,hh14,hh15]
                ·rcases lt_or_ge i (1) with hh16|hh16
                 ·linarith only[h11,h2,h20,h3,h9,hh15,hh16,hh2,hh4]
                 ·rcases lt_or_ge k (0) with hh17|hh17
                  ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh14,hh17,hh2]
                  ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
                   ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh0,hh14,hh16,hh17,hh18]
                   ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh0,hh14,hh18,hh4]
      ·rcases lt_or_ge r (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh1,hh2,hh4,hh5]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases lt_or_ge (D/2) (2) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (2) with hh8|hh8
          ·linarith only[bad,h1,h11,h16,h20,h25,h30,h37,h4,h6,hh0,hh1,hh4,hh7,hh8]
          ·rcases lt_or_ge r (5) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h20,h25,h3,h30,h37,h9,hh0,hh1,hh7,hh8,hh9]
           ·rcases h34 with h34|h34
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h17,h34,hh11]
             ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
              ·linarith only[bad,h1,h11,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh11,hh12,hh7]
              ·linarith only[bad,h0,h1,h11,h17,h20,h25,h29,h3,h30,h6,h9,hh0,hh11,hh12]
            ·rcases lt_or_ge w (4) with hh12|hh12
             ·rcases lt_or_ge v (1) with hh13|hh13
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,h0,h1,h17,h20,h30,h34,h6,hh0,hh1,hh12,hh13,hh14,hh9]
               ·linarith only[bad,h0,h1,h17,h20,h25,h29,h30,h37,h6,hh0,hh12,hh13,hh14,hh7]
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,h0,h1,h17,h20,h30,h34,h6,h9,hh0,hh1,hh13,hh14,hh9]
               ·linarith only[bad,h0,h1,h17,h20,h25,h29,h30,h37,h4,h6,hh0,hh12,hh14,hh7]
             ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,h1,h11,h17,h20,h3,h30,h34,h6,h9,hh0,hh1,hh12,hh13,hh14]
               ·linarith only[h11,h17,h25,h3,h37,h4,h6,hh13,hh14,hh7]
              ·rcases lt_or_ge g (9) with hh14|hh14
               ·linarith only[bad,h0,h1,h11,h20,h3,h30,h34,h6,h9,hh0,hh1,hh13,hh14]
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[h17,hh14,hh15]
                ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
                 ·linarith only[bad,h1,h11,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh15,hh16,hh7]
                 ·linarith only[bad,h0,h1,h11,h20,h25,h29,h3,h30,h34,h6,h9,hh0,hh16]
         ·linarith only[h37,hh6,hh7]
        ·rcases lt_or_ge n (4) with hh7|hh7
         ·rcases lt_or_ge k (2) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
           ·linarith only[bad,h1,h11,h16,h20,h24,h30,h4,h6,hh0,hh1,hh4,hh6,hh7,hh9]
           ·linarith only[bad,h1,h11,h20,h24,h3,h30,h6,h9,hh0,hh1,hh6,hh7,hh8,hh9]
          ·linarith only[bad,h0,h1,h16,h20,h24,h30,h6,h9,hh0,hh1,hh6,hh7,hh8]
         ·rcases h35 with h35|h35|h35
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[h17,h35,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·linarith only[h17,h29,hh10,hh9]
            ·rcases lt_or_ge (D/2) (8) with hh11|hh11
             ·rcases lt_or_ge g (18) with hh12|hh12
              ·linarith only[bad,h0,h1,h20,h25,h30,h6,h9,hh0,hh10,hh12,hh4,hh5]
              ·rcases lt_or_ge (g/8) (3) with hh13|hh13
               ·linarith only[h17,hh12,hh13]
               ·rcases h23 with h23|h23
                ·rcases lt_or_ge (D/2) (6) with hh16|hh16
                 ·rcases lt_or_ge i (1) with hh17|hh17
                  ·rcases lt_or_ge ((r-e)/2) (2) with hh18|hh18
                   ·linarith only[h11,h17,h25,h37,h6,hh13,hh16,hh17,hh18]
                   ·rcases lt_or_ge D (10) with hh19|hh19
                    ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh10,hh13,hh19]
                    ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                     ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh10,hh18,hh19,hh20]
                     ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h37,h6,h9,hh0,hh16,hh20]
                  ·linarith only[bad,h1,h20,h25,h3,h30,h37,h6,h9,hh0,hh10,hh16,hh17,hh4]
                 ·rcases lt_or_ge g (25) with hh17|hh17
                  ·linarith only[bad,h0,h1,h20,h23,h30,h37,h6,h9,hh0,hh10,hh16,hh17,hh4]
                  ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                   ·linarith only[h17,hh17,hh18]
                   ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                    ·linarith only[h17,h29,hh18,hh19]
                    ·linarith only[bad,h0,h1,h20,h25,h3,h30,h37,h6,h9,hh0,hh11,hh19,hh4]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                 ·linarith only[h11,h23,h6,hh15]
                 ·rcases lt_or_ge r (3) with hh16|hh16
                  ·linarith only[bad,h0,h1,h11,h19,h20,h25,h30,h37,hh0,hh10,hh11,hh15,hh16,hh4]
                  ·rcases lt_or_ge D (11) with hh17|hh17
                   ·rcases lt_or_ge w (3) with hh18|hh18
                    ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh10,hh13,hh17,hh18]
                    ·rcases lt_or_ge ((r-e)/2) (2) with hh19|hh19
                     ·linarith only[h11,h20,h6,hh18,hh19,hh4]
                     ·rcases lt_or_ge D (10) with hh20|hh20
                      ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh10,hh13,hh20]
                      ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                       ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh10,hh19,hh20,hh21]
                       ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h6,h9,hh0,hh17,hh21]
                   ·rcases lt_or_ge (D/2) (6) with hh18|hh18
                    ·linarith only[h37,hh17,hh18]
                    ·rcases lt_or_ge g (25) with hh19|hh19
                     ·linarith only[bad,h0,h1,h3,h30,h37,h6,h9,hh0,hh10,hh16,hh18,hh19,hh4]
                     ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                      ·linarith only[h17,hh19,hh20]
                      ·rcases lt_or_ge (g/16) (2) with hh21|hh21
                       ·linarith only[h17,h29,hh20,hh21]
                       ·linarith only[bad,h0,h1,h25,h3,h30,h37,h6,h9,hh0,hh11,hh16,hh21,hh4]
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·linarith only[bad,h0,h1,h17,h20,h30,h37,h6,h9,hh0,hh10,hh11,hh12,hh4,hh5]
              ·rcases lt_or_ge (g/16) (2) with hh13|hh13
               ·linarith only[h17,h29,hh12,hh13]
               ·rcases lt_or_ge (g/8) (6) with hh14|hh14
                ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh13,hh14,hh4,hh5]
                ·rcases h23 with h23|h23
                 ·rcases lt_or_ge r (3) with hh16|hh16
                  ·linarith only[bad,h0,h1,h17,h20,h23,h25,h29,h30,h6,hh0,hh14,hh16,hh4]
                  ·rcases lt_or_ge (g/16) (3) with hh18|hh18
                   ·linarith only[h17,h29,hh14,hh18]
                   ·linarith only[bad,h0,h1,h25,h29,h3,h30,h6,h9,hh0,hh16,hh18,hh4]
                 ·rcases lt_or_ge (g/16) (3) with hh16|hh16
                  ·linarith only[h17,h29,hh14,hh16]
                  ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h6,h9,hh0,hh16,hh4]
          ·linarith only[h35,hh7]
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·linarith only[bad,h0,h1,h20,h23,h30,h35,h6,h9,hh0,hh1,hh10,hh4]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h17,hh10,hh11]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·linarith only[h17,h29,hh11,hh12]
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·rcases lt_or_ge g (29) with hh17|hh17
                ·rcases lt_or_ge D (8) with hh18|hh18
                 ·linarith only[bad,h0,h1,h20,h25,h3,h30,h6,h9,hh0,hh12,hh18,hh4]
                 ·rcases lt_or_ge g (19) with hh19|hh19
                  ·linarith only[bad,h0,h1,h20,h23,h30,h6,h9,hh0,hh12,hh18,hh19,hh4]
                  ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                   ·linarith only[h17,hh19,hh20]
                   ·rcases lt_or_ge D (12) with hh23|hh23
                    ·rcases lt_or_ge (D/2) (6) with hh24|hh24
                     ·rcases lt_or_ge ((r-e)/2) (2) with hh25|hh25
                      ·linarith only[h11,h17,h25,h37,h6,hh15,hh20,hh24,hh25]
                      ·rcases lt_or_ge D (10) with hh26|hh26
                       ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh0,hh12,hh20,hh26]
                       ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                        ·linarith only[bad,h0,h1,h11,h17,h20,h3,h30,h6,h9,hh0,hh12,hh25,hh26,hh27]
                        ·linarith only[h17,hh17,hh27]
                     ·linarith only[h37,hh23,hh24]
                    ·rcases lt_or_ge (g/8) (4) with hh24|hh24
                     ·linarith only[bad,h0,h1,h17,h20,h23,h30,h6,h9,hh0,hh12,hh23,hh24,hh4]
                     ·linarith only[h17,hh17,hh24]
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·linarith only[h17,hh17,hh18]
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·linarith only[h17,h29,hh18,hh19]
                  ·rcases lt_or_ge w (2) with hh20|hh20
                   ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h6,hh0,hh19,hh20,hh4]
                   ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                    ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh0,hh19,hh20,hh21,hh4]
                    ·rcases lt_or_ge (g/16) (3) with hh22|hh22
                     ·linarith only[h17,h29,hh21,hh22]
                     ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh0,hh20,hh22,hh4]
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·linarith only[bad,h1,h17,h20,h23,h25,h30,h6,h9,hh0,hh12,hh15,hh17,hh4]
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·linarith only[h17,h29,hh17,hh19]
                 ·linarith only[bad,h1,h20,h23,h25,h29,h30,h6,h9,hh0,hh15,hh19,hh4]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·linarith only[h11,h23,h6,hh10]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,h0,h1,h11,h17,h3,h30,h35,h6,h9,hh0,hh1,hh10,hh11,hh4]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·linarith only[h17,h29,hh11,hh12]
              ·rcases lt_or_ge r (3) with hh13|hh13
               ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh10,hh12,hh13,hh4]
               ·rcases lt_or_ge i (1) with hh14|hh14
                ·rcases lt_or_ge r (9) with hh15|hh15
                 ·rcases lt_or_ge w (6) with hh16|hh16
                  ·rcases lt_or_ge r (8) with hh17|hh17
                   ·rcases lt_or_ge w (5) with hh18|hh18
                    ·rcases lt_or_ge ((r-e)/2) (3) with hh19|hh19
                     ·rcases lt_or_ge w (4) with hh20|hh20
                      ·rcases lt_or_ge k (2) with hh21|hh21
                       ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                        ·rcases lt_or_ge (D/2) (6) with hh24|hh24
                         ·rcases lt_or_ge (g/8) (3) with hh25|hh25
                          ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh0,hh12,hh13,hh25,hh4]
                          ·linarith only[h17,h2,h20,h25,h3,h37,h9,hh14,hh21,hh24,hh25]
                         ·linarith only[bad,h0,h1,h17,h3,h30,h37,h6,h9,hh0,hh12,hh13,hh23,hh24,hh4]
                        ·rcases lt_or_ge (g/16) (2) with hh24|hh24
                         ·linarith only[h17,h29,hh23,hh24]
                         ·rcases lt_or_ge (g/8) (6) with hh25|hh25
                          ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh0,hh13,hh24,hh25,hh4]
                          ·rcases lt_or_ge (g/16) (3) with hh26|hh26
                           ·linarith only[h17,h29,hh25,hh26]
                           ·linarith only[bad,h0,h1,h25,h29,h3,h30,h6,h9,hh0,hh13,hh26,hh4]
                       ·rcases lt_or_ge v (1) with hh24|hh24
                        ·rcases lt_or_ge (D/2) (7) with hh25|hh25
                         ·linarith only[bad,h0,h1,h20,h25,h30,h37,h6,hh0,hh12,hh20,hh21,hh24,hh25]
                         ·linarith only[bad,h0,h1,h20,h25,h29,h30,h37,h6,hh0,hh20,hh21,hh24,hh25]
                        ·rcases lt_or_ge k (3) with hh25|hh25
                         ·linarith only[h2,h20,h9,hh13,hh14,hh24,hh25]
                         ·rcases lt_or_ge (D/2) (7) with hh26|hh26
                          ·linarith only[bad,h0,h1,h20,h25,h30,h37,h6,h9,hh0,hh12,hh24,hh25,hh26]
                          ·linarith only[bad,h0,h1,h20,h25,h29,h30,h37,h4,h6,h9,hh0,hh25,hh26]
                      ·linarith only[h11,h2,h20,h3,h6,h9,hh14,hh19,hh20]
                     ·rcases lt_or_ge v (1) with hh20|hh20
                      ·linarith only[bad,h0,h1,h11,h20,h25,h29,h30,h9,hh0,hh12,hh18,hh19,hh20]
                      ·linarith only[bad,h0,h1,h11,h20,h25,h29,h30,h6,h9,hh0,hh12,hh19,hh20]
                    ·linarith only[h2,h20,h3,h9,hh14,hh17,hh18]
                   ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh0,hh12,hh16,hh17]
                  ·linarith only[h2,h20,h3,h9,hh14,hh15,hh16]
                 ·linarith only[bad,h0,h1,h20,h25,h29,h3,h30,h6,h9,hh0,hh12,hh15]
                ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                 ·linarith only[bad,h1,h17,h20,h25,h30,h4,h6,h9,hh0,hh12,hh14,hh17,hh4]
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·linarith only[h17,h29,hh17,hh19]
                  ·linarith only[bad,h1,h20,h25,h29,h30,h4,h6,h9,hh0,hh14,hh19,hh4]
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
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1:=by clear * - ex ge eu ii vn;omega
  have h29: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h30: 0≤ g-9 ∨ 0≤ u-4*(u/4)-1 ∨ 0≤ D-2:=by clear * - rise zz ge gd0;omega
  have h31: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0≤ -1-(307*k+78*r-255*e-143*w-60*g+770*i-292*b-450*v+40*(2*D)+2*(2*(a/2))+30*(16*(g/16))+4*y):=by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h31,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h16,h26,hh1]
   ·rcases lt_or_ge k (6) with hh2|hh2
    ·rcases lt_or_ge u (6) with hh3|hh3
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h15,h16,h20,h27,h3,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge r (6) with hh5|hh5
       ·linarith only[bad,h10,h12,h15,h16,h18,h20,h27,h3,h4,h6,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[h11,h6,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·rcases lt_or_ge w (12) with hh8|hh8
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·rcases lt_or_ge r (8) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·linarith only[h10,h12,h14,h16,h18,h2,h20,h3,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge k (4) with hh12|hh12
              ·linarith only[bad,h10,h15,h16,h20,h27,h3,h4,h6,h9,hh0,hh1,hh10,hh12]
              ·linarith only[bad,h1,h10,h12,h14,h15,h18,h20,h27,h4,h6,hh0,hh1,hh10,hh11,hh12,hh9]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
             ·linarith only[h11,h6,hh10,hh12]
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases h28 with h28|h28|h28|h28|h28
               ·linarith only[h28,hh4]
               ·rcases lt_or_ge k (4) with hh15|hh15
                ·linarith only[bad,h0,h1,h10,h15,h16,h20,h27,h3,h6,h9,hh0,hh1,hh15]
                ·linarith only[bad,h0,h1,h11,h15,h17,h20,h27,h28,h6,h9,hh0,hh1,hh12,hh15,hh7]
               ·linarith only[h28,hh13]
               ·linarith only[bad,h0,h1,h10,h15,h16,h20,h27,h28,h6,h9,hh0,hh1,hh2]
               ·rcases lt_or_ge a (3) with hh15|hh15
                ·rcases lt_or_ge u (3) with hh16|hh16
                 ·rcases lt_or_ge w (9) with hh17|hh17
                  ·rcases lt_or_ge w (7) with hh18|hh18
                   ·linarith only[bad,h0,h1,h10,h15,h16,h20,h28,h3,h6,h9,hh0,hh1,hh18]
                   ·rcases lt_or_ge k (4) with hh19|hh19
                    ·linarith only[h2,h3,h9,hh13,hh18,hh19]
                    ·rcases lt_or_ge u (2) with hh20|hh20
                     ·linarith only[bad,h0,h1,h10,h12,h15,h17,h18,h20,h28,h6,h9,hh0,hh1,hh19,hh20,hh7]
                     ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h28,h6,h9,hh0,hh1,hh12,hh17,hh20,hh7]
                  ·linarith only[h12,h17,h18,h2,h20,h3,h9,hh13,hh15,hh16,hh17,hh7]
                 ·linarith only[h11,h12,h17,h18,h20,hh12,hh15,hh16,hh2,hh4,hh7]
                ·linarith only[bad,h0,h1,h11,h15,h20,h28,h3,h31,h6,h9,hh1,hh12,hh15,hh2]
              ·linarith only[bad,h1,h10,h11,h15,h17,h20,h27,h3,h6,h9,hh0,hh1,hh12,hh13,hh7]
           ·rcases h28 with h28|h28|h28|h28|h28
            ·linarith only[h28,hh4]
            ·linarith only[h11,h12,h14,h17,h18,h20,h28,hh2,hh4,hh6,hh7,hh9]
            ·linarith only[bad,h1,h11,h12,h13,h17,h18,h20,h27,h28,h3,h31,h6,h9,hh1,hh6,hh7,hh8,hh9]
            ·linarith only[bad,h10,h12,h13,h16,h18,h2,h20,h27,h28,h4,h6,h9,hh0,hh1,hh2,hh9]
            ·rcases lt_or_ge (u/4) (1) with hh11|hh11
             ·linarith only[h14,h29,hh11,hh9]
             ·rcases h30 with h30|h30|h30
              ·linarith only[h17,h30,hh7]
              ·linarith only[h11,h12,h18,h30,hh11,hh2,hh4,hh6,hh8]
              ·linarith only[bad,h0,h1,h11,h12,h14,h17,h18,h28,h3,h30,h6,h9,hh0,hh1,hh6,hh7,hh9]
          ·linarith only[bad,h1,h11,h15,h17,h20,h27,h3,h31,h6,h9,hh1,hh2,hh6,hh7,hh8]
         ·linarith only[bad,h0,h1,h10,h15,h17,h20,h26,h27,h3,h6,h9,hh0,hh2,hh7]
     ·linarith only[bad,h10,h12,h15,h18,h20,h21,h27,h3,h4,h6,h9,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[bad,h1,h10,h15,h16,h20,h21,h27,h3,h6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h27,h29,h3,h6,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·linarith only[h14,h29,hh4,hh5]
       ·rcases lt_or_ge (u/2) (3) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h11,h6,hh3,hh7]
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h12,h14,h15,h17,h18,h20,h23,h27,h31,h6,hh1,hh10,hh2,hh6,hh9]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h20,h27,h3,h31,h6,h9,hh1,hh10,hh5,hh9]
           ·linarith only[bad,h0,h1,h10,h12,h14,h15,h17,h18,h20,h26,h27,h3,h6,h9,hh0,hh6,hh9]
          ·rcases h28 with h28|h28|h28|h28|h28
           ·linarith only[bad,h0,h1,h12,h14,h15,h18,h20,h23,h27,h28,h3,h9,hh0,hh1,hh2,hh6]
           ·linarith only[h23,h28]
           ·linarith only[bad,h1,h12,h14,h15,h18,h20,h23,h27,h28,h3,h6,h9,hh0,hh1,hh2,hh6]
           ·linarith only[bad,h0,h1,h11,h15,h20,h21,h23,h27,h28,h6,h9,hh0,hh1,hh7]
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·linarith only[h12,h14,h16,h18,h20,h23,hh10,hh2,hh6]
            ·rcases lt_or_ge u (5) with hh12|hh12
             ·linarith only[bad,h0,h1,h12,h13,h18,h20,h23,h28,h3,h31,h6,h9,hh1,hh12,hh2,hh5]
             ·rcases lt_or_ge (g/8) (2) with hh13|hh13
              ·linarith only[bad,h0,h1,h12,h15,h17,h18,h20,h23,h28,h31,h6,h9,hh1,hh10,hh12,hh13]
              ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h20,h23,h26,h28,h3,h31,h6,h9,hh13,hh6]
        ·rcases lt_or_ge g (9) with hh7|hh7
         ·linarith only[bad,h0,h1,h12,h13,h14,h18,h20,h21,h22,h27,h31,h6,h9,hh1,hh6,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h17,hh7,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h17,h26,hh10,hh8]
           ·linarith only[bad,h0,h1,h10,h15,h17,h20,h22,h27,h3,h6,h9,hh0,hh10,hh8]
end ProximityPrize.SubmissionBinaryLower.T60
