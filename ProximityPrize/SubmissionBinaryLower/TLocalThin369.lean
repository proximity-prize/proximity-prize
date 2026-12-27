import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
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
