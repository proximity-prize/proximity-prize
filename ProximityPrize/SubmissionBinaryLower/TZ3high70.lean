import ProximityPrize.SubmissionBinaryLower.TMiddle69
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
