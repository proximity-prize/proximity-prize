import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frz3high70 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y) :
  0≤28*k+8*r-25*e-13*w-6*g+72*i-31*b-41*v+4*(2*D)+4*(g-g%16)+7*y:=by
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
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -w ∨ 0≤ i-1 ∨ 0≤ a-2:=by clear * - pl;omega
  have h29: 0≤ -e ∨ 0≤ -i-v:=by clear * - sc eu;omega
  by_contra! bad64
  have bad: 0≤ -1-(28*k+8*r-25*e-13*w-6*g+72*i-31*b-41*v+4*(2*D)+4*(16*(g/16))+7*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h16,h26,hh1]
   ·rcases h18 with h18|h18
    ·rcases h21 with h21|h21
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh1,hh4]
      ·rcases h29 with h29|h29
       ·linarith only[h29,hh4]
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h16,h17,h21,h27,h29,h6,h9,hh1,hh6]
        ·rcases h28 with h28|h28|h28
         ·rcases lt_or_ge D (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h29,hh0,hh1,hh4,hh8]
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·linarith only[h11,h12,h18,h29,h3,h6,h8,hh10,hh9]
            ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h6,h8,h9,hh1,hh10]
           ·linarith only[bad,h0,h1,h11,h12,h16,h27,h28,h29,hh0,hh1,hh4,hh8,hh9]
         ·linarith only[h28,h29,h3]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·rcases h24 with h24|h24
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h28,h3,h6,h9,hh1,hh8]
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h3,h6,h9,hh1,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·linarith only[h11,h12,h14,h2,h29,h3,h9,hh0,hh4,hh8,hh9]
           ·rcases lt_or_ge (u-z/2) (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h16,h27,h29,h6,h9,hh1,hh10,hh6,hh9]
            ·linarith only[bad,h0,h1,h12,h16,h17,h27,h29,h6,h9,hh1,hh10,hh6]
     ·rcases lt_or_ge ((u-z/2)/2) (0) with hh4|hh4
      ·rcases h24 with h24|h24
       ·rcases h29 with h29|h29
        ·linarith only[bad,h0,h1,h10,h12,h14,h16,h21,h24,h27,h29,h8,h9,hh1,hh4]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h10,h11,h12,h14,h16,h24,h29,h3,h6,h8,hh4,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h11,h16,h21,h24,h27,h8,h9,hh1,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·rcases lt_or_ge (u-z/2) (-1) with hh11|hh11
            ·rcases lt_or_ge ((r-e)/2) (2) with hh12|hh12
             ·linarith only[h10,h11,h12,h16,h24,h29,h3,h6,h8,hh11,hh12]
             ·linarith only[bad,h0,h1,h11,h15,h16,h27,h3,h6,h8,h9,hh1,hh12]
            ·linarith only[h12,h2,h29,h3,h9,hh10,hh11,hh8]
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h27,h29,h6,h9,hh1,hh10,hh4]
       ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h3,h6,h9,hh1,hh4]
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh1,hh5]
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·rcases h23 with h23|h23|h23|h23
         ·linarith only[h11,h23,hh0,hh5]
         ·linarith only[bad,h1,h12,h13,h14,h16,h23,h27,h3,h6,h9,hh1,hh4,hh6]
         ·linarith only[h11,h12,h14,h23,hh0,hh4,hh5,hh6]
         ·linarith only[bad,h1,h16,h17,h21,h23,h27,h3,h6,h9,hh1,hh6]
        ·rcases h29 with h29|h29
         ·linarith only[h29,hh5]
         ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h16,h21,h27,h29,h6,h9,hh1,hh6,hh8]
          ·linarith only[bad,h0,h1,h12,h16,h17,h21,h27,h29,h6,h9,hh1,hh8]
    ·rcases h21 with h21|h21
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h7,h9,hh1,hh4]
      ·rcases h29 with h29|h29
       ·linarith only[h29,hh4]
       ·rcases lt_or_ge D (0) with hh7|hh7
        ·linarith only[bad,h0,h1,h16,h17,h21,h27,h29,h6,h9,hh1,hh7]
        ·rcases h28 with h28|h28|h28
         ·rcases lt_or_ge D (1) with hh9|hh9
          ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h29,hh0,hh1,hh4,hh9]
          ·rcases lt_or_ge (u-z/2) (0) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[h11,h12,h18,h6,hh10,hh11]
            ·linarith only[bad,h0,h1,h11,h16,h21,h27,h28,h6,h8,h9,hh1,hh11]
           ·linarith only[bad,h0,h1,h11,h12,h16,h27,h28,h29,hh0,hh1,hh10,hh4,hh9]
         ·linarith only[h28,h29,h3]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh9|hh9
          ·rcases h24 with h24|h24
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h28,h3,h6,h9,hh1,hh9]
           ·linarith only[bad,h0,h1,h12,h14,h16,h21,h24,h27,h3,h6,h9,hh1,hh9]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·linarith only[h11,h12,h14,h2,h29,h3,h9,hh0,hh10,hh4,hh9]
           ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h16,h27,h29,h6,h9,hh1,hh10,hh11,hh7]
            ·linarith only[bad,h0,h1,h12,h16,h17,h27,h29,h6,h9,hh1,hh11,hh7]
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h16,h17,h18,h21,h27,h8,h9,hh1,hh4]
      ·rcases h29 with h29|h29
       ·linarith only[h29,hh4]
       ·rcases lt_or_ge w (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h11,h16,h18,h21,h27,h29,h6,hh0,hh1,hh6]
        ·rcases lt_or_ge r (3) with hh7|hh7
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·linarith only[h11,h12,h14,h18,h6,hh8,hh9]
           ·linarith only[h11,hh4,hh7,hh9]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·linarith only[h11,h12,h14,h2,h29,h3,h9,hh0,hh10,hh4,hh8]
           ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h16,h21,h27,h29,h6,hh1,hh10,hh11,hh7]
            ·linarith only[bad,h0,h1,h12,h16,h17,h21,h27,h29,h6,hh1,hh11,hh7]
         ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h14,h15,h16,h27,h6,h8,h9,hh1,hh6,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h13,h16,h27,h6,h8,h9,hh1,hh10,hh6,hh8]
            ·linarith only[h12,h2,h29,h3,h9,hh10,hh7,hh9]
           ·linarith only[bad,h0,h1,h16,h21,h27,h29,h6,h9,hh1,hh7,hh9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ y:=by clear * - yn;omega
  by_contra! bad64
  have bad: 0≤ -1-(28*k+8*r-25*e-13*w-6*g+72*i-31*b-41*v+4*(2*D)+4*(16*(g/16))+7*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h16,h27,hh1]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·linarith only[h11,h16,h20,h6,hh2]
    ·rcases lt_or_ge k (4) with hh3|hh3
     ·linarith only[bad,h1,h11,h15,h16,h21,h28,h3,h6,h9,hh1,hh2,hh3]
     ·rcases lt_or_ge u (2) with hh4|hh4
      ·linarith only[bad,h0,h1,h12,h15,h18,h21,h28,h3,h6,h9,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h28,h3,h6,h9,hh1,hh2,hh4,hh5]
       ·linarith only[bad,h0,h1,h15,h17,h20,h21,h27,h28,h3,h6,h9,hh5]
  ·linarith only[bad,h0,h1,h15,h16,h21,h27,h28,h3,h6,h8,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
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
  have h26: 0≤ D:=by clear * - lo un;omega
  have h29: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h30: 0≤ y:=by clear * - yn;omega
  have h32: 0≤ g-9 ∨ 0≤ D-2:=by clear * - hf zz un np ge gd0;omega
  have h33: 0≤ g-9 ∨ 0≤ 3-n ∨ 0≤ D-6:=by clear * - hf zz un np ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(28*k+8*r-25*e-13*w-6*g+72*i-31*b-41*v+4*(2*D)+4*(16*(g/16))+7*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h29,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h24 with h24|h24
    ·rcases lt_or_ge k (1) with hh3|hh3
     ·rcases h33 with h33|h33|h33
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[h17,h33,hh5]
       ·rcases lt_or_ge (g/16) (1) with hh6|hh6
        ·linarith only[h17,h29,hh5,hh6]
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh6,hh7]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h11,h2,h20,h3,h9,hh1,hh3,hh7,hh8]
          ·rcases lt_or_ge k (0) with hh10|hh10
           ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh1,hh10,hh6]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh10,hh11,hh6,hh8]
            ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh11,hh3,hh6]
      ·linarith only[bad,h10,h16,h20,h24,h25,h3,h30,h33,h4,h6,h9,hh0,hh3]
      ·rcases lt_or_ge g (9) with hh5|hh5
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h20,h30,h33,h7,h8,h9,hh0,hh5,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h11,h2,h20,h3,h9,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge k (0) with hh8|hh8
          ·linarith only[bad,h11,h20,h3,h30,h33,h4,h9,hh0,hh1,hh5,hh6,hh8]
          ·linarith only[bad,h1,h20,h30,h33,h4,h6,h9,hh0,hh5,hh7,hh8]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[h17,hh5,hh6]
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·linarith only[h17,h29,hh6,hh7]
         ·rcases lt_or_ge e (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh7,hh8]
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[h11,h2,h20,h3,h9,hh1,hh3,hh8,hh9]
           ·rcases lt_or_ge k (0) with hh11|hh11
            ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh1,hh11,hh7]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
             ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh11,hh12,hh7,hh9]
             ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh12,hh3,hh7]
     ·rcases lt_or_ge r (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge n (8) with hh5|hh5
       ·rcases lt_or_ge r (2) with hh6|hh6
        ·linarith only[h10,h16,h20,h24,hh3,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h11,h6,hh6,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h11,h19,h20,h24,h25,h30,hh0,hh3,hh5,hh7,hh8]
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·rcases h32 with h32|h32
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h17,h32,hh11]
             ·rcases lt_or_ge D (3) with hh12|hh12
              ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h6,h9,hh11,hh12]
              ·linarith only[bad,h0,h1,h10,h17,h20,h24,h29,h3,h30,h6,h9,hh11,hh12,hh5]
            ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
             ·rcases h33 with h33|h33|h33
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[h17,h33,hh14]
               ·linarith only[h10,h11,h17,h20,h24,h6,hh11,hh14,hh3,hh5]
              ·linarith only[h10,h11,h16,h20,h24,h33,h6,hh11,hh3]
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,h0,h1,h17,h3,h30,h33,h6,h9,hh0,hh14,hh3,hh8]
               ·linarith only[h10,h11,h17,h20,h24,h6,hh11,hh14,hh3,hh5]
             ·rcases lt_or_ge k (2) with hh12|hh12
              ·linarith only[h11,h2,h20,h3,h5,h9,hh11,hh12,hh9]
              ·rcases h33 with h33|h33|h33
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·linarith only[h17,h33,hh14]
                ·rcases lt_or_ge D (3) with hh15|hh15
                 ·linarith only[bad,h0,h1,h17,h20,h25,h29,h3,h30,h6,h9,hh14,hh15]
                 ·linarith only[bad,h0,h1,h10,h17,h20,h24,h29,h3,h30,h6,h9,hh14,hh15,hh5]
               ·rcases lt_or_ge ((r-e)/2) (3) with hh14|hh14
                ·linarith only[h10,h11,h16,h20,h24,h33,h6,hh12,hh14]
                ·rcases lt_or_ge w (5) with hh15|hh15
                 ·linarith only[bad,h0,h1,h10,h11,h20,h24,h30,h32,h33,h6,h9,hh0,hh14,hh15]
                 ·linarith only[bad,h0,h1,h10,h20,h24,h3,h30,h32,h33,h6,h9,hh0,hh15]
               ·linarith only[bad,h0,h1,h10,h20,h24,h3,h30,h33,h6,h9,hh0,hh12,hh5]
           ·rcases lt_or_ge ((r-e)/2) (2) with hh12|hh12
            ·linarith only[bad,h1,h10,h11,h20,h24,h25,h30,h4,h6,hh0,hh12,hh3,hh5,hh9]
            ·rcases h32 with h32|h32
             ·rcases lt_or_ge (g/8) (2) with hh16|hh16
              ·linarith only[h17,h32,hh16]
              ·linarith only[bad,h1,h10,h17,h20,h24,h25,h29,h3,h30,h6,h9,hh16,hh5,hh9]
             ·rcases lt_or_ge (g/8) (2) with hh16|hh16
              ·linarith only[bad,h1,h11,h17,h3,h30,h32,h6,h9,hh0,hh12,hh16,hh3,hh9]
              ·linarith only[bad,h1,h10,h17,h20,h24,h25,h29,h3,h30,h6,h9,hh16,hh5,hh9]
       ·rcases h33 with h33|h33|h33
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h17,h33,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h17,h29,hh7,hh8]
          ·rcases lt_or_ge (g/8) (4) with hh9|hh9
           ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh3,hh4,hh8,hh9]
           ·rcases lt_or_ge (g/16) (2) with hh10|hh10
            ·linarith only[h17,h29,hh10,hh9]
            ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh10,hh3,hh4]
        ·linarith only[h33,hh5]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[bad,h0,h1,h17,h20,h23,h30,h33,h6,h9,hh0,hh3,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h17,h29,hh8,hh9]
           ·rcases lt_or_ge r (3) with hh12|hh12
            ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h6,hh12,hh3,hh9]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh12,hh13,hh3,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·linarith only[h17,h29,hh13,hh14]
              ·linarith only[bad,h0,h1,h25,h29,h3,h30,h6,h9,hh12,hh14,hh3]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[h11,h23,h6,hh8]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h17,h3,h30,h33,h6,h9,hh0,hh3,hh8,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·linarith only[h17,h29,hh10,hh9]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·linarith only[bad,h0,h1,h11,h17,h20,h25,h30,h6,h9,hh10,hh13,hh3,hh8]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·linarith only[h17,h29,hh13,hh14]
              ·linarith only[bad,h0,h1,h11,h25,h29,h3,h30,h6,h9,hh14,hh3,hh8]
    ·rcases lt_or_ge k (1) with hh3|hh3
     ·rcases lt_or_ge n (4) with hh4|hh4
      ·linarith only[bad,h16,h20,h24,h25,h3,h30,h4,h6,h9,hh0,hh3,hh4]
      ·rcases h33 with h33|h33|h33
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[h17,h33,hh6]
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·linarith only[h17,h29,hh6,hh7]
         ·rcases lt_or_ge e (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh7,hh8]
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[h11,h2,h20,h3,h9,hh1,hh3,hh8,hh9]
           ·rcases lt_or_ge k (0) with hh11|hh11
            ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh1,hh11,hh7]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
             ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh11,hh12,hh7,hh9]
             ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh12,hh3,hh7]
       ·linarith only[h33,hh4]
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h20,h30,h33,h7,h8,h9,hh0,hh6,hh7]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h11,h2,h20,h3,h9,hh1,hh3,hh7,hh8]
          ·rcases lt_or_ge k (0) with hh9|hh9
           ·linarith only[bad,h11,h20,h3,h30,h33,h4,h9,hh0,hh1,hh6,hh7,hh9]
           ·linarith only[bad,h1,h20,h30,h33,h4,h6,h9,hh0,hh6,hh8,hh9]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h17,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h17,h29,hh7,hh8]
          ·rcases lt_or_ge e (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h20,h25,h29,h30,h7,h8,h9,hh8,hh9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[h11,h2,h20,h3,h9,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge k (0) with hh12|hh12
             ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh1,hh12,hh8]
             ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
              ·linarith only[bad,h1,h11,h20,h25,h29,h30,h4,h6,hh10,hh12,hh13,hh8]
              ·linarith only[bad,h11,h20,h25,h29,h3,h30,h4,h6,h9,hh13,hh3,hh8]
     ·rcases lt_or_ge r (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge D (4) with hh5|hh5
       ·rcases h33 with h33|h33|h33
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·linarith only[h17,h33,hh9]
         ·rcases lt_or_ge (g/16) (1) with hh10|hh10
          ·linarith only[h17,h29,hh10,hh9]
          ·linarith only[bad,h0,h1,h17,h20,h25,h3,h30,h6,h9,hh10,hh5,hh9]
        ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
         ·linarith only[bad,h1,h11,h16,h20,h24,h25,h30,h33,h4,h6,hh0,hh3,hh9]
         ·rcases lt_or_ge r (5) with hh10|hh10
          ·linarith only[bad,h0,h1,h11,h20,h24,h25,h3,h30,h33,h9,hh0,hh10,hh9]
          ·rcases h32 with h32|h32
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·linarith only[h17,h32,hh12]
            ·linarith only[bad,h0,h1,h17,h20,h24,h26,h29,h3,h30,h33,h6,h9,hh12]
           ·rcases lt_or_ge w (4) with hh12|hh12
            ·rcases lt_or_ge v (1) with hh13|hh13
             ·rcases lt_or_ge g (9) with hh14|hh14
              ·linarith only[bad,h0,h1,h20,h30,h32,h6,hh0,hh10,hh12,hh13,hh14]
              ·linarith only[bad,h0,h1,h20,h24,h30,h32,h33,h6,hh0,hh12,hh13,hh14]
             ·rcases lt_or_ge g (9) with hh14|hh14
              ·linarith only[bad,h0,h1,h20,h30,h32,h6,h9,hh0,hh10,hh13,hh14]
              ·linarith only[bad,h0,h1,h20,h24,h30,h32,h33,h6,h9,hh0,hh13,hh14]
            ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
             ·rcases lt_or_ge (g/8) (2) with hh14|hh14
              ·linarith only[bad,h1,h11,h17,h20,h3,h30,h32,h6,h9,hh0,hh12,hh13,hh14]
              ·linarith only[h11,h17,h24,h3,h33,h4,h6,hh13,hh14]
             ·rcases lt_or_ge k (3) with hh14|hh14
              ·linarith only[bad,h1,h11,h20,h24,h3,h30,h32,h33,h6,h9,hh0,hh13,hh14]
              ·linarith only[bad,h0,h1,h11,h20,h24,h30,h32,h33,h6,h9,hh0,hh13,hh14]
        ·linarith only[h33,hh5]
       ·rcases lt_or_ge n (4) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
         ·linarith only[bad,h1,h11,h16,h20,h24,h30,h4,h6,hh0,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h0,h1,h11,h20,h24,h3,h30,h6,h9,hh0,hh5,hh6,hh7]
        ·rcases h33 with h33|h33|h33
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h17,h33,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h17,h29,hh8,hh9]
           ·rcases lt_or_ge (g/8) (4) with hh10|hh10
            ·linarith only[bad,h0,h1,h17,h20,h25,h30,h6,h9,hh10,hh3,hh4,hh9]
            ·rcases lt_or_ge (g/16) (2) with hh11|hh11
             ·linarith only[h17,h29,hh10,hh11]
             ·linarith only[bad,h0,h1,h20,h25,h29,h30,h6,h9,hh11,hh3,hh4]
         ·linarith only[h33,hh6]
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[bad,h0,h1,h17,h20,h23,h30,h33,h6,h9,hh0,hh3,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·linarith only[h17,h29,hh10,hh9]
            ·rcases lt_or_ge r (3) with hh13|hh13
             ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h6,hh10,hh13,hh3]
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·linarith only[bad,h0,h1,h17,h25,h3,h30,h6,h9,hh10,hh13,hh14,hh3]
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·linarith only[h17,h29,hh14,hh15]
               ·linarith only[bad,h0,h1,h25,h29,h3,h30,h6,h9,hh13,hh15,hh3]
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·linarith only[h11,h23,h6,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h17,h3,h30,h33,h6,h9,hh0,hh10,hh3,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h17,h29,hh10,hh11]
             ·rcases lt_or_ge (g/8) (4) with hh13|hh13
              ·linarith only[bad,h0,h1,h11,h17,h25,h3,h30,h6,h9,hh11,hh13,hh3,hh9]
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·linarith only[h17,h29,hh13,hh14]
               ·linarith only[bad,h0,h1,h11,h25,h29,h3,h30,h6,h9,hh14,hh3,hh9]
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
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1:=by clear * - ex ge eu ii vn;omega
  by_contra! bad64
  have bad: 0≤ -1-(28*k+8*r-25*e-13*w-6*g+72*i-31*b-41*v+4*(2*D)+4*(16*(g/16))+7*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h16,h26,hh0]
  ·rcases lt_or_ge k (6) with hh1|hh1
   ·rcases lt_or_ge e (1) with hh2|hh2
    ·linarith only[bad,h1,h10,h15,h16,h20,h21,h27,h3,h9,hh0,hh1,hh2]
    ·rcases lt_or_ge u (6) with hh3|hh3
     ·rcases lt_or_ge r (6) with hh4|hh4
      ·linarith only[bad,h10,h12,h15,h16,h18,h20,h27,h3,h4,h6,h9,hh0,hh3,hh4]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·linarith only[h11,h6,hh4,hh5]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·rcases lt_or_ge u (4) with hh7|hh7
         ·rcases lt_or_ge r (8) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh7,hh8,hh9]
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·linarith only[bad,h10,h15,h16,h20,h27,h3,h4,h6,h9,hh0,hh10,hh8]
            ·linarith only[bad,h1,h10,h12,h15,h18,h20,h27,h4,h6,hh0,hh10,hh7,hh8,hh9]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·linarith only[h11,h6,hh8,hh9]
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·linarith only[bad,h1,h10,h11,h15,h16,h20,h27,h3,h6,h9,hh0,hh10,hh9]
            ·rcases h28 with h28|h28|h28|h28|h28
             ·linarith only[h28,hh2]
             ·linarith only[bad,h0,h1,h11,h15,h17,h20,h27,h28,h6,h9,hh0,hh10,hh6,hh9]
             ·linarith only[bad,h1,h11,h15,h17,h27,h28,h3,h6,h9,hh0,hh10,hh6,hh9]
             ·linarith only[bad,h1,h10,h11,h15,h16,h20,h27,h28,h6,h9,hh0,hh1,hh9]
             ·linarith only[bad,h0,h1,h11,h15,h17,h28,h3,h6,h9,hh0,hh10,hh6,hh9]
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·linarith only[h14,hh7,hh8]
          ·rcases h28 with h28|h28|h28|h28|h28
           ·linarith only[h28,hh2]
           ·linarith only[h11,h12,h17,h18,h20,h28,hh1,hh2,hh5,hh6,hh7]
           ·linarith only[bad,h1,h11,h12,h13,h15,h17,h18,h27,h28,h3,h6,h9,hh0,hh5,hh6,hh8]
           ·linarith only[h10,h12,h16,h18,h2,h20,h28,h4,h9,hh1,hh7]
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h28,h3,h6,h9,hh0,hh1,hh5,hh6,hh8]
        ·linarith only[bad,h1,h10,h15,h17,h20,h26,h27,h3,h4,h6,h9,hh1,hh6]
     ·linarith only[bad,h10,h12,h15,h18,h20,h21,h27,h3,h4,h6,h9,hh0,hh1,hh3]
   ·rcases lt_or_ge r (6) with hh2|hh2
    ·linarith only[bad,h1,h10,h15,h16,h20,h21,h27,h3,h6,hh0,hh1,hh2]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·linarith only[h11,h6,hh2,hh3]
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h12,h14,h15,h18,h20,h27,h3,h6,h9,hh0,hh1,hh4]
      ·rcases lt_or_ge r (7) with hh5|hh5
       ·rcases lt_or_ge (u/2) (3) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h18,h19,h20,h27,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h11,h12,h13,h18,h20,h21,h27,h3,h9,hh0,hh3,hh5,hh6]
       ·rcases lt_or_ge g (10) with hh6|hh6
        ·rcases lt_or_ge w (10) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h13,h18,h20,h27,h6,h9,hh0,hh1,hh4,hh5,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases h28 with h28|h28|h28|h28|h28
           ·linarith only[bad,h0,h1,h15,h17,h27,h28,h3,h9,hh0,hh1,hh5,hh8]
           ·linarith only[h17,h20,h28,hh5,hh7,hh8]
           ·linarith only[bad,h1,h15,h17,h22,h27,h28,h4,h6,h9,hh0,hh1,hh8]
           ·linarith only[bad,h0,h1,h15,h17,h27,h28,h6,h9,hh0,hh5,hh7,hh8]
           ·rcases h23 with h23|h23
            ·rcases lt_or_ge u (6) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h15,h17,h18,h23,h28,h6,h9,hh0,hh1,hh11,hh8]
             ·linarith only[bad,h1,h12,h15,h17,h18,h22,h23,h28,h6,hh0,hh11,hh5,hh8]
            ·linarith only[bad,h0,h1,h12,h13,h17,h18,h20,h23,h28,h6,h9,hh0,hh1,hh4,hh5,hh8]
          ·linarith only[h17,hh6,hh8]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h17,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·linarith only[h17,h26,hh7,hh9]
          ·linarith only[bad,h0,h1,h10,h15,h17,h20,h22,h27,h3,h6,h9,hh7,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
