import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsTZThree66
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem uCHM (pol:g=0 -> w<=0 \/ 1 <= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)):
  0<=2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*(if 0<g then e else 0)+480526227*(g-g%16):=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 unfold HFlat at hf
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 /\ w=1):=fun p=>mz g0 p.1 p.2
  have pl:=pol g0
  have sc:=src g0
  rw[if_neg (by clear * - g0;omega : ¬0<g)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g /\ 0<= -(g):=by clear * - g0;omega
  have h17: 0<= r+i-w:=by clear * - wi;omega
  have h18: 0<= w \/ 0<= k+w:=by clear * - zero;omega
  have h19: 0<= -v \/ 0<= r-2 /\ 0<= -w:=by clear * - z3 iv ii;omega
  have h21: 0<= 2*D+k-r+w \/ 0<= 2*D-k+r-w:=by clear * - zl;omega
  have h26: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0<= -e \/ 0<= -i-v:=by clear * - sc eu;omega
  by_contra! bad64
  have bad: 0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*0+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain h21|h21:=h21
   ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
    ·linarith only[h11,h6,h7,hh2]
    ·obtain h19|h19:=h19
     ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h7,h9,hh0,hh2]
     ·linarith only[bad,h0,h1,h16,h19,h21,h4,h6,h9,hh0]
   ·obtain h18|h18:=h18
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain h28|h28:=h28
        ·linarith only[h28,hh4]
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
         ·linarith only[h11,h18,h21,h28,h3,h6,h8,hh5,hh7]
         ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh7]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h0,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
        ·linarith only[h11,h18,h21,h6,hh5,hh6]
        ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh6]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h5: 0<= e:=by clear * - en;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*u-z-k+r-w /\ 0<= -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0<= z /\ 0<= -(z):=by clear * - zz;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= r-g:=by clear * - gr;omega
  have h21: 0<= w+r-2*g \/ 0<= r+i-2*g:=by clear * - far;omega
  have h27: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain h21|h21:=h21
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·obtain hh2|hh2:=lt_or_ge D 0
    ·obtain hh3|hh3:=lt_or_ge (u/2) 0
     ·obtain hh4|hh4:=lt_or_ge r 19
      ·obtain hh5|hh5:=lt_or_ge g 15
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge k 3
         ·linarith only[bad,h1,h15,h16,h21,h3,h5,h9,hh1,hh7]
         ·obtain hh8|hh8:=lt_or_ge r 11
          ·linarith only[h12,h14,h16,h18,h21,hh3,hh7,hh8]
          ·linarith only[bad,h0,h1,h15,h17,h19,h9,hh1,hh6,hh7,hh8]
        ·linarith only[h17,hh5,hh6]
       ·linarith only[bad,h12,h14,h15,h18,h21,h27,h3,h4,h5,h9,hh3,hh4,hh5]
      ·linarith only[bad,h0,h1,h15,h21,h27,h3,h5,h9,hh1,hh4]
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge k 7
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 5
         ·obtain hh8|hh8:=lt_or_ge k 4
          ·obtain hh9|hh9:=lt_or_ge i 1
           ·linarith only[h12,h13,h16,h18,h2,h21,h3,h9,hh2,hh3,hh8,hh9]
           ·obtain hh10|hh10:=lt_or_ge b 1
            ·linarith only[bad,h15,h20,h21,h3,h5,h9,hh1,hh10,hh9]
            ·obtain hh11|hh11:=lt_or_ge u 2
             ·obtain hh12|hh12:=lt_or_ge r 9
              ·linarith only[h12,h16,h18,h21,h3,h4,h9,hh10,hh11,hh12]
              ·linarith only[bad,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh12,hh3,hh6,hh7,hh9]
             ·linarith only[h12,h16,h18,h20,h3,h4,h9,hh10,hh11,hh8]
          ·obtain hh9|hh9:=lt_or_ge r 9
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[h12,h14,h16,h18,h21,hh11,hh8,hh9]
            ·obtain hh13|hh13:=lt_or_ge k 5
             ·linarith only[bad,h1,h12,h13,h16,h18,h20,h3,h5,h9,hh1,hh11,hh13]
             ·obtain hh14|hh14:=lt_or_ge ((r-e)/2) 4
              ·linarith only[h11,h16,h20,h6,hh14]
              ·obtain hh15|hh15:=lt_or_ge (u/2) 2
               ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h19,h20,hh1,hh13,hh14,hh15,hh9]
               ·linarith only[bad,h0,h1,h12,h13,h15,h18,h20,h3,h5,h9,hh1,hh15,hh9]
           ·obtain hh10|hh10:=lt_or_ge v 1
            ·obtain hh11|hh11:=lt_or_ge (u/2) 1
             ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h21,h6,hh1,hh10,hh11,hh7,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh11,hh6,hh7,hh9]
            ·linarith only[bad,h0,h1,h15,h17,h19,h21,h9,hh1,hh10,hh6,hh9]
         ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh1,hh3,hh6,hh7]
        ·linarith only[bad,h1,h11,h15,h17,h21,h27,h3,h4,h9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (g/8) 2
        ·linarith only[bad,h0,h1,h15,h17,h19,h20,h9,hh1,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (g/16) 1
         ·linarith only[h17,h27,hh7,hh8]
         ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh8]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h13,h15,h18,h27,h3,h5,h9,hh3,hh4,hh5]
       ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh5]
    ·linarith only[bad,h0,h1,h20,h21,h3,h5,h9,hh1,hh2]
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·linarith only[bad,h1,h15,h16,h19,h21,h8,h9,hh1]
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h5: 0<= e:=by clear * - en;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= k-r+w /\ 0<= -(k-r+w):=by clear * - kn;omega
  have h24: 0<= 2*n-a-2*g+w+r \/ 0<= 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0<= r+i-g+2*D:=by clear * - lg;omega
  have h26: 0<= D:=by clear * - lo un;omega
  have h29: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  have h30: 0<= g-9 \/ 0<= D-2:=by clear * - hf zz un np ge gd0;omega
  have h31: 0<= g-9 \/ 0<= 3-n \/ 0<= D-6:=by clear * - hf zz un np ge gd0;omega
  by_contra! bad64
  have bad: 0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain h24|h24:=h24
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain h30|h30:=h30
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,h30,hh4]
      ·obtain hh6|hh6:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh6]
       ·linarith only[bad,h0,h1,h10,h20,h24,h25,h29,h3,h31,h5,h9,hh6]
     ·linarith only[bad,h0,h1,h10,h16,h20,h24,h3,h30,h31,h5,h9,hh2]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge k 1
     ·linarith only[bad,h16,h20,h24,h25,h3,h31,h4,h5,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge r 4
      ·linarith only[bad,h1,h16,h19,h20,h24,h25,h31,h4,hh2,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 2
       ·linarith only[h11,h6,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge k 2
        ·obtain hh7|hh7:=lt_or_ge i 1
         ·linarith only[h2,h20,h3,h9,hh4,hh6,hh7]
         ·obtain hh9|hh9:=lt_or_ge b 1
          ·linarith only[bad,h20,h24,h25,h3,h31,h5,h9,hh2,hh3,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain h30|h30:=h30
            ·linarith only[h17,h30,hh10]
            ·linarith only[bad,h1,h17,h19,h20,h30,h4,h9,hh10,hh2,hh3,hh7]
           ·linarith only[h17,h20,h24,h3,h31,h4,h9,hh10,hh6,hh9]
        ·obtain hh7|hh7:=lt_or_ge r 5
         ·linarith only[bad,h0,h1,h11,h19,h20,h24,h25,h31,hh2,hh5,hh6,hh7]
         ·obtain h30|h30:=h30
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·linarith only[h17,h30,hh10]
           ·linarith only[bad,h1,h17,h20,h24,h26,h29,h3,h31,h5,h9,hh10]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain hh11|hh11:=lt_or_ge v 1
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh6]
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh7]
           ·linarith only[bad,h1,h17,h20,h24,h29,h3,h30,h31,h5,h9,hh10]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h5: 0<= e:=by clear * - en;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*u-z-k+r-w /\ 0<= -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0<= z /\ 0<= -(z):=by clear * - zz;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0<= 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0<= 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0<= -v \/ 0<= a-1 /\ 0<= 1-a:=by clear * - va iv ii;omega
  have h26: 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain hh1|hh1:=lt_or_ge (u/2) 0
   ·obtain hh2|hh2:=lt_or_ge r 19
    ·obtain hh3|hh3:=lt_or_ge k 6
     ·obtain hh4|hh4:=lt_or_ge g 14
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge k 3
        ·linarith only[bad,h1,h10,h15,h16,h20,h3,h5,h9,hh0,hh6]
        ·obtain h23|h23:=h23
         ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,h9,hh0,hh1,hh5,hh6]
         ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h20,h23,h3,h5,h9,hh0,hh1]
       ·linarith only[h17,hh4,hh5]
      ·linarith only[bad,h1,h10,h15,h20,h3,h5,h9,hh0,hh3,hh4]
     ·linarith only[bad,h0,h1,h10,h12,h14,h15,h18,h19,h20,h9,hh0,hh1,hh2,hh3]
    ·linarith only[bad,h0,h1,h10,h15,h20,h26,h3,h5,h9,hh0,hh2]
   ·obtain hh2|hh2:=lt_or_ge u 1
    ·linarith only[bad,h0,h1,h10,h12,h13,h16,h18,h20,h3,h5,h9,hh0,hh1,hh2]
    ·obtain hh3|hh3:=lt_or_ge D 0
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 5
        ·obtain hh7|hh7:=lt_or_ge r 9
         ·obtain hh8|hh8:=lt_or_ge u 2
          ·linarith only[bad,h10,h12,h15,h16,h18,h20,h3,h4,h5,h9,hh0,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge (u/2) 1
           ·linarith only[h14,hh8,hh9]
           ·obtain h23|h23:=h23
            ·obtain hh12|hh12:=lt_or_ge k 4
             ·linarith only[bad,h10,h12,h13,h16,h18,h20,h3,h4,h5,h9,hh0,hh12,hh3,hh9]
             ·obtain hh13|hh13:=lt_or_ge ((r-e)/2) 4
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge u 4
                ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h6,h9,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[h14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge r 6
                  ·linarith only[h10,h16,h20,h21,h3,hh14,hh17]
                  ·obtain hh18|hh18:=lt_or_ge k 6
                   ·linarith only[h12,h13,h18,h2,h3,h9,hh14,hh16,hh17,hh18,hh3]
                   ·obtain hh19|hh19:=lt_or_ge (u/2) 3
                    ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,h23,hh0,hh13,hh18,hh19,hh5]
                    ·linarith only[bad,h1,h11,h12,h13,h17,h18,h19,h21,h22,hh0,hh13,hh14,hh19,hh3,hh5]
               ·obtain hh15|hh15:=lt_or_ge w 10
                ·linarith only[bad,h1,h10,h11,h15,h16,h20,h23,hh0,hh12,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge b 1
                 ·linarith only[bad,h10,h15,h17,h20,h21,h3,h5,h9,hh0,hh14,hh16,hh5]
                 ·obtain hh17|hh17:=lt_or_ge k 6
                  ·obtain hh18|hh18:=lt_or_ge u 6
                   ·obtain hh19|hh19:=lt_or_ge r 6
                    ·linarith only[h10,h12,h16,h18,h20,h3,h4,h9,hh16,hh18,hh19]
                    ·obtain hh21|hh21:=lt_or_ge a 3
                     ·obtain hh22|hh22:=lt_or_ge w 12
                      ·obtain hh23|hh23:=lt_or_ge (u/2) 2
                       ·linarith only[h11,h12,h14,h18,h6,hh12,hh13,hh15,hh23]
                       ·linarith only[bad,h1,h12,h13,h17,h18,h19,h23,hh0,hh14,hh19,hh22,hh23,hh3,hh5]
                      ·linarith only[h12,h17,h18,h20,h3,h4,h9,hh16,hh18,hh21,hh22,hh5]
                     ·linarith only[bad,h1,h11,h12,h15,h16,h18,h20,h3,h9,hh0,hh13,hh14,hh18,hh21]
                   ·linarith only[h12,h18,h21,h3,h4,h9,hh16,hh17,hh18]
                  ·linarith only[bad,h1,h15,h17,h19,h21,h22,h23,hh0,hh14,hh17,hh5]
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge k 5
                ·linarith only[h11,h12,h13,h18,h2,h3,h5,h9,hh13,hh14,hh15,hh3,hh9]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,hh0,hh15,hh16,hh5,hh7]
                 ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh0,hh13,hh16,hh5]
               ·linarith only[bad,h1,h11,h15,h17,h19,h5,h9,hh0,hh12,hh13,hh14,hh5]
            ·obtain hh12|hh12:=lt_or_ge v 1
             ·obtain hh13|hh13:=lt_or_ge w 10
              ·linarith only[bad,h0,h1,h12,h13,h16,h18,h19,h20,h23,hh0,hh12,hh13,hh3,hh9]
              ·obtain hh14|hh14:=lt_or_ge r 6
               ·linarith only[h16,h20,h21,h23,h3,h4,hh14]
               ·obtain hh16|hh16:=lt_or_ge k 7
                ·obtain hh17|hh17:=lt_or_ge u 6
                 ·obtain hh18|hh18:=lt_or_ge (u/2) 2
                  ·linarith only[bad,h12,h14,h15,h17,h18,h20,h23,h3,h4,h5,h9,hh0,hh13,hh18,hh5]
                  ·obtain hh19|hh19:=lt_or_ge i 1
                   ·obtain hh20|hh20:=lt_or_ge r 7
                    ·linarith only[h12,h16,h18,h2,h20,h23,h3,h9,hh17,hh19,hh20]
                    ·linarith only[h12,h13,h17,h18,h20,h23,hh16,hh18,hh20,hh3,hh5]
                   ·linarith only[bad,h1,h12,h13,h17,h18,h19,h20,h23,hh0,hh12,hh14,hh18,hh19,hh3,hh5]
                 ·linarith only[h12,h17,h18,h20,h23,hh14,hh16,hh17,hh5]
                ·linarith only[bad,h0,h1,h15,h17,h19,h20,h23,hh0,hh12,hh14,hh16,hh5]
             ·linarith only[bad,h0,h1,h15,h17,h19,h20,h21,h23,h9,hh0,hh12,hh5]
         ·obtain hh8|hh8:=lt_or_ge v 1
          ·obtain hh10|hh10:=lt_or_ge k 4
           ·linarith only[bad,h1,h11,h12,h15,h17,h18,h3,h9,hh0,hh10,hh2,hh5,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,hh0,hh10,hh11,hh5,hh6,hh8]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh0,hh11,hh5,hh6,hh7]
          ·linarith only[bad,h0,h1,h10,h15,h17,h19,h20,h9,hh0,hh5,hh7,hh8]
        ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h3,h5,h9,hh0,hh2,hh5,hh6]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 1
        ·linarith only[h17,h26,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h11,h15,h20,h22,h3,h5,h9,hh4,hh6]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h15,h18,h26,h3,h5,h9,hh2,hh4,hh5]
       ·linarith only[bad,h0,h1,h10,h15,h20,h22,h26,h3,h5,h9,hh5]
     ·obtain hh4|hh4:=lt_or_ge r 15
      ·obtain hh5|hh5:=lt_or_ge u 4
       ·obtain hh6|hh6:=lt_or_ge r 12
        ·obtain hh8|hh8:=lt_or_ge u 3
         ·linarith only[bad,h0,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh8]
         ·obtain hh9|hh9:=lt_or_ge i 1
          ·obtain hh10|hh10:=lt_or_ge k 5
           ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh10,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (g/8) 2
            ·linarith only[bad,h0,h1,h10,h12,h17,h18,h19,h20,h9,hh0,hh10,hh11,hh3,hh5]
            ·linarith only[h10,h12,h17,h18,h2,h20,h3,h9,hh11,hh5,hh6,hh9]
          ·linarith only[bad,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh9]
        ·linarith only[bad,h0,h1,h10,h12,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge g 15
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·obtain hh9|hh9:=lt_or_ge k 5
          ·linarith only[bad,h1,h10,h16,h20,h3,h5,h9,hh0,hh3,hh9]
          ·obtain hh10|hh10:=lt_or_ge v 1
           ·obtain hh11|hh11:=lt_or_ge r 7
            ·obtain hh12|hh12:=lt_or_ge u 5
             ·linarith only[h10,h12,h16,h18,h20,hh11,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge i 1
              ·obtain hh14|hh14:=lt_or_ge k 6
               ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh12,hh13,hh14]
               ·linarith only[bad,h0,h1,h17,h19,h21,h22,hh0,hh10,hh14,hh3,hh8]
              ·linarith only[bad,h1,h17,h19,h21,h9,hh0,hh13,hh3,hh8,hh9]
            ·linarith only[bad,h0,h1,h12,h17,h18,h5,h9,hh0,hh11,hh3,hh5,hh8,hh9]
           ·linarith only[bad,h0,h1,h10,h17,h19,h20,h21,h9,hh0,hh10,hh3,hh8]
         ·linarith only[h17,hh7,hh8]
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·linarith only[h17,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (g/16) 1
          ·linarith only[h17,h26,hh8,hh9]
          ·linarith only[bad,h0,h1,h10,h20,h22,h3,h5,h9,hh3,hh4,hh9]
      ·linarith only[bad,h0,h1,h10,h20,h26,h3,h5,h9,hh0,hh3,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZThree66
