import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false

set_option linter.all false
section ProofsTU3lo70
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3lo73 (spill:2*w≤r+2*i ∨ w+e≤r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*(if 0<g then e else 0)+625*(g-g%16)+2000*y:=by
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
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ r+2*i-2*w ∨ 0≤ r+i-w-e:=by clear * - spill g0;omega
  have h32: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h33: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*0+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exfalso;linarith only[h16.1,h26.2,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·exfalso;linarith only[h11.2,h6,h7,hh1]
   ·rcases lt_or_ge r (1) with hh2|hh2
    ·rcases h21 with h21|h21
     ·rcases h30 with h30|h30
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases h18 with h18|h18
        ·exfalso;linarith only[bad,h1,h11.1,h12.1,h16.2,h18,h21,h27,h28.2,h4,h8,hh0,hh1,hh2,hh5]
        ·exfalso;linarith only[h12.1,h18,h28.2,hh2,hh5]
       ·rcases h19 with h19|h19
        ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h16.2,h17,h19,h21,h27,h30,hh0,hh1,hh2,hh5]
        ·exfalso;linarith only[h19.1,hh2]
      ·rcases h19 with h19|h19
       ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h17,h19,h21,h30,h9,hh0,hh1,hh2]
       ·exfalso;linarith only[h19.1,hh2]
     ·rcases h30 with h30|h30
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases h18 with h18|h18
        ·exfalso;linarith only[h12.1,h18,h28.2,h3,h4,h8,hh2,hh5]
        ·exfalso;linarith only[h12.1,h18,h28.2,hh2,hh5]
       ·rcases h19 with h19|h19
        ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h16.2,h17,h19,h21,h27,h30,hh0,hh1,hh2,hh5]
        ·exfalso;linarith only[h19.1,hh2]
      ·rcases h19 with h19|h19
       ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h19,h21,h30,h8,h9,hh0,hh1,hh2]
       ·exfalso;linarith only[h19.1,hh2]
    ·rcases lt_or_ge (u-z/2) (0) with hh3|hh3
     ·rcases h18 with h18|h18
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh6|hh6
       ·rcases h19 with h19|h19
        ·rcases h24 with h24|h24
         ·rcases lt_or_ge r (2) with hh9|hh9
          ·exfalso;linarith only[h10,h12.1,h16.1,h24,h3,h4,h8,hh3,hh9]
          ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
           ·exfalso;linarith only[h11.2,h6,hh10,hh9]
           ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh11|hh11
            ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h18,h24,h27,h6,h8,h9,hh0,hh11]
            ·rcases lt_or_ge (u-z/2) (-1) with hh12|hh12
             ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h13,h18,h24,h27,h6,h8,h9,hh0,hh11,hh12]
             ·rcases lt_or_ge k (1) with hh13|hh13
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·rcases h32 with h32|h32
                ·exfalso;linarith only[h32,hh12,hh6]
                ·exfalso;linarith only[bad,h11.1,h12.2,h15,h16.2,h2,h3,h32,h9,hh0,hh10,hh12,hh13,hh15]
               ·rcases h32 with h32|h32
                ·exfalso;linarith only[h32,hh12,hh6]
                ·exfalso;linarith only[bad,h1,h11.1,h12.1,h15,h16.2,h19,h32,h6,h9,hh0,hh10,hh15,hh3]
              ·rcases h32 with h32|h32
               ·exfalso;linarith only[h32,hh12,hh6]
               ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h15,h16.2,h19,h32,h6,hh0,hh10,hh13,hh3]
         ·rcases h32 with h32|h32
          ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h16.2,h19,h24,h27,h32,h6,h9,hh0,hh6]
          ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h16.2,h19,h24,h32,h6,h9,hh0,hh3]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·exfalso;linarith only[h11.2,h19.1,h6,hh8]
         ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh9|hh9
          ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h16.2,h18,h27,h6,h8,h9,hh0,hh9]
          ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
           ·exfalso;linarith only[bad,h0,h1,h12.1,h13,h16.2,h18,h27,h6,h8,h9,hh0,hh10,hh9]
           ·rcases lt_or_ge v (1) with hh11|hh11
            ·rcases h32 with h32|h32
             ·exfalso;linarith only[h32,hh10,hh6]
             ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h16.2,h19.2,h32,hh0,hh10,hh11,hh8]
            ·rcases h22 with h22|h22|h22
             ·exfalso;linarith only[h22,hh11]
             ·exfalso;linarith only[h18,h2,h22.2,h4,h9,hh11]
             ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h16.2,h19.2,h22,h27,h4,h6,hh0,hh3]
       ·exfalso;linarith only[h28.1,hh3,hh6]
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh6|hh6
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·exfalso;linarith only[h11.2,h12.1,h18,h6,hh3,hh7]
        ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh8|hh8
         ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h16.2,h18,h27,h4,h6,h9,hh0,hh8]
         ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
          ·exfalso;linarith only[bad,h0,h1,h12.1,h13,h16.2,h18,h27,h4,h6,h9,hh0,hh8,hh9]
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·rcases lt_or_ge k (1) with hh11|hh11
            ·rcases lt_or_ge i (1) with hh13|hh13
             ·rcases h32 with h32|h32
              ·exfalso;linarith only[h32,hh6,hh9]
              ·exfalso;linarith only[bad,h11.1,h12.2,h15,h16.2,h2,h3,h32,h9,hh0,hh11,hh13,hh7,hh9]
             ·rcases h32 with h32|h32
              ·exfalso;linarith only[h32,hh6,hh9]
              ·exfalso;linarith only[bad,h1,h11.1,h12.1,h15,h16.2,h32,h6,h9,hh0,hh10,hh13,hh3,hh7]
            ·rcases h32 with h32|h32
             ·exfalso;linarith only[h32,hh6,hh9]
             ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h15,h16.2,h32,h6,hh0,hh10,hh11,hh3,hh7]
           ·rcases h22 with h22|h22|h22
            ·exfalso;linarith only[h22,hh10]
            ·rcases lt_or_ge r (4) with hh12|hh12
             ·exfalso;linarith only[h12.1,h2,h22.1,h4,h9,hh10,hh12,hh3]
             ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h16.2,h22.2,h27,h4,h6,hh0,hh12,hh9]
            ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h16.2,h22,h27,h4,h6,h9,hh0,hh3]
       ·exfalso;linarith only[h28.1,hh3,hh6]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·exfalso;linarith only[h12.2,h2,h3,h9,hh2,hh3,hh5,hh6]
        ·rcases lt_or_ge k (0) with hh7|hh7
         ·exfalso;linarith only[h12.2,h2,h3,h4,h9,hh2,hh3,hh7]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·exfalso;linarith only[h14.2,hh3,hh8]
          ·rcases lt_or_ge (u-z/2) (1) with hh9|hh9
           ·rcases h33 with h33|h33|h33
            ·exfalso;linarith only[h12.1,h33,hh9]
            ·exfalso;linarith only[h12.2,h33,hh3]
            ·exfalso;linarith only[bad,h1,h12.1,h13,h16.2,h19,h33,h6,hh0,hh2,hh6,hh7,hh8,hh9]
           ·exfalso;linarith only[h12.2,h17,h3,h4,hh5,hh9]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exfalso;linarith only[h14.2,hh3,hh6]
        ·rcases lt_or_ge w (1) with hh7|hh7
         ·rcases h30 with h30|h30
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
           ·exfalso;linarith only[h28.2,hh3,hh9]
           ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h16.2,h19,h27,h30,h6,hh0,hh2,hh6,hh7,hh9]
          ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h16.2,h19,h30,h6,hh0,hh2,hh5,hh6,hh7]
         ·rcases h31 with h31|h31
          ·rcases h33 with h33|h33|h33
           ·rcases h23 with h23|h23|h23|h23
            ·exfalso;linarith only[h23,hh2]
            ·rcases lt_or_ge (u-z/2) (1) with hh12|hh12
             ·exfalso;linarith only[h12.1,h33,hh12]
             ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h16.2,h19,h23,h27,h31,h6,hh0,hh12]
            ·exfalso;linarith only[h23,hh7]
            ·exfalso;linarith only[bad,h1,h12.2,h13,h16.2,h19,h23,h27,h31,h4,h6,hh0,hh5,hh6]
           ·exfalso;linarith only[h12.2,h33,hh3]
           ·exfalso;linarith only[bad,h1,h12.2,h13,h16.2,h19,h31,h33,h6,hh0,hh2,hh5,hh6,hh7]
          ·rcases h30 with h30|h30
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
            ·exfalso;linarith only[h28.2,hh10,hh3]
            ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h16.2,h19,h27,h30,h31,hh0,hh10,hh6,hh7]
           ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h16.2,h19,h30,h31,h6,hh0,hh5,hh6,hh7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·exfalso;linarith only[h11.2,h19.1,h6,hh5]
       ·rcases h21 with h21|h21
        ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h16.2,h19.2,h21,h27,h4,hh0,hh3,hh5]
        ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h16.2,h19.2,h21,h27,h4,hh0,hh3,hh5]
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
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h26: 0≤ r+i-w ∨ 0≤ r+2*g+2*i-2*w-e ∨ 0≤ 8*r+8*g+10*i+4-10*w-4*e:=by clear * - ml;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  have h29: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h30: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h31: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exfalso;linarith only[h16,h27.2,hh1]
   ·rcases lt_or_ge (g/8) (2) with hh2|hh2
    ·rcases lt_or_ge (u/2) (1) with hh3|hh3
     ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h16,h18.1,h21,h28,h3,h5,h9,hh1,hh3]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·exfalso;linarith only[h11.2,h16,h20,h6,hh4]
      ·rcases lt_or_ge D (0) with hh6|hh6
       ·rcases lt_or_ge k (5) with hh7|hh7
        ·exfalso;linarith only[bad,h12.2,h13,h16,h18.2,h2,h20,h28,h3,h5,h9,hh1,hh3,hh6,hh7]
        ·rcases lt_or_ge r (9) with hh8|hh8
         ·rcases lt_or_ge u (4) with hh9|hh9
          ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h15,h18.1,h19,h20,h28,hh1,hh4,hh7,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh10|hh10
           ·exfalso;linarith only[h14.2,hh10,hh9]
           ·rcases lt_or_ge (u/4) (1) with hh11|hh11
            ·exfalso;linarith only[h13,h29.2,hh10,hh11,hh6]
            ·rcases h31 with h31|h31|h31|h31|h31
             ·exfalso;linarith only[bad,h0,h1,h15,h16,h19,h20,h24,h31,h5,h9,hh1]
             ·exfalso;linarith only[h20,h31,hh8]
             ·exfalso;linarith only[h31,hh9]
             ·rcases h26 with h26|h26|h26
              ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h18.2,h19,h21,h26,h28,h31,hh1,hh11,hh4,hh8]
              ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h18.2,h19,h20,h26,h28,h31,hh1,hh11,hh4,hh8]
              ·rcases lt_or_ge (u/2) (3) with hh14|hh14
               ·exfalso;linarith only[h14.2,h31,hh11,hh14]
               ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h18.2,h19,h20,h26,h28,hh1,hh14,hh4,hh6,hh8]
             ·rcases h30 with h30|h30
              ·exfalso;linarith only[h30,h31]
              ·rcases lt_or_ge (u/4) (2) with hh14|hh14
               ·exfalso;linarith only[h13,h31,hh10,hh14,hh6]
               ·rcases h26 with h26|h26|h26
                ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h18.2,h19,h21,h26,h27.2,h29.1,h30,h4,hh14,hh8]
                ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h18.2,h19,h20,h26,h29.1,h30,hh1,hh14,hh4,hh8]
                ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h18.2,h19,h20,h26,h29.1,h30,hh1,hh14,hh4,hh8]
         ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h24,h28,h5,h9,hh1,hh2,hh8]
       ·exfalso;linarith only[bad,h0,h1,h16,h19,h20,h24,h28,h5,h9,hh1,hh6]
    ·exfalso;linarith only[bad,h0,h1,h15,h17.1,h19,h20,h24,h27.2,h28,h5,h9,hh2]
  ·exfalso;linarith only[bad,h0,h1,h15,h16,h19,h21,h24,h27.2,h28,h5,h9]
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
  have bad: 0≤ -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exfalso;linarith only[h16,h29.2,hh1]
   ·exfalso;linarith only[bad,h0,h1,h10,h16,h20.2,h22,h24,h25,h3,h34,h5,h9,hh1]
  ·rcases h35 with h35|h35
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exfalso;linarith only[h16,h29.2,hh2]
    ·exfalso;linarith only[bad,h0,h1,h16,h19,h20.2,h24,h25,h34,h35,h5,h9,hh2]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exfalso;linarith only[h16,h29.2,hh2]
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·exfalso;linarith only[bad,h0,h1,h17.2,h19,h20.2,h25,h35,h5,h7,h9,hh2,hh3]
     ·exfalso;linarith only[bad,h0,h1,h17.1,h19,h20.2,h24,h25,h29.2,h34,h5,h7,h9,hh3]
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
  have bad: 0≤ -1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exfalso;linarith only[h16,h26.2,hh0]
  ·rcases lt_or_ge r (13) with hh1|hh1
   ·rcases lt_or_ge k (9) with hh2|hh2
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·rcases lt_or_ge k (5) with hh4|hh4
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·rcases lt_or_ge (u/2) (1) with hh7|hh7
        ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h16,h18.1,h20.1,h27,h3,h5,h9,hh0,hh7]
        ·rcases lt_or_ge i (1) with hh8|hh8
         ·exfalso;linarith only[bad,h10,h12.2,h13,h16,h18.2,h2,h20.1,h27,h3,h5,h9,hh0,hh4,hh7,hh8]
         ·rcases lt_or_ge w (10) with hh9|hh9
          ·exfalso;linarith only[bad,h1,h10,h12.2,h13,h16,h18.2,h19,h20.1,h27,h4,h9,hh0,hh7,hh8,hh9]
          ·exfalso;linarith only[bad,h12.1,h14.2,h15,h17.2,h18.1,h2,h27,h3,h5,h9,hh0,hh3,hh5,hh8,hh9]
       ·rcases lt_or_ge (u/4) (1) with hh6|hh6
        ·exfalso;linarith only[h14.1,h28.2,hh5,hh6]
        ·rcases lt_or_ge k (4) with hh8|hh8
         ·exfalso;linarith only[h10,h12.2,h14.1,h16,h18.2,h2,h20.1,h3,h4,h9,hh5,hh8]
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·exfalso;linarith only[h10,h12.2,h14.1,h16,h18.2,h2,h20.1,h3,h9,hh4,hh5,hh9]
          ·rcases lt_or_ge (u/2) (3) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
            ·rcases h30 with h30|h30|h30|h30|h30
             ·exfalso;linarith only[bad,h10,h11.2,h15,h16,h20.1,h21,h3,h30,h9,hh0,hh11,hh4,hh9]
             ·exfalso;linarith only[h10,h11.2,h12.1,h14.2,h18.1,h2,h20.1,h3,h30,h4,h6,h9,hh10,hh11]
             ·exfalso;linarith only[h14.1,h30,hh5]
             ·exfalso;linarith only[h14.2,h30,hh10,hh6]
             ·rcases lt_or_ge (u/4) (2) with hh13|hh13
              ·exfalso;linarith only[h10,h11.2,h12.1,h16,h18.1,h20.1,h30,h6,hh11,hh13,hh8]
              ·exfalso;linarith only[h14.2,h28.1,hh10,hh13]
            ·rcases h29 with h29|h29
             ·exfalso;linarith only[h11.1,h12.2,h18.2,h2,h29,h3,h4,h5,h9,hh11,hh4,hh6]
             ·exfalso;linarith only[bad,h11.1,h12.2,h13,h17.2,h18.2,h2,h29,h3,h5,h9,hh0,hh11,hh3,hh4,hh5,hh9]
           ·exfalso;linarith only[h12.2,h14.1,h18.2,h2,h21,h3,h4,h9,hh10,hh4]
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge u (5) with hh7|hh7
        ·rcases lt_or_ge r (7) with hh8|hh8
         ·exfalso;linarith only[h10,h12.1,h16,h18.1,h20.1,hh4,hh7,hh8]
         ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
          ·rcases lt_or_ge (u/2) (2) with hh10|hh10
           ·exfalso;linarith only[h10,h11.2,h12.1,h14.2,h16,h18.1,h20.1,h6,hh10,hh4,hh9]
           ·rcases lt_or_ge (u/4) (1) with hh11|hh11
            ·exfalso;linarith only[h14.1,h28.2,hh10,hh11]
            ·rcases h29 with h29|h29
             ·exfalso;linarith only[h29,hh11,hh7]
             ·exfalso;linarith only[bad,h0,h1,h11.2,h12.1,h13,h17.2,h18.1,h23,h29,h9,hh0,hh10,hh3,hh7,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh10|hh10
           ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h14.2,h15,h17.2,h18.1,h19,h23,h27,hh0,hh10,hh3,hh4,hh9]
           ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h13,h17.2,h18.1,h19,h27,h5,h9,hh0,hh10,hh3,hh7,hh9]
        ·rcases lt_or_ge (u/4) (1) with hh8|hh8
         ·exfalso;linarith only[h28.2,hh7,hh8]
         ·rcases lt_or_ge r (6) with hh9|hh9
          ·rcases lt_or_ge (u/2) (3) with hh10|hh10
           ·exfalso;linarith only[h10,h12.1,h14.2,h16,h18.1,h20.1,hh10,hh4,hh9]
           ·exfalso;linarith only[bad,h1,h10,h12.2,h13,h14.1,h16,h18.2,h20.1,h21,h27,h3,h5,hh0,hh10,hh9]
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·rcases lt_or_ge k (6) with hh11|hh11
            ·exfalso;linarith only[h12.2,h18.2,h2,h3,h9,hh10,hh11,hh7,hh9]
            ·rcases lt_or_ge y (0) with hh12|hh12
             ·rcases h30 with h30|h30|h30|h30|h30
              ·exfalso;linarith only[h30,hh12]
              ·exfalso;linarith only[h17.2,h30,hh3]
              ·exfalso;linarith only[h30,hh7]
              ·rcases lt_or_ge (u/2) (3) with hh14|hh14
               ·exfalso;linarith only[h14.2,h30,hh14,hh8]
               ·rcases lt_or_ge k (7) with hh15|hh15
                ·exfalso;linarith only[h12.2,h14.1,h17.2,h18.2,h22,h5,hh10,hh14,hh15,hh3,hh9]
                ·rcases lt_or_ge u (7) with hh16|hh16
                 ·exfalso;linarith only[bad,h0,h1,h12.1,h13,h17.2,h18.1,h19,h23,h27,hh0,hh14,hh15,hh16,hh3,hh9]
                 ·exfalso;linarith only[h12.2,h17.2,h18.2,h22,h5,hh10,hh16,hh2,hh3,hh9]
              ·rcases lt_or_ge (u/4) (2) with hh14|hh14
               ·exfalso;linarith only[h30,hh14,hh7]
               ·exfalso;linarith only[h12.2,h17.2,h18.2,h21,h22,h28.1,h3,h5,hh10,hh14,hh2,hh3]
             ·rcases lt_or_ge (u/2) (3) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h17.2,h18.1,h19,h20.1,h23,hh0,hh11,hh12,hh13,hh3]
              ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h14.1,h17.2,h18.2,h19,h22,h23,hh0,hh12,hh13,hh3,hh9]
           ·rcases h30 with h30|h30|h30|h30|h30
            ·exfalso;linarith only[bad,h1,h15,h17.2,h19,h22,h30,h5,h9,hh0,hh10,hh3,hh9]
            ·exfalso;linarith only[h17.2,h30,hh3]
            ·exfalso;linarith only[h30,hh7]
            ·rcases lt_or_ge (u/2) (3) with hh12|hh12
             ·exfalso;linarith only[h14.2,h30,hh12,hh8]
             ·rcases lt_or_ge k (6) with hh13|hh13
              ·exfalso;linarith only[h12.2,h14.1,h17.2,h18.2,h22,h3,h4,h5,hh12,hh13,hh3,hh9]
              ·exfalso;linarith only[bad,h1,h12.2,h13,h17.2,h18.2,h19,h22,h23,h27,hh0,hh10,hh12,hh13,hh3,hh9]
            ·rcases lt_or_ge (u/4) (2) with hh12|hh12
             ·exfalso;linarith only[h30,hh12,hh7]
             ·exfalso;linarith only[bad,h1,h12.2,h15,h17.2,h18.2,h19,h21,h22,h27,h28.1,h5,hh0,hh10,hh12,hh3]
       ·rcases lt_or_ge (u/4) (1) with hh6|hh6
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h17.2,h18.1,h19,h20.1,h23.1,h27,h28.2,hh0,hh3,hh4,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h16,h18.1,h19,h20.1,h23.1,h27,h28.2,h9,hh0,hh6,hh7]
        ·rcases lt_or_ge (u/4) (2) with hh7|hh7
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·exfalso;linarith only[h14.2,h28.1,hh6,hh8]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·rcases lt_or_ge r (6) with hh10|hh10
            ·exfalso;linarith only[h16,h20.1,h21,h23.1,h3,h4,hh10]
            ·rcases lt_or_ge k (6) with hh11|hh11
             ·rcases lt_or_ge i (1) with hh12|hh12
              ·rcases h29 with h29|h29
               ·exfalso;linarith only[h12.2,h16,h18.2,h2,h20.1,h23.1,h29,h3,h9,hh11,hh12,hh6]
               ·exfalso;linarith only[bad,h11.2,h12.2,h13,h16,h18.2,h2,h20.1,h23.1,h29,h3,h9,hh0,hh11,hh12,hh8,hh9]
              ·rcases h30 with h30|h30|h30|h30|h30
               ·exfalso;linarith only[bad,h1,h15,h17.2,h19,h20.2,h23.2,h30,h4,hh0,hh10,hh12,hh3,hh4]
               ·exfalso;linarith only[h17.2,h30,hh3]
               ·exfalso;linarith only[h14.1,h30,hh8]
               ·exfalso;linarith only[h12.2,h17.2,h18.2,h20.2,h23.2,h30,hh10,hh11,hh3,hh6]
               ·exfalso;linarith only[bad,h1,h11.2,h12.1,h13,h16,h18.1,h20.1,h23.1,h27,h30,h4,hh0,hh12,hh4,hh7,hh8,hh9]
             ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
              ·exfalso;linarith only[h11.2,h6,hh10,hh12]
              ·rcases lt_or_ge (u/2) (3) with hh13|hh13
               ·rcases lt_or_ge r (7) with hh14|hh14
                ·exfalso;linarith only[h12.1,h14.2,h16,h18.1,h20.1,h23.1,hh11,hh13,hh14]
                ·rcases h30 with h30|h30|h30|h30|h30
                 ·exfalso;linarith only[bad,h0,h1,h11.2,h12.1,h14.2,h15,h17.2,h18.1,h20.1,h23.1,h30,h9,hh0,hh13,hh14,hh3,hh9]
                 ·exfalso;linarith only[h17.2,h30,hh3]
                 ·exfalso;linarith only[h14.1,h30,hh8]
                 ·exfalso;linarith only[h14.2,h30,hh13,hh6]
                 ·exfalso;linarith only[h11.2,h12.1,h16,h18.1,h20.1,h23.1,h30,h6,hh11,hh7,hh9]
               ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h14.1,h17.2,h18.2,h19,h20.2,h23.2,h27,hh0,hh10,hh12,hh13,hh3]
           ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h14.1,h17.2,h18.2,h19,h20.2,h23.2,h27,h5,hh0,hh3,hh8,hh9]
         ·exfalso;linarith only[bad,h1,h12.2,h15,h17.2,h18.2,h21,h22,h27,h28.1,h3,h5,hh0,hh2,hh3,hh7]
     ·exfalso;linarith only[h10,h17.1,h2,h20.1,h3,h4,h9,hh1,hh2,hh3]
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge (u/2) (4) with hh4|hh4
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h17.2,h18.1,h19,h21,h23,h27,hh0,hh2,hh4,hh5]
       ·exfalso;linarith only[h10,h12.1,h14.2,h17.1,h18.1,h20.1,hh1,hh2,hh4,hh5]
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h14.1,h17.2,h18.2,h19,h21,h22,h27,h5,hh0,hh4,hh6]
       ·rcases lt_or_ge r (11) with hh8|hh8
        ·exfalso;linarith only[h10,h17.1,h20.1,h21,h3,h4,hh6,hh8]
        ·rcases lt_or_ge (g/16) (1) with hh9|hh9
         ·exfalso;linarith only[h17.1,h26.2,hh6,hh9]
         ·rcases lt_or_ge k (11) with hh10|hh10
          ·exfalso;linarith only[bad,h10,h15,h17.1,h2,h20.1,h27,h3,h5,h9,hh10,hh6,hh8,hh9]
          ·rcases lt_or_ge ((r-e)/2) (6) with hh11|hh11
           ·rcases lt_or_ge g (17) with hh12|hh12
            ·exfalso;linarith only[bad,h0,h1,h11.2,h15,h22,h23,h27,hh10,hh11,hh12,hh8,hh9]
            ·exfalso;linarith only[bad,h1,h10,h11.2,h15,h20.1,h21,h27,h3,h6,hh10,hh11,hh12,hh9]
           ·rcases lt_or_ge (g/8) (3) with hh12|hh12
            ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h19,h22,h27,h5,h9,hh11,hh12,hh9]
            ·exfalso;linarith only[h10,h17.1,h20.1,h21,h3,h4,hh1,hh12]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h20.2,h21,h23.2,h27,hh0,hh2,hh4]
      ·rcases lt_or_ge (g/16) (1) with hh5|hh5
       ·exfalso;linarith only[h17.1,h26.2,hh4,hh5]
       ·rcases lt_or_ge (g/8) (3) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (6) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h11.2,h15,h17.1,h20.1,h21,h22,h23.1,h27,h9,hh4,hh5,hh7]
         ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h19,h20.2,h23.2,h27,h5,h9,hh5,hh6,hh7]
        ·exfalso;linarith only[h17.1,h20.1,h21,h23.1,h3,h4,hh1,hh6]
   ·rcases lt_or_ge k (8) with hh2|hh2
    ·exfalso;linarith only[bad,h0,h10,h15,h2,h20.1,h27,h3,h5,h9,hh0,hh1,hh2]
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
      ·rcases lt_or_ge g (17) with hh6|hh6
       ·rcases lt_or_ge (g/8) (2) with hh8|hh8
        ·exfalso;linarith only[bad,h0,h1,h11.2,h15,h17.2,h19,h22,h27,h9,hh0,hh1,hh5,hh8]
        ·rcases lt_or_ge (g/16) (1) with hh9|hh9
         ·exfalso;linarith only[h17.1,h26.2,hh8,hh9]
         ·exfalso;linarith only[bad,h0,h1,h11.2,h15,h22,h23,h27,h9,hh1,hh5,hh6,hh9]
       ·rcases lt_or_ge (g/8) (3) with hh7|hh7
        ·exfalso;linarith only[h17.2,hh6,hh7]
        ·exfalso;linarith only[h10,h11.2,h17.1,h20.1,h21,h3,h4,h6,hh5,hh7]
      ·rcases lt_or_ge k (11) with hh6|hh6
       ·rcases lt_or_ge (g/16) (1) with hh8|hh8
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h19,h22,h27,h5,h9,hh0,hh5,hh9]
         ·exfalso;linarith only[h17.1,h26.2,hh8,hh9]
        ·exfalso;linarith only[bad,h0,h10,h11.1,h15,h2,h20.1,h27,h3,h5,h9,hh5,hh6,hh8]
       ·rcases lt_or_ge w (22) with hh8|hh8
        ·rcases lt_or_ge (g/16) (1) with hh9|hh9
         ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h19,h23,h26.2,h27,hh5,hh6,hh8,hh9]
         ·exfalso;linarith only[bad,h0,h1,h10,h11.1,h15,h19,h20.1,h27,h9,hh5,hh6,hh8,hh9]
        ·rcases lt_or_ge k (12) with hh9|hh9
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h22,h26.2,h27,h5,h9,hh10,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·exfalso;linarith only[h17.1,h26.2,hh10,hh11]
           ·exfalso;linarith only[bad,h0,h10,h11.1,h15,h2,h20.1,h27,h3,h5,h9,hh11,hh5,hh9]
         ·rcases lt_or_ge (u/4) (3) with hh10|hh10
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h22,h26.2,h27,h9,hh11,hh8,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh12|hh12
            ·exfalso;linarith only[h17.1,h26.2,hh11,hh12]
            ·exfalso;linarith only[bad,h0,h1,h10,h11.1,h12.1,h15,h18.1,h20.1,h27,h28.2,h3,h5,h9,hh10,hh12,hh5]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h18.2,h19,h22,h23,h26.2,h27,h28.1,hh10,hh11,hh5]
           ·rcases lt_or_ge (g/8) (3) with hh12|hh12
            ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h19,h22,h27,h5,h9,hh11,hh12,hh5]
            ·rcases lt_or_ge (u/4) (5) with hh13|hh13
             ·rcases lt_or_ge g (29) with hh14|hh14
              ·rcases lt_or_ge (g/8) (4) with hh15|hh15
               ·rcases lt_or_ge u (17) with hh17|hh17
                ·rcases lt_or_ge (u/2) (8) with hh18|hh18
                 ·rcases lt_or_ge w (32) with hh19|hh19
                  ·rcases lt_or_ge k (16) with hh20|hh20
                   ·exfalso;linarith only[bad,h10,h15,h17.1,h2,h20.1,h27,h3,h5,h9,hh11,hh12,hh19,hh20]
                   ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h18.1,h19,h20.1,h23,h27,hh11,hh18,hh19,hh20]
                  ·exfalso;linarith only[bad,h0,h12.1,h14.2,h15,h17.2,h18.1,h2,h27,h3,h5,h9,hh11,hh15,hh18,hh19]
                 ·rcases lt_or_ge (u/4) (4) with hh19|hh19
                  ·exfalso;linarith only[h14.1,h28.2,hh18,hh19]
                  ·rcases h29 with h29|h29
                   ·exfalso;linarith only[h29,hh17,hh19]
                   ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h13,h18.1,h20.1,h21,h29,h3,h5,h9,hh11,hh17,hh18]
                ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h17.2,h18.2,h19,h21,h22,h27,h5,hh11,hh15,hh17]
               ·exfalso;linarith only[h17.1,hh14,hh15]
              ·rcases lt_or_ge (g/8) (4) with hh15|hh15
               ·exfalso;linarith only[h17.2,hh14,hh15]
               ·rcases lt_or_ge ((r-e)/2) (12) with hh16|hh16
                ·exfalso;linarith only[bad,h10,h11.2,h12.1,h15,h17.1,h18.1,h2,h20.1,h26.2,h27,h28.2,h3,h6,h9,hh13,hh15,hh16]
                ·exfalso;linarith only[bad,h0,h1,h10,h11.1,h12.1,h15,h18.1,h20.1,h26.2,h27,h28.2,h3,h5,h9,hh13,hh16]
             ·rcases lt_or_ge ((r-e)/2) (10) with hh14|hh14
              ·exfalso;linarith only[bad,h1,h10,h11.2,h12.2,h15,h18.2,h20.1,h21,h22,h27,h28.1,h3,h6,hh11,hh13,hh14]
              ·rcases lt_or_ge (g/8) (4) with hh15|hh15
               ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h17.2,h18.2,h19,h22,h23,h27,h28.1,hh11,hh13,hh14,hh15]
               ·rcases lt_or_ge D (0) with hh16|hh16
                ·rcases lt_or_ge (u/4) (6) with hh17|hh17
                 ·rcases lt_or_ge (u/2) (11) with hh19|hh19
                  ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                   ·exfalso;linarith only[h17.1,h26.2,hh15,hh20]
                   ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h18.1,h20.1,h21,h27,h3,h5,h9,hh19,hh20]
                  ·rcases lt_or_ge (g/8) (5) with hh20|hh20
                   ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h17.2,h18.2,h19,h21,h22,h26.2,h27,h5,hh16,hh19,hh20]
                   ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h15,h17.1,h18.1,h20.1,h26.2,h27,h28.2,h3,h5,h9,hh17,hh20]
                 ·rcases lt_or_ge (u/2) (12) with hh18|hh18
                  ·exfalso;linarith only[h14.2,h28.1,hh17,hh18]
                  ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                   ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h18.2,h19,h21,h22,h26.2,h27,h5,hh16,hh18,hh19]
                   ·rcases lt_or_ge (u/2) (16) with hh22|hh22
                    ·rcases lt_or_ge (g/8) (6) with hh23|hh23
                     ·exfalso;linarith only[bad,h0,h1,h10,h15,h17.2,h20.1,h21,h27,h3,h5,h9,hh19,hh23]
                     ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h17.1,h18.1,h20.1,h26.2,h27,h3,h5,h9,hh22,hh23]
                    ·rcases lt_or_ge (g/8) (7) with hh23|hh23
                     ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h17.2,h18.2,h19,h21,h22,h26.2,h27,h5,hh16,hh22,hh23]
                     ·exfalso;linarith only[bad,h0,h1,h10,h15,h17.1,h20.1,h21,h26.2,h27,h3,h5,h9,hh23]
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·exfalso;linarith only[h17.1,h26.2,hh15,hh19]
                 ·exfalso;linarith only[bad,h0,h1,h10,h20.1,h21,h26.2,h27,h3,h5,h9,hh16,hh19]
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h18.1,h19,h20.1,h23.1,h27,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
       ·rcases lt_or_ge (u/4) (2) with hh6|hh6
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h17.2,h18.2,h19,h20.2,h23.2,h26.2,h27,h4,h9,hh1,hh4,hh7]
         ·exfalso;linarith only[bad,h11.2,h12.1,h15,h17.1,h18.1,h2,h20.1,h23.1,h26.2,h27,h28.2,h3,h6,h9,hh5,hh6,hh7]
        ·rcases lt_or_ge w (21) with hh7|hh7
         ·rcases lt_or_ge (u/2) (4) with hh8|hh8
          ·exfalso;linarith only[h14.2,h28.1,hh6,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h18.2,h19,h20.2,h23.2,h26.2,h27,h4,h9,hh1,hh8,hh9]
           ·exfalso;linarith only[bad,h0,h1,h11.2,h15,h19,h20.1,h23.1,h27,h9,hh1,hh5,hh7,hh9]
         ·rcases lt_or_ge u (13) with hh8|hh8
          ·rcases lt_or_ge (g/8) (3) with hh9|hh9
           ·exfalso;linarith only[h17.2,h20.2,h23.2,hh1,hh7,hh9]
           ·exfalso;linarith only[h11.2,h12.1,h17.1,h18.1,h2,h20.1,h23.1,h3,h4,h6,h9,hh5,hh8,hh9]
          ·rcases lt_or_ge (g/8) (3) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h17.2,h18.2,h19,h20.2,h21,h23.2,h26.2,h27,hh1,hh8,hh9]
           ·exfalso;linarith only[h11.2,h17.1,h20.1,h22,h23.1,h3,h4,h6,hh5,hh9]
       ·rcases lt_or_ge (u/4) (2) with hh6|hh6
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h18.2,h19,h20.2,h23.2,h26.2,h27,h5,h9,hh4,hh5,hh7]
         ·exfalso;linarith only[bad,h0,h1,h11.1,h12.1,h15,h18.1,h20.1,h23.1,h27,h28.2,h3,h5,h9,hh5,hh6,hh7]
        ·rcases lt_or_ge (g/8) (3) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h17.2,h18.2,h19,h20.2,h23.2,h26.2,h27,h28.1,h5,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·exfalso;linarith only[h17.1,h26.2,hh7,hh8]
          ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
           ·rcases lt_or_ge (g/8) (4) with hh10|hh10
            ·rcases lt_or_ge u (17) with hh11|hh11
             ·rcases lt_or_ge r (17) with hh13|hh13
              ·exfalso;linarith only[bad,h12.1,h15,h17.1,h18.1,h2,h20.1,h23.1,h27,h3,h5,h9,hh11,hh13,hh7,hh8]
              ·rcases h29 with h29|h29
               ·rcases lt_or_ge (u/4) (4) with hh15|hh15
                ·rcases lt_or_ge r (18) with hh16|hh16
                 ·exfalso;linarith only[bad,h12.1,h15,h17.1,h18.1,h2,h20.1,h23.1,h27,h28.2,h3,h5,h9,hh15,hh16,hh7,hh8]
                 ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h20.2,h23.2,h27,h5,h9,hh10,hh16,hh8]
                ·exfalso;linarith only[h29,hh11,hh15]
               ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h19,h20.2,h23.2,h29,h5,h9,hh10,hh13,hh8]
             ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h17.2,h18.2,h19,h21,h22,h27,h5,hh10,hh11,hh8]
            ·exfalso;linarith only[h11.2,h17.1,h20.1,h22,h23.1,h3,h4,h6,hh10,hh9]
           ·rcases lt_or_ge (g/8) (4) with hh10|hh10
            ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h19,h20.2,h23.2,h27,h5,h9,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/16) (2) with hh11|hh11
             ·exfalso;linarith only[h17.1,h26.2,hh10,hh11]
             ·rcases lt_or_ge (g/8) (6) with hh14|hh14
              ·exfalso;linarith only[bad,h0,h1,h15,h17.2,h20.1,h21,h22,h23.1,h27,h5,h9,hh11,hh14]
              ·rcases lt_or_ge r (33) with hh15|hh15
               ·exfalso;linarith only[bad,h1,h15,h17.1,h20.1,h21,h23.1,h26.2,h27,h3,h5,h9,hh14,hh15]
               ·rcases lt_or_ge k (33) with hh17|hh17
                ·exfalso;linarith only[bad,h0,h15,h2,h20.1,h23.1,h26.2,h27,h3,h5,h9,hh15,hh17]
                ·rcases lt_or_ge g (49) with hh18|hh18
                 ·exfalso;linarith only[bad,h0,h1,h15,h19,h20.2,h23.2,h26.2,h27,h9,hh15,hh17,hh18]
                 ·rcases lt_or_ge (g/8) (7) with hh19|hh19
                  ·exfalso;linarith only[h17.2,hh18,hh19]
                  ·exfalso;linarith only[bad,h0,h1,h15,h17.1,h20.1,h21,h22,h23.1,h26.2,h27,h5,h9,hh19]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTU3lo70

section ProofsTZ3high70
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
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
  ·exfalso;linarith only[h10,h30.2,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·exfalso;linarith only[h11.2,h6,h7,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exfalso;linarith only[h16.1,h26.2,hh2]
    ·rcases h18 with h18|h18
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h1,h16.2,h17,h18,h21,h27,h8,h9,hh0,hh2,hh5]
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases h29 with h29|h29
          ·exfalso;linarith only[h29,hh5]
          ·rcases h24 with h24|h24
           ·rcases lt_or_ge (u-z/2) (0) with hh10|hh10
            ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
             ·exfalso;linarith only[h10,h11.2,h12.1,h16.1,h24,h29,h3,h6,h8,hh10,hh11]
             ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h21,h27,h3,h6,h9,hh0,hh11,hh2,hh7]
            ·exfalso;linarith only[h11.1,h12.2,h2,h29,h3,h9,hh1,hh10,hh5,hh7]
           ·exfalso;linarith only[h11.1,h2,h24,h29,h3,h9,hh1,hh5,hh7]
         ·rcases h19 with h19|h19
          ·exfalso;linarith only[bad,h0,h1,h12.1,h16.2,h19,h21,h27,h6,h9,hh0,hh2,hh6,hh7]
          ·exfalso;linarith only[bad,h0,h1,h16.2,h19.1,h19.2,h21,h27,h6,h9,hh0,hh2,hh7]
        ·rcases h19 with h19|h19
         ·exfalso;linarith only[bad,h0,h1,h12.2,h16.2,h17,h19,h21,h27,h6,h9,hh0,hh2,hh6]
         ·exfalso;linarith only[bad,h0,h1,h12.2,h16.2,h19.1,h19.2,h21,h27,h4,h6,hh0,hh2,hh6]
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
       ·rcases h29 with h29|h29
        ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.2,h18,h21,h27,h29,h8,h9,hh0,hh2,hh5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exfalso;linarith only[h11.2,h12.1,h14.2,h18,h29,h3,h6,h8,hh5,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h16.2,h21,h27,h8,h9,hh0,hh2,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·rcases h24 with h24|h24
            ·rcases lt_or_ge (u-z/2) (-1) with hh12|hh12
             ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h16.2,h24,h27,h6,h8,h9,hh0,hh13,hh2]
              ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h13,h16.2,h24,h27,h6,h8,h9,hh0,hh12,hh13,hh2]
             ·exfalso;linarith only[h12.2,h2,h29,h3,h9,hh10,hh12,hh8]
            ·exfalso;linarith only[h2,h24,h29,h3,h9,hh10,hh8]
           ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.2,h21,h27,h29,h6,h9,hh0,hh10,hh2,hh5]
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·exfalso;linarith only[bad,h0,h1,h16.2,h17,h18,h21,h27,h8,h9,hh0,hh2,hh6]
        ·rcases h28 with h28|h28|h28
         ·rcases h19 with h19|h19
          ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h14.1,h16.2,h19,h27,h28,hh0,hh1,hh2,hh5,hh6]
          ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h14.1,h16.2,h19.1,h19.2,h27,h6,h9,hh0,hh2,hh5]
         ·exfalso;linarith only[bad,h1,h11.1,h12.2,h13,h16.2,h21,h27,h28,h3,h6,h9,hh0,hh1,hh2,hh5]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·exfalso;linarith only[h28,h30.2,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·rcases h23 with h23|h23|h23|h23
            ·exfalso;linarith only[h11.1,h23,hh1,hh6]
            ·exfalso;linarith only[bad,h1,h12.2,h13,h14.1,h16.2,h23,h27,h3,h6,h9,hh2,hh5,hh8,hh9]
            ·exfalso;linarith only[h11.1,h12.2,h14.1,h23,hh1,hh5,hh6,hh9]
            ·exfalso;linarith only[bad,h1,h16.2,h17,h21,h23,h27,h3,h6,h9,hh2,hh8,hh9]
           ·rcases h29 with h29|h29
            ·exfalso;linarith only[h29,hh6]
            ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h1,h12.1,h16.2,h21,h27,h29,h6,h9,hh11,hh2,hh8,hh9]
             ·exfalso;linarith only[bad,h0,h1,h12.2,h16.2,h17,h21,h27,h29,h6,h9,hh11,hh2,hh8]
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h1,h16.2,h17,h21,h27,h7,h8,h9,hh0,hh2,hh5]
       ·rcases h29 with h29|h29
        ·exfalso;linarith only[h29,hh5]
        ·rcases lt_or_ge D (0) with hh8|hh8
         ·exfalso;linarith only[bad,h0,h1,h16.2,h17,h21,h27,h29,h6,h9,hh0,hh2,hh8]
         ·rcases h28 with h28|h28|h28
          ·rcases lt_or_ge D (1) with hh10|hh10
           ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h21,h27,h28,h29,hh0,hh1,hh10,hh2,hh5]
           ·rcases lt_or_ge k (1) with hh12|hh12
            ·rcases lt_or_ge (u-z/2) (0) with hh13|hh13
             ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
              ·exfalso;linarith only[h11.2,h12.1,h18,h6,hh13,hh14]
              ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h21,h27,h28,h6,h8,h9,hh0,hh14,hh2]
             ·exfalso;linarith only[h11.1,h12.2,h28,hh1,hh12,hh13,hh5]
            ·exfalso;linarith only[bad,h0,h1,h11.1,h16.2,h27,h28,h29,h6,hh0,hh1,hh10,hh12,hh2]
          ·exfalso;linarith only[h28,h29,h3]
          ·rcases lt_or_ge (a/2) (1) with hh10|hh10
           ·exfalso;linarith only[h28,h30.2,hh10]
           ·rcases lt_or_ge ((u-z/2)/2) (0) with hh11|hh11
            ·rcases h24 with h24|h24
             ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.1,h21,h24,h27,h28,h3,h6,h9,hh10,hh11,hh2]
             ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.2,h21,h24,h27,h3,h6,h9,hh10,hh11,hh2]
            ·rcases lt_or_ge k (1) with hh12|hh12
             ·exfalso;linarith only[h11.1,h12.2,h14.1,h2,h29,h3,h9,hh1,hh11,hh12,hh5]
             ·rcases lt_or_ge (u-z/2) (1) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h12.1,h16.2,h27,h29,h6,h9,hh10,hh12,hh13,hh2,hh8]
              ·exfalso;linarith only[bad,h0,h1,h12.2,h16.2,h17,h27,h29,h6,h9,hh10,hh13,hh2,hh8]
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
       ·rcases lt_or_ge r (5) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exfalso;linarith only[h11.2,h12.1,h14.2,h18,h6,hh5,hh7]
         ·rcases lt_or_ge r (3) with hh8|hh8
          ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h16.2,h21,h27,h8,h9,hh0,hh2,hh7,hh8]
          ·rcases h28 with h28|h28|h28
           ·rcases h24 with h24|h24
            ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh11|hh11
             ·exfalso;linarith only[h12.1,h14.2,h18,hh11,hh6]
             ·rcases lt_or_ge (u-z/2) (-1) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h13,h16.2,h24,h27,h6,h8,h9,hh0,hh11,hh13,hh2]
              ·rcases h29 with h29|h29
               ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h16.2,h27,h28,h29,h9,hh0,hh13,hh2,hh8]
               ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h16.2,h27,h28,h29,h6,hh0,hh13,hh2,hh8]
            ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.2,h21,h24,h27,h28,h6,h9,hh0,hh2,hh5]
           ·exfalso;linarith only[bad,h1,h15,h16.2,h18,h27,h28,h3,h6,h9,hh0,hh2,hh8]
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·exfalso;linarith only[h28,h30.2,hh10]
            ·rcases h24 with h24|h24
             ·rcases h29 with h29|h29
              ·exfalso;linarith only[bad,h0,h1,h16.2,h21,h24,h27,h28,h29,h3,h9,hh10,hh2,hh8]
              ·rcases lt_or_ge k (1) with hh13|hh13
               ·exfalso;linarith only[h16.1,h2,h24,h28,h29,h3,h9,hh13]
               ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h16.2,h21,h27,h29,h6,hh10,hh13,hh2,hh5,hh6]
             ·rcases lt_or_ge ((r-e)/2) (2) with hh12|hh12
              ·exfalso;linarith only[h11.2,h12.1,h14.2,h24,h6,hh12,hh5]
              ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h16.2,h24,h27,h3,h9,hh10,hh12,hh2,hh6]
        ·exfalso;linarith only[bad,h0,h1,h15,h16.2,h27,h3,h6,h8,h9,hh0,hh2,hh6]
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·exfalso;linarith only[bad,h0,h1,h16.2,h17,h18,h21,h27,h8,h9,hh0,hh2,hh6]
        ·rcases h29 with h29|h29
         ·exfalso;linarith only[h29,hh6]
         ·rcases h28 with h28|h28|h28
          ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h14.1,h16.2,h27,h28,h29,hh0,hh1,hh2,hh5,hh6]
          ·exfalso;linarith only[h28,h29,h3]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·exfalso;linarith only[h28,h30.2,hh9]
           ·rcases lt_or_ge k (1) with hh10|hh10
            ·exfalso;linarith only[h11.1,h12.2,h14.1,h2,h29,h3,h9,hh1,hh10,hh5,hh6]
            ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h1,h12.1,h16.2,h21,h27,h29,h6,h9,hh10,hh11,hh2,hh9]
             ·exfalso;linarith only[bad,h0,h1,h12.2,h16.2,h17,h21,h27,h29,h6,h9,hh11,hh2,hh9]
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
   ·exfalso;linarith only[h10,h32.2,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exfalso;linarith only[h16,h27.2,hh2]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
     ·exfalso;linarith only[h11.2,h16,h20,h6,hh3]
     ·rcases lt_or_ge k (4) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h1,h15,h16,h21,h28,h3,h6,h9,hh1,hh2,hh4]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge w (8) with hh6|hh6
        ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h21,h28,h6,h9,hh1,hh2,hh3,hh4,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·rcases lt_or_ge r (9) with hh10|hh10
          ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h20,h21,h28,h3,h9,hh1,hh10,hh2,hh3]
          ·rcases lt_or_ge e (1) with hh11|hh11
           ·exfalso;linarith only[bad,h0,h1,h15,h20,h21,h28,h3,h9,hh1,hh10,hh11,hh2]
           ·rcases lt_or_ge u (2) with hh12|hh12
            ·exfalso;linarith only[bad,h0,h1,h12.1,h15,h17.2,h18.1,h28,h6,h9,hh1,hh12,hh2,hh4,hh6,hh8]
            ·rcases lt_or_ge (u/2) (1) with hh13|hh13
             ·exfalso;linarith only[h14.2,hh12,hh13]
             ·rcases h23 with h23|h23
              ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h17.2,h18.2,h23,h28,h3,h6,h9,hh1,hh10,hh13,hh2,hh8]
              ·rcases h29 with h29|h29|h29|h29|h29
               ·exfalso;linarith only[h29,hh11]
               ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h17.2,h18.2,h23.2,h28,h29,h6,h9,hh1,hh10,hh12,hh13,hh2,hh8]
               ·exfalso;linarith only[h29,hh5]
               ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h15,h17.2,h18.2,h28,h29,h6,h9,hh1,hh10,hh13,hh2,hh8]
               ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h15,h17.2,h18.2,h23.2,h29,h3,h32.2,h6,h9,hh10,hh13,hh2,hh8]
         ·exfalso;linarith only[bad,h0,h1,h15,h17.1,h20,h21,h27.2,h28,h3,h6,h9,hh1,hh8]
       ·exfalso;linarith only[bad,h1,h11.1,h15,h20,h28,h3,h6,h9,hh1,hh2,hh3,hh4,hh5]
  ·exfalso;linarith only[bad,h0,h1,h10,h15,h16,h21,h27.2,h28,h3,h32.2,h6,h8,h9]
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
  ·exfalso;linarith only[h10,h36.2,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exfalso;linarith only[h16,h29.2,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·exfalso;linarith only[h11.2,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases lt_or_ge (D/2) (2) with hh5|hh5
       ·exfalso;linarith only[bad,h16,h20.1,h25,h3,h30,h37.2,h4,h6,h9,hh0,hh1,hh4,hh5]
       ·rcases h35 with h35|h35|h35
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exfalso;linarith only[h17.2,h35,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·exfalso;linarith only[h17.1,h29.2,hh7,hh8]
          ·rcases lt_or_ge D (16) with hh10|hh10
           ·rcases lt_or_ge r (1) with hh14|hh14
            ·rcases lt_or_ge (g/8) (4) with hh15|hh15
             ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h25,h3,h30,h8,h9,hh0,hh14,hh15,hh2,hh8]
             ·exfalso;linarith only[h17.1,h25,h3,h4,hh10,hh14,hh15]
            ·rcases lt_or_ge i (1) with hh15|hh15
             ·exfalso;linarith only[h2,h20.1,h3,h9,hh14,hh15,hh4]
             ·rcases lt_or_ge k (0) with hh16|hh16
              ·exfalso;linarith only[h2,h20.1,h3,h4,h9,hh14,hh16]
              ·rcases lt_or_ge ((r-e)/2) (1) with hh19|hh19
               ·rcases lt_or_ge g (28) with hh20|hh20
                ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h30,h4,h6,hh0,hh15,hh16,hh19,hh20,hh8]
                ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                 ·exfalso;linarith only[h17.2,hh20,hh21]
                 ·rcases lt_or_ge (D/2) (8) with hh22|hh22
                  ·exfalso;linarith only[h11.2,h17.1,h25,h3,h37.2,h4,h6,hh19,hh21,hh22]
                  ·exfalso;linarith only[h37.1,hh10,hh22]
               ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh19,hh4,hh8]
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·exfalso;linarith only[bad,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh10,hh11,hh2,hh4,hh8]
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·exfalso;linarith only[h17.1,h29.2,hh11,hh12]
             ·rcases lt_or_ge e (1) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h7,h8,h9,hh0,hh12,hh13]
              ·rcases lt_or_ge i (1) with hh14|hh14
               ·exfalso;linarith only[h11.1,h2,h20.1,h3,h9,hh13,hh14,hh2,hh4]
               ·rcases lt_or_ge k (0) with hh15|hh15
                ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh12,hh15,hh2]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh16|hh16
                 ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h29.2,h30,h4,h6,hh0,hh12,hh14,hh15,hh16]
                 ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh12,hh16,hh4]
        ·exfalso;linarith only[bad,h10,h16,h20.1,h24,h3,h30,h35,h37.1,h4,h6,h9,hh0,hh1,hh4,hh5]
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·exfalso;linarith only[bad,h11.1,h2,h20.1,h3,h30,h35,h9,hh0,hh1,hh2,hh4,hh8,hh9]
          ·exfalso;linarith only[bad,h1,h11.1,h20.1,h3,h30,h35,h6,h9,hh0,hh1,hh2,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exfalso;linarith only[h17.2,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·exfalso;linarith only[h17.1,h29.2,hh10,hh9]
           ·rcases lt_or_ge D (16) with hh12|hh12
            ·rcases lt_or_ge r (1) with hh16|hh16
             ·rcases lt_or_ge (g/8) (4) with hh17|hh17
              ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h25,h3,h30,h8,h9,hh0,hh10,hh16,hh17,hh2]
              ·exfalso;linarith only[h17.1,h25,h3,h4,hh12,hh16,hh17]
             ·rcases lt_or_ge i (1) with hh17|hh17
              ·exfalso;linarith only[h2,h20.1,h3,h9,hh16,hh17,hh4]
              ·rcases lt_or_ge k (0) with hh18|hh18
               ·exfalso;linarith only[h2,h20.1,h3,h4,h9,hh16,hh18]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                ·rcases lt_or_ge g (28) with hh22|hh22
                 ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h30,h4,h6,hh0,hh10,hh17,hh18,hh21,hh22]
                 ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                  ·exfalso;linarith only[h17.2,hh22,hh23]
                  ·rcases lt_or_ge (D/2) (8) with hh24|hh24
                   ·exfalso;linarith only[h11.2,h17.1,h25,h3,h37.2,h4,h6,hh21,hh23,hh24]
                   ·exfalso;linarith only[h37.1,hh12,hh24]
                ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh10,hh21,hh4]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·exfalso;linarith only[bad,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh10,hh12,hh13,hh2,hh4]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·exfalso;linarith only[h17.1,h29.2,hh13,hh14]
              ·rcases lt_or_ge e (1) with hh15|hh15
               ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h7,h8,h9,hh0,hh14,hh15]
               ·rcases lt_or_ge i (1) with hh16|hh16
                ·exfalso;linarith only[h11.1,h2,h20.1,h3,h9,hh15,hh16,hh2,hh4]
                ·rcases lt_or_ge k (0) with hh17|hh17
                 ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh14,hh17,hh2]
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
                  ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h29.2,h30,h4,h6,hh0,hh14,hh16,hh17,hh18]
                  ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh14,hh18,hh4]
      ·rcases lt_or_ge r (1) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h29.2,h30,hh0,hh1,hh2,hh4,hh5]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases lt_or_ge (D/2) (2) with hh7|hh7
         ·rcases h34 with h34|h34
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exfalso;linarith only[h17.2,h34,hh11]
           ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
            ·exfalso;linarith only[bad,h1,h11.2,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh11,hh12,hh7]
            ·exfalso;linarith only[bad,h0,h1,h11.1,h17.1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh11,hh12]
          ·rcases h35 with h35|h35|h35
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·exfalso;linarith only[h17.2,h35,hh12]
            ·rcases lt_or_ge ((r-e)/2) (6) with hh13|hh13
             ·exfalso;linarith only[bad,h1,h11.2,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh12,hh13,hh7]
             ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h3,h30,h34,h6,h9,hh0,hh13]
           ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
            ·exfalso;linarith only[h10,h11.2,h16,h20.2,h24,h35,h6,hh12,hh4]
            ·rcases lt_or_ge k (3) with hh13|hh13
             ·exfalso;linarith only[bad,h1,h10,h11.1,h20.1,h24,h3,h30,h34,h35,h6,h9,hh0,hh1,hh12,hh13]
             ·exfalso;linarith only[bad,h0,h1,h10,h20.2,h24,h3,h30,h34,h35,h6,h9,hh0,hh1,hh13]
           ·exfalso;linarith only[h35,hh6]
         ·exfalso;linarith only[h37.1,hh6,hh7]
        ·rcases h35 with h35|h35|h35
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exfalso;linarith only[h17.2,h35,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exfalso;linarith only[h17.1,h29.2,hh8,hh9]
           ·rcases lt_or_ge (D/2) (8) with hh10|hh10
            ·rcases lt_or_ge g (18) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h6,h9,hh0,hh11,hh4,hh5,hh9]
             ·rcases lt_or_ge (g/8) (3) with hh12|hh12
              ·exfalso;linarith only[h17.2,hh11,hh12]
              ·rcases h23 with h23|h23
               ·rcases lt_or_ge (D/2) (6) with hh14|hh14
                ·rcases lt_or_ge i (1) with hh15|hh15
                 ·rcases lt_or_ge ((r-e)/2) (2) with hh16|hh16
                  ·exfalso;linarith only[h11.2,h17.1,h25,h37.2,h6,hh12,hh14,hh15,hh16]
                  ·rcases lt_or_ge D (10) with hh17|hh17
                   ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh12,hh17,hh9]
                   ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                    ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh16,hh17,hh18,hh9]
                    ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh14,hh18]
                 ·exfalso;linarith only[bad,h1,h20.2,h25,h3,h30,h37.2,h6,h9,hh0,hh14,hh15,hh4,hh9]
                ·rcases lt_or_ge g (25) with hh15|hh15
                 ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h37.1,h6,h9,hh0,hh14,hh15,hh4,hh9]
                 ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                  ·exfalso;linarith only[h17.2,hh15,hh16]
                  ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                   ·exfalso;linarith only[h17.1,h29.2,hh16,hh17]
                   ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h3,h30,h37.2,h6,h9,hh0,hh10,hh17,hh4]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
                ·exfalso;linarith only[h11.2,h23,h6,hh14]
                ·rcases lt_or_ge r (3) with hh15|hh15
                 ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h30,h37.2,hh0,hh10,hh14,hh15,hh4,hh9]
                 ·rcases lt_or_ge D (11) with hh16|hh16
                  ·rcases lt_or_ge w (3) with hh17|hh17
                   ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h30,h6,h9,hh0,hh12,hh16,hh17,hh9]
                   ·rcases lt_or_ge ((r-e)/2) (2) with hh18|hh18
                    ·exfalso;linarith only[h11.2,h20.2,h6,hh17,hh18,hh4]
                    ·rcases lt_or_ge D (10) with hh19|hh19
                     ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh12,hh19,hh9]
                     ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                      ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh18,hh19,hh20,hh9]
                      ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh16,hh20]
                  ·rcases lt_or_ge (D/2) (6) with hh17|hh17
                   ·exfalso;linarith only[h37.2,hh16,hh17]
                   ·rcases lt_or_ge g (25) with hh18|hh18
                    ·exfalso;linarith only[bad,h0,h1,h3,h30,h37.1,h6,h9,hh0,hh15,hh17,hh18,hh4,hh9]
                    ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                     ·exfalso;linarith only[h17.2,hh18,hh19]
                     ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                      ·exfalso;linarith only[h17.1,h29.2,hh19,hh20]
                      ·exfalso;linarith only[bad,h0,h1,h25,h3,h30,h37.2,h6,h9,hh0,hh10,hh15,hh20,hh4]
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h30,h37.1,h6,h9,hh0,hh10,hh11,hh4,hh5,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh12|hh12
              ·exfalso;linarith only[h17.1,h29.2,hh11,hh12]
              ·rcases lt_or_ge (g/8) (6) with hh13|hh13
               ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h25,h30,h6,h9,hh0,hh12,hh13,hh4,hh5]
               ·rcases lt_or_ge (g/16) (3) with hh14|hh14
                ·exfalso;linarith only[h17.1,h29.2,hh13,hh14]
                ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h6,h9,hh0,hh14,hh4,hh5]
         ·exfalso;linarith only[bad,h0,h1,h10,h16,h20.2,h24,h3,h30,h35,h6,h9,hh0,hh1,hh6]
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge g (9) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h35,h6,h9,hh0,hh1,hh4,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·exfalso;linarith only[h17.2,hh10,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·exfalso;linarith only[h17.1,h29.2,hh10,hh11]
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge g (29) with hh17|hh17
               ·rcases lt_or_ge D (8) with hh18|hh18
                ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h3,h30,h6,h9,hh0,hh11,hh18,hh4]
                ·rcases lt_or_ge g (19) with hh19|hh19
                 ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h6,h9,hh0,hh11,hh18,hh19,hh4]
                 ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                  ·exfalso;linarith only[h17.2,hh19,hh20]
                  ·rcases lt_or_ge D (12) with hh22|hh22
                   ·rcases lt_or_ge (D/2) (6) with hh23|hh23
                    ·rcases lt_or_ge ((r-e)/2) (2) with hh24|hh24
                     ·exfalso;linarith only[h11.2,h17.1,h25,h37.2,h6,hh15,hh20,hh23,hh24]
                     ·rcases lt_or_ge D (10) with hh25|hh25
                      ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh11,hh20,hh25]
                      ·rcases lt_or_ge (g/8) (4) with hh26|hh26
                       ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh11,hh24,hh25,hh26]
                       ·exfalso;linarith only[h17.1,hh17,hh26]
                    ·exfalso;linarith only[h37.1,hh22,hh23]
                   ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                    ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h23,h30,h6,h9,hh0,hh11,hh22,hh23,hh4]
                    ·exfalso;linarith only[h17.1,hh17,hh23]
               ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                ·exfalso;linarith only[h17.2,hh17,hh18]
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·exfalso;linarith only[h17.1,h29.2,hh18,hh19]
                 ·rcases lt_or_ge w (2) with hh20|hh20
                  ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h25,h29.2,h30,h6,hh0,hh19,hh20,hh4]
                  ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                   ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h25,h30,h6,h9,hh0,hh19,hh20,hh21,hh4]
                   ·rcases lt_or_ge (g/16) (3) with hh22|hh22
                    ·exfalso;linarith only[h17.1,h29.2,hh21,hh22]
                    ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h6,h9,hh0,hh20,hh22,hh4]
              ·rcases lt_or_ge r (6) with hh16|hh16
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·exfalso;linarith only[bad,h1,h17.2,h20.2,h23,h25,h30,h6,h9,hh0,hh11,hh15,hh17,hh4]
                ·rcases lt_or_ge (D/2) (7) with hh18|hh18
                 ·exfalso;linarith only[h17.1,h25,h3,h37.2,h4,hh16,hh17,hh18]
                 ·rcases lt_or_ge (g/8) (5) with hh19|hh19
                  ·exfalso;linarith only[bad,h1,h17.2,h20.2,h23,h29.2,h30,h37.1,h6,h9,hh0,hh15,hh18,hh19,hh4]
                  ·exfalso;linarith only[bad,h1,h17.1,h20.2,h23,h25,h29.2,h30,h6,h9,hh0,hh15,hh19,hh4]
               ·exfalso;linarith only[bad,h1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh11,hh15,hh16]
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·exfalso;linarith only[h11.2,h23,h6,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h3,h30,h35,h6,h9,hh0,hh1,hh10,hh4,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·exfalso;linarith only[h17.1,h29.2,hh10,hh11]
             ·rcases lt_or_ge r (3) with hh12|hh12
              ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h29.2,h30,hh0,hh11,hh12,hh4,hh9]
              ·rcases lt_or_ge i (1) with hh13|hh13
               ·rcases lt_or_ge r (9) with hh14|hh14
                ·rcases lt_or_ge w (6) with hh15|hh15
                 ·rcases lt_or_ge r (8) with hh16|hh16
                  ·rcases lt_or_ge w (5) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (3) with hh18|hh18
                    ·rcases lt_or_ge w (4) with hh19|hh19
                     ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                      ·exfalso;linarith only[bad,h0,h1,h17.2,h25,h3,h30,h6,h9,hh0,hh11,hh12,hh20,hh4]
                      ·rcases lt_or_ge k (2) with hh23|hh23
                       ·rcases lt_or_ge D (11) with hh24|hh24
                        ·exfalso;linarith only[h17.1,h2,h20.1,h25,h3,h9,hh13,hh20,hh23,hh24]
                        ·rcases lt_or_ge (D/2) (6) with hh25|hh25
                         ·exfalso;linarith only[h37.2,hh24,hh25]
                         ·rcases lt_or_ge g (25) with hh26|hh26
                          ·exfalso;linarith only[bad,h0,h1,h3,h30,h37.1,h6,h9,hh0,hh11,hh12,hh25,hh26,hh4]
                          ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                           ·exfalso;linarith only[h17.2,hh26,hh27]
                           ·rcases lt_or_ge (g/16) (2) with hh28|hh28
                            ·exfalso;linarith only[h17.1,h29.2,hh27,hh28]
                            ·rcases lt_or_ge (g/8) (6) with hh29|hh29
                             ·exfalso;linarith only[bad,h0,h1,h17.2,h25,h3,h30,h6,h9,hh0,hh12,hh28,hh29,hh4]
                             ·rcases lt_or_ge (g/16) (3) with hh30|hh30
                              ·exfalso;linarith only[h17.1,h29.2,hh29,hh30]
                              ·exfalso;linarith only[bad,h0,h1,h25,h29.2,h3,h30,h6,h9,hh0,hh12,hh30,hh4]
                       ·rcases lt_or_ge v (1) with hh25|hh25
                        ·rcases lt_or_ge (D/2) (7) with hh26|hh26
                         ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h37.2,h6,hh0,hh11,hh19,hh23,hh25,hh26]
                         ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h37.1,h6,hh0,hh19,hh23,hh25,hh26]
                        ·rcases lt_or_ge k (3) with hh26|hh26
                         ·exfalso;linarith only[h2,h20.1,h9,hh12,hh13,hh25,hh26]
                         ·rcases lt_or_ge (D/2) (7) with hh27|hh27
                          ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h37.2,h6,h9,hh0,hh11,hh25,hh26,hh27]
                          ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h37.1,h4,h6,h9,hh0,hh26,hh27]
                     ·exfalso;linarith only[h11.2,h2,h20.2,h3,h6,h9,hh13,hh18,hh19]
                    ·rcases lt_or_ge v (1) with hh19|hh19
                     ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h30,h9,hh0,hh11,hh17,hh18,hh19]
                     ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h30,h6,h9,hh0,hh11,hh18,hh19]
                   ·exfalso;linarith only[h2,h20.2,h3,h9,hh13,hh16,hh17]
                  ·exfalso;linarith only[bad,h0,h1,h20.1,h25,h29.2,h30,h6,h9,hh0,hh11,hh15,hh16]
                 ·exfalso;linarith only[h2,h20.2,h3,h9,hh13,hh14,hh15]
                ·exfalso;linarith only[bad,h0,h1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh11,hh14]
               ·rcases lt_or_ge r (6) with hh14|hh14
                ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                 ·exfalso;linarith only[bad,h1,h17.2,h20.2,h25,h30,h4,h6,h9,hh0,hh11,hh13,hh16,hh4]
                 ·rcases lt_or_ge (D/2) (7) with hh17|hh17
                  ·exfalso;linarith only[h17.1,h25,h3,h37.2,h4,hh14,hh16,hh17]
                  ·rcases lt_or_ge (g/8) (5) with hh18|hh18
                   ·exfalso;linarith only[bad,h1,h17.2,h20.2,h29.2,h30,h37.1,h4,h6,h9,hh0,hh13,hh17,hh18,hh4]
                   ·exfalso;linarith only[bad,h1,h17.1,h20.2,h25,h29.2,h30,h4,h6,h9,hh0,hh13,hh18,hh4]
                ·exfalso;linarith only[bad,h1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh11,hh13,hh14]
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases lt_or_ge (D/2) (2) with hh5|hh5
       ·exfalso;linarith only[bad,h16,h20.1,h25,h3,h30,h37.2,h4,h6,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge n (4) with hh6|hh6
        ·exfalso;linarith only[bad,h16,h20.1,h24,h3,h30,h37.1,h4,h6,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases h35 with h35|h35|h35
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exfalso;linarith only[h17.2,h35,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exfalso;linarith only[h17.1,h29.2,hh8,hh9]
           ·rcases lt_or_ge D (16) with hh11|hh11
            ·rcases lt_or_ge r (1) with hh15|hh15
             ·rcases lt_or_ge (g/8) (4) with hh16|hh16
              ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h25,h3,h30,h8,h9,hh0,hh15,hh16,hh2,hh9]
              ·exfalso;linarith only[h17.1,h25,h3,h4,hh11,hh15,hh16]
             ·rcases lt_or_ge i (1) with hh16|hh16
              ·exfalso;linarith only[h2,h20.1,h3,h9,hh15,hh16,hh4]
              ·rcases lt_or_ge k (0) with hh17|hh17
               ·exfalso;linarith only[h2,h20.1,h3,h4,h9,hh15,hh17]
               ·rcases lt_or_ge ((r-e)/2) (1) with hh20|hh20
                ·rcases lt_or_ge g (28) with hh21|hh21
                 ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h30,h4,h6,hh0,hh16,hh17,hh20,hh21,hh9]
                 ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                  ·exfalso;linarith only[h17.2,hh21,hh22]
                  ·rcases lt_or_ge (D/2) (8) with hh23|hh23
                   ·exfalso;linarith only[h11.2,h17.1,h25,h3,h37.2,h4,h6,hh20,hh22,hh23]
                   ·exfalso;linarith only[h37.1,hh11,hh23]
                ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh20,hh4,hh9]
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·exfalso;linarith only[bad,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh11,hh12,hh2,hh4,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·exfalso;linarith only[h17.1,h29.2,hh12,hh13]
              ·rcases lt_or_ge e (1) with hh14|hh14
               ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h7,h8,h9,hh0,hh13,hh14]
               ·rcases lt_or_ge i (1) with hh15|hh15
                ·exfalso;linarith only[h11.1,h2,h20.1,h3,h9,hh14,hh15,hh2,hh4]
                ·rcases lt_or_ge k (0) with hh16|hh16
                 ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh13,hh16,hh2]
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh17|hh17
                  ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h29.2,h30,h4,h6,hh0,hh13,hh15,hh16,hh17]
                  ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh13,hh17,hh4]
         ·exfalso;linarith only[h35,hh6]
         ·rcases lt_or_ge g (9) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·exfalso;linarith only[bad,h11.1,h2,h20.1,h3,h30,h35,h9,hh0,hh1,hh2,hh4,hh8,hh9]
           ·exfalso;linarith only[bad,h1,h11.1,h20.1,h3,h30,h35,h6,h9,hh0,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exfalso;linarith only[h17.2,hh8,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exfalso;linarith only[h17.1,h29.2,hh10,hh9]
            ·rcases lt_or_ge D (16) with hh12|hh12
             ·rcases lt_or_ge r (1) with hh16|hh16
              ·rcases lt_or_ge (g/8) (4) with hh17|hh17
               ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h25,h3,h30,h8,h9,hh0,hh10,hh16,hh17,hh2]
               ·exfalso;linarith only[h17.1,h25,h3,h4,hh12,hh16,hh17]
              ·rcases lt_or_ge i (1) with hh17|hh17
               ·exfalso;linarith only[h2,h20.1,h3,h9,hh16,hh17,hh4]
               ·rcases lt_or_ge k (0) with hh18|hh18
                ·exfalso;linarith only[h2,h20.1,h3,h4,h9,hh16,hh18]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                 ·rcases lt_or_ge g (28) with hh22|hh22
                  ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h30,h4,h6,hh0,hh10,hh17,hh18,hh21,hh22]
                  ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                   ·exfalso;linarith only[h17.2,hh22,hh23]
                   ·rcases lt_or_ge (D/2) (8) with hh24|hh24
                    ·exfalso;linarith only[h11.2,h17.1,h25,h3,h37.2,h4,h6,hh21,hh23,hh24]
                    ·exfalso;linarith only[h37.1,hh12,hh24]
                 ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh10,hh21,hh4]
             ·rcases lt_or_ge (g/8) (4) with hh13|hh13
              ·exfalso;linarith only[bad,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh10,hh12,hh13,hh2,hh4]
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·exfalso;linarith only[h17.1,h29.2,hh13,hh14]
               ·rcases lt_or_ge e (1) with hh15|hh15
                ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h7,h8,h9,hh0,hh14,hh15]
                ·rcases lt_or_ge i (1) with hh16|hh16
                 ·exfalso;linarith only[h11.1,h2,h20.1,h3,h9,hh15,hh16,hh2,hh4]
                 ·rcases lt_or_ge k (0) with hh17|hh17
                  ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh14,hh17,hh2]
                  ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
                   ·exfalso;linarith only[bad,h1,h11.2,h20.2,h25,h29.2,h30,h4,h6,hh0,hh14,hh16,hh17,hh18]
                   ·exfalso;linarith only[bad,h11.1,h20.1,h25,h29.2,h3,h30,h4,h6,h9,hh0,hh14,hh18,hh4]
      ·rcases lt_or_ge r (1) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h29.2,h30,hh0,hh1,hh2,hh4,hh5]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases lt_or_ge (D/2) (2) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (2) with hh8|hh8
          ·exfalso;linarith only[bad,h1,h11.2,h16,h20.2,h25,h30,h37.2,h4,h6,hh0,hh1,hh4,hh7,hh8]
          ·rcases lt_or_ge r (5) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h3,h30,h37.2,h9,hh0,hh1,hh7,hh8,hh9]
           ·rcases h34 with h34|h34
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·exfalso;linarith only[h17.2,h34,hh11]
             ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
              ·exfalso;linarith only[bad,h1,h11.2,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh11,hh12,hh7]
              ·exfalso;linarith only[bad,h0,h1,h11.1,h17.1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh11,hh12]
            ·rcases lt_or_ge w (4) with hh12|hh12
             ·rcases lt_or_ge v (1) with hh13|hh13
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·exfalso;linarith only[bad,h0,h1,h17.2,h20.1,h30,h34,h6,hh0,hh1,hh12,hh13,hh14,hh9]
               ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h30,h37.2,h6,hh0,hh12,hh13,hh14,hh7]
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·exfalso;linarith only[bad,h0,h1,h17.2,h20.1,h30,h34,h6,h9,hh0,hh1,hh13,hh14,hh9]
               ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h30,h37.2,h4,h6,hh0,hh12,hh14,hh7]
             ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·exfalso;linarith only[bad,h1,h11.2,h17.2,h20.2,h3,h30,h34,h6,h9,hh0,hh1,hh12,hh13,hh14]
               ·exfalso;linarith only[h11.2,h17.1,h25,h3,h37.2,h4,h6,hh13,hh14,hh7]
              ·rcases lt_or_ge g (9) with hh14|hh14
               ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h3,h30,h34,h6,h9,hh0,hh1,hh13,hh14]
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·exfalso;linarith only[h17.2,hh14,hh15]
                ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
                 ·exfalso;linarith only[bad,h1,h11.2,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh15,hh16,hh7]
                 ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h3,h30,h34,h6,h9,hh0,hh16]
         ·exfalso;linarith only[h37.1,hh6,hh7]
        ·rcases lt_or_ge n (4) with hh7|hh7
         ·rcases lt_or_ge k (2) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
           ·exfalso;linarith only[bad,h1,h11.2,h16,h20.2,h24,h30,h4,h6,hh0,hh1,hh4,hh6,hh7,hh9]
           ·exfalso;linarith only[bad,h1,h11.1,h20.1,h24,h3,h30,h6,h9,hh0,hh1,hh6,hh7,hh8,hh9]
          ·exfalso;linarith only[bad,h0,h1,h16,h20.2,h24,h30,h6,h9,hh0,hh1,hh6,hh7,hh8]
         ·rcases h35 with h35|h35|h35
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exfalso;linarith only[h17.2,h35,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exfalso;linarith only[h17.1,h29.2,hh10,hh9]
            ·rcases lt_or_ge (D/2) (8) with hh11|hh11
             ·rcases lt_or_ge g (18) with hh12|hh12
              ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h6,h9,hh0,hh10,hh12,hh4,hh5]
              ·rcases lt_or_ge (g/8) (3) with hh13|hh13
               ·exfalso;linarith only[h17.2,hh12,hh13]
               ·rcases h23 with h23|h23
                ·rcases lt_or_ge (D/2) (6) with hh16|hh16
                 ·rcases lt_or_ge i (1) with hh17|hh17
                  ·rcases lt_or_ge ((r-e)/2) (2) with hh18|hh18
                   ·exfalso;linarith only[h11.2,h17.1,h25,h37.2,h6,hh13,hh16,hh17,hh18]
                   ·rcases lt_or_ge D (10) with hh19|hh19
                    ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh10,hh13,hh19]
                    ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                     ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh10,hh18,hh19,hh20]
                     ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h3,h30,h37.2,h6,h9,hh0,hh16,hh20]
                  ·exfalso;linarith only[bad,h1,h20.2,h25,h3,h30,h37.2,h6,h9,hh0,hh10,hh16,hh17,hh4]
                 ·rcases lt_or_ge g (25) with hh17|hh17
                  ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h37.1,h6,h9,hh0,hh10,hh16,hh17,hh4]
                  ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                   ·exfalso;linarith only[h17.2,hh17,hh18]
                   ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                    ·exfalso;linarith only[h17.1,h29.2,hh18,hh19]
                    ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h3,h30,h37.2,h6,h9,hh0,hh11,hh19,hh4]
                ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                 ·exfalso;linarith only[h11.2,h23,h6,hh15]
                 ·rcases lt_or_ge r (3) with hh16|hh16
                  ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h30,h37.2,hh0,hh10,hh11,hh15,hh16,hh4]
                  ·rcases lt_or_ge D (11) with hh17|hh17
                   ·rcases lt_or_ge w (3) with hh18|hh18
                    ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h30,h6,h9,hh0,hh10,hh13,hh17,hh18]
                    ·rcases lt_or_ge ((r-e)/2) (2) with hh19|hh19
                     ·exfalso;linarith only[h11.2,h20.2,h6,hh18,hh19,hh4]
                     ·rcases lt_or_ge D (10) with hh20|hh20
                      ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh10,hh13,hh20]
                      ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                       ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh10,hh19,hh20,hh21]
                       ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh17,hh21]
                   ·rcases lt_or_ge (D/2) (6) with hh18|hh18
                    ·exfalso;linarith only[h37.2,hh17,hh18]
                    ·rcases lt_or_ge g (25) with hh19|hh19
                     ·exfalso;linarith only[bad,h0,h1,h3,h30,h37.1,h6,h9,hh0,hh10,hh16,hh18,hh19,hh4]
                     ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                      ·exfalso;linarith only[h17.2,hh19,hh20]
                      ·rcases lt_or_ge (g/16) (2) with hh21|hh21
                       ·exfalso;linarith only[h17.1,h29.2,hh20,hh21]
                       ·exfalso;linarith only[bad,h0,h1,h25,h3,h30,h37.2,h6,h9,hh0,hh11,hh16,hh21,hh4]
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h30,h37.1,h6,h9,hh0,hh10,hh11,hh12,hh4,hh5]
              ·rcases lt_or_ge (g/16) (2) with hh13|hh13
               ·exfalso;linarith only[h17.1,h29.2,hh12,hh13]
               ·rcases lt_or_ge (g/8) (6) with hh14|hh14
                ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h25,h30,h6,h9,hh0,hh13,hh14,hh4,hh5]
                ·rcases h23 with h23|h23
                 ·rcases lt_or_ge r (3) with hh16|hh16
                  ·exfalso;linarith only[bad,h0,h1,h17.1,h20.2,h23,h25,h29.2,h30,h6,hh0,hh14,hh16,hh4]
                  ·rcases lt_or_ge (g/16) (3) with hh18|hh18
                   ·exfalso;linarith only[h17.1,h29.2,hh14,hh18]
                   ·exfalso;linarith only[bad,h0,h1,h25,h29.2,h3,h30,h6,h9,hh0,hh16,hh18,hh4]
                 ·rcases lt_or_ge (g/16) (3) with hh16|hh16
                  ·exfalso;linarith only[h17.1,h29.2,hh14,hh16]
                  ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h25,h29.2,h30,h6,h9,hh0,hh16,hh4]
          ·exfalso;linarith only[h35,hh7]
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h35,h6,h9,hh0,hh1,hh10,hh4]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·exfalso;linarith only[h17.2,hh10,hh11]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·exfalso;linarith only[h17.1,h29.2,hh11,hh12]
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·rcases lt_or_ge g (29) with hh17|hh17
                ·rcases lt_or_ge D (8) with hh18|hh18
                 ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h3,h30,h6,h9,hh0,hh12,hh18,hh4]
                 ·rcases lt_or_ge g (19) with hh19|hh19
                  ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h30,h6,h9,hh0,hh12,hh18,hh19,hh4]
                  ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                   ·exfalso;linarith only[h17.2,hh19,hh20]
                   ·rcases lt_or_ge D (12) with hh23|hh23
                    ·rcases lt_or_ge (D/2) (6) with hh24|hh24
                     ·rcases lt_or_ge ((r-e)/2) (2) with hh25|hh25
                      ·exfalso;linarith only[h11.2,h17.1,h25,h37.2,h6,hh15,hh20,hh24,hh25]
                      ·rcases lt_or_ge D (10) with hh26|hh26
                       ·exfalso;linarith only[bad,h0,h1,h17.1,h20.1,h25,h3,h30,h6,h9,hh0,hh12,hh20,hh26]
                       ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                        ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h20.1,h3,h30,h6,h9,hh0,hh12,hh25,hh26,hh27]
                        ·exfalso;linarith only[h17.1,hh17,hh27]
                     ·exfalso;linarith only[h37.1,hh23,hh24]
                    ·rcases lt_or_ge (g/8) (4) with hh24|hh24
                     ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h23,h30,h6,h9,hh0,hh12,hh23,hh24,hh4]
                     ·exfalso;linarith only[h17.1,hh17,hh24]
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·exfalso;linarith only[h17.2,hh17,hh18]
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exfalso;linarith only[h17.1,h29.2,hh18,hh19]
                  ·rcases lt_or_ge w (2) with hh20|hh20
                   ·exfalso;linarith only[bad,h0,h1,h20.2,h23,h25,h29.2,h30,h6,hh0,hh19,hh20,hh4]
                   ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                    ·exfalso;linarith only[bad,h0,h1,h17.2,h20.2,h25,h30,h6,h9,hh0,hh19,hh20,hh21,hh4]
                    ·rcases lt_or_ge (g/16) (3) with hh22|hh22
                     ·exfalso;linarith only[h17.1,h29.2,hh21,hh22]
                     ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h6,h9,hh0,hh20,hh22,hh4]
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·exfalso;linarith only[bad,h1,h17.2,h20.2,h23,h25,h30,h6,h9,hh0,hh12,hh15,hh17,hh4]
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·exfalso;linarith only[h17.1,h29.2,hh17,hh19]
                 ·exfalso;linarith only[bad,h1,h20.2,h23,h25,h29.2,h30,h6,h9,hh0,hh15,hh19,hh4]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·exfalso;linarith only[h11.2,h23,h6,hh10]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h1,h11.1,h17.2,h3,h30,h35,h6,h9,hh0,hh1,hh10,hh11,hh4]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·exfalso;linarith only[h17.1,h29.2,hh11,hh12]
              ·rcases lt_or_ge r (3) with hh13|hh13
               ·exfalso;linarith only[bad,h0,h1,h11.1,h19,h20.2,h25,h29.2,h30,hh0,hh10,hh12,hh13,hh4]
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
                          ·exfalso;linarith only[bad,h0,h1,h17.2,h25,h3,h30,h6,h9,hh0,hh12,hh13,hh25,hh4]
                          ·exfalso;linarith only[h17.1,h2,h20.1,h25,h3,h37.2,h9,hh14,hh21,hh24,hh25]
                         ·exfalso;linarith only[bad,h0,h1,h17.2,h3,h30,h37.1,h6,h9,hh0,hh12,hh13,hh23,hh24,hh4]
                        ·rcases lt_or_ge (g/16) (2) with hh24|hh24
                         ·exfalso;linarith only[h17.1,h29.2,hh23,hh24]
                         ·rcases lt_or_ge (g/8) (6) with hh25|hh25
                          ·exfalso;linarith only[bad,h0,h1,h17.2,h25,h3,h30,h6,h9,hh0,hh13,hh24,hh25,hh4]
                          ·rcases lt_or_ge (g/16) (3) with hh26|hh26
                           ·exfalso;linarith only[h17.1,h29.2,hh25,hh26]
                           ·exfalso;linarith only[bad,h0,h1,h25,h29.2,h3,h30,h6,h9,hh0,hh13,hh26,hh4]
                       ·rcases lt_or_ge v (1) with hh24|hh24
                        ·rcases lt_or_ge (D/2) (7) with hh25|hh25
                         ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h37.2,h6,hh0,hh12,hh20,hh21,hh24,hh25]
                         ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h37.1,h6,hh0,hh20,hh21,hh24,hh25]
                        ·rcases lt_or_ge k (3) with hh25|hh25
                         ·exfalso;linarith only[h2,h20.1,h9,hh13,hh14,hh24,hh25]
                         ·rcases lt_or_ge (D/2) (7) with hh26|hh26
                          ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h30,h37.2,h6,h9,hh0,hh12,hh24,hh25,hh26]
                          ·exfalso;linarith only[bad,h0,h1,h20.2,h25,h29.2,h30,h37.1,h4,h6,h9,hh0,hh25,hh26]
                      ·exfalso;linarith only[h11.2,h2,h20.2,h3,h6,h9,hh14,hh19,hh20]
                     ·rcases lt_or_ge v (1) with hh20|hh20
                      ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h30,h9,hh0,hh12,hh18,hh19,hh20]
                      ·exfalso;linarith only[bad,h0,h1,h11.1,h20.1,h25,h29.2,h30,h6,h9,hh0,hh12,hh19,hh20]
                    ·exfalso;linarith only[h2,h20.2,h3,h9,hh14,hh17,hh18]
                   ·exfalso;linarith only[bad,h0,h1,h20.1,h25,h29.2,h30,h6,h9,hh0,hh12,hh16,hh17]
                  ·exfalso;linarith only[h2,h20.2,h3,h9,hh14,hh15,hh16]
                 ·exfalso;linarith only[bad,h0,h1,h20.1,h25,h29.2,h3,h30,h6,h9,hh0,hh12,hh15]
                ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                 ·exfalso;linarith only[bad,h1,h17.2,h20.2,h25,h30,h4,h6,h9,hh0,hh12,hh14,hh17,hh4]
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exfalso;linarith only[h17.1,h29.2,hh17,hh19]
                  ·exfalso;linarith only[bad,h1,h20.2,h25,h29.2,h30,h4,h6,h9,hh0,hh14,hh19,hh4]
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
  ·exfalso;linarith only[h10,h31.2,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exfalso;linarith only[h16,h26.2,hh1]
   ·rcases lt_or_ge k (6) with hh2|hh2
    ·rcases lt_or_ge u (6) with hh3|hh3
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h1,h10,h15,h16,h20.1,h27,h3,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge r (6) with hh5|hh5
       ·exfalso;linarith only[bad,h10,h12.1,h15,h16,h18.1,h20.1,h27,h3,h4,h6,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·exfalso;linarith only[h11.2,h6,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·rcases lt_or_ge w (12) with hh8|hh8
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·rcases lt_or_ge r (8) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·exfalso;linarith only[h10,h12.1,h14.2,h16,h18.1,h2,h20.1,h3,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge k (4) with hh12|hh12
              ·exfalso;linarith only[bad,h10,h15,h16,h20.1,h27,h3,h4,h6,h9,hh0,hh1,hh10,hh12]
              ·exfalso;linarith only[bad,h1,h10,h12.1,h14.2,h15,h18.1,h20.1,h27,h4,h6,hh0,hh1,hh10,hh11,hh12,hh9]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
             ·exfalso;linarith only[h11.2,h6,hh10,hh12]
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases h28 with h28|h28|h28|h28|h28
               ·exfalso;linarith only[h28,hh4]
               ·rcases lt_or_ge k (4) with hh15|hh15
                ·exfalso;linarith only[bad,h0,h1,h10,h15,h16,h20.1,h27,h3,h6,h9,hh0,hh1,hh15]
                ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h17.2,h20.2,h27,h28,h6,h9,hh0,hh1,hh12,hh15,hh7]
               ·exfalso;linarith only[h28,hh13]
               ·exfalso;linarith only[bad,h0,h1,h10,h15,h16,h20.1,h27,h28,h6,h9,hh0,hh1,hh2]
               ·rcases lt_or_ge a (3) with hh15|hh15
                ·rcases lt_or_ge u (3) with hh16|hh16
                 ·rcases lt_or_ge w (9) with hh17|hh17
                  ·rcases lt_or_ge w (7) with hh18|hh18
                   ·exfalso;linarith only[bad,h0,h1,h10,h15,h16,h20.1,h28,h3,h6,h9,hh0,hh1,hh18]
                   ·rcases lt_or_ge k (4) with hh19|hh19
                    ·exfalso;linarith only[h2,h3,h9,hh13,hh18,hh19]
                    ·rcases lt_or_ge u (2) with hh20|hh20
                     ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h15,h17.2,h18.1,h20.1,h28,h6,h9,hh0,hh1,hh19,hh20,hh7]
                     ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h15,h17.2,h18.2,h28,h6,h9,hh0,hh1,hh12,hh17,hh20,hh7]
                  ·exfalso;linarith only[h12.1,h17.2,h18.1,h2,h20.2,h3,h9,hh13,hh15,hh16,hh17,hh7]
                 ·exfalso;linarith only[h11.1,h12.2,h17.2,h18.2,h20.2,hh12,hh15,hh16,hh2,hh4,hh7]
                ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h20.1,h28,h3,h31.2,h6,h9,hh1,hh12,hh15,hh2]
              ·exfalso;linarith only[bad,h1,h10,h11.1,h15,h17.2,h20.1,h27,h3,h6,h9,hh0,hh1,hh12,hh13,hh7]
           ·rcases h28 with h28|h28|h28|h28|h28
            ·exfalso;linarith only[h28,hh4]
            ·exfalso;linarith only[h11.1,h12.2,h14.1,h17.2,h18.2,h20.2,h28,hh2,hh4,hh6,hh7,hh9]
            ·exfalso;linarith only[bad,h1,h11.1,h12.2,h13,h17.2,h18.2,h20.2,h27,h28,h3,h31.2,h6,h9,hh1,hh6,hh7,hh8,hh9]
            ·exfalso;linarith only[bad,h10,h12.2,h13,h16,h18.2,h2,h20.1,h27,h28,h4,h6,h9,hh0,hh1,hh2,hh9]
            ·rcases lt_or_ge (u/4) (1) with hh11|hh11
             ·exfalso;linarith only[h14.1,h29.2,hh11,hh9]
             ·rcases h30 with h30|h30|h30
              ·exfalso;linarith only[h17.2,h30,hh7]
              ·exfalso;linarith only[h11.1,h12.2,h18.2,h30,hh11,hh2,hh4,hh6,hh8]
              ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h14.1,h17.2,h18.2,h28,h3,h30,h6,h9,hh0,hh1,hh6,hh7,hh9]
          ·exfalso;linarith only[bad,h1,h11.1,h15,h17.2,h20.2,h27,h3,h31.2,h6,h9,hh1,hh2,hh6,hh7,hh8]
         ·exfalso;linarith only[bad,h0,h1,h10,h15,h17.1,h20.1,h26.2,h27,h3,h6,h9,hh0,hh2,hh7]
     ·exfalso;linarith only[bad,h10,h12.2,h15,h18.2,h20.1,h21,h27,h3,h4,h6,h9,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·exfalso;linarith only[bad,h1,h10,h15,h16,h20.1,h21,h27,h3,h6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h15,h18.1,h20.1,h27,h29.2,h3,h6,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·exfalso;linarith only[h14.2,h29.1,hh4,hh5]
       ·rcases lt_or_ge (u/2) (3) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·exfalso;linarith only[h11.2,h6,hh3,hh7]
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
            ·exfalso;linarith only[bad,h0,h1,h11.2,h12.1,h14.2,h15,h17.2,h18.1,h20.2,h23,h27,h31.2,h6,hh1,hh10,hh2,hh6,hh9]
            ·exfalso;linarith only[bad,h0,h1,h11.1,h12.2,h13,h15,h17.2,h18.2,h20.2,h27,h3,h31.2,h6,h9,hh1,hh10,hh5,hh9]
           ·exfalso;linarith only[bad,h0,h1,h10,h12.1,h14.2,h15,h17.1,h18.1,h20.1,h26.2,h27,h3,h6,h9,hh0,hh6,hh9]
          ·rcases h28 with h28|h28|h28|h28|h28
           ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h18.1,h20.1,h23.1,h27,h28,h3,h9,hh0,hh1,hh2,hh6]
           ·exfalso;linarith only[h23.1,h28]
           ·exfalso;linarith only[bad,h1,h12.1,h14.2,h15,h18.1,h20.1,h23.1,h27,h28,h3,h6,h9,hh0,hh1,hh2,hh6]
           ·exfalso;linarith only[bad,h0,h1,h11.1,h15,h20.1,h21,h23.1,h27,h28,h6,h9,hh0,hh1,hh7]
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·exfalso;linarith only[h12.1,h14.2,h16,h18.1,h20.1,h23.1,hh10,hh2,hh6]
            ·rcases lt_or_ge u (5) with hh12|hh12
             ·exfalso;linarith only[bad,h0,h1,h12.1,h13,h18.1,h20.1,h23.1,h28,h3,h31.2,h6,h9,hh1,hh12,hh2,hh5]
             ·rcases lt_or_ge (g/8) (2) with hh13|hh13
              ·exfalso;linarith only[bad,h0,h1,h12.2,h15,h17.2,h18.2,h20.2,h23.2,h28,h31.2,h6,h9,hh1,hh10,hh12,hh13]
              ·exfalso;linarith only[bad,h0,h1,h12.1,h14.2,h15,h17.1,h18.1,h20.1,h23.1,h26.2,h28,h3,h31.2,h6,h9,hh13,hh6]
        ·rcases lt_or_ge g (9) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h1,h12.2,h13,h14.1,h18.2,h20.2,h21,h22,h27,h31.2,h6,h9,hh1,hh6,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exfalso;linarith only[h17.2,hh7,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·exfalso;linarith only[h17.1,h26.2,hh10,hh8]
           ·exfalso;linarith only[bad,h0,h1,h10,h15,h17.1,h20.1,h22,h27,h3,h6,h9,hh0,hh10,hh8]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ3high70
