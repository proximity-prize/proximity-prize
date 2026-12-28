import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDd (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n)) :
  9700*c <= 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
  have h32 : 0 <= r+i-w := by clear * - wi;omega
  have h33 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
  have h34 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 <= -v \/ 0 <= w \/ 0 <= k+w-1 := by clear * - z3 vn iv ii;omega
  have h36 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  obtain hh0|hh0:=lt_or_ge (r) 2
  ·obtain h34|h34:=h34
   ·obtain h33|h33:=h33
    ·obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 0
     ·exfalso;linarith only[bad,h19,h20.2,h23,h25,h30,h31.2,h33,h34,h4,h5,hh0,hh4]
     ·obtain hh5|hh5:=lt_or_ge (((k-r+w+e)/2)) 0
      ·exfalso;linarith only[h20.1,h28.2,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((k-r+w)/2) 0
       ·exfalso;linarith only[bad,h1,h18.2,h19,h23,h25,h29,h31.2,h33,h34,h6,hh0,hh5,hh6]
       ·obtain h24|h24|h24:=h24
        ·obtain hh8|hh8:=lt_or_ge (k+i) 1
         ·exfalso;linarith only[bad,h0,h11,h17,h2,h24,h25,h29,h3,h31.2,h32,hh5,hh6,hh8]
         ·exfalso;linarith only[bad,h0,h1,h11,h19,h24,h26,h30,h31.2,h32,h34,hh8]
        ·exfalso;linarith only[bad,h1,h19,h24,h26,h30,h31.2,h32,h34,h4,h6,hh0]
        ·exfalso;linarith only[h24,h26,h3,h4,hh0]
    ·obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 0
     ·exfalso;linarith only[h20.2,h33,h5,hh0,hh4]
     ·obtain h24|h24|h24:=h24
      ·obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0
       ·exfalso;linarith only[h20.1,h28.2,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (k+i) 1
        ·obtain h36|h36:=h36
         ·exfalso;linarith only[bad,h0,h11,h2,h24,h25,h29,h3,h31.2,h32,h36,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h11,h2,h24,h25,h29,h3,h31.2,h36,hh6,hh7]
        ·exfalso;linarith only[bad,h0,h1,h11,h19,h24,h26,h30,h31.2,h32,h34,hh7]
      ·exfalso;linarith only[bad,h1,h19,h24,h26,h30,h31.2,h32,h34,h4,h6,hh0]
      ·exfalso;linarith only[h24,h26,h3,h4,hh0]
   ·exfalso;linarith only[h34.1,hh0]
  ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 1
   ·exfalso;linarith only[h12.2,h6,hh0,hh1]
   ·obtain h33|h33:=h33
    ·obtain h36|h36:=h36
     ·obtain h27|h27:=h27
      ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h25,h27,h30,h31.2,h36,h4,hh0,hh1]
      ·obtain hh5|hh5:=lt_or_ge (c) 1
       ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h25,h27,h30,h31.2,h36,hh0,hh1,hh5]
       ·obtain h24|h24|h24:=h24
        ·exfalso;linarith only[h24,hh5]
        ·obtain hh8|hh8:=lt_or_ge w 2
         ·exfalso;linarith only[bad,h0,h1,h23,h24,h26,h27,h30,h31.2,h36,h6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*k-w+3*i-b-4*v) 4
          ·obtain hh10|hh10:=lt_or_ge ((r-e)/2) 2
           ·obtain hh11|hh11:=lt_or_ge ((k-r+w+e)/4) 1
            ·exfalso;linarith only[h1,h12.2,h20.2,h24,h27,h4,hh10,hh11,hh9]
            ·obtain hh12|hh12:=lt_or_ge (((k-r+w+e)/2)) 2
             ·exfalso;linarith only[h20.1,h28.2,hh11,hh12]
             ·exfalso;linarith only[bad,h0,h1,h19,h25,h26,h27,h29,h31.2,h32,h6,hh12,hh9]
           ·exfalso;linarith only[bad,h0,h1,h12.1,h19,h24,h25,h27,h30,h31.2,h5,hh10,hh9]
          ·obtain hh10|hh10:=lt_or_ge (c) 2
           ·obtain hh11|hh11:=lt_or_ge ((k-r+w)/2) 1
            ·exfalso;linarith only[bad,h18.2,h19,h2,h24,h27,h30,h31.2,h6,hh10,hh11,hh8,hh9]
            ·exfalso;linarith only[bad,h12.1,h17,h19,h2,h26,h27,h30,h31.2,h6,hh1,hh10,hh11,hh9]
           ·obtain hh12|hh12:=lt_or_ge (((k-r+w+e)/2)) 0
            ·exfalso;linarith only[bad,h2,h23,h25,h26,h27,h28.2,h30,h31.2,h36,h5,hh12,hh8]
            ·obtain hh13|hh13:=lt_or_ge (k+i) 5
             ·obtain hh15|hh15:=lt_or_ge ((r-e)/2) 3
              ·obtain hh16|hh16:=lt_or_ge (((k-r+w+e)/2)) 1
               ·exfalso;linarith only[bad,h12.2,h23,h25,h26,h27,h28.2,h30,h31.2,h36,h4,hh10,hh15,hh16]
               ·exfalso;linarith only[bad,h19,h2,h25,h26,h29,h3,h31.2,h4,h6,hh10,hh13,hh16]
              ·exfalso;linarith only[bad,h12.1,h2,h25,h26,h29,h3,h31.2,h36,h5,hh10,hh12,hh13,hh15]
             ·obtain hh14|hh14:=lt_or_ge (c) 3
              ·exfalso;linarith only[bad,h0,h1,h19,h25,h26,h27,h30,h31.2,h6,hh13,hh14]
              ·exfalso;linarith only[bad,h19,h2,h25,h26,h27,h30,h31.2,h36,h4,h6,hh14]
        ·obtain hh9|hh9:=lt_or_ge (((k-r+w+e)/2)) 0
         ·exfalso;linarith only[bad,h0,h23,h24,h25,h26,h27,h28.2,h30,h31.2,h36,h5,hh9]
         ·obtain hh10|hh10:=lt_or_ge (k+i) 5
          ·obtain hh12|hh12:=lt_or_ge ((r-e)/2) 3
           ·obtain hh13|hh13:=lt_or_ge (((k-r+w+e)/2)) 1
            ·exfalso;linarith only[bad,h12.2,h23,h24,h25,h26,h27,h28.2,h30,h31.2,h36,h4,hh12,hh13]
            ·exfalso;linarith only[bad,h19,h2,h24,h25,h26,h29,h3,h31.2,h4,h6,hh10,hh13]
           ·exfalso;linarith only[bad,h12.1,h2,h24,h25,h26,h29,h3,h31.2,h36,h5,hh10,hh12,hh9]
          ·obtain hh11|hh11:=lt_or_ge (c) 3
           ·exfalso;linarith only[bad,h0,h1,h19,h25,h26,h27,h30,h31.2,h6,hh10,hh11]
           ·exfalso;linarith only[bad,h19,h2,h25,h26,h27,h30,h31.2,h36,h4,h6,hh11]
     ·obtain h27|h27:=h27
      ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h23,h25,h27,h30,h31.2,h33,hh0,hh1]
      ·obtain hh5|hh5:=lt_or_ge (c) 1
       ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h23,h25,h30,h31.2,h33,hh0,hh1,hh5]
       ·obtain hh7|hh7:=lt_or_ge ((k-r+w+e)/4) 0
        ·exfalso;linarith only[bad,h0,h1,h19,h20.2,h23,h27,h30,h31.2,h33,h5,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((k-r+w+e)/2)) 0
         ·exfalso;linarith only[h20.1,h28.2,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge w 1
          ·exfalso;linarith only[bad,h0,h1,h12.1,h23,h26,h27,h29,h31.2,h36,h6,hh1,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((k-r+w)/2) 0
           ·exfalso;linarith only[bad,h0,h1,h18.2,h23,h25,h27,h29,h31.2,h36,h6,hh10,hh8,hh9]
           ·obtain hh12|hh12:=lt_or_ge ((k-r+w+e)/4) 1
            ·obtain h24|h24|h24:=h24
             ·exfalso;linarith only[h24,hh5]
             ·obtain hh15|hh15:=lt_or_ge (c) 2
              ·exfalso;linarith only[bad,h0,h1,h20.2,h24,h27,h30,h31.2,h36,hh12,hh15,hh9]
              ·obtain hh16|hh16:=lt_or_ge ((r-e)/2) 3
               ·exfalso;linarith only[bad,h12.2,h17,h23,h25,h26,h27,h30,h31.2,h36,h6,hh10,hh15,hh16]
               ·exfalso;linarith only[bad,h0,h12.1,h17,h2,h25,h26,h27,h30,h31.2,h36,h6,hh10,hh16]
             ·obtain hh15|hh15:=lt_or_ge ((r-e)/2) 3
              ·exfalso;linarith only[bad,h12.2,h17,h23,h24,h25,h26,h27,h30,h31.2,h36,h6,hh10,hh15]
              ·exfalso;linarith only[bad,h0,h12.1,h17,h2,h25,h26,h27,h30,h31.2,h36,h6,hh10,hh15]
            ·exfalso;linarith only[bad,h0,h12.1,h2,h20.1,h25,h26,h27,h30,h31.2,h36,h6,hh1,hh12]
    ·obtain hh3|hh3:=lt_or_ge (k+i) 1
     ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h23,h25,h30,h31.2,h33,hh0,hh1,hh3]
     ·obtain h36|h36:=h36
      ·obtain hh5|hh5:=lt_or_ge (c) 1
       ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h25,h30,h31.2,h36,h4,hh0,hh1,hh5]
       ·obtain hh7|hh7:=lt_or_ge ((k-r+w+e)/4) 0
        ·exfalso;linarith only[bad,h0,h2,h20.2,h25,h26,h30,h31.2,h33,h36,h4,hh5,hh7]
        ·obtain h24|h24|h24:=h24
         ·exfalso;linarith only[h24,hh5]
         ·obtain hh9|hh9:=lt_or_ge (c) 2
          ·obtain h27|h27:=h27
           ·exfalso;linarith only[h27,hh5]
           ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) 2
            ·obtain hh12|hh12:=lt_or_ge w 2
             ·exfalso;linarith only[bad,h0,h1,h24,h26,h27,h30,h31.2,h36,h6,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge (k+i) 4
              ·obtain hh15|hh15:=lt_or_ge ((k-r+w)/2) 1
               ·exfalso;linarith only[bad,h1,h12.2,h18.2,h19,h24,h27,h30,h31.2,h6,hh11,hh12,hh15,hh9]
               ·obtain hh16|hh16:=lt_or_ge ((k-r+w+e)/4) 1
                ·exfalso;linarith only[h18.1,h20.2,h5,hh15,hh16]
                ·obtain hh17|hh17:=lt_or_ge (((k-r+w+e)/2)) 2
                 ·exfalso;linarith only[h20.1,h28.2,hh16,hh17]
                 ·exfalso;linarith only[bad,h12.1,h19,h2,h25,h26,h27,h29,h31.2,h32,h6,hh1,hh13,hh17]
              ·exfalso;linarith only[bad,h0,h1,h19,h26,h27,h30,h31.2,h32,h6,hh13,hh9]
            ·exfalso;linarith only[bad,h0,h1,h12.1,h19,h24,h25,h27,h30,h31.2,h5,hh11,hh9]
          ·obtain hh10|hh10:=lt_or_ge (((k-r+w+e)/2)) 0
           ·exfalso;linarith only[h20.1,h28.2,hh10,hh7]
           ·obtain hh14|hh14:=lt_or_ge ((r-e)/2) 3
            ·obtain hh16|hh16:=lt_or_ge (D) 0
             ·obtain hh17|hh17:=lt_or_ge (((k-r+w+e)/2)) 1
              ·exfalso;linarith only[h12.2,h26,h28.2,h3,h36,h4,hh14,hh16,hh17,hh9]
              ·obtain hh18|hh18:=lt_or_ge (k+i) 5
               ·exfalso;linarith only[bad,h19,h2,h25,h26,h29,h3,h31.2,h4,h6,hh17,hh18,hh9]
               ·exfalso;linarith only[bad,h1,h12.2,h19,h25,h26,h30,h31.2,h4,h6,hh14,hh18,hh9]
             ·exfalso;linarith only[bad,h12.2,h23,h25,h26,h30,h31.2,h36,h4,h6,hh14,hh16,hh9]
            ·obtain hh15|hh15:=lt_or_ge (k+i) 5
             ·exfalso;linarith only[bad,h12.1,h2,h25,h26,h29,h3,h31.2,h36,h5,hh10,hh14,hh15,hh9]
             ·obtain hh16|hh16:=lt_or_ge (c) 3
              ·obtain h27|h27:=h27
               ·exfalso;linarith only[h27,hh9]
               ·exfalso;linarith only[bad,h0,h1,h12.1,h19,h25,h26,h27,h30,h31.2,hh14,hh15,hh16]
              ·obtain h27|h27:=h27
               ·exfalso;linarith only[h27,hh16]
               ·exfalso;linarith only[bad,h19,h2,h25,h26,h27,h30,h31.2,h36,h4,h6,hh16]
         ·obtain hh9|hh9:=lt_or_ge (((k-r+w+e)/2)) 0
          ·exfalso;linarith only[h20.1,h28.2,hh7,hh9]
          ·obtain hh13|hh13:=lt_or_ge ((r-e)/2) 3
           ·obtain hh15|hh15:=lt_or_ge (D) 0
            ·obtain hh16|hh16:=lt_or_ge (((k-r+w+e)/2)) 1
             ·exfalso;linarith only[h12.2,h24,h26,h28.2,h3,h36,h4,hh13,hh15,hh16]
             ·obtain hh17|hh17:=lt_or_ge (k+i) 5
              ·exfalso;linarith only[bad,h19,h2,h24,h25,h26,h29,h3,h31.2,h4,h6,hh16,hh17]
              ·exfalso;linarith only[bad,h1,h12.2,h19,h24,h25,h26,h30,h31.2,h4,h6,hh13,hh17]
            ·exfalso;linarith only[bad,h12.2,h23,h24,h25,h26,h30,h31.2,h36,h4,h6,hh13,hh15]
           ·obtain hh14|hh14:=lt_or_ge (k+i) 5
            ·exfalso;linarith only[bad,h12.1,h2,h24,h25,h26,h29,h3,h31.2,h36,h5,hh13,hh14,hh9]
            ·obtain hh15|hh15:=lt_or_ge (c) 3
             ·obtain h27|h27:=h27
              ·exfalso;linarith only[h24,h27]
              ·exfalso;linarith only[bad,h0,h1,h12.1,h19,h25,h26,h27,h30,h31.2,hh13,hh14,hh15]
             ·obtain h27|h27:=h27
              ·exfalso;linarith only[h27,hh15]
              ·exfalso;linarith only[bad,h19,h2,h25,h26,h27,h30,h31.2,h36,h4,h6,hh15]
      ·obtain hh5|hh5:=lt_or_ge (c) 1
       ·obtain h35|h35|h35:=h35
        ·exfalso;linarith only[bad,h0,h1,h12.1,h19,h30,h31.2,h35,h36,hh0,hh1,hh3,hh5]
        ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h25,h30,h31.2,h35,hh0,hh1,hh3,hh5]
        ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h25,h30,h31.2,h35,h4,hh0,hh1,hh5]
       ·obtain h24|h24|h24:=h24
        ·exfalso;linarith only[h24,hh5]
        ·obtain hh8|hh8:=lt_or_ge (c) 2
         ·obtain h27|h27:=h27
          ·exfalso;linarith only[h27,hh5]
          ·exfalso;linarith only[bad,h0,h1,h19,h24,h26,h27,h30,h31.2,h36,h6,hh8]
         ·obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 0
          ·obtain h27|h27:=h27
           ·exfalso;linarith only[h27,hh8]
           ·exfalso;linarith only[bad,h0,h1,h19,h23,h26,h27,h28.2,h30,h31.2,h36,hh11,hh8]
          ·obtain hh12|hh12:=lt_or_ge ((r-e)/2) 3
           ·exfalso;linarith only[bad,h12.2,h23,h25,h26,h29,h30,h31.2,h36,h4,h6,hh11,hh12,hh8]
           ·obtain h27|h27:=h27
            ·exfalso;linarith only[h27,hh8]
            ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h27,h29,h30,h31.2,h36,h6,hh11,hh12]
        ·obtain hh10|hh10:=lt_or_ge (((k-r+w+e)/2)) 0
         ·obtain h27|h27:=h27
          ·exfalso;linarith only[h24,h27]
          ·exfalso;linarith only[bad,h0,h1,h19,h23,h24,h26,h27,h28.2,h30,h31.2,h36,hh10]
         ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) 3
          ·exfalso;linarith only[bad,h12.2,h23,h24,h25,h26,h29,h30,h31.2,h36,h4,h6,hh10,hh11]
          ·obtain h27|h27:=h27
           ·exfalso;linarith only[h24,h27]
           ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h27,h29,h30,h31.2,h36,h6,hh10,hh11]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have large:=mid.large
  have ne : 2*g+3*c<=r+i \/ a+2*g<=w+r \/ (u=0 /\ D-8<=y /\ (a+2*g-w-r<=D+1 \/ 2*g+3*c-r-i<=2*D+2)):=by
   by_cases h:2*g+3*c<=r+i
   ·exact .inl h
   right
   by_cases p:a+2*g<=w+r
   ·exact .inl p
   right
   have gp:0<g:=by omega
   obtain ⟨un,np,cv⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   clear * - lo1 un cv
   omega
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h32 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h34 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= (k-r+w) /\ 0 <= -(k-r+w) := by clear * - ne ord zz;omega
  have h35 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= D+1-a-2*g+w+r \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  have h36 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= y-D+8 := by clear * - ne;omega
  have h38 : 0 <= r-g := by clear * - gr;omega
  have h39 : 0 <= r+i-w \/ 0 <= r+2*g+2*i-2*w-e \/ 0 <= 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h40 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  obtain hh0|hh0:=lt_or_ge ((r-e)/2) 16
  ·exfalso;linarith only[h12.2,h31,h38,h6,hh0]
  ·obtain h32|h32:=h32
   ·obtain h40|h40:=h40
    ·obtain h34|h34|h34:=h34
     ·exfalso;linarith only[bad,h0,h19,h2,h23,h25,h30,h31,h32,h34,h40,h6]
     ·obtain h39|h39|h39:=h39
      ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h26,h3,h30,h31,h34,h39,h6]
      ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h22,h25,h3,h30,h34,h38,h39,h6,hh0]
      ·obtain hh5|hh5:=lt_or_ge (e) 1
       ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h22,h25,h3,h30,h34,h38,h39,hh0,hh5]
       ·obtain hh6|hh6:=lt_or_ge (k+i) 34
        ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h22,h25,h3,h30,h34,h38,hh0,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (k-r+w) 53
         ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h6,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (((k-r+w+e)/2)) 27
          ·exfalso;linarith only[h28.2,hh5,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge y (-1)
           ·obtain hh10|hh10:=lt_or_ge ((k-r+w+e)/4) 14
            ·exfalso;linarith only[h20.2,h29,hh10,hh8,hh9]
            ·obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 28
             ·exfalso;linarith only[h20.1,h28.2,hh10,hh11]
             ·obtain hh12|hh12:=lt_or_ge ((g/32)) 2
              ·exfalso;linarith only[bad,h0,h13.2,h19,h2,h22,h25,h29,h30,h32,h34,h39,h6,hh11,hh12]
              ·exfalso;linarith only[bad,h0,h13.1,h19,h2,h22,h25,h3,h30,h34,h38,h39,h6,hh12]
           ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h32,h34,h38,h39,h6,hh6,hh9]
     ·obtain h35|h35|h35|h35:=h35
      ·exfalso;linarith only[bad,h19,h2,h25,h30,h31,h32,h34.1,h35,h4,h6,h9]
      ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
      ·exfalso;linarith only[bad,h0,h10,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
      ·obtain h36|h36|h36:=h36
       ·exfalso;linarith only[bad,h2,h25,h30,h31,h32,h34.1,h35,h36,h4,h6,h9]
       ·exfalso;linarith only[bad,h0,h2,h22,h25,h3,h30,h31,h34.2,h35,h36,h40,h6]
       ·exfalso;linarith only[bad,h2,h25,h26,h31,h32,h34.1,h35,h36,h4,h40,h6]
    ·obtain hh3|hh3:=lt_or_ge (c) 12
     ·exfalso;linarith only[bad,h0,h1,h19,h23,h25,h30,h31,h32,h40,h6,hh3]
     ·obtain h34|h34|h34:=h34
      ·exfalso;linarith only[bad,h0,h1,h19,h23,h25,h30,h31,h32,h34,h6,hh3]
      ·obtain h39|h39|h39:=h39
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h26,h3,h30,h31,h34,h39,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h39,h40,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h39,h40,h6]
      ·obtain h35|h35|h35|h35:=h35
       ·exfalso;linarith only[bad,h19,h2,h25,h30,h31,h32,h34.1,h35,h4,h6,hh3]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
       ·obtain h36|h36|h36:=h36
        ·exfalso;linarith only[bad,h2,h25,h30,h31,h32,h34.1,h35,h36,h4,h6,hh3]
        ·exfalso;linarith only[bad,h0,h2,h22,h25,h3,h30,h31,h34.2,h35,h36,h40,h6]
        ·exfalso;linarith only[bad,h2,h25,h26,h31,h32,h34.1,h35,h36,h4,h40,h6]
   ·obtain h40|h40:=h40
    ·obtain h34|h34|h34:=h34
     ·exfalso;linarith only[bad,h0,h19,h2,h23,h25,h30,h31,h34,h4,h40,h6]
     ·obtain hh4|hh4:=lt_or_ge (k+i) 34
      ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h22,h25,h3,h30,h32,h34,h38,hh0,hh4]
      ·obtain h27|h27:=h27
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h27,h30,h34,h38,h4,h6,hh4]
       ·obtain h39|h39|h39:=h39
        ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h26,h3,h30,h31,h34,h39,h6]
        ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h27,h30,h34,h38,h39,h6,hh4]
        ·obtain hh7|hh7:=lt_or_ge (k-r+w) 53
         ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h6,hh4,hh7]
         ·obtain hh8|hh8:=lt_or_ge (((k-r+w+e)/2)) 27
          ·exfalso;linarith only[h28.2,h32,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge y (-1)
           ·obtain hh10|hh10:=lt_or_ge ((k-r+w+e)/4) 14
            ·exfalso;linarith only[h20.2,h29,hh10,hh8,hh9]
            ·obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 28
             ·exfalso;linarith only[h20.1,h28.2,hh10,hh11]
             ·obtain hh12|hh12:=lt_or_ge ((g/32)) 2
              ·exfalso;linarith only[bad,h0,h13.2,h19,h2,h22,h25,h27,h29,h30,h34,h39,h6,hh11,hh12]
              ·exfalso;linarith only[bad,h0,h13.1,h19,h2,h22,h25,h3,h30,h34,h38,h39,h6,hh12]
           ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h27,h34,h38,h39,h6,hh4,hh9]
     ·obtain h35|h35|h35|h35:=h35
      ·exfalso;linarith only[bad,h0,h19,h2,h25,h30,h31,h34.1,h35,h4,h6,h9]
      ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
      ·exfalso;linarith only[bad,h0,h10,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
      ·obtain h36|h36|h36:=h36
       ·exfalso;linarith only[bad,h0,h2,h25,h30,h31,h34.1,h35,h36,h4,h6,h9]
       ·exfalso;linarith only[bad,h0,h2,h22,h25,h3,h30,h31,h34.2,h35,h36,h40,h6]
       ·exfalso;linarith only[bad,h0,h2,h25,h26,h31,h34.1,h35,h36,h4,h40,h6]
    ·obtain hh3|hh3:=lt_or_ge (c) 12
     ·exfalso;linarith only[bad,h0,h1,h19,h23,h25,h30,h31,h4,h40,h6,hh3]
     ·obtain h34|h34|h34:=h34
      ·exfalso;linarith only[bad,h0,h1,h19,h23,h25,h30,h31,h34,h4,h6,hh3]
      ·obtain h39|h39|h39:=h39
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h26,h3,h30,h31,h34,h39,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h39,h40,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34,h39,h40,h6]
      ·obtain h35|h35|h35|h35:=h35
       ·exfalso;linarith only[bad,h0,h19,h2,h25,h30,h31,h34.1,h35,h4,h6,hh3]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
       ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h3,h30,h31,h34.2,h35,h40,h6]
       ·obtain h36|h36|h36:=h36
        ·exfalso;linarith only[bad,h0,h2,h25,h30,h31,h34.1,h35,h36,h4,h6,hh3]
        ·exfalso;linarith only[bad,h0,h2,h22,h25,h3,h30,h31,h34.2,h35,h36,h40,h6]
        ·exfalso;linarith only[bad,h0,h2,h25,h26,h31,h34.1,h35,h36,h4,h40,h6]
 ·have near:=ny un np (by omega)
  have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases p:a+2*g<=w+r
   ·left;omega
   exact (strong (by omega) (by omega) (by omega)).2.2
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h33 : 0 <= y-D+8 := by clear * - near;omega
  have h34 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
  have h35 : 0 <= g-32 := by clear * - gd ge;omega
  have h36 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h37 : 0 <= e-i := by clear * - no ge;omega
  have h42 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
  have h44 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
  have h46 : 0 <= r+i-g+D := by clear * - lg;omega
  have h47 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h52 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h53 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h54 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h61 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h62 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-2 \/ 0 <= D-g := by clear * - ch ca near gd;omega
  have h63 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-6 \/ 0 <= D-g+2 := by clear * - ch ca near gd;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  obtain h61|h61:=h61
  ·exfalso;linarith only[bad,h0,h2,h25,h3,h30,h33,h35,h47,h53,h6,h61]
  ·obtain h34|h34:=h34
   ·obtain hh6|hh6:=lt_or_ge (k+i) 1
    ·exfalso;linarith only[bad,h11,h2,h23,h25,h26,h34,h42.1,h46,h52,hh6]
    ·obtain h63|h63|h63:=h63
     ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h52,h6,h63]
     ·exfalso;linarith only[bad,h2,h25,h34,h4,h42.1,h53,h54,h6,h61,h63]
     ·obtain h44|h44:=h44
      ·obtain hh11|hh11:=lt_or_ge (k+i-2*c) 1
       ·obtain h62|h62|h62:=h62
        ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h52,h6,h62]
        ·exfalso;linarith only[h2,h25,h3,h4,h42.1,h62,hh11]
        ·obtain hh13|hh13:=lt_or_ge (c) 1
         ·exfalso;linarith only[hh11,hh13,hh6]
         ·obtain h24|h24|h24:=h24
          ·exfalso;linarith only[h24,hh13]
          ·obtain hh20|hh20:=lt_or_ge (c) 2
           ·exfalso;linarith only[h24,hh11,hh20]
           ·obtain hh21|hh21:=lt_or_ge ((r-e)/2) 3
            ·exfalso;linarith only[bad,h12.2,h23,h25,h26,h34,h42.1,h44,h6,h62,hh20,hh21]
            ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h34,h42.1,h44,h6,h62,hh21]
          ·obtain hh20|hh20:=lt_or_ge ((r-e)/2) 3
           ·exfalso;linarith only[bad,h12.2,h23,h24,h25,h26,h34,h42.1,h44,h6,h62,hh20]
           ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h34,h42.1,h44,h6,h62,hh20]
       ·exfalso;linarith only[bad,h0,h1,h11,h26,h34,h42.2,h44,h6,h61,hh11]
      ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1
       ·exfalso;linarith only[h12.2,h44,h6,hh11]
       ·obtain hh12|hh12:=lt_or_ge (c) 1
        ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h34,h42.1,h54,h6,h63,hh11,hh12]
        ·obtain h62|h62|h62:=h62
         ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h52,h6,h62]
         ·exfalso;linarith only[bad,h0,h2,h25,h34,h4,h42.1,h6,h61,h62,hh12]
         ·obtain h24|h24|h24:=h24
          ·exfalso;linarith only[h24,hh12]
          ·obtain h27|h27:=h27
           ·exfalso;linarith only[h27,hh12]
           ·obtain hh17|hh17:=lt_or_ge (k+i-2*c) 1
            ·obtain hh18|hh18:=lt_or_ge (c) 2
             ·exfalso;linarith only[h24,hh17,hh18]
             ·obtain hh19|hh19:=lt_or_ge ((r-e)/2) 3
              ·exfalso;linarith only[bad,h12.2,h23,h25,h26,h27,h34,h42.1,h6,h62,hh18,hh19]
              ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h27,h34,h42.1,h6,h62,hh19]
            ·exfalso;linarith only[bad,h0,h1,h24,h26,h27,h34,h42.2,h6,h62,hh17]
          ·obtain hh17|hh17:=lt_or_ge ((r-e)/2) 3
           ·exfalso;linarith only[bad,h12.2,h23,h24,h25,h26,h34,h4,h42.1,h6,h62,hh17]
           ·obtain h27|h27:=h27
            ·exfalso;linarith only[h24,h27]
            ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h26,h27,h34,h42.1,h6,h62,hh17]
   ·obtain h62|h62|h62:=h62
    ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h53,h61,h62]
    ·obtain hh7|hh7:=lt_or_ge (k+i-2*c) 1
     ·exfalso;linarith only[h2,h25,h3,h4,h42.1,h62,hh7]
     ·obtain h36|h36:=h36
      ·obtain h63|h63|h63:=h63
       ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h53,h61,h63]
       ·exfalso;linarith only[bad,h2,h25,h34,h36,h37,h42.1,h5,h53,h61,h63]
       ·exfalso;linarith only[bad,h0,h1,h34,h36,h42.2,h46,h5,h61,h63,hh7]
      ·obtain h44|h44:=h44
       ·exfalso;linarith only[bad,h1,h25,h34,h36,h42.2,h44,h47,h61,h9,hh7]
       ·obtain h63|h63|h63:=h63
        ·exfalso;linarith only[bad,h0,h2,h25,h3,h33,h34,h35,h47,h53,h61,h63]
        ·exfalso;linarith only[bad,h2,h25,h34,h36,h4,h42.1,h53,h54,h61,h63]
        ·obtain hh12|hh12:=lt_or_ge ((r-e)/2) 1
         ·exfalso;linarith only[h12.2,h44,h6,hh12]
         ·obtain h27|h27:=h27
          ·exfalso;linarith only[bad,h0,h12.1,h2,h25,h27,h34,h36,h42.1,h54,h63,hh12]
          ·exfalso;linarith only[bad,h0,h1,h12.1,h27,h34,h36,h42.2,h61,h63,hh12,hh7]
    ·exfalso;linarith only[bad,h2,h23,h25,h26,h34,h42.1,h46,h5,h54,h62]
 ·have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h33 : 0 <= e-i := by clear * - no ge;omega
  have h38 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
  have h39 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
  have h40 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  obtain hh0|hh0:=lt_or_ge (k+i) 21
  ·exfalso;linarith only[bad,h0,h10,h19,h2,h22,h25,h3,h30,h31,h38.1,h6,hh0]
  ·obtain hh1|hh1:=lt_or_ge w 42
   ·exfalso;linarith only[bad,h0,h10,h19,h2,h22,h25,h30,h31,h38.1,h6,hh0,hh1]
   ·obtain hh2|hh2:=lt_or_ge (((k-r+w+e)/2)) 21
    ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h28.2,h3,h30,h31,h38.1,hh0,hh1,hh2]
    ·obtain hh3|hh3:=lt_or_ge ((k-r+w+e)/4) 11
     ·exfalso;linarith only[bad,h0,h19,h2,h20.2,h22,h25,h29,h3,h31,h38.1,h6,hh0,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (((k-r+w+e)/2)) 22
      ·exfalso;linarith only[h20.1,h28.2,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (k+i) 22
       ·exfalso;linarith only[bad,h19,h2,h22,h25,h28.1,h29,h3,h38.1,h40,h6,h9,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge y 0
        ·obtain hh7|hh7:=lt_or_ge (k-r+w) 44
         ·exfalso;linarith only[h29,h6,hh4,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge ((k-r+w)/2) 22
          ·exfalso;linarith only[h18.2,hh7,hh8]
          ·obtain h27|h27:=h27
           ·obtain hh10|hh10:=lt_or_ge ((g/32)) 2
            ·exfalso;linarith only[bad,h0,h1,h13.2,h17,h22,h27,h29,h30,h38.1,h39,h40,hh10,hh4,hh7,hh8]
            ·exfalso;linarith only[bad,h0,h10,h13.1,h19,h2,h22,h25,h3,h30,h38.1,h40,h6,hh10]
           ·obtain hh10|hh10:=lt_or_ge (c) 1
            ·obtain hh11|hh11:=lt_or_ge ((g/32)) 2
             ·exfalso;linarith only[bad,h0,h1,h13.2,h17,h22,h29,h30,h38.1,h39,h40,hh10,hh11,hh4,hh7,hh8]
             ·exfalso;linarith only[bad,h0,h13.1,h19,h2,h22,h25,h3,h30,h38.1,h40,h6,h9,hh11]
            ·obtain hh11|hh11:=lt_or_ge (k+i) 24
             ·exfalso;linarith only[bad,h17,h2,h22,h25,h3,h30,h31,h38.1,h4,h6,hh10,hh11,hh8]
             ·obtain hh12|hh12:=lt_or_ge w 45
              ·exfalso;linarith only[bad,h0,h1,h17,h22,h27,h30,h31,h38.1,h6,hh10,hh11,hh12,hh8]
              ·obtain hh13|hh13:=lt_or_ge (c) 2
               ·obtain hh14|hh14:=lt_or_ge (a/2) 2
                ·exfalso;linarith only[h14.2,h22,hh10,hh14]
                ·obtain hh15|hh15:=lt_or_ge ((g/32)) 2
                 ·obtain hh16|hh16:=lt_or_ge (((k-r+w+e)/2)) 23
                  ·exfalso;linarith only[bad,h13.2,h19,h2,h25,h28.2,h30,h33,h5,hh11,hh12,hh13,hh15,hh16]
                  ·exfalso;linarith only[bad,h0,h1,h13.2,h19,h22,h27,h29,h38.1,h40,h6,hh13,hh15,hh16,hh6]
                 ·exfalso;linarith only[bad,h0,h13.1,h14.1,h19,h2,h22,h25,h3,h30,h38.1,h40,h6,hh14,hh15]
               ·obtain hh14|hh14:=lt_or_ge ((r-e)/2) 13
                ·exfalso;linarith only[h12.2,h22,h3,h31,h38.1,h4,h40,h6,hh13,hh14]
                ·obtain hh15|hh15:=lt_or_ge (((k-r+w+e)/2)) 23
                 ·exfalso;linarith only[bad,h0,h17,h19,h2,h22,h25,h28.2,h3,h30,h31,h38.1,hh13,hh15,hh8]
                 ·obtain hh16|hh16:=lt_or_ge ((k-r+w+e)/4) 12
                  ·exfalso;linarith only[h20.2,h29,hh15,hh16,hh6]
                  ·obtain hh17|hh17:=lt_or_ge (((k-r+w+e)/2)) 24
                   ·exfalso;linarith only[h20.1,h28.2,hh16,hh17]
                   ·obtain hh18|hh18:=lt_or_ge ((k-r+w)/2) 24
                    ·exfalso;linarith only[h18.2,h29,h6,hh17,hh18,hh6]
                    ·obtain hh19|hh19:=lt_or_ge (D) 0
                     ·obtain hh20|hh20:=lt_or_ge (k+i) 28
                      ·exfalso;linarith only[h17,h2,h22,h25,h3,h33,h38.1,h40,hh13,hh18,hh19,hh20]
                      ·obtain hh21|hh21:=lt_or_ge ((r-e)/2) 14
                       ·exfalso;linarith only[bad,h1,h12.2,h17,h19,h22,h25,h27,h30,h38.1,h40,h6,hh18,hh20,hh21]
                       ·obtain hh22|hh22:=lt_or_ge (k+i) 29
                        ·exfalso;linarith only[bad,h0,h12.1,h19,h2,h22,h25,h3,h30,h38.1,h5,hh13,hh21,hh22]
                        ·obtain hh23|hh23:=lt_or_ge (r) 29
                         ·exfalso;linarith only[bad,h1,h12.1,h19,h22,h27,h30,h31,h33,h38.1,h40,hh21,hh22,hh23]
                         ·obtain hh24|hh24:=lt_or_ge w 49
                          ·exfalso;linarith only[bad,h0,h1,h17,h22,h27,h30,h31,h38.1,h6,hh18,hh19,hh23,hh24]
                          ·obtain hh25|hh25:=lt_or_ge (((k-r+w+e)/2)) 25
                           ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h28.2,h3,h30,h38.1,hh22,hh23,hh24,hh25]
                           ·obtain hh27|hh27:=lt_or_ge ((k-r+w+e)/4) 13
                            ·exfalso;linarith only[h20.2,h29,hh25,hh27,hh6]
                            ·obtain hh28|hh28:=lt_or_ge (((k-r+w+e)/2)) 26
                             ·exfalso;linarith only[h20.1,h28.2,hh27,hh28]
                             ·obtain hh29|hh29:=lt_or_ge (k-r+w) 52
                              ·exfalso;linarith only[h29,h6,hh28,hh29,hh6]
                              ·obtain hh30|hh30:=lt_or_ge ((k-r+w)/2) 26
                               ·exfalso;linarith only[h18.2,hh29,hh30]
                               ·obtain hh31|hh31:=lt_or_ge (e) 1
                                ·obtain hh32|hh32:=lt_or_ge ((g/32)) 2
                                 ·exfalso;linarith only[bad,h0,h13.2,h17,h19,h2,h22,h25,h27,h30,h38.1,h40,hh30,hh31,hh32]
                                 ·exfalso;linarith only[bad,h0,h13.1,h19,h2,h22,h25,h3,h30,h38.1,h40,hh13,hh31,hh32]
                                ·obtain hh32|hh32:=lt_or_ge (((k-r+w+e)/2)) 27
                                 ·exfalso;linarith only[h17,h28.2,hh19,hh30,hh31,hh32]
                                 ·obtain hh33|hh33:=lt_or_ge ((k-r+w+e)/4) 14
                                  ·exfalso;linarith only[h20.2,h29,hh32,hh33,hh6]
                                  ·obtain hh34|hh34:=lt_or_ge (((k-r+w+e)/2)) 28
                                   ·exfalso;linarith only[h20.1,h28.2,hh33,hh34]
                                   ·obtain hh35|hh35:=lt_or_ge ((g/32)) 2
                                    ·exfalso;linarith only[bad,h0,h13.2,h19,h2,h22,h25,h27,h29,h30,h38.1,h40,h6,hh34,hh35]
                                    ·exfalso;linarith only[bad,h0,h13.1,h19,h2,h22,h25,h3,h30,h38.1,h40,h6,hh13,hh35]
                     ·exfalso;linarith only[bad,h0,h12.1,h2,h22,h25,h3,h30,h38.1,h40,h6,hh13,hh14,hh19]
        ·exfalso;linarith only[bad,h0,h19,h2,h22,h25,h31,h38.1,h39,h40,h6,hh5,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
