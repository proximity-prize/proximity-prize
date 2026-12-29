import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
theorem uCD9 {i b v k r e w g a z u n D:ℤ} (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (ds:z+a+2*g-w-r-e-1<=D+u) :
 0<=157*k+159*r-2*e+69*w-298*g+88*i+157*D
 := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 simp only [pow_zero,one_mul,cond_true] at cs
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 .have h0 : -1 <= D := by clear * - tw lo en eu;omega
  have h1 : -i <= k := by clear * - ki;omega
  have h2 : 0 <= a := by clear * - an;omega
  have h3 : 0 <= e := by clear * - en eu;omega
  have h4 : 0 <= v := by clear * - ii vn iv;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1 := by clear * - bad;omega
  have h6 : 4*v-3*i <= 2*k-w := by clear * - bn so vn;omega
  have h7 : 8*((e+u)/8)-2*e-u <= D := by clear * - tw lo en eu;omega
  have h8 : 8*((e+u)/8) <= e+u := by clear * - tw;omega
  have h10 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
  have h12 : e <= r := by clear * - er rn en eu;omega
  have h13 : g = 0 := by clear * - g0;omega
  have h14 : i <= 1 := by clear * - ii vn iv;omega
  have h15 : u = z+k-r+w := by clear * - ord;omega
  have h16 : w <= r+i := by clear * - wi;omega
  have h17 : z+a+2*g-w-r-e-1 <= D+u := by clear * - ds;omega
  have h18 : z = 32*(z/32) := by clear * - zd;omega
  have br2 : ((e+u)/8)-4*(z/32) <= -1 \/ 0 <= ((e+u)/8)-4*(z/32) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  .linarith only [a2_0_0, h0, h1, h10, h13, h14, h15, h17, h18, h2, h3, h5]
  .have br3 : e <= 0 \/ 1 <= e := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   .linarith only [a2_1_0, a3_0_0, h12, h13, h15, h16, h18, h5, h7]
   .linarith only [a2_1_0, a3_1_0, h0, h12, h13, h15, h18, h4, h5, h6, h8]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 .have h0 : -1 <= D := by clear * - tw lo en eu;omega
  have h1 : -i <= k := by clear * - ki;omega
  have h2 : 0 <= a := by clear * - an;omega
  have h3 : 0 <= e := by clear * - en eu;omega
  have h4 : 0 <= r := by clear * - er rn en eu;omega
  have h5 : 0 <= v := by clear * - ii vn iv;omega
  have h6 : 0 <= z := by clear * - zn;omega
  have h7 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1 := by clear * - bad;omega
  have h8 : 2*g <= w+r \/ 2*g-i <= r := by clear * - far;omega
  have h9 : 32 <= g := by clear * - ge gd;omega
  have h10 : 4*v-3*i <= 2*k-w := by clear * - bn so vn;omega
  have h11 : 8*((e+u)/8)-2*e-u <= D := by clear * - tw lo en eu;omega
  have h12 : 8*((e+u)/8) <= e+u := by clear * - tw;omega
  have h17 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
  have h18 : e <= 1 := by clear * - en eu;omega
  have h19 : g = 32*(g/32) := by clear * - ge gd;omega
  have h20 : g <= r := by clear * - gr;omega
  have h21 : i <= 1 := by clear * - ii vn iv;omega
  have h22 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h23 : u+2*e-8*((e+u)/8)-2 <= D := by clear * - tw lo en eu;omega
  have h24 : u = z+k-r+w := by clear * - ord;omega
  have h25 : z+a+2*g-w-r-e-1 <= D+u := by clear * - ds;omega
  have h26 : z = 0 := by clear * - zz;omega
  have br2 : ((e+u)/8) <= 0 \/ 1 <= ((e+u)/8) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only [a2_0_0, a3_0_0, h0, h10, h17, h21, h24, h3, h5, h6, h7, h9]
   .linarith only [a2_0_0, a3_1_0, h0, h1, h17, h2, h21, h24, h25, h6, h7, h9]
  .have br3 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   .obtain a4_0_0|a4_1_0:=h8
    .have br5 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     .have br6 : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      .linarith only [a4_0_0, a5_0_0, a6_0_0, h10, h18, h21, h22, h23, h24, h5, h6, h7, h9]
      .linarith only [a2_1_0, a3_0_0, a6_1_0, h10, h11, h17, h19, h22, h24, h26, h5, h7]
     .linarith only [a3_0_0, a5_1_0, h0, h10, h12, h18, h19, h20, h24, h26, h5, h7]
    .linarith only [a2_1_0, a4_1_0, h0, h10, h12, h18, h21, h24, h26, h4, h5, h7]
   .obtain a4_0_0|a4_1_0:=h8
    .linarith only [a3_1_0, a4_0_0, h0, h10, h18, h19, h20, h21, h5, h7]
    .linarith only [a2_1_0, a3_1_0, a4_1_0, h0, h10, h12, h18, h19, h21, h24, h26, h5, h7]
 .obtain ⟨dn,de⟩:=nd un np (by clear * - ge;omega)
  have h0 : 0 <= D := by clear * - dn np;omega
  have h1 : 0 <= a := by clear * - an;omega
  have h2 : 0 <= e := by clear * - en eu;omega
  have h3 : 0 <= v := by clear * - ii vn iv;omega
  have h4 : 0 <= z := by clear * - zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1 := by clear * - bad;omega
  have h6 : 32 <= g := by clear * - ge gd;omega
  have h7 : 4*v-3*i <= 2*k-w := by clear * - bn so vn;omega
  have h8 : D+e <= 0 \/ D+2*e = 8*((D+2*e)/8) := by clear * - de;omega
  have h17 : a+2*g-w-r <= n \/ 2*g-r-i <= 2*n := by clear * - nv;omega
  have h19 : e <= 1 := by clear * - en eu;omega
  have h20 : g = 32*(g/32) := by clear * - ge gd;omega
  have h21 : i <= 1 := by clear * - ii vn iv;omega
  have h22 : n-1 <= D := by clear * - dn np;omega
  have h23 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h24 : u = 0 := by clear * - un;omega
  have h25 : u = z+k-r+w := by clear * - ord;omega
  have h26 : z+a+2*g-w-r-e-1 <= D+u := by clear * - ds;omega
  have h27 : z = 0 := by clear * - zz;omega
  obtain a2_0_0|a2_1_0:=h17
  .linarith only [a2_0_0, h0, h1, h19, h21, h22, h24, h25, h3, h4, h5, h6, h7]
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only [a2_1_0, a3_0_0, h2, h21, h22, h24, h25, h27, h3, h5, h6, h7]
   .have br4 : e <= 0 \/ 1 <= e := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    .linarith only [a2_1_0, a4_0_0, h1, h21, h22, h24, h25, h26, h3, h4, h5, h6, h7]
    .have br5 : ((D+2*e)/8) <= 2 \/ 3 <= ((D+2*e)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     .linarith only [a2_1_0, a3_1_0, a4_1_0, a5_0_0, h21, h22, h24, h25, h27, h3, h5, h6, h7]
     .have br6 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      .have br7 : ((r-e)/2) <= 11 \/ 12 <= ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       .have br8 : ((D+2*e)/8) <= 3 \/ 4 <= ((D+2*e)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        .linarith only [a3_1_0, a7_0_0, a8_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
        .have br9 : ((r-e)/2) <= 8 \/ 9 <= ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         .have br10 : ((D+2*e)/8) <= 4 \/ 5 <= ((D+2*e)/8) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          .linarith only [a10_0_0, a3_1_0, a9_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
          .have br11 : ((r-e)/2) <= 6 \/ 7 <= ((r-e)/2) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           .have br12 : ((D+2*e)/8) <= 5 \/ 6 <= ((D+2*e)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            .linarith only [a11_0_0, a12_0_0, a3_1_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
            .linarith only [a12_1_0, a3_1_0, h1, h19, h21, h24, h25, h26, h3, h4, h5, h6, h7]
           .linarith only [a10_1_0, a11_1_0, a3_1_0, a6_0_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
         .linarith only [a3_1_0, a6_0_0, a8_1_0, a9_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
       .linarith only [a3_1_0, a5_1_0, a6_0_0, a7_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
      .linarith only [a6_1_0, h0, h1, h19, h20, h21, h24, h25, h26, h3, h4, h5, h7]
 .have h0 : -1 <= D := by clear * - tw lo en eu;omega
  have h1 : 0 <= a := by clear * - an;omega
  have h2 : 0 <= e := by clear * - en eu;omega
  have h3 : 0 <= v := by clear * - ii vn iv;omega
  have h4 : 0 <= z := by clear * - zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1 := by clear * - bad;omega
  have h6 : 32 <= g := by clear * - ge gd;omega
  have h7 : 4*v-3*i <= 2*k-w := by clear * - bn so vn;omega
  have h8 : 8*((e+u)/8)-2*e-u <= D := by clear * - tw lo en eu;omega
  have h9 : 8*((e+u)/8) <= e+u := by clear * - tw;omega
  have h23 : e+u <= 8*((e+u)/8)+1 := by clear * - tw;omega
  have h25 : e <= 1 := by clear * - en eu;omega
  have h26 : g = 32*(g/32) := by clear * - ge gd;omega
  have h28 : i <= 1 := by clear * - ii vn iv;omega
  have h29 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h30 : u+2*e-8*((e+u)/8)-2 <= D := by clear * - tw lo en eu;omega
  have h31 : u = z+k-r+w := by clear * - ord;omega
  have h32 : w = 2*g+a-r := by clear * - wm;omega
  have h33 : w <= 2*r+i-4*v := by clear * - wv;omega
  have h35 : z = 0 := by clear * - zz;omega
  have br2 : ((e+u)/8) <= 5 \/ 6 <= ((e+u)/8) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  .have br3 : ((r-e)/2) <= 10 \/ 11 <= ((r-e)/2) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   .linarith only [a2_0_0, a3_0_0, h1, h23, h25, h28, h29, h3, h31, h32, h4, h6, h7]
   .have br4 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    .have br5 : ((e+u)/8) <= 4 \/ 5 <= ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     .have br6 : e <= 0 \/ 1 <= e := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      .have br7 : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       .linarith only [a5_0_0, a6_0_0, a7_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
       .have br8 : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        .have br9 : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         .linarith only [a6_0_0, a8_0_0, a9_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
         .have br10 : w <= 36 \/ 37 <= w := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          .have br11 : i <= 0 \/ 1 <= i := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           .linarith only [a11_0_0, a8_0_0, h0, h1, h2, h3, h30, h31, h32, h4, h5, h6, h7]
           .have br12 : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            .have br13 : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2) := by clear * - i;omega
             obtain a13_0_0|a13_1_0:=br13
             .linarith only [a12_0_0, a13_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
             .have br14 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
              obtain a14_0_0|a14_1_0:=br14
              .have br15 : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2) := by clear * - i;omega
               obtain a15_0_0|a15_1_0:=br15
               .linarith only [a14_0_0, a15_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
               .linarith only [a14_0_0, a15_1_0, h0, h1, h2, h23, h28, h29, h3, h31, h32, h4, h5, h7]
              .linarith only [a13_1_0, a14_1_0, a4_0_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h9]
            .linarith only [a10_0_0, a11_1_0, a12_1_0, a4_0_0, a9_1_0, h26, h29, h31, h35, h5, h8]
          .linarith only [a10_1_0, a4_0_0, a8_0_0, h23, h26, h28, h3, h31, h4, h5, h7, h8]
        .linarith only [a4_0_0, a7_1_0, a8_1_0, h23, h26, h29, h3, h31, h35, h5, h7, h8]
      .have br7 : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       .have br8 : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        .linarith only [a7_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        .have br9 : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         .have br10 : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          .linarith only [a10_0_0, a9_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
          .have br11 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           .linarith only [a11_0_0, a6_1_0, h1, h28, h3, h30, h31, h32, h4, h5, h6, h7, h9]
           .linarith only [a10_1_0, a11_1_0, a4_0_0, a6_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
         .linarith only [a4_0_0, a6_1_0, a8_1_0, a9_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
       .have br8 : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        .linarith only [a5_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        .linarith only [a4_0_0, a6_1_0, a7_1_0, a8_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
     .linarith only [a3_1_0, a4_0_0, a5_1_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h8]
    .linarith only [a2_0_0, a4_1_0, h1, h2, h26, h28, h3, h30, h31, h32, h4, h5, h7, h9]
  .have br3 : ((e+u)/8) <= 10 \/ 11 <= ((e+u)/8) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   .have br4 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    .linarith only [a2_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    .linarith only [a3_0_0, a4_1_0, h0, h1, h2, h23, h26, h28, h3, h31, h32, h4, h5, h7]
   .have br4 : (g/32) <= 2 \/ 3 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    .linarith only [a3_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    .linarith only [a4_1_0, h0, h1, h25, h26, h28, h3, h32, h33, h5, h7]
end ProximityPrize.SubmissionBinaryLower.T60
