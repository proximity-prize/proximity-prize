import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
section _Merged_FlatZero72
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
lemma uCD9 {i b v k r e w g a z u n D:ℤ}(ft:Frame 5 0 i b v k r e w g a z u n D)(c:(e+u)%8<=1)(nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))(ds:z+a+2*g-w-r-e-1<=D+u) :
 0<=157*k+159*r-2*e+69*w-298*g+88*i+157*D
:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord gd zd;simp only[pow_zero,one_mul,cond_true] at cs
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 .have h0 : -1 <= D:=by clear*-c lo en eu;omega
  have h1 : -i <= k:=by clear*-ki;omega
  have h2 : 0 <= a:=by clear*-an;omega
  have h3 : 0 <= e:=by clear*-en eu;omega
  have h4 : 0 <= v:=by clear*-ii vn iv;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1:=by clear*-bad;omega
  have h6 : 4*v-3*i <= 2*k-w:=by clear*-bn so vn;omega
  have h7 : 8*((e+u)/8)-2*e-u <= D:=by clear*-c lo en eu;omega
  have h8 : 8*((e+u)/8) <= e+u:=by clear*-c;omega
  have h10 : e+u <= 8*((e+u)/8)+1:=by clear*-c;omega
  have h12 : e <= r:=by clear*-er rn en eu;omega
  have h13 : g = 0:=by clear*-g0;omega
  have h14 : i <= 1:=by clear*-ii vn iv;omega
  have h15 : u = z+k-r+w:=by clear*-ord;omega
  have h16 : w <= r+i:=by clear*-wi;omega
  have h17 : z+a+2*g-w-r-e-1 <= D+u:=by clear*-ds;omega
  have h18 : z = 32*(z/32):=by clear*-zd;omega
  have m : ((e+u)/8)-4*(z/32) <= -1 \/ 0 <= ((e+u)/8)-4*(z/32):=by clear*-i;omega
  obtain a2_0_0|a2_1_0:=m
  .linarith only[a2_0_0,h0,h1,h10,h13,h14,h15,h17,h18,h2,h3,h5]
  .have d : e <= 0 \/ 1 <= e:=by clear*-i;omega
   obtain a3_0_0|a3_1_0:=d
   .linarith only[a2_1_0,a3_0_0,h12,h13,h15,h16,h18,h5,h7]
   .linarith only[a2_1_0,a3_1_0,h0,h12,h13,h15,h18,h4,h5,h6,h8]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 .have h0 : -1 <= D:=by clear*-c lo en eu;omega
  have h1 : -i <= k:=by clear*-ki;omega
  have h2 : 0 <= a:=by clear*-an;omega
  have h3 : 0 <= e:=by clear*-en eu;omega
  have h4 : 0 <= r:=by clear*-er rn en eu;omega
  have h5 : 0 <= v:=by clear*-ii vn iv;omega
  have h6 : 0 <= z:=by clear*-zn;omega
  have h7 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1:=by clear*-bad;omega
  have h8 : 2*g <= w+r \/ 2*g-i <= r:=by clear*-far;omega
  have h9 : 32 <= g:=by clear*-ge gd;omega
  have h10 : 4*v-3*i <= 2*k-w:=by clear*-bn so vn;omega
  have h11 : 8*((e+u)/8)-2*e-u <= D:=by clear*-c lo en eu;omega
  have h12 : 8*((e+u)/8) <= e+u:=by clear*-c;omega
  have h17 : e+u <= 8*((e+u)/8)+1:=by clear*-c;omega
  have h18 : e <= 1:=by clear*-en eu;omega
  have h19 : g = 32*(g/32):=by clear*-ge gd;omega
  have h20 : g <= r:=by clear*-gr;omega
  have h21 : i <= 1:=by clear*-ii vn iv;omega
  have h22 : r = e+2*((r-e)/2):=by clear*-er rn en eu;omega
  have h23 : u+2*e-8*((e+u)/8)-2 <= D:=by clear*-c lo en eu;omega
  have h24 : u = z+k-r+w:=by clear*-ord;omega
  have h25 : z+a+2*g-w-r-e-1 <= D+u:=by clear*-ds;omega
  have h26 : z = 0:=by clear*-zz;omega
  have m : ((e+u)/8) <= 0 \/ 1 <= ((e+u)/8):=by clear*-i;omega
  obtain a2_0_0|a2_1_0:=m
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only[a2_0_0,a3_0_0,h0,h10,h17,h21,h24,h3,h5,h6,h7,h9]
   .linarith only[a2_0_0,a3_1_0,h0,h1,h17,h2,h21,h24,h25,h6,h7,h9]
  .have d : (g/32) <= 1 \/ 2 <= (g/32):=by clear*-i;omega
   obtain a3_0_0|a3_1_0:=d
   .obtain a4_0_0|a4_1_0:=h8
    .have o : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8):=by clear*-i;omega
     obtain a5_0_0|a5_1_0:=o
     .have p : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2):=by clear*-i;omega
      obtain a6_0_0|a6_1_0:=p
      .linarith only[a4_0_0,a5_0_0,a6_0_0,h10,h18,h21,h22,h23,h24,h5,h6,h7,h9]
      .linarith only[a2_1_0,a3_0_0,a6_1_0,h10,h11,h17,h19,h22,h24,h26,h5,h7]
     .linarith only[a3_0_0,a5_1_0,h0,h10,h12,h18,h19,h20,h24,h26,h5,h7]
    .linarith only[a2_1_0,a4_1_0,h0,h10,h12,h18,h21,h24,h26,h4,h5,h7]
   .obtain a4_0_0|a4_1_0:=h8
    .linarith only[a3_1_0,a4_0_0,h0,h10,h18,h19,h20,h21,h5,h7]
    .linarith only[a2_1_0,a3_1_0,a4_1_0,h0,h10,h12,h18,h19,h21,h24,h26,h5,h7]
 .obtain ⟨dn,de⟩:=nd un np (by clear*-ge;omega)
  have h0 : 0 <= D:=by clear*-dn np;omega
  have h1 : 0 <= a:=by clear*-an;omega
  have h2 : 0 <= e:=by clear*-en eu;omega
  have h3 : 0 <= v:=by clear*-ii vn iv;omega
  have h4 : 0 <= z:=by clear*-zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1:=by clear*-bad;omega
  have h6 : 32 <= g:=by clear*-ge gd;omega
  have h7 : 4*v-3*i <= 2*k-w:=by clear*-bn so vn;omega
  have h8:D+e <= 0 \/ D+2*e = 8*((D+2*e)/8):=by clear*-de;omega
  have h17 : a+2*g-w-r <= n \/ 2*g-r-i <= 2*n:=by clear*-nv;omega
  have h19 : e <= 1:=by clear*-en eu;omega
  have h20 : g = 32*(g/32):=by clear*-ge gd;omega
  have h21 : i <= 1:=by clear*-ii vn iv;omega
  have h22 : n-1 <= D:=by clear*-dn np;omega
  have h23 : r = e+2*((r-e)/2):=by clear*-er rn en eu;omega
  have h24 : u = 0:=by clear*-un;omega
  have h25 : u = z+k-r+w:=by clear*-ord;omega
  have h26 : z+a+2*g-w-r-e-1 <= D+u:=by clear*-ds;omega
  have h27 : z = 0:=by clear*-zz;omega
  obtain a2_0_0|a2_1_0:=h17
  .linarith only[a2_0_0,h0,h1,h19,h21,h22,h24,h25,h3,h4,h5,h6,h7]
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only[a2_1_0,a3_0_0,h2,h21,h22,h24,h25,h27,h3,h5,h6,h7]
   .have f : e <= 0 \/ 1 <= e:=by clear*-i;omega
    obtain a4_0_0|a4_1_0:=f
    .linarith only[a2_1_0,a4_0_0,h1,h21,h22,h24,h25,h26,h3,h4,h5,h6,h7]
    .have o : ((D+2*e)/8) <= 2 \/ 3 <= ((D+2*e)/8):=by clear*-i;omega
     obtain a5_0_0|a5_1_0:=o
     .linarith only[a2_1_0,a3_1_0,a4_1_0,a5_0_0,h21,h22,h24,h25,h27,h3,h5,h6,h7]
     .have p : (g/32) <= 1 \/ 2 <= (g/32):=by clear*-i;omega
      obtain a6_0_0|a6_1_0:=p
      .have q : ((r-e)/2) <= 11 \/ 12 <= ((r-e)/2):=by clear*-i;omega
       obtain a7_0_0|a7_1_0:=q
       .have h : ((D+2*e)/8) <= 3 \/ 4 <= ((D+2*e)/8):=by clear*-i;omega
        obtain a8_0_0|a8_1_0:=h
        .linarith only[a3_1_0,a7_0_0,a8_0_0,h1,h19,h21,h23,h24,h25,h26,h3,h4,h6,h7]
        .have s : ((r-e)/2) <= 8 \/ 9 <= ((r-e)/2):=by clear*-i;omega
         obtain a9_0_0|a9_1_0:=s
         .have j : ((D+2*e)/8) <= 4 \/ 5 <= ((D+2*e)/8):=by clear*-i;omega
          obtain a10_0_0|a10_1_0:=j
          .linarith only[a10_0_0,a3_1_0,a9_0_0,h1,h19,h21,h23,h24,h25,h26,h3,h4,h6,h7]
          .have l : ((r-e)/2) <= 6 \/ 7 <= ((r-e)/2):=by clear*-i;omega
           obtain a11_0_0|a11_1_0:=l
           .have t : ((D+2*e)/8) <= 5 \/ 6 <= ((D+2*e)/8):=by clear*-i;omega
            obtain a12_0_0|a12_1_0:=t
            .linarith only[a11_0_0,a12_0_0,a3_1_0,h1,h19,h21,h23,h24,h25,h26,h3,h4,h6,h7]
            .linarith only[a12_1_0,a3_1_0,h1,h19,h21,h24,h25,h26,h3,h4,h5,h6,h7]
           .linarith only[a10_1_0,a11_1_0,a3_1_0,a6_0_0,h19,h20,h23,h24,h25,h27,h3,h5,h7]
         .linarith only[a3_1_0,a6_0_0,a8_1_0,a9_1_0,h19,h20,h23,h24,h25,h27,h3,h5,h7]
       .linarith only[a3_1_0,a5_1_0,a6_0_0,a7_1_0,h19,h20,h23,h24,h25,h27,h3,h5,h7]
      .linarith only[a6_1_0,h0,h1,h19,h20,h21,h24,h25,h26,h3,h4,h5,h7]
 .have h0 : -1 <= D:=by clear*-c lo en eu;omega
  have h1 : 0 <= a:=by clear*-an;omega
  have h2 : 0 <= e:=by clear*-en eu;omega
  have h3 : 0 <= v:=by clear*-ii vn iv;omega
  have h4 : 0 <= z:=by clear*-zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D <= -1:=by clear*-bad;omega
  have h6 : 32 <= g:=by clear*-ge gd;omega
  have h7 : 4*v-3*i <= 2*k-w:=by clear*-bn so vn;omega
  have h8 : 8*((e+u)/8)-2*e-u <= D:=by clear*-c lo en eu;omega
  have h9 : 8*((e+u)/8) <= e+u:=by clear*-c;omega
  have h23 : e+u <= 8*((e+u)/8)+1:=by clear*-c;omega
  have h25 : e <= 1:=by clear*-en eu;omega
  have h26 : g = 32*(g/32):=by clear*-ge gd;omega
  have h28 : i <= 1:=by clear*-ii vn iv;omega
  have h29 : r = e+2*((r-e)/2):=by clear*-er rn en eu;omega
  have h30 : u+2*e-8*((e+u)/8)-2 <= D:=by clear*-c lo en eu;omega
  have h31 : u = z+k-r+w:=by clear*-ord;omega
  have h32 : w = 2*g+a-r:=by clear*-wm;omega
  have h33 : w <= 2*r+i-4*v:=by clear*-wv;omega
  have h35 : z = 0:=by clear*-zz;omega
  have m : ((e+u)/8) <= 5 \/ 6 <= ((e+u)/8):=by clear*-i;omega
  obtain a2_0_0|a2_1_0:=m
  .have d : ((r-e)/2) <= 10 \/ 11 <= ((r-e)/2):=by clear*-i;omega
   obtain a3_0_0|a3_1_0:=d
   .linarith only[a2_0_0,a3_0_0,h1,h23,h25,h28,h29,h3,h31,h32,h4,h6,h7]
   .have f : (g/32) <= 1 \/ 2 <= (g/32):=by clear*-i;omega
    obtain a4_0_0|a4_1_0:=f
    .have o : ((e+u)/8) <= 4 \/ 5 <= ((e+u)/8):=by clear*-i;omega
     obtain a5_0_0|a5_1_0:=o
     .have p : e <= 0 \/ 1 <= e:=by clear*-i;omega
      obtain a6_0_0|a6_1_0:=p
      .have q : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2):=by clear*-i;omega
       obtain a7_0_0|a7_1_0:=q
       .linarith only[a5_0_0,a6_0_0,a7_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
       .have h : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8):=by clear*-i;omega
        obtain a8_0_0|a8_1_0:=h
        .have s : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2):=by clear*-i;omega
         obtain a9_0_0|a9_1_0:=s
         .linarith only[a6_0_0,a8_0_0,a9_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
         .have j : w <= 36 \/ 37 <= w:=by clear*-i;omega
          obtain a10_0_0|a10_1_0:=j
          .have l : i <= 0 \/ 1 <= i:=by clear*-i;omega
           obtain a11_0_0|a11_1_0:=l
           .linarith only[a11_0_0,a8_0_0,h0,h1,h2,h3,h30,h31,h32,h4,h5,h6,h7]
           .have t : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8):=by clear*-i;omega
            obtain a12_0_0|a12_1_0:=t
            .have x : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2):=by clear*-i;omega
             obtain a13_0_0|a13_1_0:=x
             .linarith only[a12_0_0,a13_0_0,a6_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
             .have y : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8):=by clear*-i;omega
              obtain a14_0_0|a14_1_0:=y
              .have aa : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2):=by clear*-i;omega
               obtain a15_0_0|a15_1_0:=aa
               .linarith only[a14_0_0,a15_0_0,a6_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
               .linarith only[a14_0_0,a15_1_0,h0,h1,h2,h23,h28,h29,h3,h31,h32,h4,h5,h7]
              .linarith only[a13_1_0,a14_1_0,a4_0_0,h0,h2,h26,h29,h3,h31,h35,h5,h7,h9]
            .linarith only[a10_0_0,a11_1_0,a12_1_0,a4_0_0,a9_1_0,h26,h29,h31,h35,h5,h8]
          .linarith only[a10_1_0,a4_0_0,a8_0_0,h23,h26,h28,h3,h31,h4,h5,h7,h8]
        .linarith only[a4_0_0,a7_1_0,a8_1_0,h23,h26,h29,h3,h31,h35,h5,h7,h8]
      .have q : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8):=by clear*-i;omega
       obtain a7_0_0|a7_1_0:=q
       .have h : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2):=by clear*-i;omega
        obtain a8_0_0|a8_1_0:=h
        .linarith only[a7_0_0,a8_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
        .have s : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8):=by clear*-i;omega
         obtain a9_0_0|a9_1_0:=s
         .have j : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2):=by clear*-i;omega
          obtain a10_0_0|a10_1_0:=j
          .linarith only[a10_0_0,a9_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
          .have l : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8):=by clear*-i;omega
           obtain a11_0_0|a11_1_0:=l
           .linarith only[a11_0_0,a6_1_0,h1,h28,h3,h30,h31,h32,h4,h5,h6,h7,h9]
           .linarith only[a10_1_0,a11_1_0,a4_0_0,a6_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
         .linarith only[a4_0_0,a6_1_0,a8_1_0,a9_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
       .have h : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2):=by clear*-i;omega
        obtain a8_0_0|a8_1_0:=h
        .linarith only[a5_0_0,a8_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
        .linarith only[a4_0_0,a6_1_0,a7_1_0,a8_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
     .linarith only[a3_1_0,a4_0_0,a5_1_0,h0,h2,h26,h29,h3,h31,h35,h5,h7,h8]
    .linarith only[a2_0_0,a4_1_0,h1,h2,h26,h28,h3,h30,h31,h32,h4,h5,h7,h9]
  .have d : ((e+u)/8) <= 10 \/ 11 <= ((e+u)/8):=by clear*-i;omega
   obtain a3_0_0|a3_1_0:=d
   .have f : (g/32) <= 1 \/ 2 <= (g/32):=by clear*-i;omega
    obtain a4_0_0|a4_1_0:=f
    .linarith only[a2_1_0,a4_0_0,h0,h1,h25,h26,h28,h3,h31,h32,h33,h35,h5,h9]
    .linarith only[a3_0_0,a4_1_0,h0,h1,h2,h23,h26,h28,h3,h31,h32,h4,h5,h7]
   .have f : (g/32) <= 2 \/ 3 <= (g/32):=by clear*-i;omega
    obtain a4_0_0|a4_1_0:=f
    .linarith only[a3_1_0,a4_0_0,h0,h1,h25,h26,h28,h3,h31,h32,h33,h35,h5,h9]
    .linarith only[a4_1_0,h0,h1,h25,h26,h28,h3,h32,h33,h5,h7]
end ProximityPrize.SubmissionBinaryLower.T60
end _Merged_FlatZero72
section
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
lemma uCEJ {a:TerminalSiteKind} {s:TerminalPointNumbers} {db d dt b u n D:ℤ}(o:TerminalPointRows a s)(l:ukf db d dt a s)(c:Frame 5 0 a.lowAllowance b a.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(_dbn:0<=db)(p:(s.finalSource+u)%8<=1)(m:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2<=D /\ (D+s.finalSource<=0 \/ 8∣D+2*s.finalSource))(ds:s.secondDenominator+s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
    (2*s.terminalDenominator+s.finalSource)-s.finalSource-1<=D+u) :
  let k:=s.determinantRoot;let e:=s.finalSource;let r:=2*s.terminalDenominator+e;let g:=s.secondNumerator;let w:=g-s.firstDirection;let i:=a.lowAllowance
  404*db+316*d-632*dt<=157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only;have f:=uCD9 c p m ds;rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 .simpa using f
 .obtain ⟨k,r,w,e⟩:=raw.paid o
  have ou:=c.ord;have zd:=c.zd;norm_num at ou zd;have j:=c.lo;have h:=raw.noG;have lo:=raw.low;clear*-k r w e ou zd j h lo;omega
 clear*-f;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private lemma uAeg {v:K[X]}(c:v≠0)(S:Finset L)(a:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have b:planeMap v≠0:=fun he =>
  c ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S a,uec _ _ b,spatialDegree_algebraMap]
set_option maxHeartbeats 4700000 in
lemma uCEI (data:A.TerminalData B r)(a:NativeInputs A r)(J e:K[X])(q:J≠0)(t:e≠0)(p:A.secondG B=J^(2^5))(o:B.den=e^(2^5))(z:(J*e).derivative≠0)(f:EL)(l:rationalDerivative f≠0)(y:rho data=f^(2^0))(cut h j:K[X])(tn:j≠0)(cn:cut≠0)(pn:h≠0)(aa:∀ data:A.TerminalData B r,um0 data cut h j)(h3:Z5.Hard72 (ext (A.terminalY B)) f)(ae:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)(bc:rationalDerivative (uuL A B)=0)
  : uAQp (terminalCoordinates A B r) cut.natDegree h.natDegree j.natDegree:=by
 let ag:=ext (A.terminalY B);let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f);have hp:=at_frame data a 5 0 (by decide) (.inr (by decide)) J e q t p o f l y
 have fn:=Z5.nz l;obtain ⟨δ,de,sites⟩:=uAvA data a J e q t p o z f l y h3;let χ:=rationalDerivative (uuL A B);let den:=ext (planeMap B.den);let af:=ext (planeMap (A.secondG B))
 let c:=S ∪ terminalSupport δ ∪ terminalSupport χ ∪ terminalSupport den ∪
   terminalSupport (ext (planeMap j)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap h))
 have le:S⊆c:=by dsimp only[c];intro x hx;simp[hx]
 have ac:=account data a 5 J e q t p o z c (Finset.subset_union_left.trans le);have dn:=log_sum f fn l c (Finset.subset_union_right.trans le);have ts:=uAeg tn c (by dsimp only[c];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have cs:=uAeg cn c (by dsimp only[c];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have ps:=uAeg pn c (by dsimp only[c];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have pt (x:L) :
    let k:=ord x (ext A.terminalK);let e:=ord x (ext (A.terminalY B));let r:=2*ord x (ext (A.terminalD B))+e;let g:=ord x (ext (planeMap (A.secondG B)));let w:=g-ord x (ext R);let i:=ucY D x;let b:=uem D x;let v:=udQ D x;let d:=ord x (rationalDerivative f/f)
    404*ord x (ext (planeMap cut))+316*ord x (ext (planeMap h))-632*ord x (ext (planeMap j))<=157*k+159*r-2*e+69*w-298*g+88*i+157*d:=by
   obtain ⟨kind,site⟩:=ujT D a.cap x
   obtain ⟨m,pr⟩:=data.point_rows a.p0 a.bn a.qn a.p2 a.q2 a.r2
     a.Tn a.norm a.width a.cap a.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values;have ft:=hp x;rw[ai,av] at ft;dsimp only;rw[ai]
   have nn:0<=ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have st:=sites x;have ab:=uAu9 data x J e p o l y pr ae;have pm:=aa data x m kind site pr;have eq:=ab.1 bc
   have ad:=uCEJ (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft nn st.1 st.2.1 eq
   exact ad
 have pay:=Finset.sum_le_sum (s:=c) (fun x _=>pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at pay;exact uCEH ac dn pay
end ProximityPrize.SubmissionBinaryLower.T60
