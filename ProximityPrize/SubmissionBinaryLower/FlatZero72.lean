import ProximityPrize.SubmissionBinaryLower.TZH4New66
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
theorem SDW {i b v k r e w g a z u n D:ℤ} (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (ds:z+a+2*g-w-r-e-1<=D+u):
 0<=157*k+159*r-2*e+69*w-298*g+88*i+157*D
 :=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 simp only [pow_zero,one_mul,cond_true] at cs
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 .have h0: -1<=D:=OE tw lo en eu
  have h1: -i<=k:=OB ki
  have h2:0<=a:=OB an
  have h3:0<=e:=OC en eu
  have h4:0<=v:=OD ii vn iv
  have h5:157*k+159*r-2*e+69*w-298*g+88*i+157*D<= -1:=OB KG
  have h6:4*v-3*i<=2*k-w:=OD bn so vn
  have h7:8*((e+u)/8)-2*e-u<=D:=OE tw lo en eu
  have h8:8*((e+u)/8)<=e+u:=OB tw
  have TD:e+u<=8*((e+u)/8)+1:=OB tw
  have UJ:e<=r:=OE er rn en eu
  have yR:g=0:=OB g0
  have Zl:i<=1:=OD ii vn iv
  have vX:u=z+k-r+w:=OB ord
  have YF:w<=r+i:=OB wi
  have Vd:z+a+2*g-w-r-e-1<=D+u:=OB ds
  have Qe:z=32*(z/32):=OB zd
  have K7:((e+u)/8)-4*(z/32)<= -1 \/0<=((e+u)/8)-4*(z/32):=OB i
  obtain a2_0_0|a2_1_0:=K7
  .linarith only [a2_0_0,h0,h1,TD,yR,Zl,vX,Vd,Qe,h2,h3,h5]
  .have K2:e<=0 \/1<=e:=OB i
   obtain a3_0_0|a3_1_0:=K2
   .linarith only [a2_1_0,a3_0_0,UJ,yR,vX,YF,Qe,h5,h7]
   .linarith only [a2_1_0,a3_1_0,h0,UJ,yR,vX,Qe,h4,h5,h6,h8]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 .have h0: -1<=D:=OE tw lo en eu
  have h1: -i<=k:=OB ki
  have h2:0<=a:=OB an
  have h3:0<=e:=OC en eu
  have h4:0<=r:=OE er rn en eu
  have h5:0<=v:=OD ii vn iv
  have h6:0<=z:=OB zn
  have h7:157*k+159*r-2*e+69*w-298*g+88*i+157*D<= -1:=OB KG
  have h8:2*g<=w+r \/2*g-i<=r:=OB X4
  have h9:32<=g:=OC ge gd
  have TD:4*v-3*i<=2*k-w:=OD bn so vn
  have Qr:8*((e+u)/8)-2*e-u<=D:=OE tw lo en eu
  have UJ:8*((e+u)/8)<=e+u:=OB tw
  have Vd:e+u<=8*((e+u)/8)+1:=OB tw
  have Qe:e<=1:=OC en eu
  have Wr:g=32*(g/32):=OC ge gd
  have W3:g<=r:=OB gr
  have Pb:i<=1:=OD ii vn iv
  have YH:r=e+2*((r-e)/2):=OE er rn en eu
  have h23:u+2*e-8*((e+u)/8)-2<=D:=OE tw lo en eu
  have h24:u=z+k-r+w:=OB ord
  have h25:z+a+2*g-w-r-e-1<=D+u:=OB ds
  have h26:z=0:=OB zz
  have K7:((e+u)/8)<=0 \/1<=((e+u)/8):=OB i
  obtain a2_0_0|a2_1_0:=K7
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only [a2_0_0,a3_0_0,h0,TD,Vd,Pb,h24,h3,h5,h6,h7,h9]
   .linarith only [a2_0_0,a3_1_0,h0,h1,Vd,h2,Pb,h24,h25,h6,h7,h9]
  .have K2:(g/32)<=1 \/2<=(g/32):=OB i
   obtain a3_0_0|a3_1_0:=K2
   .obtain a4_0_0|a4_1_0:=h8
    .have K8:((e+u)/8)<=1 \/2<=((e+u)/8):=OB i
     obtain a5_0_0|a5_1_0:=K8
     .have K9:((r-e)/2)<=17 \/18<=((r-e)/2):=OB i
      obtain a6_0_0|a6_1_0:=K9
      .linarith only [a4_0_0,a5_0_0,a6_0_0,TD,Qe,Pb,YH,h23,h24,h5,h6,h7,h9]
      .linarith only [a2_1_0,a3_0_0,a6_1_0,TD,Qr,Vd,Wr,YH,h24,h26,h5,h7]
     .linarith only [a3_0_0,a5_1_0,h0,TD,UJ,Qe,Wr,W3,h24,h26,h5,h7]
    .linarith only [a2_1_0,a4_1_0,h0,TD,UJ,Qe,Pb,h24,h26,h4,h5,h7]
   .obtain a4_0_0|a4_1_0:=h8
    .linarith only [a3_1_0,a4_0_0,h0,TD,Qe,Wr,W3,Pb,h5,h7]
    .linarith only [a2_1_0,a3_1_0,a4_1_0,h0,TD,UJ,Qe,Wr,Pb,h24,h26,h5,h7]
 .obtain ⟨dn,de⟩:=nd un np (OB ge)
  have h0:0<=D:=OC dn np
  have h1:0<=a:=OB an
  have h2:0<=e:=OC en eu
  have h3:0<=v:=OD ii vn iv
  have h4:0<=z:=OB zn
  have h5:157*k+159*r-2*e+69*w-298*g+88*i+157*D<= -1:=OB KG
  have h6:32<=g:=OC ge gd
  have h7:4*v-3*i<=2*k-w:=OD bn so vn
  have h8:D+e<=0 \/D+2*e=8*((D+2*e)/8):=OB de
  have Vd:a+2*g-w-r<=n \/2*g-r-i<=2*n:=OB nv
  have Wr:e<=1:=OC en eu
  have W3:g=32*(g/32):=OC ge gd
  have Pb:i<=1:=OD ii vn iv
  have YH:n-1<=D:=OC dn np
  have h23:r=e+2*((r-e)/2):=OE er rn en eu
  have h24:u=0:=OB un
  have h25:u=z+k-r+w:=OB ord
  have h26:z+a+2*g-w-r-e-1<=D+u:=OB ds
  have h27:z=0:=OB zz
  obtain a2_0_0|a2_1_0:=Vd
  .linarith only [a2_0_0,h0,h1,Wr,Pb,YH,h24,h25,h3,h4,h5,h6,h7]
  .obtain a3_0_0|a3_1_0:=h8
   .linarith only [a2_1_0,a3_0_0,h2,Pb,YH,h24,h25,h27,h3,h5,h6,h7]
   .have K3:e<=0 \/1<=e:=OB i
    obtain a4_0_0|a4_1_0:=K3
    .linarith only [a2_1_0,a4_0_0,h1,Pb,YH,h24,h25,h26,h3,h4,h5,h6,h7]
    .have K8:((D+2*e)/8)<=2 \/3<=((D+2*e)/8):=OB i
     obtain a5_0_0|a5_1_0:=K8
     .linarith only [a2_1_0,a3_1_0,a4_1_0,a5_0_0,Pb,YH,h24,h25,h27,h3,h5,h6,h7]
     .have K9:(g/32)<=1 \/2<=(g/32):=OB i
      obtain a6_0_0|a6_1_0:=K9
      .have Kj:((r-e)/2)<=11 \/12<=((r-e)/2):=OB i
       obtain a7_0_0|a7_1_0:=Kj
       .have K4:((D+2*e)/8)<=3 \/4<=((D+2*e)/8):=OB i
        obtain a8_0_0|a8_1_0:=K4
        .linarith only [a3_1_0,a7_0_0,a8_0_0,h1,Wr,Pb,h23,h24,h25,h26,h3,h4,h6,h7]
        .have L5:((r-e)/2)<=8 \/9<=((r-e)/2):=OB i
         obtain a9_0_0|a9_1_0:=L5
         .have K5:((D+2*e)/8)<=4 \/5<=((D+2*e)/8):=OB i
          obtain a10_0_0|a10_1_0:=K5
          .linarith only [a10_0_0,a3_1_0,a9_0_0,h1,Wr,Pb,h23,h24,h25,h26,h3,h4,h6,h7]
          .have K6:((r-e)/2)<=6 \/7<=((r-e)/2):=OB i
           obtain a11_0_0|a11_1_0:=K6
           .have L6:((D+2*e)/8)<=5 \/6<=((D+2*e)/8):=OB i
            obtain a12_0_0|a12_1_0:=L6
            .linarith only [a11_0_0,a12_0_0,a3_1_0,h1,Wr,Pb,h23,h24,h25,h26,h3,h4,h6,h7]
            .linarith only [a12_1_0,a3_1_0,h1,Wr,Pb,h24,h25,h26,h3,h4,h5,h6,h7]
           .linarith only [a10_1_0,a11_1_0,a3_1_0,a6_0_0,Wr,W3,h23,h24,h25,h27,h3,h5,h7]
         .linarith only [a3_1_0,a6_0_0,a8_1_0,a9_1_0,Wr,W3,h23,h24,h25,h27,h3,h5,h7]
       .linarith only [a3_1_0,a5_1_0,a6_0_0,a7_1_0,Wr,W3,h23,h24,h25,h27,h3,h5,h7]
      .linarith only [a6_1_0,h0,h1,Wr,W3,Pb,h24,h25,h26,h3,h4,h5,h7]
 .have h0: -1<=D:=OE tw lo en eu
  have h1:0<=a:=OB an
  have h2:0<=e:=OC en eu
  have h3:0<=v:=OD ii vn iv
  have h4:0<=z:=OB zn
  have h5:157*k+159*r-2*e+69*w-298*g+88*i+157*D<= -1:=OB KG
  have h6:32<=g:=OC ge gd
  have h7:4*v-3*i<=2*k-w:=OD bn so vn
  have h8:8*((e+u)/8)-2*e-u<=D:=OE tw lo en eu
  have h9:8*((e+u)/8)<=e+u:=OB tw
  have h23:e+u<=8*((e+u)/8)+1:=OB tw
  have h25:e<=1:=OC en eu
  have h26:g=32*(g/32):=OC ge gd
  have h28:i<=1:=OD ii vn iv
  have h29:r=e+2*((r-e)/2):=OE er rn en eu
  have h30:u+2*e-8*((e+u)/8)-2<=D:=OE tw lo en eu
  have h31:u=z+k-r+w:=OB ord
  have h32:w=2*g+a-r:=OB wm
  have h33:w<=2*r+i-4*v:=OB wv
  have h35:z=0:=OB zz
  have K7:((e+u)/8)<=5 \/6<=((e+u)/8):=OB i
  obtain a2_0_0|a2_1_0:=K7
  .have K2:((r-e)/2)<=10 \/11<=((r-e)/2):=OB i
   obtain a3_0_0|a3_1_0:=K2
   .linarith only [a2_0_0,a3_0_0,h1,h23,h25,h28,h29,h3,h31,h32,h4,h6,h7]
   .have K3:(g/32)<=1 \/2<=(g/32):=OB i
    obtain a4_0_0|a4_1_0:=K3
    .have K8:((e+u)/8)<=4 \/5<=((e+u)/8):=OB i
     obtain a5_0_0|a5_1_0:=K8
     .have K9:e<=0 \/1<=e:=OB i
      obtain a6_0_0|a6_1_0:=K9
      .have Kj:((r-e)/2)<=12 \/13<=((r-e)/2):=OB i
       obtain a7_0_0|a7_1_0:=Kj
       .linarith only [a5_0_0,a6_0_0,a7_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
       .have K4:((e+u)/8)<=3 \/4<=((e+u)/8):=OB i
        obtain a8_0_0|a8_1_0:=K4
        .have L5:((r-e)/2)<=13 \/14<=((r-e)/2):=OB i
         obtain a9_0_0|a9_1_0:=L5
         .linarith only [a6_0_0,a8_0_0,a9_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
         .have K5:w<=36 \/37<=w:=OB i
          obtain a10_0_0|a10_1_0:=K5
          .have K6:i<=0 \/1<=i:=OB i
           obtain a11_0_0|a11_1_0:=K6
           .linarith only [a11_0_0,a8_0_0,h0,h1,h2,h3,h30,h31,h32,h4,h5,h6,h7]
           .have L6:((e+u)/8)<=2 \/3<=((e+u)/8):=OB i
            obtain a12_0_0|a12_1_0:=L6
            .have L7:((r-e)/2)<=15 \/16<=((r-e)/2):=OB i
             obtain a13_0_0|a13_1_0:=L7
             .linarith only [a12_0_0,a13_0_0,a6_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
             .have L8:((e+u)/8)<=1 \/2<=((e+u)/8):=OB i
              obtain a14_0_0|a14_1_0:=L8
              .have L9:((r-e)/2)<=17 \/18<=((r-e)/2):=OB i
               obtain a15_0_0|a15_1_0:=L9
               .linarith only [a14_0_0,a15_0_0,a6_0_0,h1,h23,h28,h29,h3,h31,h32,h4,h6,h7]
               .linarith only [a14_0_0,a15_1_0,h0,h1,h2,h23,h28,h29,h3,h31,h32,h4,h5,h7]
              .linarith only [a13_1_0,a14_1_0,a4_0_0,h0,h2,h26,h29,h3,h31,h35,h5,h7,h9]
            .linarith only [a10_0_0,a11_1_0,a12_1_0,a4_0_0,a9_1_0,h26,h29,h31,h35,h5,h8]
          .linarith only [a10_1_0,a4_0_0,a8_0_0,h23,h26,h28,h3,h31,h4,h5,h7,h8]
        .linarith only [a4_0_0,a7_1_0,a8_1_0,h23,h26,h29,h3,h31,h35,h5,h7,h8]
      .have Kj:((e+u)/8)<=3 \/4<=((e+u)/8):=OB i
       obtain a7_0_0|a7_1_0:=Kj
       .have K4:((r-e)/2)<=13 \/14<=((r-e)/2):=OB i
        obtain a8_0_0|a8_1_0:=K4
        .linarith only [a7_0_0,a8_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
        .have L5:((e+u)/8)<=2 \/3<=((e+u)/8):=OB i
         obtain a9_0_0|a9_1_0:=L5
         .have K5:((r-e)/2)<=15 \/16<=((r-e)/2):=OB i
          obtain a10_0_0|a10_1_0:=K5
          .linarith only [a10_0_0,a9_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
          .have K6:((e+u)/8)<=1 \/2<=((e+u)/8):=OB i
           obtain a11_0_0|a11_1_0:=K6
           .linarith only [a11_0_0,a6_1_0,h1,h28,h3,h30,h31,h32,h4,h5,h6,h7,h9]
           .linarith only [a10_1_0,a11_1_0,a4_0_0,a6_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
         .linarith only [a4_0_0,a6_1_0,a8_1_0,a9_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
       .have K4:((r-e)/2)<=12 \/13<=((r-e)/2):=OB i
        obtain a8_0_0|a8_1_0:=K4
        .linarith only [a5_0_0,a8_0_0,h1,h25,h28,h29,h3,h30,h31,h32,h4,h5,h6,h7]
        .linarith only [a4_0_0,a6_1_0,a7_1_0,a8_1_0,h26,h29,h3,h30,h31,h35,h5,h7,h9]
     .linarith only [a3_1_0,a4_0_0,a5_1_0,h0,h2,h26,h29,h3,h31,h35,h5,h7,h8]
    .linarith only [a2_0_0,a4_1_0,h1,h2,h26,h28,h3,h30,h31,h32,h4,h5,h7,h9]
  .have K2:((e+u)/8)<=10 \/11<=((e+u)/8):=OB i
   obtain a3_0_0|a3_1_0:=K2
   .have K3:(g/32)<=1 \/2<=(g/32):=OB i
    obtain a4_0_0|a4_1_0:=K3
    .linarith only [a2_1_0,a4_0_0,h0,h1,h25,h26,h28,h3,h31,h32,h33,h35,h5,h9]
    .linarith only [a3_0_0,a4_1_0,h0,h1,h2,h23,h26,h28,h3,h31,h32,h4,h5,h7]
   .have K3:(g/32)<=2 \/3<=(g/32):=OB i
    obtain a4_0_0|a4_1_0:=K3
    .linarith only [a3_1_0,a4_0_0,h0,h1,h25,h26,h28,h3,h31,h32,h33,h35,h5,h9]
    .linarith only [a4_1_0,h0,h1,h25,h26,h28,h3,h32,h33,h5,h7]
end ProximityPrize.SubmissionBinaryLower.T60
