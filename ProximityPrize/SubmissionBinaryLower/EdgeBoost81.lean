import ProximityPrize.SubmissionBinaryLower.EdgeRates80
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
lemma eq81tri{x:ℕ→ℚ}{db dp fund:ℚ}{j:ℕ}(f:asq x db dp fund j):
 x 10<=x 11∨x 10<=2*x 8+4*x 14:=by
 obtain⟨_,_,_,_,_,_,_,_,ac,_⟩:=f
 exact ac.tri6
def eq81r0:sS:=⟨1,4,2,-3,1,-10,2,0,2,1⟩
lemma eq81r0good{h:ℤ}(he:h=16):eq81r0.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r0,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t16 with s0|s0
  ·rcases cur.t22 with s1|s1|s1
   ·linarith only[base.t3,base.t5,base.t6,base.t9,base.t10,cur.sM.2,nt,s0,s1]
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t3,base.t6,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2]
    ·linarith only[base.t3,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t3,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t3,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s2]
    ·linarith only[base.t3,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
  ·rcases cur.t21 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t3,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2]
    ·linarith only[base.t0,base.t2,base.t3,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.t10,cur.sM.2,he,nt,s0.1,s0.2,s1,s2]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0.1,s0.2,s2]
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.Kz,cur.sM.2,he,nt,s0.1,s0.2,s1,s2]
   ·rcases cur.t22 with s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t3,base.t7,base.t9,base.t10,cur.sM.2,nt,s0.1,s1.1,s2]
    ·linarith only[he,s1.1,s2]
    ·linarith only[he,s1.2,s2]
 ·suffices ans:0<=(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r0,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  linarith only[base.t4,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24,he,nt]
 ·suffices ans:0<=(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r0,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  have hi:=hi (by have p:=cur.sM;omega)
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·linarith only[base.t2,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases cur.t27 with s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t5,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,hi,nt,s1,s2]
    ·linarith only[base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s2]
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2,s3]
    ·linarith only[base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.2,cur.t25,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,he,nt,s0]
 ·suffices ans:0<=(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r0,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(2)*e+(-3)*g+(1)*i+(-10)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  have hi:=hi (by have p:=cur.sM;omega)
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t7,base.t8,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,hi,he,nt,s0]
  ·linarith only[base.t2,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,hi,he,nt,s0]
  ·rcases le_or_gt (k) (41) with s1|s1
   ·rcases le_or_gt (i) (0) with s2|s2
    ·linarith only[base.t1,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,hi,he,nt,s1,s2]
    ·rcases le_or_gt (((r-e)/2)) (21) with s3|s3
     ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t8,base.Ma.2,cur.sM,cur.t24.1,he,s0,s3]
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t2,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,hi,he,nt,s0,s1,s4]
      ·linarith only[base.t2,base.t7,base.t8,base.t9,base.t10,base.Ma.1,cur.MW,cur.t24.1,cur.t25,nt,s3,s4]
      ·linarith only[base.t2,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,he,nt,s2,s4]
      ·rcases cur.t15 with s5|s5
       ·linarith only[base.t2,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,hi,he,nt,s0,s1,s5]
       ·linarith only[base.t2,base.t7,base.t10,base.Kz,base.Ma.1,cur.t16,hi,he,nt,s2,s3,s4,s5]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (22) with s3|s3
     ·linarith only[base.t0,base.t8,base.t9,base.t10,base.Kz,base.Ma.2,cur.sM,cur.t24.1,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t7,base.t8,base.t10,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.1,hi,he,nt,s2,s3]
    ·rcases le_or_gt (w) (82) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,he,nt,s2.1,s3,s4]
      ·linarith only[base.t2,base.t7,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2.1,s4]
      ·linarith only[base.t0,base.t2,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,nt,s1,s2.1,s4]
      ·linarith only[base.t0,base.t2,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,he,nt,s2.1,s3,s4]
     ·rcases le_or_gt (i) (0) with s4|s4
      ·rcases cur.t15 with s5|s5
       ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s2.1,s5]
       ·rcases le_or_gt (r) (45) with s6|s6
        ·linarith only[cur.sM,cur.t24.1,he,s0,s1,s2.1,s6]
        ·rcases le_or_gt (((r-e)/2)) (22) with s7|s7
         ·linarith only[base.t4,base.Ma.2,s6,s7]
         ·linarith only[base.t7,base.t10,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.2,he,nt,s2.2,s3,s4,s5,s7]
      ·linarith only[base.t2,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,hi,he,nt,s0,s1,s2.1,s4]
  ·linarith only[base.t2,base.t8,base.t9,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,hi,he,nt,s0]
lemma eq81r0p3{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 3):
 6*db+5*dp<=(1)*(x 10/2)+(4)*(nJ x)+(2)*(jH x)+(-3)*(kH x)+(1)*(x 4+x 5)+(-10)*(x 6)+(2)*(-16)+(2)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\y<=2560) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r0 0 (eq81r0good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r0] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
lemma eq81r0p4{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 4):
 6*db+5*dp<=(1)*(x 10/2)+(4)*(nJ x)+(2)*(jH x)+(-3)*(kH x)+(1)*(x 4+x 5)+(-10)*(x 6)+(2)*(-16)+(2)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r0 0 (eq81r0good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r0] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r2:sS:=⟨5,16,-21,-12,5,-42,8,0,6,1⟩
lemma eq81r2good{h:ℤ}(he:h=16):eq81r2.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x by
   simp only[sS.value,eq81r2,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t15 with s0|s0
  ·rcases cur.t21 with s1|s1|s1
   ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s1,s2]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s2]
    ·rcases cur.t16 with s3|s3
     ·rcases cur.t19 with s4|s4|s4|s4
      ·linarith only[base.t4,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
       ·linarith only[base.t4,base.t5,base.Ma.2,s5]
       ·linarith only[base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4,s5]
      ·linarith only[base.t2,base.t4,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
       ·linarith only[base.t4,base.t5,base.Ma.2,s5]
       ·linarith only[base.t0,base.t9,base.Kz,base.Ma.1,cur.sM.2,he,nt,s1,s2,s3,s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s4|s4
      ·linarith only[base.t4,base.Ma.2,s3.1,s4]
      ·linarith only[base.t0,base.t2,base.t9,base.Kz,base.Ma.1,cur.sM.2,he,nt,s1,s2,s3.2,s4]
   ·rcases cur.t16 with s2|s2
    ·rcases le_or_gt (e) (0) with s3|s3
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t5,base.t7,base.t9,base.t10,cur.sM.2,nt,s1.1,s2,s3,s4]
      ·linarith only[he,s1.1,s4]
      ·linarith only[he,s1.2,s4]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
      ·linarith only[base.t4,base.t5,base.Ma.2,s4]
      ·rcases cur.t19 with s5|s5|s5|s5
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s1.1,s2,s5,s6]
        ·linarith only[he,s1.1,s6]
        ·linarith only[he,s1.2,s6]
       ·linarith only[base.Ma.1,s3,s4,s5]
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s1.2,s5,s6]
        ·linarith only[he,s1.1,s6]
        ·linarith only[he,s1.2,s6]
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t0,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s1.1,s2,s4,s5,s6]
        ·linarith only[he,s1.1,s6]
        ·linarith only[he,s1.2,s6]
    ·rcases le_or_gt (((r-e)/2)) (0) with s3|s3
     ·linarith only[base.t4,base.Ma.2,s2.1,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s1.1,s2.2,s3,s4]
      ·linarith only[he,s1.1,s4]
      ·linarith only[he,s1.2,s4]
  ·rcases cur.t16 with s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t5,base.t7,base.t9,base.t10,cur.sM.2,nt,s0,s1,s2,s3]
     ·linarith only[base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2,s3]
     ·rcases cur.t20 with s4|s4|s4|s4
      ·linarith only[base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s2,s4]
      ·linarith only[base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t21 with s4|s4|s4
      ·linarith only[base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s4]
      ·rcases cur.t20 with s5|s5|s5|s5
       ·linarith only[base.t4,base.t9,base.t10,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s3,s4,s5]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t4,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s5]
       ·linarith only[base.t4,base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s3,s4,s5]
      ·rcases cur.t19 with s5|s5|s5|s5
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s1,s4.1,s5,s6]
        ·linarith only[he,s4.1,s6]
        ·linarith only[he,s4.2,s6]
       ·linarith only[base.Ma.1,s2,s3,s5]
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s4.2,s5,s6]
        ·linarith only[he,s4.1,s6]
        ·linarith only[he,s4.2,s6]
       ·rcases cur.t22 with s6|s6|s6
        ·linarith only[base.t0,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s1,s3,s4.1,s5,s6]
        ·linarith only[he,s4.1,s6]
        ·linarith only[he,s4.2,s6]
   ·rcases cur.t21 with s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s2]
    ·rcases cur.t20 with s3|s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,cur.sM.2,he,nt,s1.1,s1.2,s2,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1.1,s1.2,s3]
     ·rcases le_or_gt (((r-e)/2)) (0) with s4|s4
      ·linarith only[base.t4,base.Ma.2,s1.1,s4]
      ·linarith only[base.t0,base.t2,base.t9,base.Kz,base.Ma.1,cur.sM.2,he,nt,s1.2,s2,s3,s4]
    ·rcases le_or_gt (((r-e)/2)) (0) with s3|s3
     ·linarith only[base.t4,base.Ma.2,s1.1,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s1.2,s2.1,s3,s4]
      ·linarith only[he,s2.1,s4]
      ·linarith only[he,s2.2,s4]
 ·suffices ans:0<=(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x by
   simp only[sS.value,eq81r2,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.t24,he,nt]
 ·suffices ans:0<=(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x by
   simp only[sS.value,eq81r2,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x<=-1:=by clear*-jR;omega
  have hi:=hi (by have p:=cur.sM;omega)
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·linarith only[base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,hi,nt,s1,s2]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t26 with s4|s4
      ·rcases cur.t27 with s5|s5
       ·rcases le_or_gt (w) (0) with s6|s6
        ·linarith only[base.t0,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s1,s3,s4,s5,s6]
        ·rcases le_or_gt (i) (0) with s7|s7
         ·linarith only[base.t4,base.t7,base.t10,cur.t16,cur.t24.2,nt,s1,s4,s6,s7]
         ·rcases le_or_gt (w) (1) with s8|s8
          ·linarith only[base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s1,s3,s4,s5,s7,s8]
          ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.2,nt,s1,s4,s8]
       ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
        ·linarith only[base.t4,base.Ma.2,s5,s6]
        ·rcases le_or_gt (k) (2) with s7|s7
         ·linarith only[base.t2,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s1,s2,s4,s6,s7]
         ·linarith only[base.t0,base.t2,base.t4,base.t10,base.Ma.1,cur.t16,nt,s1,s4,s6,s7]
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s4]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,hi,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2,s3]
    ·linarith only[base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s2]
   ·rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
    ·linarith only[base.t4,base.t5,base.Ma.2,s2]
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t15 with s4|s4
      ·rcases cur.t17 with s5|s5|s5
       ·rcases cur.t26 with s6|s6
        ·rcases le_or_gt (k) (0) with s7|s7
         ·rcases le_or_gt (i) (0) with s8|s8
          ·linarith only[base.t1,base.t7,base.Ma.1,cur.t24.1,s1,s2,s7,s8]
          ·rcases le_or_gt (w) (1) with s9|s9
           ·linarith only[base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s2,s3,s5,s6,s8,s9]
           ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.2,nt,s5,s6,s9]
         ·linarith only[base.t0,base.t4,base.t10,base.Ma.1,cur.t16,nt,s2,s3,s5,s6,s7]
        ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s3,s5,s6]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t2,base.t4,base.t5,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s3,s4,s5]
      ·rcases le_or_gt (w) (0) with s5|s5
       ·linarith only[base.t0,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s0,s2,s3,s4,s5]
       ·rcases le_or_gt (i) (0) with s6|s6
        ·linarith only[base.t4,base.t7,base.t10,cur.t16,cur.t24.2,nt,s0,s4,s5,s6]
        ·rcases le_or_gt (w) (1) with s7|s7
         ·linarith only[base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s0,s2,s3,s4,s6,s7]
         ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.2,nt,s0,s4,s7]
     ·rcases le_or_gt (((r-e)/2)) (0) with s4|s4
      ·linarith only[base.t4,base.Ma.2,s3,s4]
      ·rcases cur.t15 with s5|s5
       ·rcases cur.t17 with s6|s6|s6
        ·rcases cur.t26 with s7|s7
         ·rcases le_or_gt (w) (0) with s8|s8
          ·linarith only[base.t0,base.t2,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s4,s6,s7,s8]
          ·linarith only[base.t2,base.t4,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.2,nt,s4,s6,s7,s8]
         ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s6,s7]
        ·linarith only[he,s5,s6]
        ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s3,s5,s6]
       ·rcases le_or_gt (k) (2) with s6|s6
        ·linarith only[base.t2,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s0,s1,s4,s5,s6]
        ·linarith only[base.t0,base.t2,base.t4,base.t10,base.Ma.1,cur.t16,nt,s0,s4,s5,s6]
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.2,cur.t25,he,nt,s0]
  ·rcases le_or_gt (((r-e)/2)) (15) with s1|s1
   ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,base.Ma.2,cur.sM,cur.t24.1,cur.t25,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Ma.1,cur.t16,cur.t24.1,cur.t25,he,nt,s1]
 ·suffices ans:0<=(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x by
   simp only[sS.value,eq81r2,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(5)*k+(16)*r+(-21)*e+(-12)*g+(5)*i+(-42)*v+(8)*D+(6)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,he,nt,s0]
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,he,nt,s0]
  ·rcases cur.t27 with s1|s1
   ·rcases le_or_gt (k) (40) with s2|s2
    ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s2]
    ·linarith only[base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s0,s1,s2]
   ·rcases le_or_gt (((r-e)/2)) (22) with s2|s2
    ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,base.Ma.2,cur.sM,cur.t24.1,he,nt,s0,s1.1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,base.Kz,base.Ma.1,cur.t16,cur.t24.1,he,nt,s0,s1.1,s2]
  ·linarith only[base.t0,base.t2,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,he,nt,s0]
lemma eq81r2p7{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 7):
 26*db+21*dp<=(5)*(x 10/2)+(16)*(nJ x)+(-21)*(jH x)+(-12)*(kH x)+(5)*(x 4+x 5)+(-42)*(x 6)+(8)*(-16)+(6)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\14336<=y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r2 0 (eq81r2good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r2] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r3:sS:=⟨2,10,-6,-7,2,-24,5,0,3,1⟩
lemma eq81r3good{h:ℤ}(he:h=64):eq81r3.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,eq81r3,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t16 with s0|s0
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t22 with s2|s2|s2
    ·linarith only[base.t5,base.t6,base.t9,base.t10,cur.sM.2,nt,s0,s1,s2]
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t2,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2,s3]
     ·linarith only[base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2,s3]
    ·rcases cur.t20 with s3|s3|s3|s3
     ·linarith only[base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s1,s3]
     ·linarith only[base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s1,s2,s3]
   ·rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
    ·linarith only[base.t4,base.t5,base.Ma.2,s2]
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t6,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s0,s1,s2,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s3,s4]
      ·linarith only[base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s3,s4]
     ·rcases cur.t20 with s4|s4|s4|s4
      ·linarith only[base.t4,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s3,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t4,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s4]
      ·linarith only[base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s3,s4]
  ·rcases cur.t21 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0.1,s1,s2]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0.1,s0.2,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,he,nt,s0.1,s0.2,s1,s2]
   ·rcases le_or_gt (((r-e)/2)) (0) with s2|s2
    ·linarith only[base.t4,base.Ma.2,s0.1,s2]
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s0.1,s1.1,s2,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
 ·suffices ans:0<=(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,eq81r3,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-jR;omega
  linarith only[base.t4,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24,he,nt]
 ·suffices ans:0<=(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,eq81r3,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases le_or_gt (e) (0) with s4|s4
      ·linarith only[base.t5,base.t7,base.t10,cur.t16,cur.t24.1,nt,s1,s2,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
       ·linarith only[base.t4,base.t5,base.Ma.2,s5]
       ·linarith only[base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s1,s2,s3,s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s4|s4
      ·linarith only[base.t4,base.Ma.2,s3,s4]
      ·linarith only[base.t4,base.t7,base.t10,base.Ma.1,cur.MW,cur.t16,cur.t24.1,nt,s1,s2,s4]
    ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t26 with s4|s4
      ·rcases le_or_gt (e) (0) with s5|s5
       ·linarith only[base.t5,base.t7,base.t10,cur.t16,cur.t24.1,nt,s2,s3,s4,s5]
       ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
        ·linarith only[base.t4,base.t5,base.Ma.2,s6]
        ·linarith only[base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s2,s3,s4,s5,s6]
      ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s2,s3,s4]
     ·rcases cur.t26 with s4|s4
      ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
       ·linarith only[base.t4,base.Ma.2,s3,s5]
       ·linarith only[base.t4,base.t7,base.t10,base.Ma.1,cur.MW,cur.t16,cur.t24.1,nt,s2,s4,s5]
      ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s2,s4]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t2,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2]
   ·linarith only[base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s1]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.2,cur.t25,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,he,nt,s0]
 ·suffices ans:0<=(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,eq81r3,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(10)*r+(-6)*e+(-7)*g+(2)*i+(-24)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,he,nt,s0]
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,he,nt,s0]
  ·rcases cur.t27 with s1|s1
   ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s0,s1.1]
  ·linarith only[base.t0,base.t2,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,he,nt,s0]
lemma eq81r3p10{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 10):
 14*db+12*dp<=(2)*(x 10/2)+(10)*(nJ x)+(-6)*(jH x)+(-7)*(kH x)+(2)*(x 4+x 5)+(-24)*(x 6)+(5)*(-64)+(3)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) at row
 have eq:=ac.hh
 have hh:h=64:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r3 0 (eq81r3good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r3] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-64 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r4:sS:=⟨1,4,-4,-3,6,-5,2,0,2,1⟩
lemma eq81r4good{h:ℤ}(he:h=4):eq81r4.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r4,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases le_or_gt (e) (0) with s0|s0
  ·rcases cur.t21 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1,s2]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t0,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t2,base.t9,base.t10,cur.sM.2,he,nt,s0,s1,s2,s3.1,s3.2]
    ·linarith only[he,s1,s2]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t0,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s2,s3]
     ·linarith only[base.t0,base.t2,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s2,s3.1,s3.2]
    ·linarith only[base.t0,base.t2,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
   ·rcases cur.t16 with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t7,base.t9,base.t10,cur.sM.2,nt,s0,s1.1,s2,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,cur.sM.2,nt,s0,s1.1,s2.1,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
   ·linarith only[base.t4,base.t5,base.Ma.2,s1]
   ·rcases cur.t16 with s2|s2
    ·rcases cur.t21 with s3|s3|s3
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s2,s3,s4]
      ·linarith only[base.t0,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s2,s3,s4]
     ·rcases cur.t20 with s4|s4|s4|s4
      ·linarith only[base.t0,base.t9,base.t10,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t0,base.t9,base.t10,base.Kz,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s2,s4]
      ·linarith only[base.t0,base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s2,s3,s4]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t7,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s0,s1,s2,s3.1,s4]
      ·linarith only[he,s3.1,s4]
      ·linarith only[he,s3.2,s4]
    ·rcases cur.t22 with s3|s3|s3
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s2.1,s3,s4]
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,cur.sM.2,nt,s2.1,s3,s4]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s3,s4]
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s3,s4]
     ·rcases cur.t20 with s4|s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,cur.sM.2,he,nt,s2.1,s2.2,s3,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s2.1,s2.2,s4]
      ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,he,nt,s2.1,s2.2,s3,s4]
 ·suffices ans:0<=(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r4,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t26 with s0|s0
  ·linarith only[base.t0,base.t4,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.MW,he,nt,s0]
  ·linarith only[base.t0,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24,he,nt,s0]
 ·suffices ans:0<=(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r4,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·linarith only[base.t0,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,nt,s1,s2]
    ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s2]
   ·rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
    ·linarith only[base.t4,base.t5,base.Ma.2,s2]
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t15 with s4|s4
      ·rcases cur.t17 with s5|s5|s5
       ·linarith only[base.t0,base.t4,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,cur.t25,he,nt,s2,s3,s5]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t4,base.t5,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s3,s4,s5]
      ·linarith only[base.t0,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s0,s1,s2,s3,s4]
     ·rcases cur.t15 with s4|s4
      ·rcases cur.t17 with s5|s5|s5
       ·linarith only[base.t0,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s3,s5]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s3,s4,s5]
      ·linarith only[base.t0,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s3,s4]
  ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.2,cur.t25,he,nt,s0]
  ·rcases cur.t29 with s1|s1
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s0,s1]
   ·rcases le_or_gt (((r-e)/2)) (3) with s2|s2
    ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,base.Ma.2,cur.sM,cur.t24.1,cur.t25,he,nt,s0,s2]
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,he,nt,s0,s1,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Ma.1,cur.MW,cur.t16,cur.t24.1,he,nt,s1,s2,s3]
 ·suffices ans:0<=(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,eq81r4,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(4)*r+(-4)*e+(-3)*g+(6)*i+(-5)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
  ·rcases le_or_gt (k) (10) with s1|s1
   ·rcases le_or_gt (D) (-3) with s2|s2
    ·rcases le_or_gt (i) (0) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s1,s4]
      ·linarith only[s2,s4]
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s4]
      ·linarith only[base.t1,base.t7,base.t8,cur.sM,cur.t24.1,he,s1,s3,s4]
     ·rcases le_or_gt (w) (21) with s4|s4
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s1,s3,s4,s5]
       ·linarith only[s2,s5]
       ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s3,s5]
       ·linarith only[base.t2,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s3,s4,s5]
      ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s4]
    ·linarith only[base.t1,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,he,nt,s0,s1,s2]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (r) (11) with s3|s3
     ·linarith only[base.t8,cur.sM,cur.t24.1,he,s0,s1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s2,s4]
      ·rcases le_or_gt (((r-e)/2)) (5) with s6|s6
       ·linarith only[base.t4,base.Ma.2,s3,s6]
       ·linarith only[base.t0,base.t10,base.Kz,base.Ma.1,cur.t16,he,nt,s1,s2,s4,s6]
    ·rcases le_or_gt (((r-e)/2)) (5) with s3|s3
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2.1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s2.1,s4]
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t4,base.t7,base.t9,base.t10,base.Ma.1,cur.t24.1,cur.t25,he,nt,s0,s2.1,s3,s5]
       ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,nt,s1,s2.1,s5]
       ·linarith only[base.t0,base.t4,base.t10,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.2,he,nt,s2.2,s3,s4,s5]
  ·linarith only[base.t0,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
lemma eq81r4p0{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 0):
 6*db+5*dp<=(1)*(x 10/2)+(4)*(nJ x)+(-4)*(jH x)+(-3)*(kH x)+(6)*(x 4+x 5)+(-5)*(x 6)+(2)*(-4)+(2)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r4 0 (eq81r4good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r4] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r5:sS:=⟨2,14,-11,-12,0,-32,8,27,6,0⟩
lemma eq81r5good{h:ℤ}(he:h=16):eq81r5.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(6)*c+(1)*fund+(2)*w by
   have gg:¬0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r5,zero_mul,add_zero,zero_add,one_mul,if_neg gg]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(6)*c+(1)*fund+(2)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases le_or_gt (e) (0) with s0|s0
  ·rcases cur.t22 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t21 with s3|s3|s3
     ·linarith only[base.t2,base.t6,base.t7,base.t9,cur.sM.2,pos,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t1,base.t2,base.t9,cur.sM.2,cur.MW,pos,hz,he,nt,s0,s1,s3]
     ·rcases cur.t16 with s4|s4
      ·linarith only[base.t5,base.t9,cur.sM.2,pos,nt,s0,s1,s3.1,s4]
      ·linarith only[base.t2,base.t7,base.t9,cur.sM.2,pos,nt,s0,s1,s2,s3.2,s4.1]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t5,base.t9,cur.sM.2,pos,nt,s0,s1,s2,s3]
     ·rcases cur.t21 with s4|s4|s4
      ·linarith only[base.t2,base.t7,base.t9,cur.sM.2,pos,hf,he,nt,s0,s1,s2,s4]
      ·linarith only[base.t2,base.t9,cur.sM.2,pos,hz,he,nt,s0,s1,s3.1,s3.2,s4]
      ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0,s1,s3.1,s4.1]
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2]
   ·linarith only[base.t1,base.t2,base.t9,base.Kz,cur.sM.2,cur.MW,pos,hz,he,nt,s0,s1]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
   ·linarith only[base.t4,base.t5,base.Ma.2,s1]
   ·rcases cur.t21 with s2|s2|s2
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
    ·linarith only[base.t1,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,cur.MW,pos,hz,he,nt,s2]
    ·rcases cur.t22 with s3|s3|s3
     ·rcases cur.t16 with s5|s5
      ·linarith only[base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s1,s2.1,s3,s5]
      ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
       ·linarith only[base.t4,base.Ma.2,s5.1,s6]
       ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s2.1,s3,s6]
     ·linarith only[he,s2.1,s3]
     ·linarith only[he,s2.2,s3]
 ·suffices ans:0<=(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r5,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w<=-1:=by clear*-jR;omega
  rcases cur.t26 with s0|s0
  ·linarith only[base.t2,base.t3,base.t6,base.t9,base.Kz,cur.sM,cur.MW,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24,pos,hf,he,nt,s0]
 ·suffices ans:0<=(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r5,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t26 with s4|s4
      ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s2,s3,s4]
      ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s2,s4]
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s3]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·rcases cur.t27 with s2|s2
    ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.2,cur.t25,pos,he,nt,s0]
  ·rcases cur.t29 with s2|s2
   ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0,s2]
   ·rcases le_or_gt (v) (0) with s3|s3
    ·rcases le_or_gt (r) (31) with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (15) with s6|s6
      ·linarith only[base.t2,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s6]
      ·linarith only[base.t3,base.Ma.1,s5,s6]
     ·rcases cur.t15 with s6|s6
      ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2,s6]
      ·linarith only[cur.MW,cur.t16,cur.t24.1,pos,he,nt,s2,s3,s5,s6]
    ·rcases le_or_gt (((r-e)/2)) (15) with s4|s4
     ·linarith only[base.t2,base.t4,base.Ma.2,cur.sM,he,s0,s3,s4]
     ·rcases cur.t15 with s5|s5
      ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2,s5]
      ·linarith only[base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s2,s4,s5]
 ·suffices ans:0<=(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r5,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(2)*k+(14)*r+(-11)*e+(-12)*g+(-32)*v+(8)*D+(27)*e+(6)*c+(1)*fund+(2)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·rcases le_or_gt (((r-e)/2)) (22) with s1|s1
   ·rcases le_or_gt (k) (41) with s2|s2
    ·rcases le_or_gt (k) (40) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t1,base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s4]
      ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s4]
      ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s1,s4]
      ·linarith only[base.t1,base.t2,base.t7,base.t8,cur.sM,cur.t24.1,he,s3,s4]
     ·rcases cur.t27 with s4|s4
      ·rcases le_or_gt (w) (83) with s5|s5
       ·rcases cur.t23 with s6|s6|s6|s6
        ·linarith only[base.t4,base.t8,base.Ma.2,cur.t24.1,he,s1,s5,s6]
        ·linarith only[base.t2,base.t3,base.t8,base.t9,cur.MW,cur.t24.1,cur.t25,pos,nt,s3,s6]
        ·linarith only[base.t2,base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.MW,cur.t24.1,pos,hf,nt,s1,s3,s6]
        ·linarith only[base.t8,cur.sM,cur.t24.1,he,s2,s5,s6]
       ·rcases cur.t15 with s6|s6
        ·linarith only[base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s3,s6]
        ·linarith only[base.Kz,base.Ma.2,cur.t16,pos,he,nt,s0,s1,s3,s4,s5,s6]
      ·rcases le_or_gt (v) (0) with s6|s6
       ·linarith only[base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s0,s1,s3,s4.1,s6]
       ·linarith only[base.t2,base.t4,base.t7,base.Ma.2,cur.sM,cur.t24.1,he,s1,s2,s4.1,s6]
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2,s3.1]
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2]
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Ma.1,cur.MW,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s3]
     ·linarith only[base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s1,s2,s3]
  ·linarith only[base.t2,base.t3,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r5p4{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 4):
 18*db+16*dp<=(2)*(x 10/2)+(14)*(nJ x)+(-11)*(jH x)+(-12)*(kH x)+(-32)*(x 6)+(8)*(-16)+(27)*(((18237+257*jH x)/512))+(6)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(2)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 have cb:=ac.cap64a79 (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 512*m<=18237+257*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((18237+257*jH x)/512):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r5 1 (eq81r5good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r5] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
lemma eq81r5p5{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 5):
 18*db+16*dp<=(2)*(x 10/2)+(14)*(nJ x)+(-11)*(jH x)+(-12)*(kH x)+(-32)*(x 6)+(8)*(-16)+(27)*(((262144+33*jH x)/128))+(6)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(2)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 have cb:=ac.cap64b79 (by omega) (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 128*m<=262144+33*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((262144+33*jH x)/128):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r5 1 (eq81r5good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r5] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def eq81r6:sS:=⟨8,59,-67,-48,38,-96,32,0,24,0⟩
lemma eq81r6good{h:ℤ}(he:h=16):eq81r6.aWR 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w by
   simp only[sS.value,eq81r6,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
  ·linarith only[base.t4,base.t5,base.Ma.2,s1]
  ·rcases cur.t21 with s2|s2|s2
   ·rcases cur.t15 with s3|s3
    ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
   ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,hz,he,nt,s1,s2]
   ·rcases cur.t16 with s4|s4
    ·rcases cur.t22 with s5|s5|s5
     ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s1,s2.1,s4,s5]
     ·linarith only[he,s2.1,s5]
     ·linarith only[he,s2.2,s5]
    ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
     ·linarith only[base.t4,base.Ma.2,s4.1,s5]
     ·rcases cur.t22 with s6|s6|s6
      ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s2.1,s5,s6]
      ·linarith only[he,s2.1,s6]
      ·linarith only[he,s2.2,s6]
 ·suffices ans:0<=(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w by
   simp only[sS.value,eq81r6,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w<=-1:=by clear*-jR;omega
  rcases cur.t26 with s0|s0
  ·linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.Kz,cur.sM,hf,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM,cur.t24,pos,hf,he,nt,s0]
 ·suffices ans:0<=(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w by
   simp only[sS.value,eq81r6,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
     ·linarith only[base.t4,base.t5,base.Ma.2,s4]
     ·rcases cur.t27 with s5|s5
      ·linarith only[base.t0,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s1,s2,s4,s5]
      ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
       ·linarith only[base.t4,base.Ma.2,s5,s6]
       ·linarith only[base.t0,base.t4,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s6]
    ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t4,base.t5,base.t7,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
   ·rcases le_or_gt (r) (0) with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·linarith only[base.Ma.1,s1,s2,s3]
    ·rcases cur.t15 with s3|s3
     ·rcases cur.t17 with s4|s4|s4
      ·rcases cur.t26 with s5|s5
       ·rcases cur.t27 with s6|s6
        ·linarith only[base.t0,base.t4,cur.t16,cur.t24.1,pos,nt,s2,s4,s5,s6]
        ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
         ·linarith only[base.t4,base.Ma.2,s6,s7]
         ·linarith only[base.t0,base.t2,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s4,s5,s7]
       ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s4,s5]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t2,base.t4,base.t7,cur.t24.1,cur.t25,pos,hf,he,nt,s2,s3,s4]
     ·rcases cur.t27 with s4|s4
      ·linarith only[base.t0,base.t4,cur.t16,cur.t24.1,pos,nt,s0,s2,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
       ·linarith only[base.t4,base.Ma.2,s4,s5]
       ·linarith only[base.t0,base.t2,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s0,s3,s5]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·rcases cur.t29 with s1|s1
   ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
   ·rcases le_or_gt (k) (13) with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (15) with s3|s3
     ·linarith only[base.t2,base.t4,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s2,s4]
      ·linarith only[base.t0,base.t4,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s3,s4]
    ·rcases le_or_gt (((r-e)/2)) (15) with s3|s3
     ·linarith only[base.t2,base.t4,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,pos,hf,he,nt,s0,s1,s4]
      ·linarith only[base.t2,base.t4,base.Ma.1,cur.MW,cur.t16,hf,he,nt,s1,s2,s3,s4]
 ·suffices ans:0<=(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w by
   simp only[sS.value,eq81r6,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(8)*k+(59)*r+(-67)*e+(-48)*g+(38)*i+(-96)*v+(32)*D+(24)*c+(2)*fund+(8)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·rcases le_or_gt (k) (41) with s1|s1
   ·rcases le_or_gt (w) (83) with s2|s2
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,pos,he,nt,s1,s2,s3]
     ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s3]
     ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,hf,he,nt,s3]
     ·linarith only[base.t8,cur.sM,cur.t24.1,he,s1,s2,s3]
    ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,pos,he,nt,s0,s2]
   ·rcases cur.t27 with s2|s2
    ·linarith only[base.t0,base.t4,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1,s2]
    ·rcases le_or_gt (((r-e)/2)) (22) with s3|s3
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2.1,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t7,base.Kz,base.Ma.1,cur.t16,cur.t24.1,pos,he,nt,s2.1,s3]
  ·linarith only[base.t2,base.t4,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r6p7{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 7):
 75*db+67*dp<=(8)*(x 10/2)+(59)*(nJ x)+(-67)*(jH x)+(-48)*(kH x)+(38)*(x 4+x 5)+(-96)*(x 6)+(32)*(-16)+(24)*((x 18-x 19)/2+jH x/4)+(2)*(fund)+(8)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\14336<=y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r6 2 (eq81r6good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r6] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r7:sS:=⟨4,29,-31,-24,26,-40,16,12,12,0⟩
lemma eq81r7good{h:ℤ}(he:h=32):eq81r7.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   have gg:¬0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r7,zero_mul,add_zero,zero_add,one_mul,if_neg gg]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases le_or_gt (e) (0) with s0|s0
  ·rcases cur.t21 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s0,s1,s2]
   ·linarith only[base.t0,base.t2,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s0,s1]
   ·rcases cur.t16 with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t9,cur.sM.2,pos,nt,s0,s1.1,s2,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0,s1.1,s2.1,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
   ·linarith only[base.t4,base.t5,base.Ma.2,s1]
   ·rcases cur.t21 with s2|s2|s2
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s2,s3]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,hz,he,nt,s1,s2]
    ·rcases cur.t16 with s4|s4
     ·rcases cur.t22 with s5|s5|s5
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s1,s2.1,s4,s5]
      ·linarith only[he,s2.1,s5]
      ·linarith only[he,s2.2,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
      ·linarith only[base.t4,base.Ma.2,s4.1,s5]
      ·rcases cur.t22 with s6|s6|s6
       ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s2.1,s5,s6]
       ·linarith only[he,s2.1,s6]
       ·linarith only[he,s2.2,s6]
 ·suffices ans:0<=(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r7,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.Kz,cur.sM,cur.t24,hf,he,nt]
 ·suffices ans:0<=(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r7,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases le_or_gt (e) (0) with s4|s4
      ·linarith only[base.t0,base.t5,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
       ·linarith only[base.t4,base.t5,base.Ma.2,s5]
       ·linarith only[base.t0,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s1,s2,s3,s4,s5]
     ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t4,base.t5,base.t7,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases le_or_gt (e) (0) with s4|s4
      ·linarith only[base.t0,base.t5,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s3,s4]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
       ·linarith only[base.t4,base.t5,base.Ma.2,s5]
       ·rcases cur.t26 with s6|s6
        ·linarith only[base.t0,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s2,s3,s4,s5,s6]
        ·linarith only[base.t2,base.t4,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s2,s3,s6]
     ·rcases cur.t26 with s4|s4
      ·linarith only[base.t0,base.t2,base.t4,cur.t16,cur.t24.1,pos,nt,s2,s3,s4]
      ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s2,s4]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t2,base.t4,base.t5,base.t7,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (e) (0) with s3|s3
     ·linarith only[base.t0,base.t5,cur.t16,cur.t24.1,pos,nt,s0,s1,s2,s3]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
      ·linarith only[base.t4,base.t5,base.Ma.2,s4]
      ·linarith only[base.t0,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s0,s1,s2,s3,s4]
    ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t0,base.t2,base.t4,base.t9,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0]
 ·suffices ans:0<=(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r7,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(29)*r+(-31)*e+(-24)*g+(26)*i+(-40)*v+(16)*D+(12)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·rcases le_or_gt (w) (166) with s1|s1
   ·rcases cur.t23 with s2|s2|s2|s2
    ·linarith only[base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,pos,hf,he,nt,s1,s2]
    ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s2]
    ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,hf,he,nt,s2]
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t0,base.t4,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s1,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s3.1]
   ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1]
  ·linarith only[base.t2,base.t4,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r7p8{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 8):
 37*db+33*dp<=(4)*(x 10/2)+(29)*(nJ x)+(-31)*(jH x)+(-24)*(kH x)+(26)*(x 4+x 5)+(-40)*(x 6)+(16)*(-32)+(12)*(((400+2*jH x)/5))+(12)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(4)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=128/\256<=y/\y<=8192/\5*m<=400+2*y) at row
 have eq:=ac.hh
 have hh:h=32:=by clear*-row eq;omega
 have ci:=Int.cast_le (R:=ℚ).mpr (show 5*m<=400+2*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((400+2*jH x)/5):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r7 1 (eq81r7good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r7] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-32 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def eq81r8:sS:=⟨12,118,-125,-90,75,-185,60,0,45,0⟩
lemma eq81r8good{h:ℤ}(he:h=32):eq81r8.aWR 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w by
   simp only[sS.value,eq81r8,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases le_or_gt (e) (0) with s0|s0
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t21 with s2|s2|s2
    ·linarith only[base.t2,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s0,s2]
    ·rcases cur.t16 with s3|s3
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t5,base.t7,base.t9,cur.sM.2,pos,nt,s0,s1,s3,s4]
      ·linarith only[he,s2.1,s4]
      ·linarith only[he,s2.2,s4]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t2,base.t7,base.t9,cur.sM.2,pos,nt,s0,s1,s2.2,s3.1,s4]
      ·linarith only[he,s2.1,s4]
      ·linarith only[he,s2.2,s4]
   ·rcases cur.t16 with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t9,cur.sM.2,pos,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t2,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s0,s2,s3]
    ·rcases cur.t21 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s0,s1,s3]
     ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM.2,hz,he,nt,s0,s2.1,s2.2,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0,s2.1,s3.1,s4]
      ·linarith only[he,s3.1,s4]
      ·linarith only[he,s3.2,s4]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
   ·linarith only[base.t4,base.t5,base.Ma.2,s1]
   ·rcases cur.t21 with s2|s2|s2
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s2,s3]
    ·rcases cur.t16 with s4|s4
     ·linarith only[base.t2,base.t4,base.t9,base.Kz,base.Ma.1,cur.sM.2,cur.MW,hz,he,nt,s1,s2,s4]
     ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,hz,he,nt,s2,s4.1,s4.2]
    ·rcases cur.t16 with s4|s4
     ·rcases cur.t22 with s5|s5|s5
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s1,s2.1,s4,s5]
      ·linarith only[he,s2.1,s5]
      ·linarith only[he,s2.2,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
      ·linarith only[base.t4,base.Ma.2,s4.1,s5]
      ·rcases cur.t22 with s6|s6|s6
       ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s2.1,s5,s6]
       ·linarith only[he,s2.1,s6]
       ·linarith only[he,s2.2,s6]
 ·suffices ans:0<=(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w by
   simp only[sS.value,eq81r8,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.Kz,cur.sM,cur.t24,hf,he,nt]
 ·suffices ans:0<=(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w by
   simp only[sS.value,eq81r8,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases le_or_gt (e) (0) with s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
      ·linarith only[base.t4,base.t5,base.Ma.2,s4]
      ·rcases cur.t27 with s5|s5
       ·linarith only[base.t0,base.Ma.1,cur.t16,cur.t24.1,pos,nt,s1,s2,s3,s4,s5]
       ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
        ·linarith only[base.t4,base.Ma.2,s5,s6]
        ·linarith only[base.t0,base.t4,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s6]
    ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t7,cur.t24.1,cur.t25,hf,he,nt,s0,s1]
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
   ·rcases le_or_gt (r) (0) with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·linarith only[base.Ma.1,s1,s2,s3]
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t15 with s4|s4
      ·rcases cur.t17 with s5|s5|s5
       ·rcases cur.t26 with s6|s6
        ·linarith only[base.t0,base.t4,cur.t16,cur.t24.1,pos,nt,s2,s3,s5,s6]
        ·linarith only[base.t2,base.t4,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s3,s5,s6]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t4,base.t7,cur.t24.1,cur.t25,pos,hf,he,nt,s2,s3,s4,s5]
      ·linarith only[base.t0,base.t4,cur.t16,cur.t24.1,pos,nt,s0,s2,s3,s4]
     ·rcases le_or_gt (((r-e)/2)) (0) with s4|s4
      ·linarith only[base.t4,base.Ma.2,s3,s4]
      ·rcases cur.t15 with s5|s5
       ·rcases cur.t17 with s6|s6|s6
        ·rcases cur.t26 with s7|s7
         ·linarith only[base.t0,base.t2,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,nt,s4,s6,s7]
         ·linarith only[base.t2,base.t4,base.t7,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s6,s7]
        ·linarith only[he,s5,s6]
        ·linarith only[base.t0,base.t2,base.t4,base.t7,cur.t24.1,cur.t25,hf,he,nt,s3,s5,s6]
       ·linarith only[base.t0,base.t2,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s4,s5]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t0,base.t2,base.t4,base.t9,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0]
 ·suffices ans:0<=(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w by
   simp only[sS.value,eq81r8,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(12)*k+(118)*r+(-125)*e+(-90)*g+(75)*i+(-185)*v+(60)*D+(45)*c+(3)*fund+(12)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·rcases cur.t27 with s1|s1
   ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1.1]
  ·linarith only[base.t2,base.t4,base.t8,base.t9,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,hf,he,nt,s0]
lemma eq81r8p9{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 9):
 142*db+130*dp<=(12)*(x 10/2)+(118)*(nJ x)+(-125)*(jH x)+(-90)*(kH x)+(75)*(x 4+x 5)+(-185)*(x 6)+(60)*(-32)+(45)*((x 18-x 19)/2+jH x/4)+(3)*(fund)+(12)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=128/\8448<=y) at row
 have eq:=ac.hh
 have hh:h=32:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r8 3 (eq81r8good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r8] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-32 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r9:sS:=⟨11,69,-73,-60,65,-95,40,88,30,0⟩
lemma eq81r9good{h:ℤ}(he:h=64):eq81r9.aWR 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(30)*c+(3)*fund+(11)*w by
   have gg:¬0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r9,zero_mul,add_zero,zero_add,one_mul,if_neg gg]
   linarith only[ans]
  by_contra! jR
  have nt:(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(30)*c+(3)*fund+(11)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases le_or_gt (e) (0) with s0|s0
  ·rcases cur.t21 with s1|s1|s1
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1,s2]
    ·linarith only[base.t2,base.t7,base.t9,base.Kz,cur.sM.2,pos,hf,he,nt,s0,s1,s2]
   ·linarith only[base.t1,base.t2,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s0,s1]
   ·rcases cur.t16 with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t9,cur.sM.2,pos,nt,s0,s1.1,s2,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0,s1.1,s2.1,s3]
     ·linarith only[he,s1.1,s3]
     ·linarith only[he,s1.2,s3]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s1|s1
   ·linarith only[base.t4,base.t5,base.Ma.2,s1]
   ·rcases cur.t21 with s2|s2|s2
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s2,s3]
     ·linarith only[base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,pos,hf,he,nt,s2,s3]
    ·linarith only[base.t1,base.t2,base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s2]
    ·rcases cur.t16 with s4|s4
     ·rcases cur.t22 with s5|s5|s5
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s1,s2.1,s4,s5]
      ·linarith only[he,s2.1,s5]
      ·linarith only[he,s2.2,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
      ·linarith only[base.t4,base.Ma.2,s4.1,s5]
      ·rcases cur.t22 with s6|s6|s6
       ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0,s2.1,s5,s6]
       ·linarith only[he,s2.1,s6]
       ·linarith only[he,s2.2,s6]
 ·suffices ans:0<=(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r9,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w<=-1:=by clear*-jR;omega
  rcases cur.t26 with s0|s0
  ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM,cur.MW,hf,he,nt,s0]
  ·linarith only[base.t2,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24,pos,hf,he,nt,s0]
 ·suffices ans:0<=(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r9,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·linarith only[base.t2,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
  ·rcases cur.t27 with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·rcases cur.t29 with s1|s1
   ·linarith only[base.t2,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0,s1]
   ·rcases cur.t15 with s4|s4
    ·linarith only[base.t2,base.t7,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s0,s1,s4]
    ·rcases le_or_gt (((r-e)/2)) (63) with s6|s6
     ·linarith only[base.t2,base.t4,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s6]
     ·linarith only[base.t0,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s4,s6]
 ·suffices ans:0<=(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r9,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(11)*k+(69)*r+(-73)*e+(-60)*g+(65)*i+(-95)*v+(40)*D+(88)*e+(30)*c+(3)*fund+(11)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,he,nt,s0]
  ·linarith only[base.t0,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,cur.t26,pos,he,nt,s0]
  ·rcases le_or_gt (k) (166) with s1|s1
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (89) with s3|s3
     ·rcases le_or_gt (i) (0) with s4|s4
      ·linarith only[base.t1,base.t4,base.t7,base.t8,base.Ma.2,cur.sM,cur.t24.1,he,s1,s3,s4]
      ·rcases le_or_gt (e) (0) with s5|s5
       ·linarith only[base.t1,base.t2,base.t7,base.t8,base.Ma.2,cur.sM,cur.t24.1,he,s0,s3,s5]
       ·rcases le_or_gt (r) (178) with s6|s6
        ·linarith only[base.t1,base.t2,base.t7,base.t8,cur.sM,cur.t24.1,he,s0,s6]
        ·rcases cur.t23 with s7|s7|s7|s7
         ·linarith only[base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s3,s7]
         ·linarith only[base.t7,base.t8,base.t9,cur.MW,cur.t24.1,pos,nt,s1,s2,s4,s6,s7]
         ·linarith only[base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,hf,he,nt,s2,s7]
         ·rcases cur.t15 with s8|s8
          ·linarith only[base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s3,s8]
          ·linarith only[base.Kz,cur.t16,pos,he,nt,s2,s4,s5,s6,s7,s8]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s4]
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t7,base.t8,base.t9,base.Ma.1,cur.MW,cur.t24.1,cur.t25,cur.t26,pos,nt,s3,s5]
       ·linarith only[base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,hf,he,nt,s2,s5]
       ·linarith only[base.t3,base.t7,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s1,s3,s4,s5]
    ·rcases le_or_gt (w) (333) with s3|s3
     ·linarith only[base.t3,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s1,s2.1,s3]
     ·linarith only[base.t1,base.t2,base.t3,base.t7,base.Kz,cur.t16,cur.t24.1,pos,he,nt,s0,s2.1,s3]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (k) (167) with s3|s3
     ·rcases le_or_gt (w) (332) with s4|s4
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s3,s4,s5]
       ·linarith only[base.t0,base.t7,base.t8,base.t9,cur.MW,cur.t24.1,cur.t25,pos,hf,nt,s1,s5]
       ·linarith only[base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,hf,he,nt,s1,s2,s5]
       ·linarith only[base.t8,cur.sM,cur.t24.1,he,s3,s4,s5]
      ·rcases cur.t15 with s5|s5
       ·linarith only[base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s3,s5]
       ·linarith only[base.t0,base.Kz,cur.MW,cur.t16,pos,he,nt,s0,s1,s2,s4,s5]
     ·linarith only[base.t0,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s2,s3]
    ·rcases le_or_gt (k) (168) with s3|s3
     ·rcases le_or_gt (w) (332) with s4|s4
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s2.1,s3,s4,s5]
       ·linarith only[base.t0,base.t7,base.t9,cur.MW,cur.t24.1,cur.t25,pos,hf,nt,s1,s2.1,s5]
       ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,hf,he,nt,s1,s2.1,s5]
       ·linarith only[cur.sM,cur.t24.1,he,s2.1,s3,s4,s5]
      ·rcases le_or_gt (e) (0) with s6|s6
       ·linarith only[base.t0,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s1,s2.1,s6]
       ·rcases le_or_gt (((r-e)/2)) (89) with s7|s7
        ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,s0,s1,s2.1,s4,s7]
        ·linarith only[base.t2,base.t7,base.Kz,base.Ma.1,cur.t16,cur.t24.1,pos,he,nt,s2.1,s3,s4,s6,s7]
     ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s2.1,s3]
  ·linarith only[base.t2,base.t3,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r9p10{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 10):
 91*db+80*dp<=(11)*(x 10/2)+(69)*(nJ x)+(-73)*(jH x)+(-60)*(kH x)+(65)*(x 4+x 5)+(-95)*(x 6)+(40)*(-64)+(88)*((jH x/3))+(30)*((x 18-x 19)/2+jH x/4)+(3)*(fund)+(11)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) at row
 have eq:=ac.hh
 have hh:h=64:=by clear*-row eq;omega
 have ci:=Int.cast_le (R:=ℚ).mpr (show 3*m<=y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=(jH x/3):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r9 3 (eq81r9good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r9] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-64 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def eq81r10:sS:=⟨10,72,-82,-60,84,-164,40,84,30,0⟩
lemma eq81r10good{h:ℤ}(he:h=128):eq81r10.aWR 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(30)*c+(3)*fund+(10)*w by
   have gg:¬0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r10,zero_mul,add_zero,zero_add,one_mul,if_neg gg]
   linarith only[ans]
  by_contra! jR
  have nt:(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(30)*c+(3)*fund+(10)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases cur.t15 with s0|s0
  ·rcases cur.t21 with s1|s1|s1
   ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s1]
   ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
    ·linarith only[base.t4,base.t5,base.Ma.2,s3]
    ·rcases cur.t16 with s5|s5
     ·rcases cur.t22 with s6|s6|s6
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s1.1,s3,s5,s6]
      ·linarith only[he,s1.1,s6]
      ·linarith only[he,s1.2,s6]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[base.t4,base.Ma.2,s5.1,s6]
      ·rcases cur.t22 with s7|s7|s7
       ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s1.1,s6,s7]
       ·linarith only[he,s1.1,s7]
       ·linarith only[he,s1.2,s7]
  ·rcases cur.t16 with s1|s1
   ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
    ·linarith only[base.t4,base.t5,base.Ma.2,s3]
    ·rcases cur.t21 with s4|s4|s4
     ·linarith only[base.t4,base.t7,base.t9,base.Kz,cur.sM.2,pos,hf,he,nt,s0,s1,s4]
     ·linarith only[base.t2,base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s1,s4]
     ·rcases cur.t22 with s6|s6|s6
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s1,s3,s4.1,s6]
      ·linarith only[he,s4.1,s6]
      ·linarith only[he,s4.2,s6]
   ·rcases cur.t21 with s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s0,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s1.1,s2]
    ·rcases le_or_gt (((r-e)/2)) (0) with s3|s3
     ·linarith only[base.t4,base.Ma.2,s1.1,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s2.1,s3,s4]
      ·linarith only[he,s2.1,s4]
      ·linarith only[he,s2.2,s4]
 ·suffices ans:0<=(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r10,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t6,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24,hf,he,nt]
 ·suffices ans:0<=(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r10,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·linarith only[base.t2,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,hf,he,nt,s0,s1]
  ·rcases cur.t27 with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·rcases cur.t26 with s4|s4
      ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s3,s4]
      ·linarith only[base.t2,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s3,s4]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t0,base.t2,base.t7,cur.MW,cur.t24.1,cur.t25,hf,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t0,base.t2,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s0]
 ·suffices ans:0<=(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r10,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(10)*k+(72)*r+(-82)*e+(-60)*g+(84)*i+(-164)*v+(40)*D+(84)*e+(30)*c+(3)*fund+(10)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·rcases cur.t27 with s1|s1
   ·rcases le_or_gt (k) (333) with s2|s2
    ·rcases le_or_gt (w) (665) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s2,s3,s4]
      ·linarith only[base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s4]
      ·linarith only[base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,hf,he,nt,s1,s4]
      ·linarith only[base.t8,cur.sM,cur.t24.1,he,s2,s3,s4]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2,s4]
      ·rcases le_or_gt (((r-e)/2)) (178) with s5|s5
       ·linarith only[base.t1,base.t2,base.t4,base.t7,base.t8,base.Ma.2,cur.sM,cur.t24.1,he,s0,s5]
       ·rcases le_or_gt (i) (0) with s6|s6
        ·rcases le_or_gt (e) (0) with s7|s7
         ·rcases le_or_gt (((r-e)/2)) (179) with s8|s8
          ·linarith only[base.t1,base.t7,base.Ma.2,he,s0,s3,s6,s7,s8]
          ·linarith only[base.t0,base.t7,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s1,s3,s4,s8]
         ·linarith only[base.t7,base.Kz,base.Ma.1,cur.t16,pos,he,nt,s1,s2,s3,s4,s5,s7]
        ·rcases cur.t23 with s7|s7|s7|s7
         ·linarith only[he,s4,s7]
         ·linarith only[base.t7,base.t8,base.t9,cur.MW,cur.t24.1,cur.t25,pos,hf,nt,s1,s3,s7]
         ·linarith only[base.t2,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s3,s7]
         ·linarith only[base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s1,s4,s5,s6,s7]
    ·rcases le_or_gt (e) (0) with s3|s3
     ·rcases le_or_gt (((r-e)/2)) (179) with s4|s4
      ·linarith only[base.t8,base.Ma.2,cur.sM,cur.t24.1,he,s0,s2,s3,s4]
      ·linarith only[base.t0,base.t8,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s2,s4]
     ·linarith only[base.t0,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1,s2,s3]
   ·rcases le_or_gt (D) (-128) with s2|s2
    ·rcases le_or_gt (k) (333) with s3|s3
     ·rcases le_or_gt (i) (0) with s4|s4
      ·rcases le_or_gt (e) (0) with s5|s5
       ·rcases le_or_gt (((r-e)/2)) (179) with s6|s6
        ·linarith only[base.t1,base.t7,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1.1,s4,s5,s6]
        ·linarith only[base.t0,base.t7,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1.1,s5,s6]
       ·linarith only[base.t7,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1.1,s3,s4,s5]
      ·linarith only[base.t2,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s1.1,s4]
     ·rcases le_or_gt (k) (336) with s4|s4
      ·rcases le_or_gt (w) (664) with s5|s5
       ·rcases cur.t23 with s6|s6|s6|s6
        ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1.1,s4,s5,s6]
        ·linarith only[s2,s6]
        ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,hf,he,nt,s1.1,s3,s6]
        ·linarith only[cur.sM,cur.t24.1,he,s1.1,s4,s5,s6]
       ·rcases le_or_gt (w) (665) with s6|s6
        ·rcases cur.t23 with s7|s7|s7|s7
         ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1.1,s4,s6,s7]
         ·linarith only[s2,s7]
         ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1.1,s4,s5,s7]
         ·rcases le_or_gt (((r-e)/2)) (179) with s8|s8
          ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s1.1,s6,s8]
          ·rcases cur.t15 with s9|s9
           ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1.1,s4,s6,s9]
           ·linarith only[base.t0,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.2,pos,he,nt,s1.2,s5,s7,s8,s9]
        ·rcases cur.t15 with s7|s7
         ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s1.1,s4,s7]
         ·linarith only[cur.t24.2,he,s0,s1.2,s3,s6,s7]
      ·linarith only[base.t0,base.t2,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,hf,he,nt,s0,s1.1,s4]
    ·rcases le_or_gt (w) (664) with s3|s3
     ·linarith only[base.t0,base.t2,base.t7,base.t9,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s1.1,s2,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s0,s1.1,s4]
      ·rcases le_or_gt (((r-e)/2)) (179) with s5|s5
       ·linarith only[base.t2,base.t4,base.t7,base.t9,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s0,s1.1,s2,s5]
       ·linarith only[base.t0,base.t7,base.Ma.1,cur.MW,cur.t16,cur.t24.2,pos,he,nt,s1.2,s2,s3,s4,s5]
  ·linarith only[base.t2,base.t3,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r10p12{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 12):
 92*db+82*dp<=(10)*(x 10/2)+(72)*(nJ x)+(-82)*(jH x)+(-60)*(kH x)+(84)*(x 4+x 5)+(-164)*(x 6)+(40)*(-128)+(84)*(((jH x-1016)/8))+(30)*((x 18-x 19)/2+jH x/4)+(3)*(fund)+(10)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=512/\1024<=y/\y<=3072/\8*m<=y-1016) at row
 have eq:=ac.hh
 have hh:h=128:=by clear*-row eq;omega
 have ci:=Int.cast_le (R:=ℚ).mpr (show 8*m<=y-1016 by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((jH x-1016)/8):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r10 3 (eq81r10good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r10] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-128 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def eq81r11:sS:=⟨4,44,-46,-33,0,-96,22,0,17,0⟩
lemma eq81r11good{h:ℤ}(he:256<=h):eq81r11.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w by
   simp only[sS.value,eq81r11,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases cur.t21 with s0|s0|s0
  ·rcases cur.t15 with s1|s1
   ·linarith only[base.t2,base.t4,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,hf,he,nt,s0,s1]
  ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,hz,he,nt,s0]
  ·rcases cur.t16 with s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t5,base.t9,cur.sM.2,pos,nt,s0.1,s1,s2,s3]
     ·linarith only[he,s0.1,s3]
     ·linarith only[he,s0.2,s3]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t22 with s5|s5|s5
      ·linarith only[base.t9,base.Ma.1,cur.sM.2,pos,nt,s0.1,s1,s2,s3,s5]
      ·linarith only[he,s0.1,s5]
      ·linarith only[he,s0.2,s5]
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0.1,s1.1,s2,s3]
     ·linarith only[he,s0.1,s3]
     ·linarith only[he,s0.2,s3]
    ·rcases le_or_gt (((r-e)/2)) (0) with s3|s3
     ·linarith only[base.t4,base.Ma.2,s1.1,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0.1,s2,s3,s4]
      ·linarith only[he,s0.1,s4]
      ·linarith only[he,s0.2,s4]
 ·suffices ans:0<=(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w by
   simp only[sS.value,eq81r11,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.Kz,cur.sM,cur.t24,hf,he,nt]
 ·suffices ans:0<=(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w by
   simp only[sS.value,eq81r11,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·linarith only[base.t2,base.t4,base.t5,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,hf,he,nt,s1]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t4,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,hf,he,nt,s0,s1]
  ·rcases cur.t27 with s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t15 with s3|s3
     ·rcases cur.t17 with s4|s4|s4
      ·linarith only[base.t2,base.t5,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s1,s2,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t2,base.t5,cur.t24.1,cur.t25,pos,he,nt,s1,s2,s3,s4]
     ·linarith only[base.t5,cur.t16,cur.t24.1,pos,nt,s0,s1,s2,s3]
    ·rcases le_or_gt (r) (0) with s3|s3
     ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
      ·linarith only[base.t4,base.t5,base.Ma.2,s4]
      ·linarith only[base.Ma.1,s2,s3,s4]
     ·rcases cur.t15 with s4|s4
      ·rcases cur.t17 with s5|s5|s5
       ·linarith only[base.t2,base.t4,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s1,s3,s5]
       ·linarith only[he,s4,s5]
       ·linarith only[base.t2,base.t4,cur.t24.1,cur.t25,pos,he,nt,s1,s3,s4,s5]
      ·linarith only[base.t4,cur.t16,cur.t24.1,pos,nt,s0,s1,s3,s4]
   ·rcases le_or_gt (((r-e)/2)) (0) with s2|s2
    ·linarith only[base.t4,base.Ma.2,s1,s2]
    ·rcases cur.t15 with s3|s3
     ·rcases cur.t17 with s4|s4|s4
      ·linarith only[base.t2,base.t4,base.t7,cur.MW,cur.t16,cur.t24.1,cur.t25,hf,he,nt,s1,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t2,base.t4,base.t7,cur.MW,cur.t24.1,cur.t25,hf,he,nt,s1,s3,s4]
     ·linarith only[base.t0,base.t2,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s2,s3]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.2,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
 ·suffices ans:0<=(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w by
   simp only[sS.value,eq81r11,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(4)*k+(44)*r+(-46)*e+(-33)*g+(-96)*v+(22)*D+(17)*c+(1)*fund+(4)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,cur.sM,cur.t24.1,cur.t25,pos,hf,he,nt,s0]
  ·rcases cur.t27 with s1|s1
   ·linarith only[base.t2,base.t4,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.Kz,cur.sM,cur.t24.1,pos,he,nt,s0,s1.1]
  ·linarith only[base.t2,base.t4,base.t8,base.t9,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,hf,he,nt,s0]
lemma eq81r11p14{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 14):
 52*db+48*dp<=(4)*(x 10/2)+(44)*(nJ x)+(-46)*(jH x)+(-33)*(kH x)+(-96)*(x 6)+(22)*(-256)+(17)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(4)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y) at row
 have eq:=ac.hh
 have hh:256<=h:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r11 1 (eq81r11good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r11] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
lemma eq81r11p15{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 15):
 52*db+48*dp<=(4)*(x 10/2)+(44)*(nJ x)+(-46)*(jH x)+(-33)*(kH x)+(-96)*(x 6)+(22)*(-256)+(17)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(4)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (1024<=H/\4096<=y) at row
 have eq:=ac.hh
 have hh:256<=h:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r11 1 (eq81r11good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r11] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r12:sS:=⟨3,16,-9,-12,27,-14,8,0,6,2⟩
lemma eq81r12good{h:ℤ}(he:h=4):eq81r12.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x by
   simp only[sS.value,eq81r12,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x<=-1:=by clear*-jR;omega
  rcases cur.t22 with s0|s0|s0
  ·rcases le_or_gt (e) (0) with s1|s1
   ·rcases cur.t21 with s2|s2|s2
    ·rcases cur.t15 with s3|s3
     ·linarith only[base.t0,base.t6,base.t7,base.t9,base.t10,cur.sM.2,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,cur.sM.2,he,nt,s0,s1,s2,s3]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t0,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t2,base.t9,base.t10,cur.sM.2,he,nt,s0,s1,s2,s3.1,s3.2]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t0,base.t5,base.t7,base.t9,base.t10,cur.sM.2,nt,s0,s1,s2.1,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,cur.sM.2,nt,s0,s1,s2.1,s3.1]
   ·rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
    ·linarith only[base.t4,base.t5,base.Ma.2,s2]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t0,base.t6,base.t9,base.t10,base.Ma.1,cur.sM.2,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t2,base.t4,base.t6,base.t9,base.t10,cur.sM.2,nt,s0,s3.1]
  ·rcases cur.t15 with s1|s1
   ·linarith only[base.t0,base.t4,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1]
  ·rcases cur.t20 with s1|s1|s1|s1
   ·rcases cur.t16 with s2|s2
    ·linarith only[base.t0,base.t4,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,cur.sM.2,he,nt,s0,s1,s2.1,s2.2]
   ·linarith only[he,s0,s1]
   ·rcases cur.t16 with s2|s2
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·linarith only[base.t0,base.t5,base.t9,base.t10,base.Kz,base.Ma.1,cur.sM.2,cur.MW,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1,s2.1,s2.2]
   ·rcases cur.t16 with s2|s2
    ·linarith only[base.t0,base.t4,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,he,nt,s0,s1,s2.1,s2.2]
 ·suffices ans:0<=(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x by
   simp only[sS.value,eq81r12,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t4,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24,he,nt]
 ·suffices ans:0<=(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x by
   simp only[sS.value,eq81r12,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,nt,s1,s2]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t26 with s4|s4
      ·rcases cur.t27 with s5|s5
       ·linarith only[base.t0,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s1,s2,s3,s4,s5]
       ·linarith only[base.t0,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s1,s4,s5]
      ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s4]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t5,base.t7,base.t10,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases le_or_gt (e) (0) with s3|s3
     ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,nt,s2,s3]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
      ·linarith only[base.t4,base.t5,base.Ma.2,s4]
      ·rcases cur.t26 with s5|s5
       ·rcases cur.t27 with s6|s6
        ·linarith only[base.t0,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s2,s3,s4,s5,s6]
        ·linarith only[base.t0,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s2,s5,s6]
       ·linarith only[base.t0,base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s2,s5]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t0,base.t4,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2]
   ·rcases le_or_gt (e) (0) with s2|s2
    ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s2]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t27 with s4|s4
      ·linarith only[base.t0,base.t7,base.t10,base.Ma.1,cur.t16,cur.t24.1,nt,s0,s1,s2,s3,s4]
      ·linarith only[base.t0,base.t4,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,nt,s0,s1,s4]
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.2,cur.t25,he,nt,s0]
  ·rcases le_or_gt (k) (5) with s1|s1
   ·rcases le_or_gt (((r-e)/2)) (3) with s2|s2
    ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,base.Ma.2,cur.sM,cur.t24.1,cur.t25,he,nt,s0,s2]
    ·rcases cur.t29 with s3|s3
     ·linarith only[base.t2,base.t4,base.t7,base.t10,cur.t16,cur.t24.1,cur.t25,he,nt,s0,s1,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Ma.1,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s2,s3]
   ·rcases le_or_gt (((r-e)/2)) (3) with s2|s2
    ·linarith only[base.t2,base.t4,base.t9,base.t10,base.Ma.2,cur.sM,cur.t25,he,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Ma.1,cur.t16,cur.t25,he,nt,s1,s2]
 ·suffices ans:0<=(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x by
   simp only[sS.value,eq81r12,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(16)*r+(-9)*e+(-12)*g+(27)*i+(-14)*v+(8)*D+(6)*c+(2)*x<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
  ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
  ·rcases le_or_gt (k) (10) with s1|s1
   ·rcases le_or_gt (i) (0) with s2|s2
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[base.t1,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s1,s3]
     ·linarith only[base.t1,base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,he,nt,s0,s1,s3]
     ·linarith only[base.t0,base.t1,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s3]
     ·linarith only[base.t1,base.t7,base.t8,cur.sM,cur.t24.1,he,s1,s2,s3]
    ·rcases le_or_gt (w) (21) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s1,s2,s3,s4]
      ·linarith only[base.t4,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,cur.t26,he,nt,s2,s4]
      ·linarith only[base.t1,base.t4,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s2,s4]
      ·linarith only[base.t2,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,he,nt,s2,s3,s4]
     ·linarith only[base.t1,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s2,s3]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (r) (11) with s3|s3
     ·linarith only[base.t8,cur.sM,cur.t24.1,he,s0,s1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t1,base.t4,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s4]
      ·rcases le_or_gt (((r-e)/2)) (5) with s6|s6
       ·linarith only[base.t4,base.Ma.2,s3,s6]
       ·linarith only[base.t0,base.t10,base.Kz,base.Ma.1,cur.t16,he,nt,s1,s2,s3,s4,s6]
    ·rcases le_or_gt (((r-e)/2)) (5) with s3|s3
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2.1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t1,base.t4,base.t7,base.t10,base.Kz,cur.t16,cur.t24.1,he,nt,s0,s2.1,s4]
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t4,base.t7,base.t9,base.t10,base.Ma.1,cur.t24.1,cur.t25,he,nt,s0,s2.1,s3,s5]
       ·linarith only[base.t0,base.t2,base.t4,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,nt,s1,s2.1,s5]
       ·linarith only[base.t0,base.t2,base.t10,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.2,he,nt,s2.2,s3,s4,s5]
  ·linarith only[base.t0,base.t4,base.t8,base.t9,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
lemma eq81r12p0{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 0):
 22*db+19*dp<=(3)*(x 10/2)+(16)*(nJ x)+(-9)*(jH x)+(-12)*(kH x)+(27)*(x 4+x 5)+(-14)*(x 6)+(8)*(-4)+(6)*((x 18-x 19)/2+jH x/4)+(2)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r12 0 (eq81r12good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r12] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r13:sS:=⟨1,16,-15,-12,34,-34,8,32,6,0⟩
lemma eq81r13good{h:ℤ}(he:h=8):eq81r13.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(6)*c+(1)*fund+(1)*w by
   have gg:¬0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r13,zero_mul,add_zero,zero_add,one_mul,if_neg gg]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(6)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases cur.t21 with s0|s0|s0
  ·rcases cur.t15 with s1|s1
   ·linarith only[base.t0,base.t4,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
  ·rcases cur.t16 with s2|s2
   ·linarith only[base.t2,base.t4,base.t9,base.Kz,cur.sM.2,cur.MW,pos,hz,he,nt,s0,s2]
   ·linarith only[base.t0,base.t2,base.t4,base.t9,base.Kz,cur.sM.2,hz,he,nt,s0,s2.1,s2.2]
  ·rcases cur.t16 with s1|s1
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t9,cur.sM.2,pos,nt,s0.1,s1,s2,s3]
     ·linarith only[he,s0.1,s3]
     ·linarith only[he,s0.2,s3]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
     ·linarith only[base.t4,base.t5,base.Ma.2,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0.1,s1,s2,s3,s4]
      ·linarith only[he,s0.1,s4]
      ·linarith only[he,s0.2,s4]
   ·rcases le_or_gt (e) (0) with s2|s2
    ·rcases cur.t22 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t9,cur.sM.2,pos,nt,s0.1,s1.1,s2,s3]
     ·linarith only[he,s0.1,s3]
     ·linarith only[he,s0.2,s3]
    ·rcases le_or_gt (((r-e)/2)) (0) with s3|s3
     ·linarith only[base.t4,base.Ma.2,s1.1,s3]
     ·rcases cur.t22 with s4|s4|s4
      ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.sM.2,pos,nt,s0.1,s2,s3,s4]
      ·linarith only[he,s0.1,s4]
      ·linarith only[he,s0.2,s4]
 ·suffices ans:0<=(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r13,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t4,base.t6,base.t9,base.Kz,cur.sM,cur.MW,cur.t24,pos,hf,he,nt]
 ·suffices ans:0<=(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r13,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  rcases le_or_gt (((r-e)/2)) (7) with s0|s0
  ·rcases cur.t30 with s1|s1|s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases cur.t26 with s3|s3
     ·rcases cur.t27 with s4|s4
      ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s4]
      ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,pos,nt,s2,s3,s4]
     ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s2,s3]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t2,base.t5,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s1,s2]
   ·rcases cur.t27 with s2|s2
    ·rcases cur.t15 with s3|s3
     ·rcases cur.t17 with s4|s4|s4
      ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t0,base.t5,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s2,s3,s4]
     ·linarith only[base.t0,base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·rcases cur.t15 with s3|s3
     ·rcases cur.t17 with s4|s4|s4
      ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s4]
      ·linarith only[he,s3,s4]
      ·linarith only[base.t2,base.t7,cur.MW,cur.t24.1,cur.t25,pos,hf,he,nt,s2,s3,s4]
     ·linarith only[base.t0,base.t4,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
   ·linarith only[base.t0,base.t4,base.t7,base.t8,base.t9,base.Ma.2,cur.sM,cur.t24.2,cur.t25,pos,he,nt,s0,s1]
   ·linarith only[base.t2,base.t4,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s1]
  ·linarith only[base.t0,base.t2,base.t9,base.Ma.1,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0]
 ·suffices ans:0<=(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w by
   have gg:0<g:=by have u:=cur.sM;omega
   simp only[sS.value,eq81r13,zero_mul,add_zero,zero_add,one_mul,if_pos gg]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(16)*r+(-15)*e+(-12)*g+(34)*i+(-34)*v+(8)*D+(32)*e+(6)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·linarith only[base.t0,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·rcases le_or_gt (w) (41) with s1|s1
   ·rcases le_or_gt (((r-e)/2)) (11) with s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t4,base.t8,base.Ma.2,cur.t24.1,he,s1,s2,s4]
      ·linarith only[base.t0,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s3,s4]
      ·linarith only[base.t0,base.t7,base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s2,s3,s4]
      ·linarith only[base.t0,base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s1,s2,s3,s4]
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s1,s2,s3.1]
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[base.t2,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s1,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t8,base.t9,base.Ma.1,cur.MW,cur.t24.1,pos,nt,s1,s2,s3]
     ·linarith only[base.t0,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,hf,he,nt,s3]
     ·rcases cur.t27 with s4|s4
      ·rcases cur.t15 with s5|s5
       ·linarith only[base.t0,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s4,s5]
       ·linarith only[base.t0,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s2,s3,s5]
      ·rcases cur.t15 with s5|s5
       ·linarith only[base.t2,base.t7,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s1,s4.1,s5]
       ·linarith only[base.t0,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s2,s3,s5]
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t0,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,hf,he,nt,s0,s2]
    ·rcases le_or_gt (((r-e)/2)) (11) with s3|s3
     ·rcases cur.t27 with s4|s4
      ·rcases le_or_gt (r) (22) with s5|s5
       ·rcases le_or_gt (i) (0) with s6|s6
        ·linarith only[base.t1,base.t7,he,s0,s1,s5,s6]
        ·rcases le_or_gt (k) (19) with s7|s7
         ·linarith only[base.t1,base.t2,base.t7,s1,s7]
         ·linarith only[base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s0,s4,s6,s7]
       ·linarith only[base.t0,base.t7,base.Kz,base.Ma.2,cur.t16,pos,he,nt,s1,s2,s3,s4,s5]
      ·linarith only[base.t0,base.t7,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,nt,s0,s1,s3,s4.1]
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[he,s2,s4]
      ·linarith only[base.t0,base.t2,base.t7,base.t8,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s3,s4]
      ·linarith only[base.t0,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s1,s4]
      ·linarith only[base.t0,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s2,s3,s4]
  ·linarith only[base.t0,base.t3,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r13p1{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 1):
 18*db+17*dp<=(1)*(x 10/2)+(16)*(nJ x)+(-15)*(jH x)+(-12)*(kH x)+(34)*(x 4+x 5)+(-34)*(x 6)+(8)*(-8)+(32)*(((17408+jH x)/3))+(6)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(1)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\y<=18560/\3*m<=17408+1*y) at row
 have eq:=ac.hh
 have hh:h=8:=by clear*-row eq;omega
 have ci:=Int.cast_le (R:=ℚ).mpr (show 3*m<=17408+y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((17408+jH x)/3):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r13 1 (eq81r13good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r13] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
lemma eq81r13p2{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 2):
 18*db+17*dp<=(1)*(x 10/2)+(16)*(nJ x)+(-15)*(jH x)+(-12)*(kH x)+(34)*(x 4+x 5)+(-34)*(x 6)+(8)*(-8)+(32)*(((33826+129*jH x)/256))+(6)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(1)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\18624<=y) at row
 have eq:=ac.hh
 have hh:h=8:=by clear*-row eq;omega
 have cb:=ac.cap32y79 (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 256*m<=33826+129*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((33826+129*jH x)/256):=by linarith only[ci,ac.yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r13 1 (eq81r13good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r13] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def eq81r14:sS:=⟨1,7,12,-6,0,-16,4,0,3,0⟩
lemma eq81r14good{h:ℤ}(he:h=16):eq81r14.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w by
   simp only[sS.value,eq81r14,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  have hz:=hz (by have p:=cur.sM;omega)
  rcases cur.t15 with s0|s0
  ·rcases cur.t22 with s1|s1|s1
   ·rcases cur.t21 with s2|s2|s2
    ·linarith only[base.t2,base.t3,base.t6,base.t7,base.t9,cur.sM.2,pos,he,nt,s0,s1,s2]
    ·linarith only[base.t1,base.t2,base.t3,base.t9,cur.sM.2,cur.MW,pos,hz,he,nt,s1,s2]
    ·rcases cur.t16 with s3|s3
     ·linarith only[base.t3,base.t5,base.t9,cur.sM.2,pos,nt,s1,s2.1,s3]
     ·linarith only[base.t2,base.t3,base.t7,base.t9,cur.sM.2,pos,nt,s0,s1,s2.2,s3.1]
   ·linarith only[base.t2,base.t3,base.t6,base.t7,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
   ·linarith only[base.t1,base.t2,base.t3,base.t9,base.Kz,cur.sM.2,cur.MW,pos,hz,he,nt,s1]
  ·rcases cur.t22 with s1|s1|s1
   ·rcases cur.t16 with s2|s2
    ·linarith only[base.t3,base.t5,base.t9,cur.sM.2,pos,nt,s0,s1,s2]
    ·rcases cur.t21 with s3|s3|s3
     ·linarith only[base.t2,base.t3,base.t7,base.t9,cur.sM.2,pos,hf,he,nt,s0,s1,s3]
     ·linarith only[base.t1,base.t2,base.t3,base.t9,cur.sM.2,pos,hz,he,nt,s1,s2.2,s3]
     ·linarith only[base.t0,base.t2,base.t3,base.t9,cur.sM.2,pos,nt,s1,s2.1,s3.1]
   ·linarith only[base.t0,base.t2,base.t3,base.t9,base.Kz,cur.sM.2,pos,he,nt,s0,s1]
   ·linarith only[base.t1,base.t2,base.t3,base.t9,base.Kz,cur.sM.2,cur.MW,pos,hz,he,nt,s1]
 ·suffices ans:0<=(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w by
   simp only[sS.value,eq81r14,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  rcases cur.t26 with s0|s0
  ·linarith only[base.t2,base.t3,base.t6,base.t9,base.Kz,cur.sM,cur.MW,pos,hf,he,nt,s0]
  ·linarith only[base.t2,base.t7,base.t9,base.Kz,cur.sM,cur.MW,cur.t24,pos,hf,he,nt,s0]
 ·suffices ans:0<=(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w by
   simp only[sS.value,eq81r14,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·rcases cur.t26 with s2|s2
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
     ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s1,s2,s3]
    ·linarith only[base.t2,base.t3,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s1,s2]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t2,base.t5,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s0,s1]
  ·rcases cur.t15 with s1|s1
   ·rcases cur.t17 with s2|s2|s2
    ·rcases cur.t27 with s3|s3
     ·rcases cur.t26 with s4|s4
      ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s2,s3,s4]
      ·linarith only[base.t2,base.t3,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s2,s4]
     ·linarith only[base.t2,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,nt,s2,s3]
    ·linarith only[he,s1,s2]
    ·linarith only[base.t2,base.t5,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s1,s2]
   ·rcases cur.t27 with s2|s2
    ·linarith only[base.t5,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
    ·linarith only[base.t0,base.t2,cur.MW,cur.t16,cur.t24.1,pos,nt,s0,s1,s2]
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.2,cur.t25,pos,he,nt,s0]
  ·rcases cur.t29 with s2|s2
   ·linarith only[base.t2,base.t3,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0,s2]
   ·rcases le_or_gt (((r-e)/2)) (15) with s7|s7
    ·linarith only[base.t1,base.t2,base.t9,base.Ma.2,cur.sM,cur.t24.1,cur.t25,pos,he,nt,s0,s7]
    ·rcases cur.t15 with s8|s8
     ·linarith only[base.t2,base.t3,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2,s8]
     ·linarith only[base.t3,base.Ma.1,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s2,s7,s8]
 ·suffices ans:0<=(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w by
   simp only[sS.value,eq81r14,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(1)*k+(7)*r+(12)*e+(-6)*g+(-16)*v+(4)*D+(3)*c+(1)*fund+(1)*w<=-1:=by clear*-jR;omega
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s0]
  ·rcases le_or_gt (((r-e)/2)) (22) with s1|s1
   ·rcases le_or_gt (k) (41) with s2|s2
    ·rcases le_or_gt (w) (83) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s1,s2,s3,s4]
      ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,cur.sM,cur.MW,cur.t24.1,cur.t25,pos,he,nt,s4]
      ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s1,s4]
      ·linarith only[base.t8,cur.sM,cur.t24.1,he,s2,s3,s4]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t1,base.t2,base.t7,base.t8,base.Kz,base.Ma.2,cur.t16,cur.t24.1,pos,he,nt,s0,s1,s4]
      ·rcases le_or_gt (k) (40) with s5|s5
       ·linarith only[base.t1,base.t2,base.t7,s3,s5]
       ·linarith only[base.t2,base.t7,base.Kz,base.Ma.2,cur.t16,pos,he,nt,s0,s1,s3,s4,s5]
    ·rcases cur.t27 with s3|s3
     ·linarith only[base.t8,base.t9,base.Kz,base.Ma.2,cur.sM,cur.t24.1,pos,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2,s3.1]
   ·rcases cur.t15 with s2|s2
    ·linarith only[base.t2,base.t3,base.t7,base.t8,base.Kz,cur.MW,cur.t16,cur.t24.1,pos,he,nt,s0,s2]
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[he,s2,s3]
     ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Ma.1,cur.MW,cur.t24.1,pos,he,nt,s0,s1,s3]
     ·linarith only[base.t2,base.t3,base.t7,base.t8,base.t9,base.Kz,cur.sM,cur.MW,cur.t24.1,pos,he,nt,s3]
     ·linarith only[base.t3,base.Kz,base.Ma.1,cur.MW,cur.t16,pos,he,nt,s1,s2,s3]
  ·linarith only[base.t2,base.t3,base.t8,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,pos,hf,he,nt,s0]
lemma eq81r14p3{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 3):
 9*db+8*dp<=(1)*(x 10/2)+(7)*(nJ x)+(12)*(jH x)+(-6)*(kH x)+(-16)*(x 6)+(4)*(-16)+(3)*((x 18-x 19)/2+jH x/4)+(1)*(fund)+(1)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\y<=2560) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 eq81r14 1 (eq81r14good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r14] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def eq81r15:sS:=⟨3,13,2,-10,13,-22,7,0,5,1⟩
lemma eq81r15good{h:ℤ}(he:h=4):eq81r15.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·suffices ans:0<=(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x by
   simp only[sS.value,eq81r15,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t21 with s0|s0|s0
  ·rcases cur.t15 with s1|s1
   ·linarith only[base.t2,base.t3,base.t6,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1]
   ·linarith only[base.t0,base.t2,base.t3,base.t7,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s0,s1]
  ·rcases cur.t16 with s1|s1
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t0,base.t3,base.t5,base.t9,base.t10,cur.sM.2,cur.MW,he,nt,s0,s1,s2]
    ·linarith only[he,s0,s2]
    ·linarith only[base.t0,base.t3,base.t5,base.t9,base.t10,base.Kz,cur.sM.2,cur.MW,he,nt,s1,s2]
    ·linarith only[base.t0,base.t3,base.t5,base.t9,base.Kz,cur.sM.2,cur.MW,nt,s0,s1,s2]
   ·rcases cur.t20 with s2|s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.t10,cur.sM.2,he,nt,s0,s1.1,s1.2,s2]
    ·linarith only[he,s0,s2]
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.t10,base.Kz,cur.sM.2,he,nt,s1.1,s1.2,s2]
    ·linarith only[base.t0,base.t2,base.t3,base.t9,base.Kz,cur.sM.2,nt,s0,s1.1,s1.2,s2]
  ·rcases cur.t16 with s1|s1
   ·rcases cur.t22 with s2|s2|s2
    ·linarith only[base.t0,base.t3,base.t5,base.t7,base.t9,base.t10,cur.sM.2,nt,s0.1,s1,s2]
    ·linarith only[he,s0.1,s2]
    ·linarith only[he,s0.2,s2]
   ·rcases cur.t22 with s2|s2|s2
    ·linarith only[base.t0,base.t2,base.t3,base.t7,base.t9,base.t10,cur.sM.2,nt,s0.1,s1.1,s2]
    ·linarith only[he,s0.1,s2]
    ·linarith only[he,s0.2,s2]
 ·suffices ans:0<=(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x by
   simp only[sS.value,eq81r15,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x<=-1:=by clear*-jR;omega
  linarith only[base.t0,base.t2,base.t6,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24,he,nt]
 ·suffices ans:0<=(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x by
   simp only[sS.value,eq81r15,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x<=-1:=by clear*-jR;omega
  rcases cur.t30 with s0|s0|s0|s0
  ·rcases cur.t17 with s1|s1|s1
   ·linarith only[base.t0,base.t2,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1]
   ·linarith only[he,s0,s1]
   ·linarith only[base.t0,base.t2,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s0,s1]
  ·rcases cur.t27 with s1|s1
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t5,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s1,s2]
   ·rcases cur.t15 with s2|s2
    ·rcases cur.t17 with s3|s3|s3
     ·linarith only[base.t0,base.t2,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s1,s3]
     ·linarith only[he,s2,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t10,cur.MW,cur.t24.1,cur.t25,he,nt,s1,s2,s3]
    ·linarith only[base.t0,base.t2,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s1,s2]
  ·linarith only[base.t0,base.t2,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.2,cur.t25,he,nt,s0]
  ·rcases cur.t29 with s1|s1
   ·linarith only[base.t0,base.t2,base.t7,base.t10,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s0,s1]
   ·rcases le_or_gt (((r-e)/2)) (3) with s2|s2
    ·linarith only[base.t2,base.t4,base.t7,base.t9,base.t10,base.Ma.2,cur.sM,cur.t24.1,cur.t25,he,nt,s0,s2]
    ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Ma.1,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s1,s2]
 ·suffices ans:0<=(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x by
   simp only[sS.value,eq81r15,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! jR
  have nt:(3)*k+(13)*r+(2)*e+(-10)*g+(13)*i+(-22)*v+(7)*D+(5)*c+(1)*x<=-1:=by clear*-jR;omega
  have hi:=hi (by have p:=cur.sM;omega)
  rcases cur.t18 with s0|s0|s0|s0
  ·linarith only[base.t0,base.t3,base.t7,base.t8,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,cur.t25,he,nt,s0]
  ·linarith only[base.t0,base.t3,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,he,nt,s0]
  ·rcases le_or_gt (k) (10) with s1|s1
   ·rcases le_or_gt (i) (0) with s2|s2
    ·rcases cur.t23 with s3|s3|s3|s3
     ·linarith only[base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,hi,he,nt,s0,s1,s2,s3]
     ·linarith only[base.t0,base.t3,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.MW,cur.t24.1,cur.t25,he,nt,s3]
     ·linarith only[base.t0,base.t2,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,he,nt,s3]
     ·linarith only[base.t1,base.t7,base.t8,cur.sM,cur.t24.1,he,s1,s2,s3]
    ·rcases le_or_gt (w) (21) with s3|s3
     ·rcases cur.t23 with s4|s4|s4|s4
      ·linarith only[base.t2,base.t7,base.t8,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,he,nt,s1,s3,s4]
      ·linarith only[base.t2,base.t7,base.t8,base.t9,base.t10,cur.sM,cur.t24.1,cur.t25,hi,he,nt,s2,s4]
      ·linarith only[base.t2,base.t7,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,he,nt,s2,s4]
      ·linarith only[base.t2,base.t8,base.t9,base.t10,base.Kz,cur.sM,cur.t24.1,hi,he,nt,s2,s3,s4]
     ·linarith only[base.t1,base.t2,base.t7,base.t8,base.t10,base.Kz,cur.t16,cur.t24.1,hi,he,nt,s0,s3]
   ·rcases cur.t27 with s2|s2
    ·rcases le_or_gt (r) (11) with s3|s3
     ·linarith only[base.t8,cur.sM,cur.t24.1,he,s0,s1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t7,base.t8,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s2,s4]
      ·linarith only[base.t0,base.t10,base.Kz,cur.MW,cur.t16,he,nt,s1,s2,s3,s4]
    ·rcases le_or_gt (((r-e)/2)) (5) with s3|s3
     ·linarith only[base.t4,base.Ma.2,cur.sM,cur.t24.1,he,s0,s1,s2.1,s3]
     ·rcases cur.t15 with s4|s4
      ·linarith only[base.t0,base.t2,base.t7,base.t10,base.Kz,cur.MW,cur.t16,cur.t24.1,he,nt,s0,s2.1,s4]
      ·rcases cur.t23 with s5|s5|s5|s5
       ·linarith only[he,s4,s5]
       ·linarith only[base.t0,base.t7,base.t9,base.t10,base.Ma.1,cur.MW,cur.t24.1,cur.t25,he,nt,s0,s2.1,s3,s5]
       ·linarith only[base.t0,base.t2,base.t7,base.t9,base.t10,base.Kz,cur.sM,cur.MW,cur.t24.1,nt,s1,s2.1,s5]
       ·linarith only[base.t0,base.t2,base.t10,base.Kz,base.Ma.1,cur.MW,cur.t16,cur.t24.2,he,nt,s2.2,s3,s4,s5]
  ·linarith only[base.t0,base.t3,base.t8,base.t9,base.t10,base.Kz,cur.t16,cur.t24.1,cur.t25,cur.t26,he,nt,s0]
lemma eq81r15p0{x:ℕ→ℚ}{db dp fund:ℚ}(f:asq x db dp fund 0):
 19*db+16*dp<=(3)*(x 10/2)+(13)*(nJ x)+(2)*(jH x)+(-10)*(kH x)+(13)*(x 4+x 5)+(-22)*(x 6)+(7)*(-4)+(5)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 eq81r15 0 (eq81r15good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,eq81r15] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
