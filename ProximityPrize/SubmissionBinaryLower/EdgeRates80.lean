import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def e80n1240:EdgeRate70:=⟨1,4,-5,-3,7,-2,2,0,2,1⟩
theorem e80n1240good{h:ℤ}(height:h=4):e80n1240.GoodG9 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1240,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t20 with s3|s3|s3|s3
   ·rcases t21 with s4|s4|s4
    ·rcases t15 with s5|s5
     ·linarith only[t0,t4,t6,t7,t9,t10,t13.2,height,nt,s3,s4,s5]
     ·linarith only[t0,t2,t4,t7,t9,t10,t13.2,height,nt,s3,s4,s5]
    ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,nt,s2,s3,s4]
    ·rcases t16 with s5|s5
     ·linarith only[t0,t4,t7,t9,t10,t12.1,t13.2,nt,s2,s3,s4.1,s5]
     ·linarith only[t0,t2,t4,t7,t9,t10,t13.2,nt,s3,s4.1,s5.1]
   ·rcases t15 with s4|s4
    ·linarith only[t0,t4,t6,t7,t9,t10,t11,t13.2,height,nt,s3,s4]
    ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,nt,s3,s4]
   ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,nt,s2,s3]
   ·linarith only[t0,t2,t4,t6,t9,t11,t12.1,t13.2,height,nt,s2,s3]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t4:=base.t4
  have t6:=base.t6
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1240,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  linarith only[t0,t2,t4,t6,t9,t10,t11,t13,t24,height,nt]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1240,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t26 with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·rcases t17 with s5|s5|s5
     ·linarith only[t0,t2,t4,t7,t10,t12.1,t16,t24.1,t25,height,nt,s2,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t7,t10,t12.1,t24.1,t25,height,nt,s2,s4,s5]
    ·rcases le_or_gt (w-g) (-16) with s5|s5
     ·rcases t17 with s6|s6|s6
      ·linarith only[t0,t4,t7,t10,t12.1,t14,t16,t24.1,t25,height,nt,s2,s6]
      ·rcases t27 with s7|s7
       ·linarith only[t0,t10,t12.1,t16,t24.1,height,nt,s2,s4,s5,s6,s7]
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,nt,s4,s6,s7]
      ·linarith only[t0,t4,t7,t10,t12.1,t14,t24.1,t25,height,nt,s2,s4,s6]
     ·linarith only[t1,t4,t7,t9,t10,t12.1,t13,t24.2,height,nt,s2,s4,s5]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,t13,t24.2,height,nt,s3,s4]
    ·linarith only[t0,t2,t4,t7,t9,t10,t13,t24.1,height,nt,s3,s4]
   ·rcases t30 with s4|s4|s4|s4
    ·linarith only[t0,t4,t7,t10,t14,t16,t24.1,t25,height,nt,s3,s4]
    ·linarith only[t0,t4,t7,t10,t14,t16,t24.1,t25,height,nt,s3,s4]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,t13,t24.2,t25,height,nt,s4]
    ·rcases le_or_gt (((r-e)/2)) (3) with s5|s5
     ·linarith only[t2,t4,t7,t9,t10,t12.2,t13,t24.1,t25,height,nt,s4,s5]
     ·linarith only[t0,t2,t4,t7,t9,t10,t12.1,t16,t24.1,t25,height,nt,s5]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1240,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-2)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (r) (10) with s2|s2
  ·linarith only[t1,t2,t8,t13,t24.1,t25,height,s2]
  ·rcases le_or_gt (((r-e)/2)) (5) with s3|s3
   ·rcases t23 with s4|s4|s4|s4
    ·linarith only[t0,t4,t7,t8,t10,t11,t16,t24.1,t26,height,nt,s4]
    ·linarith only[t0,t4,t7,t8,t10,t16,t24.1,height,nt,s2,s4]
    ·linarith only[t1,t4,t7,t8,t9,t10,t11,t12.2,t13,t24.1,height,nt,s3,s4]
    ·rcases t18 with s5|s5|s5|s5
     ·linarith only[t0,t4,t7,t8,t10,t11,t16,t24.1,t26,height,nt,s5]
     ·linarith only[t0,t4,t7,t8,t10,t16,t24.1,height,nt,s2,s5]
     ·rcases le_or_gt (i) (0) with s6|s6
      ·linarith only[t1,t4,t7,t8,t12.2,t13,t24.1,height,s3,s5,s6]
      ·rcases t15 with s7|s7
       ·linarith only[t1,t4,t7,t8,t10,t11,t16,t24.1,height,nt,s5,s6,s7]
       ·linarith only[t2,t4,t7,t10,t11,t16,height,nt,s2,s4,s6,s7]
     ·linarith only[t0,t4,t8,t9,t10,t11,t16,t24.1,t25,t26,nt,s2,s5]
   ·linarith only[t0,t4,t7,t8,t10,t11,t12.1,t16,t24.1,height,nt,s3]
def e80n1241:EdgeRate70:=⟨3,10,0,-8,12,-17,6,0,3,1⟩
theorem e80n1241good{h:ℤ}(height:h=4):e80n1241.GoodG9 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t22:=cur.t22
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1241,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases t22 with s2|s2|s2
  ·rcases t16 with s3|s3
   ·linarith only[t0,t5,t6,t9,t10,t13.2,nt,s2,s3]
   ·linarith only[t0,t2,t6,t9,t10,t13.2,nt,s2,s3.1]
  ·rcases t15 with s3|s3
   ·linarith only[t2,t6,t7,t9,t10,t11,t13.2,height,nt,s2,s3]
   ·linarith only[t0,t2,t7,t9,t10,t11,t13.2,height,nt,s2,s3]
  ·rcases le_or_gt (k-w) (11) with s3|s3
   ·rcases t20 with s4|s4|s4|s4
    ·rcases t16 with s5|s5
     ·linarith only[t0,t5,t9,t10,t13.2,t14,height,nt,s2,s4,s5]
     ·linarith only[t0,t2,t9,t10,t13.2,height,nt,s2,s4,s5.1,s5.2]
    ·linarith only[height,s2,s4]
    ·linarith only[t0,t2,t9,t10,t11,t13.2,t14,height,nt,s3,s4]
    ·rcases t16 with s5|s5
     ·linarith only[t0,t5,t9,t11,t13.2,t14,height,nt,s2,s4,s5]
     ·linarith only[t0,t2,t9,t11,t13.2,height,nt,s2,s4,s5.1,s5.2]
   ·rcases t16 with s4|s4
    ·linarith only[t0,t5,t9,t10,t11,t13.2,height,nt,s2,s3,s4]
    ·linarith only[t0,t2,t9,t10,t11,t13.2,height,nt,s2,s3,s4.1]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t4:=base.t4
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1241,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases t25 with s2|s2
  ·linarith only[t0,t4,t7,t9,t10,t11,t13,t14,t24,height,nt,s2]
  ·linarith only[t0,t2,t6,t9,t10,t11,t13,height,nt,s2]
 ·have t0:=base.t0
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  suffices ans:0<=(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1241,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases le_or_gt (w-g) (-27) with s3|s3
   ·rcases t26 with s4|s4
    ·rcases t15 with s5|s5
     ·rcases t17 with s6|s6|s6
      ·rcases t27 with s7|s7
       ·linarith only[t0,t5,t7,t10,t16,t24.1,t25,nt,s6,s7]
       ·linarith only[t0,t2,t7,t10,t16,t24.1,nt,s4,s6,s7]
      ·linarith only[height,s5,s6]
      ·linarith only[t0,t4,t7,t10,t12.1,t14,t24.1,t25,height,nt,s2,s5,s6]
     ·rcases t27 with s6|s6
      ·linarith only[t0,t5,t10,t16,t24.1,t25,height,nt,s3,s5,s6]
      ·linarith only[t0,t2,t10,t16,t24.1,height,nt,s3,s4,s5,s6]
    ·rcases t17 with s5|s5|s5
     ·linarith only[t2,t4,t7,t10,t14,t16,t24.1,t25,height,nt,s4,s5]
     ·linarith only[t0,t2,t10,t16,t24.1,t25,height,nt,s3,s4,s5]
     ·linarith only[t0,t2,t7,t10,t24.1,t25,height,nt,s3,s4,s5]
   ·rcases le_or_gt (v) (0) with s4|s4
    ·rcases t30 with s5|s5|s5|s5
     ·linarith only[t2,t4,t7,t10,t16,t24.2,t25,height,hi0,nt,s3,s5]
     ·rcases t15 with s6|s6
      ·linarith only[t2,t4,t7,t10,t16,t24.2,t25,height,hi0,nt,s3,s6]
      ·linarith only[t0,t5,t7,t10,t16,t24.1,height,nt,s4,s5,s6]
     ·linarith only[t7,t8,t9,t10,t13,t24.2,t25,height,nt,s4,s5]
     ·linarith only[t2,t7,t9,t10,t13,t24.1,t25,height,nt,s4,s5]
    ·rcases t27 with s5|s5
     ·linarith only[s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[t4,t12.2,s5,s6]
      ·rcases t26 with s7|s7
       ·rcases t30 with s8|s8|s8|s8
        ·linarith only[t2,t7,t10,t16,t24.2,height,nt,s3,s4,s7,s8]
        ·rcases t15 with s9|s9
         ·linarith only[t2,t7,t10,t16,t24.2,height,nt,s3,s4,s7,s9]
         ·linarith only[t0,t4,t7,t10,t12.1,t14,t16,t24.1,height,nt,s6,s8,s9]
        ·linarith only[t0,t4,t7,t8,t9,t10,t13,t14,t24.2,height,nt,s7,s8]
        ·linarith only[t2,t4,t7,t9,t10,t13,t14,t24.1,height,nt,s7,s8]
       ·rcases le_or_gt (((r-e)/2)) (1) with s8|s8
        ·linarith only[t2,t4,t12.2,height,s4,s7,s8]
        ·rcases le_or_gt (c) (4) with s9|s9
         ·rcases t30 with s10|s10|s10|s10
          ·linarith only[t16,height,s9,s10]
          ·linarith only[t0,t4,t7,t10,t12.1,t14,t16,t24.1,height,nt,s8,s9,s10]
          ·linarith only[t4,t7,t8,t9,t10,t13,t14,t24.2,t25,height,nt,s10]
          ·rcases le_or_gt (((r-e)/2)) (3) with s11|s11
           ·linarith only[t2,t4,t12.2,t13,height,s4,s10,s11]
           ·linarith only[t0,t2,t7,t9,t10,t12.1,t14,t16,t24.1,t25,height,nt,s11]
         ·rcases t30 with s10|s10|s10|s10
          ·linarith only[t2,t7,t10,t16,t24.2,t25,height,nt,s3,s4,s10]
          ·rcases t15 with s11|s11
           ·linarith only[t2,t7,t10,t16,t24.2,t25,height,nt,s3,s4,s11]
           ·linarith only[t0,t4,t7,t10,t12.1,t14,t24.1,height,nt,s8,s9,s10,s11]
          ·linarith only[t4,t7,t8,t10,t13,t14,t24.2,t25,height,nt,s9,s10]
          ·linarith only[t2,t4,t7,t10,t13,t14,t24.1,t25,height,nt,s9,s10]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t27:=cur.t27
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  suffices ans:0<=(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1241,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(3)*k+(10)*r+(-8)*g+(12)*i+(-17)*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (k-r+w) (25) with s2|s2
  ·rcases le_or_gt (r) (10) with s3|s3
   ·linarith only[t1,t2,t8,t13,t24.1,t25,height,s3]
   ·rcases t18 with s4|s4|s4|s4
    ·linarith only[t0,t7,t8,t10,t11,t16,t24.1,t25,height,nt,s2,s4]
    ·linarith only[t0,t7,t8,t9,t10,t13,t24.1,t25,height,nt,s3,s4]
    ·rcases le_or_gt (r-e) (10) with s5|s5
     ·rcases t23 with s6|s6|s6|s6
      ·linarith only[t2,t4,t7,t8,t10,t11,t16,t24.1,height,nt,s4,s5,s6]
      ·linarith only[t0,t7,t8,t9,t10,t13,t24.1,t25,height,nt,s3,s6]
      ·linarith only[t2,t4,t7,t8,t9,t10,t11,t13,t24.1,height,nt,s5,s6]
      ·rcases le_or_gt (c) (2) with s7|s7
       ·rcases le_or_gt (i) (0) with s8|s8
        ·linarith only[t1,t4,t7,t8,t13,t24.1,height,s4,s5,s8]
        ·rcases le_or_gt (k) (9) with s9|s9
         ·linarith only[t1,t4,t7,height,hi0,s3,s6,s9]
         ·linarith only[t2,t8,t9,t10,t11,t24.1,height,nt,s3,s4,s8,s9]
       ·linarith only[t2,t4,t7,t8,t10,t11,t13,t24.1,height,nt,s4,s5,s7]
     ·rcases le_or_gt (((r-e)/2)) (5) with s6|s6
      ·linarith only[t12.2,s5,s6]
      ·rcases t23 with s7|s7|s7|s7
       ·linarith only[t0,t2,t7,t8,t10,t11,t16,t24.1,height,nt,s4,s7]
       ·linarith only[t0,t7,t8,t9,t10,t12.1,t14,t24.1,t25,nt,s6,s7]
       ·linarith only[t0,t2,t7,t8,t9,t10,t11,t13,t24.1,height,nt,s7]
       ·rcases t15 with s8|s8
        ·linarith only[t0,t4,t7,t8,t10,t11,t14,t16,t24.1,height,nt,s4,s8]
        ·rcases t27 with s9|s9
         ·linarith only[t0,t7,t10,t11,t12.1,t14,t16,height,nt,s6,s7,s8,s9]
         ·linarith only[t0,t4,t10,t11,t12.1,t14,t16,t24.2,height,nt,s6,s7,s8,s9.2]
    ·linarith only[height,s2,s4]
  ·linarith only[t0,t1,t7,t8,t10,t11,t16,t24.1,t25,height,nt,s2]
def e80n1399:EdgeRate70:=⟨1,4,-5,-3,7,-3,2,0,2,1⟩
theorem e80n1399good{h:ℤ}(height:h=4):e80n1399.GoodG9 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1399,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t20 with s3|s3|s3|s3
   ·rcases t21 with s4|s4|s4
    ·rcases t15 with s5|s5
     ·linarith only[t0,t4,t6,t7,t9,t10,t13.2,height,nt,s3,s4,s5]
     ·linarith only[t0,t2,t4,t7,t9,t10,t13.2,height,nt,s3,s4,s5]
    ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,nt,s2,s3,s4]
    ·rcases t16 with s5|s5
     ·linarith only[t0,t4,t7,t9,t10,t12.1,t13.2,nt,s2,s3,s4.1,s5]
     ·linarith only[t0,t2,t4,t7,t9,t10,t13.2,nt,s3,s4.1,s5.1]
   ·rcases t15 with s4|s4
    ·linarith only[t0,t4,t6,t7,t9,t10,t11,t13.2,height,nt,s3,s4]
    ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,nt,s3,s4]
   ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,nt,s2,s3]
   ·linarith only[t0,t2,t4,t6,t9,t11,t12.1,t13.2,height,nt,s2,s3]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t4:=base.t4
  have t6:=base.t6
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1399,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  linarith only[t0,t2,t4,t6,t9,t10,t11,t13,t24,height,nt]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t28:=cur.t28
  have t29:=cur.t29
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1399,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t26 with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·rcases t17 with s5|s5|s5
     ·linarith only[t0,t2,t4,t7,t10,t12.1,t16,t24.1,t25,height,nt,s2,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t7,t10,t12.1,t24.1,t25,height,nt,s2,s4,s5]
    ·rcases le_or_gt (w-g) (-16) with s5|s5
     ·rcases t27 with s6|s6
      ·rcases t15 with s7|s7
       ·linarith only[t0,t4,t7,t10,t12.1,t16,t24.1,nt,s2,s3,s6,s7]
       ·linarith only[t0,t10,t12.1,t16,t24.1,height,nt,s2,s4,s5,s6,s7]
      ·rcases t15 with s7|s7
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,nt,s3,s6,s7]
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,nt,s4,s6,s7]
     ·linarith only[t1,t4,t7,t9,t10,t12.1,t13,t24.2,height,nt,s2,s4,s5]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,t13,t24.2,height,nt,s3,s4]
    ·linarith only[t0,t2,t4,t7,t9,t10,t13,t24.1,height,nt,s3,s4]
   ·rcases le_or_gt (((r-e)/2)) (1) with s4|s4
    ·rcases t30 with s5|s5|s5|s5
     ·linarith only[t2,t4,t7,t10,t12.2,t16,t24.1,t25,height,nt,s3,s4,s5]
     ·linarith only[t2,t4,t7,t10,t12.2,t16,t24.1,t25,height,nt,s3,s4,s5]
     ·linarith only[t1,t4,t7,t8,t9,t10,t12.2,t13,t24.2,t25,height,nt,s4,s5]
     ·linarith only[t4,t12.2,t13,height,hi0,s4,s5]
    ·rcases t30 with s5|s5|s5|s5
     ·linarith only[t0,t4,t7,t10,t12.1,t14,t16,t24.1,t25,nt,s4,s5]
     ·linarith only[t0,t4,t7,t10,t12.1,t14,t16,t24.1,t25,height,nt,s4,s5]
     ·linarith only[t0,t1,t4,t7,t8,t9,t10,t13,t24.2,t25,height,nt,s5]
     ·rcases le_or_gt (((r-e)/2)) (3) with s6|s6
      ·linarith only[t2,t4,t7,t9,t10,t12.2,t13,t24.1,t25,height,nt,s5,s6]
      ·rcases t29 with s7|s7
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,t28,height,nt,s5,s7]
       ·linarith only[t0,t2,t4,t7,t10,t12.1,t16,t24.1,height,nt,s5,s6,s7]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x by
   simp only[EdgeRate70.value,e80n1399,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(1)*k+(4)*r+(-5)*e+(-3)*g+(7)*i+(-3)*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (r) (10) with s2|s2
  ·linarith only[t1,t2,t8,t13,t24.1,t25,height,s2]
  ·rcases le_or_gt (((r-e)/2)) (5) with s3|s3
   ·rcases t23 with s4|s4|s4|s4
    ·linarith only[t0,t4,t7,t8,t10,t11,t16,t24.1,t25,t26,height,nt,s4]
    ·linarith only[t0,t4,t7,t8,t9,t10,t16,t24.1,t25,height,nt,s2,s4]
    ·linarith only[t1,t4,t7,t8,t9,t10,t11,t12.2,t13,t24.1,height,nt,s3,s4]
    ·rcases t18 with s5|s5|s5|s5
     ·linarith only[t0,t4,t7,t8,t10,t11,t16,t24.1,t25,t26,height,nt,s5]
     ·linarith only[t0,t4,t7,t8,t9,t10,t16,t24.1,t25,height,nt,s2,s5]
     ·rcases le_or_gt (i) (0) with s6|s6
      ·linarith only[t1,t4,t7,t8,t12.2,t13,t24.1,height,s3,s5,s6]
      ·rcases t15 with s7|s7
       ·linarith only[t1,t4,t7,t8,t10,t11,t16,t24.1,height,nt,s5,s6,s7]
       ·linarith only[t2,t4,t7,t10,t11,t16,height,nt,s2,s4,s6,s7]
     ·linarith only[t0,t4,t8,t9,t10,t11,t16,t24.1,t25,t26,nt,s2,s5]
   ·linarith only[t0,t2,t4,t7,t8,t10,t11,t12.1,t16,t24.1,height,nt,s3]
def e80n1444:EdgeRate70:=⟨0,28,-28,-18,0,-23,12,56,9,3⟩
theorem e80n1444good{h:ℤ}(height:h=8):e80n1444.GoodG9 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(9)*c+(3)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1444,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(9)*c+(3)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t15 with s3|s3
   ·rcases t21 with s4|s4|s4
    ·linarith only[t1,t2,t4,t6,t9,t10,t11,t13.2,height,pos,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t1,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t1,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·linarith only[t1,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·linarith only[t2,t4,t7,t9,t10,t13.2,pos,nt,s3,s4.2,s5,s6.1]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
   ·rcases t21 with s4|s4|s4
    ·linarith only[t2,t4,t7,t9,t10,t11,t13.2,height,pos,hf,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t1,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t1,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·linarith only[t1,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·linarith only[t0,t2,t4,t9,t10,t13.2,pos,nt,s5,s6.1]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
 ·have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t24:=cur.t24
  have t3:=base.t3
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1444,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund<=-1:=by clear*-fail;omega
  linarith only[t3,t9,t10,t11,t13,t14,t24,height,pos,nt]
 ·have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t3:=base.t3
  have t30:=cur.t30
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1444,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (21) with s2|s2
  ·rcases le_or_gt (r-e) (11) with s3|s3
   ·rcases le_or_gt (((r-e)/2)) (5) with s4|s4
    ·rcases t30 with s5|s5|s5|s5
     ·linarith only[t16,height,s2,s5]
     ·rcases t15 with s6|s6
      ·linarith only[t16,height,s2,s6]
      ·linarith only[t3,t5,t10,t14,t16,pos,nt,s5,s6]
     ·linarith only[t2,t7,t8,t9,t10,t13,t24.2,t25,height,pos,hi0,nt,s3,s5]
     ·linarith only[t2,t9,t10,t13,t25,height,pos,hi0,nt,s3,s5]
    ·linarith only[t12.1,s3,s4]
   ·linarith only[t3,t9,t10,t14,t16,t25,height,pos,hi0,nt,s3]
  ·rcases t15 with s3|s3
   ·rcases t17 with s4|s4|s4
    ·rcases t26 with s5|s5
     ·linarith only[t5,t10,t14,t16,t25,pos,hi0,nt,s4,s5]
     ·linarith only[t2,t10,t14,t16,t25,height,pos,hi0,nt,s4,s5]
    ·linarith only[height,s3,s4]
    ·linarith only[t2,t5,t10,t14,t25,height,pos,hi0,nt,s3,s4]
   ·linarith only[t2,t5,t10,t14,t25,height,pos,hi0,nt,s2,s3]
 ·have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1444,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(28)*r+(-28)*e+(-18)*g+(-23)*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (8) with s2|s2
  ·rcases t18 with s3|s3|s3|s3
   ·linarith only[t16,height,s2,s3]
   ·linarith only[t1,t3,t8,t9,t10,t13,t24.1,t25,height,pos,hi0,nt,s3]
   ·rcases le_or_gt (w-g) (9) with s4|s4
    ·rcases t23 with s5|s5|s5|s5
     ·linarith only[t16,height,s2,s5]
     ·linarith only[t3,t7,t8,t9,t10,t13,t14,t24.1,height,pos,hi0,nt,s3,s5]
     ·linarith only[t3,t7,t8,t9,t10,t11,t13,t14,t24.1,height,pos,hi0,nt,s5]
     ·rcases t27 with s6|s6
      ·rcases t15 with s7|s7
       ·linarith only[t16,height,s2,s7]
       ·rcases le_or_gt (((r-e)/2)) (11) with s8|s8
        ·linarith only[t8,t9,t10,t11,t12.2,t13,t24.1,height,pos,nt,s4,s6,s8]
        ·linarith only[t3,t10,t11,t12.1,t14,t16,height,pos,nt,s7,s8]
      ·linarith only[t3,t9,t10,t11,t13,t14,t24.1,height,pos,nt,s4,s6.1]
    ·rcases le_or_gt (((r-e)/2)) (11) with s5|s5
     ·rcases le_or_gt (e) (0) with s6|s6
      ·linarith only[t1,t7,t12.2,t13,height,hi0,s3,s4,s5,s6]
      ·rcases le_or_gt (k) (19) with s7|s7
       ·linarith only[t1,t4,t7,t13,height,hi0,s4,s7]
       ·rcases le_or_gt (i) (0) with s8|s8
        ·linarith only[t1,t7,t9,t10,t11,t13,height,pos,nt,s3,s4,s6,s8]
        ·rcases le_or_gt (r-w) (-20) with s9|s9
         ·rcases le_or_gt (a) (1) with s10|s10
          ·rcases le_or_gt (((r-e)/2)) (10) with s11|s11
           ·linarith only[t4,t8,t12.2,t13,t24.1,s3,s4,s7,s11]
           ·rcases t15 with s12|s12
            ·linarith only[t7,t10,t11,t16,pos,hi0,nt,s3,s4,s6,s7,s9,s12]
            ·linarith only[t12.1,t24.2,height,s6,s9,s10,s11,s12]
          ·linarith only[t2,t7,t9,t10,t11,t13,t24.1,height,pos,hi0,nt,s3,s6,s10]
         ·linarith only[t2,t9,t10,t11,t13,height,pos,nt,s4,s6,s8,s9]
     ·rcases t15 with s6|s6
      ·linarith only[t1,t7,t8,t10,t11,t16,t24.1,height,pos,hi0,nt,s3,s4,s6]
      ·linarith only[t3,t10,t11,t12.1,t14,t16,height,pos,nt,s5,s6]
   ·linarith only[t2,t8,t10,t11,t16,t24.1,t25,t26,height,pos,hf,hi0,nt,s3]
  ·linarith only[t1,t3,t8,t10,t11,t13,t24.1,t25,height,pos,hi0,nt,s2]
def e80n1486:EdgeRate70:=⟨0,56,-56,-33,24,-69,22,0,17,4⟩
theorem e80n1486good{h:ℤ}(height:h=8):e80n1486.GoodG9 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  suffices ans:0<=(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1486,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t15 with s3|s3
   ·rcases t21 with s4|s4|s4
    ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13.2,height,pos,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s4,s5,s6.1,s6.2]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s5,s7]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
   ·rcases t21 with s4|s4|s4
    ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,hf,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s4,s5,s6.1,s6.2]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s5,s7]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
 ·have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t4:=base.t4
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1486,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund<=-1:=by clear*-fail;omega
  linarith only[t2,t4,t7,t9,t10,t11,t13,t14,t24,height,hf,nt]
 ·have t0:=base.t0
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1486,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases le_or_gt (c) (20) with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·linarith only[t16,height,s3,s4]
    ·rcases t27 with s5|s5
     ·rcases t15 with s6|s6
      ·linarith only[t16,height,s3,s6]
      ·linarith only[t0,t10,t12.1,t16,pos,nt,s2,s4,s5,s6]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[t4,t12.2,s5,s6]
      ·rcases t15 with s7|s7
       ·linarith only[t16,height,s3,s7]
       ·linarith only[t0,t2,t10,t12.1,t16,pos,nt,s4,s6,s7]
    ·linarith only[t2,t4,t7,t8,t9,t10,t13,t24.2,t25,height,pos,hf,nt,s4]
    ·linarith only[t2,t4,t9,t10,t13,t14,t25,height,pos,nt,s4]
   ·rcases t26 with s4|s4
    ·rcases t15 with s5|s5
     ·rcases t17 with s6|s6|s6
      ·rcases t27 with s7|s7
       ·linarith only[t0,t10,t12.1,t16,height,pos,nt,s2,s4,s6,s7]
       ·linarith only[t0,t4,t10,t14,t16,height,pos,nt,s4,s6,s7]
      ·linarith only[height,s5,s6]
      ·linarith only[t0,t2,t4,t7,t10,t12.1,t25,height,hf,nt,s2,s5,s6]
     ·rcases t30 with s6|s6|s6|s6
      ·linarith only[height,s5,s6]
      ·linarith only[t0,t2,t7,t10,t12.1,hf,nt,s2,s3,s5,s6]
      ·linarith only[t2,t4,t7,t8,t10,t13,t24.2,height,pos,hf,nt,s3,s4,s6]
      ·linarith only[t2,t4,t7,t10,t13,height,pos,hf,nt,s3,s4,s6]
    ·rcases t17 with s5|s5|s5
     ·linarith only[t2,t4,t7,t10,t16,t25,height,pos,hf,nt,s4,s5]
     ·linarith only[t2,t4,t7,t10,t25,height,pos,hf,nt,s3,s4,s5]
     ·linarith only[t2,t4,t7,t10,t13,t25,height,pos,hf,nt,s4,s5]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  suffices ans:0<=(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n1486,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(56)*r+(-56)*e+(-33)*g+(24)*i+(-69)*v+(22)*D+(17)*c+(4)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t4,t7,t8,t10,t11,t16,t24.1,t25,t26,height,pos,hf,nt,s2]
  ·linarith only[t0,t4,t8,t9,t10,t13,t24.1,t25,t26,height,pos,nt,s2]
  ·rcases le_or_gt (e) (0) with s3|s3
   ·linarith only[t7,t8,t9,t10,t11,t13,t14,t24.1,height,pos,hi0,nt,s2,s3]
   ·rcases le_or_gt (((r-e)/2)) (10) with s4|s4
    ·linarith only[t1,t2,t4,t7,t8,t12.2,t13,t24.1,height,s2,s4]
    ·rcases t23 with s5|s5|s5|s5
     ·linarith only[t2,t4,t7,t8,t10,t11,t16,t24.1,height,pos,hf,nt,s2,s5]
     ·linarith only[t2,t4,t7,t8,t9,t10,t12.1,t24.1,t25,pos,hf,nt,s4,s5]
     ·linarith only[t2,t4,t7,t8,t9,t10,t11,t13,t24.1,height,pos,hf,nt,s5]
     ·rcases t15 with s6|s6
      ·linarith only[t2,t4,t7,t8,t10,t11,t16,t24.1,height,pos,hf,nt,s2,s6]
      ·rcases t27 with s7|s7
       ·linarith only[t0,t10,t11,t12.1,t16,height,pos,nt,s4,s6,s7]
       ·rcases le_or_gt (v) (0) with s8|s8
        ·linarith only[t4,t7,t9,t10,t11,t12.1,t13,t24.1,height,pos,nt,s2,s4,s7.1,s8]
        ·rcases le_or_gt (((r-e)/2)) (11) with s9|s9
         ·linarith only[t2,t4,t7,t12.2,t13,t24.1,height,s2,s7.1,s8,s9]
         ·linarith only[t0,t2,t10,t11,t12.1,t16,height,pos,nt,s6,s9]
  ·linarith only[t2,t4,t8,t9,t10,t11,t16,t24.1,t25,t26,height,hf,nt,s2]
def e80n703:EdgeRate70:=⟨0,112,-112,-69,0,-136,46,224,35,9⟩
theorem e80n703good{h:ℤ}(height:h=16):e80n703.GoodG9 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(35)*c+(9)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n703,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(35)*c+(9)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t15 with s3|s3
   ·rcases t21 with s4|s4|s4
    ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13.2,height,pos,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s4,s5,s6.1,s6.2]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s5,s7]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
   ·rcases t21 with s4|s4|s4
    ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,hf,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s4,s5,s6.1,s6.2]
    ·rcases t22 with s5|s5|s5
     ·rcases t16 with s6|s6
      ·linarith only[t9,t10,t12.1,t13.2,pos,nt,s2,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s5,s7]
     ·linarith only[height,s4.1,s5]
     ·linarith only[height,s4.2,s5]
 ·have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t7:=base.t7
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n703,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund<=-1:=by clear*-fail;omega
  linarith only[t2,t7,t9,t10,t11,t13,t14,t24,height,pos,hf,nt]
 ·have t10:=base.t10
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n703,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (42) with s2|s2
  ·rcases le_or_gt (r-e) (22) with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·linarith only[t16,height,s2,s4]
    ·rcases t15 with s5|s5
     ·linarith only[t16,height,s2,s5]
     ·rcases t27 with s6|s6
      ·linarith only[t5,t10,t14,t16,pos,nt,s4,s5,s6]
      ·linarith only[t2,t7,t10,t14,t16,pos,hf,nt,s4,s5,s6]
    ·linarith only[t2,t7,t8,t9,t10,t13,t24.2,t25,height,pos,hi0,nt,s3,s4]
    ·linarith only[t2,t9,t10,t13,t25,height,pos,hi0,nt,s3,s4]
   ·linarith only[t2,t9,t10,t14,t16,t25,height,pos,hi0,nt,s3]
  ·rcases t26 with s3|s3
   ·rcases t17 with s4|s4|s4
    ·linarith only[t2,t5,t10,t14,t16,t25,height,pos,nt,s3,s4]
    ·linarith only[t2,t5,t10,t14,t25,height,pos,nt,s2,s3,s4]
    ·linarith only[t2,t5,t10,t13,t14,t25,height,pos,hi0,nt,s4]
   ·linarith only[t2,t10,t14,t16,t25,height,pos,hi0,nt,s2,s3]
 ·have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t3:=base.t3
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n703,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(112)*r+(-112)*e+(-69)*g+(-136)*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (10) with s2|s2
  ·rcases le_or_gt (r) (42) with s3|s3
   ·linarith only[t1,t2,t8,t13,t24.1,t25,height,s3]
   ·rcases t18 with s4|s4|s4|s4
    ·linarith only[t16,height,s2,s4]
    ·linarith only[t3,t8,t9,t10,t24.1,t25,t26,pos,hi0,nt,s3,s4]
    ·rcases le_or_gt (r) (44) with s5|s5
     ·linarith only[t1,t2,t7,t8,t13,t24.1,height,s4,s5]
     ·rcases t23 with s6|s6|s6|s6
      ·linarith only[t16,height,s2,s6]
      ·linarith only[t7,t8,t9,t10,t13,t14,t24.1,t25,pos,hi0,nt,s4,s5,s6]
      ·linarith only[t2,t7,t8,t9,t10,t11,t13,t14,t24.1,pos,hi0,nt,s5,s6]
      ·rcases t15 with s7|s7
       ·linarith only[t16,height,s2,s7]
       ·rcases le_or_gt (((r-e)/2)) (22) with s8|s8
        ·rcases le_or_gt (v) (0) with s9|s9
         ·linarith only[t10,t11,t12.2,t16,height,pos,nt,s5,s7,s8,s9]
         ·linarith only[t2,t4,t7,t8,t12.2,t13,t24.1,height,s4,s8,s9]
        ·linarith only[t3,t10,t11,t12.1,t14,t16,height,pos,nt,s7,s8]
    ·linarith only[t3,t8,t9,t10,t11,t16,t24.1,t25,height,hf,hi0,nt,s3,s4]
  ·linarith only[t1,t3,t8,t10,t11,t13,t24.1,t25,height,pos,hi0,nt,s2]
def e80n827:EdgeRate70:=⟨4,29,-32,-24,14,-40,16,19,12,0⟩
theorem e80n827good{h:ℤ}(height:h=16):e80n827.GoodWide6 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n827,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·rcases t21 with s3|s3|s3
   ·linarith only[t2,t4,t6,t7,t9,t11,t13.2,height,pos,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t1,t2,t4,t5,t9,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s4]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·linarith only[t1,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s3,s5]
   ·rcases t22 with s4|s4|s4
    ·rcases t16 with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·linarith only[t0,t7,t9,t12.1,t13.2,pos,nt,s2,s3.1,s4,s5,s6]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[t4,t12.2,s5.1,s6]
      ·linarith only[t0,t2,t7,t9,t12.1,t13.2,pos,nt,s2,s3.1,s4,s6]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
  ·rcases t21 with s3|s3|s3
   ·linarith only[t2,t4,t7,t9,t11,t13.2,height,pos,hf,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t1,t2,t4,t5,t9,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s4]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·linarith only[t1,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s3,s5]
   ·rcases t22 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t12.1,t13.2,pos,nt,s2,s3.1,s4,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t12.1,t13.2,pos,nt,s3.1,s4,s6.1,s7]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
 ·have t1:=base.t1
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t4:=base.t4
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n827,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t25 with s2|s2
  ·linarith only[t2,t4,t7,t9,t11,t13,t24,height,pos,hf,nt,s2]
  ·linarith only[t1,t2,t4,t6,t9,t11,t13,height,hf,nt,s2]
 ·have t0:=base.t0
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t29:=cur.t29
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n827,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t29 with s2|s2
  ·rcases t17 with s3|s3|s3
   ·rcases t26 with s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t27 with s6|s6
      ·linarith only[t5,t12.1,t16,t24.1,t25,pos,nt,s3,s4,s5,s6]
      ·linarith only[t0,t4,t14,t16,t24.1,pos,nt,s3,s4,s6]
    ·linarith only[t2,t4,t7,t16,t24.1,t25,height,pos,hf,nt,s3,s4]
   ·linarith only[height,s2,s3]
   ·linarith only[t2,t4,t5,t7,t24.1,t25,height,pos,hf,nt,s2,s3]
  ·rcases le_or_gt (((r-e)/2)) (15) with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·rcases t17 with s5|s5|s5
     ·rcases t26 with s6|s6
      ·rcases le_or_gt (((r-e)/2)) (-1) with s7|s7
       ·linarith only[t4,t5,t12.2,s7]
       ·rcases t27 with s8|s8
        ·linarith only[t5,t12.1,t16,t24.1,t25,pos,nt,s5,s6,s7,s8]
        ·linarith only[t0,t2,t4,t16,t24.1,pos,nt,s5,s6,s8]
      ·linarith only[t2,t4,t7,t16,t24.1,t25,height,pos,hf,nt,s5,s6]
     ·linarith only[height,s4,s5]
     ·linarith only[t2,t4,t5,t7,t24.1,t25,height,pos,hf,nt,s4,s5]
    ·rcases t27 with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·rcases t15 with s7|s7
       ·rcases t17 with s8|s8|s8
        ·rcases t26 with s9|s9
         ·linarith only[t5,t12.1,t16,t24.1,t25,pos,nt,s5,s6,s8,s9]
         ·linarith only[t2,t4,t16,t24.1,t25,height,pos,nt,s5,s8,s9]
        ·linarith only[height,s7,s8]
        ·linarith only[t2,t4,t5,t24.1,t25,height,pos,nt,s5,s7,s8]
       ·linarith only[t0,t5,t12.1,t16,t24.1,pos,nt,s4,s5,s6,s7]
     ·rcases t15 with s6|s6
      ·rcases t17 with s7|s7|s7
       ·rcases t26 with s8|s8
        ·linarith only[t0,t4,t14,t16,t24.1,pos,nt,s5,s7,s8]
        ·linarith only[t2,t4,t7,t16,t24.1,t25,height,pos,hf,nt,s7,s8]
       ·linarith only[height,s6,s7]
       ·linarith only[t2,t4,t7,t24.1,t25,height,pos,hf,nt,s5,s6,s7]
      ·linarith only[t0,t4,t14,t16,t24.1,pos,nt,s4,s5,s6]
    ·linarith only[t2,t4,t7,t8,t9,t13,t24.2,height,pos,hf,nt,s2,s4]
    ·linarith only[t2,t4,t9,t12.2,t13,t24.1,t25,height,pos,nt,s3,s4]
   ·linarith only[t0,t4,t12.1,t14,t16,t24.1,t25,height,pos,nt,s2,s3]
 ·have t0:=base.t0
  have t1:=base.t1
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n827,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-32)*e+(-24)*g+(14)*i+(-40)*v+(16)*D+(19)*e+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·linarith only[t2,t4,t7,t8,t11,t16,t24.1,t25,height,pos,hf,nt,s2]
  ·rcases t18 with s3|s3|s3|s3
   ·linarith only[height,s2,s3]
   ·linarith only[t2,t4,t7,t8,t9,t13,t24.1,t25,height,pos,hf,nt,s3]
   ·rcases le_or_gt (e) (0) with s4|s4
    ·linarith only[t2,t7,t8,t9,t11,t13,t14,t24.1,height,pos,nt,s3,s4]
    ·rcases le_or_gt (r-g) (-20) with s5|s5
     ·linarith only[t1,t2,t7,t8,t13,t24.1,height,s3,s5]
     ·rcases t23 with s6|s6|s6|s6
      ·linarith only[height,s2,s6]
      ·linarith only[t2,t4,t7,t8,t9,t13,t24.1,t25,height,pos,hf,nt,s6]
      ·linarith only[t2,t4,t7,t8,t9,t11,t13,t24.1,height,pos,hf,nt,s6]
      ·rcases t27 with s7|s7
       ·linarith only[t0,t4,t9,t11,t13,height,pos,nt,s5,s6,s7]
       ·linarith only[t2,t4,t7,t9,t11,t13,t14,t24.1,height,pos,nt,s3,s7.1]
   ·linarith only[t1,t2,t4,t8,t11,t16,t24.1,t26,height,pos,hf,nt,s3]
def e80n311:EdgeRate70:=⟨8,99,-107,-72,56,-137,48,0,36,2⟩
theorem e80n311good{h:ℤ}(height:h=32):e80n311.GoodWide6 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  suffices ans:0<=(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w by
   simp only[EdgeRate70.value,e80n311,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·rcases t21 with s3|s3|s3
   ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13.2,height,pos,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t0,t2,t4,t5,t9,t10,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t0,t2,t4,t5,t9,t10,t11,t13.2,t14,height,fee,nt,s4]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s3,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s3,s4,s6.1,s6.2]
   ·rcases t22 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s7]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
  ·rcases t21 with s3|s3|s3
   ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,hf,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t0,t2,t4,t5,t9,t10,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t0,t2,t4,t5,t9,t10,t11,t13.2,t14,height,fee,nt,s4]
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s3,s4,s5,s6]
      ·linarith only[t0,t2,t4,t9,t11,t13.2,height,fee,nt,s3,s4,s6.1,s6.2]
   ·rcases t22 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s7]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t4:=base.t4
  have t6:=base.t6
  have t9:=base.t9
  suffices ans:0<=(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w by
   simp only[EdgeRate70.value,e80n311,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w<=-1:=by clear*-fail;omega
  linarith only[t0,t2,t4,t6,t9,t10,t11,t13,t24,height,hf,nt]
 ·have t0:=base.t0
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w by
   simp only[EdgeRate70.value,e80n311,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w<=-1:=by clear*-fail;omega
  rcases t30 with s2|s2|s2|s2
  ·rcases t26 with s3|s3
   ·rcases t17 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t27 with s6|s6
      ·linarith only[t0,t10,t12.1,t16,t24.1,pos,nt,s3,s4,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6,s7]
       ·linarith only[t0,t4,t10,t12.1,t14,t16,t24.1,pos,nt,s3,s4,s7]
    ·linarith only[height,s2,s4]
    ·linarith only[t2,t4,t5,t7,t10,t14,t24.1,t25,height,hf,nt,s2,s4]
   ·linarith only[t2,t4,t10,t14,t16,t24.1,t25,height,pos,nt,s2,s3]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
   ·linarith only[t4,t5,t12.2,s3]
   ·rcases t27 with s4|s4
    ·rcases t15 with s5|s5
     ·rcases t26 with s6|s6
      ·rcases t17 with s7|s7|s7
       ·linarith only[t0,t10,t12.1,t16,t24.1,pos,nt,s3,s4,s6,s7]
       ·linarith only[height,s5,s7]
       ·linarith only[t4,t5,t7,t10,t24.1,t25,height,pos,hf,nt,s4,s5,s7]
      ·linarith only[t2,t4,t10,t16,t24.1,t25,height,pos,nt,s4,s5,s6]
     ·linarith only[t0,t10,t12.1,t16,t24.1,pos,nt,s2,s3,s4,s5]
    ·rcases le_or_gt (((r-e)/2)) (0) with s5|s5
     ·linarith only[t4,t12.2,s4,s5]
     ·rcases t15 with s6|s6
      ·rcases t26 with s7|s7
       ·rcases t17 with s8|s8|s8
        ·linarith only[t0,t4,t10,t12.1,t14,t16,t24.1,pos,nt,s5,s7,s8]
        ·linarith only[height,s6,s8]
        ·linarith only[t0,t2,t4,t7,t10,t24.1,t25,height,hf,nt,s4,s6,s8]
       ·linarith only[t2,t4,t10,t14,t16,t24.1,t25,height,pos,nt,s6,s7]
      ·linarith only[t0,t4,t10,t12.1,t14,t16,t24.1,pos,nt,s2,s5,s6]
  ·linarith only[t2,t4,t7,t8,t9,t10,t13,t24.2,t25,height,pos,hf,nt,s2]
  ·linarith only[t2,t4,t7,t9,t10,t13,t24.1,t25,height,pos,hf,nt,s2]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w by
   simp only[EdgeRate70.value,e80n311,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(8)*k+(99)*r+(-107)*e+(-72)*g+(56)*i+(-137)*v+(48)*D+(36)*c+(2)*x+(2)*fund+(8)*w<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t4,t7,t8,t10,t11,t16,t24.1,t25,t26,height,pos,hf,nt,s2]
  ·linarith only[t4,t7,t8,t9,t10,t13,t24.1,t25,t26,height,pos,hf,nt,s2]
  ·rcases t27 with s3|s3
   ·linarith only[t2,t4,t7,t8,t9,t10,t11,t13,t24.1,height,pos,nt,s2,s3]
   ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13,t24.1,height,pos,nt,s2,s3.1]
  ·linarith only[t2,t4,t8,t9,t10,t11,t16,t24.1,t25,t26,height,hf,nt,s2]
def e80n138:EdgeRate70:=⟨2,10,0,-7,2,-19,5,0,3,1⟩
theorem e80n138good{h:ℤ}(height:h=64):e80n138.GoodG9 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t22:=cur.t22
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  suffices ans:0<=(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n138,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases t22 with s2|s2|s2
  ·rcases t16 with s3|s3
   ·linarith only[t5,t6,t9,t10,t13.2,nt,s2,s3]
   ·linarith only[t0,t2,t6,t9,t10,t13.2,nt,s2,s3.1]
  ·rcases t15 with s3|s3
   ·linarith only[t2,t6,t7,t9,t10,t11,t13.2,height,nt,s2,s3]
   ·linarith only[t0,t2,t7,t9,t10,t11,t13.2,height,nt,s2,s3]
  ·rcases t20 with s3|s3|s3|s3
   ·linarith only[t0,t2,t5,t9,t10,t13.2,t14,height,nt,s2,s3]
   ·linarith only[height,s2,s3]
   ·linarith only[t0,t2,t5,t9,t10,t11,t13.2,t14,height,nt,s3]
   ·linarith only[t0,t2,t5,t9,t11,t13.2,t14,height,nt,s2,s3]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t6:=base.t6
  have t9:=base.t9
  suffices ans:0<=(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n138,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  linarith only[t0,t2,t6,t9,t10,t11,t13,t24,height,nt]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n138,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases le_or_gt (k-w) (-33) with s3|s3
   ·linarith only[t1,t2,t7,t9,t10,t16,t24.2,t25,height,nt,s3]
   ·rcases le_or_gt (w-g) (-512) with s4|s4
    ·rcases t26 with s5|s5
     ·rcases t27 with s6|s6
      ·rcases t17 with s7|s7|s7
       ·linarith only[t5,t7,t10,t16,t24.1,nt,s5,s6,s7]
       ·linarith only[t5,t10,t16,t24.1,t25,height,nt,s4,s5,s6,s7]
       ·linarith only[t2,t5,t7,t10,t24.1,t25,nt,s4,s6,s7]
      ·rcases t17 with s7|s7|s7
       ·linarith only[t4,t7,t10,t14,t16,t24.1,nt,s5,s6,s7]
       ·linarith only[t0,t2,t10,t16,t24.1,height,nt,s4,s5,s6,s7]
       ·linarith only[t0,t2,t7,t10,t24.1,t25,nt,s4,s6,s7]
     ·linarith only[t2,t4,t7,t10,t14,t16,t24.1,t25,height,nt,s4,s5]
    ·rcases le_or_gt (D) (355) with s5|s5
     ·rcases t30 with s6|s6|s6|s6
      ·linarith only[t0,t2,t7,t10,t16,t24.1,t25,height,nt,s5,s6]
      ·linarith only[height,s5,s6]
      ·linarith only[t0,t2,t7,t8,t9,t10,t13,t24.2,t25,height,nt,s6]
      ·linarith only[t0,t2,t7,t9,t10,t13,t24.1,t25,height,nt,s6]
     ·rcases le_or_gt (2*k-w) (1) with s6|s6
      ·rcases le_or_gt (c) (3) with s7|s7
       ·rcases t30 with s8|s8|s8|s8
        ·linarith only[t16,height,s7,s8]
        ·linarith only[t2,t5,t7,t10,t16,t24.1,height,nt,s6,s7,s8]
        ·linarith only[t2,t5,t7,t8,t9,t10,t13,t24.2,nt,s5,s6,s8]
        ·linarith only[t2,t7,t9,t10,t13,t24.1,height,nt,s5,s6,s8]
       ·rcases t17 with s8|s8|s8
        ·linarith only[t2,t7,t10,t16,t24.2,t25,height,nt,s3,s4,s8]
        ·rcases t27 with s9|s9
         ·linarith only[t5,t7,t10,t24.1,height,nt,s5,s7,s8,s9]
         ·linarith only[t2,t7,t10,t24.1,height,nt,s5,s6,s7,s8,s9]
        ·linarith only[t2,t5,t7,t10,t24.1,t25,nt,s5,s6,s8]
      ·rcases le_or_gt (r-w) (0) with s7|s7
       ·linarith only[t5,t24.2,s6,s7]
       ·rcases t30 with s8|s8|s8|s8
        ·rcases t17 with s9|s9|s9
         ·linarith only[t2,t7,t10,t16,t24.2,t25,height,nt,s4,s6,s9]
         ·linarith only[height,s8,s9]
         ·linarith only[t2,t4,t5,t7,t10,t14,t24.1,t25,height,nt,s8,s9]
        ·rcases t17 with s9|s9|s9
         ·linarith only[t2,t7,t10,t16,t24.2,t25,height,nt,s4,s6,s9]
         ·linarith only[t4,t5,t7,t10,t14,t16,t24.1,height,nt,s8,s9]
         ·linarith only[t2,t4,t5,t7,t10,t14,t24.1,t25,nt,s5,s9]
        ·linarith only[t0,t2,t7,t8,t9,t10,t13,t24.2,height,nt,s5,s8]
        ·linarith only[t0,t2,t7,t9,t10,t13,t24.1,height,nt,s5,s8]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  suffices ans:0<=(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x by
   simp only[EdgeRate70.value,e80n138,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(2)*k+(10)*r+(-7)*g+(2)*i+(-19)*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t2,t7,t8,t10,t11,t16,t24.1,t25,t26,height,hi0,nt,s2]
  ·linarith only[t2,t7,t8,t9,t10,t13,t24.1,t25,t26,height,hi0,nt,s2]
  ·linarith only[t0,t2,t7,t8,t9,t10,t11,t13,t24.1,height,nt,s2]
  ·linarith only[t2,t8,t9,t10,t11,t16,t24.1,t25,t26,height,hi0,nt,s2]
def e80n1053:EdgeRate70:=⟨6,108,-113,-75,148,-134,50,147,38,2⟩
theorem e80n1053good{h:ℤ}(height:h=128):e80n1053.GoodWide6 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(38)*c+(2)*x+(2)*fund+(6)*w by
   simp only[EdgeRate70.value,e80n1053,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(38)*c+(2)*x+(2)*fund+(6)*w<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·rcases t21 with s3|s3|s3
   ·linarith only[t4,t6,t7,t9,t10,t11,t13.2,height,pos,hf,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t0,t2,t4,t5,t9,t10,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t0,t2,t4,t5,t9,t10,t11,t13.2,t14,height,fee,nt,s4]
    ·linarith only[t0,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3,s4]
   ·rcases t22 with s4|s4|s4
    ·rcases le_or_gt (e) (0) with s5|s5
     ·linarith only[t0,t5,t7,t9,t10,t13.2,pos,nt,s2,s3.2,s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·rcases t16 with s7|s7
       ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s5,s6,s7]
       ·rcases le_or_gt (((r-e)/2)) (0) with s8|s8
        ·linarith only[t4,t12.2,s7.1,s8]
        ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s5,s8]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
  ·rcases t21 with s3|s3|s3
   ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,hf,nt,s2,s3]
   ·rcases t20 with s4|s4|s4|s4
    ·linarith only[t0,t2,t4,t5,t9,t10,t13.2,t14,height,fee,nt,s3,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t0,t2,t4,t5,t9,t10,t11,t13.2,t14,height,fee,nt,s4]
    ·linarith only[t0,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3,s4]
   ·rcases t22 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t16 with s6|s6
      ·linarith only[t0,t9,t10,t12.1,t13.2,pos,nt,s2,s3.1,s4,s5,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s6.1,s7]
       ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s3.1,s4,s6.1,s7]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w by
   simp only[EdgeRate70.value,e80n1053,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w<=-1:=by clear*-fail;omega
  linarith only[t0,t2,t6,t7,t9,t10,t11,t13,t14,t24,height,hf,nt]
 ·have t0:=base.t0
  have t10:=base.t10
  have t13:=cur.t13
  have t14:=cur.t14
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w by
   simp only[EdgeRate70.value,e80n1053,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w<=-1:=by clear*-fail;omega
  rcases t26 with s2|s2
  ·rcases t30 with s3|s3|s3|s3
   ·rcases t17 with s4|s4|s4
    ·linarith only[t0,t2,t5,t7,t10,t14,t16,t24.1,t25,height,hf,nt,s4]
    ·linarith only[height,s3,s4]
    ·linarith only[t0,t2,t5,t7,t10,t14,t24.1,t25,height,hf,nt,s3,s4]
   ·rcases t17 with s4|s4|s4
    ·linarith only[t0,t2,t5,t7,t10,t14,t16,t24.1,t25,height,hf,nt,s4]
    ·rcases t27 with s5|s5
     ·linarith only[t0,t5,t10,t14,t16,t24.1,pos,nt,s3,s4,s5]
     ·linarith only[t0,t2,t10,t14,t16,t24.1,pos,nt,s3,s4,s5]
    ·linarith only[t0,t2,t5,t7,t10,t14,t24.1,t25,height,hf,nt,s3,s4]
   ·linarith only[t3,t7,t8,t9,t10,t13,t14,t24.2,height,pos,hf,nt,s2,s3]
   ·linarith only[t2,t4,t7,t9,t10,t13,t14,t24.1,height,hf,nt,s2,s3]
  ·rcases t30 with s3|s3|s3|s3
   ·linarith only[t0,t2,t7,t10,t14,t16,t24.1,t25,height,hf,nt,s2,s3]
   ·linarith only[t0,t2,t7,t10,t14,t16,t24.1,t25,height,hf,nt,s2,s3]
   ·linarith only[t2,t7,t8,t9,t10,t13,t14,t24.2,t25,height,pos,hf,nt,s3]
   ·linarith only[t2,t4,t7,t9,t10,t13,t14,t24.1,t25,height,hf,nt,s3]
 ·have t0:=base.t0
  have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w by
   simp only[EdgeRate70.value,e80n1053,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(6)*k+(108)*r+(-113)*e+(-75)*g+(148)*i+(-134)*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*fund+(6)*w<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t0,t3,t7,t8,t10,t11,t16,t24.1,t25,t26,height,hf,nt,s2]
  ·linarith only[t0,t3,t7,t8,t9,t10,t13,t24.1,t25,t26,height,hf,nt,s2]
  ·rcases le_or_gt (((r-e)/2)) (178) with s3|s3
   ·linarith only[t1,t4,t7,t8,t9,t10,t11,t12.2,t13,t24.1,height,pos,nt,s2,s3]
   ·rcases le_or_gt (2*k-w) (2) with s4|s4
    ·rcases t23 with s5|s5|s5|s5
     ·linarith only[t3,t7,t8,t10,t11,t14,t16,t24.1,height,pos,hf,nt,s2,s5]
     ·linarith only[t3,t7,t8,t9,t10,t12.1,t13,t24.1,t25,hf,nt,s2,s3,s4,s5]
     ·linarith only[t3,t7,t8,t9,t10,t11,t13,t14,t24.1,height,pos,hf,nt,s5]
     ·rcases le_or_gt (k-w) (-332) with s6|s6
      ·rcases le_or_gt (i) (0) with s7|s7
       ·rcases le_or_gt (w) (665) with s8|s8
        ·linarith only[t8,t13,t24.1,height,s5,s6,s8]
        ·rcases t15 with s9|s9
         ·linarith only[t1,t3,t7,t8,t10,t11,t16,t24.1,pos,hf,nt,s2,s8,s9]
         ·rcases le_or_gt (((r-e)/2)) (179) with s10|s10
          ·linarith only[t1,t7,t10,t11,t12.2,t16,height,pos,nt,s2,s7,s8,s9,s10]
          ·linarith only[t0,t3,t10,t11,t12.1,t14,t16,height,pos,nt,s5,s9,s10]
       ·rcases t15 with s8|s8
        ·linarith only[t3,t7,t8,t10,t11,t16,t24.1,height,pos,hf,nt,s2,s6,s8]
        ·linarith only[t3,t10,t11,t12.1,t14,t16,height,pos,nt,s3,s5,s7,s8]
      ·linarith only[t8,t13,t24.1,height,s4,s5,s6]
    ·rcases t27 with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (179) with s6|s6
      ·linarith only[t0,t8,t9,t10,t11,t12.2,t13,t24.1,height,pos,nt,s2,s4,s5,s6]
      ·linarith only[t0,t8,t10,t11,t12.1,t14,t16,t24.1,height,pos,nt,s2,s4,s5,s6]
     ·rcases le_or_gt (((r-e)/2)) (179) with s6|s6
      ·linarith only[t4,t12.2,t13,t24.1,height,s2,s4,s5.1,s6]
      ·linarith only[t0,t7,t10,t11,t12.1,t14,t16,t24.1,height,pos,nt,s2,s4,s5.1,s6]
  ·linarith only[t0,t3,t8,t9,t10,t11,t16,t24.1,t25,t26,height,hf,nt,s2]
def e80n1156:EdgeRate70:=⟨10,97,-107,-75,0,-57,50,188,38,0⟩
theorem e80n1156good{h:ℤ}(height:h=256):e80n1156.GoodWide6 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(38)*c+(3)*fund+(10)*w by
   simp only[EdgeRate70.value,e80n1156,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(38)*c+(3)*fund+(10)*w<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·rcases t21 with s3|s3|s3
   ·linarith only[t1,t2,t4,t6,t9,t11,t13.2,height,pos,nt,s2,s3]
   ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3]
   ·rcases t22 with s4|s4|s4
    ·rcases t16 with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·linarith only[t9,t12.1,t13.2,pos,nt,s3.1,s4,s5,s6]
     ·linarith only[t2,t4,t7,t9,t13.2,pos,nt,s2,s3.2,s4,s5.1]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
  ·rcases t21 with s3|s3|s3
   ·linarith only[t2,t4,t7,t9,t11,t13.2,height,pos,hf,nt,s2,s3]
   ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3]
   ·rcases t22 with s4|s4|s4
    ·rcases t16 with s5|s5
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·linarith only[t9,t12.1,t13.2,pos,nt,s3.1,s4,s5,s6]
     ·linarith only[t0,t2,t4,t9,t13.2,pos,nt,s3.1,s4,s5.1]
    ·linarith only[height,s3.1,s4]
    ·linarith only[height,s3.2,s4]
 ·have t1:=base.t1
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t3:=base.t3
  have t6:=base.t6
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w by
   simp only[EdgeRate70.value,e80n1156,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w<=-1:=by clear*-fail;omega
  linarith only[t1,t2,t3,t6,t9,t11,t13,t24,height,pos,hf,nt]
 ·have t1:=base.t1
  have t13:=cur.t13
  have t14:=cur.t14
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t3:=base.t3
  have t30:=cur.t30
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w by
   simp only[EdgeRate70.value,e80n1156,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w<=-1:=by clear*-fail;omega
  rcases t30 with s2|s2|s2|s2
  ·rcases t17 with s3|s3|s3
   ·linarith only[t2,t3,t5,t14,t16,t24.1,t25,height,pos,nt,s3]
   ·linarith only[height,s2,s3]
   ·linarith only[t2,t3,t5,t14,t24.1,t25,height,pos,nt,s2,s3]
  ·rcases t17 with s3|s3|s3
   ·linarith only[t2,t3,t5,t14,t16,t24.1,t25,height,pos,nt,s3]
   ·linarith only[t3,t5,t14,t16,t24.1,pos,nt,s2,s3]
   ·linarith only[t2,t3,t5,t14,t24.1,t25,height,pos,nt,s2,s3]
  ·linarith only[t1,t2,t3,t7,t8,t9,t13,t24.2,t25,height,pos,nt,s2]
  ·linarith only[t1,t2,t3,t9,t13,t24.1,t25,height,pos,nt,s2]
 ·have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w by
   simp only[EdgeRate70.value,e80n1156,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(10)*k+(97)*r+(-107)*e+(-75)*g+(-57)*v+(50)*D+(188)*e+(38)*c+(3)*fund+(10)*w<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t1,t2,t3,t7,t8,t11,t16,t24.1,t26,height,pos,nt,s2]
  ·linarith only[t1,t2,t3,t7,t8,t9,t13,t24.1,t26,height,pos,nt,s2]
  ·rcases le_or_gt (r-g) (-308) with s3|s3
   ·linarith only[t1,t2,t7,t8,t13,t24.1,height,s2,s3]
   ·rcases le_or_gt (k) (667) with s4|s4
    ·rcases t23 with s5|s5|s5|s5
     ·linarith only[t2,t3,t7,t8,t11,t16,t24.1,height,pos,nt,s2,s3,s5]
     ·linarith only[t2,t3,t7,t8,t9,t13,t14,t24.1,height,pos,nt,s3,s5]
     ·linarith only[t1,t2,t3,t7,t8,t9,t11,t13,t24.1,height,pos,nt,s5]
     ·rcases le_or_gt (r-g) (-307) with s6|s6
      ·rcases le_or_gt (fund) (26) with s7|s7
       ·rcases le_or_gt (c) (2) with s8|s8
        ·rcases le_or_gt (((r-e)/2)) (358) with s9|s9
         ·rcases t27 with s10|s10
          ·linarith only[t9,t11,t12.2,t13,height,pos,nt,s3,s5,s9,s10]
          ·rcases le_or_gt (i) (0) with s11|s11
           ·linarith only[t1,t7,t9,t11,t12.2,t13,t24.1,pos,nt,s2,s6,s9,s10.1,s11]
           ·linarith only[t2,t9,t11,t12.2,t13,height,pos,nt,s3,s5,s9,s11]
         ·rcases t15 with s10|s10
          ·linarith only[t16,height,s8,s10]
          ·linarith only[t3,t12.1,height,s6,s9,s10]
        ·linarith only[t3,t11,t13,t14,height,pos,nt,s3,s5,s8]
       ·linarith only[t3,t9,t11,t13,t14,height,nt,s3,s5,s7]
      ·linarith only[t3,t9,t11,t13,t14,height,pos,nt,s5,s6]
    ·linarith only[t3,t8,t9,t11,t13,t14,t24.1,height,pos,nt,s2,s4]
  ·linarith only[t1,t2,t3,t8,t9,t11,t16,t24.1,t26,height,hf,nt,s2]
def e80n1207:EdgeRate70:=⟨4,29,-33,-24,0,-17,16,0,12,0⟩
theorem e80n1207good{h:ℤ}(height:256<=h):e80n1207.GoodWide6 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  suffices ans:0<=(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n1207,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t22 with s2|s2|s2
  ·rcases t15 with s3|s3
   ·rcases t16 with s4|s4
    ·rcases t21 with s5|s5|s5
     ·linarith only[t1,t2,t4,t6,t9,t13.2,height,pos,nt,s2,s3,s5]
     ·linarith only[t1,t2,t4,t5,t9,t13.2,t14,height,fee,nt,s2,s5]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s6|s6
      ·linarith only[t4,t5,t12.2,s6]
      ·linarith only[t9,t12.1,t13.2,pos,nt,s2,s4,s5.1,s6]
    ·linarith only[t0,t2,t4,t7,t9,t13.2,pos,nt,s2,s3,s4.1]
   ·rcases t16 with s4|s4
    ·rcases le_or_gt (e) (0) with s5|s5
     ·linarith only[t5,t9,t13.2,pos,nt,s2,s3,s4,s5]
     ·rcases t21 with s6|s6|s6
      ·linarith only[t2,t4,t7,t9,t13.2,height,pos,hf,nt,s2,s3,s6]
      ·linarith only[t1,t2,t4,t5,t9,t13.2,t14,height,fee,nt,s2,s6]
      ·rcases le_or_gt (((r-e)/2)) (-1) with s7|s7
       ·linarith only[t4,t5,t12.2,s7]
       ·linarith only[t9,t12.1,t13.2,pos,nt,s2,s4,s6.1,s7]
    ·linarith only[t0,t2,t4,t9,t13.2,pos,nt,s2,s3,s4.1]
  ·rcases t15 with s3|s3
   ·linarith only[t1,t2,t4,t6,t9,t11,t13.2,height,pos,nt,s2,s3]
   ·linarith only[t2,t4,t7,t9,t11,t13.2,height,pos,hf,nt,s2,s3]
  ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s2]
 ·have t1:=base.t1
  have t11:=base.t11
  have t13:=cur.t13
  have t2:=base.t2
  have t24:=cur.t24
  have t4:=base.t4
  have t6:=base.t6
  have t9:=base.t9
  suffices ans:0<=(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n1207,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  linarith only[t1,t2,t4,t6,t9,t11,t13,t24,height,hf,nt]
 ·have t0:=base.t0
  have t1:=base.t1
  have t12:=base.t12
  have t13:=cur.t13
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n1207,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t30 with s2|s2|s2|s2
  ·rcases t26 with s3|s3
   ·rcases t17 with s4|s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t27 with s6|s6
      ·linarith only[t12.1,t16,t24.1,pos,nt,s3,s4,s5,s6]
      ·linarith only[t0,t2,t4,t16,t24.1,pos,nt,s3,s4,s6]
    ·linarith only[height,s2,s4]
    ·linarith only[t2,t4,t5,t7,t24.1,t25,height,pos,hf,nt,s2,s4]
   ·linarith only[t1,t2,t4,t16,t24.1,t25,height,pos,nt,s2,s3]
  ·rcases le_or_gt (((r-e)/2)) (-1) with s3|s3
   ·linarith only[t4,t5,t12.2,s3]
   ·rcases t15 with s4|s4
    ·rcases t17 with s5|s5|s5
     ·rcases t26 with s6|s6
      ·rcases t27 with s7|s7
       ·linarith only[t12.1,t16,t24.1,pos,nt,s3,s5,s6,s7]
       ·linarith only[t0,t2,t4,t16,t24.1,pos,nt,s5,s6,s7]
      ·linarith only[t1,t2,t4,t16,t24.1,t25,height,pos,nt,s5,s6]
     ·linarith only[height,s4,s5]
     ·linarith only[t2,t4,t5,t7,t24.1,t25,height,pos,hf,nt,s4,s5]
    ·rcases t27 with s5|s5
     ·linarith only[t12.1,t16,t24.1,pos,nt,s2,s3,s4,s5]
     ·linarith only[t0,t2,t4,t16,t24.1,pos,nt,s2,s4,s5]
  ·linarith only[t1,t2,t4,t7,t8,t9,t13,t24.2,t25,height,pos,nt,s2]
  ·linarith only[t1,t2,t4,t9,t13,t24.1,t25,height,pos,nt,s2]
 ·have t1:=base.t1
  have t11:=base.t11
  have t13:=cur.t13
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t24:=cur.t24
  have t26:=cur.t26
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  suffices ans:0<=(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w by
   simp only[EdgeRate70.value,e80n1207,zero_mul,add_zero,zero_add,one_mul]
   linarith only[ans]
  by_contra! fail
  have nt:(4)*k+(29)*r+(-33)*e+(-24)*g+(-17)*v+(16)*D+(12)*c+(1)*fund+(4)*w<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t1,t2,t4,t7,t8,t11,t16,t24.1,t26,height,pos,nt,s2]
  ·linarith only[t1,t2,t4,t7,t8,t9,t13,t24.1,t26,height,pos,nt,s2]
  ·linarith only[t1,t2,t4,t7,t8,t9,t11,t13,t24.1,height,pos,nt,s2]
  ·linarith only[t1,t2,t4,t8,t11,t16,t24.1,t26,height,pos,hf,nt,s2]
theorem e80n1240pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 0):
 6*db+5*dp<=(1)*(x 10/2)+(4)*(uDegree x)+(-5)*(yDegree x)+(-3)*(qDegree x)+(7)*(x 4+x 5)+(-2)*(x 6)+(2)*(-4)+(2)*((x 18-x 19)/2+yDegree x/4)+(1)*((6*(x 18-x 19)+yDegree x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n1240 0 (e80n1240good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1240] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n1241pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 0):
 16*db+13*dp<=(3)*(x 10/2)+(10)*(uDegree x)+(-8)*(qDegree x)+(12)*(x 4+x 5)+(-17)*(x 6)+(6)*(-4)+(3)*((x 18-x 19)/2+yDegree x/4)+(1)*((6*(x 18-x 19)+yDegree x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n1241 0 (e80n1241good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1241] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n1399pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 0):
 6*db+5*dp<=(1)*(x 10/2)+(4)*(uDegree x)+(-5)*(yDegree x)+(-3)*(qDegree x)+(7)*(x 4+x 5)+(-3)*(x 6)+(2)*(-4)+(2)*((x 18-x 19)/2+yDegree x/4)+(1)*((6*(x 18-x 19)+yDegree x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have eq:=ac.hh
 have hh:h=4:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n1399 0 (e80n1399good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1399] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n1444pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 1):
 28*db+28*dp<=(28)*(uDegree x)+(-28)*(yDegree x)+(-18)*(qDegree x)+(-23)*(x 6)+(12)*(-8)+(56)*((17408+yDegree x)/3)+(9)*((x 18-x 19)/2+yDegree x/4)+(3)*((6*(x 18-x 19)+yDegree x)/8)+(1)*fund:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\y<=18560/\3*m<=17408+1*y) at row
 have eq:=ac.hh
 have hh:h=8:=by clear*-row eq;omega
 have yd:=ac.yd
 have ci:=Int.cast_le (R:=ℚ).mpr (show 3*m<=17408+y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((17408+yDegree x)/3):=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n1444 1 (e80n1444good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1444] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
theorem e80n1486pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 2):
 56*db+56*dp<=(56)*(uDegree x)+(-56)*(yDegree x)+(-33)*(qDegree x)+(24)*(x 4+x 5)+(-69)*(x 6)+(22)*(-8)+(17)*((x 18-x 19)/2+yDegree x/4)+(4)*((6*(x 18-x 19)+yDegree x)/8)+(1)*fund:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\18624<=y) at row
 have eq:=ac.hh
 have hh:h=8:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n1486 1 (e80n1486good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1486] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n703pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 5):
 112*db+112*dp<=(112)*(uDegree x)+(-112)*(yDegree x)+(-69)*(qDegree x)+(-136)*(x 6)+(46)*(-16)+(224)*((262144+33*yDegree x)/128)+(35)*((x 18-x 19)/2+yDegree x/4)+(9)*((6*(x 18-x 19)+yDegree x)/8)+(1)*fund:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 have yd:=ac.yd
 have cb:=ac.cap64b79 (by omega) (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 128*m<=262144+33*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((262144+33*yDegree x)/128):=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n703 1 (e80n703good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n703] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
theorem e80n827pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 7)(hl:yDegree x<17280):
 37*db+33*dp<=(4)*(x 10/2)+(29)*(uDegree x)+(-32)*(yDegree x)+(-24)*(qDegree x)+(14)*(x 4+x 5)+(-40)*(x 6)+(16)*(-16)+(19)*((17054+yDegree x)/5)+(12)*((x 18-x 19)/2+yDegree x/4)+(1)*fund+(4)*(qDegree x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\14336<=y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 have yd:=ac.yd
 have yL:y<17280:=by exact_mod_cast (show (y:ℚ)<17280 by rwa[yd])
 have cb:=ac.extra76wide (by omega) (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 5*m<=17054+y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((17054+yDegree x)/5):=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueWide6 e80n827 1 (e80n827good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n827] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
theorem e80n311pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 9):
 115*db+107*dp<=(8)*(x 10/2)+(99)*(uDegree x)+(-107)*(yDegree x)+(-72)*(qDegree x)+(56)*(x 4+x 5)+(-137)*(x 6)+(48)*(-32)+(36)*((x 18-x 19)/2+yDegree x/4)+(2)*((6*(x 18-x 19)+yDegree x)/8)+(2)*fund+(8)*(qDegree x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=128/\8448<=y) at row
 have eq:=ac.hh
 have hh:h=32:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueWide6 e80n311 2 (e80n311good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n311] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-32 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n138pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 10):
 14*db+12*dp<=(2)*(x 10/2)+(10)*(uDegree x)+(-7)*(qDegree x)+(2)*(x 4+x 5)+(-19)*(x 6)+(5)*(-64)+(3)*((x 18-x 19)/2+yDegree x/4)+(1)*((6*(x 18-x 19)+yDegree x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) at row
 have eq:=ac.hh
 have hh:h=64:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n138 0 (e80n138good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n138] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-64 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
theorem e80n1053pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 12):
 120*db+114*dp<=(6)*(x 10/2)+(108)*(uDegree x)+(-113)*(yDegree x)+(-75)*(qDegree x)+(148)*(x 4+x 5)+(-134)*(x 6)+(50)*(-128)+(147)*((yDegree x-1016)/8)+(38)*((x 18-x 19)/2+yDegree x/4)+(2)*((6*(x 18-x 19)+yDegree x)/8)+(2)*fund+(6)*(qDegree x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=512/\1024<=y/\y<=3072/\8*m<=y-1016) at row
 have eq:=ac.hh
 have hh:h=128:=by clear*-row eq;omega
 have yd:=ac.yd
 have ci:=Int.cast_le (R:=ℚ).mpr (show 8*m<=y-1016 by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((yDegree x-1016)/8):=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueWide6 e80n1053 2 (e80n1053good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1053] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-128 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
theorem e80n1156pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 14):
 117*db+107*dp<=(10)*(x 10/2)+(97)*(uDegree x)+(-107)*(yDegree x)+(-75)*(qDegree x)+(-57)*(x 6)+(50)*(-256)+(188)*1+(38)*((x 18-x 19)/2+yDegree x/4)+(3)*fund+(10)*(qDegree x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y) at row
 have eq:=ac.hh
 have hh:h=256:=by clear*-row eq;omega
 have yd:=ac.yd
 have ci:=Int.cast_le (R:=ℚ).mpr (show m<=1 by omega)
 push_cast at ci
 have hm:(m:ℚ)<=1:=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueWide6 e80n1156 3 (e80n1156good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1156] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
theorem e80n1207pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 15):
 37*db+33*dp<=(4)*(x 10/2)+(29)*(uDegree x)+(-33)*(yDegree x)+(-24)*(qDegree x)+(-17)*(x 6)+(16)*(-256)+(12)*((x 18-x 19)/2+yDegree x/4)+(1)*fund+(4)*(qDegree x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (1024<=H/\4096<=y) at row
 have eq:=ac.hh
 have hh:256<=h:=by clear*-row eq;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueWide6 e80n1207 1 (e80n1207good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1207] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund]
def e80n658:EdgeRate70:=⟨0,78,-76,-48,0,-95,32,150,24,6⟩
theorem e80n658good{h:ℤ}(height:h=16):e80n658.GoodG9 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs hi fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t20:=cur.t20
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(24)*c+(6)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n658,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(24)*c+(6)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s2|s2
  ·linarith only[t4,t5,t12.2,s2]
  ·rcases t15 with s3|s3
   ·rcases t22 with s4|s4|s4
    ·rcases t16 with s5|s5
     ·linarith only[t5,t9,t10,t12.1,t13.2,pos,nt,s2,s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[t4,t12.2,s5.1,s6]
      ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s4,s5.1,s6]
    ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13.2,height,pos,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·linarith only[t0,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
   ·rcases t22 with s4|s4|s4
    ·rcases t16 with s5|s5
     ·linarith only[t5,t9,t10,t12.1,t13.2,pos,nt,s2,s4,s5]
     ·rcases le_or_gt (((r-e)/2)) (0) with s6|s6
      ·linarith only[t4,t12.2,s5.1,s6]
      ·linarith only[t0,t2,t9,t10,t12.1,t13.2,pos,nt,s4,s5.1,s6]
    ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13.2,height,hf,nt,s3,s4]
    ·rcases t20 with s5|s5|s5|s5
     ·linarith only[t0,t2,t4,t9,t10,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
     ·linarith only[height,s4,s5]
     ·linarith only[t0,t2,t4,t9,t10,t11,t12.1,t13.2,t14,height,fee,nt,s2,s5]
     ·linarith only[t0,t2,t4,t9,t11,t12.1,t13.2,t14,height,fee,nt,s2,s4,s5]
 ·have t10:=base.t10
  have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t7:=base.t7
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n658,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund<=-1:=by clear*-fail;omega
  linarith only[t2,t7,t9,t10,t11,t13,t14,t24,height,pos,hf,nt]
 ·have t10:=base.t10
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t30:=cur.t30
  have t4:=base.t4
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n658,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (42) with s2|s2
  ·rcases le_or_gt (r-e) (22) with s3|s3
   ·rcases t30 with s4|s4|s4|s4
    ·linarith only[t16,height,s2,s4]
    ·rcases t15 with s5|s5
     ·linarith only[t16,height,s2,s5]
     ·rcases t27 with s6|s6
      ·linarith only[t5,t10,t14,t16,pos,nt,s4,s5,s6]
      ·linarith only[t2,t7,t10,t14,t16,pos,hf,nt,s4,s5,s6]
    ·linarith only[t2,t7,t8,t9,t10,t13,t24.2,t25,height,pos,hi0,nt,s3,s4]
    ·linarith only[t2,t9,t10,t13,t25,height,pos,hi0,nt,s3,s4]
   ·linarith only[t2,t9,t10,t14,t16,t25,height,pos,hi0,nt,s3]
  ·rcases t26 with s3|s3
   ·rcases le_or_gt (w-g) (-65) with s4|s4
    ·rcases le_or_gt (((r-e)/2)) (-1) with s5|s5
     ·linarith only[t4,t5,t12.2,s5]
     ·rcases t17 with s6|s6|s6
      ·linarith only[t5,t10,t12.1,t14,t16,pos,nt,s3,s5,s6]
      ·linarith only[t5,t10,t12.1,t14,height,pos,nt,s2,s3,s5,s6]
      ·linarith only[t2,t5,t10,t13,t14,t25,height,pos,hi0,nt,s6]
    ·linarith only[t5,t7,t10,t13,t14,t24.2,height,pos,hi0,nt,s2,s3,s4]
   ·linarith only[t2,t10,t14,t16,t25,height,pos,hi0,nt,s2,s3]
 ·have t1:=base.t1
  have t10:=base.t10
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t4:=base.t4
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hi0:=hi (by have:=cur.t13;omega)
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund by
   simp only[EdgeRate70.value,e80n658,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(78)*r+(-76)*e+(-48)*g+(-95)*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*fund<=-1:=by clear*-fail;omega
  rcases le_or_gt (c) (10) with s2|s2
  ·rcases le_or_gt (r) (42) with s3|s3
   ·linarith only[t1,t2,t8,t13,t24.1,t25,height,s3]
   ·rcases t18 with s4|s4|s4|s4
    ·linarith only[t16,height,s2,s4]
    ·linarith only[t3,t8,t9,t10,t24.1,t25,t26,pos,hi0,nt,s3,s4]
    ·rcases le_or_gt (r-w) (-40) with s5|s5
     ·linarith only[t1,t2,t7,t8,t13,t24.1,height,s4,s5]
     ·rcases le_or_gt (r-e) (43) with s6|s6
      ·linarith only[t4,t8,t13,t24.1,height,s5,s6]
      ·rcases t15 with s7|s7
       ·linarith only[t16,height,s2,s7]
       ·rcases le_or_gt (2*k-w) (-3) with s8|s8
        ·linarith only[t1,t7,t10,t11,t16,height,pos,hi0,nt,s6,s7,s8]
        ·rcases le_or_gt (i) (0) with s9|s9
         ·rcases le_or_gt (k-r+w) (77) with s10|s10
          ·linarith only[t7,t8,t9,t10,t11,t13,t14,t24.1,height,pos,hi0,nt,s9,s10]
          ·rcases le_or_gt (((r-e)/2)) (22) with s11|s11
           ·rcases le_or_gt (r-w) (-39) with s12|s12
            ·linarith only[t1,t7,t8,t13,t24.1,height,s4,s9,s12]
            ·rcases t27 with s13|s13
             ·linarith only[t8,t9,t10,t11,t12.2,t13,t24.1,height,pos,nt,s11,s12,s13]
             ·linarith only[t7,t9,t10,t11,t12.2,t13,t24.1,height,pos,nt,s4,s9,s11,s12,s13.1]
           ·linarith only[t3,t10,t11,t12.1,t14,t16,height,pos,nt,s7,s11]
         ·linarith only[t2,t10,t11,t16,height,pos,hi0,nt,s6,s7,s9]
    ·linarith only[t3,t8,t9,t10,t11,t16,t24.1,t25,t26,hf,hi0,nt,s3,s4]
  ·linarith only[t1,t3,t8,t10,t11,t13,t24.1,t25,height,pos,hi0,nt,s2]
theorem e80n658pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 4)(hl:8192<yDegree x):
 78*db+78*dp<=(78)*(uDegree x)+(-76)*(yDegree x)+(-48)*(qDegree x)+(-95)*(x 6)+(32)*(-16)+(150)*((262144+33*yDegree x)/128)+(24)*((x 18-x 19)/2+yDegree x/4)+(6)*((6*(x 18-x 19)+yDegree x)/8)+(1)*fund:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) at row
 have eq:=ac.hh
 have hh:h=16:=by clear*-row eq;omega
 have yd:=ac.yd
 have yL:8192<y:=by exact_mod_cast (show (8192:ℚ)<(y:ℚ) by rwa[yd])
 have cb:=ac.cap64b79 (by omega) (by omega) (by omega)
 have ci:=Int.cast_le (R:=ℚ).mpr (show 128*m<=262144+33*y by omega)
 push_cast at ci
 have hm:(m:ℚ)<=((262144+33*yDegree x)/128):=by linarith only[ci,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
  ac.dueG9 e80n658 1 (e80n658good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n658] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at ct dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,ct,dh,bcap,refund,hm]
def e80n1205:EdgeRate70:=⟨0,471,-471,-283,0,-507,189,940,141,0⟩
theorem e80n1205good{h:ℤ}(height:h=256):e80n1205.GoodWide6 10 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hs fund pos hf hz
 rcases hs with ⟨base,cur|cur|cur|cur⟩
 ·have t0:=base.t0
  have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t2:=base.t2
  have t21:=cur.t21
  have t22:=cur.t22
  have t4:=base.t4
  have t5:=base.t5
  have t6:=base.t6
  have t7:=base.t7
  have t9:=base.t9
  have fee:=hz (by have:=cur.t13;omega)
  have hg:¬0<g:=by have:=cur.t13;omega
  suffices ans:0<=(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(141)*c+(10)*fund by
   simp only[EdgeRate70.value,e80n1205,zero_mul,add_zero,zero_add,one_mul,if_neg hg]
   linarith only[ans]
  by_contra! fail
  have nt:(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(141)*c+(10)*fund<=-1:=by clear*-fail;omega
  rcases t15 with s2|s2
  ·rcases t22 with s3|s3|s3
   ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
    ·linarith only[t4,t5,t12.2,s4]
    ·rcases t16 with s5|s5
     ·linarith only[t9,t12.1,t13.2,pos,nt,s3,s4,s5]
     ·rcases t21 with s6|s6|s6
      ·linarith only[t2,t4,t6,t7,t9,t13.2,height,pos,nt,s2,s3,s6]
      ·linarith only[t2,t4,t9,t13.2,t14,height,fee,nt,s3,s5.1,s5.2,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s5.1,s7]
       ·linarith only[t0,t2,t9,t12.1,t13.2,pos,nt,s3,s7]
   ·linarith only[t2,t4,t6,t7,t9,t11,t13.2,height,pos,nt,s2,s3]
   ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3]
  ·rcases t22 with s3|s3|s3
   ·rcases le_or_gt (((r-e)/2)) (-1) with s4|s4
    ·linarith only[t4,t5,t12.2,s4]
    ·rcases t16 with s5|s5
     ·linarith only[t9,t12.1,t13.2,pos,nt,s3,s4,s5]
     ·rcases t21 with s6|s6|s6
      ·linarith only[t2,t4,t7,t9,t13.2,height,pos,hf,nt,s2,s3,s6]
      ·linarith only[t2,t4,t9,t13.2,t14,height,fee,nt,s3,s5.1,s5.2,s6]
      ·rcases le_or_gt (((r-e)/2)) (0) with s7|s7
       ·linarith only[t4,t12.2,s5.1,s7]
       ·linarith only[t0,t2,t9,t12.1,t13.2,pos,nt,s3,s7]
   ·linarith only[t2,t4,t7,t9,t11,t13.2,height,pos,hf,nt,s2,s3]
   ·linarith only[t1,t2,t4,t5,t9,t11,t13.2,t14,height,fee,nt,s3]
 ·have t11:=base.t11
  have t13:=cur.t13
  have t14:=cur.t14
  have t2:=base.t2
  have t24:=cur.t24
  have t7:=base.t7
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund by
   simp only[EdgeRate70.value,e80n1205,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund<=-1:=by clear*-fail;omega
  linarith only[t2,t7,t9,t11,t13,t14,t24,height,pos,hf,nt]
 ·have t1:=base.t1
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t17:=cur.t17
  have t2:=base.t2
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t30:=cur.t30
  have t5:=base.t5
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund by
   simp only[EdgeRate70.value,e80n1205,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund<=-1:=by clear*-fail;omega
  rcases t30 with s2|s2|s2|s2
  ·rcases t17 with s3|s3|s3
   ·rcases t26 with s4|s4
    ·rcases t27 with s5|s5
     ·linarith only[t5,t14,t16,pos,nt,s3,s4,s5]
     ·linarith only[t2,t7,t14,t16,pos,hf,nt,s3,s4,s5]
    ·linarith only[t2,t3,t14,t16,t25,height,pos,nt,s3,s4]
   ·linarith only[height,s2,s3]
   ·linarith only[t2,t3,t5,t14,t25,height,pos,nt,s2,s3]
  ·rcases t15 with s3|s3
   ·rcases t17 with s4|s4|s4
    ·rcases t26 with s5|s5
     ·rcases t27 with s6|s6
      ·linarith only[t5,t14,t16,pos,nt,s4,s5,s6]
      ·linarith only[t2,t7,t14,t16,pos,hf,nt,s4,s5,s6]
     ·linarith only[t2,t3,t14,t16,t25,height,pos,nt,s4,s5]
    ·linarith only[height,s3,s4]
    ·linarith only[t2,t3,t5,t14,t25,height,pos,nt,s3,s4]
   ·linarith only[t2,t5,t7,t14,t16,height,pos,hf,nt,s2,s3]
  ·linarith only[t1,t2,t3,t7,t8,t9,t13,t24.2,t25,height,pos,nt,s2]
  ·linarith only[t2,t3,t9,t13,t14,t25,height,pos,nt,s2]
 ·have t1:=base.t1
  have t11:=base.t11
  have t12:=base.t12
  have t13:=cur.t13
  have t14:=cur.t14
  have t15:=cur.t15
  have t16:=cur.t16
  have t18:=cur.t18
  have t2:=base.t2
  have t23:=cur.t23
  have t24:=cur.t24
  have t25:=cur.t25
  have t26:=cur.t26
  have t27:=cur.t27
  have t3:=base.t3
  have t7:=base.t7
  have t8:=base.t8
  have t9:=base.t9
  have hg:0<g:=by have:=cur.t13;omega
  suffices ans:0<=(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund by
   simp only[EdgeRate70.value,e80n1205,zero_mul,add_zero,zero_add,one_mul,if_pos hg]
   linarith only[ans]
  by_contra! fail
  have nt:(471)*r+(-471)*e+(-283)*g+(-507)*v+(189)*D+(940)*e+(141)*c+(10)*fund<=-1:=by clear*-fail;omega
  rcases t18 with s2|s2|s2|s2
  ·linarith only[t2,t3,t8,t11,t16,t24.1,t25,t26,height,pos,nt,s2]
  ·linarith only[t2,t3,t8,t9,t13,t24.1,t25,t26,height,pos,nt,s2]
  ·rcases le_or_gt (r-g) (-308) with s3|s3
   ·linarith only[t1,t2,t7,t8,t13,t24.1,height,s2,s3]
   ·rcases t23 with s4|s4|s4|s4
    ·linarith only[t2,t3,t7,t8,t11,t16,t24.1,height,pos,nt,s2,s3,s4]
    ·linarith only[t2,t8,t9,t13,t14,t24.1,t25,height,pos,nt,s3,s4]
    ·linarith only[t1,t2,t3,t7,t8,t9,t11,t13,t24.1,height,pos,nt,s4]
    ·rcases t15 with s5|s5
     ·linarith only[t2,t3,t7,t8,t11,t16,t24.1,height,pos,nt,s2,s3,s5]
     ·rcases le_or_gt (((r-e)/2)) (358) with s6|s6
      ·rcases t27 with s7|s7
       ·linarith only[t9,t11,t12.2,t13,height,pos,nt,s3,s6,s7]
       ·rcases le_or_gt (i) (0) with s8|s8
        ·linarith only[t1,t7,t9,t11,t12.2,t13,t24.1,height,pos,nt,s2,s6,s7.1,s8]
        ·linarith only[t2,t9,t11,t12.2,t13,height,pos,nt,s3,s6,s8]
      ·linarith only[t3,t11,t12.1,t14,t16,height,pos,nt,s5,s6]
  ·linarith only[t1,t2,t3,t8,t9,t11,t16,t24.1,t26,height,hf,nt,s2]
theorem e80n1205pay{x:ℕ→ℚ}{db dp fund:ℚ}(f:EdgeExtra80 x db dp fund 15)
 (lo:6144<=yDegree x)(hi:yDegree x<8192):
 471*db+471*dp<=471*uDegree x+(-471)*yDegree x+(-283)*qDegree x+(-507)*(x 6)+189*(-256)+940*196+141*2048+10*fund:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change 1024<=H/\4096<=y at row
 rw[<-ac.yd] at lo hi
 obtain⟨hh,mm,rate⟩:=(ac.tall6 row.1 row.2).2 (by exact_mod_cast lo) (by exact_mod_cast hi)
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,cz,dn,bcap,refund,pay⟩:=
  rate e80n1205 10 (e80n1205good hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,e80n1205] at pay
 have ct:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 have hm:=Int.cast_le (R:=ℚ).mpr mm
 have hc:=Int.cast_le (R:=ℚ).mpr cz
 push_cast at ct dh hm hc
 linarith only[iv,ir,ie,ig,ct,dh,refund,hm,hc]
end ProximityPrize.SubmissionBinaryLower.T60
