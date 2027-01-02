import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def ccF:sS:=⟨1,4,-5,-3,7,-2,2,0,2,1⟩
lemma ioo{h:ℤ}(height:h=4):ccF.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D u A t y z B
 rcases u with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccF,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! m
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-m;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases t20 with n|n|n|n
   ·rcases t21 with f|f|f
    ·rcases t15 with l|l
     ·linarith only[t0,t4,t6,t7,t9,t10,sM.2,height,j,n,f,l]
     ·linarith only[t0,t2,t4,t7,t9,t10,sM.2,height,j,n,f,l]
    ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,j,o,n,f]
    ·rcases t16 with l|l
     ·linarith only[t0,t4,t7,t9,t10,Ma.1,sM.2,j,o,n,f.1,l]
     ·linarith only[t0,t2,t4,t7,t9,t10,sM.2,j,n,f.1,l.1]
   ·rcases t15 with f|f
    ·linarith only[t0,t4,t6,t7,t9,t10,Kz,sM.2,height,j,n,f]
    ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,j,n,f]
   ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,j,o,n]
   ·linarith only[t0,t2,t4,t6,t9,Kz,Ma.1,sM.2,height,j,o,n]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t4:=b.t4
  have t6:=b.t6
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccF,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! m
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-m;omega
  linarith only[t0,t2,t4,t6,t9,t10,Kz,sM,t24,height,j]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccF,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! m
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-m;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases t26 with n|n
   ·rcases t30 with f|f|f|f
    ·rcases t17 with l|l|l
     ·linarith only[t0,t2,t4,t7,t10,Ma.1,t16,t24.1,t25,height,j,o,l]
     ·linarith only[height,f,l]
     ·linarith only[t0,t2,t4,t7,t10,Ma.1,t24.1,t25,height,j,o,f,l]
    ·rcases le_or_gt (w-g) (-16) with l|l
     ·rcases t17 with q|q|q
      ·linarith only[t0,t4,t7,t10,Ma.1,MW,t16,t24.1,t25,height,j,o,q]
      ·rcases t27 with s|s
       ·linarith only[t0,t10,Ma.1,t16,t24.1,height,j,o,f,l,q,s]
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,j,f,q,s]
      ·linarith only[t0,t4,t7,t10,Ma.1,MW,t24.1,t25,height,j,o,f,q]
     ·linarith only[t1,t4,t7,t9,t10,Ma.1,sM,t24.2,height,j,o,f,l]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,sM,t24.2,height,j,n,f]
    ·linarith only[t0,t2,t4,t7,t9,t10,sM,t24.1,height,j,n,f]
   ·rcases t30 with f|f|f|f
    ·linarith only[t0,t4,t7,t10,MW,t16,t24.1,t25,height,j,n,f]
    ·linarith only[t0,t4,t7,t10,MW,t16,t24.1,t25,height,j,n,f]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,sM,t24.2,t25,height,j,f]
    ·rcases le_or_gt (((r-e)/2)) (3) with l|l
     ·linarith only[t2,t4,t7,t9,t10,Ma.2,sM,t24.1,t25,height,j,f,l]
     ·linarith only[t0,t2,t4,t7,t9,t10,Ma.1,t16,t24.1,t25,height,j,l]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccF,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! m
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-2*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-m;omega
  rcases le_or_gt (r) (10) with o|o
  ·linarith only[t1,t2,t8,sM,t24.1,t25,height,o]
  ·rcases le_or_gt (((r-e)/2)) (5) with n|n
   ·rcases t23 with f|f|f|f
    ·linarith only[t0,t4,t7,t8,t10,Kz,t16,t24.1,t26,height,j,f]
    ·linarith only[t0,t4,t7,t8,t10,t16,t24.1,height,j,o,f]
    ·linarith only[t1,t4,t7,t8,t9,t10,Kz,Ma.2,sM,t24.1,height,j,n,f]
    ·rcases t18 with l|l|l|l
     ·linarith only[t0,t4,t7,t8,t10,Kz,t16,t24.1,t26,height,j,l]
     ·linarith only[t0,t4,t7,t8,t10,t16,t24.1,height,j,o,l]
     ·rcases le_or_gt (i) (0) with q|q
      ·linarith only[t1,t4,t7,t8,Ma.2,sM,t24.1,height,n,l,q]
      ·rcases t15 with s|s
       ·linarith only[t1,t4,t7,t8,t10,Kz,t16,t24.1,height,j,l,q,s]
       ·linarith only[t2,t4,t7,t10,Kz,t16,height,j,o,f,q,s]
     ·linarith only[t0,t4,t8,t9,t10,Kz,t16,t24.1,t25,t26,j,o,l]
   ·linarith only[t0,t4,t7,t8,t10,Kz,Ma.1,t16,t24.1,height,j,n]
def ccG:sS:=⟨3,10,0,-8,12,-17,6,0,3,1⟩
lemma iop{h:ℤ}(height:h=4):ccG.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D E C B G H I
 rcases E with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t22:=d.t22
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  suffices y:0<=(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x by
   simp only[sS.value,ccG,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have f:(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-q;omega
  rcases t22 with p|p|p
  ·rcases t16 with o|o
   ·linarith only[t0,t5,t6,t9,t10,sM.2,f,p,o]
   ·linarith only[t0,t2,t6,t9,t10,sM.2,f,p,o.1]
  ·rcases t15 with o|o
   ·linarith only[t2,t6,t7,t9,t10,Kz,sM.2,height,f,p,o]
   ·linarith only[t0,t2,t7,t9,t10,Kz,sM.2,height,f,p,o]
  ·rcases le_or_gt (k-w) (11) with o|o
   ·rcases t20 with j|j|j|j
    ·rcases t16 with l|l
     ·linarith only[t0,t5,t9,t10,sM.2,MW,height,f,p,j,l]
     ·linarith only[t0,t2,t9,t10,sM.2,height,f,p,j,l.1,l.2]
    ·linarith only[height,p,j]
    ·linarith only[t0,t2,t9,t10,Kz,sM.2,MW,height,f,o,j]
    ·rcases t16 with l|l
     ·linarith only[t0,t5,t9,Kz,sM.2,MW,height,f,p,j,l]
     ·linarith only[t0,t2,t9,Kz,sM.2,height,f,p,j,l.1,l.2]
   ·rcases t16 with j|j
    ·linarith only[t0,t5,t9,t10,Kz,sM.2,height,f,p,o,j]
    ·linarith only[t0,t2,t9,t10,Kz,sM.2,height,f,p,o,j.1]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t4:=b.t4
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  suffices y:0<=(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x by
   simp only[sS.value,ccG,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have f:(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-q;omega
  rcases t25 with p|p
  ·linarith only[t0,t4,t7,t9,t10,Kz,sM,MW,t24,height,f,p]
  ·linarith only[t0,t2,t6,t9,t10,Kz,sM,height,f,p]
 ·have t0:=b.t0
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have A:=C (by have:=d.sM;omega)
  suffices y:0<=(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x by
   simp only[sS.value,ccG,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have f:(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-q;omega
  rcases le_or_gt (((r-e)/2)) (-1) with p|p
  ·linarith only[t4,t5,Ma.2,p]
  ·rcases le_or_gt (w-g) (-27) with o|o
   ·rcases t26 with j|j
    ·rcases t15 with l|l
     ·rcases t17 with m|m|m
      ·rcases t27 with s|s
       ·linarith only[t0,t5,t7,t10,t16,t24.1,t25,f,m,s]
       ·linarith only[t0,t2,t7,t10,t16,t24.1,f,j,m,s]
      ·linarith only[height,l,m]
      ·linarith only[t0,t4,t7,t10,Ma.1,MW,t24.1,t25,height,f,p,l,m]
     ·rcases t27 with m|m
      ·linarith only[t0,t5,t10,t16,t24.1,t25,height,f,o,l,m]
      ·linarith only[t0,t2,t10,t16,t24.1,height,f,o,j,l,m]
    ·rcases t17 with l|l|l
     ·linarith only[t2,t4,t7,t10,MW,t16,t24.1,t25,height,f,j,l]
     ·linarith only[t0,t2,t10,t16,t24.1,t25,height,f,o,j,l]
     ·linarith only[t0,t2,t7,t10,t24.1,t25,height,f,o,j,l]
   ·rcases le_or_gt (v) (0) with j|j
    ·rcases t30 with l|l|l|l
     ·linarith only[t2,t4,t7,t10,t16,t24.2,t25,height,A,f,o,l]
     ·rcases t15 with m|m
      ·linarith only[t2,t4,t7,t10,t16,t24.2,t25,height,A,f,o,m]
      ·linarith only[t0,t5,t7,t10,t16,t24.1,height,f,j,l,m]
     ·linarith only[t7,t8,t9,t10,sM,t24.2,t25,height,f,j,l]
     ·linarith only[t2,t7,t9,t10,sM,t24.1,t25,height,f,j,l]
    ·rcases t27 with l|l
     ·linarith only[j,l]
     ·rcases le_or_gt (((r-e)/2)) (0) with m|m
      ·linarith only[t4,Ma.2,l,m]
      ·rcases t26 with s|s
       ·rcases t30 with t|t|t|t
        ·linarith only[t2,t7,t10,t16,t24.2,height,f,o,j,s,t]
        ·rcases t15 with u|u
         ·linarith only[t2,t7,t10,t16,t24.2,height,f,o,j,s,u]
         ·linarith only[t0,t4,t7,t10,Ma.1,MW,t16,t24.1,height,f,m,t,u]
        ·linarith only[t0,t4,t7,t8,t9,t10,sM,MW,t24.2,height,f,s,t]
        ·linarith only[t2,t4,t7,t9,t10,sM,MW,t24.1,height,f,s,t]
       ·rcases le_or_gt (((r-e)/2)) (1) with t|t
        ·linarith only[t2,t4,Ma.2,height,j,s,t]
        ·rcases le_or_gt (c) (4) with u|u
         ·rcases t30 with n|n|n|n
          ·linarith only[t16,height,u,n]
          ·linarith only[t0,t4,t7,t10,Ma.1,MW,t16,t24.1,height,f,t,u,n]
          ·linarith only[t4,t7,t8,t9,t10,sM,MW,t24.2,t25,height,f,n]
          ·rcases le_or_gt (((r-e)/2)) (3) with z|z
           ·linarith only[t2,t4,Ma.2,sM,height,j,n,z]
           ·linarith only[t0,t2,t7,t9,t10,Ma.1,MW,t16,t24.1,t25,height,f,z]
         ·rcases t30 with n|n|n|n
          ·linarith only[t2,t7,t10,t16,t24.2,t25,height,f,o,j,n]
          ·rcases t15 with z|z
           ·linarith only[t2,t7,t10,t16,t24.2,t25,height,f,o,j,z]
           ·linarith only[t0,t4,t7,t10,Ma.1,MW,t24.1,height,f,t,u,n,z]
          ·linarith only[t4,t7,t8,t10,sM,MW,t24.2,t25,height,f,u,n]
          ·linarith only[t2,t4,t7,t10,sM,MW,t24.1,t25,height,f,u,n]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t27:=d.t27
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have A:=C (by have:=d.sM;omega)
  suffices y:0<=(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x by
   simp only[sS.value,ccG,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have f:(3)*k+(10)*r+-8*g+(12)*i+-17*v+(6)*D+(3)*c+(1)*x<=-1:=by clear*-q;omega
  rcases le_or_gt (k-r+w) (25) with p|p
  ·rcases le_or_gt (r) (10) with o|o
   ·linarith only[t1,t2,t8,sM,t24.1,t25,height,o]
   ·rcases t18 with j|j|j|j
    ·linarith only[t0,t7,t8,t10,Kz,t16,t24.1,t25,height,f,p,j]
    ·linarith only[t0,t7,t8,t9,t10,sM,t24.1,t25,height,f,o,j]
    ·rcases le_or_gt (r-e) (10) with l|l
     ·rcases t23 with m|m|m|m
      ·linarith only[t2,t4,t7,t8,t10,Kz,t16,t24.1,height,f,j,l,m]
      ·linarith only[t0,t7,t8,t9,t10,sM,t24.1,t25,height,f,o,m]
      ·linarith only[t2,t4,t7,t8,t9,t10,Kz,sM,t24.1,height,f,l,m]
      ·rcases le_or_gt (c) (2) with s|s
       ·rcases le_or_gt (i) (0) with t|t
        ·linarith only[t1,t4,t7,t8,sM,t24.1,height,j,l,t]
        ·rcases le_or_gt (k) (9) with u|u
         ·linarith only[t1,t4,t7,height,A,o,m,u]
         ·linarith only[t2,t8,t9,t10,Kz,t24.1,height,f,o,j,t,u]
       ·linarith only[t2,t4,t7,t8,t10,Kz,sM,t24.1,height,f,j,l,s]
     ·rcases le_or_gt (((r-e)/2)) (5) with m|m
      ·linarith only[Ma.2,l,m]
      ·rcases t23 with s|s|s|s
       ·linarith only[t0,t2,t7,t8,t10,Kz,t16,t24.1,height,f,j,s]
       ·linarith only[t0,t7,t8,t9,t10,Ma.1,MW,t24.1,t25,f,m,s]
       ·linarith only[t0,t2,t7,t8,t9,t10,Kz,sM,t24.1,height,f,s]
       ·rcases t15 with t|t
        ·linarith only[t0,t4,t7,t8,t10,Kz,MW,t16,t24.1,height,f,j,t]
        ·rcases t27 with u|u
         ·linarith only[t0,t7,t10,Kz,Ma.1,MW,t16,height,f,m,s,t,u]
         ·linarith only[t0,t4,t10,Kz,Ma.1,MW,t16,t24.2,height,f,m,s,t,u.2]
    ·linarith only[height,p,j]
  ·linarith only[t0,t1,t7,t8,t10,Kz,t16,t24.1,t25,height,f,p]
def ccH:sS:=⟨1,4,-5,-3,7,-3,2,0,2,1⟩
lemma ioq{h:ℤ}(height:h=4):ccH.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D z y u A B C
 rcases z with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccH,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! n
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-n;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases t20 with m|m|m|m
   ·rcases t21 with l|l|l
    ·rcases t15 with f|f
     ·linarith only[t0,t4,t6,t7,t9,t10,sM.2,height,j,m,l,f]
     ·linarith only[t0,t2,t4,t7,t9,t10,sM.2,height,j,m,l,f]
    ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,j,o,m,l]
    ·rcases t16 with f|f
     ·linarith only[t0,t4,t7,t9,t10,Ma.1,sM.2,j,o,m,l.1,f]
     ·linarith only[t0,t2,t4,t7,t9,t10,sM.2,j,m,l.1,f.1]
   ·rcases t15 with l|l
    ·linarith only[t0,t4,t6,t7,t9,t10,Kz,sM.2,height,j,m,l]
    ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,j,m,l]
   ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,j,o,m]
   ·linarith only[t0,t2,t4,t6,t9,Kz,Ma.1,sM.2,height,j,o,m]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t4:=b.t4
  have t6:=b.t6
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccH,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! n
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-n;omega
  linarith only[t0,t2,t4,t6,t9,t10,Kz,sM,t24,height,j]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t28:=d.t28
  have t29:=d.t29
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have t:=y (by have:=d.sM;omega)
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccH,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! n
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-n;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases t26 with m|m
   ·rcases t30 with l|l|l|l
    ·rcases t17 with f|f|f
     ·linarith only[t0,t2,t4,t7,t10,Ma.1,t16,t24.1,t25,height,j,o,f]
     ·linarith only[height,l,f]
     ·linarith only[t0,t2,t4,t7,t10,Ma.1,t24.1,t25,height,j,o,l,f]
    ·rcases le_or_gt (w-g) (-16) with f|f
     ·rcases t27 with s|s
      ·rcases t15 with q|q
       ·linarith only[t0,t4,t7,t10,Ma.1,t16,t24.1,j,o,m,s,q]
       ·linarith only[t0,t10,Ma.1,t16,t24.1,height,j,o,l,f,s,q]
      ·rcases t15 with q|q
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,j,m,s,q]
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,j,l,s,q]
     ·linarith only[t1,t4,t7,t9,t10,Ma.1,sM,t24.2,height,j,o,l,f]
    ·linarith only[t0,t1,t4,t7,t8,t9,t10,sM,t24.2,height,j,m,l]
    ·linarith only[t0,t2,t4,t7,t9,t10,sM,t24.1,height,j,m,l]
   ·rcases le_or_gt (((r-e)/2)) (1) with l|l
    ·rcases t30 with f|f|f|f
     ·linarith only[t2,t4,t7,t10,Ma.2,t16,t24.1,t25,height,j,m,l,f]
     ·linarith only[t2,t4,t7,t10,Ma.2,t16,t24.1,t25,height,j,m,l,f]
     ·linarith only[t1,t4,t7,t8,t9,t10,Ma.2,sM,t24.2,t25,height,j,l,f]
     ·linarith only[t4,Ma.2,sM,height,t,l,f]
    ·rcases t30 with f|f|f|f
     ·linarith only[t0,t4,t7,t10,Ma.1,MW,t16,t24.1,t25,j,l,f]
     ·linarith only[t0,t4,t7,t10,Ma.1,MW,t16,t24.1,t25,height,j,l,f]
     ·linarith only[t0,t1,t4,t7,t8,t9,t10,sM,t24.2,t25,height,j,f]
     ·rcases le_or_gt (((r-e)/2)) (3) with s|s
      ·linarith only[t2,t4,t7,t9,t10,Ma.2,sM,t24.1,t25,height,j,f,s]
      ·rcases t29 with q|q
       ·linarith only[t0,t2,t4,t7,t10,t16,t24.1,t28,height,j,f,q]
       ·linarith only[t0,t2,t4,t7,t10,Ma.1,t16,t24.1,height,j,f,s,q]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices p:0<=(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x by
   simp only[sS.value,ccH,zero_mul,add_zero,zero_add,one_mul]
   linarith only[p]
  by_contra! n
  have j:(1)*k+(4)*r+-5*e+-3*g+(7)*i+-3*v+(2)*D+(2)*c+(1)*x<=-1:=by clear*-n;omega
  rcases le_or_gt (r) (10) with o|o
  ·linarith only[t1,t2,t8,sM,t24.1,t25,height,o]
  ·rcases le_or_gt (((r-e)/2)) (5) with m|m
   ·rcases t23 with l|l|l|l
    ·linarith only[t0,t4,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,j,l]
    ·linarith only[t0,t4,t7,t8,t9,t10,t16,t24.1,t25,height,j,o,l]
    ·linarith only[t1,t4,t7,t8,t9,t10,Kz,Ma.2,sM,t24.1,height,j,m,l]
    ·rcases t18 with f|f|f|f
     ·linarith only[t0,t4,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,j,f]
     ·linarith only[t0,t4,t7,t8,t9,t10,t16,t24.1,t25,height,j,o,f]
     ·rcases le_or_gt (i) (0) with s|s
      ·linarith only[t1,t4,t7,t8,Ma.2,sM,t24.1,height,m,f,s]
      ·rcases t15 with q|q
       ·linarith only[t1,t4,t7,t8,t10,Kz,t16,t24.1,height,j,f,s,q]
       ·linarith only[t2,t4,t7,t10,Kz,t16,height,j,o,l,s,q]
     ·linarith only[t0,t4,t8,t9,t10,Kz,t16,t24.1,t25,t26,j,o,f]
   ·linarith only[t0,t2,t4,t7,t8,t10,Kz,Ma.1,t16,t24.1,height,j,m]
def ccI:sS:=⟨0,28,-28,-18,0,-23,12,56,9,3⟩
lemma ior{h:ℤ}(height:h=8):ccI.aZE 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D K J q f I L
 rcases K with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have y:=L (by have:=d.sM;omega)
  have A:¬0<g:=by have:=d.sM;omega
  suffices u:0<=(28)*r+-28*e+-18*g+-23*v+(12)*D+(9)*c+(3)*x+(1)*q by
   simp only[sS.value,ccI,zero_mul,add_zero,zero_add,one_mul,if_neg A]
   linarith only[u]
  by_contra! s
  have m:(28)*r+-28*e+-18*g+-23*v+(12)*D+(9)*c+(3)*x+(1)*q<=-1:=by clear*-s;omega
  rcases le_or_gt (((r-e)/2)) (-1) with t|t
  ·linarith only[t4,t5,Ma.2,t]
  ·rcases t15 with o|o
   ·rcases t21 with l|l|l
    ·linarith only[t1,t2,t4,t6,t9,t10,Kz,sM.2,height,f,m,o,l]
    ·rcases t20 with j|j|j|j
     ·linarith only[t1,t2,t4,t9,t10,Ma.1,sM.2,MW,height,y,m,t,l,j]
     ·linarith only[height,l,j]
     ·linarith only[t1,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,y,m,t,j]
     ·linarith only[t1,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,y,m,t,l,j]
    ·rcases t22 with j|j|j
     ·rcases t16 with p|p
      ·linarith only[t9,t10,Ma.1,sM.2,f,m,t,j,p]
      ·linarith only[t2,t4,t7,t9,t10,sM.2,f,m,o,l.2,j,p.1]
     ·linarith only[height,l.1,j]
     ·linarith only[height,l.2,j]
   ·rcases t21 with l|l|l
    ·linarith only[t2,t4,t7,t9,t10,Kz,sM.2,height,f,I,m,o,l]
    ·rcases t20 with j|j|j|j
     ·linarith only[t1,t2,t4,t9,t10,Ma.1,sM.2,MW,height,y,m,t,l,j]
     ·linarith only[height,l,j]
     ·linarith only[t1,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,y,m,t,j]
     ·linarith only[t1,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,y,m,t,l,j]
    ·rcases t22 with j|j|j
     ·rcases t16 with p|p
      ·linarith only[t9,t10,Ma.1,sM.2,f,m,t,j,p]
      ·linarith only[t0,t2,t4,t9,t10,sM.2,f,m,j,p.1]
     ·linarith only[height,l.1,j]
     ·linarith only[height,l.2,j]
 ·have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t24:=d.t24
  have t3:=b.t3
  have t9:=b.t9
  have A:0<g:=by have:=d.sM;omega
  suffices u:0<=(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q by
   simp only[sS.value,ccI,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[u]
  by_contra! s
  have m:(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q<=-1:=by clear*-s;omega
  linarith only[t3,t9,t10,Kz,sM,MW,t24,height,f,m]
 ·have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t3:=b.t3
  have t30:=d.t30
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have n:=J (by have:=d.sM;omega)
  have A:0<g:=by have:=d.sM;omega
  suffices u:0<=(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q by
   simp only[sS.value,ccI,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[u]
  by_contra! s
  have m:(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q<=-1:=by clear*-s;omega
  rcases le_or_gt (c) (21) with t|t
  ·rcases le_or_gt (r-e) (11) with o|o
   ·rcases le_or_gt (((r-e)/2)) (5) with l|l
    ·rcases t30 with j|j|j|j
     ·linarith only[t16,height,t,j]
     ·rcases t15 with p|p
      ·linarith only[t16,height,t,p]
      ·linarith only[t3,t5,t10,MW,t16,f,m,j,p]
     ·linarith only[t2,t7,t8,t9,t10,sM,t24.2,t25,height,f,n,m,o,j]
     ·linarith only[t2,t9,t10,sM,t25,height,f,n,m,o,j]
    ·linarith only[Ma.1,o,l]
   ·linarith only[t3,t9,t10,MW,t16,t25,height,f,n,m,o]
  ·rcases t15 with o|o
   ·rcases t17 with l|l|l
    ·rcases t26 with j|j
     ·linarith only[t5,t10,MW,t16,t25,f,n,m,l,j]
     ·linarith only[t2,t10,MW,t16,t25,height,f,n,m,l,j]
    ·linarith only[height,o,l]
    ·linarith only[t2,t5,t10,MW,t25,height,f,n,m,o,l]
   ·linarith only[t2,t5,t10,MW,t25,height,f,n,m,t,o]
 ·have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have n:=J (by have:=d.sM;omega)
  have A:0<g:=by have:=d.sM;omega
  suffices u:0<=(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q by
   simp only[sS.value,ccI,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[u]
  by_contra! s
  have m:(28)*r+-28*e+-18*g+-23*v+(12)*D+(56)*e+(9)*c+(3)*x+(1)*q<=-1:=by clear*-s;omega
  rcases le_or_gt (c) (8) with t|t
  ·rcases t18 with o|o|o|o
   ·linarith only[t16,height,t,o]
   ·linarith only[t1,t3,t8,t9,t10,sM,t24.1,t25,height,f,n,m,o]
   ·rcases le_or_gt (w-g) (9) with l|l
    ·rcases t23 with j|j|j|j
     ·linarith only[t16,height,t,j]
     ·linarith only[t3,t7,t8,t9,t10,sM,MW,t24.1,height,f,n,m,o,j]
     ·linarith only[t3,t7,t8,t9,t10,Kz,sM,MW,t24.1,height,f,n,m,j]
     ·rcases t27 with p|p
      ·rcases t15 with z|z
       ·linarith only[t16,height,t,z]
       ·rcases le_or_gt (((r-e)/2)) (11) with G|G
        ·linarith only[t8,t9,t10,Kz,Ma.2,sM,t24.1,height,f,m,l,p,G]
        ·linarith only[t3,t10,Kz,Ma.1,MW,t16,height,f,m,z,G]
      ·linarith only[t3,t9,t10,Kz,sM,MW,t24.1,height,f,m,l,p.1]
    ·rcases le_or_gt (((r-e)/2)) (11) with j|j
     ·rcases le_or_gt (e) (0) with p|p
      ·linarith only[t1,t7,Ma.2,sM,height,n,o,l,j,p]
      ·rcases le_or_gt (k) (19) with z|z
       ·linarith only[t1,t4,t7,sM,height,n,l,z]
       ·rcases le_or_gt (i) (0) with G|G
        ·linarith only[t1,t7,t9,t10,Kz,sM,height,f,m,o,l,p,G]
        ·rcases le_or_gt (r-w) (-20) with H|H
         ·rcases le_or_gt (a) (1) with B|B
          ·rcases le_or_gt (((r-e)/2)) (10) with C|C
           ·linarith only[t4,t8,Ma.2,sM,t24.1,o,l,z,C]
           ·rcases t15 with E|E
            ·linarith only[t7,t10,Kz,t16,f,n,m,o,l,p,z,H,E]
            ·linarith only[Ma.1,t24.2,height,p,H,B,C,E]
          ·linarith only[t2,t7,t9,t10,Kz,sM,t24.1,height,f,n,m,o,p,B]
         ·linarith only[t2,t9,t10,Kz,sM,height,f,m,l,p,G,H]
     ·rcases t15 with p|p
      ·linarith only[t1,t7,t8,t10,Kz,t16,t24.1,height,f,n,m,o,l,p]
      ·linarith only[t3,t10,Kz,Ma.1,MW,t16,height,f,m,j,p]
   ·linarith only[t2,t8,t10,Kz,t16,t24.1,t25,t26,height,f,I,n,m,o]
  ·linarith only[t1,t3,t8,t10,Kz,sM,t24.1,t25,height,f,n,m,t]
def ccJ:sS:=⟨0,56,-56,-33,24,-69,22,0,17,4⟩
lemma ios{h:ℤ}(height:h=8):ccJ.aZE 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D G E p j u H
 rcases G with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have t:=H (by have:=d.sM;omega)
  suffices y:0<=(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p by
   simp only[sS.value,ccJ,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have n:(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p<=-1:=by clear*-q;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases t15 with z|z
   ·rcases t21 with m|m|m
    ·linarith only[t2,t4,t6,t7,t9,t10,Kz,sM.2,height,j,n,z,m]
    ·rcases t20 with f|f|f|f
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,t,n,o,m,f]
     ·linarith only[height,m,f]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,t,n,o,f]
     ·rcases t16 with l|l
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,t,n,o,m,f,l]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,t,n,m,f,l.1,l.2]
    ·rcases t22 with f|f|f
     ·rcases t16 with l|l
      ·linarith only[t0,t9,t10,Ma.1,sM.2,j,n,o,f,l]
      ·rcases le_or_gt (((r-e)/2)) (0) with s|s
       ·linarith only[t4,Ma.2,l.1,s]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,n,f,s]
     ·linarith only[height,m.1,f]
     ·linarith only[height,m.2,f]
   ·rcases t21 with m|m|m
    ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,u,n,z,m]
    ·rcases t20 with f|f|f|f
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,t,n,o,m,f]
     ·linarith only[height,m,f]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,t,n,o,f]
     ·rcases t16 with l|l
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,t,n,o,m,f,l]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,t,n,m,f,l.1,l.2]
    ·rcases t22 with f|f|f
     ·rcases t16 with l|l
      ·linarith only[t0,t9,t10,Ma.1,sM.2,j,n,o,f,l]
      ·rcases le_or_gt (((r-e)/2)) (0) with s|s
       ·linarith only[t4,Ma.2,l.1,s]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,n,f,s]
     ·linarith only[height,m.1,f]
     ·linarith only[height,m.2,f]
 ·have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t4:=b.t4
  have t7:=b.t7
  have t9:=b.t9
  suffices y:0<=(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p by
   simp only[sS.value,ccJ,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have n:(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p<=-1:=by clear*-q;omega
  linarith only[t2,t4,t7,t9,t10,Kz,sM,MW,t24,height,u,n]
 ·have t0:=b.t0
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices y:0<=(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p by
   simp only[sS.value,ccJ,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have n:(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p<=-1:=by clear*-q;omega
  rcases le_or_gt (((r-e)/2)) (-1) with o|o
  ·linarith only[t4,t5,Ma.2,o]
  ·rcases le_or_gt (c) (20) with z|z
   ·rcases t30 with m|m|m|m
    ·linarith only[t16,height,z,m]
    ·rcases t27 with f|f
     ·rcases t15 with l|l
      ·linarith only[t16,height,z,l]
      ·linarith only[t0,t10,Ma.1,t16,j,n,o,m,f,l]
     ·rcases le_or_gt (((r-e)/2)) (0) with l|l
      ·linarith only[t4,Ma.2,f,l]
      ·rcases t15 with s|s
       ·linarith only[t16,height,z,s]
       ·linarith only[t0,t2,t10,Ma.1,t16,j,n,m,l,s]
    ·linarith only[t2,t4,t7,t8,t9,t10,sM,t24.2,t25,height,j,u,n,m]
    ·linarith only[t2,t4,t9,t10,sM,MW,t25,height,j,n,m]
   ·rcases t26 with m|m
    ·rcases t15 with f|f
     ·rcases t17 with l|l|l
      ·rcases t27 with s|s
       ·linarith only[t0,t10,Ma.1,t16,height,j,n,o,m,l,s]
       ·linarith only[t0,t4,t10,MW,t16,height,j,n,m,l,s]
      ·linarith only[height,f,l]
      ·linarith only[t0,t2,t4,t7,t10,Ma.1,t25,height,u,n,o,f,l]
     ·rcases t30 with l|l|l|l
      ·linarith only[height,f,l]
      ·linarith only[t0,t2,t7,t10,Ma.1,u,n,o,z,f,l]
      ·linarith only[t2,t4,t7,t8,t10,sM,t24.2,height,j,u,n,z,m,l]
      ·linarith only[t2,t4,t7,t10,sM,height,j,u,n,z,m,l]
    ·rcases t17 with f|f|f
     ·linarith only[t2,t4,t7,t10,t16,t25,height,j,u,n,m,f]
     ·linarith only[t2,t4,t7,t10,t25,height,j,u,n,z,m,f]
     ·linarith only[t2,t4,t7,t10,sM,t25,height,j,u,n,m,f]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have A:=E (by have:=d.sM;omega)
  suffices y:0<=(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p by
   simp only[sS.value,ccJ,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have n:(56)*r+-56*e+-33*g+(24)*i+-69*v+(22)*D+(17)*c+(4)*x+(1)*p<=-1:=by clear*-q;omega
  rcases t18 with o|o|o|o
  ·linarith only[t4,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,j,u,n,o]
  ·linarith only[t0,t4,t8,t9,t10,sM,t24.1,t25,t26,height,j,n,o]
  ·rcases le_or_gt (e) (0) with z|z
   ·linarith only[t7,t8,t9,t10,Kz,sM,MW,t24.1,height,j,A,n,o,z]
   ·rcases le_or_gt (((r-e)/2)) (10) with m|m
    ·linarith only[t1,t2,t4,t7,t8,Ma.2,sM,t24.1,height,o,m]
    ·rcases t23 with f|f|f|f
     ·linarith only[t2,t4,t7,t8,t10,Kz,t16,t24.1,height,j,u,n,o,f]
     ·linarith only[t2,t4,t7,t8,t9,t10,Ma.1,t24.1,t25,j,u,n,m,f]
     ·linarith only[t2,t4,t7,t8,t9,t10,Kz,sM,t24.1,height,j,u,n,f]
     ·rcases t15 with l|l
      ·linarith only[t2,t4,t7,t8,t10,Kz,t16,t24.1,height,j,u,n,o,l]
      ·rcases t27 with s|s
       ·linarith only[t0,t10,Kz,Ma.1,t16,height,j,n,m,l,s]
       ·rcases le_or_gt (v) (0) with B|B
        ·linarith only[t4,t7,t9,t10,Kz,Ma.1,sM,t24.1,height,j,n,o,m,s.1,B]
        ·rcases le_or_gt (((r-e)/2)) (11) with C|C
         ·linarith only[t2,t4,t7,Ma.2,sM,t24.1,height,o,s.1,B,C]
         ·linarith only[t0,t2,t10,Kz,Ma.1,t16,height,j,n,l,C]
  ·linarith only[t2,t4,t8,t9,t10,Kz,t16,t24.1,t25,t26,height,u,n,o]
def cdB:sS:=⟨0,112,-112,-69,0,-136,46,224,35,9⟩
lemma irZ{h:ℤ}(height:h=16):cdB.aZE 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D H G o j B I
 rcases H with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have u:=I (by have:=d.sM;omega)
  have A:¬0<g:=by have:=d.sM;omega
  suffices y:0<=(112)*r+-112*e+-69*g+-136*v+(46)*D+(35)*c+(9)*x+(1)*o by
   simp only[sS.value,cdB,zero_mul,add_zero,zero_add,one_mul,if_neg A]
   linarith only[y]
  by_contra! p
  have m:(112)*r+-112*e+-69*g+-136*v+(46)*D+(35)*c+(9)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (((r-e)/2)) (-1) with s|s
  ·linarith only[t4,t5,Ma.2,s]
  ·rcases t15 with t|t
   ·rcases t21 with f|f|f
    ·linarith only[t2,t4,t6,t7,t9,t10,Kz,sM.2,height,j,m,t,f]
    ·rcases t20 with l|l|l|l
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,u,m,s,f,l]
     ·linarith only[height,f,l]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,u,m,s,l]
     ·rcases t16 with n|n
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,u,m,s,f,l,n]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,u,m,f,l,n.1,n.2]
    ·rcases t22 with l|l|l
     ·rcases t16 with n|n
      ·linarith only[t9,t10,Ma.1,sM.2,j,m,s,l,n]
      ·rcases le_or_gt (((r-e)/2)) (0) with z|z
       ·linarith only[t4,Ma.2,n.1,z]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,m,l,z]
     ·linarith only[height,f.1,l]
     ·linarith only[height,f.2,l]
   ·rcases t21 with f|f|f
    ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,B,m,t,f]
    ·rcases t20 with l|l|l|l
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,u,m,s,f,l]
     ·linarith only[height,f,l]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,u,m,s,l]
     ·rcases t16 with n|n
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,u,m,s,f,l,n]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,u,m,f,l,n.1,n.2]
    ·rcases t22 with l|l|l
     ·rcases t16 with n|n
      ·linarith only[t9,t10,Ma.1,sM.2,j,m,s,l,n]
      ·rcases le_or_gt (((r-e)/2)) (0) with z|z
       ·linarith only[t4,Ma.2,n.1,z]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,m,l,z]
     ·linarith only[height,f.1,l]
     ·linarith only[height,f.2,l]
 ·have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t7:=b.t7
  have t9:=b.t9
  have A:0<g:=by have:=d.sM;omega
  suffices y:0<=(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o by
   simp only[sS.value,cdB,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[y]
  by_contra! p
  have m:(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o<=-1:=by clear*-p;omega
  linarith only[t2,t7,t9,t10,Kz,sM,MW,t24,height,j,B,m]
 ·have t10:=b.t10
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have q:=G (by have:=d.sM;omega)
  have A:0<g:=by have:=d.sM;omega
  suffices y:0<=(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o by
   simp only[sS.value,cdB,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[y]
  by_contra! p
  have m:(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (c) (42) with s|s
  ·rcases le_or_gt (r-e) (22) with t|t
   ·rcases t30 with f|f|f|f
    ·linarith only[t16,height,s,f]
    ·rcases t15 with l|l
     ·linarith only[t16,height,s,l]
     ·rcases t27 with n|n
      ·linarith only[t5,t10,MW,t16,j,m,f,l,n]
      ·linarith only[t2,t7,t10,MW,t16,j,B,m,f,l,n]
    ·linarith only[t2,t7,t8,t9,t10,sM,t24.2,t25,height,j,q,m,t,f]
    ·linarith only[t2,t9,t10,sM,t25,height,j,q,m,t,f]
   ·linarith only[t2,t9,t10,MW,t16,t25,height,j,q,m,t]
  ·rcases t26 with t|t
   ·rcases t17 with f|f|f
    ·linarith only[t2,t5,t10,MW,t16,t25,height,j,m,t,f]
    ·linarith only[t2,t5,t10,MW,t25,height,j,m,s,t,f]
    ·linarith only[t2,t5,t10,sM,MW,t25,height,j,q,m,f]
   ·linarith only[t2,t10,MW,t16,t25,height,j,q,m,s,t]
 ·have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t3:=b.t3
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have q:=G (by have:=d.sM;omega)
  have A:0<g:=by have:=d.sM;omega
  suffices y:0<=(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o by
   simp only[sS.value,cdB,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[y]
  by_contra! p
  have m:(112)*r+-112*e+-69*g+-136*v+(46)*D+(224)*e+(35)*c+(9)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (c) (10) with s|s
  ·rcases le_or_gt (r) (42) with t|t
   ·linarith only[t1,t2,t8,sM,t24.1,t25,height,t]
   ·rcases t18 with f|f|f|f
    ·linarith only[t16,height,s,f]
    ·linarith only[t3,t8,t9,t10,t24.1,t25,t26,j,q,m,t,f]
    ·rcases le_or_gt (r) (44) with l|l
     ·linarith only[t1,t2,t7,t8,sM,t24.1,height,f,l]
     ·rcases t23 with n|n|n|n
      ·linarith only[t16,height,s,n]
      ·linarith only[t7,t8,t9,t10,sM,MW,t24.1,t25,j,q,m,f,l,n]
      ·linarith only[t2,t7,t8,t9,t10,Kz,sM,MW,t24.1,j,q,m,l,n]
      ·rcases t15 with z|z
       ·linarith only[t16,height,s,z]
       ·rcases le_or_gt (((r-e)/2)) (22) with C|C
        ·rcases le_or_gt (v) (0) with E|E
         ·linarith only[t10,Kz,Ma.2,t16,height,j,m,l,z,C,E]
         ·linarith only[t2,t4,t7,t8,Ma.2,sM,t24.1,height,f,C,E]
        ·linarith only[t3,t10,Kz,Ma.1,MW,t16,height,j,m,z,C]
    ·linarith only[t3,t8,t9,t10,Kz,t16,t24.1,t25,height,B,q,m,t,f]
  ·linarith only[t1,t3,t8,t10,Kz,sM,t24.1,t25,height,j,q,m,s]
def cdC:sS:=⟨4,29,-32,-24,14,-40,16,19,12,0⟩
lemma ir0{h:ℤ}(height:h=16):cdC.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D E p f y G
 rcases E with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have A:=G (by have:=d.sM;omega)
  have B:¬0<g:=by have:=d.sM;omega
  suffices u:0<=(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(12)*c+(1)*p+(4)*w by
   simp only[sS.value,cdC,zero_mul,add_zero,zero_add,one_mul,if_neg B]
   linarith only[u]
  by_contra! q
  have l:(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(12)*c+(1)*p+(4)*w<=-1:=by clear*-q;omega
  rcases t15 with t|t
  ·rcases t21 with m|m|m
   ·linarith only[t2,t4,t6,t7,t9,Kz,sM.2,height,f,l,t,m]
   ·rcases t20 with j|j|j|j
    ·linarith only[t1,t2,t4,t5,t9,sM.2,MW,height,A,l,m,j]
    ·linarith only[height,m,j]
    ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,A,l,j]
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·linarith only[t1,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,A,l,m,n]
   ·rcases t22 with j|j|j
    ·rcases t16 with n|n
     ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
      ·linarith only[t4,t5,Ma.2,o]
      ·linarith only[t0,t7,t9,Ma.1,sM.2,f,l,t,m.1,j,n,o]
     ·rcases le_or_gt (((r-e)/2)) (0) with o|o
      ·linarith only[t4,Ma.2,n.1,o]
      ·linarith only[t0,t2,t7,t9,Ma.1,sM.2,f,l,t,m.1,j,o]
    ·linarith only[height,m.1,j]
    ·linarith only[height,m.2,j]
  ·rcases t21 with m|m|m
   ·linarith only[t2,t4,t7,t9,Kz,sM.2,height,f,y,l,t,m]
   ·rcases t20 with j|j|j|j
    ·linarith only[t1,t2,t4,t5,t9,sM.2,MW,height,A,l,m,j]
    ·linarith only[height,m,j]
    ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,A,l,j]
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·linarith only[t1,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,A,l,m,n]
   ·rcases t22 with j|j|j
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·rcases t16 with o|o
      ·linarith only[t0,t9,Ma.1,sM.2,f,l,t,m.1,j,n,o]
      ·rcases le_or_gt (((r-e)/2)) (0) with s|s
       ·linarith only[t4,Ma.2,o.1,s]
       ·linarith only[t0,t2,t9,Ma.1,sM.2,f,l,m.1,j,o.1,s]
    ·linarith only[height,m.1,j]
    ·linarith only[height,m.2,j]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t4:=b.t4
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w by
   simp only[sS.value,cdC,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w<=-1:=by clear*-q;omega
  rcases t25 with t|t
  ·linarith only[t2,t4,t7,t9,Kz,sM,t24,height,f,y,l,t]
  ·linarith only[t1,t2,t4,t6,t9,Kz,sM,height,y,l,t]
 ·have t0:=b.t0
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t29:=d.t29
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w by
   simp only[sS.value,cdC,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w<=-1:=by clear*-q;omega
  rcases t29 with t|t
  ·rcases t17 with m|m|m
   ·rcases t26 with j|j
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·rcases t27 with o|o
      ·linarith only[t5,Ma.1,t16,t24.1,t25,f,l,m,j,n,o]
      ·linarith only[t0,t4,MW,t16,t24.1,f,l,m,j,o]
    ·linarith only[t2,t4,t7,t16,t24.1,t25,height,f,y,l,m,j]
   ·linarith only[height,t,m]
   ·linarith only[t2,t4,t5,t7,t24.1,t25,height,f,y,l,t,m]
  ·rcases le_or_gt (((r-e)/2)) (15) with m|m
   ·rcases t30 with j|j|j|j
    ·rcases t17 with n|n|n
     ·rcases t26 with o|o
      ·rcases le_or_gt (((r-e)/2)) (-1) with s|s
       ·linarith only[t4,t5,Ma.2,s]
       ·rcases t27 with z|z
        ·linarith only[t5,Ma.1,t16,t24.1,t25,f,l,n,o,s,z]
        ·linarith only[t0,t2,t4,t16,t24.1,f,l,n,o,z]
      ·linarith only[t2,t4,t7,t16,t24.1,t25,height,f,y,l,n,o]
     ·linarith only[height,j,n]
     ·linarith only[t2,t4,t5,t7,t24.1,t25,height,f,y,l,j,n]
    ·rcases t27 with n|n
     ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
      ·linarith only[t4,t5,Ma.2,o]
      ·rcases t15 with s|s
       ·rcases t17 with z|z|z
        ·rcases t26 with C|C
         ·linarith only[t5,Ma.1,t16,t24.1,t25,f,l,n,o,z,C]
         ·linarith only[t2,t4,t16,t24.1,t25,height,f,l,n,z,C]
        ·linarith only[height,s,z]
        ·linarith only[t2,t4,t5,t24.1,t25,height,f,l,n,s,z]
       ·linarith only[t0,t5,Ma.1,t16,t24.1,f,l,j,n,o,s]
     ·rcases t15 with o|o
      ·rcases t17 with s|s|s
       ·rcases t26 with z|z
        ·linarith only[t0,t4,MW,t16,t24.1,f,l,n,s,z]
        ·linarith only[t2,t4,t7,t16,t24.1,t25,height,f,y,l,s,z]
       ·linarith only[height,o,s]
       ·linarith only[t2,t4,t7,t24.1,t25,height,f,y,l,n,o,s]
      ·linarith only[t0,t4,MW,t16,t24.1,f,l,j,n,o]
    ·linarith only[t2,t4,t7,t8,t9,sM,t24.2,height,f,y,l,t,j]
    ·linarith only[t2,t4,t9,Ma.2,sM,t24.1,t25,height,f,l,m,j]
   ·linarith only[t0,t4,Ma.1,MW,t16,t24.1,t25,height,f,l,t,m]
 ·have t0:=b.t0
  have t1:=b.t1
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w by
   simp only[sS.value,cdC,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(4)*k+(29)*r+-32*e+-24*g+(14)*i+-40*v+(16)*D+(19)*e+(12)*c+(1)*p+(4)*w<=-1:=by clear*-q;omega
  rcases t15 with t|t
  ·linarith only[t2,t4,t7,t8,Kz,t16,t24.1,t25,height,f,y,l,t]
  ·rcases t18 with m|m|m|m
   ·linarith only[height,t,m]
   ·linarith only[t2,t4,t7,t8,t9,sM,t24.1,t25,height,f,y,l,m]
   ·rcases le_or_gt (e) (0) with j|j
    ·linarith only[t2,t7,t8,t9,Kz,sM,MW,t24.1,height,f,l,m,j]
    ·rcases le_or_gt (r-g) (-20) with n|n
     ·linarith only[t1,t2,t7,t8,sM,t24.1,height,m,n]
     ·rcases t23 with o|o|o|o
      ·linarith only[height,t,o]
      ·linarith only[t2,t4,t7,t8,t9,sM,t24.1,t25,height,f,y,l,o]
      ·linarith only[t2,t4,t7,t8,t9,Kz,sM,t24.1,height,f,y,l,o]
      ·rcases t27 with s|s
       ·linarith only[t0,t4,t9,Kz,sM,height,f,l,n,o,s]
       ·linarith only[t2,t4,t7,t9,Kz,sM,MW,t24.1,height,f,l,m,s.1]
   ·linarith only[t1,t2,t4,t8,Kz,t16,t24.1,t26,height,f,y,l,m]
def cdz:sS:=⟨8,99,-107,-72,56,-137,48,0,36,2⟩
lemma irX{h:ℤ}(height:h=32):cdz.aWR 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D B p j z C
 rcases B with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have u:=C (by have:=d.sM;omega)
  suffices y:0<=(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w by
   simp only[sS.value,cdz,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have l:(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w<=-1:=by clear*-q;omega
  rcases t15 with s|s
  ·rcases t21 with m|m|m
   ·linarith only[t2,t4,t6,t7,t9,t10,Kz,sM.2,height,j,l,s,m]
   ·rcases t20 with f|f|f|f
    ·linarith only[t0,t2,t4,t5,t9,t10,sM.2,MW,height,u,l,m,f]
    ·linarith only[height,m,f]
    ·linarith only[t0,t2,t4,t5,t9,t10,Kz,sM.2,MW,height,u,l,f]
    ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
     ·linarith only[t4,t5,Ma.2,o]
     ·rcases t16 with n|n
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,u,l,m,f,o,n]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,u,l,m,f,n.1,n.2]
   ·rcases t22 with f|f|f
    ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
     ·linarith only[t4,t5,Ma.2,o]
     ·rcases t16 with n|n
      ·linarith only[t0,t9,t10,Ma.1,sM.2,j,l,m.1,f,o,n]
      ·rcases le_or_gt (((r-e)/2)) (0) with t|t
       ·linarith only[t4,Ma.2,n.1,t]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,l,m.1,f,t]
    ·linarith only[height,m.1,f]
    ·linarith only[height,m.2,f]
  ·rcases t21 with m|m|m
   ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,z,l,s,m]
   ·rcases t20 with f|f|f|f
    ·linarith only[t0,t2,t4,t5,t9,t10,sM.2,MW,height,u,l,m,f]
    ·linarith only[height,m,f]
    ·linarith only[t0,t2,t4,t5,t9,t10,Kz,sM.2,MW,height,u,l,f]
    ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
     ·linarith only[t4,t5,Ma.2,o]
     ·rcases t16 with n|n
      ·linarith only[t2,t4,t9,Kz,Ma.1,sM.2,MW,height,u,l,m,f,o,n]
      ·linarith only[t0,t2,t4,t9,Kz,sM.2,height,u,l,m,f,n.1,n.2]
   ·rcases t22 with f|f|f
    ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
     ·linarith only[t4,t5,Ma.2,o]
     ·rcases t16 with n|n
      ·linarith only[t0,t9,t10,Ma.1,sM.2,j,l,m.1,f,o,n]
      ·rcases le_or_gt (((r-e)/2)) (0) with t|t
       ·linarith only[t4,Ma.2,n.1,t]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,j,l,m.1,f,t]
    ·linarith only[height,m.1,f]
    ·linarith only[height,m.2,f]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t4:=b.t4
  have t6:=b.t6
  have t9:=b.t9
  suffices y:0<=(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w by
   simp only[sS.value,cdz,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have l:(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w<=-1:=by clear*-q;omega
  linarith only[t0,t2,t4,t6,t9,t10,Kz,sM,t24,height,z,l]
 ·have t0:=b.t0
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices y:0<=(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w by
   simp only[sS.value,cdz,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have l:(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w<=-1:=by clear*-q;omega
  rcases t30 with s|s|s|s
  ·rcases t26 with m|m
   ·rcases t17 with f|f|f
    ·rcases le_or_gt (((r-e)/2)) (-1) with o|o
     ·linarith only[t4,t5,Ma.2,o]
     ·rcases t27 with n|n
      ·linarith only[t0,t10,Ma.1,t16,t24.1,j,l,m,f,o,n]
      ·rcases le_or_gt (((r-e)/2)) (0) with t|t
       ·linarith only[t4,Ma.2,n,t]
       ·linarith only[t0,t4,t10,Ma.1,MW,t16,t24.1,j,l,m,f,t]
    ·linarith only[height,s,f]
    ·linarith only[t2,t4,t5,t7,t10,MW,t24.1,t25,height,z,l,s,f]
   ·linarith only[t2,t4,t10,MW,t16,t24.1,t25,height,j,l,s,m]
  ·rcases le_or_gt (((r-e)/2)) (-1) with m|m
   ·linarith only[t4,t5,Ma.2,m]
   ·rcases t27 with f|f
    ·rcases t15 with o|o
     ·rcases t26 with n|n
      ·rcases t17 with t|t|t
       ·linarith only[t0,t10,Ma.1,t16,t24.1,j,l,m,f,n,t]
       ·linarith only[height,o,t]
       ·linarith only[t4,t5,t7,t10,t24.1,t25,height,j,z,l,f,o,t]
      ·linarith only[t2,t4,t10,t16,t24.1,t25,height,j,l,f,o,n]
     ·linarith only[t0,t10,Ma.1,t16,t24.1,j,l,s,m,f,o]
    ·rcases le_or_gt (((r-e)/2)) (0) with o|o
     ·linarith only[t4,Ma.2,f,o]
     ·rcases t15 with n|n
      ·rcases t26 with t|t
       ·rcases t17 with A|A|A
        ·linarith only[t0,t4,t10,Ma.1,MW,t16,t24.1,j,l,o,t,A]
        ·linarith only[height,n,A]
        ·linarith only[t0,t2,t4,t7,t10,t24.1,t25,height,z,l,f,n,A]
       ·linarith only[t2,t4,t10,MW,t16,t24.1,t25,height,j,l,n,t]
      ·linarith only[t0,t4,t10,Ma.1,MW,t16,t24.1,j,l,s,o,n]
  ·linarith only[t2,t4,t7,t8,t9,t10,sM,t24.2,t25,height,j,z,l,s]
  ·linarith only[t2,t4,t7,t9,t10,sM,t24.1,t25,height,j,z,l,s]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices y:0<=(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w by
   simp only[sS.value,cdz,zero_mul,add_zero,zero_add,one_mul]
   linarith only[y]
  by_contra! q
  have l:(8)*k+(99)*r+-107*e+-72*g+(56)*i+-137*v+(48)*D+(36)*c+(2)*x+(2)*p+(8)*w<=-1:=by clear*-q;omega
  rcases t18 with s|s|s|s
  ·linarith only[t4,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,j,z,l,s]
  ·linarith only[t4,t7,t8,t9,t10,sM,t24.1,t25,t26,height,j,z,l,s]
  ·rcases t27 with m|m
   ·linarith only[t2,t4,t7,t8,t9,t10,Kz,sM,t24.1,height,j,l,s,m]
   ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM,t24.1,height,j,l,s,m.1]
  ·linarith only[t2,t4,t8,t9,t10,Kz,t16,t24.1,t25,t26,height,z,l,s]
def cdy:sS:=⟨2,10,0,-7,2,-19,5,0,3,1⟩
lemma irT{h:ℤ}(height:h=64):cdy.aZE 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D B A z C E G
 rcases B with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t22:=d.t22
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  suffices s:0<=(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,cdy,zero_mul,add_zero,zero_add,one_mul]
   linarith only[s]
  by_contra! l
  have f:(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-l;omega
  rcases t22 with n|n|n
  ·rcases t16 with p|p
   ·linarith only[t5,t6,t9,t10,sM.2,f,n,p]
   ·linarith only[t0,t2,t6,t9,t10,sM.2,f,n,p.1]
  ·rcases t15 with p|p
   ·linarith only[t2,t6,t7,t9,t10,Kz,sM.2,height,f,n,p]
   ·linarith only[t0,t2,t7,t9,t10,Kz,sM.2,height,f,n,p]
  ·rcases t20 with p|p|p|p
   ·linarith only[t0,t2,t5,t9,t10,sM.2,MW,height,f,n,p]
   ·linarith only[height,n,p]
   ·linarith only[t0,t2,t5,t9,t10,Kz,sM.2,MW,height,f,p]
   ·linarith only[t0,t2,t5,t9,Kz,sM.2,MW,height,f,n,p]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t6:=b.t6
  have t9:=b.t9
  suffices s:0<=(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,cdy,zero_mul,add_zero,zero_add,one_mul]
   linarith only[s]
  by_contra! l
  have f:(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-l;omega
  linarith only[t0,t2,t6,t9,t10,Kz,sM,t24,height,f]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices s:0<=(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,cdy,zero_mul,add_zero,zero_add,one_mul]
   linarith only[s]
  by_contra! l
  have f:(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-l;omega
  rcases le_or_gt (((r-e)/2)) (-1) with n|n
  ·linarith only[t4,t5,Ma.2,n]
  ·rcases le_or_gt (k-w) (-33) with p|p
   ·linarith only[t1,t2,t7,t9,t10,t16,t24.2,t25,height,f,p]
   ·rcases le_or_gt (w-g) (-512) with u|u
    ·rcases t26 with q|q
     ·rcases t27 with j|j
      ·rcases t17 with o|o|o
       ·linarith only[t5,t7,t10,t16,t24.1,f,q,j,o]
       ·linarith only[t5,t10,t16,t24.1,t25,height,f,u,q,j,o]
       ·linarith only[t2,t5,t7,t10,t24.1,t25,f,u,j,o]
      ·rcases t17 with o|o|o
       ·linarith only[t4,t7,t10,MW,t16,t24.1,f,q,j,o]
       ·linarith only[t0,t2,t10,t16,t24.1,height,f,u,q,j,o]
       ·linarith only[t0,t2,t7,t10,t24.1,t25,f,u,j,o]
     ·linarith only[t2,t4,t7,t10,MW,t16,t24.1,t25,height,f,u,q]
    ·rcases le_or_gt (D) (355) with q|q
     ·rcases t30 with j|j|j|j
      ·linarith only[t0,t2,t7,t10,t16,t24.1,t25,height,f,q,j]
      ·linarith only[height,q,j]
      ·linarith only[t0,t2,t7,t8,t9,t10,sM,t24.2,t25,height,f,j]
      ·linarith only[t0,t2,t7,t9,t10,sM,t24.1,t25,height,f,j]
     ·rcases le_or_gt (2*k-w) (1) with j|j
      ·rcases le_or_gt (c) (3) with o|o
       ·rcases t30 with m|m|m|m
        ·linarith only[t16,height,o,m]
        ·linarith only[t2,t5,t7,t10,t16,t24.1,height,f,j,o,m]
        ·linarith only[t2,t5,t7,t8,t9,t10,sM,t24.2,f,q,j,m]
        ·linarith only[t2,t7,t9,t10,sM,t24.1,height,f,q,j,m]
       ·rcases t17 with m|m|m
        ·linarith only[t2,t7,t10,t16,t24.2,t25,height,f,p,u,m]
        ·rcases t27 with t|t
         ·linarith only[t5,t7,t10,t24.1,height,f,q,o,m,t]
         ·linarith only[t2,t7,t10,t24.1,height,f,q,j,o,m,t]
        ·linarith only[t2,t5,t7,t10,t24.1,t25,f,q,j,m]
      ·rcases le_or_gt (r-w) (0) with o|o
       ·linarith only[t5,t24.2,j,o]
       ·rcases t30 with m|m|m|m
        ·rcases t17 with t|t|t
         ·linarith only[t2,t7,t10,t16,t24.2,t25,height,f,u,j,t]
         ·linarith only[height,m,t]
         ·linarith only[t2,t4,t5,t7,t10,MW,t24.1,t25,height,f,m,t]
        ·rcases t17 with t|t|t
         ·linarith only[t2,t7,t10,t16,t24.2,t25,height,f,u,j,t]
         ·linarith only[t4,t5,t7,t10,MW,t16,t24.1,height,f,m,t]
         ·linarith only[t2,t4,t5,t7,t10,MW,t24.1,t25,f,q,t]
        ·linarith only[t0,t2,t7,t8,t9,t10,sM,t24.2,height,f,q,m]
        ·linarith only[t0,t2,t7,t9,t10,sM,t24.1,height,f,q,m]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have y:=A (by have:=d.sM;omega)
  suffices s:0<=(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x by
   simp only[sS.value,cdy,zero_mul,add_zero,zero_add,one_mul]
   linarith only[s]
  by_contra! l
  have f:(2)*k+(10)*r+-7*g+(2)*i+-19*v+(5)*D+(3)*c+(1)*x<=-1:=by clear*-l;omega
  rcases t18 with n|n|n|n
  ·linarith only[t2,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,y,f,n]
  ·linarith only[t2,t7,t8,t9,t10,sM,t24.1,t25,t26,height,y,f,n]
  ·linarith only[t0,t2,t7,t8,t9,t10,Kz,sM,t24.1,height,f,n]
  ·linarith only[t2,t8,t9,t10,Kz,t16,t24.1,t25,t26,height,y,f,n]
def ccB:sS:=⟨6,108,-113,-75,148,-134,50,147,38,2⟩
lemma iok{h:ℤ}(height:h=128):ccB.aWR 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D G p m s H
 rcases G with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have y:=H (by have:=d.sM;omega)
  have B:¬0<g:=by have:=d.sM;omega
  suffices u:0<=(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(38)*c+(2)*x+(2)*p+(6)*w by
   simp only[sS.value,ccB,zero_mul,add_zero,zero_add,one_mul,if_neg B]
   linarith only[u]
  by_contra! q
  have l:(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(38)*c+(2)*x+(2)*p+(6)*w<=-1:=by clear*-q;omega
  rcases t15 with o|o
  ·rcases t21 with j|j|j
   ·linarith only[t4,t6,t7,t9,t10,Kz,sM.2,height,m,s,l,o,j]
   ·rcases t20 with f|f|f|f
    ·linarith only[t0,t2,t4,t5,t9,t10,sM.2,MW,height,y,l,j,f]
    ·linarith only[height,j,f]
    ·linarith only[t0,t2,t4,t5,t9,t10,Kz,sM.2,MW,height,y,l,f]
    ·linarith only[t0,t2,t4,t5,t9,Kz,sM.2,MW,height,y,l,j,f]
   ·rcases t22 with f|f|f
    ·rcases le_or_gt (e) (0) with n|n
     ·linarith only[t0,t5,t7,t9,t10,sM.2,m,l,o,j.2,f,n]
     ·rcases le_or_gt (((r-e)/2)) (-1) with t|t
      ·linarith only[t4,t5,Ma.2,t]
      ·rcases t16 with A|A
       ·linarith only[t0,t9,t10,Ma.1,sM.2,m,l,j.1,f,n,t,A]
       ·rcases le_or_gt (((r-e)/2)) (0) with z|z
        ·linarith only[t4,Ma.2,A.1,z]
        ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,m,l,j.1,f,n,z]
    ·linarith only[height,j.1,f]
    ·linarith only[height,j.2,f]
  ·rcases t21 with j|j|j
   ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,s,l,o,j]
   ·rcases t20 with f|f|f|f
    ·linarith only[t0,t2,t4,t5,t9,t10,sM.2,MW,height,y,l,j,f]
    ·linarith only[height,j,f]
    ·linarith only[t0,t2,t4,t5,t9,t10,Kz,sM.2,MW,height,y,l,f]
    ·linarith only[t0,t2,t4,t5,t9,Kz,sM.2,MW,height,y,l,j,f]
   ·rcases t22 with f|f|f
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·rcases t16 with t|t
      ·linarith only[t0,t9,t10,Ma.1,sM.2,m,l,o,j.1,f,n,t]
      ·rcases le_or_gt (((r-e)/2)) (0) with A|A
       ·linarith only[t4,Ma.2,t.1,A]
       ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,m,l,j.1,f,t.1,A]
    ·linarith only[height,j.1,f]
    ·linarith only[height,j.2,f]
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w by
   simp only[sS.value,ccB,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w<=-1:=by clear*-q;omega
  linarith only[t0,t2,t6,t7,t9,t10,Kz,sM,MW,t24,height,s,l]
 ·have t0:=b.t0
  have t10:=b.t10
  have sM:=d.sM
  have MW:=d.MW
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w by
   simp only[sS.value,ccB,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w<=-1:=by clear*-q;omega
  rcases t26 with o|o
  ·rcases t30 with j|j|j|j
   ·rcases t17 with f|f|f
    ·linarith only[t0,t2,t5,t7,t10,MW,t16,t24.1,t25,height,s,l,f]
    ·linarith only[height,j,f]
    ·linarith only[t0,t2,t5,t7,t10,MW,t24.1,t25,height,s,l,j,f]
   ·rcases t17 with f|f|f
    ·linarith only[t0,t2,t5,t7,t10,MW,t16,t24.1,t25,height,s,l,f]
    ·rcases t27 with n|n
     ·linarith only[t0,t5,t10,MW,t16,t24.1,m,l,j,f,n]
     ·linarith only[t0,t2,t10,MW,t16,t24.1,m,l,j,f,n]
    ·linarith only[t0,t2,t5,t7,t10,MW,t24.1,t25,height,s,l,j,f]
   ·linarith only[t3,t7,t8,t9,t10,sM,MW,t24.2,height,m,s,l,o,j]
   ·linarith only[t2,t4,t7,t9,t10,sM,MW,t24.1,height,s,l,o,j]
  ·rcases t30 with j|j|j|j
   ·linarith only[t0,t2,t7,t10,MW,t16,t24.1,t25,height,s,l,o,j]
   ·linarith only[t0,t2,t7,t10,MW,t16,t24.1,t25,height,s,l,o,j]
   ·linarith only[t2,t7,t8,t9,t10,sM,MW,t24.2,t25,height,m,s,l,j]
   ·linarith only[t2,t4,t7,t9,t10,sM,MW,t24.1,t25,height,s,l,j]
 ·have t0:=b.t0
  have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w by
   simp only[sS.value,ccB,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! q
  have l:(6)*k+(108)*r+-113*e+-75*g+(148)*i+-134*v+(50)*D+(147)*e+(38)*c+(2)*x+(2)*p+(6)*w<=-1:=by clear*-q;omega
  rcases t18 with o|o|o|o
  ·linarith only[t0,t3,t7,t8,t10,Kz,t16,t24.1,t25,t26,height,s,l,o]
  ·linarith only[t0,t3,t7,t8,t9,t10,sM,t24.1,t25,t26,height,s,l,o]
  ·rcases le_or_gt (((r-e)/2)) (178) with j|j
   ·linarith only[t1,t4,t7,t8,t9,t10,Kz,Ma.2,sM,t24.1,height,m,l,o,j]
   ·rcases le_or_gt (2*k-w) (2) with f|f
    ·rcases t23 with n|n|n|n
     ·linarith only[t3,t7,t8,t10,Kz,MW,t16,t24.1,height,m,s,l,o,n]
     ·linarith only[t3,t7,t8,t9,t10,Ma.1,sM,t24.1,t25,s,l,o,j,f,n]
     ·linarith only[t3,t7,t8,t9,t10,Kz,sM,MW,t24.1,height,m,s,l,n]
     ·rcases le_or_gt (k-w) (-332) with t|t
      ·rcases le_or_gt (i) (0) with A|A
       ·rcases le_or_gt (w) (665) with z|z
        ·linarith only[t8,sM,t24.1,height,n,t,z]
        ·rcases t15 with E|E
         ·linarith only[t1,t3,t7,t8,t10,Kz,t16,t24.1,m,s,l,o,z,E]
         ·rcases le_or_gt (((r-e)/2)) (179) with C|C
          ·linarith only[t1,t7,t10,Kz,Ma.2,t16,height,m,l,o,A,z,E,C]
          ·linarith only[t0,t3,t10,Kz,Ma.1,MW,t16,height,m,l,n,E,C]
       ·rcases t15 with z|z
        ·linarith only[t3,t7,t8,t10,Kz,t16,t24.1,height,m,s,l,o,t,z]
        ·linarith only[t3,t10,Kz,Ma.1,MW,t16,height,m,l,j,n,A,z]
      ·linarith only[t8,sM,t24.1,height,f,n,t]
    ·rcases t27 with n|n
     ·rcases le_or_gt (((r-e)/2)) (179) with t|t
      ·linarith only[t0,t8,t9,t10,Kz,Ma.2,sM,t24.1,height,m,l,o,f,n,t]
      ·linarith only[t0,t8,t10,Kz,Ma.1,MW,t16,t24.1,height,m,l,o,f,n,t]
     ·rcases le_or_gt (((r-e)/2)) (179) with t|t
      ·linarith only[t4,Ma.2,sM,t24.1,height,o,f,n.1,t]
      ·linarith only[t0,t7,t10,Kz,Ma.1,MW,t16,t24.1,height,m,l,o,f,n.1,t]
  ·linarith only[t0,t3,t8,t9,t10,Kz,t16,t24.1,t25,t26,height,s,l,o]
def ccC:sS:=⟨10,97,-107,-75,0,-57,50,188,38,0⟩
lemma iol{h:ℤ}(height:h=256):ccC.aWR 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D H m f C I
 rcases H with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have A:=I (by have:=d.sM;omega)
  have y:¬0<g:=by have:=d.sM;omega
  suffices s:0<=(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(38)*c+(3)*m+(10)*w by
   simp only[sS.value,ccC,zero_mul,add_zero,zero_add,one_mul,if_neg y]
   linarith only[s]
  by_contra! o
  have l:(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(38)*c+(3)*m+(10)*w<=-1:=by clear*-o;omega
  rcases t15 with n|n
  ·rcases t21 with j|j|j
   ·linarith only[t1,t2,t4,t6,t9,Kz,sM.2,height,f,l,n,j]
   ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,A,l,j]
   ·rcases t22 with q|q|q
    ·rcases t16 with p|p
     ·rcases le_or_gt (((r-e)/2)) (-1) with u|u
      ·linarith only[t4,t5,Ma.2,u]
      ·linarith only[t9,Ma.1,sM.2,f,l,j.1,q,p,u]
     ·linarith only[t2,t4,t7,t9,sM.2,f,l,n,j.2,q,p.1]
    ·linarith only[height,j.1,q]
    ·linarith only[height,j.2,q]
  ·rcases t21 with j|j|j
   ·linarith only[t2,t4,t7,t9,Kz,sM.2,height,f,C,l,n,j]
   ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,A,l,j]
   ·rcases t22 with q|q|q
    ·rcases t16 with p|p
     ·rcases le_or_gt (((r-e)/2)) (-1) with u|u
      ·linarith only[t4,t5,Ma.2,u]
      ·linarith only[t9,Ma.1,sM.2,f,l,j.1,q,p,u]
     ·linarith only[t0,t2,t4,t9,sM.2,f,l,j.1,q,p.1]
    ·linarith only[height,j.1,q]
    ·linarith only[height,j.2,q]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t3:=b.t3
  have t6:=b.t6
  have t9:=b.t9
  have y:0<g:=by have:=d.sM;omega
  suffices s:0<=(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w by
   simp only[sS.value,ccC,zero_mul,add_zero,zero_add,one_mul,if_pos y]
   linarith only[s]
  by_contra! o
  have l:(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w<=-1:=by clear*-o;omega
  linarith only[t1,t2,t3,t6,t9,Kz,sM,t24,height,f,C,l]
 ·have t1:=b.t1
  have sM:=d.sM
  have MW:=d.MW
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t3:=b.t3
  have t30:=d.t30
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have y:0<g:=by have:=d.sM;omega
  suffices s:0<=(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w by
   simp only[sS.value,ccC,zero_mul,add_zero,zero_add,one_mul,if_pos y]
   linarith only[s]
  by_contra! o
  have l:(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w<=-1:=by clear*-o;omega
  rcases t30 with n|n|n|n
  ·rcases t17 with j|j|j
   ·linarith only[t2,t3,t5,MW,t16,t24.1,t25,height,f,l,j]
   ·linarith only[height,n,j]
   ·linarith only[t2,t3,t5,MW,t24.1,t25,height,f,l,n,j]
  ·rcases t17 with j|j|j
   ·linarith only[t2,t3,t5,MW,t16,t24.1,t25,height,f,l,j]
   ·linarith only[t3,t5,MW,t16,t24.1,f,l,n,j]
   ·linarith only[t2,t3,t5,MW,t24.1,t25,height,f,l,n,j]
  ·linarith only[t1,t2,t3,t7,t8,t9,sM,t24.2,t25,height,f,l,n]
  ·linarith only[t1,t2,t3,t9,sM,t24.1,t25,height,f,l,n]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have y:0<g:=by have:=d.sM;omega
  suffices s:0<=(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w by
   simp only[sS.value,ccC,zero_mul,add_zero,zero_add,one_mul,if_pos y]
   linarith only[s]
  by_contra! o
  have l:(10)*k+(97)*r+-107*e+-75*g+-57*v+(50)*D+(188)*e+(38)*c+(3)*m+(10)*w<=-1:=by clear*-o;omega
  rcases t18 with n|n|n|n
  ·linarith only[t1,t2,t3,t7,t8,Kz,t16,t24.1,t26,height,f,l,n]
  ·linarith only[t1,t2,t3,t7,t8,t9,sM,t24.1,t26,height,f,l,n]
  ·rcases le_or_gt (r-g) (-308) with j|j
   ·linarith only[t1,t2,t7,t8,sM,t24.1,height,n,j]
   ·rcases le_or_gt (k) (667) with q|q
    ·rcases t23 with p|p|p|p
     ·linarith only[t2,t3,t7,t8,Kz,t16,t24.1,height,f,l,n,j,p]
     ·linarith only[t2,t3,t7,t8,t9,sM,MW,t24.1,height,f,l,j,p]
     ·linarith only[t1,t2,t3,t7,t8,t9,Kz,sM,t24.1,height,f,l,p]
     ·rcases le_or_gt (r-g) (-307) with u|u
      ·rcases le_or_gt (m) (26) with G|G
       ·rcases le_or_gt (c) (2) with E|E
        ·rcases le_or_gt (((r-e)/2)) (358) with B|B
         ·rcases t27 with t|t
          ·linarith only[t9,Kz,Ma.2,sM,height,f,l,j,p,B,t]
          ·rcases le_or_gt (i) (0) with z|z
           ·linarith only[t1,t7,t9,Kz,Ma.2,sM,t24.1,f,l,n,u,B,t.1,z]
           ·linarith only[t2,t9,Kz,Ma.2,sM,height,f,l,j,p,B,z]
         ·rcases t15 with t|t
          ·linarith only[t16,height,E,t]
          ·linarith only[t3,Ma.1,height,u,B,t]
        ·linarith only[t3,Kz,sM,MW,height,f,l,j,p,E]
       ·linarith only[t3,t9,Kz,sM,MW,height,l,j,p,G]
      ·linarith only[t3,t9,Kz,sM,MW,height,f,l,p,u]
    ·linarith only[t3,t8,t9,Kz,sM,MW,t24.1,height,f,l,n,q]
  ·linarith only[t1,t2,t3,t8,t9,Kz,t16,t24.1,t26,height,C,l,n]
def ccE:sS:=⟨4,29,-33,-24,0,-17,16,0,12,0⟩
lemma ion{h:ℤ}(height:256<=h):ccE.aWR 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D A m f z B
 rcases A with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have u:=B (by have:=d.sM;omega)
  suffices t:0<=(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w by
   simp only[sS.value,ccE,zero_mul,add_zero,zero_add,one_mul]
   linarith only[t]
  by_contra! o
  have l:(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w<=-1:=by clear*-o;omega
  rcases t22 with j|j|j
  ·rcases t15 with q|q
   ·rcases t16 with p|p
    ·rcases t21 with n|n|n
     ·linarith only[t1,t2,t4,t6,t9,sM.2,height,f,l,j,q,n]
     ·linarith only[t1,t2,t4,t5,t9,sM.2,MW,height,u,l,j,n]
     ·rcases le_or_gt (((r-e)/2)) (-1) with s|s
      ·linarith only[t4,t5,Ma.2,s]
      ·linarith only[t9,Ma.1,sM.2,f,l,j,p,n.1,s]
    ·linarith only[t0,t2,t4,t7,t9,sM.2,f,l,j,q,p.1]
   ·rcases t16 with p|p
    ·rcases le_or_gt (e) (0) with n|n
     ·linarith only[t5,t9,sM.2,f,l,j,q,p,n]
     ·rcases t21 with s|s|s
      ·linarith only[t2,t4,t7,t9,sM.2,height,f,z,l,j,q,s]
      ·linarith only[t1,t2,t4,t5,t9,sM.2,MW,height,u,l,j,s]
      ·rcases le_or_gt (((r-e)/2)) (-1) with y|y
       ·linarith only[t4,t5,Ma.2,y]
       ·linarith only[t9,Ma.1,sM.2,f,l,j,p,s.1,y]
    ·linarith only[t0,t2,t4,t9,sM.2,f,l,j,q,p.1]
  ·rcases t15 with q|q
   ·linarith only[t1,t2,t4,t6,t9,Kz,sM.2,height,f,l,j,q]
   ·linarith only[t2,t4,t7,t9,Kz,sM.2,height,f,z,l,j,q]
  ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,u,l,j]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have sM:=d.sM
  have t2:=b.t2
  have t24:=d.t24
  have t4:=b.t4
  have t6:=b.t6
  have t9:=b.t9
  suffices t:0<=(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w by
   simp only[sS.value,ccE,zero_mul,add_zero,zero_add,one_mul]
   linarith only[t]
  by_contra! o
  have l:(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w<=-1:=by clear*-o;omega
  linarith only[t1,t2,t4,t6,t9,Kz,sM,t24,height,z,l]
 ·have t0:=b.t0
  have t1:=b.t1
  have Ma:=b.Ma
  have sM:=d.sM
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices t:0<=(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w by
   simp only[sS.value,ccE,zero_mul,add_zero,zero_add,one_mul]
   linarith only[t]
  by_contra! o
  have l:(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w<=-1:=by clear*-o;omega
  rcases t30 with j|j|j|j
  ·rcases t26 with q|q
   ·rcases t17 with p|p|p
    ·rcases le_or_gt (((r-e)/2)) (-1) with n|n
     ·linarith only[t4,t5,Ma.2,n]
     ·rcases t27 with s|s
      ·linarith only[Ma.1,t16,t24.1,f,l,q,p,n,s]
      ·linarith only[t0,t2,t4,t16,t24.1,f,l,q,p,s]
    ·linarith only[height,j,p]
    ·linarith only[t2,t4,t5,t7,t24.1,t25,height,f,z,l,j,p]
   ·linarith only[t1,t2,t4,t16,t24.1,t25,height,f,l,j,q]
  ·rcases le_or_gt (((r-e)/2)) (-1) with q|q
   ·linarith only[t4,t5,Ma.2,q]
   ·rcases t15 with p|p
    ·rcases t17 with n|n|n
     ·rcases t26 with s|s
      ·rcases t27 with y|y
       ·linarith only[Ma.1,t16,t24.1,f,l,q,n,s,y]
       ·linarith only[t0,t2,t4,t16,t24.1,f,l,n,s,y]
      ·linarith only[t1,t2,t4,t16,t24.1,t25,height,f,l,n,s]
     ·linarith only[height,p,n]
     ·linarith only[t2,t4,t5,t7,t24.1,t25,height,f,z,l,p,n]
    ·rcases t27 with n|n
     ·linarith only[Ma.1,t16,t24.1,f,l,j,q,p,n]
     ·linarith only[t0,t2,t4,t16,t24.1,f,l,j,p,n]
  ·linarith only[t1,t2,t4,t7,t8,t9,sM,t24.2,t25,height,f,l,j]
  ·linarith only[t1,t2,t4,t9,sM,t24.1,t25,height,f,l,j]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have sM:=d.sM
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t24:=d.t24
  have t26:=d.t26
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  suffices t:0<=(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w by
   simp only[sS.value,ccE,zero_mul,add_zero,zero_add,one_mul]
   linarith only[t]
  by_contra! o
  have l:(4)*k+(29)*r+-33*e+-24*g+-17*v+(16)*D+(12)*c+(1)*m+(4)*w<=-1:=by clear*-o;omega
  rcases t18 with j|j|j|j
  ·linarith only[t1,t2,t4,t7,t8,Kz,t16,t24.1,t26,height,f,l,j]
  ·linarith only[t1,t2,t4,t7,t8,t9,sM,t24.1,t26,height,f,l,j]
  ·linarith only[t1,t2,t4,t7,t8,t9,Kz,sM,t24.1,height,f,l,j]
  ·linarith only[t1,t2,t4,t8,Kz,t16,t24.1,t26,height,f,z,l,j]
lemma irR{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 0):
 6*db+5*o<=(1)*(x 10/2)+(4)*(nJ x)+-5*(jH x)+-3*(kH x)+(7)*(x 4+x 5)+-2*(x 6)+(2)*(-4)+(2)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have p:=ac.hh
 have hh:h=4:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 ccF 0 (ioo hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccF] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma irS{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 0):
 16*db+13*o<=(3)*(x 10/2)+(10)*(nJ x)+-8*(kH x)+(12)*(x 4+x 5)+-17*(x 6)+(6)*(-4)+(3)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have p:=ac.hh
 have hh:h=4:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 ccG 0 (iop hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccG] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma irU{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 0):
 6*db+5*o<=(1)*(x 10/2)+(4)*(nJ x)+-5*(jH x)+-3*(kH x)+(7)*(x 4+x 5)+-3*(x 6)+(2)*(-4)+(2)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=16) at row
 have p:=ac.hh
 have hh:h=4:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 ccH 0 (ioq hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccH] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-4 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma irV{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 1):
 28*db+28*p<=(28)*(nJ x)+-28*(jH x)+-18*(kH x)+-23*(x 6)+(12)*(-8)+(56)*((17408+jH x)/3)+(9)*((x 18-x 19)/2+jH x/4)+(3)*((6*(x 18-x 19)+jH x)/8)+(1)*j:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\y<=18560/\3*m<=17408+1*y) at row
 have q:=ac.hh
 have hh:h=8:=by clear*-row q;omega
 have yd:=ac.yd
 have l:=Int.cast_le (R:=ℚ).mpr (show 3*m<=17408+y by omega)
 push_cast at l
 have s:(m:ℚ)<=((17408+jH x)/3):=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 ccI 1 (ior hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccI] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
lemma irW{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 2):
 56*db+56*o<=(56)*(nJ x)+-56*(jH x)+-33*(kH x)+(24)*(x 4+x 5)+-69*(x 6)+(22)*(-8)+(17)*((x 18-x 19)/2+jH x/4)+(4)*((6*(x 18-x 19)+jH x)/8)+(1)*j:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=32/\18624<=y) at row
 have p:=ac.hh
 have hh:h=8:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 ccJ 1 (ios hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccJ] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-8 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma iyZ{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 5):
 112*db+112*p<=(112)*(nJ x)+-112*(jH x)+-69*(kH x)+-136*(x 6)+(46)*(-16)+(224)*((262144+33*jH x)/128)+(35)*((x 18-x 19)/2+jH x/4)+(9)*((6*(x 18-x 19)+jH x)/8)+(1)*j:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y) at row
 have q:=ac.hh
 have hh:h=16:=by clear*-row q;omega
 have yd:=ac.yd
 have t:=ac.cap64b79 (by omega) (by omega) (by omega)
 have l:=Int.cast_le (R:=ℚ).mpr (show 128*m<=262144+33*y by omega)
 push_cast at l
 have s:(m:ℚ)<=((262144+33*jH x)/128):=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 cdB 1 (irZ hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,cdB] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
lemma iy0{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 7)(u:jH x<17280):
 37*db+33*p<=(4)*(x 10/2)+(29)*(nJ x)+-32*(jH x)+-24*(kH x)+(14)*(x 4+x 5)+-40*(x 6)+(16)*(-16)+(19)*((17054+jH x)/5)+(12)*((x 18-x 19)/2+jH x/4)+(1)*j+(4)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\14336<=y) at row
 have q:=ac.hh
 have hh:h=16:=by clear*-row q;omega
 have yd:=ac.yd
 have A:y<17280:=by exact_mod_cast (show (y:ℚ)<17280 by rwa[yd])
 have t:=ac.extra76wide (by omega) (by omega) (by omega)
 have l:=Int.cast_le (R:=ℚ).mpr (show 5*m<=17054+y by omega)
 push_cast at l
 have s:(m:ℚ)<=((17054+jH x)/5):=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 cdC 1 (ir0 hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,cdC] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
lemma epd{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 9):
 115*db+107*o<=(8)*(x 10/2)+(99)*(nJ x)+-107*(jH x)+-72*(kH x)+(56)*(x 4+x 5)+-137*(x 6)+(48)*(-32)+(36)*((x 18-x 19)/2+jH x/4)+(2)*((6*(x 18-x 19)+jH x)/8)+(2)*j+(8)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=128/\8448<=y) at row
 have p:=ac.hh
 have hh:h=32:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 cdz 2 (irX hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,cdz] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-32 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma iyX{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 10):
 14*db+12*o<=(2)*(x 10/2)+(10)*(nJ x)+-7*(kH x)+(2)*(x 4+x 5)+-19*(x 6)+(5)*(-64)+(3)*((x 18-x 19)/2+jH x/4)+(1)*((6*(x 18-x 19)+jH x)/8):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) at row
 have p:=ac.hh
 have hh:h=64:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 cdy 0 (irT hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,cdy] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-64 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
lemma fI2{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 12):
 120*db+114*p<=(6)*(x 10/2)+(108)*(nJ x)+-113*(jH x)+-75*(kH x)+(148)*(x 4+x 5)+-134*(x 6)+(50)*(-128)+(147)*((jH x-1016)/8)+(38)*((x 18-x 19)/2+jH x/4)+(2)*((6*(x 18-x 19)+jH x)/8)+(2)*j+(6)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=512/\1024<=y/\y<=3072/\8*m<=y-1016) at row
 have q:=ac.hh
 have hh:h=128:=by clear*-row q;omega
 have yd:=ac.yd
 have l:=Int.cast_le (R:=ℚ).mpr (show 8*m<=y-1016 by omega)
 push_cast at l
 have s:(m:ℚ)<=((jH x-1016)/8):=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 ccB 2 (iok hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccB] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-128 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
lemma fI3{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 14):
 117*db+107*p<=(10)*(x 10/2)+(97)*(nJ x)+-107*(jH x)+-75*(kH x)+-57*(x 6)+(50)*(-256)+(188)*1+(38)*((x 18-x 19)/2+jH x/4)+(3)*j+(10)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y) at row
 have q:=ac.hh
 have hh:h=256:=by clear*-row q;omega
 have yd:=ac.yd
 have l:=Int.cast_le (R:=ℚ).mpr (show m<=1 by omega)
 push_cast at l
 have s:(m:ℚ)<=1:=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 ccC 3 (iol hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccC] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
lemma fI4{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 15):
 37*db+33*o<=(4)*(x 10/2)+(29)*(nJ x)+-33*(jH x)+-24*(kH x)+-17*(x 6)+(16)*(-256)+(12)*((x 18-x 19)/2+jH x/4)+(1)*j+(4)*(kH x-x 14+db):=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (1024<=H/\4096<=y) at row
 have p:=ac.hh
 have hh:256<=h:=by clear*-row p;omega
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueWide6 ccE 1 (ion hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccE] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 push_cast at l n
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,l,n,bcap,refund]
def cdA:sS:=⟨0,78,-76,-48,0,-95,32,150,24,6⟩
lemma irY{h:ℤ}(height:h=16):cdA.aZE 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D L J o f I M
 rcases L with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t20:=d.t20
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have y:=M (by have:=d.sM;omega)
  have B:¬0<g:=by have:=d.sM;omega
  suffices u:0<=(78)*r+-76*e+-48*g+-95*v+(32)*D+(24)*c+(6)*x+(1)*o by
   simp only[sS.value,cdA,zero_mul,add_zero,zero_add,one_mul,if_neg B]
   linarith only[u]
  by_contra! p
  have m:(78)*r+-76*e+-48*g+-95*v+(32)*D+(24)*c+(6)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (((r-e)/2)) (-1) with q|q
  ·linarith only[t4,t5,Ma.2,q]
  ·rcases t15 with t|t
   ·rcases t22 with j|j|j
    ·rcases t16 with l|l
     ·linarith only[t5,t9,t10,Ma.1,sM.2,f,m,q,j,l]
     ·rcases le_or_gt (((r-e)/2)) (0) with s|s
      ·linarith only[t4,Ma.2,l.1,s]
      ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,f,m,j,l.1,s]
    ·linarith only[t2,t4,t6,t7,t9,t10,Kz,sM.2,height,f,m,t,j]
    ·rcases t20 with l|l|l|l
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,y,m,q,j,l]
     ·linarith only[height,j,l]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,y,m,q,l]
     ·linarith only[t0,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,y,m,q,j,l]
   ·rcases t22 with j|j|j
    ·rcases t16 with l|l
     ·linarith only[t5,t9,t10,Ma.1,sM.2,f,m,q,j,l]
     ·rcases le_or_gt (((r-e)/2)) (0) with s|s
      ·linarith only[t4,Ma.2,l.1,s]
      ·linarith only[t0,t2,t9,t10,Ma.1,sM.2,f,m,j,l.1,s]
    ·linarith only[t0,t2,t4,t7,t9,t10,Kz,sM.2,height,I,m,t,j]
    ·rcases t20 with l|l|l|l
     ·linarith only[t0,t2,t4,t9,t10,Ma.1,sM.2,MW,height,y,m,q,j,l]
     ·linarith only[height,j,l]
     ·linarith only[t0,t2,t4,t9,t10,Kz,Ma.1,sM.2,MW,height,y,m,q,l]
     ·linarith only[t0,t2,t4,t9,Kz,Ma.1,sM.2,MW,height,y,m,q,j,l]
 ·have t10:=b.t10
  have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t7:=b.t7
  have t9:=b.t9
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o by
   simp only[sS.value,cdA,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! p
  have m:(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o<=-1:=by clear*-p;omega
  linarith only[t2,t7,t9,t10,Kz,sM,MW,t24,height,f,I,m]
 ·have t10:=b.t10
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t30:=d.t30
  have t4:=b.t4
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have n:=J (by have:=d.sM;omega)
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o by
   simp only[sS.value,cdA,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! p
  have m:(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (c) (42) with q|q
  ·rcases le_or_gt (r-e) (22) with t|t
   ·rcases t30 with j|j|j|j
    ·linarith only[t16,height,q,j]
    ·rcases t15 with l|l
     ·linarith only[t16,height,q,l]
     ·rcases t27 with s|s
      ·linarith only[t5,t10,MW,t16,f,m,j,l,s]
      ·linarith only[t2,t7,t10,MW,t16,f,I,m,j,l,s]
    ·linarith only[t2,t7,t8,t9,t10,sM,t24.2,t25,height,f,n,m,t,j]
    ·linarith only[t2,t9,t10,sM,t25,height,f,n,m,t,j]
   ·linarith only[t2,t9,t10,MW,t16,t25,height,f,n,m,t]
  ·rcases t26 with t|t
   ·rcases le_or_gt (w-g) (-65) with j|j
    ·rcases le_or_gt (((r-e)/2)) (-1) with l|l
     ·linarith only[t4,t5,Ma.2,l]
     ·rcases t17 with s|s|s
      ·linarith only[t5,t10,Ma.1,MW,t16,f,m,t,l,s]
      ·linarith only[t5,t10,Ma.1,MW,height,f,m,q,t,l,s]
      ·linarith only[t2,t5,t10,sM,MW,t25,height,f,n,m,s]
    ·linarith only[t5,t7,t10,sM,MW,t24.2,height,f,n,m,q,t,j]
   ·linarith only[t2,t10,MW,t16,t25,height,f,n,m,q,t]
 ·have t1:=b.t1
  have t10:=b.t10
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t4:=b.t4
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have n:=J (by have:=d.sM;omega)
  have B:0<g:=by have:=d.sM;omega
  suffices u:0<=(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o by
   simp only[sS.value,cdA,zero_mul,add_zero,zero_add,one_mul,if_pos B]
   linarith only[u]
  by_contra! p
  have m:(78)*r+-76*e+-48*g+-95*v+(32)*D+(150)*e+(24)*c+(6)*x+(1)*o<=-1:=by clear*-p;omega
  rcases le_or_gt (c) (10) with q|q
  ·rcases le_or_gt (r) (42) with t|t
   ·linarith only[t1,t2,t8,sM,t24.1,t25,height,t]
   ·rcases t18 with j|j|j|j
    ·linarith only[t16,height,q,j]
    ·linarith only[t3,t8,t9,t10,t24.1,t25,t26,f,n,m,t,j]
    ·rcases le_or_gt (r-w) (-40) with l|l
     ·linarith only[t1,t2,t7,t8,sM,t24.1,height,j,l]
     ·rcases le_or_gt (r-e) (43) with s|s
      ·linarith only[t4,t8,sM,t24.1,height,l,s]
      ·rcases t15 with G|G
       ·linarith only[t16,height,q,G]
       ·rcases le_or_gt (2*k-w) (-3) with K|K
        ·linarith only[t1,t7,t10,Kz,t16,height,f,n,m,s,G,K]
        ·rcases le_or_gt (i) (0) with H|H
         ·rcases le_or_gt (k-r+w) (77) with E|E
          ·linarith only[t7,t8,t9,t10,Kz,sM,MW,t24.1,height,f,n,m,H,E]
          ·rcases le_or_gt (((r-e)/2)) (22) with z|z
           ·rcases le_or_gt (r-w) (-39) with A|A
            ·linarith only[t1,t7,t8,sM,t24.1,height,j,H,A]
            ·rcases t27 with C|C
             ·linarith only[t8,t9,t10,Kz,Ma.2,sM,t24.1,height,f,m,z,A,C]
             ·linarith only[t7,t9,t10,Kz,Ma.2,sM,t24.1,height,f,m,j,H,z,A,C.1]
           ·linarith only[t3,t10,Kz,Ma.1,MW,t16,height,f,m,G,z]
         ·linarith only[t2,t10,Kz,t16,height,f,n,m,s,G,H]
    ·linarith only[t3,t8,t9,t10,Kz,t16,t24.1,t25,t26,I,n,m,t,j]
  ·linarith only[t1,t3,t8,t10,Kz,sM,t24.1,t25,height,f,n,m,q]
lemma iyY{x:ℕ→ℚ}{db p j:ℚ}(f:asq x db p j 4)(u:8192<jH x):
 78*db+78*p<=(78)*(nJ x)+-76*(jH x)+-48*(kH x)+-95*(x 6)+(32)*(-16)+(150)*((262144+33*jH x)/128)+(24)*((x 18-x 19)/2+jH x/4)+(6)*((6*(x 18-x 19)+jH x)/8)+(1)*j:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) at row
 have q:=ac.hh
 have hh:h=16:=by clear*-row q;omega
 have yd:=ac.yd
 have A:8192<y:=by exact_mod_cast (show (8192:ℚ)<(y:ℚ) by rwa[yd])
 have t:=ac.cap64b79 (by omega) (by omega) (by omega)
 have l:=Int.cast_le (R:=ℚ).mpr (show 128*m<=262144+33*y by omega)
 push_cast at l
 have s:(m:ℚ)<=((262144+33*jH x)/128):=by linarith only[l,yd]
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,dn,bcap,refund,pay⟩:=
  ac.dueG9 cdA 1 (irY hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,cdA] at pay
 have n:=Int.cast_le (R:=ℚ).mpr pay
 have o:=Int.cast_le (R:=ℚ).mpr (show d<=-16 by omega)
 push_cast at n o
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,n,o,bcap,refund,s]
def ccD:sS:=⟨0,471,-471,-283,0,-507,189,940,141,0⟩
lemma iom{h:ℤ}(height:h=256):ccD.aWR 10 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D C n f z E
 rcases C with ⟨b,d|d|d|d⟩
 ·have t0:=b.t0
  have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t2:=b.t2
  have t21:=d.t21
  have t22:=d.t22
  have t4:=b.t4
  have t5:=b.t5
  have t6:=b.t6
  have t7:=b.t7
  have t9:=b.t9
  have y:=E (by have:=d.sM;omega)
  have A:¬0<g:=by have:=d.sM;omega
  suffices t:0<=(471)*r+-471*e+-283*g+-507*v+(189)*D+(141)*c+(10)*n by
   simp only[sS.value,ccD,zero_mul,add_zero,zero_add,one_mul,if_neg A]
   linarith only[t]
  by_contra! q
  have j:(471)*r+-471*e+-283*g+-507*v+(189)*D+(141)*c+(10)*n<=-1:=by clear*-q;omega
  rcases t15 with o|o
  ·rcases t22 with l|l|l
   ·rcases le_or_gt (((r-e)/2)) (-1) with m|m
    ·linarith only[t4,t5,Ma.2,m]
    ·rcases t16 with p|p
     ·linarith only[t9,Ma.1,sM.2,f,j,l,m,p]
     ·rcases t21 with s|s|s
      ·linarith only[t2,t4,t6,t7,t9,sM.2,height,f,j,o,l,s]
      ·linarith only[t2,t4,t9,sM.2,MW,height,y,j,l,p.1,p.2,s]
      ·rcases le_or_gt (((r-e)/2)) (0) with u|u
       ·linarith only[t4,Ma.2,p.1,u]
       ·linarith only[t0,t2,t9,Ma.1,sM.2,f,j,l,u]
   ·linarith only[t2,t4,t6,t7,t9,Kz,sM.2,height,f,j,o,l]
   ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,y,j,l]
  ·rcases t22 with l|l|l
   ·rcases le_or_gt (((r-e)/2)) (-1) with m|m
    ·linarith only[t4,t5,Ma.2,m]
    ·rcases t16 with p|p
     ·linarith only[t9,Ma.1,sM.2,f,j,l,m,p]
     ·rcases t21 with s|s|s
      ·linarith only[t2,t4,t7,t9,sM.2,height,f,z,j,o,l,s]
      ·linarith only[t2,t4,t9,sM.2,MW,height,y,j,l,p.1,p.2,s]
      ·rcases le_or_gt (((r-e)/2)) (0) with u|u
       ·linarith only[t4,Ma.2,p.1,u]
       ·linarith only[t0,t2,t9,Ma.1,sM.2,f,j,l,u]
   ·linarith only[t2,t4,t7,t9,Kz,sM.2,height,f,z,j,o,l]
   ·linarith only[t1,t2,t4,t5,t9,Kz,sM.2,MW,height,y,j,l]
 ·have Kz:=b.Kz
  have sM:=d.sM
  have MW:=d.MW
  have t2:=b.t2
  have t24:=d.t24
  have t7:=b.t7
  have t9:=b.t9
  have A:0<g:=by have:=d.sM;omega
  suffices t:0<=(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n by
   simp only[sS.value,ccD,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[t]
  by_contra! q
  have j:(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n<=-1:=by clear*-q;omega
  linarith only[t2,t7,t9,Kz,sM,MW,t24,height,f,z,j]
 ·have t1:=b.t1
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t17:=d.t17
  have t2:=b.t2
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t30:=d.t30
  have t5:=b.t5
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have A:0<g:=by have:=d.sM;omega
  suffices t:0<=(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n by
   simp only[sS.value,ccD,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[t]
  by_contra! q
  have j:(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n<=-1:=by clear*-q;omega
  rcases t30 with o|o|o|o
  ·rcases t17 with l|l|l
   ·rcases t26 with m|m
    ·rcases t27 with p|p
     ·linarith only[t5,MW,t16,f,j,l,m,p]
     ·linarith only[t2,t7,MW,t16,f,z,j,l,m,p]
    ·linarith only[t2,t3,MW,t16,t25,height,f,j,l,m]
   ·linarith only[height,o,l]
   ·linarith only[t2,t3,t5,MW,t25,height,f,j,o,l]
  ·rcases t15 with l|l
   ·rcases t17 with m|m|m
    ·rcases t26 with p|p
     ·rcases t27 with s|s
      ·linarith only[t5,MW,t16,f,j,m,p,s]
      ·linarith only[t2,t7,MW,t16,f,z,j,m,p,s]
     ·linarith only[t2,t3,MW,t16,t25,height,f,j,m,p]
    ·linarith only[height,l,m]
    ·linarith only[t2,t3,t5,MW,t25,height,f,j,l,m]
   ·linarith only[t2,t5,t7,MW,t16,height,f,z,j,o,l]
  ·linarith only[t1,t2,t3,t7,t8,t9,sM,t24.2,t25,height,f,j,o]
  ·linarith only[t2,t3,t9,sM,MW,t25,height,f,j,o]
 ·have t1:=b.t1
  have Kz:=b.Kz
  have Ma:=b.Ma
  have sM:=d.sM
  have MW:=d.MW
  have t15:=d.t15
  have t16:=d.t16
  have t18:=d.t18
  have t2:=b.t2
  have t23:=d.t23
  have t24:=d.t24
  have t25:=d.t25
  have t26:=d.t26
  have t27:=d.t27
  have t3:=b.t3
  have t7:=b.t7
  have t8:=b.t8
  have t9:=b.t9
  have A:0<g:=by have:=d.sM;omega
  suffices t:0<=(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n by
   simp only[sS.value,ccD,zero_mul,add_zero,zero_add,one_mul,if_pos A]
   linarith only[t]
  by_contra! q
  have j:(471)*r+-471*e+-283*g+-507*v+(189)*D+(940)*e+(141)*c+(10)*n<=-1:=by clear*-q;omega
  rcases t18 with o|o|o|o
  ·linarith only[t2,t3,t8,Kz,t16,t24.1,t25,t26,height,f,j,o]
  ·linarith only[t2,t3,t8,t9,sM,t24.1,t25,t26,height,f,j,o]
  ·rcases le_or_gt (r-g) (-308) with l|l
   ·linarith only[t1,t2,t7,t8,sM,t24.1,height,o,l]
   ·rcases t23 with m|m|m|m
    ·linarith only[t2,t3,t7,t8,Kz,t16,t24.1,height,f,j,o,l,m]
    ·linarith only[t2,t8,t9,sM,MW,t24.1,t25,height,f,j,l,m]
    ·linarith only[t1,t2,t3,t7,t8,t9,Kz,sM,t24.1,height,f,j,m]
    ·rcases t15 with p|p
     ·linarith only[t2,t3,t7,t8,Kz,t16,t24.1,height,f,j,o,l,p]
     ·rcases le_or_gt (((r-e)/2)) (358) with s|s
      ·rcases t27 with u|u
       ·linarith only[t9,Kz,Ma.2,sM,height,f,j,l,s,u]
       ·rcases le_or_gt (i) (0) with B|B
        ·linarith only[t1,t7,t9,Kz,Ma.2,sM,t24.1,height,f,j,o,s,u.1,B]
        ·linarith only[t2,t9,Kz,Ma.2,sM,height,f,j,l,s,B]
      ·linarith only[t3,Kz,Ma.1,MW,t16,height,f,j,p,s]
  ·linarith only[t1,t2,t3,t8,t9,Kz,t16,t24.1,t26,height,z,j,o]
lemma irQ{x:ℕ→ℚ}{db o j:ℚ}(f:asq x db o j 15)
 (t:6144<=jH x)(q:jH x<8192):
 471*db+471*o<=471*nJ x+-471*jH x+-283*kH x+-507*(x 6)+189*(-256)+940*196+141*2048+10*j:=by
 obtain⟨h,H,y,m,b0,t0,rfl,rfl,ac,row⟩:=f
 change 1024<=H/\4096<=y at row
 rw[<-ac.yd] at t q
 obtain⟨hh,mm,rate⟩:=(ac.tall6 row.1 row.2).2 (by exact_mod_cast t) (by exact_mod_cast q)
 obtain⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,Oo,cz,dn,bcap,refund,pay⟩:=
  rate ccD 10 (iom hh)
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=Oo
 simp only[sS.GO,ccD] at pay
 have l:=Int.cast_le (R:=ℚ).mpr pay
 have n:=Int.cast_le (R:=ℚ).mpr (show d<=-256 by omega)
 have s:=Int.cast_le (R:=ℚ).mpr mm
 have p:=Int.cast_le (R:=ℚ).mpr cz
 push_cast at l n s p
 linarith only[iv,ir,ie,ig,l,n,refund,s,p]
