import ProximityPrize.SubmissionBinaryLower.ExtraEdge74
import ProximityPrize.SubmissionBinaryLower.Edge73row15_93
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row5_72345
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.Edge73row6_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.Edge73row11_94
import ProximityPrize.SubmissionBinaryLower.Edge73row10_51
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h fund:ℤ}
def Q75E1150 : EdgeRate70 :=⟨1,5002,-4999,-3073,4754,-9999,2049,4753,1538,415⟩
private theorem Q75E1150x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t16,t21,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t12,t13,t16,t2,t21,t22,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh4,t0,t10,t12,t13,t14,t16,t20,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t12,t13,t16,t2,t20,t22,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh7,t12,t19,t4]
       ·linarith only[bad,floor,height,hh7,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,height,pos,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh7,t12,t16,t4]
       ·linarith only[bad,floor,height,hh7,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t16,t21,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t12,t13,t16,t2,t21,t22,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh4,t0,t10,t12,t13,t14,t16,t20,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t12,t13,t16,t2,t20,t22,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,floor,height,hh6,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh7,t12,t19,t4]
       ·linarith only[bad,floor,height,hh7,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,height,pos,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh7,t12,t16,t4]
       ·linarith only[bad,floor,height,hh7,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
private theorem Q75E1150x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t6,t9]
private theorem Q75E1150x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t27|t27:=t27
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t16,t17,t24,t25,t27,t5,t7]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t27,t4]
      ·linarith only[bad,height,hh6,pos,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
   ·linarith only[bad,height,pos,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,height,pos,t0,t10,t14,t17,t24,t25,t30,t4,t5,t7]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,height,hh2,pos,t0,t10,t12,t16,t17,t24,t25,t27,t5,t7]
     ·linarith only[height,t15,t17]
     ·linarith only[bad,height,pos,t0,t10,t15,t17,t24,t25,t27,t4,t5,t7]
    ·linarith only[bad,height,hh2,pos,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh4,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t26|t26:=t26
       ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
       ·linarith only[bad,height,pos,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
      ·linarith only[height,t15,t17]
      ·linarith only[bad,height,pos,t0,t10,t15,t17,t2,t24,t25,t27,t4,t7]
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t15,t16,t2,t24,t30,t7]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t24,t25,t30,t4,t7,t8,t9]
 ·linarith only[bad,height,pos,t10,t13,t14,t2,t24,t25,t30,t4,t7,t9]
private theorem Q75E1150x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,height,t0,t10,t11,t16,t18,t2,t24,t25,t4,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t2,t24,t25,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (12:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·obtain hh4|hh4:=lt_or_ge i (1:ℤ)
    ·linarith only[height,hh2,hh3,hh4,t1,t12,t13,t18,t24,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t16,t18,t2,t23,t24,t7,t8]
     ·linarith only[bad,height,hh3,hh4,pos,t10,t13,t14,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,height,hh3,hh4,pos,t10,t11,t13,t2,t23,t24,t7,t8,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (11:ℤ)
      ·linarith only[height,hh3,hh6,t1,t12,t13,t18,t2,t24,t7,t8]
      ·obtain t15|t15:=t15
       ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t15,t16,t18,t2,t24,t7,t8]
       ·linarith only[bad,height,hh3,hh4,hh6,pos,t10,t11,t12,t14,t15,t16,t23,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (11:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,pos,t10,t11,t12,t16,t18,t2,t23,t24,t4,t7,t8]
     ·linarith only[bad,hh4,pos,t0,t10,t12,t14,t2,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t2,t23,t24,t4,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[bad,height,hh2,pos,t10,t11,t12,t15,t16,t18,t2,t24,t4,t7,t8]
       ·linarith only[bad,height,hh3,hh4,pos,t0,t10,t11,t12,t15,t16,t23,t27,t7]
      ·obtain hh7|hh7:=lt_or_ge i (1:ℤ)
       ·linarith only[bad,height,hh2,hh7,pos,t10,t11,t12,t13,t18,t24,t27,t4,t7,t9]
       ·linarith only[bad,height,hh3,hh4,hh7,pos,t10,t11,t12,t16,t18,t2,t24,t27,t7]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,floor,height,t0,t10,t11,t16,t18,t2,t23,t24,t4,t7,t8]
   ·linarith only[bad,height,hh2,pos,t0,t10,t12,t14,t16,t18,t2,t23,t24,t7,t8]
   ·linarith only[bad,floor,height,t0,t10,t11,t13,t2,t23,t24,t4,t7,t8,t9]
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t16,t18,t24,t27,t7,t8]
    ·obtain t15|t15:=t15
     ·linarith only[bad,floor,height,t0,t10,t11,t15,t16,t18,t2,t24,t27,t4,t7]
     ·linarith only[bad,floor,height,hh2,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t4,t8,t9]
theorem Q75E1150good (height:h=8):Q75E1150.Good72 105 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1150x0 base cur height pos floor
 ·exact Q75E1150x1 base cur height pos floor
 ·exact Q75E1150x2 base cur height pos floor
 ·exact Q75E1150x3 base cur height pos floor

def Q75E1188 : EdgeRate70 :=⟨1,891846,-891843,-525550,833787,-999999,350367,1,262776,70961⟩
private theorem Q75E1188x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t16,t21,t22,t4,t9]
     ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh4,t0,t10,t12,t13,t14,t16,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,height,pos,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t16,t21,t22,t4,t9]
     ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh4,t0,t10,t12,t13,t14,t16,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,height,pos,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
private theorem Q75E1188x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t6,t7,t9]
private theorem Q75E1188x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t27|t27:=t27
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t16,t17,t24,t25,t26,t27,t7]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t27,t4]
      ·linarith only[bad,height,hh6,pos,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
   ·linarith only[bad,height,pos,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,height,pos,t0,t10,t17,t2,t24,t25,t30,t4,t5,t7]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,height,hh2,pos,t0,t10,t12,t16,t17,t24,t25,t26,t27,t7]
      ·linarith only[bad,height,pos,t10,t16,t17,t2,t24,t25,t26,t27,t4,t7]
     ·linarith only[height,t15,t17]
     ·linarith only[bad,height,pos,t0,t10,t15,t17,t24,t25,t27,t4,t5,t7]
    ·linarith only[bad,height,hh2,pos,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh4,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t26|t26:=t26
       ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t16,t17,t24,t26,t4,t7]
       ·linarith only[bad,height,pos,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
      ·linarith only[height,t15,t17]
      ·linarith only[bad,floor,height,t0,t10,t15,t17,t2,t24,t25,t27,t4,t7]
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t15,t16,t24,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
 ·linarith only[bad,height,pos,t10,t13,t14,t2,t24,t25,t30,t4,t7,t9]
private theorem Q75E1188x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t16,t18,t24,t25,t26,t4,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (11:ℤ)
  ·linarith only[height,hh2,t1,t12,t13,t18,t2,t24,t4,t7,t8]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,pos,t0,t10,t11,t15,t16,t18,t24,t27,t4,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t15,t16,t18,t24,t27,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (12:ℤ)
    ·linarith only[bad,height,hh4,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t7,t9]
    ·linarith only[bad,height,hh4,pos,t0,t10,t11,t12,t16,t18,t2,t24,t27,t4,t7]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t4,t8,t9]
theorem Q75E1188good (height:h=8):Q75E1188.Good72 17740 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1188x0 base cur height pos floor
 ·exact Q75E1188x1 base cur height pos floor
 ·exact Q75E1188x2 base cur height pos floor
 ·exact Q75E1188x3 base cur height pos floor

def Q75E1089 : EdgeRate70 :=⟨727,4642,-5362,-3264,6856,-6488,2177,10001,1633,364⟩
private theorem Q75E1089x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t21|t21|t21:=t21
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
   ·linarith only[bad,height,hh2,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,hh6,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh2,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[t16,t19]
    ·linarith only[bad,t10,t13,t14,t19,t2,t21,t22,t4,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh2,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t10,t12,t13,t19,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·obtain t16|t16:=t16
   ·linarith only[bad,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
   ·linarith only[bad,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,height,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,height,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,height,hh6,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,height,hh6,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
private theorem Q75E1089x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 linarith only[bad,height,t0,t10,t11,t13,t14,t2,t24,t6,t9]
private theorem Q75E1089x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
   ·linarith only[height,t15,t17]
   ·linarith only[bad,height,t0,t10,t14,t15,t17,t2,t24,t25,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
   ·linarith only[bad,height,t0,t10,t14,t15,t16,t2,t24,t27,t30,t7]
 ·linarith only[bad,height,t0,t10,t13,t14,t24,t25,t3,t30,t7,t8,t9]
 ·linarith only[bad,height,t0,t10,t13,t14,t24,t25,t30,t4,t7,t9]
private theorem Q75E1089x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,t0,t10,t11,t16,t18,t24,t25,t26,t3,t7,t8]
 ·linarith only[bad,height,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (22:ℤ)
  ·linarith only[bad,height,hh2,t1,t10,t11,t12,t13,t18,t24,t4,t7,t8,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (23:ℤ)
   ·obtain hh4|hh4:=lt_or_ge e (1:ℤ)
    ·linarith only[height,hh3,hh4,t1,t12,t13,t18,t2,t24,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh3,t0,t1,t10,t11,t12,t16,t18,t23,t24,t7,t8]
     ·linarith only[bad,hh2,hh4,t0,t10,t12,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,height,hh4,t0,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[bad,height,hh3,t0,t1,t10,t11,t12,t15,t16,t18,t24,t7,t8]
       ·linarith only[bad,height,hh2,hh4,t0,t10,t11,t12,t15,t16,t23,t27,t7]
      ·linarith only[bad,height,hh3,hh4,t0,t10,t11,t12,t13,t18,t24,t27,t7,t9]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,height,t0,t10,t11,t14,t16,t18,t23,t24,t3,t7,t8]
    ·linarith only[bad,height,hh3,t0,t10,t12,t14,t18,t23,t24,t3,t7,t8,t9]
    ·linarith only[bad,height,t0,t10,t11,t13,t14,t23,t24,t3,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,height,t0,t10,t11,t14,t15,t16,t18,t24,t3,t7,t8]
     ·linarith only[bad,height,hh3,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,height,t0,t10,t11,t16,t18,t24,t25,t26,t3,t8,t9]
theorem Q75E1089good (height:h=16):Q75E1089.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1089x0 base cur height pos floor
 ·exact Q75E1089x1 base cur height pos floor
 ·exact Q75E1089x2 base cur height pos floor
 ·exact Q75E1089x3 base cur height pos floor

def Q75E532 : EdgeRate70 :=⟨1,5002,-4999,-3079,4517,-6088,2054,10001,1541,377⟩
private theorem Q75E532x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E532x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,pos,t0,t10,t11,t13,t14,t24,t6,t7,t9]
private theorem Q75E532x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,pos,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
   ·linarith only[height,t15,t17]
   ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t2,t24,t25,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t24,t25,t3,t30,t7,t8,t9]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E532x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t16,t18,t24,t25,t26,t3,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (23:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·linarith only[height,hh2,hh3,t1,t12,t13,t18,t2,t24,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (22:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t16,t18,t2,t23,t24,t7,t8]
     ·linarith only[bad,hh3,hh4,pos,t0,t10,t12,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,height,hh3,pos,t0,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t15,t16,t18,t2,t24,t7,t8]
       ·linarith only[bad,height,hh3,hh4,pos,t0,t10,t11,t12,t15,t16,t23,t27,t7]
      ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t13,t18,t2,t24,t27,t7,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t23,t24,t3,t7,t8]
   ·linarith only[bad,height,hh2,pos,t0,t10,t12,t14,t18,t23,t24,t3,t7,t8,t9]
   ·linarith only[bad,height,pos,t0,t10,t11,t13,t14,t23,t24,t3,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,pos,t0,t10,t11,t14,t15,t16,t18,t24,t3,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
theorem Q75E532good (height:h=16):Q75E532.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E532x0 base cur height pos floor
 ·exact Q75E532x1 base cur height pos floor
 ·exact Q75E532x2 base cur height pos floor
 ·exact Q75E532x3 base cur height pos floor

def Q75E572 : EdgeRate70 :=⟨1,5002,-4999,-3079,4509,-6095,2054,10001,1541,377⟩
private theorem Q75E572x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E572x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,pos,t0,t10,t11,t13,t14,t24,t6,t7,t9]
private theorem Q75E572x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,pos,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
   ·linarith only[height,t15,t17]
   ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t2,t24,t25,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t24,t25,t3,t30,t7,t8,t9]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E572x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t16,t18,t24,t25,t26,t3,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (23:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·linarith only[height,hh2,hh3,t1,t12,t13,t18,t2,t24,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (22:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t16,t18,t2,t23,t24,t7,t8]
     ·linarith only[bad,hh3,hh4,pos,t0,t10,t12,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,height,hh3,pos,t0,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t15,t16,t18,t2,t24,t7,t8]
       ·linarith only[bad,height,hh3,hh4,pos,t0,t10,t11,t12,t15,t16,t23,t27,t7]
      ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t13,t18,t2,t24,t27,t7,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t23,t24,t3,t7,t8]
   ·linarith only[bad,height,hh2,pos,t0,t10,t12,t14,t18,t23,t24,t3,t7,t8,t9]
   ·linarith only[bad,height,pos,t0,t10,t11,t13,t14,t23,t24,t3,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,pos,t0,t10,t11,t14,t15,t16,t18,t24,t3,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
theorem Q75E572good (height:h=16):Q75E572.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E572x0 base cur height pos floor
 ·exact Q75E572x1 base cur height pos floor
 ·exact Q75E572x2 base cur height pos floor
 ·exact Q75E572x3 base cur height pos floor

def Q75E614 : EdgeRate70 :=⟨2088,498961,-501043,-308566,455142,-610751,205711,1000001,154284,37515⟩
private theorem Q75E614x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,pos,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,hh3,pos,t10,t12,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,pos,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,hh3,pos,t10,t12,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E614x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,pos,t0,t10,t11,t13,t14,t24,t6,t7,t9]
private theorem Q75E614x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,pos,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
   ·linarith only[height,t15,t17]
   ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t2,t24,t25,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t24,t25,t3,t30,t7,t8,t9]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E614x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t16,t18,t24,t25,t26,t3,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (23:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·linarith only[height,hh2,hh3,t1,t12,t13,t18,t2,t24,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (22:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,hh3,pos,t10,t11,t12,t16,t18,t2,t23,t24,t7,t8]
     ·linarith only[bad,hh3,hh4,pos,t0,t10,t12,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,height,hh3,pos,t0,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain hh6|hh6:=lt_or_ge k (42:ℤ)
      ·linarith only[bad,height,hh3,hh4,hh6,pos,t10,t11,t12,t16,t2,t23,t24,t7,t8]
      ·obtain t27|t27:=t27
       ·linarith only[bad,height,hh3,hh4,hh6,pos,t0,t10,t11,t12,t18,t24,t27,t8,t9]
       ·linarith only[bad,height,hh2,hh6,pos,t10,t11,t12,t13,t18,t2,t24,t27,t7,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t23,t24,t3,t7,t8]
   ·linarith only[bad,height,hh2,pos,t0,t10,t12,t14,t18,t23,t24,t3,t7,t8,t9]
   ·linarith only[bad,height,pos,t0,t10,t11,t13,t14,t23,t24,t3,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,pos,t0,t10,t11,t14,t15,t16,t18,t24,t3,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
theorem Q75E614good (height:h=16):Q75E614.Good72 9118 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E614x0 base cur height pos floor
 ·exact Q75E614x1 base cur height pos floor
 ·exact Q75E614x2 base cur height pos floor
 ·exact Q75E614x3 base cur height pos floor

def Q75E651 : EdgeRate70 :=⟨18,8000,-8010,-4853,7283,-9765,3236,10001,2428,592⟩
private theorem Q75E651x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain t15|t15:=t15
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,pos,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,hh3,pos,t10,t12,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
 ·obtain t22|t22|t22:=t22
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,pos,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,hh3,pos,t10,t12,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t16,t20,t22,t4,t5,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
   ·linarith only[height,t20,t22]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
      ·linarith only[bad,floor,height,hh4,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E651x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t7,t9]
private theorem Q75E651x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
   ·linarith only[bad,floor,height,pos,t10,t14,t16,t17,t2,t24,t25,t26,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t27|t27:=t27
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,height,pos,t0,t10,t14,t15,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t2,t24,t25,t27,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E651x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (23:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·linarith only[height,hh2,hh3,t1,t12,t13,t18,t2,t24,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (22:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,height,hh2,pos,t10,t11,t12,t16,t18,t2,t23,t24,t4,t7,t8]
     ·linarith only[bad,hh3,hh4,pos,t0,t10,t12,t14,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,floor,height,pos,t10,t11,t13,t14,t2,t23,t24,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[bad,floor,height,hh2,pos,t10,t11,t12,t15,t16,t18,t24,t27,t7,t8]
       ·linarith only[bad,height,hh3,hh4,pos,t0,t10,t11,t12,t15,t16,t23,t27,t7]
      ·linarith only[bad,height,hh2,pos,t10,t11,t12,t13,t18,t2,t24,t27,t4,t7,t9]
  ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t16,t18,t2,t24,t7,t8]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t3,t8,t9]
theorem Q75E651good (height:h=16):Q75E651.Good72 146 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E651x0 base cur height pos floor
 ·exact Q75E651x1 base cur height pos floor
 ·exact Q75E651x2 base cur height pos floor
 ·exact Q75E651x3 base cur height pos floor

def Q75E210 : EdgeRate70 :=⟨1,8229,-8226,-4957,8959,-9999,3305,10001,2480,577⟩
private theorem Q75E210x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,hh3,t0,t10,t12,t13,t14,t2,t21,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E210x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t7,t9]
private theorem Q75E210x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t27|t27:=t27
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t2,t24,t25,t27,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E210x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t3,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (45:ℤ)
  ·linarith only[bad,height,hh2,pos,t1,t10,t11,t12,t13,t18,t24,t4,t7,t8,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,floor,height,pos,t10,t11,t14,t16,t18,t2,t23,t24,t7,t8]
   ·linarith only[bad,hh2,pos,t0,t10,t12,t14,t23,t24,t25,t3,t7,t8,t9]
   ·linarith only[bad,floor,height,pos,t10,t11,t13,t14,t2,t23,t24,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,floor,height,pos,t10,t11,t14,t15,t16,t18,t2,t24,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t3,t8,t9]
theorem Q75E210good (height:h=32):Q75E210.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E210x0 base cur height pos floor
 ·exact Q75E210x1 base cur height pos floor
 ·exact Q75E210x2 base cur height pos floor
 ·exact Q75E210x3 base cur height pos floor

def Q75E249 : EdgeRate70 :=⟨0,82344,-82344,-48957,97943,-100000,32638,0,24479,5692⟩
private theorem Q75E249x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
   ·linarith only[bad,floor,height,t0,t10,t13,t14,t15,t2,t21,t22,t4,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh4,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t2,t22,t9]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
   ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh4,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t2,t22,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t19,t2,t20,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t19,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t0,t11,t13,t16,t19,t2,t20,t22,t4,t9]
private theorem Q75E249x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t7,t9]
private theorem Q75E249x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t27|t27:=t27
    ·obtain t26|t26:=t26
     ·linarith only[bad,height,hh3,pos,t0,t10,t12,t16,t17,t26,t27]
     ·linarith only[bad,height,pos,t0,t10,t16,t17,t25,t26,t27,t4]
    ·obtain t26|t26:=t26
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t27,t4]
      ·linarith only[bad,height,hh6,pos,t0,t10,t12,t16,t17,t2,t26]
     ·linarith only[bad,floor,height,t0,t10,t16,t17,t2,t25,t26,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t25,t30,t4,t5,t7]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,height,hh2,pos,t0,t10,t12,t16,t17,t26,t27]
      ·linarith only[bad,height,pos,t0,t10,t16,t17,t25,t26,t27,t4]
     ·linarith only[height,t15,t17]
     ·linarith only[bad,floor,height,t0,t10,t15,t17,t25,t27,t4,t5,t7]
    ·linarith only[bad,hh2,pos,t0,t10,t12,t15,t16,t27,t30]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh4,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t26|t26:=t26
       ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t16,t17,t26,t4]
       ·linarith only[bad,floor,height,t0,t10,t16,t17,t2,t25,t26,t4,t7]
      ·linarith only[height,t15,t17]
      ·linarith only[bad,floor,height,t0,t10,t15,t17,t2,t25,t27,t4,t7]
     ·linarith only[bad,hh4,pos,t0,t10,t12,t14,t15,t16,t30,t4]
 ·linarith only[bad,floor,height,t10,t13,t14,t2,t24,t25,t30,t4,t7,t8,t9]
 ·linarith only[bad,floor,height,t10,t13,t14,t2,t25,t30,t4,t7,t9]
private theorem Q75E249x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t16,t18,t24,t25,t26,t4,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t4,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,floor,height,pos,t10,t11,t16,t18,t23,t24,t27,t4,t7,t8]
   ·linarith only[bad,height,pos,t0,t10,t13,t23,t24,t25,t26,t4,t8,t9]
   ·linarith only[bad,floor,height,pos,t10,t11,t13,t23,t24,t27,t4,t7,t8,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (45:ℤ)
    ·linarith only[bad,height,hh4,pos,t1,t10,t11,t12,t13,t18,t24,t4,t7,t8,t9]
    ·linarith only[bad,height,hh4,pos,t0,t10,t11,t12,t16,t18,t24,t27,t4,t7,t8]
  ·linarith only[bad,height,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,height,t0,t10,t11,t16,t18,t24,t25,t26,t4,t8,t9]
theorem Q75E249good (height:h=32):Q75E249.Good72 1423 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E249x0 base cur height pos floor
 ·exact Q75E249x1 base cur height pos floor
 ·exact Q75E249x2 base cur height pos floor
 ·exact Q75E249x3 base cur height pos floor

def Q75E290 : EdgeRate70 :=⟨1,8215,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75E290x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E290x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t7,t9]
private theorem Q75E290x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
   ·linarith only[bad,floor,height,pos,t10,t14,t16,t17,t2,t24,t25,t26,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t27|t27:=t27
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t2,t24,t25,t27,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E290x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t18,t24,t25,t26,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (90:ℤ)
  ·obtain hh3|hh3:=lt_or_ge i (1:ℤ)
   ·linarith only[height,hh2,hh3,t1,t12,t13,t18,t24,t4,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge e (1:ℤ)
    ·linarith only[height,hh2,hh4,t1,t12,t13,t18,t2,t24,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,floor,height,hh2,pos,t10,t11,t12,t16,t18,t23,t24,t4,t7,t8]
     ·linarith only[bad,height,hh3,hh4,pos,t10,t13,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,floor,height,pos,t10,t11,t13,t14,t2,t23,t24,t7,t8,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (89:ℤ)
      ·linarith only[height,hh6,t1,t12,t13,t18,t2,t24,t4,t7,t8]
      ·linarith only[bad,height,hh3,hh4,hh6,pos,t10,t11,t12,t16,t18,t2,t24,t7,t8]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,floor,height,pos,t10,t11,t14,t16,t18,t2,t23,t24,t7,t8]
   ·linarith only[bad,hh2,pos,t0,t10,t12,t14,t23,t24,t25,t26,t7,t8,t9]
   ·linarith only[bad,floor,height,pos,t10,t11,t13,t14,t2,t23,t24,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,floor,height,pos,t10,t11,t14,t15,t16,t18,t2,t24,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t15,t16,t23,t3,t7]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t3,t8,t9]
theorem Q75E290good (height:h=64):Q75E290.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E290x0 base cur height pos floor
 ·exact Q75E290x1 base cur height pos floor
 ·exact Q75E290x2 base cur height pos floor
 ·exact Q75E290x3 base cur height pos floor

def Q75E850 : EdgeRate70 :=⟨1,8158,-8155,-4904,10002,-9900,3270,10001,2453,552⟩
private theorem Q75E850x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E850x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t7,t9]
private theorem Q75E850x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t27|t27:=t27
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t2,t24,t25,t27,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E850x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t18,t24,t25,t26,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (180:ℤ)
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·obtain hh4|hh4:=lt_or_ge i (1:ℤ)
    ·linarith only[height,hh2,hh3,hh4,t1,t12,t13,t18,t24,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,floor,height,hh2,hh3,pos,t10,t11,t12,t16,t18,t23,t24,t7,t8]
     ·linarith only[bad,height,hh4,pos,t10,t13,t14,t23,t24,t25,t26,t7,t8,t9]
     ·linarith only[bad,floor,height,hh4,pos,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (179:ℤ)
      ·linarith only[height,hh3,hh6,t1,t12,t13,t18,t2,t24,t7,t8]
      ·linarith only[bad,height,hh3,hh4,hh6,pos,t10,t11,t12,t14,t16,t18,t24,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (179:ℤ)
    ·linarith only[height,hh4,t1,t12,t13,t18,t2,t24,t4,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,floor,height,hh2,pos,t10,t11,t12,t16,t18,t23,t24,t4,t7,t8]
     ·linarith only[bad,hh3,hh4,pos,t0,t10,t12,t14,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,floor,height,pos,t0,t10,t11,t13,t14,t23,t24,t7,t8,t9]
     ·obtain t27|t27:=t27
      ·linarith only[bad,height,hh3,hh4,pos,t0,t10,t11,t12,t16,t18,t24,t27,t7,t8]
      ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t7,t9]
  ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t14,t16,t18,t2,t24,t7,t8]
 ·linarith only[bad,floor,height,t0,t10,t11,t14,t16,t18,t24,t25,t26,t8,t9]
theorem Q75E850good (height:h=128):Q75E850.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E850x0 base cur height pos floor
 ·exact Q75E850x1 base cur height pos floor
 ·exact Q75E850x2 base cur height pos floor
 ·exact Q75E850x3 base cur height pos floor

def Q75E887 : EdgeRate70 :=⟨1,821298,-821295,-492226,749856,-999999,328152,1,246115,55305⟩
private theorem Q75E887x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E887x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t6,t7,t9]
private theorem Q75E887x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t27|t27:=t27
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t16,t17,t24,t25,t26,t27,t7]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t27,t4]
      ·linarith only[bad,height,hh6,pos,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
   ·linarith only[bad,floor,height,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t17,t2,t24,t25,t30,t4,t5,t7]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,height,hh2,pos,t0,t10,t12,t16,t17,t24,t25,t26,t27,t7]
      ·linarith only[bad,height,pos,t10,t16,t17,t2,t24,t25,t26,t27,t4,t7]
     ·linarith only[height,t15,t17]
     ·linarith only[bad,floor,height,pos,t10,t15,t17,t24,t25,t27,t4,t5,t7]
    ·linarith only[bad,height,hh2,pos,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh4,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t26|t26:=t26
       ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t16,t17,t24,t26,t4,t7]
       ·linarith only[bad,floor,height,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
      ·linarith only[height,t15,t17]
      ·linarith only[bad,floor,height,t0,t10,t15,t17,t2,t24,t25,t27,t4,t7]
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t15,t16,t24,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
 ·linarith only[bad,floor,height,t10,t13,t14,t2,t24,t25,t30,t4,t7,t9]
private theorem Q75E887x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,height,pos,t10,t11,t16,t18,t24,t25,t26,t4,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t26,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (179:ℤ)
  ·linarith only[height,hh2,t1,t12,t13,t18,t2,t24,t4,t7,t8]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·linarith only[bad,floor,height,pos,t10,t11,t15,t16,t18,t24,t27,t4,t7,t8]
    ·linarith only[bad,height,hh2,pos,t0,t10,t11,t12,t15,t16,t18,t24,t27,t7,t8]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (180:ℤ)
    ·linarith only[bad,height,hh4,pos,t10,t11,t12,t13,t18,t2,t24,t27,t4,t7,t9]
    ·linarith only[bad,height,hh4,pos,t0,t10,t11,t12,t16,t18,t2,t24,t27,t4,t7]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t4,t8,t9]
theorem Q75E887good (height:h=128):Q75E887.Good72 13826 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E887x0 base cur height pos floor
 ·exact Q75E887x1 base cur height pos floor
 ·exact Q75E887x2 base cur height pos floor
 ·exact Q75E887x3 base cur height pos floor

def Q75E773 : EdgeRate70 :=⟨661,4342,-4999,-2971,6551,-9999,1981,10001,1487,331⟩
private theorem Q75E773x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t21|t21|t21:=t21
   ·obtain t15|t15:=t15
    ·linarith only[bad,height,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
   ·linarith only[bad,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,hh6,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh2,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[t16,t19]
    ·linarith only[bad,t10,t13,t14,t19,t2,t21,t22,t4,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh2,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t10,t12,t13,t19,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,height,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,height,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t19|t19|t19|t19:=t19
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t19,t4]
      ·linarith only[bad,height,hh6,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[t16,t19]
    ·obtain t16|t16:=t16
     ·linarith only[bad,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,height,hh6,t0,t11,t12,t13,t16,t19,t2,t20,t22,t9]
private theorem Q75E773x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 linarith only[bad,height,t0,t10,t11,t13,t14,t2,t24,t6,t9]
private theorem Q75E773x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,height,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[bad,height,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
   ·linarith only[height,t15,t17]
   ·linarith only[bad,height,t0,t10,t14,t15,t17,t2,t24,t25,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
   ·linarith only[bad,height,t0,t10,t14,t15,t16,t2,t24,t27,t30,t7]
 ·linarith only[bad,height,t0,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,height,t0,t10,t13,t14,t24,t25,t30,t4,t7,t9]
private theorem Q75E773x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,t0,t10,t13,t14,t18,t24,t25,t26,t7,t8,t9]
 ·linarith only[bad,height,t0,t10,t11,t13,t14,t18,t2,t24,t7,t8,t9]
 ·linarith only[bad,height,t0,t10,t11,t14,t16,t18,t24,t25,t26,t8,t9]
theorem Q75E773good (height:h=256):Q75E773.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E773x0 base cur height pos floor
 ·exact Q75E773x1 base cur height pos floor
 ·exact Q75E773x2 base cur height pos floor
 ·exact Q75E773x3 base cur height pos floor

def Q75E924 : EdgeRate70 :=⟨1,8223,-8220,-4932,8339,-9999,3288,10001,2468,552⟩
private theorem Q75E924x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t14,t15,t16,t22,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E924x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t7,t9]
private theorem Q75E924x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t14,t17,t2,t24,t25,t30,t5,t7]
 ·obtain t27|t27:=t27
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,pos,t10,t14,t15,t17,t24,t25,t27,t5,t7]
   ·linarith only[bad,pos,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
  ·obtain t15|t15:=t15
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t27,t7]
    ·linarith only[height,t15,t17]
    ·linarith only[bad,floor,height,t0,t10,t14,t15,t17,t2,t24,t25,t27,t7]
   ·linarith only[bad,pos,t0,t10,t14,t15,t16,t24,t27,t30,t4,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
 ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem Q75E924x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,height,pos,t0,t10,t11,t14,t16,t18,t24,t25,t26,t7,t8]
 ·linarith only[bad,height,pos,t0,t10,t13,t14,t18,t24,t25,t26,t7,t8,t9]
 ·linarith only[bad,height,pos,t0,t10,t11,t13,t14,t18,t2,t24,t7,t8,t9]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t3,t8,t9]
theorem Q75E924good (height:h=256):Q75E924.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E924x0 base cur height pos floor
 ·exact Q75E924x1 base cur height pos floor
 ·exact Q75E924x2 base cur height pos floor
 ·exact Q75E924x3 base cur height pos floor

def Q75E961 : EdgeRate70 :=⟨1,821296,-821293,-492088,749795,-999999,328144,1,246109,54996⟩
private theorem Q75E961x0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t15|t15:=t15
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,height,pos,t10,t13,t15,t2,t21,t22,t4,t6,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t21|t21|t21:=t21
    ·linarith only[bad,floor,height,t0,t10,t13,t15,t2,t21,t22,t4,t7,t9]
    ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t21,t22,t4,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh3,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) (1:ℤ)
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,pos,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
  ·linarith only[bad,floor,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,floor,height,t0,t10,t13,t14,t2,t20,t22,t4,t5,t9]
  ·linarith only[height,t20,t22]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[bad,floor,height,t10,t11,t13,t14,t16,t19,t2,t20,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
    ·linarith only[bad,floor,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) (0:ℤ)
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t19|t19|t19|t19:=t19
     ·linarith only[bad,floor,height,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
     ·linarith only[bad,floor,height,t11,t13,t14,t16,t19,t2,t20,t22,t4,t9]
     ·linarith only[bad,floor,height,hh3,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
    ·linarith only[bad,floor,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem Q75E961x1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t6,t7,t9]
private theorem Q75E961x2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t26|t26:=t26
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (0:ℤ)
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t27|t27:=t27
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t16,t17,t24,t25,t26,t27,t7]
     ·linarith only[bad,height,pos,t0,t10,t16,t17,t2,t24,t26,t27,t4,t7]
   ·linarith only[bad,floor,height,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
  ·linarith only[height,t17,t30]
  ·linarith only[bad,floor,height,t0,t10,t17,t2,t24,t25,t30,t4,t5,t7]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,height,hh2,pos,t0,t10,t12,t16,t17,t24,t25,t27,t4,t7]
     ·linarith only[height,t15,t17]
     ·linarith only[bad,floor,height,pos,t10,t15,t17,t24,t25,t27,t4,t5,t7]
    ·linarith only[bad,height,hh2,pos,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh4,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,height,hh4,pos,t0,t10,t12,t16,t17,t2,t24,t25,t4,t7]
      ·linarith only[height,t15,t17]
      ·linarith only[bad,floor,height,t10,t14,t15,t17,t2,t24,t25,t27,t4,t7]
     ·linarith only[bad,height,hh4,pos,t0,t10,t12,t14,t15,t16,t2,t24,t30,t7]
 ·linarith only[bad,floor,height,pos,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
 ·linarith only[bad,floor,height,t10,t13,t14,t2,t24,t25,t30,t4,t7,t9]
private theorem Q75E961x3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have bad:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,height,pos,t10,t11,t16,t18,t24,t25,t26,t4,t7,t8]
 ·linarith only[bad,floor,height,pos,t10,t13,t18,t24,t25,t26,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) (358:ℤ)
  ·linarith only[height,hh2,t1,t12,t13,t18,t2,t24,t4,t7,t8]
  ·obtain hh3|hh3:=lt_or_ge e (1:ℤ)
   ·linarith only[bad,height,hh3,pos,t0,t10,t11,t13,t14,t18,t24,t7,t8,t9]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,floor,height,pos,t10,t11,t16,t18,t2,t23,t24,t4,t7,t8]
    ·linarith only[bad,floor,hh2,pos,t10,t12,t23,t24,t25,t26,t4,t7,t8,t9]
    ·linarith only[bad,floor,height,pos,t10,t11,t13,t2,t23,t24,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain hh6|hh6:=lt_or_ge k (666:ℤ)
      ·linarith only[bad,hh2,hh6,pos,t1,t10,t11,t12,t13,t2,t24,t4,t7,t8,t9]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) (359:ℤ)
       ·linarith only[bad,hh6,hh7,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
       ·obtain hh8|hh8:=lt_or_ge k (668:ℤ)
        ·linarith only[bad,hh7,hh8,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9]
        ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) (360:ℤ)
         ·linarith only[bad,hh8,hh9,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
         ·obtain hh10|hh10:=lt_or_ge k (670:ℤ)
          ·linarith only[bad,hh10,hh9,pos,t10,t11,t12,t13,t18,t24,t27,t4,t7,t8,t9]
          ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) (361:ℤ)
           ·linarith only[bad,hh10,hh11,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
           ·obtain hh12|hh12:=lt_or_ge k (672:ℤ)
            ·linarith only[bad,hh11,hh12,pos,t10,t11,t12,t13,t18,t24,t27,t4,t7,t8,t9]
            ·obtain hh13|hh13:=lt_or_ge ((r-e)/2) (362:ℤ)
             ·linarith only[bad,hh12,hh13,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
             ·obtain hh14|hh14:=lt_or_ge k (674:ℤ)
              ·linarith only[bad,hh13,hh14,pos,t10,t11,t12,t13,t18,t24,t27,t4,t7,t8,t9]
              ·obtain hh15|hh15:=lt_or_ge ((r-e)/2) (363:ℤ)
               ·linarith only[bad,hh14,hh15,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
               ·obtain hh16|hh16:=lt_or_ge k (676:ℤ)
                ·linarith only[bad,hh15,hh16,pos,t10,t11,t12,t13,t18,t24,t27,t4,t7,t8,t9]
                ·obtain hh17|hh17:=lt_or_ge ((r-e)/2) (364:ℤ)
                 ·linarith only[bad,hh16,hh17,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
                 ·obtain hh18|hh18:=lt_or_ge k (677:ℤ)
                  ·linarith only[bad,hh17,hh18,pos,t1,t10,t11,t12,t13,t2,t24,t4,t7,t8,t9]
                  ·obtain hh19|hh19:=lt_or_ge ((r-e)/2) (365:ℤ)
                   ·linarith only[bad,hh18,hh19,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
                   ·obtain hh20|hh20:=lt_or_ge k (679:ℤ)
                    ·linarith only[bad,hh19,hh20,pos,t1,t10,t11,t12,t13,t2,t24,t4,t7,t8,t9]
                    ·obtain hh21|hh21:=lt_or_ge ((r-e)/2) (366:ℤ)
                     ·linarith only[bad,hh20,hh21,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
                     ·obtain hh22|hh22:=lt_or_ge k (681:ℤ)
                      ·linarith only[bad,hh21,hh22,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9]
                      ·obtain hh23|hh23:=lt_or_ge ((r-e)/2) (367:ℤ)
                       ·linarith only[bad,hh22,hh23,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t8,t9]
                       ·linarith only[bad,hh23,pos,t0,t10,t11,t12,t13,t18,t24,t27,t4,t7,t8,t9]
     ·linarith only[bad,height,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,height,t10,t11,t16,t18,t2,t24,t25,t26,t4,t8,t9]
theorem Q75E961good (height:256≤h):Q75E961.Good72 13749 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E961x0 base cur height pos floor
 ·exact Q75E961x1 base cur height pos floor
 ·exact Q75E961x2 base cur height pos floor
 ·exact Q75E961x3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8j {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (uB9K (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (uB74 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8q {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):up6 x db dp fund:=by
 have ext74:=uCCV ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (uB9R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1150 105 (Q75E1150good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1150] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (uBUT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (uBUS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8r {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)):up6 x db dp fund:=by
 have ext74:=uCCb ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (uB9S (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1188 17740 (Q75E1188good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1188] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8s {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ y≤2560)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (uB9T (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left;refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 20*m≤40+11*y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1089 0 (Q75E1089good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1089] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70

section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8m {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):up6 x db dp fund:=by
 have ext74:=uCCY ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (uB9N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E850 138 (Q75E850good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E850] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (uB8I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (uBUN (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (uB9j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8n {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCZ ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (uB9O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E887 13826 (Q75E887good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E887] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (uB9o (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8o {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):up6 x db dp fund:=by
 have ext74:=uCCa ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (uB9P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E773 0 (Q75E773good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E773] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E924 138 (Q75E924good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E924] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (uBUO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (uB9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8p {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (uB9Q (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E961 13749 (Q75E961good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E961] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (uB8N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (uBUP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (uBUQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (uBUR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70

section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8t {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)):up6 x db dp fund:=by
 have ext74:=uCCc ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (uB9U (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E532 94 (Q75E532good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E532] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8u {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)):up6 x db dp fund:=by
 have ext74:=uCCd ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (uB9V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E572 94 (Q75E572good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E572] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8v {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)):up6 x db dp fund:=by
 have ext74:=uCCe ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (uB9W (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E614 9118 (Q75E614good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E614] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (uB9y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8w {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)):up6 x db dp fund:=by
 have ext74:=uCCf ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E651 146 (Q75E651good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E651] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (uB93 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70

section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8x {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)):up6 x db dp fund:=by
 have ext74:=uCCg ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (uB9X (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E210 144 (Q75E210good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E210] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (uB8a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (uBUU (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (uB98 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8y {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 8448≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (uB9Y (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E249 1423 (Q75E249good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E249] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (uBUV (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (uCAD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8k {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)):up6 x db dp fund:=by
 have ext74:=uCCW ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (uB9L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E290 141 (Q75E290good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E290] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (uB79 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (uBUK (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (uBUL (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyR 1 (uB9Z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyR] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8l {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCX ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (uB9M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (uBUM (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (uB9e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
