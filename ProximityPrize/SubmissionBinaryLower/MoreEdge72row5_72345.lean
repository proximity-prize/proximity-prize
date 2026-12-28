import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2:EdgeRate70:=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,av,t17,t18,aF,aB,aw,aA⟩:=cur
 have aD:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aw|aw|aw:=aw
  ·obtain t15|t15:=t15
   ·linarith only[bad,aC,t11,t13,t15,t2,aw,aD,t4,t6,t7,t9]
   ·linarith only[bad,t0,aC,t11,t13,t15,t2,aw,aD,t4,t7,t9]
  ·obtain aB|aB|aB|aB:=aB
   ·linarith only[bad,hh0,t0,aC,t12,t13,t14,t2,aB,aw,aD,t4,t9]
   ·linarith only[aB,aw,aD]
   ·obtain av|av:=av
    ·linarith only[bad,hh0,aC,t11,t12,t13,t14,av,aB,aD,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,av,t4]
     ·linarith only[bad,hh4,t0,aC,t11,t12,t13,av,t2,aB,aD,t9]
   ·obtain av|av:=av
    ·linarith only[bad,hh0,t11,t12,t13,t14,av,aB,aw,aD,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,av,t4]
     ·linarith only[bad,hh4,t0,t11,t12,t13,av,t2,aB,aw,aD,t9]
  ·obtain aA|aA|aA:=aA
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain av|av:=av
     ·obtain aF|aF|aF|aF:=aF
      ·linarith only[bad,aC,t13,av,aF,aw,aA,t4,t7,t9]
      ·linarith only[bad,hh0,aC,t12,t13,av,aF,aw,aA,t7,t9]
      ·linarith only[bad,t1,aC,t13,aF,t2,aw,aA,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,aC,t12,t13,av,aF,aw,aA,t7,t9]
     ·linarith only[hh3,av,aw]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aC,t12,t13,av,aA,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aC,t12,t13,av,t2,aw,aA,t7,t9]
   ·linarith only[aw,aA,aD]
   ·linarith only[aw,aA,aD]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,av,t25,t26,t27,t28⟩:=cur
 have aA:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 linarith only[bad,t0,aw,t11,t13,t14,t2,av,aA,t6,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aF,av,t18,t19,t20,t21,t22,t23,aA,aG,aB,t27,t28,t29,aD⟩:=cur
 have aw:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain aD|aD|aD|aD:=aD
 ·obtain av|av|av:=av
  ·obtain aB|aB:=aB
   ·obtain t27|t27:=t27
    ·linarith only[bad,aC,t14,aF,av,aA,aB,t27,aw,t5,t7]
    ·linarith only[bad,aC,t14,aF,av,aA,aB,t27,aw,t4,t7]
   ·linarith only[bad,aC,t14,aF,av,t2,aA,aG,aB,t3,aw,t7]
  ·linarith only[av,aD,aw]
  ·linarith only[bad,aC,t14,av,t2,aA,aG,t3,aD,aw,t5,t7]
 ·obtain t15|t15:=t15
  ·obtain av|av|av:=av
   ·obtain aB|aB:=aB
    ·obtain t27|t27:=t27
     ·linarith only[bad,aC,t14,aF,av,aA,aB,t27,aw,t5,t7]
     ·linarith only[bad,t0,aC,t14,aF,av,t2,aA,aB,t27,aw,t7]
    ·linarith only[bad,aC,t14,aF,av,t2,aA,aG,aB,t3,aw,t7]
   ·linarith only[t15,av,aw]
   ·linarith only[bad,aC,t14,t15,av,t2,aA,aG,t3,aw,t5,t7]
  ·obtain t27|t27:=t27
   ·linarith only[bad,aC,t14,t15,aF,aA,t27,aD,aw,t5,t7]
   ·linarith only[bad,t0,aC,t14,t15,aF,t2,aA,t27,aD,aw,t7]
 ·linarith only[bad,t1,aC,t13,t2,aA,aG,t3,aD,aw,t7,t8,t9]
 ·linarith only[bad,aC,t13,t14,t2,aA,aG,t3,aD,aw,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,aA,t19,t20,t21,t22,av,aC,aF,aG,t27⟩:=cur
 have aw:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain aA|aA|aA|aA:=aA
 ·linarith only[bad,aB,t11,aD,aA,t2,aC,aF,aG,aw,t3,t7,t8]
 ·linarith only[bad,t1,aB,t13,aA,t2,aC,aF,aw,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[hh1,t1,t13,aA,t2,aC,aw,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge e 1
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 23
    ·linarith only[hh1,hh2,hh3,t12]
    ·obtain av|av|av|av:=av
     ·linarith only[bad,t1,aB,t11,aD,aA,t2,av,aC,aw,t3,t7,t8]
     ·linarith only[bad,hh1,aB,t14,aA,t2,av,aC,aw,t3,t7,t8,t9]
     ·linarith only[bad,hh1,aB,t11,t13,t2,av,aC,aw,t3,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·linarith only[bad,t1,aB,t11,t15,aD,aA,t2,aC,aw,t3,t7,t8]
      ·linarith only[bad,hh3,aB,t11,t12,t14,t15,aD,av,aw,t3,t7]
   ·obtain av|av|av|av:=av
    ·linarith only[bad,hh2,t1,aB,t11,aD,aA,t2,av,aC,aw,t7,t8]
    ·linarith only[bad,hh1,hh2,aB,aA,t2,av,aC,aF,aw,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,aB,t11,t13,t2,av,aC,aw,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,hh2,t1,aB,t11,t15,aD,aA,t2,aC,aw,t7,t8]
     ·obtain hh5|hh5:=lt_or_ge k 42
      ·obtain hh6|hh6:=lt_or_ge i 1
       ·linarith only[bad,hh1,hh2,hh5,hh6,t1,aB,t11,t15,aD,av,t7]
       ·obtain hh7|hh7:=lt_or_ge k 41
        ·linarith only[bad,hh1,hh2,hh7,t1,aB,t11,t15,aD,t2,av,t7]
        ·linarith only[bad,hh1,hh2,hh6,hh7,aB,t11,t15,aD,t2,aw]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh1,hh2,hh5,t0,aB,t11,aA,aC,t27,aw,t8,t9]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 23
        ·linarith only[hh5,hh7,t12,t13,aA,aC,t27,aw,t4]
        ·linarith only[bad,hh2,hh7,aB,t11,t12,t14,t15,aD,av,aw,t7]
 ·linarith only[bad,aB,t11,aD,aA,t2,aC,aF,aG,aw,t3,t8,t9]
theorem K4T (height:h=16):ur2.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height
 ·exact a8 base cur height
 ·exact a9 base cur height
 ·exact ab base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345
section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,av,t17,t18,aF,aw,aA,aD⟩:=cur
 have aC:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aA|aA|aA:=aA
  ·obtain t15|t15:=t15
   ·linarith only[bad,aB,t11,t13,t15,t2,aA,aC,t4,t6,t7,t9]
   ·linarith only[bad,t0,aB,t11,t13,t15,t2,aA,aC,t4,t7,t9]
  ·obtain aw|aw|aw|aw:=aw
   ·linarith only[bad,hh0,t0,aB,t12,t13,t14,t2,aw,aA,aC,t4,t9]
   ·linarith only[aw,aA,aC]
   ·obtain hh3|hh3:=lt_or_ge k 49
    ·obtain av|av:=av
     ·obtain aF|aF|aF|aF:=aF
      ·linarith only[bad,t0,aB,t11,t13,t14,av,aF,aw,t4,t9]
      ·linarith only[bad,hh0,t0,aB,t11,t12,t13,t14,av,aF,aw,t9]
      ·linarith only[bad,t0,aB,t11,t13,t14,av,aF,aw,t4,t9]
      ·linarith only[bad,hh0,t0,aB,t11,t12,t13,av,aF,aw,t9]
     ·linarith only[hh3,av,aw,aC]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aB,t11,t12,t13,av,aC,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aB,t11,t12,t13,av,t2,aw,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,aw,aA,aC,t4,t9]
  ·obtain aD|aD|aD:=aD
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aB,t12,t13,aA,aD,t5,t7,t9]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aB,t12,t13,av,aD,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aB,t12,t13,av,t2,aA,aD,t9]
   ·linarith only[aA,aD,aC]
   ·linarith only[aA,aD,aC]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,av,t25,t26,t27,t28⟩:=cur
 have aA:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 linarith only[bad,t0,aw,t11,t13,t14,t2,av,aA,t6,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aG,aw,t18,t19,t20,t21,t22,t23,aA,aD,aF,t27,t28,t29,av⟩:=cur
 have aC:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 obtain aF|aF:=aF
 ·obtain av|av|av|av:=av
  ·obtain aw|aw|aw:=aw
   ·linarith only[bad,t0,aB,t14,aG,aw,t2,aA,aD,aC,t5,t7]
   ·linarith only[aw,av,aC]
   ·linarith only[bad,t0,aB,t14,aw,t2,aA,aD,av,aC,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain aw|aw|aw:=aw
    ·linarith only[bad,hh3,t0,aB,t12,t14,aG,aw,t2,aA,aD,aC,t7]
    ·linarith only[bad,hh3,t0,aB,t12,t14,aG,aw,aA,av,t5,t7]
    ·linarith only[bad,t0,aB,t14,aw,t2,aA,aD,av,aC,t5,t7]
  ·linarith only[bad,t0,aB,t13,t14,t2,aA,aF,av,aC,t7,t8,t9]
  ·linarith only[bad,t0,aB,t13,t14,t2,aA,aF,av,aC,t7,t9]
 ·obtain av|av|av|av:=av
  ·linarith only[bad,t0,aB,t14,aG,t2,aA,aD,aF,av,aC,t7]
  ·linarith only[bad,t0,aB,t14,aG,t2,aA,aD,aF,av,aC,t7]
  ·linarith only[bad,t0,aB,t13,t14,t2,aA,aD,av,aC,t7,t8,t9]
  ·linarith only[bad,t0,aB,t13,t14,t2,aA,aD,av,aC,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,av,t19,t20,t21,t22,aA,aC,aF,aG,t27⟩:=cur
 have aB:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 obtain av|av|av|av:=av
 ·linarith only[bad,t0,aw,t11,aD,av,aC,aF,aG,aB,t3,t7,t8]
 ·linarith only[bad,t0,aw,t13,av,aC,aF,aG,aB,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 45
   ·linarith only[bad,hh2,t1,aw,t11,t13,av,aC,aB,t3,t7,t8,t9]
   ·obtain aA|aA|aA|aA:=aA
    ·linarith only[bad,t0,aw,t11,t14,aD,av,aA,aC,t27,aB,t7,t8]
    ·linarith only[bad,hh2,t0,aw,t13,t14,av,aA,aC,aF,t7,t8,t9]
    ·linarith only[bad,t0,aw,t11,t13,t14,aA,aC,t27,aB,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aw,t11,t14,t15,aD,av,aC,t27,aB,t7,t8]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh2,hh6,t0,aw,t11,t12,t15,aD,aA,t27,aB,t7]
      ·linarith only[bad,hh6,t0,aw,t11,t12,t14,t15,aD,aA,aB,t3,t7]
  ·linarith only[bad,t0,aw,t11,t13,t14,av,t2,aC,t27,aB,t7,t9]
 ·linarith only[bad,t0,aw,t11,aD,av,aC,aF,aG,aB,t3,t8,t9]
theorem K4V (height:h=16):uyM.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height
 ·exact aj base cur height
 ·exact ak base cur height
 ·exact al base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1:EdgeRate70:=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,av,t17,t18,aB,aw,aA,aF⟩:=cur
 have aD:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aA|aA|aA:=aA
  ·obtain t15|t15:=t15
   ·linarith only[bad,aC,t11,t13,t15,t2,aA,aD,t4,t6,t7,t9]
   ·linarith only[bad,t0,aC,t11,t13,t15,t2,aA,aD,t4,t7,t9]
  ·obtain aw|aw|aw|aw:=aw
   ·linarith only[bad,hh0,t0,aC,t12,t13,t14,t2,aw,aA,aD,t4,t9]
   ·linarith only[aw,aA,aD]
   ·obtain hh3|hh3:=lt_or_ge k 49
    ·obtain av|av:=av
     ·obtain aB|aB|aB|aB:=aB
      ·linarith only[bad,t0,aC,t11,t13,t14,av,aB,aw,t4,t9]
      ·linarith only[bad,hh0,t0,aC,t11,t12,t13,t14,av,aB,aw,t9]
      ·linarith only[bad,t0,aC,t11,t13,t14,av,aB,aw,t4,t9]
      ·linarith only[bad,hh0,t0,aC,t11,t12,t13,av,aB,aw,t9]
     ·linarith only[hh3,av,aw,aD]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aC,t11,t12,t13,av,aD,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aC,t11,t12,t13,av,t2,aw,t9]
   ·obtain hh3|hh3:=lt_or_ge k 17
    ·obtain av|av:=av
     ·obtain aB|aB|aB|aB:=aB
      ·linarith only[bad,t0,t11,t13,t14,av,aB,aw,aA,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,av,aB,aw,aA,t9]
      ·linarith only[bad,t0,t11,t13,t14,av,aB,aw,aA,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,av,aB,aw,aA,t9]
     ·linarith only[hh3,av,aA,aD]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,av,aw,aD,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,av,t2,aw,aA,t9]
  ·obtain aF|aF|aF:=aF
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aC,t12,t13,aA,aF,t5,t7,t9]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aC,t12,t13,av,aF,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aC,t12,t13,av,t2,aA,aF,t9]
   ·linarith only[aA,aF,aD]
   ·linarith only[aA,aF,aD]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,av,t25,t26,t27,t28⟩:=cur
 have aA:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 linarith only[bad,t0,aw,t11,t13,t14,t2,av,aA,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aA,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aF,aC,t18,t19,t20,t21,t22,t23,aw,aG,aD,t27,t28,t29,av⟩:=cur
 have aB:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 18
 ·obtain aD|aD:=aD
  ·obtain av|av|av|av:=av
   ·obtain aC|aC|aC:=aC
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,aA,t14,aF,aC,aw,aG,t27,aB,t5,t7]
     ·linarith only[bad,t0,aA,t14,aF,aC,t2,aw,aD,t27,aB,t7]
    ·linarith only[aC,av,aB]
    ·linarith only[bad,t0,aA,t14,aC,aw,aG,av,aB,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain aC|aC|aC:=aC
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,aA,t14,aF,aC,aw,aG,t27,aB,t5,t7]
      ·linarith only[bad,t0,aA,t14,aF,aC,t2,aw,aD,t27,aB,t7]
     ·linarith only[t15,aC,aB]
     ·linarith only[bad,t0,aA,t14,t15,aC,t2,aw,aG,aB,t5,t7]
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,aA,t14,t15,aF,aw,t27,av,t5,t7]
     ·linarith only[bad,t0,aA,t14,t15,aF,t2,aw,t27,av,t7]
   ·linarith only[bad,t0,aA,t13,t14,aw,aD,t3,av,aB,t7,t8,t9]
   ·linarith only[bad,t0,aA,t13,t14,t2,aw,aD,av,aB,t7,t9]
  ·obtain av|av|av|av:=av
   ·linarith only[bad,t0,aA,t14,aF,t2,aw,aG,aD,av,aB,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aA,t14,t15,aF,t2,aw,aG,aD,aB,t7]
    ·linarith only[bad,t0,aA,t14,t15,aF,aw,aD,av,aB,t4,t7]
   ·linarith only[bad,hh0,t0,aA,t13,t14,aw,aG,av,aB,t7,t8,t9]
   ·linarith only[bad,t0,aA,t13,t14,t2,aw,aG,av,aB,t7,t9]
 ·linarith only[bad,hh0,t1,aA,aF,t2,aw,aG,t3,aB,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,aw,t19,t20,t21,t22,av,aA,aF,aG,t27⟩:=cur
 have aC:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain aw|aw|aw|aw:=aw
 ·linarith only[bad,t0,aB,t11,aD,aw,aA,aF,aG,aC,t3,t7,t8]
 ·linarith only[bad,t0,aB,t13,aw,aA,aF,aG,aC,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[hh1,t1,t13,aw,t2,aA,aC,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 23
   ·obtain av|av|av|av:=av
    ·linarith only[bad,t0,aB,t11,t14,aD,aw,av,aA,aC,t3,t7,t8]
    ·linarith only[bad,hh1,t0,aB,t13,t14,aw,av,aA,t3,t7,t8,t9]
    ·linarith only[bad,t0,aB,t11,t13,t14,av,aA,aC,t3,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge k 42
     ·linarith only[bad,hh1,hh2,hh4,t1,aB,t11,t12,aD,av,aA,aC,t7,t8]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh1,hh2,hh4,t0,aB,t11,t12,aw,aA,t27,aC,t8,t9]
      ·linarith only[bad,hh2,hh4,t0,aB,t11,t12,t13,aw,aA,t27,aC,t7,t9]
   ·obtain av|av|av|av:=av
    ·linarith only[bad,t0,aB,t11,t14,aD,aw,av,aA,aC,t3,t7,t8]
    ·linarith only[bad,hh1,t0,aB,t13,t14,aw,av,aA,t3,t7,t8,t9]
    ·linarith only[bad,t0,aB,t11,t13,t14,av,aA,aC,t3,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aB,t11,t14,t15,aD,aw,aA,aC,t3,t7,t8]
     ·linarith only[bad,hh2,t0,aB,t11,t12,t14,t15,aD,av,aC,t3,t7]
 ·linarith only[bad,t0,aB,t11,aD,aw,aA,aF,aG,aC,t3,t8,t9]
theorem K4U (height:h=16):ur1.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
