import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost9x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDNP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDNQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge D 76
  ·linarith only[bad,hh1,t0,t10,t13,t14,t24,t25,t31,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge w 34
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 26
    ·obtain hh4|hh4:=lt_or_ge D 77
     ·linarith only[bad,hh2,hh3,hh4,t10,t12,t13,t2,t24,t25,t31,t4,t9]
     ·obtain t30|t30|t30|t30:=t30
      ·obtain t26|t26:=t26
       ·obtain t17|t17|t17:=t17
        ·obtain hh8|hh8:=lt_or_ge e 1
         ·linarith only[bad,hh8,t0,t10,t14,t16,t17,t24,t25,t5,t7]
         ·obtain hh9|hh9:=lt_or_ge k 1
          ·linarith only[bad,hh0,hh8,hh9,t1,t10,t12,t16,t17,t24,t26,t7]
          ·obtain t27|t27:=t27
           ·linarith only[bad,hh0,hh9,t0,t10,t12,t16,t17,t26,t27,t4]
           ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1
            ·linarith only[hh11,t12,t27,t4]
            ·linarith only[bad,hh11,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[t17,t30,t31]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
       ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
      ·obtain t15|t15:=t15
       ·obtain t26|t26:=t26
        ·obtain t17|t17|t17:=t17
         ·obtain hh9|hh9:=lt_or_ge e 1
          ·linarith only[bad,hh9,t0,t10,t14,t16,t17,t24,t25,t5,t7]
          ·obtain hh10|hh10:=lt_or_ge k 1
           ·linarith only[bad,hh0,hh10,hh9,t1,t10,t12,t16,t17,t24,t26,t7]
           ·obtain t27|t27:=t27
            ·linarith only[bad,hh0,hh10,t0,t10,t12,t16,t17,t26,t27,t4]
            ·obtain hh12|hh12:=lt_or_ge ((r-e)/2) 1
             ·linarith only[hh12,t12,t27,t4]
             ·linarith only[bad,hh12,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
         ·linarith only[t15,t17,t31]
         ·linarith only[bad,t0,t10,t14,t15,t17,t24,t25,t31,t4,t5,t7]
        ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
       ·obtain hh7|hh7:=lt_or_ge k 1
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t15,t16,t24,t30,t5,t7]
        ·obtain t27|t27:=t27
         ·linarith only[bad,hh0,hh7,t0,t10,t12,t15,t16,t27,t30,t4]
         ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 1
          ·linarith only[hh9,t12,t27,t4]
          ·linarith only[bad,hh9,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t13,t14,t24,t30,t31,t4,t7,t8,t9]
      ·linarith only[bad,hh3,hh4,t10,t12,t13,t14,t2,t24,t30,t4,t7,t9]
    ·linarith only[bad,hh1,hh2,hh3,t0,t10,t12,t16,t2,t24,t25,t31,t4]
   ·linarith only[bad,hh2,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDNR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 90
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9Y (height:h=32) : uyQ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNO base cur height
 ·exact uDNP base cur height
 ·exact uDNQ base cur height
 ·exact uDNR base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxr : EdgeRate70 :=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem uDPh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDPj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 34
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t26|t26:=t26
    ·obtain t17|t17|t17:=t17
     ·obtain hh5|hh5:=lt_or_ge w 1
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t24,t26,t27]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh5,hh7,t0,t10,t12,t16,t17,t2,t24,t26]
      ·linarith only[bad,hh0,hh5,t1,t10,t12,t16,t17,t24,t26,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t16,t17,t24,t26,t27]
        ·linarith only[bad,hh0,hh7,t1,t10,t12,t16,t17,t24,t26,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t15,t17,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t0,t10,t15,t16,t24,t25,t26,t27,t31,t4,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t31,t4,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain t26|t26:=t26
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh4,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,t0,t10,t14,t15,t16,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
   ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t0,t10,t13,t2,t24,t25,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDPk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 90
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uBUV (height:h=32) : uxr.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPh base cur height
 ·exact uDPi base cur height
 ·exact uDPj base cur height
 ·exact uDPk base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70
section ProofsTEdgeCost11x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDMZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMa (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 67
  ·obtain hh2|hh2:=lt_or_ge D 155
   ·linarith only[bad,hh1,hh2,t0,t10,t13,t14,t24,t25,t31,t4,t9]
   ·obtain t30|t30|t30|t30:=t30
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge w 1
     ·obtain t27|t27:=t27
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t24,t27,t30]
       ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
        ·linarith only[bad,hh4,hh6,t0,t10,t12,t16,t17,t2,t24,t30]
        ·linarith only[bad,t0,t10,t14,t17,t24,t25,t27,t30,t31,t4,t7]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh4,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
      ·linarith only[bad,hh0,hh4,t1,t10,t12,t16,t17,t24,t30,t4,t7]
      ·linarith only[bad,hh4,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,hh2,t0,t10,t13,t2,t24,t30,t31,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t0,t10,t13,t14,t24,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDMb (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 180
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh3,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 90
      ·linarith only[hh3,hh5,t12,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9M (height:h=64) : uyF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMY base cur height
 ·exact uDMZ base cur height
 ·exact uDMa base cur height
 ·exact uDMb base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxi : EdgeRate70 :=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem uDOT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 67
  ·obtain t26|t26:=t26
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t30|t30|t30|t30:=t30
     ·obtain t17|t17|t17:=t17
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh3,hh7,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t27,t30,t31,t7]
       ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t30,t31]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
     ·clear * - hh3 t0 t10 t13 t2 t24 t26 t30 t31 t4 t8 t9 bad; omega
     ·linarith only[bad,hh3,t0,t10,t13,t2,t24,t26,t30,t31,t4,t9]
    ·obtain t30|t30|t30|t30:=t30
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,hh3,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t30,t31,t4,t7]
      ·linarith only[bad,hh3,t0,t10,t17,t24,t25,t30,t31,t4,t5,t7]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t24,t25,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDOW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh3|hh3:=lt_or_ge i 1
   ·obtain hh4|hh4:=lt_or_ge r 180
    ·linarith only[hh3,hh4,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·clear * - t0 t10 t11 t16 t18 t2 t23 t24 t28 t4 t7 t8 bad; omega
     ·linarith only[bad,hh4,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·clear * - t0 t10 t11 t15 t16 t18 t2 t24 t28 t4 t7 t8 bad; omega
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh4,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 90
        ·linarith only[hh4,hh8,t12,t4]
        ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
   ·linarith only[bad,hh1,hh3,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uBUM (height:h=64) : uxi.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOT base cur height
 ·exact uDOU base cur height
 ·exact uDOV base cur height
 ·exact uDOW base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70
section ProofsTEdgeCost10x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDMV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·linarith only[bad,t0,t10,t14,t16,t24,t25,t30,t31,t4,t5,t7]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t15,t16,t24,t25,t27,t31,t4,t5,t7]
    ·linarith only[bad,hh1,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t27,t31,t4,t7]
    ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t4,t7]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t9]
private theorem uDMX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 90
    ·linarith only[hh2,hh3,t1,t12,t13,t18,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh3,t0,t10,t11,t12,t14,t16,t2,t24,t28,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uB9L (height:h=64) : uyE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMU base cur height
 ·exact uDMV base cur height
 ·exact uDMW base cur height
 ·exact uDMX base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxg : EdgeRate70 :=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem uDOL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t9]
    ·linarith only[bad,hh0,hh3,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDON (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t31,t5,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·obtain t17|t17|t17:=t17
  ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
  ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t9]
private theorem uDOO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t28,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t8,t9]
theorem uBUK (height:h=64) : uxg.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOL base cur height
 ·exact uDOM base cur height
 ·exact uDON base cur height
 ·exact uDOO base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxh : EdgeRate70 :=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem uDOP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 102
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t27,t30,t7]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t10,t13,t14,t24,t25,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem uDOS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 180
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge k 167
      ·linarith only[hh2,hh3,hh5,t1,t23,t28,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 90
       ·linarith only[hh3,hh6,t12,t4]
       ·obtain t15|t15:=t15
        ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
        ·obtain t27|t27:=t27
         ·linarith only[bad,hh3,hh5,t0,t10,t11,t14,t15,t16,t27,t28]
         ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t23,t24,t27,t28]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUL (height:h=64) : uxh.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOP base cur height
 ·exact uDOQ base cur height
 ·exact uDOR base cur height
 ·exact uDOS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70
section ProofsTEdgeCost8x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDNL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDNM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 77
 ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t24,t25,t31,t7,t9]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t27,t30,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t27,t30,t7]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t30,t31,t4,t7,t9]
private theorem uDNN (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 45
   ·linarith only[bad,hh2,t1,t10,t11,t12,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t12,t14,t16,t18,t24,t27,t28,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uB9X (height:h=32) : uyP.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNK base cur height
 ·exact uDNL base cur height
 ·exact uDNM base cur height
 ·exact uDNN base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxq : EdgeRate70 :=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem uDPR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 52
 ·obtain hh2|hh2:=lt_or_ge D 77
  ·linarith only[bad,hh0,hh2,t10,t13,t14,t2,t24,t25,t31,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t26|t26:=t26
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
     ·linarith only[bad,hh4,t0,t10,t12,t14,t15,t16,t24,t30,t31,t5,t7]
   ·linarith only[bad,hh2,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,hh2,t0,t10,t13,t14,t2,t24,t30,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem uDPU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 45
  ·linarith only[bad,hh1,t1,t10,t11,t12,t13,t18,t24,t28,t4,t7,t8,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,t0,t10,t11,t14,t16,t18,t2,t23,t24,t28,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t12,t13,t14,t18,t23,t24,t25,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t14,t2,t23,t24,t28,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,t10,t11,t12,t14,t15,t16,t23,t24,t28,t3]
    ·linarith only[bad,hh3,t0,t10,t11,t13,t14,t18,t2,t24,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUU (height:h=32) : uxq.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPR base cur height
 ·exact uDPS base cur height
 ·exact uDPT base cur height
 ·exact uDPU base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvI : EdgeRate70 :=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem uDPV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t21,t22,t5,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDPX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·obtain t27|t27:=t27
   ·obtain t26|t26:=t26
    ·linarith only[bad,t10,t14,t16,t17,t24,t25,t26,t27,t31,t5,t7]
    ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t26,t27,t31,t7]
   ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t27,t31,t4,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t15|t15:=t15
   ·obtain t26|t26:=t26
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh1,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
   ·linarith only[bad,hh1,t0,t10,t12,t14,t15,t16,t24,t30,t31,t5,t7]
 ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDPY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 45
  ·linarith only[bad,hh1,t1,t10,t11,t12,t13,t18,t2,t24,t28,t7,t8,t9]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,t10,t11,t14,t16,t18,t2,t23,t24,t28,t3,t7,t8]
   ·linarith only[bad,hh1,t10,t12,t13,t14,t18,t23,t24,t25,t3,t7,t8,t9]
   ·linarith only[bad,t10,t11,t13,t14,t2,t23,t24,t28,t3,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain t15|t15:=t15
     ·linarith only[bad,t10,t11,t14,t15,t16,t18,t2,t24,t28,t3,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,t10,t11,t12,t14,t15,t16,t23,t24,t28,t3]
    ·linarith only[bad,hh1,hh3,t10,t11,t12,t13,t14,t18,t2,t24,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t8,t9]
theorem uApc (height:h=32) : uvI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPV base cur height
 ·exact uDPW base cur height
 ·exact uDPX base cur height
 ·exact uDPY base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost8x70
