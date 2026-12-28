import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost9x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b9,t17,t18,t19,ba,b7,bf⟩:=cur
 have be:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain b7|b7|b7:=b7
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,b7,be,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,b7,be,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,b7,be,t4,t9]
   ·linarith only[ba,b7,be]
   ·obtain b9|b9:=b9
    ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b9,ba,be,t4,t9]
    ·linarith only[bad,t0,bj,t11,t13,b9,t2,ba,be,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,ba,b7,be,t4,t9]
  ·obtain bf|bf|bf:=bf
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bf,t5,t7,t9]
    ·obtain b9|b9:=b9
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b9,bf,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b9,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b9,t2,b7,bf,t9]
   ·linarith only[b7,bf,be]
   ·linarith only[b7,bf,be]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t2,b7,ba,t4,t6,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b7,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,be,b9,t18,t19,t20,t21,t22,t23,ba,bm,bf,t27,t28,t29,bj⟩:=cur
 have bl:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge D 76
  ·linarith only[bad,hh1,t0,b7,t13,t14,ba,bm,bl,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge w 34
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 26
    ·obtain hh4|hh4:=lt_or_ge D 77
     ·linarith only[bad,hh2,hh3,hh4,b7,t12,t13,t2,ba,bm,bl,t4,t9]
     ·obtain bj|bj|bj|bj:=bj
      ·obtain bf|bf:=bf
       ·obtain b9|b9|b9:=b9
        ·obtain hh8|hh8:=lt_or_ge e 1
         ·linarith only[bad,hh8,t0,b7,t14,be,b9,ba,bm,t5,t7]
         ·obtain hh9|hh9:=lt_or_ge k 1
          ·linarith only[bad,hh0,hh8,hh9,t1,b7,t12,be,b9,ba,bf,t7]
          ·obtain t27|t27:=t27
           ·linarith only[bad,hh0,hh9,t0,b7,t12,be,b9,bf,t27,t4]
           ·obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1
            ·linarith only[hh11,t12,t27,t4]
            ·linarith only[bad,hh11,t0,b7,t12,be,b9,t2,ba,bf,t4,t7]
        ·linarith only[b9,bj,bl]
        ·linarith only[bad,t0,b7,b9,t2,ba,bm,bj,bl,t4,t5,t7]
       ·linarith only[bad,t0,b7,be,t2,ba,bm,bf,bj,bl,t4,t7]
      ·obtain t15|t15:=t15
       ·obtain bf|bf:=bf
        ·obtain b9|b9|b9:=b9
         ·obtain hh9|hh9:=lt_or_ge e 1
          ·linarith only[bad,hh9,t0,b7,t14,be,b9,ba,bm,t5,t7]
          ·obtain hh10|hh10:=lt_or_ge k 1
           ·linarith only[bad,hh0,hh10,hh9,t1,b7,t12,be,b9,ba,bf,t7]
           ·obtain t27|t27:=t27
            ·linarith only[bad,hh0,hh10,t0,b7,t12,be,b9,bf,t27,t4]
            ·obtain hh12|hh12:=lt_or_ge ((r-e)/2) 1
             ·linarith only[hh12,t12,t27,t4]
             ·linarith only[bad,hh12,t0,b7,t12,be,b9,t2,ba,bf,t4,t7]
         ·linarith only[t15,b9,bl]
         ·linarith only[bad,t0,b7,t14,t15,b9,ba,bm,bl,t4,t5,t7]
        ·linarith only[bad,t0,b7,t15,be,t2,ba,bm,bf,bl,t4,t7]
       ·obtain hh7|hh7:=lt_or_ge k 1
        ·linarith only[bad,hh0,hh7,t0,b7,t12,t15,be,ba,bj,t5,t7]
        ·obtain t27|t27:=t27
         ·linarith only[bad,hh0,hh7,t0,b7,t12,t15,be,t27,bj,t4]
         ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 1
          ·linarith only[hh9,t12,t27,t4]
          ·linarith only[bad,hh9,t0,b7,t12,t15,be,t2,ba,bj,t4,t7]
      ·linarith only[bad,hh4,t0,b7,t13,t14,ba,bj,bl,t4,t7,t8,t9]
      ·linarith only[bad,hh3,hh4,b7,t12,t13,t14,t2,ba,bj,t4,t7,t9]
    ·linarith only[bad,hh1,hh2,hh3,t0,b7,t12,be,t2,ba,bm,bl,t4]
   ·linarith only[bad,hh2,t1,b7,be,t2,ba,bm,bl,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,t17,b7,t19,t20,t21,t22,t23,ba,bf,bj,t27⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t4,t7,t8]
 ·linarith only[bad,t0,be,t13,b7,ba,bf,bj,b9,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 90
   ·linarith only[bad,hh2,t1,be,t11,t13,b7,ba,b9,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,be,t11,bl,b7,ba,t27,b9,t4,t7,t8]
  ·linarith only[bad,t0,be,t11,t13,b7,t2,ba,t27,b9,t4,t7,t9]
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t4,t8,t9]
theorem k_H (height:h=32):uyQ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height
 ·exact a8 base cur height
 ·exact a9 base cur height
 ·exact ab base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxr:EdgeRate70:=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,bf,ba,be,bl⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain be|be|be:=be
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,be,b9,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,be,b9,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,be,b9,t4,t9]
   ·linarith only[ba,be,b9]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,b7,bf,ba,b9,t9]
     ·linarith only[hh3,b7,ba,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t11,t12,t13,b7,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t11,t12,t13,b7,t2,ba,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,bf,ba,be,b9,t9]
     ·linarith only[hh3,b7,be,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,ba,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,ba,be,b9,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,be,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b7,t2,be,bl,t9]
   ·linarith only[be,bl,b9]
   ·linarith only[be,bl,b9]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t2,b7,ba,t4,t6,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ba,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,b7,t18,t19,t20,t21,t22,t23,be,bm,b9,t27,t28,t29,bj⟩:=cur
 have bf:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 34
  ·obtain bj|bj|bj|bj:=bj
   ·obtain b9|b9:=b9
    ·obtain b7|b7|b7:=b7
     ·obtain hh5|hh5:=lt_or_ge w 1
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh5,t0,ba,t12,bl,b7,be,b9,t27]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh5,hh7,t0,ba,t12,bl,b7,t2,be,b9]
      ·linarith only[bad,hh0,hh5,t1,ba,t12,bl,b7,be,b9,t4,t7]
     ·linarith only[b7,bj,bf]
     ·linarith only[bad,t0,ba,b7,t2,be,bm,bj,bf,t4,t5,t7]
    ·linarith only[bad,t0,ba,bl,t2,be,bm,b9,bj,bf,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain b9|b9:=b9
      ·obtain b7|b7|b7:=b7
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh0,hh7,t0,ba,t12,bl,b7,be,b9,t27]
        ·linarith only[bad,hh0,hh7,t1,ba,t12,bl,b7,be,b9,t4,t7]
       ·linarith only[t15,b7,bf]
       ·linarith only[bad,t0,ba,t15,b7,be,bm,t27,bf,t4,t5,t7]
      ·linarith only[bad,t0,ba,t15,bl,be,bm,b9,t27,bf,t4,t7]
     ·linarith only[bad,hh0,t0,ba,t12,t15,bl,be,t27,bj,bf,t4,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain b9|b9:=b9
       ·obtain b7|b7|b7:=b7
        ·linarith only[bad,hh4,t0,ba,t12,bl,b7,t2,be,b9,t4,t7]
        ·linarith only[t15,b7,bf]
        ·linarith only[bad,t0,ba,t15,b7,t2,be,bm,t27,bf,t4,t7]
       ·linarith only[bad,t0,ba,t14,t15,bl,be,bm,b9,bf,t4,t7]
      ·linarith only[bad,hh4,t0,ba,t12,t15,bl,t2,be,bj,bf,t4,t7]
   ·linarith only[bad,hh1,t0,ba,t13,t2,bm,bj,bf,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t0,ba,t13,t2,be,bm,bj,bf,t4,t9]
  ·linarith only[bad,hh1,t1,ba,bl,t2,be,bm,bf,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,t17,b7,t19,t20,t21,t22,t23,ba,bf,bj,t27⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t4,t7,t8]
 ·linarith only[bad,t0,be,t13,b7,ba,bf,bj,b9,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 90
   ·linarith only[bad,hh2,t1,be,t11,t13,b7,ba,b9,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,be,t11,bl,b7,ba,t27,b9,t4,t7,t8]
  ·linarith only[bad,t0,be,t11,t13,b7,t2,ba,t27,b9,t4,t7,t9]
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t4,t8,t9]
theorem k_I (height:h=32):uxr.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height
 ·exact aj base cur height
 ·exact ak base cur height
 ·exact al base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70
section ProofsTEdgeCost11x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,be,b9,ba,bl⟩:=cur
 have bj:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain ba|ba|ba:=ba
  ·obtain t15|t15:=t15
   ·linarith only[bad,bf,t11,t13,t15,t2,ba,bj,t4,t6,t7,t9]
   ·linarith only[bad,t0,bf,t11,t13,t15,t2,ba,bj,t4,t7,t9]
  ·obtain b9|b9|b9|b9:=b9
   ·linarith only[bad,hh0,t0,bf,t12,t13,t14,t2,b9,ba,bj,t4,t9]
   ·linarith only[b9,ba,bj]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,t14,b7,be,b9,t9]
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,b7,be,b9,t9]
     ·linarith only[hh3,b7,b9,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t11,t12,t13,b7,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t11,t12,t13,b7,t2,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,be,b9,ba,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,be,b9,ba,t9]
     ·linarith only[hh3,b7,ba,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,b9,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,b9,ba,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,ba,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t12,t13,b7,t2,ba,bl,t9]
   ·linarith only[ba,bl,bj]
   ·linarith only[ba,bl,bj]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t2,b7,ba,t4,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ba,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,b7,t18,t19,t20,t21,t22,t23,b9,bj,t26,t27,t28,t29,be⟩:=cur
 have bf:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 67
  ·obtain hh2|hh2:=lt_or_ge D 155
   ·linarith only[bad,hh1,hh2,t0,ba,t13,t14,b9,bj,bf,t4,t9]
   ·obtain be|be|be|be:=be
    ·obtain b7|b7|b7:=b7
     ·linarith only[bad,hh0,t0,ba,t12,bl,b7,t2,b9,bj,bf,t4,t7]
     ·linarith only[b7,be,bf]
     ·linarith only[bad,t0,ba,t14,b7,b9,bj,be,bf,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge w 1
     ·obtain t27|t27:=t27
      ·obtain b7|b7|b7:=b7
       ·linarith only[bad,hh0,t0,ba,t12,bl,b7,b9,bj,t27,bf,t4,t7]
       ·linarith only[bad,hh0,hh4,t0,ba,t12,bl,b7,b9,t27,be]
       ·linarith only[bad,t0,ba,b7,b9,bj,t27,be,bf,t4,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain b7|b7|b7:=b7
        ·linarith only[bad,hh6,t0,ba,t12,bl,b7,t2,b9,bj,bf,t4,t7]
        ·linarith only[bad,hh4,hh6,t0,ba,t12,bl,b7,t2,b9,be]
        ·linarith only[bad,t0,ba,t14,b7,b9,bj,t27,be,bf,t4,t7]
     ·obtain b7|b7|b7:=b7
      ·linarith only[bad,hh0,hh4,ba,t12,bl,b7,t2,b9,bj,bf,t4,t7]
      ·linarith only[bad,hh0,hh4,t1,ba,t12,bl,b7,b9,be,t4,t7]
      ·linarith only[bad,hh4,ba,b7,t2,b9,bj,be,bf,t4,t5,t7]
    ·linarith only[bad,hh2,t0,ba,t13,t2,b9,be,bf,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t0,ba,t13,t14,b9,be,bf,t4,t9]
  ·linarith only[bad,hh1,t1,ba,bl,t2,b9,bj,bf,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bf,t17,b7,t19,t20,t21,t22,t23,ba,bj,bl,t27⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,bf,b7,t2,ba,bj,b9,t4,t7,t8]
 ·linarith only[bad,t0,be,t13,t14,b7,ba,bj,b9,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,b7,t2,ba,b9,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 180
    ·linarith only[hh2,hh3,t1,t13,b7,ba,b9,t7,t8]
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh3,t0,be,t11,bf,b7,ba,t27,b9,t4,t7,t8]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 90
      ·linarith only[hh3,hh5,t12,t4]
      ·linarith only[bad,hh5,t0,be,t11,t12,bf,b7,t2,ba,t27,b9,t4,t7]
   ·linarith only[bad,hh1,hh2,be,t11,bf,b7,t2,ba,b9,t4,t7,t8]
 ·linarith only[bad,t0,be,t11,bf,b7,ba,bj,bl,b9,t4,t8,t9]
theorem k_J (height:h=64):uyF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxi:EdgeRate70:=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,bf,ba,be,bl⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain be|be|be:=be
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,be,b9,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,be,b9,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,be,b9,t4,t9]
   ·linarith only[ba,be,b9]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
     ·linarith only[hh3,b7,ba,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t11,t12,t13,b7,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t11,t12,t13,b7,t2,ba,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
     ·linarith only[hh3,b7,be,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,ba,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,ba,be,b9,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,be,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b7,t2,be,bl,t7,t9]
   ·linarith only[be,bl,b9]
   ·linarith only[be,bl,b9]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t2,b7,ba,t4,t6,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,b7,t18,t19,t20,t21,t22,t23,bf,bm,bj,t27,t28,t29,b9⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 67
  ·obtain bj|bj:=bj
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain b9|b9|b9|b9:=b9
     ·obtain b7|b7|b7:=b7
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,be,t12,bl,b7,bf,bj,t27,ba,t7]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh3,hh7,t0,be,t12,t14,bl,b7,t2,bf,bj,ba]
      ·linarith only[b7,b9,ba]
      ·linarith only[bad,t0,be,b7,t2,bf,bm,b9,ba,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain b7|b7|b7:=b7
       ·linarith only[bad,hh0,hh3,t0,be,t12,bl,b7,bf,bj,t27,ba,t7]
       ·linarith only[bad,hh0,hh3,t0,be,t12,bl,b7,bf,t27,b9,ba,t7]
       ·linarith only[bad,t0,be,b7,bf,bm,t27,b9,ba,t4,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain b7|b7|b7:=b7
        ·linarith only[bad,hh3,hh6,t0,be,t12,t14,bl,b7,t2,bf,bj,ba]
        ·linarith only[bad,hh3,hh6,t0,be,t12,t14,bl,b7,t2,bf,b9,ba]
        ·linarith only[bad,t0,be,b7,t2,bf,bm,t27,b9,ba,t4,t7]
     ·clear * - hh3 t0 be t13 t2 bf bj b9 ba t4 t8 t9 bad;omega
     ·linarith only[bad,hh3,t0,be,t13,t2,bf,bj,b9,ba,t4,t9]
    ·obtain b9|b9|b9|b9:=b9
     ·obtain b7|b7|b7:=b7
      ·linarith only[bad,hh0,hh3,t1,be,t12,bl,b7,bf,bj,ba,t4,t7]
      ·linarith only[b7,b9,ba]
      ·linarith only[bad,hh3,be,b7,t2,bf,bm,b9,ba,t4,t5,t7]
     ·obtain b7|b7|b7:=b7
      ·linarith only[bad,hh0,hh3,t1,be,t12,bl,b7,bf,bj,ba,t4,t7]
      ·linarith only[bad,hh0,hh3,t1,be,t12,bl,b7,bf,b9,ba,t4,t7]
      ·linarith only[bad,hh3,t0,be,b7,bf,bm,b9,ba,t4,t5,t7]
     ·linarith only[bad,t0,be,t13,t2,bf,bj,b9,ba,t4,t7,t8,t9]
     ·linarith only[bad,t0,be,t13,t2,bf,bj,b9,ba,t4,t7,t9]
   ·obtain b9|b9|b9|b9:=b9
    ·linarith only[bad,t0,be,bl,t2,bf,bm,bj,b9,ba,t4,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,be,t15,bl,t2,bf,bm,bj,ba,t4,t7]
     ·linarith only[bad,t0,be,t15,bl,t2,bf,bj,b9,ba,t4,t7]
    ·linarith only[bad,hh1,t0,be,t13,t2,bm,b9,ba,t4,t7,t8,t9]
    ·linarith only[bad,hh1,t0,be,t13,t14,bf,bm,b9,ba,t4,t9]
  ·linarith only[bad,hh1,t1,be,bl,t2,bf,bm,ba,t4,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,b7,t19,t20,t21,t22,be,ba,bl,bm,t27⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,bf,t11,bj,b7,ba,bl,bm,b9,t4,t7,t8]
 ·linarith only[bad,t0,bf,t13,b7,ba,bl,bm,b9,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,b7,t2,ba,b9,t7,t8]
  ·obtain hh3|hh3:=lt_or_ge i 1
   ·obtain hh4|hh4:=lt_or_ge r 180
    ·linarith only[hh3,hh4,t1,t13,b7,ba,b9,t7,t8]
    ·obtain be|be|be|be:=be
     ·clear * - t0 bf t11 bj b7 t2 be ba b9 t4 t7 t8 bad;omega
     ·linarith only[bad,hh4,t0,bf,t2,be,ba,bl,t4,t7,t8,t9]
     ·linarith only[bad,t0,bf,t11,t13,t2,be,ba,b9,t4,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·clear * - t0 bf t11 t15 bj b7 t2 ba b9 t4 t7 t8 bad;omega
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh4,t0,bf,t11,t15,bj,be,t27,b9,t4,t7]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 90
        ·linarith only[hh4,hh8,t12,t4]
        ·linarith only[bad,hh8,t0,bf,t11,t12,t14,t15,bj,t2,be,ba,t27,b9]
   ·linarith only[bad,hh1,hh3,bf,t11,bj,b7,t2,ba,b9,t4,t7,t8]
 ·linarith only[bad,t0,bf,t11,bj,b7,ba,bl,bm,b9,t4,t8,t9]
theorem k_K (height:h=64):uxi.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height
 ·exact aw base cur height
 ·exact aA base cur height
 ·exact aB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70
section ProofsTEdgeCost10x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,be,b9,ba,bl⟩:=cur
 have bj:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain ba|ba|ba:=ba
  ·obtain t15|t15:=t15
   ·linarith only[bad,bf,t11,t13,t15,t2,ba,bj,t4,t6,t7,t9]
   ·linarith only[bad,t0,bf,t11,t13,t15,t2,ba,bj,t4,t7,t9]
  ·obtain b9|b9|b9|b9:=b9
   ·linarith only[bad,hh0,t0,bf,t12,t13,t14,t2,b9,ba,bj,t4,t9]
   ·linarith only[b9,ba,bj]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,t14,b7,be,b9,t9]
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,b7,be,b9,t9]
     ·linarith only[hh3,b7,b9,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t11,t12,t13,b7,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t11,t12,t13,b7,t2,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,be,b9,ba,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,be,b9,ba,t9]
     ·linarith only[hh3,b7,ba,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,b9,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,b9,ba,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,ba,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t12,t13,b7,t2,ba,bl,t9]
   ·linarith only[ba,bl,bj]
   ·linarith only[ba,bl,bj]
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t2,b7,ba,t4,t6,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ba,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,t18,t19,t20,t21,t22,t23,b9,be,t26,t27,t28,t29,b7⟩:=cur
 have bf:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,ba,t14,bj,b9,be,b7,bf,t4,t5,t7]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,ba,t15,bj,b9,be,t27,bf,t4,t5,t7]
    ·linarith only[bad,hh1,t0,ba,t12,t15,bj,b9,t27,b7,t5,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,ba,t15,bj,t2,b9,be,t27,bf,t4,t7]
    ·linarith only[bad,t0,ba,t15,bj,t2,b9,t27,b7,t4,t7]
 ·linarith only[bad,t0,ba,t13,t14,b9,be,b7,bf,t4,t7,t8,t9]
 ·linarith only[bad,t0,ba,t13,t14,b9,be,b7,bf,t4,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bf,t17,b7,t19,t20,t21,t22,t23,ba,bj,bl,t27⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,bf,b7,ba,bj,bl,b9,t4,t7,t8]
 ·linarith only[bad,t0,be,t13,b7,ba,bj,bl,b9,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,b7,t2,ba,b9,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 90
    ·linarith only[hh2,hh3,t1,t12,t13,b7,ba,b9,t4,t7,t8]
    ·linarith only[bad,hh3,t0,be,t11,t12,t14,bf,t2,ba,b9,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,be,t11,bf,t2,ba,b9,t4,t7,t8,t9]
 ·linarith only[bad,t0,be,t11,bf,b7,ba,bj,bl,b9,t3,t8,t9]
theorem k_L (height:h=64):uyE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aC base cur height
 ·exact aD base cur height
 ·exact aF base cur height
 ·exact aG base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxg:EdgeRate70:=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,be,b9,ba,bl⟩:=cur
 have bj:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain ba|ba|ba:=ba
  ·obtain t15|t15:=t15
   ·linarith only[bad,bf,t11,t13,t15,t2,ba,bj,t4,t6,t7,t9]
   ·linarith only[bad,t0,bf,t11,t13,t15,t2,ba,bj,t4,t7,t9]
  ·obtain b9|b9|b9|b9:=b9
   ·linarith only[bad,hh0,t0,bf,t12,t13,t14,t2,b9,ba,bj,t4,t9]
   ·linarith only[b9,ba,bj]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,t14,b7,be,b9,t9]
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,b7,be,b9,t9]
     ·linarith only[hh3,b7,b9,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t11,t12,t13,b7,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t11,t12,t13,b7,t2,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,be,b9,ba,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,be,b9,ba,t9]
     ·linarith only[hh3,b7,ba,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,b9,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,b9,ba,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,b7,ba,bl,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh3,hh5,t0,bf,t12,t13,t2,ba,bl,t9]
    ·linarith only[bad,hh0,hh3,bf,t12,t13,t2,ba,bl,t4,t7,t9]
   ·linarith only[ba,bl,bj]
   ·linarith only[ba,bl,bj]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t14,t2,b7,ba,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,b7,t18,t19,t20,t21,t22,t23,be,bj,t26,t27,t28,t29,b9⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain b9|b9|b9|b9:=b9
 ·obtain b7|b7|b7:=b7
  ·linarith only[bad,t0,bf,t14,bl,b7,t2,be,bj,ba,t5,t7]
  ·linarith only[b7,b9,ba]
  ·linarith only[bad,t0,bf,t14,b7,t2,be,bj,b9,ba,t5,t7]
 ·obtain b7|b7|b7:=b7
  ·linarith only[bad,t0,bf,t14,bl,b7,be,bj,ba,t4,t5,t7]
  ·linarith only[bad,t0,bf,t14,bl,b7,t2,be,b9,ba,t5,t7]
  ·linarith only[bad,t0,bf,t14,b7,t2,be,bj,b9,ba,t5,t7]
 ·linarith only[bad,t0,bf,t13,t14,t2,be,bj,b9,ba,t7,t8,t9]
 ·linarith only[bad,t0,bf,t13,t14,be,bj,b9,ba,t4,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,b7,t19,t20,t21,t22,t23,ba,bf,t26,t27⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,t14,bj,b7,ba,bf,b9,t3,t7,t8]
 ·linarith only[bad,t0,be,t13,t14,b7,ba,bf,b9,t3,t7,t8,t9]
 ·linarith only[bad,t0,be,t11,t13,t14,b7,t2,ba,b9,t7,t8,t9]
 ·linarith only[bad,t0,be,t11,t14,bj,b7,ba,bf,b9,t3,t8,t9]
theorem k_M (height:h=64):uxg.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxh:EdgeRate70:=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem aL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,be,b9,ba,bl⟩:=cur
 have bj:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain ba|ba|ba:=ba
  ·obtain t15|t15:=t15
   ·linarith only[bad,bf,t11,t13,t15,t2,ba,bj,t4,t6,t7,t9]
   ·linarith only[bad,t0,bf,t11,t13,t15,t2,ba,bj,t4,t7,t9]
  ·obtain b9|b9|b9|b9:=b9
   ·linarith only[bad,hh0,t0,bf,t12,t13,t14,t2,b9,ba,bj,t4,t9]
   ·linarith only[b9,ba,bj]
   ·obtain hh3|hh3:=lt_or_ge k 193
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,t14,b7,be,b9,t9]
      ·linarith only[bad,t0,bf,t11,t13,t14,b7,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bf,t11,t12,t13,b7,be,b9,t9]
     ·linarith only[hh3,b7,b9,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t11,t12,t13,b7,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t11,t12,t13,b7,t2,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 65
    ·obtain b7|b7:=b7
     ·obtain be|be|be|be:=be
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,be,b9,ba,t9]
      ·linarith only[bad,t0,t11,t13,t14,b7,be,b9,ba,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,be,b9,ba,t9]
     ·linarith only[hh3,b7,ba,bj]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,b9,bj,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,b9,ba,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,ba,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bf,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bf,t12,t13,b7,t2,ba,bl,t9]
   ·linarith only[ba,bl,bj]
   ·linarith only[ba,bl,bj]
private theorem aM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t14,t2,b7,ba,t6,t9]
private theorem aN (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bm,b9,t18,t19,t20,t21,t22,t23,ba,bj,bl,t27,t28,t29,b7⟩:=cur
 have bf:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 102
 ·obtain bl|bl:=bl
  ·obtain b7|b7|b7|b7:=b7
   ·obtain b9|b9|b9:=b9
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,be,t14,bm,b9,ba,bj,t27,bf,t5,t7]
     ·linarith only[bad,t0,be,t14,bm,b9,t2,ba,bl,t27,bf,t7]
    ·linarith only[b9,b7,bf]
    ·linarith only[bad,t0,be,t14,b9,t2,ba,bj,b7,bf,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain b9|b9|b9:=b9
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,be,t14,bm,b9,ba,bj,t27,bf,t5,t7]
      ·linarith only[bad,t0,be,t14,bm,b9,t2,ba,bl,t27,bf,t7]
     ·linarith only[t15,b9,bf]
     ·linarith only[bad,t0,be,t14,t15,b9,t2,ba,bj,bf,t5,t7]
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,be,t14,t15,bm,ba,t27,b7,t5,t7]
     ·linarith only[bad,t0,be,t14,t15,bm,t2,ba,t27,b7,t7]
   ·linarith only[bad,t0,be,t13,t14,t2,ba,bl,b7,bf,t7,t8,t9]
   ·linarith only[bad,t0,be,t13,t14,ba,bl,b7,bf,t4,t7,t9]
  ·obtain b7|b7|b7|b7:=b7
   ·linarith only[bad,t0,be,t14,bm,t2,ba,bj,bl,b7,bf,t7]
   ·linarith only[bad,t0,be,t14,bm,t2,ba,bj,bl,b7,bf,t7]
   ·linarith only[bad,hh0,be,t13,t14,ba,bj,t3,b7,bf,t7,t8,t9]
   ·linarith only[bad,hh0,be,t13,t14,t2,ba,bj,b7,bf,t7,t9]
 ·linarith only[bad,hh0,t0,be,t14,bm,t2,ba,bj,bf,t7,t9]
private theorem aO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,b7,t19,t20,t21,t22,be,ba,bl,bm,t27⟩:=cur
 have b9:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,bf,t11,bj,b7,ba,bl,bm,b9,t3,t7,t8]
 ·linarith only[bad,t0,bf,t13,b7,ba,bl,bm,b9,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 179
  ·linarith only[hh1,t1,t13,b7,t2,ba,b9,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 180
    ·linarith only[hh2,hh3,t1,t13,b7,ba,b9,t7,t8]
    ·obtain be|be|be|be:=be
     ·linarith only[bad,t0,bf,t11,t14,bj,b7,be,ba,b9,t4,t7,t8]
     ·linarith only[bad,hh3,t0,bf,t13,t14,b7,be,ba,bl,t7,t8,t9]
     ·linarith only[bad,t0,bf,t11,t13,t14,be,ba,b9,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge k 167
      ·linarith only[hh2,hh3,hh5,t1,be,b9,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 90
       ·linarith only[hh3,hh6,t12,t4]
       ·obtain t15|t15:=t15
        ·linarith only[bad,t0,bf,t11,t14,t15,bj,b7,t2,ba,b9,t7,t8]
        ·obtain t27|t27:=t27
         ·linarith only[bad,hh3,hh5,t0,bf,t11,t14,t15,bj,t27,b9]
         ·linarith only[bad,hh6,t0,bf,t11,t12,t14,t15,bj,be,ba,t27,b9]
   ·linarith only[bad,hh1,hh2,bf,t11,t14,bj,b7,t2,ba,b9,t7,t8]
 ·linarith only[bad,t0,bf,t11,bj,b7,ba,bl,bm,b9,t3,t8,t9]
theorem k_N (height:h=64):uxh.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aL base cur height
 ·exact aM base cur height
 ·exact aN base cur height
 ·exact aO base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70
section ProofsTEdgeCost8x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b9,t17,t18,t19,ba,b7,bf⟩:=cur
 have be:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain b7|b7|b7:=b7
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,b7,be,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,b7,be,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,b7,be,t4,t9]
   ·linarith only[ba,b7,be]
   ·obtain b9|b9:=b9
    ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b9,ba,be,t4,t9]
    ·linarith only[bad,t0,bj,t11,t13,b9,t2,ba,be,t4,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,ba,b7,be,t4,t5,t9]
  ·obtain bf|bf|bf:=bf
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bf,t5,t7,t9]
    ·obtain b9|b9:=b9
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b9,bf,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b9,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b9,t2,b7,bf,t7,t9]
   ·linarith only[b7,bf,be]
   ·linarith only[b7,bf,be]
private theorem aQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t14,t2,b7,ba,t6,t9]
private theorem aR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,b9,t18,t19,t20,t21,t22,t23,ba,bm,bj,t27,t28,t29,b7⟩:=cur
 have bf:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 77
 ·linarith only[bad,hh0,t0,be,t13,t14,t2,ba,bm,bf,t7,t9]
 ·obtain bj|bj:=bj
  ·obtain b7|b7|b7|b7:=b7
   ·obtain b9|b9|b9:=b9
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,be,t14,bl,b9,ba,bm,t27,bf,t5,t7]
     ·linarith only[bad,t0,be,t14,bl,b9,t2,ba,bj,t27,bf,t7]
    ·linarith only[b9,b7,bf]
    ·linarith only[bad,t0,be,t14,b9,t2,ba,bm,b7,bf,t5,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh4,t12,t4,t5]
    ·obtain b9|b9|b9:=b9
     ·linarith only[bad,hh4,t0,be,t12,t14,bl,b9,t2,ba,bj,bf,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,be,t14,bl,b9,ba,t27,b7,t5,t7]
      ·linarith only[bad,t0,be,t14,bl,b9,t2,ba,t27,b7,t7]
     ·linarith only[bad,t0,be,t14,b9,t2,ba,bm,b7,bf,t5,t7]
   ·linarith only[bad,t0,be,t13,t14,t2,ba,bj,b7,bf,t7,t8,t9]
   ·linarith only[bad,t0,be,t13,t14,ba,bj,b7,bf,t4,t7,t9]
  ·obtain b7|b7|b7|b7:=b7
   ·linarith only[bad,t0,be,t14,bl,t2,ba,bm,bj,b7,bf,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,be,t14,t15,bl,t2,ba,bm,bj,bf,t7]
    ·linarith only[bad,t0,be,t14,t15,bl,t2,ba,bj,b7,bf,t7]
   ·linarith only[bad,hh0,t0,be,t13,t14,t2,ba,b7,bf,t7,t8,t9]
   ·linarith only[bad,hh0,t0,be,t13,t14,ba,b7,bf,t4,t7,t9]
private theorem aS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bl,t17,b7,t19,t20,t21,t22,t23,ba,bf,bj,t27⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t3,t7,t8]
 ·linarith only[bad,t0,be,t13,b7,ba,bf,bj,b9,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 45
   ·linarith only[bad,hh2,t1,be,t11,t12,t13,b7,ba,b9,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,be,t11,t12,t14,bl,b7,ba,t27,b9,t7,t8]
  ·linarith only[bad,t0,be,t11,t13,t14,b7,t2,ba,t27,b9,t7,t9]
 ·linarith only[bad,t0,be,t11,bl,b7,ba,bf,bj,b9,t3,t8,t9]
theorem k_O (height:h=32):uyP.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aP base cur height
 ·exact aQ base cur height
 ·exact aR base cur height
 ·exact aS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxq:EdgeRate70:=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem aT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,bf,ba,be,bl⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain be|be|be:=be
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,be,b9,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,be,b9,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,be,b9,t4,t9]
   ·linarith only[ba,be,b9]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
      ·linarith only[bad,hh0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,b7,bf,ba,b9,t9]
     ·linarith only[hh3,b7,ba,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t11,t12,t13,b7,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t11,t12,t13,b7,t2,ba,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,b7,bf,ba,be,b9,t9]
     ·linarith only[hh3,b7,be,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,ba,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,ba,be,b9,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,be,bl,t5,t7,t9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b7,t2,be,bl,t9]
   ·linarith only[be,bl,b9]
   ·linarith only[be,bl,b9]
private theorem aU (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t14,t2,b7,ba,t6,t9]
private theorem aV (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,be,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bm,b7,t18,t19,t20,t21,t22,t23,ba,bl,bj,t27,t28,t29,bf⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 52
 ·obtain hh2|hh2:=lt_or_ge D 77
  ·linarith only[bad,hh0,hh2,be,t13,t14,t2,ba,bl,b9,t7,t9]
  ·obtain bf|bf|bf|bf:=bf
   ·obtain bj|bj:=bj
    ·obtain b7|b7|b7:=b7
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,be,t14,bm,b7,ba,bl,t27,b9,t5,t7]
      ·linarith only[bad,t0,be,t14,bm,b7,t2,ba,bj,t27,b9,t7]
     ·linarith only[b7,bf,b9]
     ·linarith only[bad,t0,be,t14,b7,t2,ba,bl,bf,b9,t5,t7]
    ·linarith only[bad,t0,be,t14,bm,t2,ba,bl,bj,bf,b9,t7]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh4,t12,t4,t5]
    ·obtain t15|t15:=t15
     ·obtain bj|bj:=bj
      ·obtain b7|b7|b7:=b7
       ·linarith only[bad,hh4,t0,be,t12,t14,bm,b7,ba,bl,bj,b9,t7]
       ·linarith only[t15,b7,b9]
       ·linarith only[bad,t0,be,t14,t15,b7,t2,ba,bl,b9,t5,t7]
      ·linarith only[bad,t0,be,t14,t15,bm,t2,ba,bl,bj,b9,t7]
     ·linarith only[bad,hh4,t0,be,t12,t14,t15,bm,ba,bf,b9,t5,t7]
   ·linarith only[bad,hh2,t0,be,t13,t14,t2,ba,bf,b9,t7,t8,t9]
   ·linarith only[bad,hh0,hh2,t0,be,t13,t14,t2,ba,bf,t7,t9]
 ·linarith only[bad,hh0,t0,be,t14,bm,t2,ba,bl,b9,t7,t9]
private theorem aW (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ba,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,b7,t19,t20,t21,t22,be,b9,bl,bm,t27⟩:=cur
 have bf:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,ba,t11,bj,b7,b9,bl,bm,bf,t3,t7,t8]
 ·linarith only[bad,t0,ba,t13,b7,b9,bl,bm,bf,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 45
  ·linarith only[bad,hh1,t1,ba,t11,t12,t13,b7,b9,bf,t4,t7,t8,t9]
  ·obtain be|be|be|be:=be
   ·linarith only[bad,t0,ba,t11,t14,bj,b7,t2,be,b9,bf,t7,t8]
   ·linarith only[bad,hh1,t0,ba,t12,t13,t14,b7,be,b9,bl,t7,t8,t9]
   ·linarith only[bad,t0,ba,t11,t13,t14,t2,be,b9,bf,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,ba,t11,t14,t15,bj,b7,t2,b9,bf,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,ba,t11,t12,t14,t15,bj,be,b9,bf,t3]
    ·linarith only[bad,hh3,t0,ba,t11,t13,t14,b7,t2,b9,bf,t7,t9]
 ·linarith only[bad,t0,ba,t11,bj,b7,b9,bl,bm,bf,t3,t8,t9]
theorem k_P (height:h=32):uxq.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aT base cur height
 ·exact aU base cur height
 ·exact aV base cur height
 ·exact aW base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvI:EdgeRate70:=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem aX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bj,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,b7,t17,t18,bf,ba,be,bl⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain be|be|be:=be
  ·obtain t15|t15:=t15
   ·linarith only[bad,bj,t11,t13,t15,t2,be,b9,t4,t6,t7,t9]
   ·linarith only[bad,t0,bj,t11,t13,t15,t2,be,b9,t4,t7,t9]
  ·obtain ba|ba|ba|ba:=ba
   ·linarith only[bad,hh0,t0,bj,t12,t13,t14,t2,ba,be,b9,t4,t9]
   ·linarith only[ba,be,b9]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,bj,t11,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
      ·linarith only[bad,hh0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t4,t9]
      ·linarith only[bad,hh0,t0,bj,t11,t12,t13,t14,b7,bf,ba,b9,t9]
     ·linarith only[hh3,b7,ba,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t11,t12,t13,b7,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t11,t12,t13,b7,t2,ba,b9,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain b7|b7:=b7
     ·obtain bf|bf|bf|bf:=bf
      ·linarith only[bad,t0,t11,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,b7,bf,ba,be,b9,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,b7,bf,ba,be,b9,t9]
     ·linarith only[hh3,b7,be,b9]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,b7,ba,b9,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,b7,t2,ba,be,b9,t9]
  ·obtain bl|bl|bl:=bl
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,bj,t12,t13,b7,be,bl,t5,t7,t9]
     ·linarith only[hh3,b7,be]
    ·obtain b7|b7:=b7
     ·linarith only[bad,hh0,hh3,t0,bj,t12,t13,b7,bl,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,b7,t4]
      ·linarith only[bad,hh5,t0,bj,t12,t13,b7,t2,be,bl,t7,t9]
   ·linarith only[be,bl,b9]
   ·linarith only[be,bl,b9]
private theorem aY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,b9,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,b7,t25,t26,t27,t28⟩:=cur
 have ba:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 linarith only[bad,t0,b9,t11,t13,t14,t2,b7,ba,t6,t9]
private theorem aZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,bf,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bm,b7,t18,t19,t20,t21,t22,t23,ba,bl,be,t27,t28,t29,bj⟩:=cur
 have b9:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain bj|bj|bj|bj:=bj
 ·obtain b7|b7|b7:=b7
  ·obtain t27|t27:=t27
   ·obtain be|be:=be
    ·linarith only[bad,bf,t14,bm,b7,ba,bl,be,t27,b9,t5,t7]
    ·linarith only[bad,bf,t14,bm,b7,t2,ba,bl,be,t27,b9,t7]
   ·linarith only[bad,bf,t14,bm,b7,t2,ba,bl,t27,b9,t4,t7]
  ·linarith only[b7,bj,b9]
  ·linarith only[bad,t0,bf,t14,b7,t2,ba,bl,bj,b9,t5,t7]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t15|t15:=t15
   ·obtain be|be:=be
    ·obtain b7|b7|b7:=b7
     ·linarith only[bad,hh1,t0,bf,t12,t14,bm,b7,ba,bl,be,b9,t7]
     ·linarith only[t15,b7,b9]
     ·linarith only[bad,t0,bf,t14,t15,b7,t2,ba,bl,b9,t5,t7]
    ·linarith only[bad,t0,bf,t14,t15,bm,t2,ba,bl,be,b9,t7]
   ·linarith only[bad,hh1,t0,bf,t12,t14,t15,bm,ba,bj,b9,t5,t7]
 ·linarith only[bad,t0,bf,t13,t14,t2,ba,bl,bj,b9,t7,t8,t9]
 ·linarith only[bad,bf,t13,t14,t2,ba,bl,bj,b9,t4,t7,t9]
private theorem a_ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ba,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,bj,t17,b7,t19,t20,t21,t22,be,b9,bl,t26,t27⟩:=cur
 have bf:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain b7|b7|b7|b7:=b7
 ·linarith only[bad,t0,ba,t11,t14,bj,b7,b9,bl,bf,t3,t7,t8]
 ·linarith only[bad,t0,ba,t13,t14,b7,b9,bl,bf,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 45
  ·linarith only[bad,hh1,t1,ba,t11,t12,t13,b7,t2,b9,bf,t7,t8,t9]
  ·obtain be|be|be|be:=be
   ·linarith only[bad,ba,t11,t14,bj,b7,t2,be,b9,bf,t3,t7,t8]
   ·linarith only[bad,hh1,ba,t12,t13,t14,b7,be,b9,bl,t3,t7,t8,t9]
   ·linarith only[bad,ba,t11,t13,t14,t2,be,b9,bf,t3,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain t15|t15:=t15
     ·linarith only[bad,ba,t11,t14,t15,bj,b7,t2,b9,bf,t3,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,ba,t11,t12,t14,t15,bj,be,b9,bf,t3]
    ·linarith only[bad,hh1,hh3,ba,t11,t12,t13,t14,b7,t2,b9,bf,t7,t9]
 ·linarith only[bad,t0,ba,t11,t14,bj,b7,b9,bl,bf,t3,t8,t9]
theorem k_G (height:h=32):uvI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aX base cur height
 ·exact aY base cur height
 ·exact aZ base cur height
 ·exact a_ base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost8x70
