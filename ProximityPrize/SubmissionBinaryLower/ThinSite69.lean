import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
structure EdgeRate70 where
 k:ℤ
 r:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 v:ℤ
 d:ℤ
 m:ℤ
 c:ℤ
 x:ℤ
def EdgeRate70.value (q:EdgeRate70) (i v k r e g c x D:ℤ):ℤ:=
 q.k*k+q.r*r+q.e*e+q.g*g+q.i*i+q.v*v+q.d*D+q.m*(if 0<g then e else 0)+q.c*c+q.x*x
def EdgeRate70.due (q:EdgeRate70) (db dp:ℤ):ℤ:=(2*q.k+q.r)*db+(q.k+q.r)*dp
structure EdgeCore70 (i v k r e w g a c x D h:ℤ) : Prop where
 t0 : 0<= i
 t1 : 0<=v
 t2 : 0<=1-i-v
 t3 : 0<=e
 t4 : 0<=1-e
 t5 : 0<=r
 t6 : 0<=k+i
 t7 : 0<=2*k-w-4*v+3*i
 t8 : 0<=a
 t9 : 0<=c
 t10 : 0<=x
 t11 : 0<=D+h
 t12 : 0<=r-e-2*((r-e)/2) /\ 0<=2*((r-e)/2)+e-r
structure EdgeCase070 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0<=g /\ 0≤-g
 t14 : 0<=r+i-w
 t15 : 0<=w \/ 0<=k+w
 t16 : 0≤-v \/ 0<=r-2 /\ 0≤-w
 t17 : 0≤-v \/ 0<=w \/ 0<=k+w-1
 t18 : 0<=1-i-v \/ 0≤-e
 t19 : 0<=r-2 \/ 0≤-r \/ 0<=w-2 \/ 0≤-w
 t20 : 0<=D \/ 0<=r-w-k-h \/ 0<=k-r+w-3*h \/ 0<=x-4*h
 t21 : 0<=r-w-k-h \/ 0<=k-r+w-h \/ 0<=k-r+w /\ 0<=r-w-k
 t22 : 0<=D \/ 0<=r-w-k-h \/ 0<=k-r+w-h
structure EdgeCase170 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0<=g-4*h
 t14 : 0<=e-v
 t15 : 0<=g-8*h \/ 0<=4*h-g
 t16 : 0<=c-g+4*h
 t17 : 0<=g-12*h \/ 0<=4*h-g \/ 0<=c-g
 t18 : 0<=g-8*h \/ 0<=D \/ 0<=5*h-k+r-w \/ 0<=k-r+w-9*h
 t19 : 0<=k-r+w-h \/ 0<=r-w-k-h \/ 0<=k-r+w /\ 0<=r-w-k
 t20 : 0<=D \/ 0<=k-r+w-h \/ 0<=r-w-k-h
 t21 : 0<=D \/ 0<=k-r+w-3*h \/ 0<=r-w-k-3*h \/ 0<=k-r+w-h /\ 0<=h-k+r-w \/ 0<=r-w-k-h /\ 0<=h-r+w+k
 t22 : 0<=g-8*h \/ 0<=r-w-k \/ 0<=h-k+r-w \/ 0<=k-r+w-4*h
 t23 : 0<=g-8*h \/ 0<=D \/ 0<=h-k+r-w \/ 0<=k-r+w-5*h
 t24 : 0<=r-g
 t25 : 0<=w+r-2*g \/ 0<=r+i-2*g
 t26 : 0<=4*r-5*g \/ 0<=w+r-2*g
 t27 : 0<=r+i-w \/ 0<=w+r-2*g-a /\ 0<=2*g+a-w-r
 t28 : 0<=2*r+i-w
structure EdgeCase270 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0<=g-4*h
 t14 : 0<=e-v
 t15 : 0<=g-8*h \/ 0<=4*h-g
 t16 : 0<=c-g+4*h
 t17 : 0<=g-12*h \/ 0<=4*h-g \/ 0<=c-g
 t18 : 0<=g-8*h \/ 0<=D \/ 0<=5*h-k+r-w \/ 0<=k-r+w-9*h
 t19 : 0<=k-r+w-h \/ 0<=r-w-k-h \/ 0<=k-r+w /\ 0<=r-w-k
 t20 : 0<=D \/ 0<=k-r+w-h \/ 0<=r-w-k-h
 t21 : 0<=D \/ 0<=k-r+w-3*h \/ 0<=r-w-k-3*h \/ 0<=k-r+w-h /\ 0<=h-k+r-w \/ 0<=r-w-k-h /\ 0<=h-r+w+k
 t22 : 0<=g-8*h \/ 0<=r-w-k \/ 0<=h-k+r-w \/ 0<=k-r+w-4*h
 t23 : 0<=g-8*h \/ 0<=D \/ 0<=h-k+r-w \/ 0<=k-r+w-5*h
 t24 : 0<=k-r+w /\ 0<=r-w-k
 t25 : 0<=D-g+r+i
 t26 : 0<=D-g \/ 0<=r+i-h
 t27 : 0≤-v \/ 0<=r-2
 t28 : 0<=D
 t29 : 0<=g-8*h \/ 0<=D-2*h
 t30 : 0<=g-8*h \/ 0<=D-6*h \/ 0<=3*h-a-2*g+w+r \/ 0<=6*h-2*g+r+i
structure EdgeCase370 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0<=g-4*h
 t14 : 0<=e-v
 t15 : 0<=g-8*h \/ 0<=4*h-g
 t16 : 0<=c-g+4*h
 t17 : 0<=g-12*h \/ 0<=4*h-g \/ 0<=c-g
 t18 : 0<=g-8*h \/ 0<=D \/ 0<=5*h-k+r-w \/ 0<=k-r+w-9*h
 t19 : 0<=k-r+w-h \/ 0<=r-w-k-h \/ 0<=k-r+w /\ 0<=r-w-k
 t20 : 0<=D \/ 0<=k-r+w-h \/ 0<=r-w-k-h
 t21 : 0<=D \/ 0<=k-r+w-3*h \/ 0<=r-w-k-3*h \/ 0<=k-r+w-h /\ 0<=h-k+r-w \/ 0<=r-w-k-h /\ 0<=h-r+w+k
 t22 : 0<=g-8*h \/ 0<=r-w-k \/ 0<=h-k+r-w \/ 0<=k-r+w-4*h
 t23 : 0<=g-8*h \/ 0<=D \/ 0<=h-k+r-w \/ 0<=k-r+w-5*h
 t24 : 0<=w-2*g-a+r /\ 0<=2*g+a-r-w
 t25 : 0<=2*r+i-4*v-w
 t26 : 0<=4*g+4*r-2*e+5*i+2-5*w
 t27 : 0≤-v \/ 0<=a-1 /\ 0<=1-a
def uAQo (i v k r e w g a c x D h:ℤ) : Prop :=
 EdgeCore70 i v k r e w g a c x D h /\
 (EdgeCase070 i v k r e w g a c x D h \/
  EdgeCase170 i v k r e w g a c x D h \/
  EdgeCase270 i v k r e w g a c x D h \/
  EdgeCase370 i v k r e w g a c x D h)
def EdgeRate70.Good (q:EdgeRate70) (h:ℤ) : Prop :=
 0<=q.r /\ 0<=q.d /\ 0<=q.x /\ 0<=q.c /\
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h -> 0<=q.value i v k r e g c x D
def EdgeRate70.Good72 (q:EdgeRate70) (p:ℤ) (h:ℤ) : Prop :=
 4*p<=q.r /\ 0<=p /\ 0<=q.d /\ 0<=q.x /\ 0<=q.c /\
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h -> ∀ fund:ℤ, 0<=fund -> 8*k-4*w-34-31*i<=fund -> 0<=q.value i v k r e g c x D+p*fund
def uyC : EdgeRate70 :=⟨1,4,-3,-3,6,-6,2,0,2,1⟩
def uyD : EdgeRate70 :=⟨2,13,-9,-9,18,-20,6,4,5,1⟩
def uyK : EdgeRate70 :=⟨4,27,-31,-18,37,-41,12,0,9,4⟩
def uyL : EdgeRate70 :=⟨2,13,3,-9,18,-19,6,0,5,1⟩
def uyM : EdgeRate70 :=⟨2,13,-15,-9,18,-19,6,18,5,2⟩
def uyN : EdgeRate70 :=⟨2,13,-15,-9,17,-19,6,18,5,1⟩
def uyO : EdgeRate70 :=⟨2,13,-15,-9,18,-19,6,18,5,1⟩
def ur7 : EdgeRate70 :=⟨5,31,-36,-21,19,-50,14,1,11,3⟩
def uyP : EdgeRate70 :=⟨20,126,-137,-87,175,-184,58,147,44,24⟩
def uyQ : EdgeRate70 :=⟨7,44,-51,-30,58,-64,20,0,15,4⟩
def uyE : EdgeRate70 :=⟨18,118,-136,-81,155,-175,54,133,68,9⟩
def uyF : EdgeRate70 :=⟨10,66,-76,-45,79,-104,30,0,23,5⟩
def uyG : EdgeRate70 :=⟨16,105,-121,-72,147,-165,48,172,36,8⟩
def uyH : EdgeRate70 :=⟨10,66,-76,-45,91,-100,30,0,31,5⟩
def uyI : EdgeRate70 :=⟨13,83,-96,-57,13,-132,38,23,34,7⟩
def uyJ : EdgeRate70 :=⟨10,66,-76,-45,93,-100,30,0,28,5⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
section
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
 ·have h0 : -1 <= D := by clear * - tw lo en eu;omega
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
  ·linarith only [a2_0_0, h0, h1, h10, h13, h14, h15, h17, h18, h2, h3, h5]
  ·have br3 : e <= 0 \/ 1 <= e := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·linarith only [a2_1_0, a3_0_0, h12, h13, h15, h16, h18, h5, h7]
   ·linarith only [a2_1_0, a3_1_0, h0, h12, h13, h15, h18, h4, h5, h6, h8]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 ·have h0 : -1 <= D := by clear * - tw lo en eu;omega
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
  ·obtain a3_0_0|a3_1_0:=h8
   ·linarith only [a2_0_0, a3_0_0, h0, h10, h17, h21, h24, h3, h5, h6, h7, h9]
   ·linarith only [a2_0_0, a3_1_0, h0, h1, h17, h2, h21, h24, h25, h6, h7, h9]
  ·have br3 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·obtain a4_0_0|a4_1_0:=h8
    ·have br5 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·have br6 : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·linarith only [a4_0_0, a5_0_0, a6_0_0, h10, h18, h21, h22, h23, h24, h5, h6, h7, h9]
      ·linarith only [a2_1_0, a3_0_0, a6_1_0, h10, h11, h17, h19, h22, h24, h26, h5, h7]
     ·linarith only [a3_0_0, a5_1_0, h0, h10, h12, h18, h19, h20, h24, h26, h5, h7]
    ·linarith only [a2_1_0, a4_1_0, h0, h10, h12, h18, h21, h24, h26, h4, h5, h7]
   ·obtain a4_0_0|a4_1_0:=h8
    ·linarith only [a3_1_0, a4_0_0, h0, h10, h18, h19, h20, h21, h5, h7]
    ·linarith only [a2_1_0, a3_1_0, a4_1_0, h0, h10, h12, h18, h19, h21, h24, h26, h5, h7]
 ·obtain ⟨dn,de⟩:=nd un np (by clear * - ge;omega)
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
  ·linarith only [a2_0_0, h0, h1, h19, h21, h22, h24, h25, h3, h4, h5, h6, h7]
  ·obtain a3_0_0|a3_1_0:=h8
   ·linarith only [a2_1_0, a3_0_0, h2, h21, h22, h24, h25, h27, h3, h5, h6, h7]
   ·have br4 : e <= 0 \/ 1 <= e := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a2_1_0, a4_0_0, h1, h21, h22, h24, h25, h26, h3, h4, h5, h6, h7]
    ·have br5 : ((D+2*e)/8) <= 2 \/ 3 <= ((D+2*e)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·linarith only [a2_1_0, a3_1_0, a4_1_0, a5_0_0, h21, h22, h24, h25, h27, h3, h5, h6, h7]
     ·have br6 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·have br7 : ((r-e)/2) <= 11 \/ 12 <= ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·have br8 : ((D+2*e)/8) <= 3 \/ 4 <= ((D+2*e)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a3_1_0, a7_0_0, a8_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
        ·have br9 : ((r-e)/2) <= 8 \/ 9 <= ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·have br10 : ((D+2*e)/8) <= 4 \/ 5 <= ((D+2*e)/8) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·linarith only [a10_0_0, a3_1_0, a9_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
          ·have br11 : ((r-e)/2) <= 6 \/ 7 <= ((r-e)/2) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·have br12 : ((D+2*e)/8) <= 5 \/ 6 <= ((D+2*e)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            ·linarith only [a11_0_0, a12_0_0, a3_1_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
            ·linarith only [a12_1_0, a3_1_0, h1, h19, h21, h24, h25, h26, h3, h4, h5, h6, h7]
           ·linarith only [a10_1_0, a11_1_0, a3_1_0, a6_0_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
         ·linarith only [a3_1_0, a6_0_0, a8_1_0, a9_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
       ·linarith only [a3_1_0, a5_1_0, a6_0_0, a7_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
      ·linarith only [a6_1_0, h0, h1, h19, h20, h21, h24, h25, h26, h3, h4, h5, h7]
 ·have h0 : -1 <= D := by clear * - tw lo en eu;omega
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
  ·have br3 : ((r-e)/2) <= 10 \/ 11 <= ((r-e)/2) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·linarith only [a2_0_0, a3_0_0, h1, h23, h25, h28, h29, h3, h31, h32, h4, h6, h7]
   ·have br4 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·have br5 : ((e+u)/8) <= 4 \/ 5 <= ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·have br6 : e <= 0 \/ 1 <= e := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·have br7 : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·linarith only [a5_0_0, a6_0_0, a7_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
       ·have br8 : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·have br9 : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·linarith only [a6_0_0, a8_0_0, a9_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
         ·have br10 : w <= 36 \/ 37 <= w := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·have br11 : i <= 0 \/ 1 <= i := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·linarith only [a11_0_0, a8_0_0, h0, h1, h2, h3, h30, h31, h32, h4, h5, h6, h7]
           ·have br12 : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            ·have br13 : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2) := by clear * - i;omega
             obtain a13_0_0|a13_1_0:=br13
             ·linarith only [a12_0_0, a13_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
             ·have br14 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
              obtain a14_0_0|a14_1_0:=br14
              ·have br15 : ((r-e)/2) <= 17 \/ 18 <= ((r-e)/2) := by clear * - i;omega
               obtain a15_0_0|a15_1_0:=br15
               ·linarith only [a14_0_0, a15_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
               ·linarith only [a14_0_0, a15_1_0, h0, h1, h2, h23, h28, h29, h3, h31, h32, h4, h5, h7]
              ·linarith only [a13_1_0, a14_1_0, a4_0_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h9]
            ·linarith only [a10_0_0, a11_1_0, a12_1_0, a4_0_0, a9_1_0, h26, h29, h31, h35, h5, h8]
          ·linarith only [a10_1_0, a4_0_0, a8_0_0, h23, h26, h28, h3, h31, h4, h5, h7, h8]
        ·linarith only [a4_0_0, a7_1_0, a8_1_0, h23, h26, h29, h3, h31, h35, h5, h7, h8]
      ·have br7 : ((e+u)/8) <= 3 \/ 4 <= ((e+u)/8) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·have br8 : ((r-e)/2) <= 13 \/ 14 <= ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a7_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        ·have br9 : ((e+u)/8) <= 2 \/ 3 <= ((e+u)/8) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·have br10 : ((r-e)/2) <= 15 \/ 16 <= ((r-e)/2) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·linarith only [a10_0_0, a9_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
          ·have br11 : ((e+u)/8) <= 1 \/ 2 <= ((e+u)/8) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·linarith only [a11_0_0, a6_1_0, h1, h28, h3, h30, h31, h32, h4, h5, h6, h7, h9]
           ·linarith only [a10_1_0, a11_1_0, a4_0_0, a6_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
         ·linarith only [a4_0_0, a6_1_0, a8_1_0, a9_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
       ·have br8 : ((r-e)/2) <= 12 \/ 13 <= ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a5_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        ·linarith only [a4_0_0, a6_1_0, a7_1_0, a8_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
     ·linarith only [a3_1_0, a4_0_0, a5_1_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h8]
    ·linarith only [a2_0_0, a4_1_0, h1, h2, h26, h28, h3, h30, h31, h32, h4, h5, h7, h9]
  ·have br3 : ((e+u)/8) <= 10 \/ 11 <= ((e+u)/8) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·have br4 : (g/32) <= 1 \/ 2 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a2_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    ·linarith only [a3_0_0, a4_1_0, h0, h1, h2, h23, h26, h28, h3, h31, h32, h4, h5, h7]
   ·have br4 : (g/32) <= 2 \/ 3 <= (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a3_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    ·linarith only [a4_1_0, h0, h1, h25, h26, h28, h3, h32, h33, h5, h7]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqe3b_0:_F:=(_p (_s _v6 _v7))
private abbrev _cqe3b_1:_F:=(_p (_a _v9 (_n 2)))
private abbrev _cqe3b_2:_F:=(_p (_s (_s (_n 1) _v6) _v8))
private abbrev _cqe3b_3:_F:=(_p (_s (_n 1) _v2))
private abbrev _cqe3b_4:_F:=(_p (_s (_s _v3 _v2) (_m 2 _v10)))
private abbrev _cqe3b_5:_F:=(_p (_g (_s (_s _v3 _v2) (_m 2 _v10))))
private abbrev _cqe3b_6:_F:=(_p (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7))
private abbrev _cqe3b_7:_F:=(_p (_s _v3 _v2))
private abbrev _cqe3b_8:_F:=(_p (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5))
private abbrev _cqe3b_9:_F:=(_p (_g (_s (_a (_s (_a (_s _v4 _v3) _v5) _v4) _v3) _v5)))
private abbrev _cqe3b_10:_F:=(_p (_a _v0 (_n 1)))
private abbrev _cqe3b_11:_F:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 4 _v12)))
private abbrev _cqe3b_12:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 4 _v12)))
private abbrev _cqe3b_13:_F:=(_p (_s (_a (_a (_s _v4 _v3) _v5) _v2) (_m 2 _v11)))
private abbrev _cqe3b_14:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v4 _v3) _v5)) _v2) (_m 2 _v11)))
private abbrev _cqe3b_15:_F:=(_p (_s (_a (_a _v9 (_m 2 (_a (_s _v4 _v3) _v5))) (_m 2 _v2)) (_m 4 _v11)))
private abbrev _cqe3b_16:_F:=(_p (_s _v1 (_n 32)))
private abbrev _cqe3b_17:_F:=(_al (_p (_g _v8)) (_p (_s _v2 (_n 1))))
private abbrev _cqe3b_18:_F:=(_p (_s (_a _v0 (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _cqe3b_19:_F:=(_p (_s (_a (_s _v4 _v3) _v5) (_m 2 _v13)))
private abbrev _cqe3b_20:_F:=(_p (_a (_s (_n 1) (_a (_s _v4 _v3) _v5)) (_m 2 _v13)))
private abbrev _cqe3b_21:_F:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 443 _v4) (_m 294 _v3)) (_m 115 _v2)) (_m 128 _v5)) (_m 311 _v1)) (_m 900 _v6)) (_m 328 _v7)) (_m 891 _v8)) (_m 179 _v0)) (_m 746 _v14)) (_m 132 _v9))))
private abbrev _cqe3b_22:_F:=(_p (_s (_s (_a (_s (_s (_m 2 _v4) _v5) (_m 4 _v8)) (_m 3 _v6)) _v7) (_m 3 _v14)))
private abbrev _cqe3b_23:_F:=(_al (_p _v5) (_p (_a _v5 _v4)))
private abbrev _cqe3b_24:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v5))))
private abbrev _cqe3b_25:_F:=(_al (_p (_a _v0 (_a (_s _v4 _v3) _v5))) (_p (_s _v0 (_a (_s _v4 _v3) _v5))))
private abbrev _cqe3b_26:_F:=(_al (_p (_a (_s _v9 _v1) (_m 2 _v2))) (_p (_s (_a (_s _v9 (_m 2 _v0)) _v1) (_m 2 _v2))))
private abbrev _cqe3b_27:_F:=(_al (_p (_g _v8)) (_p (_s _v3 (_n 2))))
private abbrev _cqe3b_28:_F:=(_p (_a (_s (_a _v3 _v6) _v1) _v0))
private abbrev _cqe3b_29:_F:=(_p (_s (_a (_s (_m 2 _v3) (_m 3 _v5)) (_m 3 _v6)) (_m 4 _v8)))
private abbrev _cqe3b_30:_F:=(_al (_p (_a (_a (_s _v15 (_m 2 _v1)) _v5) _v3)) (_p (_a (_a (_s (_m 2 _v15) (_m 2 _v1)) _v3) _v6)))
private abbrev _cqe3b_31:_F:=(_al (_p (_s (_a _v3 _v6) (_n 6))) (_p (_a (_s _v0 _v1) (_n 2))))
private abbrev _cqe3b_32:_F:=(_p (_s (_s (_a (_s (_m 3 _v4) _v3) (_m 3 _v6)) (_m 4 _v8)) _v7))
private abbrev _cqe3b_33:_F:=(_p (_s (_a _v4 _v6) (_m 3 _v8)))
private abbrev _cqe3b_34:_F:=(_p (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3))
private abbrev _cqe3b_35:_F:=(_p (_g (_a (_s (_s _v5 (_m 2 _v1)) _v17) _v3)))
private abbrev _cqe3b_36:_F:=(_p (_s (_s (_a (_m 2 _v3) _v6) (_m 4 _v8)) _v5))
private abbrev _cqe3b_37:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v1) (_m 4 _v3)) (_m 2 _v2)) (_m 5 _v6)) (_n 2)) (_m 5 _v5)))
private abbrev _cqe3b_38:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1828 _v4) (_m 1172 _v3)) (_m 455 _v2)) (_m 514 _v5)) (_m 1272 _v1)) (_m 6000 _v6)) (_m 2179 _v7)) (_m 6000 _v8)) (_m 717 _v0)) (_m 555 _v9))))
private abbrev _cqe3b_39:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 1729 _v4) (_m 1271 _v3)) (_m 1226 _v2)) (_m 813 _v5)) (_m 887 _v1)) (_m 6000 _v6)) (_m 2073 _v7)) (_m 6000 _v8)) (_m 45 _v0)) (_m 842 _v9))))
private abbrev _cqe3b_40:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v17 (_n 1))) (_p (_s (_n 1) _v17))))
section ProofsRatioLocal069
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDc (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  746*c <= 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 11 (_B 9 (_B 8 (_L b) (_L v)) (_B 10 (_L y) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))) (_B 14 (_L (0:ℤ)) (_L c))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_8) (_B 8 (_L _cqe3b_9) (_L _cqe3b_10))))) (_B 13 (_B 11 (_B 10 (_L _cqe3b_11) (_L _cqe3b_12)) (_B 12 (_L (_p (_s (_a _v4 _v6) (_m 2 _v14)))) (_L _cqe3b_22))) (_B 15 (_B 14 (_L (_p (_s (_a _v3 _v6) (_m 3 _v14)))) (_L (_al (_p (_g _v14)) (_p (_g _v8))))) (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqe3b_1) (_L (_p _v8))) (_B 21 (_L (_p _v1)) (_L (_p (_g _v1))))) (_B 24 (_B 23 (_L (_p (_s (_a _v3 _v6) _v5))) (_L _cqe3b_23)) (_B 25 (_L _cqe3b_24) (_B 26 (_L _cqe3b_25) (_L _cqe3b_2))))) (_B 32 (_B 29 (_B 28 (_L (_p _v2)) (_L _cqe3b_3)) (_B 30 (_L (_p _v3)) (_B 31 (_L (_p (_a _v4 _v6))) (_L _cqe3b_6)))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_C 3 1 (_J 24 (_J 25 (_C 5 (-1) (_V 12 0x3990a840c6029e01480a7408642990a710a600e94295018c0a480ba828d01590a0c0f60282b2010300) (_C 11 (-1) (_V 13 0x1ce00a8829f42a102bd0a7c1ef029d090c0a6c21902990e940a5418c02920e700a401ed028c05ee0a2c13bc2820c00) (_C 14 0 (_E (_a _v4 _v6) 0 (_V 13 0x6f60a93088c21002a202cc0a6415c429604dc0a540840291270d037b0a3017b028301a50a080d602810400) (_V 12 0x6ec2a402e70a8cc8740dec298801601370a5610480436cc21cc0c05202820100)) (_V 5 0x3230120011a0113010d)))) (_J 23 (_C 12 (-1) (_V 13 0xff00a840b582a004420a780e2429b037b0a680df029701370a56104805d428b03fc0a2acc2005202820100) (_C 11 (-1) (_V 4 0x222042101100109) (_C 4 0 (_V 12 0x3f30a8c42002a205980a65385c26e029504200a441bd828c01370a2c2f60283034a0a080af42810800) (_V 13 0x35882a302640a8807c02a003e40a7010c829914e20a601d28295027f0a4a6444175028d07b00a081e502810600)))) (_C 12 (-1) (_V 5 0x4210120011b0117010a) (_C 11 (-1) (_V 4 0x222042101100109) (_C 4 0 (_V 12 0x4410a8c42002a205980a65385c26e029504200a441bd828c01370a2c2f60283034a0a080af42810800) (_V 13 0x35882a302640a8807c02a003e40a7010c829914e20a601d28295027f0a4a6444175028d07b00a081e502810600)))))) (_Z 24 32)) (_C 10 0 (_V 4 0x2210120011c0105) (_J 23 (_V 13 0x5640a840e3c2a01e1a02310a5c1d2829503180a4a8c3414c428c04320a200ac8284027f0a080a042810600) (_J 14 (_V 13 0xac82a102190a80061429abb1703a50a540630292020d0a3808ec28c02190a200564284019d0a080f0c2810300) (_V 13 0xe621b320041701370a56104805ac28e840caf0bb3087304c40285010100))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h19⟩⟩⟩⟩,⟨⟨⟨h20.1,h20.2⟩,⟨h23,h24⟩⟩,⟨⟨h25,h26⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30.1,h30.2⟩⟩,⟨⟨h31,h32⟩,⟨h33,⟨h35,h4⟩⟩⟩⟩,⟨⟨⟨h5,h6⟩,⟨h7,⟨h8,h9⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h24,h25,h29,h30,h33,h34,h4,h6];linarith only[bad,h0,h1,h19,h23,h24,h29,h30,h34,h4,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L c) (_L n))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_22) (_L (_p (_s (_a _v3 _v6) (_m 3 _v14))))))) (_B 12 (_B 10 (_B 9 (_L (_al (_p (_g _v14)) (_p (_g _v8)))) (_L _cqe3b_1)) (_B 11 (_L (_p _v8)) (_L (_p (_a (_s _v9 _v0) (_n 8)))))) (_B 14 (_B 13 (_L _cqe3b_26) (_L _cqe3b_16)) (_B 15 (_L _cqe3b_17) (_B 16 (_L (_p (_s _v2 _v6))) (_L (_p (_a (_s _v4 _v3) _v5)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_g (_a (_s _v4 _v3) _v5)))) (_L _cqe3b_27)) (_B 20 (_L _cqe3b_2) (_L _cqe3b_28))) (_B 23 (_B 22 (_L _cqe3b_29) (_L _cqe3b_30)) (_B 24 (_L (_p (_s (_a _v0 (_n 1)) _v15))) (_L _cqe3b_31)))) (_B 29 (_B 27 (_B 26 (_L (_p (_s (_a _v4 _v6) _v2))) (_L _cqe3b_32)) (_B 28 (_L _cqe3b_33) (_L (_p (_s _v3 (_m 3 _v8)))))) (_B 31 (_B 30 (_L _cqe3b_3) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 22 (_V 13 0x1af429d0c870a5c321c296c215032f0a441b5428d020a0a2c246c28a05b20a243a4828604a60a0808682810f00) (_J 12 (_C 2 0 (_V 11 0xc470a78061429c064b0a5008c4290019e0a3c129028c020d0a1c1ac428602aa0a0c135c2820900) (_J 18 (_C 14 0 (_V 12 0x2ea0a7c6c7808ec2991a170d169914037b0a4a0046943e103005202820100) (_C 10 0 (_V 7 0x220031f011d0113010a01070105) (_V 13 0x9c60a800ffc29d04320a5c0864296030a0a4805d829003180a30057828704760a18138c284033a0a0804142810600))) (_C 10 0 (_V 4 0x21f011d01120105) (_J 8 (_V 13 0x12d20a7c159429d030a0a6c1bf8297037f0a5805b029005280a302780288066c0a1825a428406640a080bdc2810a00) (_V 13 0x9c60a7c0ffc29d04320a5c086429601760a400c6028c030a0a20057828704760a18138c284033a0a0804142810600))))) (_E (_a _v4 _v6) 0 (_V 11 0xcf029e551a301905310a5005a829001ef0a3c063028c028b0a280ba828699020300) (_J 14 (_C 14 0 (_J 24 (_V 12 0x41a0a7c0ca42980a620a5c14c4296601301760a400df828f02aa0a380c6028c04760a180ce82820600) (_V 11 0xba829f023b0a780454298a61410138011950f036b0a3a103005202820100)) (_J 24 (_V 12 0x1cb0a60298829705310a59804c05d8290037e0a3c0aa828e03180a30057828704760a180ce82820600) (_C 10 0 (_V 7 0x31f0220011d0113010a01070105) (_V 12 0xa320a7cc08014c4298bb1001d70a3c061428e018c0a301054287023b0a18601006742820300)))) (_C 8 0 (_J 24 (_V 12 0x2aa0a7c072c2980a620a5c14c4296601301760a400df828f03180a30057828704760a180ce82820600) (_C 14 0 (_V 11 0xdac29f023b0a780ba82a001150a629850404e0046543e103005202820100) (_C 10 0 (_V 7 0x2210320011d0113010a01070105) (_V 12 0x1850a7c0f782a104ad0a8014c4298bb1003ae0a38063028c023e0a1c08ec28601ef0a1006742820300)))) (_J 8 (_V 12 0x162c29f03290a6c0dd829701bb0a5805282939111012a0a38042028c04870a21bc1808842820200) (_Z 8 31))))))) 30 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h24,h25⟩⟩⟩,⟨⟨⟨h26,h29⟩,⟨h3,h32⟩⟩,⟨⟨h33,h34⟩,⟨h35,⟨h36,h37.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h37.2,h39⟩,⟨h4,h41⟩⟩,⟨⟨h42,h43⟩,⟨h44,h46⟩⟩⟩,⟨⟨⟨h50,h51⟩,⟨h52,h53⟩⟩,⟨⟨h6,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h22 : 0 <= a-4*c := by clear * - ca;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L (0:ℤ))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L (0:ℤ)) (_L c)) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_21) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L (_p _v17)))) (_B 6 (_B 5 (_L (_p (_s _v1 (_m 32 _v16)))) (_L (_p (_g (_s _v1 (_m 32 _v16)))))) (_B 7 (_L _cqe3b_8) (_L _cqe3b_9)))) (_B 12 (_B 10 (_B 9 (_L _cqe3b_10) (_L (_p _v7))) (_B 11 (_L _cqe3b_11) (_L _cqe3b_12))) (_B 14 (_B 13 (_L (_p (_s _v17 (_m 4 _v14)))) (_L _cqe3b_22)) (_B 15 (_L _cqe3b_13) (_B 16 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L _cqe3b_1) (_L (_p _v8))) (_B 20 (_L _cqe3b_16) (_L _cqe3b_34))) (_B 23 (_B 22 (_L _cqe3b_35) (_L _cqe3b_36)) (_B 24 (_L _cqe3b_37) (_L _cqe3b_2)))) (_B 29 (_B 27 (_B 26 (_L _cqe3b_3) (_L _cqe3b_6)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_E (_a _v4 _v6) 20 (_V 13 0x12cc29b02080a68056429903720a500cfc29309570a48063029102ea0a34046828902190a200dc828369010300) (_C 8 0 (_C 11 20 (_V 14 0xe61d7b1cae1bb61ab3142f138411730f0a0db30cb30888020e010100) (_C 9 (-1) (_C 12 10 (_V 5 0x81f011e041d0110020b) (_C 11 21 (_V 4 0x220041f010f010a) (_C 16 1 (_V 15 0x806000e858c002a01f520a70b6f8299056a0a6032a42970fcd0a58598829418c00a40432028d16620a30864028840300a14b2e02823000) (_V 14 0x2b800a847c9829a0a060a640c4c2972d161cb20a504a402911a3a0a3064b0288015c0a1009e02830efa0a080a602812400)))) (_V 13 0x4a4029e1f260a68281829903130a5cb45872c8294015c0a4c68e828c192c0a2009e02830efa0a080a602812400))) (_V 13 0x626029c0ac80a6419102960f080a53a04c318029114c40a3407a428c10c80a20347c28309fc0a0817502811800))) 27 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h13.1,h13.2⟩,⟨h16.1,h16.2⟩⟩⟩,⟨⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩,⟨⟨h22,h24⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30,h33.1⟩⟩,⟨⟨h33.2,h34⟩,⟨h35,h4⟩⟩⟩,⟨⟨⟨h6,h9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal069
section ProofsRatioLocal269
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFx (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 10 (_B 8 (_L b) (_B 9 (_L v) (_L y))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 13 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqe3b_38) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_8) (_B 8 (_L _cqe3b_9) (_L _cqe3b_18))))) (_B 13 (_B 11 (_B 10 (_L _cqe3b_19) (_L _cqe3b_20)) (_B 12 (_L _cqe3b_10) (_L (_p _v7)))) (_B 15 (_B 14 (_L _cqe3b_11) (_L _cqe3b_12)) (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqe3b_1) (_L (_p _v1))) (_B 21 (_L (_p (_g _v1))) (_L (_p (_s (_a _v3 _v6) _v5))))) (_B 24 (_B 23 (_L _cqe3b_23) (_L _cqe3b_24)) (_B 25 (_L _cqe3b_25) (_B 26 (_L _cqe3b_2) (_L (_p _v2)))))) (_B 32 (_B 29 (_B 28 (_L _cqe3b_3) (_L (_p _v3))) (_B 30 (_L _cqe3b_6) (_B 31 (_L _0) (_L _0)))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_J 22 (_C 12 (-1) (_V 11 0x12500a78177029d02cd0a6821b829604f80a5008ac29204940a380b3428b02a70a080cd42810100) (_C 11 (-1) (_V 4 0x21f041e0110010d) (_C 13 (-1) (_V 12 0x47502a008ac0a7c177029d061d0a6c21b829604f80a5008ac29102cd0a2c23a828a02a70a080cd42810100) (_E (_a _v4 _v6) 0 (_V 13 0xbb70a8416682a008ac0a7c177029d02510a700d2429504f80a5008ac29102cd0a20187428302a70a082e8c2810100) (_J 23 (_V 11 0x1c902a1cb1c17700a5c080829504f80a5008ac29202cd0a2c071c28308830a08171c2810100) (_C 10 0 (_V 4 0x223011b01170105) (_V 14 0xb340a80456029f18740a8c0474bb7029912490a882cd029709f00a501158291059a0a2030e828411050a0932d02810200))))))) (_J 24 (_J 23 (_E (_a _v4 _v6) 0 (_C 11 (-1) (_V 12 0xb11829f09260a74433829a08670a6086e029710dc0a583ba029406810a48588c29010630a0869ec2810300) (_V 12 0x22b029f0bb70a78177029d02510a700b3429803490a5413e0294022b0a44187428302a70a082e8c2810100)) (_V 11 0x1c9029ecb1c17700a5c080829504f80a5008ac29202cd0a2c071c28308830a08171c2810100)) (_C 10 0 (_V 4 0x21f011b01170105) (_E (_a _v4 _v6) 2 (_C 3 2 (_C 12 (-1) (_V 5 0x1210422011a0116010e) (_C 11 (-1) (_V 4 0x22304220110010d) (_V 13 0xbb70a8030e829f08ac0a8c177029d02cd0a600d2429e059a0a5c13e0294022b0a44187428402a70a083bb02810100))) (_V 11 0x7610a84151c2a004cf0a74071c29b04340a640b3429804f80a5008ac29203b40a083b282810100)) (_V 12 0x1c902a0038e0a7c5dc029902020a780b3429704f80a5008ac29202cd0a2c071c28408830a087ce42810100)))) (_E (_a _v4 _v6) 0 (_C 11 (-1) (_C 10 0 (_V 5 0x220021f011601100105) (_V 12 0x24a02a0086e0a78177029d02cd0a680f6829604f80a5008ac29202cd0a2c125028402a70a082e8c2810100)) (_V 11 0x8ac0a7c21b829e05dc0a740b3429802510a5813e0294022b0a44187428302a70a082e8c2810100)) (_J 23 (_V 10 0x9260a780b3429817700a5f2c5813e0294022b0a48071c28308830a08171c2810100) (_C 10 0 (_V 4 0x220011b01170105) (_C 8 0 (_V 12 0x5dc02a1038e0a80249829e02020a632c5c13e0294022b0a4b2c2c071c28408830a08171c2810100) (_E (_a _v4 _v6) 1 (_V 5 0x4210322011d0116010c) (_C 12 (-1) (_V 12 0x49402a309260a880b3429a17700a640a4829604f80a5008ac29204940a380b3428b08830a0874dc2810100) (_C 11 (-1) (_V 4 0x22404230110010d) (_V 12 0x61d02a011580a90166c29d18740a641668298017b0a7c27c029404560a4430e82840b6b0a08ac602810200)))))))))) 30 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h17⟩⟩⟩⟩,⟨⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h30.1⟩,⟨h30.2,h31⟩⟩,⟨⟨h32,h33⟩,⟨h35,⟨h4,h5⟩⟩⟩⟩,⟨⟨⟨h6,h7⟩,⟨h9,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h29,h30,h33,h34,h4,h6,h9];linarith only[bad,h0,h1,h19,h29,h30,h34,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L n))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_38) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L _cqe3b_1) (_L (_p (_a (_s _v9 _v0) (_n 8))))))) (_B 12 (_B 10 (_B 9 (_L _cqe3b_26) (_L _cqe3b_16)) (_B 11 (_L _cqe3b_17) (_L (_p (_s _v2 _v6))))) (_B 14 (_B 13 (_L (_p (_a (_s _v4 _v3) _v5))) (_L (_p (_g (_a (_s _v4 _v3) _v5))))) (_B 15 (_L _cqe3b_27) (_L _cqe3b_2))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe3b_28) (_L _cqe3b_29)) (_B 19 (_L _cqe3b_30) (_L (_p (_s (_a _v0 (_n 1)) _v15))))) (_B 22 (_B 21 (_L _cqe3b_31) (_L (_p _v2))) (_B 23 (_L (_p (_s (_a _v4 _v6) _v2))) (_L _cqe3b_32)))) (_B 28 (_B 26 (_B 25 (_L _cqe3b_33) (_L (_p (_s _v3 (_m 3 _v8))))) (_B 27 (_L _cqe3b_3) (_L _cqe3b_6))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 18 (_V 12 0x476829b08e30a68437029310dc0a480c1029121b80a3c238028902db0a1c1ff028618b50a08fe642810500) (_J 8 (_J 14 (_V 10 0x119829811060a58080829108670a40c45828e06810a20054428319890a0823b82810300) (_J 20 (_V 11 0xc0c0a6c92b829a06400a5c654429410ce0a4c219c29243700a3c340828820c60a095ab82810600) (_C 8 0 (_V 10 0xe8b029c01070a5c495c29602020a44219c29002580a381a0428818820a0827d42810300) (_V 10 0x2ee029c061d0a680a4829909260a600b3429402020a3408ac28808830a08171c2810100)))) (_E (_a _v4 _v6) 0 (_V 10 0x4b4c29c06060a6c14b029807ad0a5c1eb429515690a401a042880bd60a08267c2810300) (_C 6 0 (_J 20 (_J 10 (_V 11 0xc0c0a6c19002970f5a0a54313c2942ad20a4c55a429243700a28340828820c60a084cf82810600) (_C 10 2 (_V 5 0x21e011d011a01140105) (_E (_a _v4 _v6) 3 (_V 12 0xe95829e32940a7c7c902972ad20a4c55a429204040a44b21428a0d020a2074ac28413ee0a08b1942810600) (_V 11 0x24ed0a7c07e42972ad20a4c55a429204040a45d2b028f0f5a0a28340828831190a0a0f982810600)))) (_J 10 (_V 10 0x249829c028f0a54124429402920a40080828d17700a2808ac28808830a080cd42810100) (_C 8 0 (_V 10 0x5dc029e09260a70124429402920a40080828d028f0a2808ac28808830a080cd42810100) (_V 10 0x2ee029e02920a64249829807230a50080828d028f0a2808ac28808830a08171c2810100)))) (_V 11 0x326c0a74313c29c01ff0a6c391829307230a489b9028f02050a34147828b04560a203c1c2820200))))) 28 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h29,h32⟩⟩⟩,⟨⟨⟨h33,h34⟩,⟨h35,h36⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨⟨h41,h42⟩,⟨h43,h44⟩⟩,⟨⟨h46,h5⟩,⟨h50,h51⟩⟩⟩,⟨⟨⟨h52,h53⟩,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 exact _go 20 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L ((k-r+w)/2)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqe3b_38) (_B 2 (_L (_p _v6)) (_L _cqe3b_0))) (_B 4 (_L (_p _v17)) (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)))) (_B 9 (_B 7 (_L (_p (_s _v1 (_m 32 _v16)))) (_B 8 (_L (_p (_g (_s _v1 (_m 32 _v16))))) (_L _cqe3b_8))) (_B 11 (_B 10 (_L _cqe3b_9) (_L _cqe3b_18)) (_B 12 (_L _cqe3b_19) (_L _cqe3b_20))))) (_B 20 (_B 16 (_B 14 (_L _cqe3b_10) (_B 15 (_L (_p _v7)) (_L _cqe3b_11))) (_B 18 (_B 17 (_L _cqe3b_12) (_L _cqe3b_13)) (_B 19 (_L _cqe3b_14) (_L _cqe3b_15)))) (_B 23 (_B 21 (_L _cqe3b_1) (_B 22 (_L (_p _v8)) (_L _cqe3b_16))) (_B 25 (_B 24 (_L _cqe3b_17) (_L _cqe3b_34)) (_B 26 (_L _cqe3b_35) (_L _cqe3b_36)))))) (_B 40 (_B 33 (_B 30 (_B 28 (_L _cqe3b_37) (_B 29 (_L _cqe3b_40) (_L _cqe3b_2))) (_B 31 (_L (_p _v2)) (_B 32 (_L _cqe3b_3) (_L _cqe3b_6)))) (_B 36 (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))) (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))))) (_B 47 (_B 43 (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))) (_B 45 (_B 44 (_L _0) (_L _0)) (_B 46 (_L _0) (_L _0)))) (_B 50 (_B 48 (_L _0) (_B 49 (_L _0) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))))))) (_C 5 38 (_V 12 0xc102a103920a80071c29f09280a74125029804300a5808ac29402cd0a34125028304f10a0843c42810100) (_C 11 17 (_V 13 0x10c02a202380a8412782a0511e04f80a7409f0298022b0a50086029202cd0a3409f028303e50a082aa42810100) (_C 5 39 (_V 13 0xddb0a8c22b02a201670a80187429f11d40a7423a82980cdc0a5808ac29302cd0a3423a8283071c0a0877cc2810100) (_J 23 (_C 10 10 (_V 13 0x28ae0a900e482a0161e0a7c1f2429a09590a6036e829615fc0a5408ac29402cd0a34515c28509590a0c13c42820100) (_C 16 1 (_V 14 0xec002a506080a900e482a0013d0a78064029809280a5c08ac29402cd0a34076028703040a10064028304f10a081f242810100) (_V 13 0x40002a50ab60a80155429f03040a681ed02980f680a5c1a0429408670a3600181ed02830ed30a08515c2810300))) (_C 10 10 (_V 13 0x28ae0a900e482a0161e0a7c1f2429a09590a6036e829615fc0a5408ac29402cd0a34515c28509590a0c13c42820100) (_J 28 (_C 16 1 (_V 14 0xec002a506080a900e482a009280a700640298013d0a5c08ac29402cd0a34076028703040a10064028304f10a081f242810100) (_V 13 0x40002a50ab60a80155429f0f680a700c1029a07b40a601a0429408670a3600181ed02830ed30a08515c2810300)) (_C 8 0 (_E (_a _v4 _v6) 22 (_V 13 0x7602a705780a9810c02a4047e0a8009f029c027c0a61445c08ac29402cd0a34086028404050a081f242810100) (_V 12 0xc0271cf80a9829582a0033d0a7c263029c010c0a6c263029806810a50219c28d0f330a08487c2810300)) (_E (_a (_s _v4 _v3) _v5) 36 (_V 12 0x8602a702380a8c12782a001c70a7c13e029d027c0a7009f0298022b0a500b3428d03e50a082aa42810100) (_C 12 9 (_V 4 0x127042801170110) (_C 11 19 (_V 4 0x22904280112010f) (_E (_a _v4 _v6) 22 (_V 13 0x25980a986ed82aa08ac0aa43d082a0061d0a7c23a829c08ea0a603370296022b0a4c1afc28e02cd0a3415802810100) (_C 5 41 (_V 12 0x1a582ab07240aa8071c29f17700a74125029c04940a6010c0296022b0a500b3428d08830a087ce42810100) (_C 13 19 (_V 14 0x33702ac02380aac22b02a9049e0a80187429f04f80a7409f029c027c0a6008ac29302cd0a3419b828c03e50a082aa42810100) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 12 10 (_V 14 0x4e502ae059a0ab008e02ab049e0a8013e029d027c0a7009f0298031e0a5c08ac29404e50a400b3428a03e50a082aa42810100) (_C 11 21 (_V 4 0x22f042e0112010f) (_C 3 23 (_V 13 0x17180a9838202b00e480abc23ac29f027c0a702e8829a027c0a6008ac29302ce0a440b3428d08830a080d2c2810100) (_C 10 11 (_V 4 0x2310130011f0105) (_E (_a _v4 _v6) 24 (_V 14 0x2f802a60eda0ac833702b108ac0abc23502a0027c0a7009f02985117022b0a4d44380b3428d066e0a102f382810100) (_C 16 1 (_V 12 0x403302320231012d041d0125011901170207010401020401) (_C 3 44 (_V 8 0x52603344033011d011c011a01180206) (_C 16 2 (_V 13 0x3b000ad40c102b403920a80071c29f09280a74064029c01900a6008ac29402cd0a34076028704f10a0843c42810100) (_V 13 0x40002b50ab60a80155429f0f680a741ed029c03040a681ed029806810a50219c28d80060ed30a088efc2810300))))))))) (_V 12 0x3920ab480ac071c29f04f80a7409f029c010c0a6809f0298022b0a500b3428d04f10a082ed42810100))))))))))))))) 33 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h12.1,h12.2⟩⟩⟩,⟨⟨h13.1,⟨h13.2,h16.1⟩⟩,⟨⟨h16.2,h17⟩,⟨h18.1,h18.2⟩⟩⟩⟩,⟨⟨⟨h19,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h27.1⟩,⟨h27.2,h28⟩⟩⟩,⟨⟨h29,⟨h3,h30⟩⟩,⟨⟨h31,h33.1⟩,⟨h33.2,h34⟩⟩⟩⟩⟩,⟨⟨⟨⟨h35,⟨h36,h4⟩⟩,⟨h5,⟨h6,h9⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal269
section ProofsRatioLocal169
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFw (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L g) (_L e))) (_B 5 (_B 4 (_L r) (_L k)) (_B 6 (_L w) (_L i)))) (_B 10 (_B 8 (_L b) (_B 9 (_L v) (_L y))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 13 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqe3b_39) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_B 4 (_L _cqe3b_7) (_L _cqe3b_4)))) (_B 7 (_B 6 (_L _cqe3b_5) (_L _cqe3b_8)) (_B 8 (_L _cqe3b_9) (_B 9 (_L _cqe3b_18) (_L _cqe3b_19))))) (_B 15 (_B 12 (_B 11 (_L _cqe3b_20) (_L _cqe3b_10)) (_B 13 (_L (_p _v7)) (_B 14 (_L _cqe3b_11) (_L _cqe3b_12)))) (_B 18 (_B 16 (_L _cqe3b_13) (_B 17 (_L _cqe3b_14) (_L _cqe3b_15))) (_B 19 (_L _cqe3b_1) (_B 20 (_L (_p _v8)) (_L (_p _v1))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_p (_g _v1))) (_L (_p (_s (_a _v3 _v6) _v5)))) (_B 24 (_L _cqe3b_23) (_B 25 (_L _cqe3b_24) (_L _cqe3b_25)))) (_B 28 (_B 27 (_L _cqe3b_2) (_L (_p _v2))) (_B 29 (_L _cqe3b_3) (_B 30 (_L (_p _v3)) (_L (_p (_a _v4 _v6))))))) (_B 36 (_B 33 (_B 32 (_L _cqe3b_6) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 6 0 (_C 10 1 (_J 23 (_C 12 (-1) (_V 11 0x13dc0a88177029f2d1b07a60a5c0ddc295034a0a4813dc28e2d0b023d0a080e7c2810100) (_C 11 (-1) (_V 4 0x22304220110010d) (_C 13 (-1) (_V 12 0x17160a9034a02a305dc0a7c2d7829c07a60a5c0ddc295034a0a44b42c2e2c28a023d0a080e7c2810100) (_E (_a _v4 _v6) 0 (_V 13 0x4ca02a55a240d280a8c265029f5a1603770a543b80293034a0a4405ec28c2d080b5e0a0c36082810100) (_C 2 0 (_J 24 (_V 11 0xc002a606c10a945dc0298032d0a580ddc295034a0a48b42c072828308190a0815a42810100) (_V 12 0x2d782a65a240d280a8c5dc029a09ee0a9c2ee029803770a540d282912d0808190a089b1c2810100)) (_J 24 (_C 11 0 (_V 13 0x1689827b82a55a2406b40a9c5dc029803770a540d28292035a0a40b420072828308190a0815a42810100) (_V 12 0xb49434a02a709940a705dc029809c10a580ddc295034a0a44b42c072828308190a0815a42810100)) (_C 10 0 (_V 4 0x228011c01180105) (_V 13 0x16899689034a02a317700aa05dc029a09ee0a9c0ddc295034a0a44b4202ee028408190a089b1c2810100)))))))) (_C 12 (-1) (_V 5 0x42202210117010e0105) (_C 11 (-1) (_V 4 0x22304220110010d) (_J 25 (_E (_a _v4 _v6) 0 (_V 12 0x4ca02a40d280a8c265029f2d195a1603770a543b80293034a0a4405ec28c0b5e0a0c36082810100) (_C 2 0 (_J 24 (_V 11 0xc002a506c10a905dc0298032d0a580ddc295034a0a48b42c072828308190a0815a42810100) (_V 11 0x2d782a50d280a8c5dc029a2d1909ee0a982ee029803770a540d2829108190a089b1c2810100)) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 1 (_C 3 1 (_C 11 0 (_J 24 (_V 9 0x12601250324022801270120041801100102) (_Z 24 39)) (_J 24 (_V 12 0xb49034a02a809940a705dc029809c10a580ddc295034a0a44b42c072828308190a0815a42810100) (_Z 24 39))) (_C 10 0 (_V 4 0x2280127011c0105) (_J 24 (_V 12 0xee251e980aa027b829f67191e980a60299429509de0a48802c3d302840e5d0a0868a42810300) (_V 12 0x1689434a02a317700aa05dc029a2d1909ee0aa40ddc295034a0a442ee028408190a089b1c2810100)))) (_J 24 (_V 11 0x27b82a6ee2567191e980a60299429509de0a48802c3d302830e5d0a0868a42810300) (_C 10 0 (_V 4 0x228011c01180105) (_V 12 0x34a0a99689429202a80a480a68b464409c0ddc295034a0a48149028404cf0a084c2c2810100)))))) (_E (_a _v4 _v6) 0 (_V 11 0x4b382a40d280a8c265029f2d1903770a543b80293034a0a4405ec28c0b5e0a0c36082810100) (_J 24 (_C 11 0 (_V 11 0x18002a509ee0a90b4645dc029803770a540d2829203000a40072828308190a0815a42810100) (_V 12 0x34a02a55a2409940a70b4645dc029809940a580ddc295034a0a44072828308190a0815a42810100)) (_C 10 0 (_V 4 0x226011c01180105) (_V 12 0x5af02a60d280a8cb47c5af029a2d1909670a940ddc295034a0a442d7828407ec0a0896e42810100)))))))) (_V 12 0x9ee0a840cb429f671e2d1b0abc0a680ddc295034a0a48b42c13dc28404ec0a084d482810100)) (_V 11 0x4d482a0032d0a7d9c78b4742af029a03770a540d282922d0b04ca0a0c13b02820100)) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h16.1⟩,⟨h16.2,⟨h17,h18.1⟩⟩⟩⟩,⟨⟨⟨h18.2,h19⟩,⟨h2,⟨h20.1,h20.2⟩⟩⟩,⟨⟨h27.1,⟨h27.2,h28⟩⟩,⟨h29,⟨h3,h30.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30.2,h31⟩,⟨h32,⟨h33,h35⟩⟩⟩,⟨⟨h4,h5⟩,⟨h6,⟨h7,h8⟩⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 linarith only[bad,h0,h1,h19,h29,h30,h33,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h45 : 0 <= r+i-2 \/ 0 <= D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 21 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_L b)))) (_B 12 (_B 10 (_B 9 (_L v) (_L y)) (_B 11 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L n))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqe3b_39) (_L (_p _v6))) (_B 3 (_L _cqe3b_0) (_L _cqe3b_7))) (_B 6 (_B 5 (_L _cqe3b_4) (_L _cqe3b_5)) (_B 7 (_L (_p _v7)) (_L _cqe3b_1)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a (_s _v9 _v0) (_n 8)))) (_L _cqe3b_26)) (_B 11 (_L _cqe3b_16) (_L _cqe3b_17))) (_B 14 (_B 13 (_L (_p (_a (_s _v4 _v3) _v5))) (_L (_p (_g (_a (_s _v4 _v3) _v5))))) (_B 15 (_L _cqe3b_27) (_L _cqe3b_2))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cqe3b_28) (_L _cqe3b_29)) (_B 19 (_L _cqe3b_30) (_L (_p (_s (_a _v0 (_n 1)) _v15))))) (_B 22 (_B 21 (_L (_al (_p (_s (_a _v3 _v6) (_n 2))) (_p (_s _v0 _v1)))) (_L _cqe3b_31)) (_B 23 (_L (_p _v2)) (_L (_p (_s (_a _v4 _v6) _v2)))))) (_B 28 (_B 26 (_B 25 (_L _cqe3b_32) (_L _cqe3b_33)) (_B 27 (_L (_p (_s _v3 (_m 3 _v8)))) (_L _cqe3b_3))) (_B 30 (_B 29 (_L _cqe3b_6) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 9 (_J 14 (_V 10 0x4d542972d115a102e2c0a38174c28d06940a240d9c28310320a0829e02810200) (_J 18 (_V 12 0x871429c38000a6c7a602931e980a48261c2913d300a3c7a6028a040e0a2473582882f350a09d9dc2810a00) (_C 10 0 (_V 4 0x21d011b010e0105) (_J 21 (_V 11 0xcb429c71ac0a6cf4c02991db70a540708293e11209870a4483902894dcd0a086abc2810a00) (_C 8 0 (_V 11 0x7a6029e1e980a744b3829b06c10a621c540cb429109de0a243d30284118a0a085bf02810300) (_V 11 0x196829e03940a74265029b09ee0a64b4540cb428d034a0a24072828408190a0815a42810100)))))) (_J 18 (_V 12 0x871429c2fe40a6c7a602931e980a48261c2913d300a3c6a2828a1cd60a2010382872f350a09d9dc2810a00) (_J 21 (_J 11 (_V 11 0x4c3829cce180abc0a58295429528860a4c510c2923d300a2c4ef02891cba0a0856e82810600) (_C 8 0 (_V 11 0xf4c029d130e0a733860295429528860a4c510c2920abc0a2c4ef02891cba0a0856e82810600) (_E (_a _v4 _v6) 3 (_V 6 0x31e051d01180115010f0106) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 10 3 (_V 9 0x31e0220011f011b040f010d010501020301) (_V 12 0x14aa0a804c3829cce1828860a4c510c2923d300a3c544428b13bc0a2429542841cba0a0974fc2810600)) (_V 11 0xa550a780cb429f0d820a4c1b04292222c0a3c0cb428d03940a2c1a502890d050a08a5a82810200))))) (_C 5 1 (_J 20 (_J 11 (_V 10 0x27b829d01ca0a5813dc29406c10a401b0428c17700a2c0d2828908190a080e7c2810100) (_C 8 0 (_V 10 0x5dc029e032d0a741b0429701ca0a5413dc290088b0a2c0d2828908190a080e7c2810100) (_V 10 0x2ee029e01ca0a6827b829906c10a540cb428d01ca0a2c0d2828908190a0815a42810100))) (_V 10 0x7a60299010f0a6023c829612790a50152c2910f4c0a4041c8289276e0a0833402810500)) (_V 9 0xf4c0a741b0429c03940a58360829504f70a441a5028909710a08091c2810200))))) 29 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h2,h29⟩⟩⟩,⟨⟨⟨h32,h33⟩,⟨h34,h35⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨⟨h41,h42⟩,⟨h43,h44⟩⟩,⟨⟨h45,h46⟩,⟨h5,h50⟩⟩⟩,⟨⟨⟨h51,h52⟩,⟨h53,h6⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h32 : 0 <= e-i := by clear * - no ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L g)) (_B 3 (_L e) (_L r))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L i) (_B 8 (_L b) (_L v))))) (_B 13 (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))) (_B 15 (_B 14 (_L ((k-r+w)/2)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (g/32)) (_L a)))))) (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqe3b_39) (_B 2 (_L (_p _v6)) (_L _cqe3b_0))) (_B 5 (_B 4 (_L (_p _v17)) (_L _cqe3b_4)) (_B 6 (_L _cqe3b_5) (_L (_p (_s _v1 (_m 32 _v16))))))) (_B 11 (_B 9 (_B 8 (_L (_p (_g (_s _v1 (_m 32 _v16))))) (_L _cqe3b_8)) (_B 10 (_L _cqe3b_9) (_L _cqe3b_18))) (_B 13 (_B 12 (_L _cqe3b_19) (_L _cqe3b_20)) (_B 14 (_L _cqe3b_10) (_L (_p _v7)))))) (_B 22 (_B 18 (_B 16 (_L _cqe3b_11) (_B 17 (_L _cqe3b_12) (_L _cqe3b_13))) (_B 20 (_B 19 (_L _cqe3b_14) (_L _cqe3b_15)) (_B 21 (_L _cqe3b_1) (_L (_p _v8))))) (_B 26 (_B 24 (_B 23 (_L _cqe3b_16) (_L _cqe3b_17)) (_B 25 (_L (_p (_s _v2 _v6))) (_L _cqe3b_34))) (_B 28 (_B 27 (_L _cqe3b_35) (_L _cqe3b_36)) (_B 29 (_L _cqe3b_37) (_L _cqe3b_40)))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L _cqe3b_2) (_B 32 (_L _cqe3b_3) (_L _cqe3b_6))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_L _0)))) (_B 41 (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))) (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))))) (_B 53 (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0)))) (_B 57 (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))) (_B 59 (_B 58 (_L _0) (_L _0)) (_B 60 (_L _0) (_L _0))))))) (_C 5 38 (_V 12 0x9870a841b042a009940a7c4f7029e09ee0a6433b829606940a51683427b828309710a0894202810200) (_E (_a (_s _v4 _v3) _v5) 35 (_V 12 0xcee0a8835142a113f90a804ca029f0ddc0a781bb82990d280a52d0341bb82830c6b0a088d182810400) (_E (_a _v4 _v6) 20 (_V 12 0x261c2a308240a80132829f04f70a6419dc29609200a540d282940b0e2d0d04f70a0c222c2810100) (_C 13 17 (_V 3 0x2240122010c) (_C 5 39 (_V 13 0x15a60a9568901a502a204ca0a7c5dc029e0bb80a644fe4296034a0a50b4282ee028308190a089b1c2810100) (_C 11 18 (_V 14 0x1b440a9835142a501680a904fe42a005860a7c377029e06ee0a6434a02940da20a4ad0281bb82830c6b0a088d182810400) (_C 13 18 (_V 14 0x4e7c0a9cd2802a60d450a944fe42a02d780a7c377029e06ee0a6434a0293b40d273e0a301bb82830c6b0a088d182810400) (_C 12 9 (_V 15 0x2d7802a80c740a9cd2802a60d450a944fe42a00ddc0a781bb82990d280a4cb5e029005860a2ed0281bb82830c6b0a088d182810400) (_C 11 19 (_V 4 0x22904280112010f) (_E (_s (_s (_a (_s (_m 2 _v4) _v5) (_m 3 _v6)) _v7) (_m 4 _v8)) 0 (_C 2 0 (_C 3 21 (_V 8 0x32c012b011b01190118021604150103) (_E (_a _v4 _v6) 21 (_V 12 0x4f70ab409202ac04ca0aac17702a002af0a64079c296034a0a50b4340abc283023d0a0822582810100) (_C 16 1 (_J 23 (_V 12 0xc1f0aa810dc003ae33420ab424e82ab04f70a7238f02970d280a52d03486e02872c830a0826142810400) (_Z 23 43)) (_J 23 (_V 13 0x7400ab826502ab06c10a800cb429b03940a641ca029706940a516834e8180e5028309710a0837fc2810200) (_Z 23 43))))) (_C 11 20 (_C 3 22 (_V 13 0xe7c2a30ee40ab444b02ac03cc0aac17702a00b450a644c4c296034a0a5022582922d0d0b450a0c08f42820100) (_C 16 1 (_J 29 (_V 13 0x6702a90299400eb87a602ad13dc0a80762829f3d300a744d542946713010e0a3453282871cba0a08d1482810600) (_C 10 11 (_V 14 0xf4c0ac027b82ac05dc0a801de429f07a60a741e982990bd50a580d2829404f70a48b4341e98285023d0a080e7c2810100) (_V 15 0x1a500aa553582b005b3000eb84ebc2ab2d202e2c0a784d542af13550a681a502935a0d2d980a1ca9ac28410050a0932002810200))) (_V 14 0x1a8a00eb84c382ac15a60a8039ac29f1e980a783d3029910720a50261c292e10d0d450a183d3028312d70a08fffc2810500))) (_C 12 10 (_V 4 0x42d022c01110110) (_C 11 21 (_V 4 0x22e042d0112010f) (_E (_a _v4 _v6) 21 (_V 13 0x400483af0100c00eb9356c2a0646e0a7c5e3429c36080a675eb02950d280a4d98402912cf70a3ad034d8202830400) (_C 10 10 (_V 14 0x75b0aa948482b00f100abc69402ae3fc50a7c795029b03770a64b41029506940a4d6834a42428503770a0c5e342820200) (_E (_a _v4 _v6) 22 (_V 14 0x2d980ac49cf82b01a500ab85be42a0031d0a7c0ddc2992d040a541a5029306c70a3968344e7c28403770a0c5e342810200) (_J 29 (_C 16 1 (_V 12 0xc1f0aa810dc003b233420ac424e829f8e3c0a7413dc29c0d280a52d03486e02872c830a0826142810400) (_C 6 0 (_E (_a _v4 _v6) 42 (_V 13 0x9870ad33b802b208240a80132829f04f70a642480295034a0a502c38b43419dc28604f70a0c222c2810100) (_C 17 1 (_C 1 64 (_V 10 0x92a0c36043512340533022b241d011c041a0902) (_C 16 2 (_V 3 0x203701360107) (_C 10 31 (_V 9 0x1238c0370533071f011c0519060609050503) (_C 16 3 (_V 14 0x310002b9130e0ae01b042a00d1f13dc0a759c641a502945a0d06200a1c261c284670309710a0844b02810200) (_V 13 0x7400ae41b042a009940a7c1ca029d032d0a6c0e5029906940a516834e8180e5028309710a0837fc2810200))))) (_V 12 0x86e02b5020a0ad09e042a02c8a0a7decf029d06770a7086e029927780a50087028d39ab0a091ad42810c00))) (_V 13 0xdff0acc1d002b206c10a80265029f07280a740cb429b03940a641a502945a0d3a0603940a0c25c42820200))) (_C 1 32 (_V 10 0x12a02330131022e011f0132011b011a01110102) (_C 16 1 (_V 3 0x203401330107) (_C 8 0 (_E (_a _v4 _v6) 42 (_V 13 0x9870adb3b802b408240a80132829f04f70a7413dc29909200a540d282940b0e2d0d06770a18222c2810100) (_C 16 2 (_V 13 0x92482aa08d6a00eddaba42b60107780ed41b1829f09850ac8225829c09850a6841c8294e10d46b50a1d343c2820500) (_V 13 0x7400adc4f702b506c10a801dd829f05b20a74043c29c05b20a641a502945a0d3a0609710a082f842810200))) (_E (_a _v4 _v6) 43 (_V 13 0x9870ad824802b5cee00ad020902a004ca0a7c13dc29d04f70a640d282940b0e2d0d06770a18222c2810100) (_C 3 44 (_V 8 0x33705354034011e011d011b01190206) (_C 11 41 (_V 13 0x33b82b80d450ad80d682a0031d0a7c85e029e03770a740ddc29906940a5019dc2925a0d0cd80a08b0b42810200) (_E (_a _v4 _v6) 44 (_V 13 0xb6602b91a500ae04e7c2b72d040ad45be42a016bc0a7c0ddc29d03770a641a5029306c70a3968345e342810200) (_C 16 2 (_V 10 0x12a403a02390137041e0132011a020701020401) (_C 10 32 (_V 10 0x63b403a0535031f011e011d011b011902060305) (_C 16 3 (_V 14 0x310002bc130e0aec1b042a00d1f13dc0a799c759c641a502945a0d06200a1c261c28409710a0894202810200) (_V 13 0x7400af01b042a009940a7c1ca029e03940a740cb429b03940a641a502945a0d3a0609710a08549c2810200))))))))))))))))))) (_E (_a _v4 _v6) 21 (_V 12 0x20902aa09870aac132829f04f70a6419dc29609200a540d282940b0e2d0d04f70a0c222c2810100) (_C 13 19 (_V 14 0x15a60aa907202a954d60ab0e35829f1e980a783d302990d450a5841c8293e10d2a6b0a303d3028312d70a08fffc2810500) (_J 29 (_C 3 21 (_V 12 0x119e0ab41b042ab04ca0a7c225829b05690a641d6c2960ae80a540d282942d0d05690a0c20642820100) (_C 10 10 (_V 4 0x22e012d011f0105) (_E (_a _v4 _v6) 22 (_V 13 0x27442aa06200abc33b82ae031d0a7c1e7029d03770a641a502945a0d06770a100ddc28306610a0844b02810200) (_C 16 1 (_V 13 0xf03803b021c50abc60f82ae05790a7dd4c029d032d0a7041c8294e10d1e070a1c307c284287d0a086c342810500) (_E (_a _v4 _v6) 43 (_V 13 0x8240aa8261c2b1cee00ac0132829f04f70a642480295034a0a502c38b43419dc28604f70a0c222c2810100) (_C 16 2 (_V 12 0xd2b003b228860ac467d829f5c240a74058c29c0c1f0a6c4ef0294010e0a34695828730960a0881d82810600) (_V 13 0x6c10aa81d002b209940a7c1ca029d032d0a6c0e5029906940a516834e8180e5028309710a0837fc2810200))))))) (_C 10 10 (_V 13 0x1b042aa36ae0ab8802429f11930a7409c429c04f70a6c464c29912740a581a502945a0d1b570a1425c42820200) (_E (_a _v4 _v6) 22 (_V 13 0x17702aa04f70abc12402ae02820a7c0abc29d02af0a64079c296034a0a50b4340920284023d0a0822582810100) (_C 8 0 (_C 16 1 (_V 14 0x184d803b1a4100ac0bd1c2af35a40ab815e42ad035a0a7015e429a17060a5004ec28d309b0a1c6b4828438af0a08ad602810700) (_V 13 0x6c10aa81d002b113dc0ac01dd829f05b20a74043c29c05b20a641a502945a0d3a0609710a082f842810200)) (_C 10 11 (_C 11 21 (_V 12 0x12a04320a310730031f031e031d031906160212010e0505) (_V 14 0x6c102b2355a0ac4b9b02b031c30a7c0ddc29d17530a6c0ddc29906940a4d684568346ab428510320a081d6c2810200)) (_E (_a (_s _v4 _v3) _v5) 40 (_V 14 0x5d4c2aa072e0ac86a282b1021c0ab03ddc29f2f540a78299429d0a650a644ef0294010e0a28351428419430a0972e02810600) (_J 23 (_Z 23 48) (_C 11 20 (_V 4 0x233013201170112) (_C 16 1 (_V 15 0x2d2a05b3000ed069402b354d60ac4b8b029e13550ab44d5429a13af0a5c1a502935a0d2d980a1ca9ac28410050a0932002810200) (_C 3 44 (_V 8 0x33540340530011e011d011b01190206) (_C 16 2 (_V 13 0x1b042aac4000ad8261c2b509940a7c4f7029e671d671906940a516834188028709710a0894202810200) (_V 13 0x6c10aa81d002b609940a7c1ca029e03940a740cb429b03940a641a502945a0d3a0609710a08549c2810200)))))))))))))))))))))))) 33 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h12.1⟩,⟨h12.2,h13.1⟩⟩⟩,⟨⟨⟨h13.2,h16.1⟩,⟨h16.2,h17⟩⟩,⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩⟩⟩,⟨⟨⟨h20.1,⟨h20.2,h27.1⟩⟩,⟨⟨h27.2,h28⟩,⟨h29,h3⟩⟩⟩,⟨⟨⟨h30,h31⟩,⟨h32,h33.1⟩⟩,⟨⟨h33.2,h34⟩,⟨h35,h36⟩⟩⟩⟩⟩,⟨⟨⟨⟨h4,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal169
end
section
section ProofsTMiddle69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
structure Middle69 (i v k r e w g a:ℤ) : Prop where
  shift : a+2*g-2*w<=k \/ r-2*w<=2*k
  three : g=0 -> v=1 -> k=1-2*w \/ 2+r-2*w<=2*k
  small : g=0 -> r=1 -> w=1 -> False
  large : w<=r+i \/ 2*w+e<=r+2*g+2*i \/ 10*w+4*e<=8*r+8*g+10*i+4
private theorem uCXR {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (full:r<=q) (spill:r+2*i<2*w) :
    2*w+e<=r+2*g+2*i \/ 10*w+4*e<=8*r+8*g+10*i+4:=by
  have h:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  by_cases hm:q<=(m+1)/2+b+i
  ·left;omega
  right;omega
private theorem uCXS {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection ->
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Middle69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w;omega
  have nq:0<=n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have apply_cost:=uCXR p.second_factor p.wronskian sr p.middle_lower shift fee
  have tri:=p.root_triangle
  change Middle69 _ _ _ r _ w _ _
  constructor
  ·omega
  ·intro g v
   have kt:kind=.three:=by clear * - v;cases kind <;> simp_all [TerminalSiteKind.threeCredit]
   have tp:=p.polar_triangle
   have a:=p.three_leading kt
   have cap:=p.three_effective_pole_cap kt
   have m:=p.effective_pole_nonneg
   omega
  ·intro g er ew
   have en:n.finalSource=1:=by
    have v:=p.second_source_simple
    unfold r at er
    omega
   have ho:kind.isNode=0:=by
    by_contra hn
    have ok:kind.isNode=1:=by clear * - hn;cases kind <;> simp_all [TerminalSiteKind.isNode]
    have he:=p.originY1 ok
    rw[if_neg (by omega)] at he
    omega
   have iz:kind.lowAllowance=0:=by
    clear * - ho;cases kind <;> simp_all [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   have qr:r<=n.wronskianOrder:=by
    have u:=p.uiX
    have a:=p.first_numerator_nonneg
    have b:=p.second_factor
    have q:=p.wronskian
    omega
   have c:=apply_cost qr (by omega)
   omega
  ·by_cases z:w<=r+kind.lowAllowance
   ·exact Or.inl z
   right
   have u:=far (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u
   have ki:=st.k
   have ii:=st.ii
   have rn:=st.rn
   change 0<=r at rn
   have h:=p.shift_triangle
   exact apply_cost (by omega) (by omega)
theorem uqy {strong:Bool} (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame strong j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Middle69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uCXS p fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) -> _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69
section ProofsTZ5Locator67
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
structure Split (Y₀ : E) : Prop where
 nz : Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l : ℕ, l < 4 -> ∃ V : E, ∂ V = 0 /\ ∂ Y₀ = V^(2^l)
 split : ∀ l : ℕ, l < 4 -> ∃ P V : E, P ≠ 0 /\ (∀ x, 0 <= ord x P) /\
   spatialDegree P < 2*(2:ℤ)^l /\ Y₀/∂ Y₀ = P + (V^2)^(2^l)
lemma nz {A:E} (d : ∂ A ≠ 0) : A ≠ 0 := by
 intro h
 apply d
 rw[h, umm]
lemma uzS (A:E) : ∂ (A^2) = 0 := by
 rw[pow_two, ugO, mul_comm A, CharTwo.add_self_eq_zero]
lemma add_zero (A:E) : A + A = 0 := CharTwo.add_self_eq_zero _
lemma cancel_pow (a b:E) (d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d
lemma ds_shift {A V:E} (dv:∂ V=0) : ∂ (A+V)=∂ A := by
 rw[ufR,dv, _root_.add_zero]
lemma uDIR {l:ℕ} (small:l<4) {p n a b:ℤ} (power:p=(2:ℤ)^l)
 (low:n-n%2 <= p*a) (hi:a-a%2 <= b) : max (n-n%16) (n+2-(n+2)%16-4) <= p*b := by
 rw[max_le_iff]
 subst p
 interval_cases l <;> norm_num at * <;> omega
lemma uAk3 {A:E} (an:A≠0) (da:∂ A≠0) (x:F) :
 ord x (A/∂ A)<=ord x A%2 := by
 rw[ord_div x an da]
 have:=ugV x an da
 omega
lemma uAk0 {A:E} (an:A≠0) (da:∂ A≠0) :
 1 <= spatialDegree (A/∂ A) := by
 rw[ufz an da]
 have:=ujh A da
 omega
variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}
lemma shifted (s:Split Y₀) (A:E) (sm:l<4)
 (eq:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 ∃ P W:E, P≠0 /\ (∀x,0<=ord x P) /\ spatialDegree P<2*(2:ℤ)^l /\
  W≠0 /\ ∂ W=∂ U /\ A+P=W^(2^l) := by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[ufR,uzS,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[cancel_pow,<-eq,de,<-add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]
lemma uBDf (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) <= 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=uAk0 mn dm
 rw[ufz (pow_ne_zero _ du) (pow_ne_zero _ an),udA du,
   udA an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega
lemma uAkz (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) :
 -2*(ord x M%2) <= ord x ((∂ U)^(2^l)/(M/∂ M)^2) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=uAk3 mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,
   ord_pow x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l <;> norm_num at * <;> omega
variable {f:FractionRing (Polynomial F)}
lemma derivative_one : ∂ (1:E) = 0 := by
 rw[<-one_pow (2:ℕ),uzS]
lemma near_order (df:∂ f≠0) (x:F) :
 ord x (f+1)-ord x (f+1)%2 <= ord x (∂ f) := by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=ugV x (nz dn) dn
 rwa[dz] at b
lemma near_unit (s:Split Y₀) (df:∂ f≠0) (x:F)
 (ey:0<=ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:12<=ord x (f+1)) :
 ord x (∂ (Y₀*f))=0 := by
 have lo:=near_order df x
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df]
   omega)
 rw[ugO,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]
lemma uAWf (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (x:F)
 (uy:ord x (∂ Y₀)=0) (fu:ord x f=0) (pos:0<ord x Y₀+ord x (∂ f/f)) :
 ord x (∂ (Y₀*f))=0 /\
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀ := by
 rw[ord_div x df (nz df),fu,sub_zero] at pos ⊢
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df,uy,fu]
   omega)
 have unit:ord x (∂ (Y₀*f))=0:=by
  rw[ugO,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]
 refine ⟨unit,?_⟩
 have eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[ugO]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[eq,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) df,ord_pow x s.nz,ord_mul x dm s.dy,unit,uy]
 norm_num
 omega
lemma uCa8 (df:∂ f≠0) (x:F) (fu:ord x f=0) (on1:ord x (f+1)%2=1) :
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 rw[ord_div x df (nz df),fu,sub_zero,<-dz]
 exact (uq2 x (nz dn) on1).2
lemma near_D (df:∂ f≠0) (x:F) (fu:ord x f=0) :
 ord x (f+1)-ord x (f+1)%2<=ord x (∂ f/f):=by
 rw[ord_div x df (nz df),fu,sub_zero]
 exact near_order df x
lemma uDF4 {g e D c b p:ℤ} (sm:l<4) (hp:p=(2:ℤ)^l) (gd:32∣g)
 (ord:p*c=D+2*e) (der:c-c%2<=b) :
 D-8<=p*b-2*e /\ (g-2*e<=p*b-2*e \/ 2*D-g+2*e<=p*b-2*e) := by
 subst p
 interval_cases l <;> norm_num at * <;> omega
def uAoj (e D y:ℤ) : Prop :=
 ∀g:ℤ, 32∣g -> D-8<=y /\ (g-2*e<=y \/ 2*D-g+2*e<=y)
lemma ratio_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 uAoj (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=uAWf s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     ord_pow x du,ord_pow x (div_ne_zero mn dm),ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact uDF4 sm rfl gd ord (ugV x (nz du) du)
 have lo:=near_D df x fu
 have bound:=uAkz s mn dm sm eq du x
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega
lemma uA8Q (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0)
 (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ)) (x:F)
 (ey:0<=ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 (ord x (∂ f/f)+2*ord x Y₀)%16=0 := by
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·have h:=(uAWf s df dm x uy fu pos).2
  have rn:R≠0:=by
   intro rz
   have z:ord x (0:E)=0:=by simp[ord]
   rw[eq,rz,zero_pow (by decide : (16:ℕ)≠0), z] at h
   omega
  rw[eq,ord_pow x rn] at h
  norm_num at h
  omega
 have lo:=near_D df x fu
 omega
lemma uDLl (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Y₀) (nh:12<=ord x (f+1)) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4) <= (2:ℤ)^l*ord x (∂ U) := by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,<-hv,<-eq,mul_add,mul_one,ufR]
 have dz:∂ (U+V)=∂ U:=ds_shift dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Y₀*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=ugV x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,ord_pow x nn,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz fn)] at h
 have q:=ugV x nn dn
 rw[dz] at q
 exact uDIR sm rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 <= (2:ℤ)^l*ord x (U+V)) q
lemma uDPn (s:Split Y₀) (A R:E) (eq:A+Y₀/∂ Y₀=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0) : 16 ∣ ord x A := by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,<-eq,de,<-add_assoc,
   add_assoc (A+P),<-pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=uiJ x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn; apply z.1
  rw[h,hn,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[<-z.2,h,ord_pow x n]
 norm_num
def tariff (m:ℤ):ℤ := if 8<=m%16 then -8 else if 4<=m%16 then -4 else 0
lemma floor_log {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4<=1)
 (lo:a-a%2<=b) (bd:t-p*a<=t%2) (dv:t-p*a<0 -> 16 ∣ t-p*a) :
 tariff t<=p*(b-a) := by
 have alt:t-p*a=0 \/ t-p*a=1 \/ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (dv n))
  omega
 clear dv
 unfold tariff
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega
lemma uA8P (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4<=1) :
 tariff (ord x M) <= ord x ((∂ U/U)^(2^l)) := by
 have un:=nz du
 have b:=uAk3 mn dm x
 have d:=uDPn s _ R eq (div_ne_zero mn dm) x
 rw[ord_div x mn dm,de,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[ord_pow x (div_ne_zero du un),ord_div x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[<-de]
  exact uzS (rationalOdd M)
 exact floor_log pos sm rfl tw (ugV x un du) b d
lemma log_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (de:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Y₀) (eu:ord x Y₀<=1) (uy:ord x (∂ Y₀)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:tariff (ord x (Y₀*f))<=ord x ((∂ U/U)^(2^l))) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4)<=ord x ((∂ U/U)^(2^l)) := by
 by_cases h:ord x Y₀+ord x (f+1)<14
 ·rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold tariff at lo
  rw[max_le_iff]
  split_ifs at lo <;> omega
 have q:=uDLl s df sm de du x ey (by omega)
 have z:=near_unit s df x ey uy fu (by omega)
 rw[de,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[ord_pow x (div_ne_zero du (nz du)),ord_div x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q
def Near (Y₀ f:E) (x:F) : Prop :=
  0<=ord x Y₀ /\ ord x Y₀<=1 /\ ord x (∂ Y₀)=0 /\ ord x f=0 /\ 0<ord x (f+1)
def First (Y₀ f T:E) : Prop :=
  (∀x:F,-2*(ord x (Y₀*f)%2)<=ord x T) /\
  ∀x:F, Near Y₀ f x -> uAoj (ord x Y₀) (ord x (∂ f/f)) (ord x T)
def Second (Y₀ f T:E) : Prop :=
  (∀x:F,tariff (ord x (Y₀*f))<=ord x T) /\
  ∀x:F, Near Y₀ f x -> (ord x (∂ f/f)+2*ord x Y₀)%16=0 /\
   max (ord x (f+1)+ord x Y₀-(ord x (f+1)+ord x Y₀)%16) (ord x (f+1)+ord x Y₀+2-(ord x (f+1)+ord x Y₀+2)%16-4)<=ord x T
theorem three (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4<=1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) \/
 ∃ T:E, spatialDegree T<=0 /\ (First Y₀ f T \/ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>uA8P s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨uA8Q s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s mn dm hs eq du,Or.inl ⟨uAkz s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma uAju {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
theorem extN5 {a:K[X]} (ha:a≠0) : ext (planeMap a)≠0 :=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (uAju ha)
theorem z5dy67 : rationalDerivative (ext (A.terminalY B))=(ext (planeMap B.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
 rw[uh8,ufU,dy₀,map_pow,map_pow]
private lemma ratio5 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
theorem uAX9 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 Z5.Split (ext (A.terminalY B)) := by
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,<-pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B),?_,?_,?_⟩
 ·rw[dy]
  exact pow_ne_zero _ ee
 ·intro l sm
  refine ⟨(e₀^(2^(6-l)))^2,Z5.uzS _,?_⟩
  rw[dy,<-pow_mul,<-pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l sm
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply ratio5 (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP (l+1) (by omega)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have hc:c^(2^(l+1))=a₀^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
 let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-l)))/c
 refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
 ·intro x
  rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj]
  simp
 ·rw[ufz (extN5 ln) (pow_ne_zero 4 an),udA an,
     uec jK _ (uAju ln),uec jK _ (uAju (C_ne_zero.mpr A.gamma_ne))]
  simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at deg
  exact_mod_cast deg
 ·rw[eq,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,<-pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,hc,Z5.cancel_pow,<-pow_mul (j₀/e₀),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      <-add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqea6_0:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2125 _v0) (_m 2119 _v1)) (_m 2114 _v4)) (_m 1311 _v2)) (_m 1064 _v3)) (_m 3474 _v5)) (_m 25 _v6)) (_m 1509 _v7)) (_m 5 _v9)) (_m 1060 _v10))))
private abbrev _cqea6_1:_F:=(_p (_s (_a (_s (_s (_m 2 _v0) _v2) (_m 4 _v7)) (_m 3 _v5)) _v6))
private abbrev _cqea6_2:_F:=(_p (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2))
private abbrev _cqea6_3:_F:=(_p (_g (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2)))
private abbrev _cqea6_4:_F:=(_p (_s (_a _v9 (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _cqea6_5:_F:=(_p (_a (_s (_n 1) (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _cqea6_6:_F:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 4 _v14)))
private abbrev _cqea6_7:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 4 _v14)))
private abbrev _cqea6_8:_F:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 2 _v13)))
private abbrev _cqea6_9:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 2 _v13)))
private abbrev _cqea6_10:_F:=(_p (_s (_a (_a _v10 (_m 2 (_a (_s _v0 _v1) _v2))) (_m 2 _v4)) (_m 4 _v13)))
section ProofsMid72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0<=y+i
 odd:0<g -> 3<=r -> e=1 -> a<=1 -> (i=0 \/ a=1) -> 2<=y
 third:0<g -> 3<=r -> e=1 -> a=0 -> i=0 -> 3<=y
 even:e=0 -> i=0 -> a=2 -> 2<=y
 zero:k=0 -> r=1 -> g=0 -> w=0 -> i=0 -> 2<=y
private theorem uCXL {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 Mid72 kind.lowAllowance n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have ys:=p.first_source_simple
 have nl:=p.middle_lower
 have tl:=p.uiX
 have hi:kind.lowAllowance<=1:=by cases kind <;>decide
 have cn:=p.cross_polynomial_nonneg
 have sr:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have origin (hg:0<n.secondNumerator) (he:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have node:kind.isNode=1:=by
   have alt:kind.isNode=0 \/ kind.isNode=1:=by cases kind <;>decide
   exact alt.resolve_left (fun hh=>by have:=p.exteriorY1 hh hg;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have nn:=p.first_denominator_nonneg
  have hf:0<n.firstNumerator:=by omega
  rw[p.originY node,if_pos hf]
 constructor
 ·omega
 ·intro hg hr he ha ha'
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro hg hr he ha hi0
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro he hi0 ha;omega
 ·intro hk hr hg hw hi0
  have fn:=p.first_numerator_nonneg
  have phi:=p.phi_eq
  have w:=p.w_eq
  have pt:=p.root_triangle
  have pol:=p.polar_eq
  omega
theorem uA8z (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    : Mid72 (ucY D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
      (ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  exact uCXL p
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMid72
section ProofsTLocalF3std64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF3std64
section ProofsRatioVolume70
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFy (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L k) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L g) (_L e)) (_B 6 (_L i) (_L b)))) (_B 11 (_B 9 (_B 8 (_L v) (_L ((r-e)/2))) (_B 10 (_L D) (_L y))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((k-r+w)/2))) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqea6_0) (_L (_p _v5))) (_B 3 (_L (_p (_s _v5 _v6))) (_L (_p (_s _v1 _v4))))) (_B 6 (_B 5 (_L (_p (_s (_s _v1 _v4) (_m 2 _v8)))) (_L (_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))))) (_B 7 (_L _cqea6_2) (_B 8 (_L _cqea6_3) (_L _cqea6_4))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12)))) (_L _cqea6_5)) (_B 12 (_L (_p (_a _v9 (_n 1)))) (_L (_p _v6)))) (_B 15 (_B 14 (_L _cqea6_6) (_L _cqea6_7)) (_B 16 (_L _cqea6_8) (_B 17 (_L _cqea6_9) (_L _cqea6_10)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_p (_a _v10 (_n 2)))) (_L (_p _v7))) (_B 21 (_L (_p _v3)) (_L (_p (_g _v3))))) (_B 24 (_B 23 (_L (_p (_s (_a _v1 _v5) _v2))) (_L (_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2)))))) (_B 25 (_L (_p (_s (_n 1) _v4))) (_B 26 (_L (_p _v1)) (_L (_p (_a _v0 _v5))))))) (_B 31 (_B 29 (_B 28 (_L _cqea6_1) (_L _0)) (_B 30 (_L _0) (_L _0))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_C 8 0 (_C 13 (-2) (_V 12 0x1d2e0a74179429b24010a685064428029510900a483a5c29005810a30502c49c428398010400) (_C 14 (-1) (_V 13 0x2fb7029e42400a74179429b24010a685064428029510900a44bedc28e05810a30502c49c428398010400) (_C 13 (-1) (_V 4 0x21f041e0110010d) (_C 14 0 (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 1 (_C 12 (-1) (_V 13 0x35920a88c6c029f0d6c0a6c6ae82980c780a5490042930c6c0a44348428c0f0b1ac90a285b9028372010300) (_J 23 (_E (_a _v0 _v5) 0 (_V 13 0x1ac40a8c2888424029f0d620a6c285810a02952fa30a4c10902910d490a301420422828326010100) (_V 12 0x36382a30d21149c0a801864297051604280a54109029205270a38142c0c6c28326020100)) (_V 4 0x21c011801170105))) (_V 12 0xd670a841e702a00f160c780a548fb42930c6c0a48079c28e0d1c0a303c2c5b7c28372010300)) (_V 12 0x156a02a005e50a6c8fb429824010a58428029510900a4855a828d05810a30502c4a1428398010400))))) (_V 12 0x74e829c084d0a6c079c29801f10a582140295156a0a4c2120292081b0a30282c3a742844c010200)) 28 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h17⟩⟩⟩⟩,⟨⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30.1,h30.2⟩⟩,⟨⟨h31,h33⟩,⟨h6,⟨h7,h8⟩⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h37 : 0 <= 2*r+i-w := by clear * - wc;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 linarith only[bad,h0,h19,h2,h29,h3,h30,h33,h37,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h45 : 0 <= r+i-2 \/ 0 <= D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 20 (_B 9 (_B 4 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_L g))) (_B 6 (_B 5 (_L e) (_L i)) (_B 7 (_L b) (_B 8 (_L v) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L D) (_L y)) (_B 12 (_L (0:ℤ)) (_B 13 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L (0:ℤ))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L n)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqea6_0) (_B 2 (_L (_p _v5)) (_L (_p (_s _v5 _v6))))) (_B 5 (_B 4 (_L (_p (_s _v1 _v4))) (_L (_p _v6))) (_B 6 (_L (_p _v7)) (_L (_p (_a (_s _v10 _v9) (_n 8))))))) (_B 10 (_B 8 (_L (_al (_p (_a (_s _v10 _v3) (_m 2 _v4))) (_p (_s (_a (_s _v10 (_m 2 _v9)) _v3) (_m 2 _v4))))) (_B 9 (_L (_p (_s _v3 (_n 32)))) (_L (_p (_s _v4 _v5))))) (_B 12 (_B 11 (_L (_p (_a (_s _v0 _v1) _v2))) (_L (_p (_g (_a (_s _v0 _v1) _v2))))) (_B 13 (_L (_al (_p (_g _v7)) (_p (_s _v1 (_n 2))))) (_L (_p (_s (_s (_n 1) _v5) _v7))))))) (_B 21 (_B 17 (_B 15 (_L (_p (_a (_s (_a _v1 _v5) _v3) _v9))) (_B 16 (_L (_p (_s (_a (_s (_m 2 _v1) (_m 3 _v2)) (_m 3 _v5)) (_m 4 _v7)))) (_L (_al (_p (_a (_a (_s _v18 (_m 2 _v3)) _v2) _v1)) (_p (_a (_a (_s (_m 2 _v18) (_m 2 _v3)) _v1) _v5)))))) (_B 19 (_B 18 (_L (_p (_s (_a _v9 (_n 1)) _v18))) (_L (_al (_p (_s (_a _v1 _v5) (_n 2))) (_p (_s _v9 _v3))))) (_B 20 (_L (_al (_p (_s (_a _v1 _v5) (_n 6))) (_p (_a (_s _v9 _v3) (_n 2))))) (_L (_p _v4))))) (_B 24 (_B 22 (_L (_p (_s (_a _v0 _v5) _v4))) (_B 23 (_L (_p (_s (_s (_a (_s (_m 3 _v0) _v1) (_m 3 _v5)) (_m 4 _v7)) _v6))) (_L (_p (_s (_n 1) _v4))))) (_B 26 (_B 25 (_L (_p (_a _v0 _v5))) (_L _cqea6_1)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 12 0x18ac29702120a58085c29504290a4410a429003180a3c100c28d042a0a20109028612c60a1407e42840100) (_E (_s _v10 _v3) (-1) (_J 7 (_J 12 (_V 11 0x14686b602950a0e0bca0a3028f828b0208084d0a1c1918283320210010200) (_V 11 0x1e270a5c900429505e50a3c503849c428c02cd0a2c10204240287640220010400)) (_J 18 (_E (_a _v0 _v5) 0 (_V 7 0x41b011601150112010904050104) (_J 19 (_V 12 0x426829614e10a4cc73829118e70a4028f828f2cc00a3490241820636028774c20a1440102840600) (_J 12 (_V 11 0x35b029b05250a4c0ca028e03150a340b4028c051f0a2c18240420109028719020100) (_V 11 0x24010a6d9064821029305810a3ec038475428c03950a2c6024102042402870400)))) (_V 4 0x11a021402120107))) (_V 11 0x109029a04e30a600da829501b50a3c14380423bc141360283190208010100))) 26 ⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h11,h2⟩,⟨h3,h32⟩⟩⟩,⟨⟨h33,⟨h34,h36⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨h41,⟨h42,h43⟩⟩,⟨⟨h44,h45⟩,⟨h46,h5⟩⟩⟩,⟨⟨h50,⟨h51,h6⟩⟩,⟨⟨h8,h9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h32 : 0 <= e-i := by clear * - no ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 25 (_B 10 (_B 5 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_B 4 (_L g) (_L e)))) (_B 7 (_B 6 (_L i) (_L b)) (_B 8 (_L v) (_B 9 (_L ((r-e)/2)) (_L D))))) (_B 15 (_B 12 (_B 11 (_L y) (_L a)) (_B 13 (_L ((k-r+w)/2)) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (g/32))))))) (_B 36 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqea6_0) (_L (_p _v5))) (_B 3 (_L (_p (_s _v5 _v6))) (_L (_p _v11)))) (_B 6 (_B 5 (_L (_p (_s (_s _v1 _v4) (_m 2 _v8)))) (_L (_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))))) (_B 7 (_L (_p (_s _v3 (_m 32 _v19)))) (_B 8 (_L (_p (_g (_s _v3 (_m 32 _v19))))) (_L _cqea6_2))))) (_B 13 (_B 11 (_B 10 (_L _cqea6_3) (_L _cqea6_4)) (_B 12 (_L (_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12)))) (_L _cqea6_5))) (_B 15 (_B 14 (_L (_p (_a _v9 (_n 1)))) (_L (_p _v6))) (_B 16 (_L _cqea6_6) (_B 17 (_L _cqea6_7) (_L _cqea6_8)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqea6_9) (_L _cqea6_10)) (_B 21 (_L (_p (_a _v10 (_n 2)))) (_L (_p _v7)))) (_B 24 (_B 23 (_L (_p (_s _v3 (_n 32)))) (_L (_p (_s _v4 _v5)))) (_B 25 (_L (_p (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1))) (_B 26 (_L (_p (_g (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1)))) (_L (_p (_s (_s (_a (_m 2 _v1) _v5) (_m 4 _v7)) _v2))))))) (_B 31 (_B 29 (_B 28 (_L (_p (_s (_a (_a (_s (_a (_m 4 _v3) (_m 4 _v1)) (_m 2 _v4)) (_m 5 _v5)) (_n 2)) (_m 5 _v2)))) (_L (_p (_s (_s (_n 1) _v5) _v7)))) (_B 30 (_L (_p (_s (_n 1) _v4))) (_L _cqea6_1))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_B 54 (_B 45 (_B 40 (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))) (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))) (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_B 53 (_L _0) (_L _0)))))) (_B 63 (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_B 62 (_L _0) (_L _0))))) (_B 67 (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_L _0))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))))))) (_E (_a _v0 _v5) 20 (_V 12 0x127f0a7c359829e08420a74208429c08470a60319829637d40a5410902940d4d0a381434211c2830100) (_E (_a _v0 _v5) 21 (_C 14 10 (_C 8 10 (_V 11 0x4220421011f011d011c011802160115011002050103) (_C 19 1 (_V 15 0x20f000e8c92e82a23aac0a84905429f05e50a78506042402940eab0a40160428e140d10780a1c4974284140384010400) (_V 13 0x633003a3127f0a80359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100))) (_V 8 0x8210420011e021d011a0815020f010e)) (_C 14 10 (_V 13 0x63302a10c800a80040029e020f0a7407b829c02140a602454109029406330a439c38143408502830100) (_C 13 21 (_V 4 0x22204210112010f) (_C 1 21 (_V 13 0x41ec2a310900a881480422829d02070a703dec29a02140a60e83829504240a4c1434085028319020100) (_C 8 10 (_V 4 0x2240123011d0105) (_C 19 1 (_V 14 0x1c64800e940404d03a4d6240a8875e429e479e0a74900429b1d470a50d6242931b850a3990378c90287809a0a100be02811400) (_C 1 42 (_V 8 0x3264025011c011a0118051502060103) (_E (_a _v0 _v5) 42 (_C 13 41 (_C 14 20 (_V 14 0xa0000a943b302a906000a78123c29d046e0a70125029816890a54109029403b30a40179c28e050d05000a1812502830100) (_V 4 0x42902280112010f)) (_V 13 0x7bc42a70e7b0a9842402a80f7b0a78422829d01ee0a70085029839f50a5410902930f620a38143408502830100)) (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 0 (_C 7 0 (_C 19 2 (_C 14 21 (_V 13 0x16e40a9c84702ab85000aa83dbc2a903280aa00c5829c051704240a50211c290050d04280a1c0d042820100) (_V 13 0x258102ab063e000ea8c7002a90e9a0aa05b7c29d0e8d0a702dc829b04240a50960428f050d31f00a1c3acc2820100)) (_C 13 63 (_E (_a _v0 _v5) 63 (_V 13 0x49fc2ac018cc00ea8359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_V 13 0x32002ac0c660aac040029e020f0a7407b829c02140a602454109029406330a4b9c38143408502830100)) (_E (_a _v0 _v5) 64 (_C 8 31 (_V 10 0x82d042b0128061d011c031a0915021104050102) (_V 14 0x1cf60ab47bc42ac10900aac3dec29e020f0a7407b829c02140a60e7d429504240a4c3d8828e050d0e7b0a1008502830100)) (_C 19 3 (_V 12 0x637800eb52c082ac567d0aa4539c2a8107a0a7452cc29c08470a6c4240294140d31bc0a1c552c2820400) (_C 4 0 (_V 13 0x3d540ab834002ad18e70a7849fc29a0cac0a602f202978a3a0a54636029418510a387835a01832b02830600) (_E (_a _v0 _v5) 85 (_C 14 42 (_E (_a _v0 _v5) 84 (_V 13 0x49fc2b1018cc00eb4359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_V 13 0x32002b118cc0ac0040029e020f0a7407b829c02140a602454109029406330a439c38143408502830100)) (_V 8 0x830042f011e021d011a0815020f010e)) (_C 8 42 (_V 9 0x430022f0128021d011c011a011502050102) (_C 19 4 (_V 13 0x18aa003b196040ac0a60429e03b00a7407c429b6b120a54a5a029428870a38c834c5502874b020a1005f02810a00) (_C 1 106 (_V 8 0x3324031011c011a0118051502060103) (_E (_a _v0 _v5) 106 (_C 13 105 (_V 14 0x7660ad280002b106000a7823f429d04940a6011b8297121b0a54109029403b30a48179c28e050d05000a1812502830100) (_V 13 0x42402b41ef10acc39ec2b20f7b0a7849e029d02140a6007b829738070a5410902930f620a38143408502830100)) (_C 14 53 (_V 13 0x63302b40c800acc040029e02180a74079429c02140a60245c109029406330a439c38143408502830100) (_C 13 107 (_V 4 0x23504340112010f) (_E (_a _v0 _v5) 107 (_V 8 0x4360435011e021d011a08150211010e) (_C 8 53 (_V 9 0x43702360128021d011c011a011502050102) (_C 3 162 (_V 12 0x31540ae258102b729810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 5 (_V 3 0x203901380107) (_C 8 63 (_V 10 0x63a4039031d011c011a01180515020603050103) (_C 3 192 (_V 12 0x31540aee58102ba29810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 6 (_V 3 0x203c013b0107) (_C 2 298 (_V 13 0x49fc2bd0319800ef0213429e10840a744238298156a0a542120294081b0a3828346330286108e0a0c08f42810200) (_C 12 148 (_V 13 0x31982be06400af41d0029e08420a7420b829c02140a607d2429504240a501c9c28e050d06330a3008502830100) (_C 6 0 (_C 14 74 (_V 5 0x440023e012e0110010b) (_C 13 149 (_V 4 0x24104400112010f) (_C 1 149 (_V 13 0x42002c210900b0464fc28f8422829d01ee0a703e0029a02140a60e82429504240a4c142808502830100) (_C 8 74 (_V 4 0x2430142011d0105) (_C 3 226 (_V 12 0x31540b1258102c329810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 7 (_V 3 0x204501440107) (_C 1 170 (_V 8 0x3464045011c011a0118051502060103) (_C 19 8 (_V 13 0x17c6003c748560b18a60429e4e1a0a7408f429b017c0a61ac4829529680a50a21c28e320d2f8c0a1c05f02830a00) (_V 13 0xd000b1c639c29e318c0a742f2029c127f0a6832b029896020a54636029418510a387835a01832b02830600))))))))) (_V 13 0x102c2bf0a3e083d04240a78210829d01f60a700c7029a02140a60644429504240a50142808502830100))))))))))))))))))))))) (_V 12 0xd09cc6a82a908330a78421029d03dc0a7018cc29a04280a60212029408010a38283410a02830200)) (_C 13 42 (_C 8 21 (_V 15 0x12c80a9f93002a5101a0aa855682a9192805a20a74160429c05a70a6010902940aad0a4814341c98286080d0a14169c2830100) (_V 14 0x19000aa830c82a90f800aa02fdc29d063c0a6017282972c510a5431b029406190a483cd428e0f0d0c800a1018f02830300)) (_E (_a _v0 _v5) 43 (_V 13 0x39ec2a61ef10aa842402a90f7b0aa049e029d02140a6007b829738070a5410902930f620a38143408502830100) (_C 2 85 (_V 12 0x34082a616e70aac84d02aa21080a74179429a08500a604240294140d08500a0d90083b2c2810400) (_C 19 2 (_C 7 0 (_V 12 0x14b30a9875e42ad052f000eb104aca6042aa1ef20a7414b029b14b40a506434a5e02877d020500) (_V 12 0xc8b02ad1a2b084d0aa0421029d03f60a7018cc29a04280a602120294081b0a38283410a02830200)) (_C 8 31 (_V 10 0x62d402c031d011c011a01180515020603050103) (_C 3 96 (_V 12 0x31540aba58102ad29810aa00ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 3 (_V 3 0x202f012e0107) (_E (_a _v0 _v5) 85 (_V 13 0x49fc2b0018cc00ebc35982a808420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_C 2 170 (_V 13 0x23e90ac484d02b00340800ebc842029d05e50a68554829810900a505034681028615520a0d90083b2c2810400) (_C 13 85 (_V 13 0x31982b20c800ac004002a8020f0a7407b829c02140a602454109029406330a4b9c38143408502830100) (_C 3 128 (_V 12 0x58702b321200ac868c428c068b829d03730a6c26a429a1ada0a5421202930a0d32020200) (_C 19 4 (_V 3 0x203401330107) (_C 1 106 (_V 8 0x3354034011c011a0118051502060103) (_C 3 160 (_V 11 0xc5502b64b020ad4a6042a84eb20a7407c429b6b120a54a5a029428870a38c83405f02810a00) (_C 19 5 (_V 3 0x203701360107) (_C 1 127 (_V 8 0x3384037011c011a0118051502060103) (_C 19 6 (_V 13 0x3dc002b90bc80ae021342a810840a7408f429a4c181e5e0a542120294081b0a3828341ee02874c030200) (_V 13 0xd000ae4639c2a8318c0a742f2029c127f0a6832b029896020a54636029418510a387835a01832b02830600)))))))))))))))))))))))))))) 31 ⟨⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,⟨h13.2,h16.1⟩⟩⟩⟩,⟨⟨⟨h16.2,h17⟩,⟨h18.1,h18.2⟩⟩,⟨⟨h19,h2⟩,⟨h20.1,⟨h20.2,h27.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h27.2,h28⟩,⟨h29,h3⟩⟩,⟨⟨h30,h32⟩,⟨h33.1,⟨h33.2,h34⟩⟩⟩⟩,⟨⟨⟨h35,h4⟩,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioVolume70
section ProofsTLongNarrow68
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCT4 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCT5 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCT6 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e>=0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k<=3
  ·have lim:r<=5:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1<=d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k<=0
  ·have lim:r<=3:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCT7 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-64*((k-r+w)/64) /\ 0 <= -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+64 := by clear * - db;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g<=512
  ·have g1:g=512:=by omega
   have div:k-r+w<=576 \/ 704<=k-r+w \/ 0<=d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 <= -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     ·linarith only[bad,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·obtain h19|h19:=h19
      ·obtain hh7|hh7:=lt_or_ge k 362
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge i 1
        ·obtain hh9|hh9:=lt_or_ge k 363
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvy (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCT4 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCT5 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCT6 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCT7 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
private theorem uCUm (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUn (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUo (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e>=0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k<=3
  ·have lim:r<=5:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1<=d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k<=0
  ·have lim:r<=3:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCUp (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i+a+e<=cash) :
  0<=52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-64*((k-r+w)/64) /\ 0 <= -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+64 := by clear * - db;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g<=512
  ·have g1:g=512:=by omega
   have div:k-r+w<=576 \/ 704<=k-r+w \/ 0<=d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 <= -1-((52)*k+(52)*r+(216)*e+(-10)*w+(-52)*g+(92)*i+(0)*b+(-208)*v+(52)*d+cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·obtain h19|h19:=h19
      ·obtain hh7|hh7:=lt_or_ge k 362
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge i 1
        ·obtain hh9|hh9:=lt_or_ge k 363
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvz (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i+a+e<=cash) :
  0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  have pay:=uCUm st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  linarith only[pay,pos,st.1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUn st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 ·have pay:=uCUo st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUp st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay,pos,st.1]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongNarrow68
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq186_0:_F:=(_p (_s (_a (_n 1) (_m 2 _v8)) _v10))
private abbrev _cq186_1:_F:=(_p (_s (_a (_s (_s (_m 2 _v7) _v5) (_m 4 _v1)) (_m 3 _v0)) _v4))
private abbrev _cq186_2:_F:=(_p (_s (_n 1) _v2))
private abbrev _cq186_3:_F:=(_p (_s (_a (_n 15) (_m 16 _v9)) _v3))
private abbrev _cq186_4:_F:=(_p (_s _v3 (_n 8)))
private abbrev _cq186_5:_F:=(_p (_s (_s _v6 _v2) (_m 2 _v17)))
private abbrev _cq186_6:_F:=(_p (_g (_s (_s _v6 _v2) (_m 2 _v17))))
private abbrev _cq186_7:_F:=(_p (_s (_s (_n 1) _v0) _v1))
private abbrev _cq186_8:_F:=(_p (_s _v0 _v4))
private abbrev _cq186_9:_F:=(_al (_p (_s (_s (_s _v5 _v6) _v0) (_n 1))) (_p (_s (_s (_a (_a (_a (_s (_s (_m 2 _v7) _v5) (_m 4 _v1)) (_m 3 _v0)) _v6) _v0) _v5) _v2)))
private abbrev _cq186_10:_F:=(_p (_s _v2 _v0))
private abbrev _cq186_11:_F:=(_p (_s (_a (_s (_s (_m 4 _v16) _v18) _v7) _v6) _v5))
private abbrev _cq186_12:_F:=(_p (_g (_s (_a (_s (_s (_m 4 _v16) _v18) _v7) _v6) _v5)))
private abbrev _cq186_13:_F:=(_p (_g _v18))
private abbrev _cq186_14:_F:=(_p (_a _v12 (_n 1)))
private abbrev _cq186_15:_F:=(_p (_a _v7 _v0))
private abbrev _cq186_16:_F:=(_p (_s _v3 (_m 8 _v19)))
private abbrev _cq186_17:_F:=(_p (_g (_s _v3 (_m 8 _v19))))
private abbrev _cq186_18:_F:=(_p (_a (_s (_n 1) _v16) (_m 2 _v20)))
private abbrev _cq186_19:_F:=(_al (_p (_s _v3 (_n 16))) (_al (_p (_s (_n 7) _v6)) (_p (_s (_a (_a _v6 (_n 4)) _v0) _v5))))
private abbrev _cq186_20:_F:=(_al (_p (_g _v1)) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10))))
private abbrev _cq186_21:_F:=(_al (_p (_g _v2)) (_al (_p (_g _v10)) (_al (_p (_s _v0 (_n 1))) (_al (_p (_s _v1 (_n 1))) (_p (_s _v11 (_n 1)))))))
private abbrev _cq186_22:_F:=(_p (_s (_a _v12 _v16) (_m 2 _v20)))
private abbrev _cq186_23:_F:=(_p (_s _v6 _v3))
private abbrev _cq186_24:_F:=(_al (_p (_s (_a _v6 _v0) _v5)) (_bo (_p (_a (_s (_s _v5 (_m 2 _v3)) _v10) _v6)) (_p (_s (_a (_a (_g _v5) (_m 2 _v3)) _v10) _v6))))
private abbrev _cq186_25:_F:=(_p (_g (_a (_s _v7 _v6) _v5)))
private abbrev _cq186_26:_F:=(_p (_a (_s (_s _v5 (_m 2 _v3)) _v10) _v6))
private abbrev _cq186_27:_F:=(_p (_g (_a (_s (_s _v5 (_m 2 _v3)) _v10) _v6)))
private abbrev _cq186_28:_F:=(_p (_s (_s (_a (_m 2 _v6) _v0) (_m 4 _v1)) _v5))
private abbrev _cq186_29:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v3) (_m 4 _v6)) (_m 2 _v2)) (_m 5 _v0)) (_n 2)) (_m 5 _v5)))
private abbrev _cq186_30:_F:=(_p (_s (_a _v6 _v0) _v5))
private abbrev _cq186_31:_F:=(_p (_s _v10 (_m 2 _v8)))
private abbrev _cq186_32:_F:=(_p (_s (_a (_s (_a (_a (_s (_a (_s (_s (_m 2 _v7) _v5) (_m 4 _v1)) (_m 3 _v0)) _v4) _v6) _v0) _v5) _v4) _v2))
private abbrev _cq186_33:_F:=(_p (_s (_a (_m 2 _v6) _v0) _v5))
private abbrev _cq186_34:_F:=(_p (_a (_s (_n 8) _v3) (_m 16 _v9)))
private abbrev _cq186_35:_F:=(_al (_p (_a (_s (_a (_m 4 _v12) _v7) _v6) _v5)) (_p (_s (_a (_s (_m 4 _v12) _v7) _v6) _v5)))
private abbrev _cq186_36:_F:=(_al (_p (_a (_a (_s (_s (_m 4 _v21) _v10) (_m 2 _v3)) _v5) _v6)) (_p (_a (_a (_s (_m 8 _v21) (_m 2 _v3)) _v6) _v0)))
private abbrev _cq186_37:_F:=(_p (_s _v12 (_m 2 _v22)))
private abbrev _cq186_38:_F:=(_p (_a (_s (_n 1) _v21) (_m 2 _v22)))
private abbrev _cq186_39:_F:=(_p (_s _v16 (_m 2 _v20)))
private abbrev _cq186_40:_F:=(_al (_p (_g _v1)) (_p (_s _v2 (_n 1))))
private abbrev _cq186_41:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 67 _v7) (_m 31 _v6)) (_m (-9) _v2)) (_m (-48) _v5)) (_m (-11) _v3)) (_m 142 _v0)) (_m (-16) _v4)) (_m (-119) _v1)) (_m 11 (_m 4 _v12))) (_m 1 (_m 2 _v8))) (_m 16 (_m 16 _v9))) (_m 25 _v11)) (_m 16 _v13)) (_m 29 _v14)) (_m 5 _v15))))
private abbrev _cq186_42:_F:=(_p (_s (_a (_s (_m 4 (_s _v16 _v23)) _v7) _v6) _v5))
private abbrev _cq186_43:_F:=(_p (_g (_s (_a (_s (_m 4 (_s _v16 _v23)) _v7) _v6) _v5)))
private abbrev _cq186_44:_F:=(_al (_p (_g _v1)) (_bo (_p (_s _v6 (_n 2))) (_p (_g _v5))))
private abbrev _cq186_45:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 29 _v7) (_m 15 _v6)) (_m (-4) _v2)) (_m (-19) _v5)) (_m (-7) _v3)) (_m 48 _v0)) (_m (-53) _v1)) (_m 7 (_m 4 _v12))) (_m 4 (_m 2 _v8))) (_m 5 (_m 16 _v9)))))
private abbrev _cq186_46:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 10 _v7) (_m 3 _v6)) (_m (-1) _v2)) (_m (-8) _v5)) (_m 18 _v0)) (_m 1 _v4)) (_m 3 _v1)) (_m 9 (_m 2 _v8))) (_m 3 (_m 16 _v9))) (_m 10 _v11))))
private abbrev _cq186_47:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 48 _v7) (_m 18 _v6)) (_m (-5) _v2)) (_m (-36) _v5)) (_m (-4) _v3)) (_m 103 _v0)) (_m (-20) _v4)) (_m (-71) _v1)) (_m 4 (_m 4 _v12))) (_m 6 (_m 2 _v8))) (_m 12 (_m 16 _v9))) (_m 31 _v11))))
private abbrev _cq186_48:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 10 _v7) (_m 3 _v6)) (_m (-1) _v2)) (_m (-8) _v5)) (_m 26 _v0)) (_m (-10) _v4)) (_m (-10) _v1)) (_m 1 (_m 2 _v8))) (_m 3 (_m 16 _v9))) (_m 10 _v11)) (_m 8 _v13)) (_m 0 _v14)) (_m 0 _v15))))
private abbrev _cq186_49:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 17 _v7) (_m 10 _v6)) (_m (-3) _v2)) (_m (-12) _v5)) (_m (-4) _v3)) (_m 31 _v0)) (_m (-34) _v1)) (_m 4 (_m 4 _v12))) (_m 1 (_m 2 _v8))) (_m 3 (_m 16 _v9))) (_m 2 _v13)) (_m 6 _v14)) (_m 1 _v15))))
private abbrev _cq186_50:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 9 _v7) (_m 4 _v6)) (_m (-2) _v2)) (_m (-8) _v5)) (_m 17 _v0)) (_m (-1) _v4)) (_m (-2) _v1)) (_m 5 (_m 2 _v8))) (_m 3 (_m 16 _v9))) (_m 9 _v11)) (_m 2 _v13)) (_m 0 _v14)) (_m 1 _v15))))
private abbrev _cq186_51:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 431 _v7) (_m 200 _v6)) (_m (-52) _v2)) (_m (-309) _v5)) (_m (-71) _v3)) (_m 911 _v0)) (_m (-103) _v4)) (_m (-764) _v1)) (_m 71 (_m 4 _v12))) (_m 6 (_m 2 _v8))) (_m 94 (_m 16 _v9))) (_m 155 _v11)) (_m 103 _v13)) (_m 28 _v14)) (_m 34 _v15))))
private abbrev _cq186_52:_F:=(_al (_p (_s _v0 (_n 1))) (_al (_p (_s (_g _v0) (_n 1))) (_al (_p (_s _v4 (_n 1))) (_al (_p (_s (_g _v4) (_n 1))) (_al (_p (_s _v1 (_n 1))) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_g _v2) (_n 1))) (_al (_p (_s _v2 (_n 1))) (_al (_p (_s (_n 6) _v7)) (_al (_p (_s _v7 (_n 8))) (_al (_p (_s (_n 5) _v6)) (_al (_p (_s _v6 (_n 7))) (_al (_p (_s (_n 10) _v5)) (_al (_p (_s _v5 (_n 12))) (_al (_p (_s (_n 7) _v3)) (_al (_p (_s _v3 (_n 9))) (_al (_p (_g _v10)) (_al (_p (_s _v10 (_n 2))) (_p (_s _v15 (_n 1)))))))))))))))))))))
private abbrev _cq186_53:_F:=(_al (_p (_g _v4)) (_al (_p (_s _v4 (_n 2))) (_al (_p (_s (_n 5) _v7)) (_al (_p (_s _v7 (_n 7))) (_al (_p (_s (_n 6) _v6)) (_al (_p (_s _v6 (_n 8))) (_al (_p (_s (_n 12) _v5)) (_al (_p (_s _v5 (_n 14))) (_al (_p (_s (_n 7) _v3)) (_al (_p (_s _v3 (_n 9))) (_al (_p (_s (_n 3) _v10)) (_al (_p (_s _v10 (_n 5))) (_p (_s _v13 (_n 1)))))))))))))))
private abbrev _cq186_54:_F:=(_al (_p (_s (_n 8) _v3)) (_p (_s _v3 (_n 16))))
private abbrev _cq186_55:_F:=(_al (_p (_g _v0)) (_p (_s _v0 (_n 1))))
private abbrev _cq186_56:_F:=(_al (_p (_s _v0 (_n 1))) (_al (_p (_s (_g _v0) (_n 1))) (_al (_p (_s _v4 (_n 1))) (_al (_p (_s (_g _v4) (_n 1))) (_al (_p (_s _v1 (_n 1))) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_g _v2)) (_al (_p (_s _v2 (_n 2))) (_al (_p (_s (_n 6) _v7)) (_al (_p (_s _v7 (_n 8))) (_al (_p (_s (_n 6) _v6)) (_al (_p (_s _v6 (_n 8))) (_al (_p (_s (_n 11) _v5)) (_al (_p (_s _v5 (_n 13))) (_al (_p (_s (_n 7) _v3)) (_al (_p (_s _v3 (_n 9))) (_al (_p (_s (_n 2) _v10)) (_al (_p (_s _v10 (_n 4))) (_p (_s _v14 (_n 1)))))))))))))))))))))
private abbrev _cq186_57:_F:=(_al (_p (_s (_n 8) _v3)) (_p (_s _v3 (_m 3 (_s _v3 (_m 16 _v9))))))
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 45000000
set_option maxRecDepth 12000
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
structure Once71 (b k r w g a M:ℤ):Prop where
  get:b=1 -> k=6 -> r=7 -> w=13 -> g=8 -> a=4 -> 1<=M
structure Five72 (i b v e k r w g a Fm:ℤ):Prop where
  get:i=0 -> b=0 -> v=0 -> e=1 -> k=7 -> r=7 -> w=12 -> g=8 -> a=3 -> 1<=Fm
structure Out72 (i b v e k r w g a U:ℤ):Prop where
  get:i=0 -> b=0 -> v=0 -> e=0 -> k=7 -> r=6 -> w=11 -> g=8 -> a=1 -> 1<=U
private theorem uAP0 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  (0 <= 67*k+31*r-9*e-48*w-11*g+142*i-16*b-119*v+11*(4*D)+1*(a-a%2)+16*(g-g%16)+25*y+16*M+29*Fm+5*U) /\
  (0 <= 29*k+15*r-4*e-19*w-7*g+48*i-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16)) /\
  (0 <= 10*k+3*r-1*e-8*w+18*i+1*b+3*v+9*(a-a%2)+3*(g-g%16)+10*y) /\
  (0 <= 48*k+18*r-5*e-36*w-4*g+103*i-20*b-71*v+4*(4*D)+6*(a-a%2)+12*(g-g%16)+31*y) /\
  (0 <= 10*k+3*r-1*e-8*w+26*i-10*b-10*v+1*(a-a%2)+3*(g-g%16)+10*y+8*M) /\
  (0 <= 17*k+10*r-3*e-12*w-4*g+31*i-34*v+4*(4*D)+1*(a-a%2)+3*(g-g%16)+2*M+6*Fm+1*U) /\
  (0 <= 9*k+4*r-2*e-8*w+17*i-1*b-2*v+5*(a-a%2)+3*(g-g%16)+9*y+2*M+1*U) /\
  (0 <= 431*k+200*r-52*e-309*w-71*g+911*i-103*b-764*v+71*(4*D)+6*(a-a%2)+94*(g-g%16)+155*y+103*M+28*Fm+34*U) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have row0 : 0<= i := by clear * - ii;omega
 have row1 : 0<= b := by clear * - bn;omega
 have row2 : 0<= 1-i-v := by clear * - iv;omega
 have row3 : 0<= e := by clear * - en;omega
 have row4 : 0<= 1-e := by clear * - eu;omega
 have row5 : 0<= r := by clear * - rn;omega
 have row6 : 0<= k+i := by clear * - ki;omega
 have row7 : 0<= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have row8 : 0<= a := by clear * - an;omega
 have row9 : 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g := by omega
 have row10 : 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have row11 : 0<= 4*(u-z/4)-k+r-w /\ 0<= -(4*(u-z/4)-k+r-w) := by omega
 have row12 : 0<= D+1 := by omega
 have row13 : 0<= 2*k-w-4*v+3*i-b+r+i-w+b-e := by clear * - so er bi bn iv eu ii en vn wi;omega
 have row14 : 0<= g /\ 0<= -(g) := by omega
 have row15 : 0<= r+i-w := by omega
 have row16 : 0<= -v \/ 0<= r-2 /\ 0<= -w := by omega
 have row17 : 0<= 4*D+k-r+w \/ 0<= 4*D-k+r-w := by omega
 have row18 : 0<= y := yn
 have row19 : 0<= M := by omega
 have row20 : 0<= Fm := fn
 have row21 : 0<= U := nu72
 have row22 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have row23 : 0<= v := by clear * - vn;omega
 have row24 : 0<= i-b := by clear * - bi;omega
 have row25 : 0 <= k-r+w-1 \/ 0 <= -1-k+r-w \/ 0 <= D := by omega
 have row26 : 0<= D+(u-z/4)-2*((u-z/4)/2) := by omega
 have row27 : 0<= (u-z/4)-2*((u-z/4)/2) /\ 0<= 1-(u-z/4)+2*((u-z/4)/2) := by omega
 have row28 : 0<= w \/ 0<= w+k := by omega
 refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩;by_contra! bad64
 have bad : 0 <= -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
 exact _go 15 (_B 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L y))))) (_B 18 (_B 15 (_B 13 (_L D) (_B 14 (_L M) (_L Fm))) (_B 16 (_L U) (_B 17 (_L u) (_L (0:ℤ))))) (_B 21 (_B 19 (_L (0:ℤ)) (_B 20 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 22 (_L (0:ℤ)) (_B 23 (_L (0:ℤ)) (_L (z/4))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq186_41) (_B 2 (_L (_p _v0)) (_L (_p _v4)))) (_B 5 (_B 4 (_L _cq186_0) (_L _cq186_42)) (_B 6 (_L _cq186_43) (_L _cq186_14)))) (_B 10 (_B 8 (_L _cq186_32) (_B 9 (_L (_p _v3)) (_L (_p (_g _v3))))) (_B 12 (_B 11 (_L _cq186_30) (_L _cq186_44)) (_B 13 (_L _cq186_35) (_L (_p _v11)))))) (_B 21 (_B 17 (_B 15 (_L (_p _v13)) (_B 16 (_L _cq186_7) (_L (_p _v14)))) (_B 19 (_B 18 (_L (_p _v15)) (_L (_p _v2))) (_B 20 (_L _cq186_2) (_L (_p _v6))))) (_B 25 (_B 23 (_B 22 (_L _cq186_15) (_L _cq186_1)) (_B 24 (_L (_p _v10)) (_L _cq186_3))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21901030117) (_C 9 (-1) (_V 3 0x101a01080118) (_E (_s _v16 _v23) (-1) (_V 17 0x1411400e01240a6c100029a08197716671533142413640d2c093702b00649046c0174100400) (_J 12 (_J 11 (_V 16 0x14444038301c040029a021910160b140312190d0b0c070b130a0b091b011d100100) (_V 16 0x14444038040029a02191c160913070f190d0b0c1f1c2a0b0b090c0241011d100100)) (_V 17 0x50450038901c706c100029a0819531643153314640d2c0c2c09130207056c0174100400))))) 25 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12⟩⟩⟩,⟨⟨row13,⟨row14.1,row14.2⟩⟩,⟨⟨row15,row16⟩,⟨row17,row18⟩⟩⟩⟩,⟨⟨⟨row19,⟨row2,row20⟩⟩,⟨⟨row21,row3⟩,⟨row4,row5⟩⟩⟩,⟨⟨⟨row6,row7⟩,⟨row8,row9.2⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
 exact _go 13 (_B 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L (0:ℤ)))))) (_B 18 (_B 15 (_B 13 (_L D) (_B 14 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2))))) (_B 21 (_B 19 (_L (0:ℤ)) (_B 20 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 22 (_L (0:ℤ)) (_B 23 (_L (0:ℤ)) (_L (z/4))))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq186_45) (_B 2 (_L (_p _v0)) (_L (_p _v4)))) (_B 4 (_L _cq186_0) (_B 5 (_L _cq186_42) (_L _cq186_43)))) (_B 9 (_B 7 (_L _cq186_14) (_B 8 (_L (_p _v3)) (_L (_p (_g _v3))))) (_B 11 (_B 10 (_L _cq186_30) (_L _cq186_44)) (_B 12 (_L _cq186_35) (_L _cq186_7))))) (_B 19 (_B 16 (_B 14 (_L _cq186_5) (_B 15 (_L _cq186_6) (_L _cq186_2))) (_B 17 (_L (_p _v6)) (_B 18 (_L _cq186_15) (_L _cq186_1)))) (_B 22 (_B 20 (_L (_p _v10)) (_B 21 (_L _cq186_3) (_L _0))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21501030113) (_C 9 (-1) (_V 3 0x101601070114) (_C 17 (-1) (_V 4 0x2170110010f010e) (_E (_s _v16 _v23) 0 (_J 11 (_V 13 0x12060805c05002962015351215101c0b21091c0835021204100d0400) (_J 10 (_V 12 0x817501608150c120c110410070b050a07080c02040d0100) (_V 11 0x500296201535122111100f170b250a1c08350214060400))) (_V 13 0x5418501608150412040f250c2409070804021c06150525010100))))) 21 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨row10.2,⟨row11.1,row11.2⟩⟩⟩,⟨⟨row12,⟨row14.1,row14.2⟩⟩,⟨⟨row15,row16⟩,⟨row17,row2⟩⟩⟩⟩,⟨⟨⟨row22.1,⟨row22.2,row4⟩⟩,⟨row5,⟨row6,row7⟩⟩⟩,⟨⟨row8,⟨row9.2,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L y))))) (_B 6 (_B 3 (_B 1 (_L _cq186_46) (_B 2 (_L (_p _v4)) (_L _cq186_0))) (_B 4 (_L _cq186_32) (_B 5 (_L (_p _v3)) (_L (_p _v11))))) (_B 9 (_B 7 (_L (_p _v1)) (_B 8 (_L (_p _v2)) (_L _cq186_1))) (_B 11 (_B 10 (_L (_p _v10)) (_L _cq186_3)) (_B 12 (_L _0) (_L _0))))) (_C 8 (-1) (_V 3 0x20b01020109) (_C 9 (-1) (_V 3 0x100c0104010a) (_V 9 0x303300c120b0208020717060a0503010100))) 11 ⟨⟨⟨bad,⟨row1,row10.2⟩⟩,⟨row13,⟨row14.1,row18⟩⟩⟩,⟨⟨row23,⟨row3,row7⟩⟩,⟨⟨row8,row9.2⟩,⟨_r0,_r0⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
 exact _go 12 (_B 9 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))))) (_B 13 (_B 11 (_B 10 (_L (g/16)) (_L a)) (_B 12 (_L y) (_L D))) (_B 15 (_B 14 (_L (0:ℤ)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L ((r-e)/2))))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cq186_47) (_L (_p _v0))) (_B 3 (_L (_p _v4)) (_B 4 (_L _cq186_0) (_L (_p _v3))))) (_B 8 (_B 6 (_L (_p (_g _v3))) (_B 7 (_L _cq186_30) (_L _cq186_35))) (_B 9 (_L (_p _v11)) (_B 10 (_L _cq186_5) (_L _cq186_6))))) (_B 17 (_B 14 (_B 12 (_L (_p _v1)) (_B 13 (_L _cq186_8) (_L (_al (_p (_s (_a (_s _v7 _v6) _v5) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v7) _v6) _v5)) (_p _v12)))))) (_B 15 (_L _cq186_2) (_B 16 (_L (_p _v6)) (_L _cq186_15)))) (_B 20 (_B 18 (_L _cq186_1) (_B 19 (_L (_p _v10)) (_L _cq186_3))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21401030112) (_C 9 (-1) (_V 3 0x101501040113) (_C 17 (-1) (_V 4 0x216010f010e010a) (_J 7 (_J 13 (_V 13 0xc0150c141211050e010b1f08080d04071e060405020c11010100) (_J 13 (_V 13 0xc0150c1412111e10050e010b1f08160d04070405020c11010100) (_V 14 0xa16c0150c141711150b1f08080d02070f0604050302050913010100))) (_V 14 0xa16c0150c1417110610150b1f080407090604050302050913010100))))) 20 ⟨⟨⟨⟨bad,row0⟩,⟨row1,⟨row10.2,row14.1⟩⟩⟩,⟨⟨row14.2,⟨row15,row17⟩⟩,⟨row18,⟨row22.1,row22.2⟩⟩⟩⟩,⟨⟨⟨row23,⟨row24,row25⟩⟩,⟨row4,⟨row5,row6⟩⟩⟩,⟨⟨row7,⟨row8,row9.2⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_L k)))) (_B 12 (_B 10 (_B 9 (_L (a/2)) (_L (g/16))) (_B 11 (_L a) (_L y))) (_B 14 (_B 13 (_L (0:ℤ)) (_L M)) (_B 15 (_L Fm) (_L U))))) (_B 7 (_B 3 (_B 1 (_L _cq186_48) (_B 2 (_L (_p _v0)) (_L _cq186_0))) (_B 5 (_B 4 (_L _cq186_32) (_L (_p _v3))) (_B 6 (_L _cq186_30) (_L (_p _v11))))) (_B 11 (_B 9 (_B 8 (_L (_p _v13)) (_L (_p _v1))) (_B 10 (_L _cq186_8) (_L _cq186_1))) (_B 13 (_B 12 (_L (_p _v10)) (_L _cq186_3)) (_B 14 (_L _0) (_L _0))))) (_C 8 (-1) (_V 3 0x20d0102010b) (_C 9 (-1) (_V 3 0x100e0104010c) (_V 11 0xa0608070103300e020d040a0a080205060902010100))) 13 ⟨⟨⟨bad,⟨row0,row10.2⟩⟩,⟨⟨row13,row14.1⟩,⟨row15,row18⟩⟩⟩,⟨⟨⟨row19,row23⟩,⟨row24,row7⟩⟩,⟨⟨row8,row9.2⟩,⟨_r0,_r0⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
 exact _go 14 (_B 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L (0:ℤ)))))) (_B 18 (_B 15 (_B 13 (_L D) (_B 14 (_L M) (_L Fm))) (_B 16 (_L U) (_B 17 (_L u) (_L (0:ℤ))))) (_B 21 (_B 19 (_L (0:ℤ)) (_B 20 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 23 (_B 22 (_L (0:ℤ)) (_L (0:ℤ))) (_B 24 (_L (z/4)) (_L ((u-z/4)/2))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq186_49) (_B 2 (_L (_p _v0)) (_L (_p _v4)))) (_B 5 (_B 4 (_L _cq186_0) (_L _cq186_42)) (_B 6 (_L _cq186_43) (_L _cq186_14)))) (_B 11 (_B 9 (_B 8 (_L _cq186_32) (_L (_p _v3))) (_B 10 (_L (_p (_g _v3))) (_L _cq186_30))) (_B 13 (_B 12 (_L _cq186_44) (_L _cq186_35)) (_B 14 (_L (_p _v13)) (_L _cq186_7))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p _v14)) (_L (_p _v15))) (_B 18 (_L (_p (_s (_a _v12 (_s _v16 _v23)) (_m 2 _v24)))) (_L (_p (_a (_s (_n 1) (_s _v16 _v23)) (_m 2 _v24)))))) (_B 21 (_B 20 (_L (_al (_p _v5) (_p (_a _v5 _v7)))) (_L (_p _v2))) (_B 22 (_L _cq186_2) (_L (_p _v6))))) (_B 27 (_B 25 (_B 24 (_L _cq186_15) (_L _cq186_1)) (_B 26 (_L (_p _v10)) (_L _cq186_3))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21b01030119) (_C 9 (-1) (_V 3 0x101c0108011a) (_J 19 (_E (_s _v16 _v23) 0 (_C 24 (-1) (_V 17 0x14402834064029ef01c0a1b26183b170f15120e1c13260214095006c81232041e0f0500) (_V 16 0x210040d0b07401e201d601c041b06180916051404130602080920110c0f0200)) (_V 15 0x110020d0207341d301c021b01151a0e150a040910060d051c01060f0100)) (_J 12 (_J 11 (_V 14 0x210040d0d07601c041b09160714080c100b060a080904010c0f0200) (_V 15 0x210040d601c041b0d180615100e080c131d1c0b0d02080927010c0f0200)) (_V 15 0x210040d0707601c041b0a1805160114080c08130a02080904010c0f0200))))) 27 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12⟩⟩⟩,⟨⟨⟨row13,row14.1⟩,⟨row14.2,row15⟩⟩,⟨⟨row16,row17⟩,⟨row19,row2⟩⟩⟩⟩,⟨⟨⟨⟨row20,row21⟩,⟨row26,row27.2⟩⟩,⟨⟨row28,row3⟩,⟨row4,row5⟩⟩⟩,⟨⟨⟨row6,row7⟩,⟨row8,row9.2⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_L k)))) (_B 12 (_B 10 (_B 9 (_L (a/2)) (_L (g/16))) (_B 11 (_L a) (_L y))) (_B 14 (_B 13 (_L (0:ℤ)) (_L M)) (_B 15 (_L Fm) (_L U))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_50) (_L _cq186_0)) (_B 3 (_L _cq186_32) (_L (_p _v3)))) (_B 6 (_B 5 (_L _cq186_30) (_L (_p _v11))) (_B 7 (_L (_p _v13)) (_L (_p _v15))))) (_B 12 (_B 10 (_B 9 (_L (_p _v1)) (_L (_p _v2))) (_B 11 (_L _cq186_15) (_L _cq186_1))) (_B 14 (_B 13 (_L (_p _v10)) (_L _cq186_3)) (_B 15 (_L _0) (_L _0))))) (_C 8 (-1) (_V 3 0x20e0101010c) (_C 9 (-1) (_V 3 0x100f0103010d) (_V 12 0x905010702060302300f0a0e010b010a01090e0801040100))) 14 ⟨⟨⟨⟨bad,row10.2⟩,⟨row13,row14.1⟩⟩,⟨⟨row15,row18⟩,⟨row19,row21⟩⟩⟩,⟨⟨⟨row23,row3⟩,⟨row6,row7⟩⟩,⟨⟨row8,row9.2⟩,⟨_r0,_r0⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
 exact _go 15 (_B 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L y))))) (_B 18 (_B 15 (_B 13 (_L D) (_B 14 (_L M) (_L Fm))) (_B 16 (_L U) (_B 17 (_L u) (_L (0:ℤ))))) (_B 21 (_B 19 (_L (0:ℤ)) (_B 20 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 22 (_L (0:ℤ)) (_B 23 (_L (0:ℤ)) (_L (z/4))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq186_51) (_B 2 (_L (_p _v0)) (_L (_p _v4)))) (_B 5 (_B 4 (_L _cq186_0) (_L _cq186_42)) (_B 6 (_L _cq186_43) (_L _cq186_14)))) (_B 10 (_B 8 (_L _cq186_32) (_B 9 (_L (_p _v3)) (_L (_p (_g _v3))))) (_B 12 (_B 11 (_L _cq186_30) (_L _cq186_44)) (_B 13 (_L _cq186_35) (_L (_p _v11)))))) (_B 21 (_B 17 (_B 15 (_L (_p _v13)) (_B 16 (_L _cq186_7) (_L (_p _v14)))) (_B 19 (_B 18 (_L (_p _v15)) (_L (_p _v2))) (_B 20 (_L _cq186_2) (_L (_p _v6))))) (_B 25 (_B 23 (_B 22 (_L _cq186_15) (_L _cq186_1)) (_B 24 (_L (_p _v10)) (_L _cq186_3))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21901030117) (_C 9 (-1) (_V 3 0x101a01080118) (_E (_s _v16 _v23) (-1) (_V 17 0x26c3488459c38076029b05e00a683066fc5a9c554850d04d60091c2404702867604ab011c100100) (_J 12 (_J 11 (_V 16 0x26c3488459c39341c178029a0c19671647141912470c2c0b7b0a4709ab011c100100) (_V 16 0x26c3488459c38178029a0c19b41634132c0f470cc81c010f0a2d34091c24067c2811c100100)) (_V 17 0x26c3488459c38d01c506c178029a0c198b1673155214470c240247090505ab011c100100))))) 25 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12⟩⟩⟩,⟨⟨row13,⟨row14.1,row14.2⟩⟩,⟨⟨row15,row16⟩,⟨row17,row18⟩⟩⟩⟩,⟨⟨⟨row19,⟨row2,row20⟩⟩,⟨⟨row21,row3⟩,⟨row4,row5⟩⟩⟩,⟨⟨⟨row6,row7⟩,⟨row8,row9.2⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have row0 : 0<= i := by clear * - ii;omega
 have row1 : 0<= i-b := by clear * - bi;omega
 have row2 : 0<= b := by clear * - bn;omega
 have row3 : 0<= v := by clear * - vn;omega
 have row4 : 0<= 1-i-v := by clear * - iv;omega
 have row5 : 0<= e := by clear * - en;omega
 have row6 : 0<= 1-e := by clear * - eu;omega
 have row7 : 0<= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have row8 : 0<= a := by clear * - an;omega
 have row9 : 0<= z := by omega
 have row10 : 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have row11 : 0 <= g-8*(g/8) /\ 0 <= -(g-8*(g/8)) := by omega
 have row12 : 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g := by omega
 have row13 : 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have row14 : 0<= 4*u-z-k+r-w /\ 0<= -(4*u-z-k+r-w) := by omega
 have row15 : 0<= D+u-2*(u/2) := by omega
 have row16 : 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have row17 : 0<= D+1 := by omega
 have row18 : 0<= w-r-i-1 \/ 0<= 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
 have row19 : 0<= -v \/ 0<= a-1 /\ 0<= 1-a := by clear * - atThree iv ii;omega
 have row20 : 0<= g-8 := by omega
 have row21 : 0<= z /\ 0<= -(z) := by omega
 have row22 : 0<= e-i := by clear * - ii69 ge;omega
 have row23 : 0<= g-16 \/ 0<= 7-r \/ 0<= r+4+i-w := by clear * - ww69 ge gd;omega
 have row24 : 0<= r-g := by omega
 have row25 : 0<= r+i-w \/ 0<= w-2*g-a+r /\ 0<= -w+2*g+a-r := by omega
 have row26 : 0<= 2*r+i-w := by omega
 have row27 : 0<= y := yn
 have row28 : 0<= -e \/ 0<= -a \/ 0<= i-1 \/ 0<= v-1 \/ 0<= y-1 := by clear * - ex ge eu ii vn;omega
 have row29 : 0<= M := by omega
 have row30 : 0<= Fm := fn
 have row31 : 0<= U := nu72
 have row32 : 0<= 8-g+16*(g/16) := by omega
 have row33 : 0<= 8-g \/ 0<= g-16 := by omega
 have row34 : 0<= r+i-w \/ 0<= 2*r+2*i-w+e-a+2*(a/2) := by clear * - wf wc er ii en;omega
 have row35 : 0<= 8-g \/ 0<= g-3*(g-16*(g/16)) := by omega
 have row36 : 0<= -i \/ 0<= i-1 := by omega
 refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩;by_contra! bad64
 have bad : 0 <= -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
 exact _go 16 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq186_41) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 4 (_L _cq186_5) (_B 5 (_L _cq186_6) (_L _cq186_16)))) (_B 9 (_B 7 (_L _cq186_17) (_B 8 (_L _cq186_3) (_L _cq186_31))) (_B 10 (_L _cq186_0) (_B 11 (_L _cq186_11) (_L _cq186_12))))) (_B 18 (_B 15 (_B 13 (_L _cq186_22) (_B 14 (_L _cq186_18) (_L _cq186_14))) (_B 16 (_L _cq186_9) (_B 17 (_L _cq186_20) (_L (_p _v4))))) (_B 21 (_B 19 (_L _cq186_4) (_B 20 (_L _cq186_13) (_L _cq186_10))) (_B 23 (_B 22 (_L _cq186_19) (_L _cq186_23)) (_B 24 (_L _cq186_24) (_L _cq186_33)))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p _v11)) (_B 27 (_L _cq186_21) (_L (_p _v13)))) (_B 29 (_L (_p _v1)) (_B 30 (_L (_p _v14)) (_L (_p _v15))))) (_B 34 (_B 32 (_L _cq186_7) (_B 33 (_L (_p _v2)) (_L _cq186_2))) (_B 35 (_L _cq186_1) (_B 36 (_L (_p _v10)) (_L (_p _v18)))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22501090123) (_C 9 (-1) (_V 3 0x102601120107) (_J 23 (_J 15 (_Z 23 15) (_V 16 0x2878806c743c08002a6042526220b2032191e1c21160b12580e061136013a1d0200)) (_J 15 (_C 17 3 (_V 5 0x2280121011601120104) (_C 16 1 (_V 9 0x30f08290122041c011601120111020a0224) (_C 20 0 (_V 3 0x22a0129010d) (_C 10 2 (_V 19 0x1478406c78ad60a804002a61c220921071f19191f2749160b130c112c0c0b0b010941011d1d0100) (_C 7 5 (_V 21 0x14785450406cf0b160a8f0a004002a63a220b1f191901277c1c0d160b132a112c0c0b0b01091e031d1d0100) (_C 16 2 (_V 21 0x5079006c08b02ad7d2c1a2b01600aa838a010002a677221d21641916173711b00c5f0a040907035f24d301741d0400) (_J 21 (_C 9 0 (_V 3 0x115102e0107) (_C 19 3 (_V 18 0x2878806e00bc08002ae4322122132191b1802271e1c0a16580e23110209100638013a1d0200) (_C 9 1 (_V 4 0x1030082f01070105) (_V 17 0x2878806c04002b04322122132191b1802271e1c0a16580e23110209100738013a1d0200)))) (_J 21 (_V 3 0x11501160112) (_C 8 4 (_J 16 (_C 6 10 (_V 19 0x51e77107215101b010c0ab470bc04002a60921191901270d1643132c0e430b010910020c011d1d0100) (_C 5 14 (_V 19 0x51e7710101b010c0ab5c8c158bc04002a60921191901270d1643132c0e430b010910027e011d1d0100) (_C 19 1 (_V 7 0x10310130012f022e012701090206) (_J 26 (_V 18 0x28786c54806c05602b14322121a321902271e1c2516580e2311020920072b0538013a1d0200) (_J 26 (_Z 26 43) (_J 26 (_V 18 0x28786c54806c05602b143221221381a321902271e1c2516580e2311020920072b053a1d0200) (_J 26 (_Z 26 16) (_V 18 0x28786c54806c05602b143221221321a02271e1c2516580e2311020920072b0538013a1d0200)))))))) (_Z 43 47)) (_J 26 (_V 19 0xa0780404295801bf02d762e08000a9bb889206b2064cc5cf04c3848058028e6e113c0b3308a501e81d0800) (_J 26 (_V 3 0x22e011a0108) (_J 26 (_V 19 0x28792454806d60b468b808002a6382212210e1f391a32190b171613580e1811160b0b083a1d0200) (_J 26 (_V 17 0x50796c55006d28b810002a6862224213c1a641921171612b00e461121084b01741d0400) (_V 19 0xa0780404295801bf02d762e08000a9bb88920872068cc5cf04c3848058028e6e113c0b3308a501e81d0800)))))))))))))) (_V 17 0x2878806c8c3c08002a6042520221120321906171e1c15160b12580e062330013a1d0200))))) 37 ⟨⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨row10.1,⟨row10.2,row11.1⟩⟩⟩,⟨⟨row11.2,⟨row12.2,row13.1⟩⟩,⟨row13.2,⟨row14.1,row14.2⟩⟩⟩⟩,⟨⟨⟨row15,⟨row16.2,row17⟩⟩,⟨row18,⟨row19,row2⟩⟩⟩,⟨⟨row20,⟨row21.2,row22⟩⟩,⟨⟨row23,row24⟩,⟨row25,row26⟩⟩⟩⟩⟩,⟨⟨⟨⟨row27,⟨row28,row29⟩⟩,⟨row3,⟨row30,row31⟩⟩⟩,⟨⟨row4,⟨row5,row6⟩⟩,⟨row7,⟨row8,row9⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
 exact _go 13 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L (0:ℤ))) (_B 13 (_L D) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (0:ℤ)) (_L (u/2))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_45) (_L (_p _v0))) (_B 3 (_L _cq186_5) (_L _cq186_6))) (_B 6 (_B 5 (_L _cq186_3) (_L _cq186_0)) (_B 7 (_L _cq186_11) (_L _cq186_12)))) (_B 12 (_B 10 (_B 9 (_L _cq186_22) (_L _cq186_18)) (_B 11 (_L _cq186_14) (_L _cq186_20))) (_B 14 (_B 13 (_L (_p _v4)) (_L _cq186_4)) (_B 15 (_L _cq186_13) (_L _cq186_10))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq186_19) (_L _cq186_23)) (_B 19 (_L _cq186_24) (_L _cq186_33))) (_B 22 (_B 21 (_L (_p _v1)) (_L _cq186_2)) (_B 23 (_L _cq186_1) (_L (_p _v10))))) (_B 28 (_B 26 (_B 25 (_L (_p _v18)) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21901050117) (_C 9 (-1) (_V 3 0x101a010d0104) (_J 18 (_C 17 3 (_V 5 0x21b01150111010d0103) (_V 12 0xe1ba01a10191d16011509120a140e11380a1d0c07020200)) (_J 16 (_V 13 0x10101d1608150113081b0a142411380a1d0c08050a0408010200) (_J 16 (_V 3 0x1100111010d) (_C 17 3 (_V 5 0x21c01150111010d0103) (_C 5 8 (_V 13 0x91d101ca01a10191d160a141611080d380a1d0c080209010200) (_C 16 1 (_V 15 0xc3d10780c74b870064029a281951163b1423118c0a510c1106170211180500) (_J 11 (_C 20 0 (_V 3 0x21f011e0109) (_V 15 0x90b0b10381f501a0b160415041b0f11070e0b0c1c080707040504010100)) (_V 16 0x447ca0784870050029a35160715211b5e110a0e700a350c0a071005090221010400)))))))))) 25 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row10.1,row10.2⟩⟩,⟨⟨row12.2,row13.2⟩,⟨row14.1,row14.2⟩⟩⟩,⟨⟨⟨row15,row16.2⟩,⟨row17,row19⟩⟩,⟨⟨row2,row20⟩,⟨row21.2,row22⟩⟩⟩⟩,⟨⟨⟨⟨row23,row24⟩,⟨row25,row26⟩⟩,⟨⟨row3,row6⟩,⟨row7,row8⟩⟩⟩,⟨⟨⟨row9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
 exact _go 12 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L (0:ℤ)) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L u)) (_B 18 (_L ((r-e)/2)) (_B 19 (_L z) (_L (g/8))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq186_46) (_B 2 (_L (_p _v0)) (_L _cq186_5))) (_B 5 (_B 4 (_L _cq186_6) (_L _cq186_16)) (_B 6 (_L _cq186_17) (_L _cq186_3)))) (_B 11 (_B 9 (_B 8 (_L _cq186_0) (_L _cq186_11)) (_B 10 (_L _cq186_12) (_L _cq186_9))) (_B 13 (_B 12 (_L (_p _v4)) (_L _cq186_4)) (_B 14 (_L _cq186_13) (_L _cq186_23))))) (_B 22 (_B 18 (_B 16 (_L _cq186_24) (_B 17 (_L (_p _v11)) (_L _cq186_21))) (_B 20 (_B 19 (_L (_p _v1)) (_L (_p _v2))) (_B 21 (_L _cq186_2) (_L _cq186_1)))) (_B 26 (_B 24 (_B 23 (_L (_p _v10)) (_L (_p _v18))) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21801070116) (_C 9 (-1) (_V 3 0x1019010c0106) (_C 17 3 (_V 5 0x21a0114010e010c0103) (_J 15 (_J 10 (_Z 15 10) (_V 9 0x30a30191218021502130a101712030b0100)) (_J 10 (_C 16 1 (_V 9 0x30a081c01150412010e010c010b02080217) (_C 19 1 (_V 17 0x181d101c021a301903150a10091b0f120f0e040d040b040909070305010209010100) (_J 17 (_V 14 0x181d0c18051501110a10031b1712060e060b03070306030403010100) (_J 17 (_V 5 0x10a0111011b020e0101) (_J 17 (_V 14 0x60a181d0515011409110a10091b1712120e060b0907030603040100) (_J 17 (_V 14 0x181d0c180515011417110a10031b060e060b03070306030403010100) (_V 14 0x181d0c18051501140a11031b1712060e060b03070306030403010100))))))) (_V 9 0x30a30191218021502130a101712030b0100)))))) 24 ⟨⟨⟨⟨bad,⟨row0,row10.1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12.2⟩⟩⟩,⟨⟨⟨row13.2,row14.1⟩,⟨row14.2,row18⟩⟩,⟨⟨row2,row20⟩,⟨row21.2,row24⟩⟩⟩⟩,⟨⟨⟨row25,⟨row27,row28⟩⟩,⟨⟨row3,row5⟩,⟨row6,row7⟩⟩⟩,⟨⟨⟨row8,row9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
 exact _go 15 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq186_47) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_B 4 (_L _cq186_5) (_L _cq186_6)))) (_B 7 (_B 6 (_L _cq186_16) (_L _cq186_17)) (_B 8 (_L _cq186_3) (_B 9 (_L _cq186_0) (_L _cq186_11))))) (_B 15 (_B 12 (_B 11 (_L _cq186_12) (_L _cq186_22)) (_B 13 (_L _cq186_18) (_B 14 (_L _cq186_14) (_L _cq186_20)))) (_B 18 (_B 16 (_L (_p _v4)) (_B 17 (_L _cq186_4) (_L _cq186_13))) (_B 19 (_L _cq186_10) (_B 20 (_L _cq186_19) (_L _cq186_23)))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L _cq186_24) (_L _cq186_33)) (_B 24 (_L (_p _v11)) (_B 25 (_L (_p _v1)) (_L _cq186_2)))) (_B 29 (_B 27 (_L _cq186_1) (_B 28 (_L (_p _v10)) (_L (_p _v18)))) (_B 30 (_L _0) (_B 31 (_L _0) (_L _0))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x21d0108011b) (_C 9 (-1) (_V 3 0x101e01100107) (_C 17 3 (_V 5 0x21f0119011401100104) (_J 21 (_C 19 1 (_V 15 0x18200a1fc01e0c1d181a1f170c1519180114100d040f0306050313010100) (_V 14 0x70200c1d181a05191f170c1519180614100d040f0c070e0513010100)) (_C 5 8 (_V 14 0xc210a1fc01e0c1d181a1f1719180d140910100d040f05031f010100) (_C 7 4 (_V 14 0x6c4940881085507c090029e241d701a5d17eb180c14300d340f2a030300) (_C 16 1 (_V 16 0x40231422c01e0c1d161a05191f1702151118100d020f1009101c021b25010100) (_C 20 0 (_V 3 0x2240123010c) (_C 8 0 (_V 16 0x18252024c01e161a05191f171220111828140411020f100b040a120825010100) (_C 10 2 (_V 16 0x12260c252024c01e161a05191f171220111828140411020f100b040a25010100) (_C 7 5 (_V 18 0xb1208252024201f2027c01e261a1f170220511808140411120f100b040a020810030100) (_C 16 2 (_V 17 0x2260c25202450281427c01e161a05191f1702151118020f100b1009101c25010100) (_J 19 (_C 9 0 (_V 3 0x11310290107) (_V 14 0x8029181a05191f170616062019180c14100d040f0608040719010100)) (_J 19 (_V 3 0x11301140110) (_C 19 1 (_J 14 (_V 17 0x2f0e3c1380299028c01e061a05191f1706202411100d240a060810060e020b010100) (_Z 38 42)) (_C 16 3 (_V 17 0x6260c25302aa0291e1a05191f1706153118100d0a0f0c090c0714050c1c0d010100) (_V 17 0x6313c82af829471a14197c1718202f143211400d320a180830071f0509025b010400))))))))))))))))) 29 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,⟨row10.1,row10.2⟩⟩⟩,⟨⟨row11.1,row11.2⟩,⟨row12.2,⟨row13.2,row14.1⟩⟩⟩⟩,⟨⟨⟨row14.2,row15⟩,⟨row16.2,⟨row17,row19⟩⟩⟩,⟨⟨row2,⟨row20,row21.2⟩⟩,⟨row22,⟨row23,row24⟩⟩⟩⟩⟩,⟨⟨⟨⟨row25,row26⟩,⟨row27,⟨row3,row6⟩⟩⟩,⟨⟨row7,⟨row8,row9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
 exact _go 13 (_B 9 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))))) (_B 14 (_B 11 (_B 10 (_L (g/16)) (_L a)) (_B 12 (_L y) (_B 13 (_L (0:ℤ)) (_L M)))) (_B 16 (_B 15 (_L Fm) (_L U)) (_B 17 (_L u) (_B 18 (_L ((r-e)/2)) (_L z)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq186_48) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_B 4 (_L _cq186_5) (_L _cq186_6)))) (_B 7 (_B 6 (_L _cq186_31) (_L _cq186_0)) (_B 8 (_L _cq186_11) (_B 9 (_L _cq186_12) (_L _cq186_9))))) (_B 15 (_B 12 (_B 11 (_L _cq186_20) (_L (_p _v4))) (_B 13 (_L _cq186_4) (_B 14 (_L _cq186_13) (_L _cq186_10)))) (_B 18 (_B 16 (_L _cq186_19) (_B 17 (_L _cq186_23) (_L _cq186_24))) (_B 19 (_L _cq186_33) (_B 20 (_L (_p _v11)) (_L _cq186_21)))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p _v13)) (_L (_p _v1))) (_B 24 (_L _cq186_34) (_B 25 (_L _cq186_54) (_L (_al (_p (_s (_a _v6 _v0) _v5)) (_p (_a (_s (_a (_s (_a (_m 2 _v6) (_m 2 _v0)) _v5) _v2) _v10) (_m 2 _v8)))))))) (_B 29 (_B 27 (_L _cq186_57) (_B 28 (_L _cq186_55) (_L _cq186_7))) (_B 30 (_L (_p _v2)) (_B 31 (_L _cq186_2) (_L _cq186_1))))) (_B 37 (_B 34 (_B 33 (_L (_p _v10)) (_L (_p _v18))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22201060120) (_C 17 3 (_V 5 0x223011e0110010c0104) (_J 17 (_J 9 (_Z 17 9) (_V 12 0xa130317081501090222041f0a160211030c060202010100)) (_J 9 (_C 16 1 (_V 9 0x3090825011f04160110010c010b02070221) (_C 5 10 (_V 17 0x141306171015132628250423051f022410100a0d120c0a08020602030f0216010200) (_J 24 (_J 27 (_C 7 5 (_V 6 0x2270126011f0416010b031b) (_C 16 2 (_C 8 2 (_J 10 (_V 16 0x14130617140a041810151f2706292c28021e05240b0705060b21140220010200) (_V 5 0x12a0118012601240110)) (_J 20 (_V 16 0x32130f172815102930281f1f4a160311150c0c0703050c211302120105140500) (_J 20 (_V 3 0x22901050114) (_J 20 (_Z 27 20) (_J 20 (_V 16 0x32130f172815102930281f1f051e0311150c0c0703050c21130212014a140500) (_V 16 0xf172815102930281f1f051e4a160311150c0c0703050c211302120132140500)))))) (_J 15 (_Z 24 15) (_J 15 (_V 3 0x10f0110010c) (_J 20 (_C 8 5 (_V 16 0x28130c17250f2015022950280a1f0524140d020c140805061e02070104140400) (_V 12 0xa130317030f08150229051f0a16030c0502030101140100)) (_J 20 (_V 5 0x1180126012401100114) (_J 20 (_Z 27 20) (_J 20 (_V 15 0xa130317020f08150223051f01240110020c01060103050204010a140100) (_V 16 0x317080f08151028031f011e02160124040d010c04080106070202010a140100))))))))) (_C 5 12 (_V 15 0xa130317030e081502270823051f0a160124010c010604030502091b0100) (_C 8 2 (_V 9 0x218010e012702280223012401060103011b) (_C 7 5 (_V 14 0xa130317020e081502270a29022806230a1f021c2016030c03030100) (_J 15 (_Z 24 15) (_J 15 (_V 5 0x10f010e02230103011b) (_C 16 2 (_V 16 0xa1303170815102a0829031f011e02160124010c04070106042107020a1b0100) (_V 16 0xa130317080f0815102a031f011e02160124040d010c040801060702021b0100)))))))) (_J 26 (_Z 26 24) (_J 20 (_J 25 (_V 12 0xa130218011a031908150222051f0a160502030101140100) (_V 12 0xa13011a01190815051f0a16011201240502030102140100)) (_J 20 (_V 14 0xa130218011a0815051f011e0a160324061001060502060102140100) (_J 20 (_V 12 0xa13011a0815051f011e0a16021201240106050204140100) (_J 20 (_V 12 0xa13011a0815051f011e021201240106050204010a140100) (_V 12 0x11a0815051f011e0a16021201240106050204010a140100))))))))) (_V 11 0xa130317081503090222021f021d0a16030c08020100))))) 34 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,⟨row10.1,row10.2⟩⟩⟩,⟨⟨row13.1,row13.2⟩,⟨row14.1,⟨row14.2,row18⟩⟩⟩⟩,⟨⟨⟨row19,row2⟩,⟨row20,⟨row21.2,row22⟩⟩⟩,⟨⟨row23,⟨row24,row25⟩⟩,⟨row26,⟨row27,row28⟩⟩⟩⟩⟩,⟨⟨⟨⟨row29,row3⟩,⟨row32,⟨row33,row34⟩⟩⟩,⟨⟨row35,⟨row36,row4⟩⟩,⟨row5,⟨row6,row7⟩⟩⟩⟩,⟨⟨⟨row8,row9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
 exact _go 12 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L (0:ℤ))) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (0:ℤ)) (_L (u/2))))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cq186_49) (_L (_p _v0))) (_B 3 (_L _cq186_5) (_L _cq186_6))) (_B 6 (_B 5 (_L _cq186_3) (_L _cq186_0)) (_B 7 (_L _cq186_11) (_B 8 (_L _cq186_12) (_L _cq186_22))))) (_B 14 (_B 11 (_B 10 (_L _cq186_18) (_L _cq186_14)) (_B 12 (_L _cq186_9) (_B 13 (_L _cq186_20) (_L (_p _v4))))) (_B 16 (_B 15 (_L _cq186_4) (_L _cq186_13)) (_B 17 (_L _cq186_10) (_B 18 (_L _cq186_19) (_L _cq186_23)))))) (_B 29 (_B 24 (_B 21 (_B 20 (_L _cq186_24) (_L _cq186_33)) (_B 22 (_L (_p _v13)) (_B 23 (_L (_p _v1)) (_L (_p _v14))))) (_B 26 (_B 25 (_L (_p _v15)) (_L _cq186_7)) (_B 27 (_L (_p _v2)) (_B 28 (_L _cq186_2) (_L _cq186_1))))) (_B 34 (_B 31 (_B 30 (_L (_p _v10)) (_L (_p _v18))) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0)))) (_B 36 (_B 35 (_L _0) (_L _0)) (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x21f0105011d) (_C 9 (-1) (_V 3 0x1020010e0104) (_J 19 (_V 14 0x21804156020041f111c061b07130d12050e200a110d04010c170200) (_J 11 (_C 17 3 (_V 5 0x222011b0112010e0103) (_C 16 1 (_V 9 0x30b0823011c04160112010e010d0206021e) (_C 20 0 (_V 3 0x22401230109) (_C 16 2 (_V 20 0x318061544256024122290201c1c0a1603211312010e1c0d3008050603050902051e090112170300) (_J 17 (_C 9 0 (_V 3 0x11110260104) (_V 14 0x21804156026111c061b051402210c12200a110d020506010c170200)) (_J 17 (_V 3 0x1110112010e) (_J 12 (_V 18 0x1180a0c0a11021514253020061c031b01210612050f100a060d05070105030106170100) (_V 18 0x118132602152c25031c031b1619142129120b0f100a030d0b07010503042c0106170100)))))))) (_V 15 0x418051008151b0bc020081f071c0a1a0d130a0e400a070d0d1d18170400))))) 31 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row10.1,row10.2⟩⟩,⟨⟨row12.2,row13.2⟩,⟨row14.1,⟨row14.2,row15⟩⟩⟩⟩,⟨⟨⟨row16.2,row17⟩,⟨row18,⟨row19,row2⟩⟩⟩,⟨⟨row20,row21.2⟩,⟨row22,⟨row23,row24⟩⟩⟩⟩⟩,⟨⟨⟨⟨row25,row26⟩,⟨row29,⟨row3,row30⟩⟩⟩,⟨⟨row31,row4⟩,⟨row5,⟨row6,row7⟩⟩⟩⟩,⟨⟨⟨row8,row9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 by_contra! bad73
 have bad : 0<= -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_L k)))) (_B 12 (_B 10 (_B 9 (_L (a/2)) (_L (g/16))) (_B 11 (_L a) (_L y))) (_B 14 (_B 13 (_L (0:ℤ)) (_L M)) (_B 15 (_L Fm) (_L U))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cq186_50) (_L (_p _v0))) (_B 3 (_L _cq186_3) (_L _cq186_0))) (_B 6 (_B 5 (_L (_p _v4)) (_L _cq186_4)) (_B 7 (_L _cq186_23) (_B 8 (_L _cq186_24) (_L (_p _v11)))))) (_B 14 (_B 11 (_B 10 (_L _cq186_21) (_L (_p _v13))) (_B 12 (_L (_p _v1)) (_B 13 (_L (_p _v15)) (_L _cq186_2)))) (_B 16 (_B 15 (_L _cq186_1) (_L (_p _v10))) (_B 17 (_L _0) (_B 18 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x2100103010f) (_C 9 (-1) (_V 3 0x101101050102) (_J 7 (_V 13 0x1208020c040a60111410090e040d200b07070106010507040200) (_J 9 (_V 15 0x1208020c040a60110610090e200b07120f06010507040703070104090200) (_J 9 (_V 15 0x1208020c040a60111410090e040d200b07120f0601050704070107090200) (_J 9 (_V 15 0x1208020c040a60110610090e040d200b07120f0601050704070307090200) (_J 9 (_V 15 0x1208020c040a60110610090e040d07120f06010507040703070120090200) (_V 15 0x20c040a60110610090e040d200b07120f06010507040703070112090200)))))))) 16 ⟨⟨⟨⟨bad,row0⟩,⟨row12.2,row13.2⟩⟩,⟨⟨row2,row20⟩,⟨row24,⟨row25,row27⟩⟩⟩⟩,⟨⟨⟨row28,row29⟩,⟨row3,⟨row31,row6⟩⟩⟩,⟨⟨row7,row8⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
 exact _go 17 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (0:ℤ)) (_L (u/2))))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cq186_51) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_L _cq186_5))) (_B 6 (_B 5 (_L _cq186_6) (_L _cq186_0)) (_B 7 (_L _cq186_11) (_B 8 (_L _cq186_12) (_L _cq186_22))))) (_B 13 (_B 11 (_B 10 (_L _cq186_18) (_L _cq186_14)) (_B 12 (_L _cq186_20) (_L (_p _v4)))) (_B 15 (_B 14 (_L _cq186_4) (_L _cq186_13)) (_B 16 (_L _cq186_19) (_B 17 (_L _cq186_23) (_L _cq186_24)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cq186_33) (_L (_p _v11))) (_B 21 (_L _cq186_21) (_L (_p _v13)))) (_B 24 (_B 23 (_L (_p _v1)) (_L (_p _v14))) (_B 25 (_L (_p _v15)) (_B 26 (_L _cq186_34) (_L _cq186_7))))) (_B 32 (_B 29 (_B 28 (_L _cq186_2) (_L _cq186_1)) (_B 30 (_L (_p _v10)) (_B 31 (_L (_p _v18)) (_L _0)))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x21f0105011d) (_C 17 3 (_V 5 0x220011b0110010d0104) (_J 17 (_V 17 0x1360a4d1062f06738574080607c06bc29cc416bb116d109b0d02380a2b8431a00c055828138170200) (_J 15 (_C 9 0 (_V 3 0x119010f1022) (_J 20 (_C 20 5 (_V 20 0x4d82934418ce150bc00a8806802a301c90a7004b029661120c21a61002380a2bec334024d0183014d0780588281381768140200) (_V 20 0x9b02938818014c0a64067029502c00a8807c02a3033f0a70043029601bb0a486084f8380de028a01a30a33e020f81c60140b102817017d0140400)) (_J 20 (_V 17 0x1360a4d10611c3f38542f002a201af0a71a06f105aec84092c29002380a2b8430301408442813817af140200) (_J 20 (_V 17 0x4d829344186819ce1505400a8806bc29c681bc416af120c213e1002380a2b84303014e05c05882940200) (_J 20 (_V 17 0x4d829344186819ce1505400a8806bc29c681baf120c213e1002380a2b8430301405882813817c4140200) (_V 17 0x11061a067385415002a201af0a71a06f105abc483084f84008e028ae10c0c0501620a04e05c04d82940200)))))) (_J 15 (_V 3 0x10f0110010d) (_C 20 0 (_V 20 0x7442936618011a0a6404d429505d80a8804e02a0241f02e40a700a7029601010a40051828d03540a2806bc28c02ec0a26ec1a700eec78080428154170300) (_C 16 2 (_V 21 0x7442936618011a0a6404d429506a80a8804e02a006100a8c0b7829c02840a584884047c29001400a3406a428c03540a22bc184816700ebc78084c28154170300) (_J 11 (_V 19 0x9b1322185e1901780a2c06ec28f671503b40a8d8470d06c1887b4382c34047028aed0706050602ab011c170100) (_V 19 0x26c4c8861786407702a46715040c0a8d5870d06c069029a01e20a840eb429001030a38047028a01030a1c1814440810802811c170100))))))))) 31 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,row10.1⟩⟩,⟨⟨row10.2,row13.2⟩,⟨row14.1,⟨row14.2,row15⟩⟩⟩⟩,⟨⟨⟨row16.2,row17⟩,⟨row19,row2⟩⟩,⟨⟨row20,row21.2⟩,⟨row23,⟨row24,row25⟩⟩⟩⟩⟩,⟨⟨⟨⟨row26,row27⟩,⟨row28,row29⟩⟩,⟨⟨row3,row30⟩,⟨row31,⟨row32,row4⟩⟩⟩⟩,⟨⟨⟨row6,row7⟩,⟨row8,⟨row9,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have row0 : 0<= i := by clear * - ii;omega
 have row1 : 0<= i-b := by clear * - bi;omega
 have row2 : 0<= b := by clear * - bn;omega
 have row3 : 0<= v := by clear * - vn;omega
 have row4 : 0<= e := by clear * - en;omega
 have row5 : 0<= 1-e := by clear * - eu;omega
 have row6 : 0<= r := by clear * - rn;omega
 have row7 : 0<= k+i := by clear * - ki;omega
 have row8 : 0<= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have row9 : 0<= a := by clear * - an;omega
 have row10 : 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)) := by omega
 have row11 : 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g := by omega
 have row12 : 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have row13 : 0<= w-r-i-1 \/ 0<= 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
 have row14 : 0<= g-8 := by omega
 have row15 : 0<= k-r+w /\ 0<= -(k-r+w) := by omega
 have row16 : 0<= 4*n-a-2*g+w+r \/ 0<= 8*n-2*g+r+i := by omega
 have row17 : 0<= D-2*(n/2) := by omega
 have row18 : 0<= n-2*(n/2) /\ 0<= 1-n+2*(n/2) := by omega
 have row19 : 0<= y := yn
 have row20 : 0<= M := by omega
 have row21 : 0<= Fm := fn
 have row22 : 0<= U := nu72
 have row23 : 0<= 1-i-v := by clear * - iv;omega
 have row24 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have row25 : 0<= e-i := by clear * - ii69 ge;omega
 have row26 : 0<= 8-g+16*(g/16) := by omega
 refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩;by_contra! bad64
 have bad : 0 <= -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
 exact _go 15 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 8 (_B 6 (_L w) (_B 7 (_L r) (_L k))) (_B 9 (_L (a/2)) (_B 10 (_L (g/16)) (_L a))))) (_B 17 (_B 14 (_B 12 (_L y) (_B 13 (_L D) (_L M))) (_B 15 (_L Fm) (_B 16 (_L U) (_L (0:ℤ))))) (_B 20 (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (g/8)))) (_B 21 (_L (0:ℤ)) (_B 22 (_L n) (_L (n/2))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq186_41) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 5 (_B 4 (_L _cq186_16) (_L _cq186_17)) (_B 6 (_L _cq186_3) (_L _cq186_0)))) (_B 11 (_B 9 (_B 8 (_L _cq186_9) (_L _cq186_4)) (_B 10 (_L _cq186_25) (_L _cq186_36))) (_B 13 (_B 12 (_L _cq186_37) (_L _cq186_38)) (_B 14 (_L (_p _v11)) (_L (_p _v4)))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p _v13)) (_L (_p _v14))) (_B 18 (_L (_p _v15)) (_L (_p _v1)))) (_B 21 (_B 20 (_L (_p _v2)) (_L _cq186_2)) (_B 22 (_L (_p _v6)) (_L _cq186_15)))) (_B 27 (_B 25 (_B 24 (_L _cq186_1) (_L (_p _v10))) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 7 (_V 3 0x10701160109) (_C 8 (-1) (_V 3 0x21901060118) (_C 9 (-1) (_V 3 0x101a01080105) (_J 10 (_V 18 0x1444403c241c040029a02191e17190d2c0c2c0b0b0a25120b090b080e0e0b1810011d100100) (_C 22 0 (_V 18 0x3c44c03c0be029b03000a681865cc5c6c512c34080028c840b400a67121d095f08430e110157100300) (_C 3 8 (_V 17 0x1411400f49072c1c01600a6c100029a08192e171e1633152513640db00b12025a0174100400) (_C 19 1 (_V 3 0x81d011c0104) (_C 22 1 (_V 19 0x3c44c03c0be029e04780a741865cc5c6c512c34080028c840b400a67121d09430e30058f03110157100300) (_V 18 0x5045003d241c058029ea01d08192e171e1633152513640db00b4005140312025a0174100400))))))))) 25 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨⟨row10.1,row10.2⟩,⟨row11.2,row12.2⟩⟩⟩,⟨⟨⟨row13,row14⟩,⟨row15.2,row16⟩⟩,⟨⟨row17,row18.2⟩,⟨row19,row2⟩⟩⟩⟩,⟨⟨⟨⟨row20,row21⟩,⟨row22,row3⟩⟩,⟨⟨row4,row5⟩,⟨row6,row7⟩⟩⟩,⟨⟨⟨row8,row9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
 exact _go 13 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 8 (_B 6 (_L w) (_B 7 (_L r) (_L k))) (_B 9 (_L (a/2)) (_B 10 (_L (g/16)) (_L a))))) (_B 17 (_B 14 (_B 12 (_L (0:ℤ)) (_B 13 (_L D) (_L (0:ℤ)))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 20 (_B 18 (_L ((r-e)/2)) (_B 19 (_L (0:ℤ)) (_L (g/8)))) (_B 21 (_L (0:ℤ)) (_B 22 (_L n) (_L (n/2))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq186_45) (_B 2 (_L _cq186_16) (_L _cq186_17))) (_B 5 (_B 4 (_L _cq186_3) (_L _cq186_0)) (_B 6 (_L _cq186_4) (_L _cq186_25)))) (_B 11 (_B 9 (_B 8 (_L _cq186_36) (_L _cq186_37)) (_B 10 (_L _cq186_38) (_L (_p _v4)))) (_B 13 (_B 12 (_L _cq186_7) (_L _cq186_5)) (_B 14 (_L _cq186_6) (_L _cq186_10))))) (_B 22 (_B 18 (_B 16 (_L (_p _v1)) (_B 17 (_L _cq186_2) (_L (_p _v6)))) (_B 20 (_B 19 (_L _cq186_15) (_L _cq186_1)) (_B 21 (_L (_p _v10)) (_L _0)))) (_B 26 (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21501040114) (_C 9 (-1) (_V 3 0x101601050103) (_J 7 (_V 15 0x50160815121301120410070b1c091c0807071a0f08060705120a07140100) (_C 17 (-1) (_V 4 0x21701110110010d) (_C 22 0 (_V 14 0x881850160815101304100c0b60091c080c07170f03061105100a0100) (_C 3 8 (_V 13 0x70678060805c0500296201535132112151170081706350a100c0400) (_C 19 1 (_V 3 0x81a01190102) (_C 6 3 (_C 22 1 (_V 8 0x101c011b101a010b08090107010f0201) (_C 19 2 (_V 14 0xe01c2017401d201535132112151170081706350a14030802100c0400) (_V 16 0x70e1e17501d10151e1306123809380807070e0f08061e0a0a030a010f0c0200))) (_V 15 0x111b501a101520130810070b3809380807071d0f0606200a0a030a010200))))))))) 21 ⟨⟨⟨⟨bad,⟨row10.1,row10.2⟩⟩,⟨⟨row11.2,row12.2⟩,⟨row14,row15.2⟩⟩⟩,⟨⟨⟨row16,row17⟩,⟨row18.2,row2⟩⟩,⟨⟨row23,row24.1⟩,⟨row24.2,row25⟩⟩⟩⟩,⟨⟨⟨row3,⟨row5,row6⟩⟩,⟨⟨row7,row8⟩,⟨row9,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L e))) (_B 4 (_L g) (_B 5 (_L b) (_L w)))) (_B 9 (_B 7 (_L r) (_B 8 (_L k) (_L (a/2)))) (_B 10 (_L (g/16)) (_B 11 (_L a) (_L y))))) (_B 7 (_B 3 (_B 1 (_L _cq186_46) (_B 2 (_L _cq186_3) (_L _cq186_0))) (_B 5 (_B 4 (_L _cq186_9) (_L _cq186_4)) (_B 6 (_L _cq186_25) (_L (_p _v11))))) (_B 11 (_B 9 (_B 8 (_L (_p _v4)) (_L (_p _v1))) (_B 10 (_L (_p _v2)) (_L _cq186_15))) (_B 13 (_B 12 (_L _cq186_1) (_L (_p _v10))) (_B 14 (_L _0) (_L _0))))) (_J 3 (_V 3 0x103010a0105) (_C 8 (-1) (_V 3 0x20d0102010c) (_C 9 (-1) (_V 3 0x100e01040101) (_V 9 0x303300e120d020b02090a06170803070100)))) 13 ⟨⟨⟨bad,⟨row11.2,row12.2⟩⟩,⟨⟨row13,row14⟩,⟨row15.2,row19⟩⟩⟩,⟨⟨⟨row2,row3⟩,⟨row4,row7⟩⟩,⟨⟨row8,row9⟩,⟨_r0,_r0⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
 exact _go 13 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 8 (_B 6 (_L w) (_B 7 (_L r) (_L k))) (_B 9 (_L (a/2)) (_B 10 (_L (g/16)) (_L a))))) (_B 17 (_B 14 (_B 12 (_L y) (_B 13 (_L D) (_L (0:ℤ)))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 20 (_B 18 (_L ((r-e)/2)) (_B 19 (_L (0:ℤ)) (_L (g/8)))) (_B 21 (_L (0:ℤ)) (_B 22 (_L n) (_L (n/2))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq186_47) (_B 2 (_L (_p _v0)) (_L _cq186_16))) (_B 5 (_B 4 (_L _cq186_17) (_L _cq186_3)) (_B 6 (_L _cq186_0) (_L _cq186_4)))) (_B 10 (_B 8 (_L _cq186_25) (_B 9 (_L _cq186_36) (_L _cq186_37))) (_B 12 (_B 11 (_L _cq186_38) (_L (_p _v11))) (_B 13 (_L (_p _v4)) (_L _cq186_5))))) (_B 21 (_B 17 (_B 15 (_L _cq186_6) (_B 16 (_L (_p _v1)) (_L _cq186_2))) (_B 19 (_B 18 (_L (_p _v6)) (_L _cq186_15)) (_B 20 (_L _cq186_1) (_L (_p _v10))))) (_B 24 (_B 22 (_L _0) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 8 (-1) (_V 3 0x21501050114) (_C 9 (-1) (_V 3 0x101601060104) (_J 8 (_V 16 0xc0160c151a130a1205101f0b100a10090408210f0e070406060c04140f010100) (_C 17 (-1) (_V 4 0x21701110110010e) (_C 22 0 (_V 15 0x8018c0160c151c1305101f0b500a10090a08290f08071006080c09010100) (_C 3 8 (_V 15 0x41920180a17c0160c1517130f121f0b1009150f0d07030c050d13010100) (_C 19 1 (_V 3 0x81a01190103) (_C 22 1 (_V 16 0x801be01a0c151c1305101f0b500a10090a08290f0807080c0c041c0209010100) (_V 16 0x201b401a0a170c1517130f121f0b1009150f0d07030c0c040802050d13010100))))))))) 21 ⟨⟨⟨⟨bad,⟨row0,row10.1⟩⟩,⟨⟨row10.2,row11.2⟩,⟨row12.2,row14⟩⟩⟩,⟨⟨row15.2,⟨row16,row17⟩⟩,⟨⟨row18.2,row19⟩,⟨row2,row24.1⟩⟩⟩⟩,⟨⟨⟨row24.2,⟨row3,row5⟩⟩,⟨⟨row6,row7⟩,⟨row8,row9⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_L k)))) (_B 12 (_B 10 (_B 9 (_L (a/2)) (_L (g/16))) (_B 11 (_L a) (_L y))) (_B 14 (_B 13 (_L (0:ℤ)) (_L M)) (_B 15 (_L Fm) (_L U))))) (_B 7 (_B 3 (_B 1 (_L _cq186_48) (_B 2 (_L _cq186_8) (_L _cq186_0))) (_B 5 (_B 4 (_L _cq186_9) (_L _cq186_4)) (_B 6 (_L _cq186_25) (_L (_p _v11))))) (_B 11 (_B 9 (_B 8 (_L (_p _v13)) (_L _cq186_34)) (_B 10 (_L (_p _v1)) (_L (_p _v2)))) (_B 13 (_B 12 (_L _cq186_15) (_L _cq186_1)) (_B 14 (_L (_p _v10)) (_L _0))))) (_J 3 (_V 3 0x103010b0105) (_C 8 (-1) (_V 3 0x20e0102010d) (_V 11 0xa06030808070303020e020c020a0a09030408010100))) 14 ⟨⟨⟨bad,⟨row1,row12.2⟩⟩,⟨⟨row13,row14⟩,⟨row15.2,row19⟩⟩⟩,⟨⟨⟨row20,row26⟩,⟨row3,row4⟩⟩,⟨⟨row7,row8⟩,⟨row9,_r0⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
 exact _go 13 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 8 (_B 6 (_L w) (_B 7 (_L r) (_L k))) (_B 9 (_L (a/2)) (_B 10 (_L (g/16)) (_L a))))) (_B 17 (_B 14 (_B 12 (_L (0:ℤ)) (_B 13 (_L D) (_L M))) (_B 15 (_L Fm) (_B 16 (_L U) (_L (0:ℤ))))) (_B 20 (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (g/8)))) (_B 21 (_L (0:ℤ)) (_B 22 (_L n) (_L (n/2))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_49) (_L (_p _v0))) (_B 3 (_L _cq186_16) (_L _cq186_17))) (_B 6 (_B 5 (_L _cq186_3) (_L _cq186_0)) (_B 7 (_L _cq186_9) (_L _cq186_4)))) (_B 12 (_B 10 (_B 9 (_L _cq186_25) (_L _cq186_36)) (_B 11 (_L _cq186_37) (_L _cq186_38))) (_B 14 (_B 13 (_L (_p _v4)) (_L (_p _v13))) (_B 15 (_L (_p _v14)) (_L (_p _v15)))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq186_7) (_L _cq186_10)) (_B 19 (_L (_p _v1)) (_L (_p _v2)))) (_B 22 (_B 21 (_L _cq186_2) (_L (_p _v6))) (_B 23 (_L _cq186_15) (_L _cq186_1)))) (_B 28 (_B 26 (_B 25 (_L (_p _v10)) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 6 (_V 3 0x10601160108) (_C 8 (-1) (_V 3 0x21901050118) (_C 9 (-1) (_V 3 0x101a01070104) (_J 9 (_V 17 0x10f020d0306301a021907170210100b0812100a040903080407070c0418060e0100) (_C 22 0 (_V 17 0xc3c1834044029b901a06191d1709141110b80b1f12300a1709070822071d0c120e0300) (_C 3 8 (_V 15 0x20f040d0706081c401b601a04190a170d150113200a0a0c04010c0e0200) (_C 19 1 (_V 3 0x81d011c0103) (_C 22 1 (_V 18 0x20f0111040d0706901ec01d04190a170810680b0812200a0d090a0c060418020c0e0200) (_C 19 2 (_V 16 0x20f040d0706401e101f04190a170d150113200a0a0c0604020304010c0e0200) (_V 16 0x20f040d0706301f04190a1709150113200b200a04090a0c060406020c0e0200)))))))))) 25 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row10.1,row10.2⟩⟩,⟨⟨row11.2,row12.2⟩,⟨row13,row14⟩⟩⟩,⟨⟨⟨row15.2,row16⟩,⟨row17,row18.2⟩⟩,⟨⟨row2,row20⟩,⟨row21,row22⟩⟩⟩⟩,⟨⟨⟨⟨row23,row25⟩,⟨row3,row4⟩⟩,⟨⟨row5,row6⟩,⟨row7,row8⟩⟩⟩,⟨⟨⟨row9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_L g))) (_B 6 (_B 5 (_L b) (_L w)) (_B 7 (_L r) (_L k)))) (_B 12 (_B 10 (_B 9 (_L (a/2)) (_L (g/16))) (_B 11 (_L a) (_L y))) (_B 14 (_B 13 (_L (0:ℤ)) (_L M)) (_B 15 (_L Fm) (_L U))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_50) (_L _cq186_8)) (_B 3 (_L _cq186_3) (_L _cq186_0))) (_B 6 (_B 5 (_L _cq186_9) (_L _cq186_4)) (_B 7 (_L _cq186_25) (_L (_p _v11))))) (_B 12 (_B 10 (_B 9 (_L (_p _v13)) (_L (_p _v15))) (_B 11 (_L _cq186_10) (_L (_p _v1)))) (_B 14 (_B 13 (_L (_p _v2)) (_L _cq186_15)) (_B 15 (_L (_p _v10)) (_B 16 (_L _0) (_L _0)))))) (_J 4 (_V 3 0x104010d0106) (_C 8 (-1) (_V 3 0x20f0103010e) (_C 9 (-1) (_V 3 0x101001050102) (_V 12 0x9070109010a0208040430100a0f010d010c0e0b01010100)))) 15 ⟨⟨⟨⟨bad,row1⟩,⟨row11.2,row12.2⟩⟩,⟨⟨row13,row14⟩,⟨row15.2,row19⟩⟩⟩,⟨⟨⟨row20,row22⟩,⟨row25,row3⟩⟩,⟨⟨row4,row7⟩,⟨row9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
 exact _go 18 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 8 (_B 6 (_L w) (_B 7 (_L r) (_L k))) (_B 9 (_L (a/2)) (_B 10 (_L (g/16)) (_L a))))) (_B 17 (_B 14 (_B 12 (_L y) (_B 13 (_L D) (_L M))) (_B 15 (_L Fm) (_B 16 (_L U) (_L (0:ℤ))))) (_B 20 (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 21 (_L (0:ℤ)) (_B 22 (_L n) (_L (n/2))))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq186_51) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 4 (_L _cq186_0) (_B 5 (_L _cq186_9) (_L _cq186_4)))) (_B 9 (_B 7 (_L _cq186_25) (_B 8 (_L _cq186_36) (_L _cq186_37))) (_B 10 (_L _cq186_38) (_B 11 (_L (_p _v11)) (_L (_p _v4)))))) (_B 18 (_B 15 (_B 13 (_L (_p _v13)) (_B 14 (_L (_p _v14)) (_L (_p _v15)))) (_B 16 (_L _cq186_34) (_B 17 (_L (_p _v1)) (_L (_p _v2))))) (_B 21 (_B 19 (_L _cq186_2) (_B 20 (_L (_p _v6)) (_L _cq186_15))) (_B 23 (_B 22 (_L _cq186_1) (_L (_p _v10))) (_B 24 (_L _0) (_L _0)))))) (_J 4 (_V 3 0x10401140106) (_J 7 (_V 19 0x9b0a220e5e0f670c3a04c1150611011c0a27c040047028847074706a5055a0b06034d1664011c0d0100) (_C 8 (-1) (_V 3 0x21701030116) (_C 22 0 (_V 18 0x74428a660e011a0a3c04d428c13280a60905c0b902959c120ce80a240a7029003540a200674287bb06037f0a1406bc28b6401540d0300) (_V 17 0x9b0a220e5e0f670c760402380a60305d2454c451484d0844047028817051e028d011c0d0100))))) 23 ⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨row12.2,⟨row13,row14⟩⟩⟩,⟨⟨row15.2,⟨row16,row17⟩⟩,⟨row18.2,⟨row19,row2⟩⟩⟩⟩,⟨⟨⟨row20,⟨row21,row22⟩⟩,⟨row26,⟨row3,row4⟩⟩⟩,⟨⟨row5,⟨row6,row7⟩⟩,⟨⟨row8,row9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have row0 : 0<= i := by clear * - ii;omega
 have row1 : 0<= i-b := by clear * - bi;omega
 have row2 : 0<= b := by clear * - bn;omega
 have row3 : 0<= v := by clear * - vn;omega
 have row4 : 0<= 1-i-v := by clear * - iv;omega
 have row5 : 0<= e := by clear * - en;omega
 have row6 : 0<= 1-e := by clear * - eu;omega
 have row7 : 0<= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have row8 : 0<= a := by clear * - an;omega
 have row9 : 0<= z := by omega
 have row10 : 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have row11 : 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)) := by omega
 have row12 : 0<= g-16*(g/16) /\ 0<= 15+16*(g/16)-g := by omega
 have row13 : 0<= a-2*(a/2) /\ 0<= 1+2*(a/2)-a := by omega
 have row14 : 0<= 4*u-z-k+r-w /\ 0<= -(4*u-z-k+r-w) := by omega
 have row15 : 0<= D+u-2*(u/2) := by omega
 have row16 : 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2) := by omega
 have row17 : 0<= D+1 := by omega
 have row18 : 0<= w-r-i-1 \/ 0<= 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
 have row19 : 0<= -v \/ 0<= a-1 /\ 0<= 1-a := by clear * - atThree iv ii;omega
 have row20 : 0<= g-8 := by omega
 have row21 : 0<= z /\ 0<= -(z) := by omega
 have row22 : 0<= -v \/ 0<= e-1 := by omega
 have row23 : 0<= e-i := by clear * - ii69 ge;omega
 have row24 : 0<= g-16 \/ 0<= 7-r \/ 0<= r+4+i-w := by clear * - ww69 ge gd;omega
 have row25 : 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r) := by omega
 have row26 : 0<= 2*r+i-4*v-w := by omega
 have row27 : 0<= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have row28 : 0<= y := yn
 have row29 : 0<= -e \/ 0<= -a \/ 0<= i-1 \/ 0<= v-1 \/ 0<= y-1 := by clear * - ex ge eu ii vn;omega
 have row30 : 0<= M := by omega
 have row31 : 0<= Fm := fn
 have row32 : 0<= U := nu72
 have row33 : 0<= i-1 \/ 0<= -i-1 \/ 0<= b-1 \/ 0<= -b-1 \/ 0<= v-1 \/ 0<= -v-1 \/ 0<= -e \/ 0<= e-2 \/ 0<= 6-k \/ 0<= k-8 \/ 0<= 6-r \/ 0<= r-8 \/ 0<= 11-w \/ 0<= w-13 \/ 0<= 7-g \/ 0<= g-9 \/ 0<= 2-a \/ 0<= a-4 \/ 0<= Fm-1 := by clear * - five;have:=five.get;omega
 have row34 : 0<= i-1 \/ 0<= -i-1 \/ 0<= b-1 \/ 0<= -b-1 \/ 0<= v-1 \/ 0<= -v-1 \/ 0<= -e-1 \/ 0<= e-1 \/ 0<= 6-k \/ 0<= k-8 \/ 0<= 5-r \/ 0<= r-7 \/ 0<= 10-w \/ 0<= w-12 \/ 0<= 7-g \/ 0<= g-9 \/ 0<= -a \/ 0<= a-2 \/ 0<= U-1 := by clear * - out;have:=out.get;omega
 have row35 : 0<= -b \/ 0<= b-2 \/ 0<= 5-k \/ 0<= k-7 \/ 0<= 6-r \/ 0<= r-8 \/ 0<= 12-w \/ 0<= w-14 \/ 0<= 7-g \/ 0<= g-9 \/ 0<= 3-a \/ 0<= a-5 \/ 0<= M-1 := by clear * - spot;have:=spot.get;omega
 have row36 : 0<= 8-g+16*(g/16) := by omega
 have row37 : 0<= 8-g \/ 0<= g-16 := by omega
 have row38 : 0<= 8-g \/ 0<= g-3*(g-16*(g/16)) := by omega
 have row39 : 0<= -i \/ 0<= i-1 := by omega
 refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩;by_contra! bad64
 have bad : 0 <= -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
 exact _go 17 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 32 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_41) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_L _cq186_5))) (_B 6 (_B 5 (_L _cq186_6) (_L _cq186_16)) (_B 7 (_L _cq186_17) (_L _cq186_3)))) (_B 12 (_B 10 (_B 9 (_L _cq186_31) (_L _cq186_0)) (_B 11 (_L _cq186_11) (_L _cq186_12))) (_B 14 (_B 13 (_L _cq186_22) (_L _cq186_39)) (_B 15 (_L _cq186_18) (_L _cq186_14))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq186_9) (_L _cq186_20)) (_B 19 (_L (_p _v4)) (_L _cq186_4))) (_B 22 (_B 21 (_L _cq186_13) (_L _cq186_40)) (_B 23 (_L _cq186_10) (_L _cq186_19)))) (_B 28 (_B 26 (_B 25 (_L _cq186_26) (_L _cq186_27)) (_B 27 (_L _cq186_28) (_L _cq186_29))) (_B 30 (_B 29 (_L (_p _v11)) (_L _cq186_21)) (_B 31 (_L (_p _v1)) (_L (_p _v13))))))) (_B 48 (_B 40 (_B 36 (_B 34 (_B 33 (_L (_p _v14)) (_L (_p _v15))) (_B 35 (_L _cq186_56) (_L _cq186_52))) (_B 38 (_B 37 (_L _cq186_53) (_L _cq186_7)) (_B 39 (_L (_p _v2)) (_L _cq186_2)))) (_B 44 (_B 42 (_B 41 (_L _cq186_1) (_L (_p _v10))) (_B 43 (_L (_p _v18)) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0))))) (_B 56 (_B 52 (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))) (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0)))) (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22b01090129) (_C 9 (-1) (_V 3 0x102c01130107) (_C 17 2 (_C 16 2 (_V 13 0x82e0a2d012805270325071e031806130112020a0504022a0329) (_V 20 0x521101f010c0ab805282ad01000ab008aeb89c6470060429e7e1a0b1843140b132c0f430ba5040b2910021d200100)) (_J 16 (_C 5 8 (_V 6 0x110022e0118021301290101) (_C 20 0 (_V 10 0x210102f012e01280125051e0112080e020a022a) (_J 17 (_C 5 9 (_V 21 0x5217711101fcc3002180abc48b404002ac022b191c59184314a713e00d2c0c430b0903592910027e011d200100) (_C 17 3 (_C 19 1 (_C 7 4 (_V 22 0x14848c58407da0c980bd60b4fccc04002ac3b28191c751e01190c142b12040d2c0c0c0b01090d062c031d200100) (_C 0 0 (_C 7 7 (_C 16 2 (_J 29 (_V 8 0x231013004360133011d010a0104012a) (_J 29 (_V 9 0x1032023004360133011d0119010a0206012a) (_J 29 (_Z 29 52) (_J 29 (_Z 29 17) (_V 21 0x1421401f01600ac83cc005802af482d02100ad9d8cc10002ac082b7728641d3712b00c580a2c062403582ad30174200400))))) (_C 7 6 (_V 11 0x3162032022d053714360234011b0514050b04060103) (_J 35 (_Z 52 35) (_J 35 (_Z 1 35) (_J 35 (_V 3 0x12301340102) (_J 35 (_Z 18 35) (_J 35 (_Z 35 17) (_J 35 (_Z 30 35) (_J 35 (_Z 38 35) (_J 35 (_J 34 (_Z 52 34) (_J 34 (_Z 1 34) (_J 34 (_V 3 0x12201340102) (_J 34 (_Z 18 34) (_J 34 (_Z 34 17) (_J 34 (_Z 30 34) (_J 34 (_Z 35 34) (_J 34 (_Z 39 34) (_J 34 (_Z 55 34) (_J 34 (_Z 53 34) (_J 34 (_V 4 0x1220123022d0103) (_J 34 (_V 4 0x122023101270104) (_J 34 (_V 8 0x1220123022d043601350114010b0103) (_J 34 (_V 8 0x5222032083105340227011b04060404) (_J 34 (_Z 19 34) (_J 34 (_V 3 0x12208320106) (_J 34 (_V 11 0x12202231032042d0436013501190114010b02060203) (_J 34 (_V 8 0x522123105340727011b051806130904) (_V 19 0x6484094c29191221523501f07e80ac8e0c4053c2b705000ab1f470bc6c1467703c1427f41870114008062c2810500))))))))))))))))))) (_J 35 (_Z 55 35) (_J 35 (_Z 53 35) (_J 35 (_V 4 0x123022d01260103) (_J 35 (_J 34 (_Z 52 34) (_J 34 (_Z 1 34) (_J 34 (_V 3 0x12201340102) (_J 34 (_Z 18 34) (_J 34 (_Z 34 17) (_J 34 (_Z 30 34) (_J 34 (_V 4 0x122012302310104) (_J 34 (_Z 39 34) (_J 34 (_Z 55 34) (_J 34 (_Z 53 34) (_J 34 (_Z 35 34) (_J 34 (_V 4 0x122023101270104) (_J 34 (_V 6 0x1220123043601350114010b) (_J 34 (_V 8 0x5222032083105340227011b04060404) (_J 34 (_Z 19 34) (_J 34 (_V 3 0x12208320106) (_J 34 (_V 9 0x122022310320436013501190114010b0206) (_J 34 (_V 8 0x522123105340727011b051806130904) (_V 19 0x6484094c29191221523501f07e80ac988c4053c2b705000ab1f470bc6c1467703c1427f418c4114008062c2810500))))))))))))))))))) (_J 35 (_V 8 0x123022d0436013501260114010b0103) (_J 35 (_J 34 (_Z 52 34) (_J 34 (_Z 1 34) (_J 34 (_V 3 0x12201340102) (_J 34 (_Z 18 34) (_J 34 (_Z 34 17) (_J 34 (_Z 30 34) (_J 34 (_V 8 0x2220523203208310534011b04060404) (_J 34 (_Z 39 34) (_J 34 (_Z 55 34) (_J 34 (_Z 53 34) (_J 34 (_V 7 0x4220523021620320334011b0406) (_J 34 (_V 4 0x122023101270104) (_J 34 (_Z 35 34) (_J 34 (_V 8 0x5222032083105340227011b04060404) (_J 34 (_Z 19 34) (_J 34 (_V 3 0x12208320106) (_J 34 (_V 9 0x2220723403204310534011b021908060204) (_J 34 (_V 8 0x522123105340727011b051806130904) (_V 19 0xa21ee113a221523201f03b00ac8e0c618dc08002ac321c171b0219580f020976061c04200289010200))))))))))))))))))) (_J 35 (_Z 19 35) (_J 35 (_V 3 0x12308320106) (_J 35 (_V 11 0x1231032042d04360135022601190114010b02060203) (_J 35 (_J 29 (_V 8 0x52312310534071d011b051806130904) (_J 29 (_Z 29 35) (_J 29 (_Z 29 52) (_J 29 (_Z 29 17) (_C 8 0 (_V 3 0x12302380109) (_C 6 6 (_V 7 0x523021609390334011b05180613) (_J 34 (_Z 52 34) (_J 34 (_Z 1 34) (_J 34 (_V 3 0x12201340102) (_J 34 (_Z 18 34) (_J 34 (_Z 34 17) (_J 34 (_Z 30 34) (_J 34 (_V 4 0x122023101390104) (_J 34 (_Z 39 34) (_J 34 (_Z 55 34) (_J 34 (_Z 53 34) (_J 34 (_Z 57 34) (_J 34 (_V 4 0x122023101270104) (_J 34 (_V 6 0x1220139043601350114010b) (_J 34 (_V 8 0x5222032083105340227011b04060404) (_J 34 (_Z 19 34) (_J 34 (_V 3 0x12208320106) (_J 34 (_V 9 0x122103202390436013501190114010b0206) (_J 34 (_V 8 0x522123105340727011b051806130904) (_V 18 0x6484094c2919122501f07b80ac998c438e428e0053c2b705000ab1f474c06f703fdc18cc11400806182810500))))))))))))))))))))))))) (_C 16 3 (_J 29 (_V 20 0x1dc44148c407d60c888c700e1ccdc04002ac022b1a1d191c2c0f300a0b061104302a10027e011d200100) (_J 29 (_V 11 0x1032042d043601350226011d01190114010b02060203) (_J 29 (_Z 29 52) (_J 29 (_Z 29 17) (_V 21 0x77110523101f01680ac838c470e128dc04002ac191d081b01192c0f070a01092d060704072a100256011d200100))))) (_V 11 0x2162032183806350434011b041e011a0614060b0406)))))))))))))))))))))) (_V 19 0x6484094c291501f07e80ac8e0c4053c2b505000ab05499f470bc6c1467703c1427f41870114008062c28191200500)) (_C 16 2 (_V 21 0x1485dc44407d60c888c560bfb0d5f8d1cccc04002ac022b1a27191c2c0c300a0b061104302a10021d200100) (_C 7 6 (_C 8 1 (_V 13 0x2161032042d023701360435023401190114010b010902060203) (_J 36 (_V 21 0x8c840c9c2917024701f0e780ac80ac82b101bc0adc1d502b507000ab06896bc73306f5c60075429401340a3c075428bd70801cf0a180564284cb200700) (_J 36 (_V 4 0x1240125011e0102) (_J 36 (_V 13 0x92404163032023724350625021b061e01180914090b01080606) (_J 36 (_Z 54 36) (_J 36 (_V 9 0xc240516062d0a37011b0518061305080303) (_J 36 (_V 4 0x124023101270104) (_J 36 (_V 9 0x224023701360435011801140213010b0108) (_J 36 (_V 9 0x5242032083102270525011b051e04060404) (_J 36 (_Z 19 36) (_J 36 (_V 3 0x12408320106) (_J 36 (_V 3 0x12402370108) (_J 36 (_V 9 0x524123107270525011b051e051806130904) (_V 21 0x8c840adc29170240e780ac80ac82b101bc0adc1d502b507000ab22896bc73306f5c60075429401340a3c075428bd70801cf0a1805642847002cb200700)))))))))))))) (_V 19 0x6484094c2911516501f07e80ac8e0c4053c2b601a00ad014002ac7d1c2f1b0519dc0f0509fd061c04500291200500))))) (_V 10 0x3032123107270525011b051e0518060509040529)) (_C 5 10 (_V 21 0xa21ee11201ff13201720ac410c02af02000ab010ae9c98c8702c621850070028d580c860bb9030b292002fc013a200200) (_C 7 5 (_C 19 1 (_V 22 0x3c859858c07c08c804082b101080abc04e02b4b83303000ab2c0a12c70056c29e031921148012840c210b03092706810357200300) (_V 21 0x521101f582f02c80ad248cc08ad94a0249e8494647006f829e2a180b1455122c0c0b0b100759052a291d200100)) (_C 16 2 (_V 20 0xa210e11201fb02f01240ad124cc08002ac042b38281227321c0b181812580c330a332a0b2974013a200200) (_J 23 (_C 9 0 (_V 3 0x11710350107) (_C 5 28 (_V 17 0x5085007c74d810002b5082b86280227641c111b3c1e3818b00f46123829510174200400) (_C 7 14 (_V 17 0xf087007f98dc70d830002b5182b02050aa1b09c04b029c04e40a7a64690860084028f01450a4908a405702a00c00) (_C 3 22 (_V 16 0x28848844807ce8e0e8dc08002b5042b2628321c091b0d1a580f061270013a200200) (_C 5 30 (_V 17 0x2884807d6ce598e008002b5042b43281227321c1e1e3e18580f23123e2953013a200200) (_C 6 15 (_V 17 0x2884807c07142ba9139863702000ad410ac489cc8700c0829efc1a0b18580f0b2920023a200200) (_C 16 7 (_V 19 0x5085007c06602bb493904000ad420aee4a0909d9070042029e1618b00f7912660a662a16290d0174200400) (_C 20 3 (_V 3 0x23c013b010e) (_C 3 24 (_V 19 0x2884807ce8f6c0f038e808002b5042b3828321c091b361e111a16141812580c160b36013a200200) (_C 19 3 (_V 3 0x83e013d0106) (_C 9 1 (_V 4 0x103f083e01070105) (_V 17 0x1e21601f02600afc30af24a258706c6e08782868e860042028f69123a073a296801ae200600)))))))))))) (_J 23 (_V 4 0x117023101260103) (_C 19 1 (_V 20 0x1484ec45145c407da0d650d004002ac0f280927191c011925142c0f250b01090d0601021b011d200100) (_C 9 0 (_V 4 0x1036083501070105) (_V 18 0x50856c5d007c10002b6b035082b86282427641c3c1e2118b00f4612160521294b0174200400)))))))))) (_C 5 9 (_V 20 0x1484a844407d24c560bc04002ac022b1c2809270725191c2a180b1449130c122c0c0b0b41011d200100) (_J 21 (_C 17 3 (_C 7 7 (_C 5 10 (_J 29 (_V 7 0x11102320134011d011802130104) (_J 29 (_Z 29 17) (_J 29 (_V 21 0x288434459c58807c08c02aff22d913402000ab080a0048c29d321c0b186e154614c00d580c460b020979033a200200) (_J 29 (_Z 21 29) (_V 21 0x14848444407d60bc48b500d004002ac022b1c28191d211807150b1437130c122c0c0b0b09033a011d200100))))) (_C 6 6 (_C 7 5 (_V 9 0x316062d0236033501340128041e01120303) (_C 16 2 (_V 6 0x437013601350134010a012a) (_C 3 8 (_J 35 (_V 5 0x1230116022d01350103) (_J 35 (_Z 1 35) (_J 35 (_V 6 0x1230116022d013501030102) (_J 35 (_Z 18 35) (_J 35 (_Z 21 35) (_J 35 (_Z 30 35) (_J 35 (_Z 38 35) (_J 35 (_V 4 0x123022d01350103) (_J 35 (_V 10 0x1300123042d02380437022601190114010b0203) (_J 35 (_Z 51 35) (_J 35 (_V 8 0x5110c230516062d011b051806130303) (_J 35 (_Z 53 35) (_J 35 (_Z 52 35) (_J 35 (_V 8 0x7300c230516062d1238011b07190303) (_J 35 (_Z 19 35) (_J 35 (_Z 56 35) (_J 35 (_Z 35 17) (_J 35 (_Z 35 48) (_V 20 0x1c8c0148c407c06a82adf138010c0adc04002accc26191c7319771543142c0f430b0109d50310027e011d200100))))))))))))))))))) (_V 8 0x5110516062d06380c35011b05180303)))) (_C 19 1 (_V 6 0x13010360135013401190206) (_V 10 0x5111232303607270525011b051e051806050904)))) (_C 20 1 (_V 21 0x28843444807dc0c80d602b4f13302000ab1289cc8702c63b855603c06b028e6b0a020938046b2a2002fc013a200200) (_V 21 0x322102390a46807c20602b206e80ad007042b30a000ab009b82a7fa1cfc1b022f0a601298295dd1401bc0a3406e028cdd0b0a09040c0a12800804882a00a00))) (_C 3 8 (_V 7 0x130023201310233012601190103) (_C 19 1 (_V 3 0x83401330106) (_C 9 0 (_V 4 0x1035083401070105) (_C 6 15 (_V 17 0x1e217711601f573606000ad724a0689a5870a06d6879c460042028f691206093101ae200600) (_C 17 7 (_V 4 0x237013601270104) (_C 7 15 (_V 18 0x288434448458807d40e198dc08002b56b280425321cc21e0b18580f4b12020933033a200200) (_C 3 23 (_V 18 0x1484bcc0407dace50ce048dd18d804002b5191c301977152c0f0109090310027e011d200100) (_C 6 16 (_V 8 0x51105160c3a06390637011b05180303) (_C 5 32 (_V 17 0x28843444807ca0eccce808002b543281227321c1e1e0b18580f2312020953013a200200) (_C 3 24 (_V 5 0x130023c013b013a0119) (_C 19 3 (_V 3 0x83d013c0106) (_C 9 1 (_V 4 0x103e083d01070105) (_V 17 0x168875044048029f07200af8096c2a8142601c20a716c6c043829ec21803180a3c04ec2921209ae0701240a0408282a01200)))))))))))))) (_C 17 3 (_C 0 0 (_J 29 (_Z 21 29) (_J 29 (_Z 29 17) (_J 29 (_Z 29 51) (_J 29 (_C 16 2 (_V 11 0x43203310834033301280227041d0112020a0204022a) (_V 20 0xa210d11201f02520ac808602b402000ab004ec2a702d60a74c873c4682c621851603e182c082404a428420020b013a200200)) (_C 19 1 (_C 16 2 (_V 21 0x1e212711601f02100abe48b409202b506000ab3c4a25877e87884604c564448042028c500a06094903502a8101ae200600) (_V 21 0x142101510ac1007c0f782ad04300ad45ac02b404000ab19075dc68055429901cb0a540430294b00f010c0a2c10240b5828601ef0a0d0008060428174200400)) (_V 9 0x5111232303405330727011b051806050904)))))) (_C 19 1 (_V 22 0x5214230101f01180abc04282ad04880ad254cc04002ac10283725191c43197c152314600d2c0c230b0109910685031d200100) (_V 9 0x5110516123230340c27011b051806050904))) (_C 19 1 (_V 8 0x1300232013110330119011502060103) (_C 9 0 (_V 4 0x1034083301070105) (_C 3 22 (_V 17 0x168875044048029fae3512000ad0096c2a801c20a716c6c043829ec218141503180a3c04ec292120901240a0408282a01200) (_C 19 2 (_V 3 0x83601350106) (_C 5 32 (_V 18 0xa214011201f5b3703300ad808002b443281227321c1e1e3e18580f23120209660553013a200200) (_C 20 3 (_V 20 0x14211a11401f03300ae124dc10002b4b9282427641c01080a785862c03de448066028e660a0409662a0d0174200400) (_C 16 8 (_V 20 0x14211a11401f02480ae405802b8493704000ad2e4a0909d9070042029e16187912b00c660a0409662a0d0174200400) (_C 5 35 (_V 19 0x14214611401f01290ae810c02b904000ad19070586ddc69086020540430294b00f010c0a2c10250008044c28174200400) (_C 3 26 (_V 8 0x43002160c3b093a0325011b031e0419) (_C 19 3 (_V 3 0x83c013b0106) (_C 9 1 (_V 4 0x103d083c01070105) (_V 17 0x168875044048029f07200af4096c2a801c20a716c6c043829ec218141503180a3c04ec2921209ae0701240a0408282a01200)))))))))))))))))) (_V 17 0x5085007d6c4010002ac082b2b283726641c3c1e21181613b00f21291502360174200400))))) 43 ⟨⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,row10.1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12.2⟩⟩⟩,⟨⟨⟨row13.1,row13.2⟩,⟨row14.1,row14.2⟩⟩,⟨⟨row15,row16.1⟩,⟨row16.2,row17⟩⟩⟩⟩,⟨⟨⟨⟨row18,row19⟩,⟨row2,row20⟩⟩,⟨⟨row21.2,row22⟩,⟨row23,row24⟩⟩⟩,⟨⟨⟨row25.1,row25.2⟩,⟨row26,row27⟩⟩,⟨⟨row28,row29⟩,⟨row3,row30⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨row31,row32⟩,⟨row33,row34⟩⟩,⟨⟨row35,row4⟩,⟨row5,row6⟩⟩⟩,⟨⟨⟨row7,row8⟩,⟨row9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
 exact _go 16 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L (0:ℤ))) (_B 13 (_L D) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq186_45) (_B 2 (_L (_p _v0)) (_L _cq186_5))) (_B 4 (_L _cq186_6) (_B 5 (_L _cq186_16) (_L _cq186_17)))) (_B 9 (_B 7 (_L _cq186_3) (_B 8 (_L _cq186_0) (_L _cq186_11))) (_B 11 (_B 10 (_L _cq186_12) (_L _cq186_22)) (_B 12 (_L _cq186_18) (_L _cq186_14))))) (_B 19 (_B 16 (_B 14 (_L _cq186_20) (_B 15 (_L (_p _v4)) (_L _cq186_4))) (_B 17 (_L _cq186_13) (_B 18 (_L _cq186_40) (_L _cq186_10)))) (_B 22 (_B 20 (_L _cq186_19) (_B 21 (_L _cq186_26) (_L _cq186_27))) (_B 24 (_B 23 (_L _cq186_28) (_L _cq186_29)) (_B 25 (_L (_p _v1)) (_L _cq186_7)))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_p _v2)) (_B 28 (_L _cq186_2) (_L _cq186_1))) (_B 30 (_L (_p _v10)) (_B 31 (_L (_p _v18)) (_L _0)))) (_B 35 (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_L _0))))) (_B 46 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 44 (_B 43 (_L _0) (_L _0)) (_B 45 (_L _0) (_L _0)))) (_B 49 (_B 47 (_L _0) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x21f0107011d) (_C 9 (-1) (_V 3 0x1020010f0106) (_C 17 2 (_C 16 2 (_V 13 0x8220a21011c051b031907180314060f010e02080503021e031d) (_V 15 0x3a08be8868080407e146c1c6404e4298671607143a10380c3a097d03071d0200)) (_C 6 7 (_J 13 (_C 19 1 (_C 20 0 (_V 12 0x10240522011c031907180314060f010e080b0208021e031d) (_C 16 2 (_C 6 6 (_V 13 0x312082608250621011c04180314060f010e02080302021e031d) (_V 15 0xc262825382438235020081f101c041b0b18100e1c0a03080705031e0100)) (_C 5 11 (_V 15 0x350d30267425382358215020081f281a1d101c0c1d0907052c0230010100) (_C 6 6 (_V 8 0x5120526202306210727011704050302) (_C 17 3 (_V 16 0x1090a3409102a507d80a8e20a2109c06402a02c17141591108c0c91091407fb05440314010500) (_V 4 0x1220228011a0102)))))) (_V 9 0x2123023092203190318011705140604051d)) (_C 20 0 (_V 12 0x30d10240522011c031907180314060f010e080b0208021e) (_J 17 (_C 5 10 (_V 17 0x120d3824082121255020081f0b1c1214091107101d0f0b0e1c0a070904020f010100) (_C 7 5 (_C 0 0 (_V 6 0x32702260125011c0418010e) (_C 19 1 (_V 9 0x12301120221102801270125011502050102) (_V 9 0x50d02120922302803190318011705140604))) (_C 16 2 (_V 6 0x1220427012601250108011e) (_C 19 1 (_V 16 0xb08ee0840ce02a874275020581a301535111d101c0c1d09040767055c0230010100) (_V 9 0x50d02120922302803190318011705140604))))) (_C 19 1 (_C 16 2 (_V 16 0x38241821282638255020081f101c0b180811100e1c0a030807050c02031e0100) (_V 16 0x1ec8c06882a101d00a9826402a501400a80d45a2c570445d041c031d024401c04c8285d1028b010400)) (_V 9 0x50d02120922302503190318011705140604))))) (_C 5 8 (_C 17 3 (_V 4 0x2240122011b0103) (_V 14 0x102410230f22a020101f1d1c0a180714380c1d0e0802071d09010200)) (_C 16 1 (_C 17 3 (_V 4 0x2250122011b0103) (_C 7 3 (_V 14 0xf1220262e25a020101f2d1c181962180714380c2d0e1702071d0200) (_V 16 0x92610253c240223a020101f201c16180714380c200e0f0808020f1e071d0200))) (_C 20 0 (_V 3 0x2250124010b) (_C 16 2 (_V 16 0x4a02a601500a94948807802a0301f671c181b151973181514670ea80a2008201e151d0600) (_J 19 (_C 9 0 (_V 3 0x11310270106) (_C 6 10 (_V 7 0x21303280119051801160114011d) (_C 3 16 (_V 11 0x3200a9da8a5c8a1407e4470586cc860245c046028c910e0a00) (_C 19 2 (_V 3 0x82a01290105) (_C 17 7 (_V 10 0x62b102a031b011905180116011402040303011d) (_C 7 14 (_V 14 0xf12a027202c2e2b101f2d1c181962180714380c2d0e1702071d0200) (_C 16 7 (_V 16 0x5027242d062c282a081f101c041b0b1806141c0c100e09080504091e061d0100) (_C 20 3 (_V 3 0x22e012d010b) (_C 3 24 (_V 15 0xa0271a2f702e042b101f161c2a1803170f160e10160e380a0e0902020200) (_C 19 3 (_V 3 0x830012f0105) (_C 9 1 (_V 4 0x1031083001060104) (_C 3 42 (_V 13 0x632a031101f1d1c081b041942180d160414380c1d0e041d0200) (_C 19 5 (_V 3 0x83301320105) (_C 9 2 (_V 4 0x1034083301060104) (_V 13 0x4034101f1d1c081b041942180d160414380c1d0e0606041d0200))))))))))))))) (_J 19 (_Z 34 19) (_J 13 (_C 5 14 (_V 14 0x6a0d5113e8261627a020101f081b07143a10380c3a09071d0f010200) (_C 17 4 (_V 7 0x11302280127011b011901180103) (_C 6 10 (_V 6 0x11301120229022801270102) (_C 19 1 (_V 14 0x113f02a2529a0201d1c081b0a180815380c1d0e08071e0508010200) (_C 9 0 (_V 4 0x102b082a01060104) (_V 13 0x1013a02b0729101f1d1c081b071911180714380c1d0e071d0200)))))) (_C 3 9 (_V 14 0x2c2774265c2267285020041b351930151d101c0c1d09040765010100) (_C 19 1 (_V 3 0x82901280105) (_C 17 6 (_V 10 0x10d0113042a1029021b01190118011402040203) (_C 16 3 (_V 17 0x30d0312142b0e2a2029081f111c0f1803141c0c110e0508050604040702051e0100) (_V 16 0x10d1313242b082a081f0a1c0d19011409101c0c0a0e0909050604020c010100)))))))))))))))) 31 ⟨⟨⟨⟨⟨bad,⟨row0,row10.1⟩⟩,⟨row10.2,⟨row11.1,row11.2⟩⟩⟩,⟨⟨row12.2,⟨row13.2,row14.1⟩⟩,⟨⟨row14.2,row15⟩,⟨row16.2,row17⟩⟩⟩⟩,⟨⟨⟨row19,⟨row2,row20⟩⟩,⟨row21.2,⟨row22,row23⟩⟩⟩,⟨⟨row24,⟨row25.1,row25.2⟩⟩,⟨⟨row26,row27⟩,⟨row3,row4⟩⟩⟩⟩⟩,⟨⟨⟨⟨row5,⟨row6,row7⟩⟩,⟨row8,⟨row9,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
 exact _go 15 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L (0:ℤ)) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 22 (_B 11 (_B 5 (_B 2 (_B 1 (_L _cq186_46) (_L (_p _v0))) (_B 3 (_L _cq186_5) (_B 4 (_L _cq186_6) (_L _cq186_16)))) (_B 8 (_B 6 (_L _cq186_17) (_B 7 (_L _cq186_3) (_L _cq186_0))) (_B 9 (_L _cq186_11) (_B 10 (_L _cq186_12) (_L _cq186_39))))) (_B 16 (_B 13 (_B 12 (_L _cq186_18) (_L _cq186_9)) (_B 14 (_L (_p _v4)) (_B 15 (_L _cq186_4) (_L _cq186_13)))) (_B 19 (_B 17 (_L _cq186_10) (_B 18 (_L _cq186_26) (_L _cq186_27))) (_B 20 (_L _cq186_28) (_B 21 (_L _cq186_29) (_L (_p _v11))))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L _cq186_21) (_L (_p _v1))) (_B 25 (_L _cq186_7) (_B 26 (_L (_p _v2)) (_L _cq186_2)))) (_B 30 (_B 28 (_L _cq186_1) (_B 29 (_L (_p _v10)) (_L (_p _v18)))) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))) (_B 38 (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0)))) (_B 41 (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))) (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x21e0107011c) (_C 9 (-1) (_V 3 0x101f010e0106) (_J 12 (_C 5 8 (_V 6 0x10c02200111020e011c0101) (_C 20 0 (_V 10 0x20c10210120011b01180517010d080b0208021d) (_C 5 9 (_V 16 0x1f225021301f121e011a0a1503170d110a0f1a0e010d280a0a090d1c12010100) (_C 17 2 (_C 16 2 (_V 13 0x8240a23011b051a031807170311060e010d02080503021d031c) (_V 13 0x28242e23301f121e181a0a154b1712130a0f010d0a0917030100)) (_C 7 4 (_C 19 1 (_C 8 0 (_V 16 0x31002261025042406231021011b04170112020f010d080a0209010702050302) (_V 12 0x210122606240623301f081b04180a152717090d03020100)) (_V 10 0x10c10250424021b05180d170111020d0204011c)) (_C 16 2 (_C 19 1 (_J 22 (_C 17 3 (_V 8 0x425012401220227011601080103011d) (_V 18 0x902620212027301f031b0f190a150f170912040f040d100a040909071205100209010100)) (_J 22 (_V 9 0x10260425012402220116011201080205011d) (_J 22 (_V 16 0x50262c251f24601f1a1e021a2416141506170512020d0b0805070a050b1d0200) (_J 22 (_V 13 0x18250322601f241e0d1b021a03183d1614150f0d0608061d0200) (_V 12 0x8250223301f121e061b0a161b17070d02080102021d0100))))) (_V 12 0x50c10261025021b011809170111020d04080204041d011c)) (_C 20 1 (_C 19 1 (_C 7 6 (_V 17 0x391001300a94e08d08a009c02a7301f0a150f14031709124c0f010d4c0909074e051c020100) (_V 18 0x282602230f283027301f0c1e0a1503170312010d140b0508030706050102051d12010100)) (_C 9 0 (_V 4 0x1028082701060104) (_V 17 0x6026f02830275a1e1f1b051a031832158e170311240d300b0c0806040c1d031c0500))) (_C 19 1 (_V 17 0x2d00a9811402a701b00a7e5078d46568547c506c5c1c49683c243405a028a5a0907078a0507010900) (_C 9 0 (_V 4 0x1028082701060104) (_C 3 24 (_C 17 7 (_V 11 0x62a3028121e051b041a0a1523170313060d03030100) (_C 6 16 (_V 11 0x42b022a3028121e051b0a1523170313060d01020100) (_V 13 0x62b062930280c1e051b011a0a1517170312060d030703010100))) (_C 19 3 (_V 3 0x82a01290105) (_C 9 1 (_V 4 0x102b082a01060104) (_V 10 0x202b241e0a1b14150114321701130c0d04060200))))))))))))) (_V 9 0x30c301f121e021b02190a151717030d0100)))) 30 ⟨⟨⟨⟨⟨bad,row0⟩,⟨row10.1,⟨row10.2,row11.1⟩⟩⟩,⟨⟨row11.2,⟨row12.2,row13.2⟩⟩,⟨row14.1,⟨row14.2,row16.1⟩⟩⟩⟩,⟨⟨⟨row16.2,row18⟩,⟨row2,⟨row20,row21.2⟩⟩⟩,⟨⟨row23,⟨row25.1,row25.2⟩⟩,⟨row26,⟨row27,row28⟩⟩⟩⟩⟩,⟨⟨⟨⟨row29,row3⟩,⟨row4,⟨row5,row6⟩⟩⟩,⟨⟨row7,⟨row8,row9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad64
 have bad : 0 <= -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
 exact _go 17 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq186_47) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 5 (_B 4 (_L _cq186_5) (_L _cq186_6)) (_B 6 (_L _cq186_16) (_L _cq186_17)))) (_B 11 (_B 9 (_B 8 (_L _cq186_3) (_L _cq186_31)) (_B 10 (_L _cq186_0) (_L _cq186_11))) (_B 13 (_B 12 (_L _cq186_12) (_L _cq186_22)) (_B 14 (_L _cq186_18) (_L _cq186_14))))) (_B 22 (_B 18 (_B 16 (_L _cq186_20) (_B 17 (_L (_p _v4)) (_L _cq186_4))) (_B 20 (_B 19 (_L _cq186_13) (_L _cq186_40)) (_B 21 (_L _cq186_10) (_L _cq186_19)))) (_B 26 (_B 24 (_B 23 (_L _cq186_26) (_L _cq186_27)) (_B 25 (_L _cq186_28) (_L _cq186_29))) (_B 28 (_B 27 (_L (_p _v11)) (_L _cq186_21)) (_B 29 (_L (_p _v1)) (_L _cq186_7)))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L (_p _v2)) (_B 32 (_L _cq186_2) (_L _cq186_1))) (_B 35 (_B 34 (_L (_p _v10)) (_L (_p _v18))) (_B 36 (_L _0) (_L _0)))) (_B 41 (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))) (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))))) (_B 53 (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0)))) (_B 57 (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))) (_B 59 (_B 58 (_L _0) (_L _0)) (_B 60 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22301090121) (_C 9 (-1) (_V 3 0x102401110107) (_C 17 2 (_C 16 2 (_V 13 0x8260a250120051f031d071c031606110110020a050402220321) (_V 17 0x3009b60970090308dc47c0c747c68045029c561802163012100e300b6c04022114020100)) (_C 6 7 (_C 16 1 (_V 11 0x82705260120031d071c031606110110020a02220321) (_C 20 0 (_V 3 0x2280127010d) (_C 17 3 (_C 5 9 (_V 18 0x384aa00a2209ca0940c002a4302347207c1a66163212bc11400c320b140366210902be010400) (_C 19 1 (_C 7 4 (_C 8 0 (_V 15 0x314042c102b08270625022d0120041c011702120110020b010902060303) (_V 18 0xf14282c20282825102dc0242a20081d1f1a691c021604121610100c040b020814030100)) (_J 15 (_C 16 2 (_J 27 (_V 8 0x12c012a0229042d011b010a01040122) (_J 27 (_V 9 0x12c102b022a042d011b0117010a02060122) (_J 27 (_V 17 0x470f542c202b20281226a02dc0240c23051f531b1f1a100c240a0406242214020100) (_J 27 (_Z 27 15) (_V 18 0xf2c202b20280a25442dc0240c2317201f1b151c0310100c0d0a040605030d2222010100))))) (_C 5 11 (_V 17 0x470f202b8425542ec02dc0240c233d1e1f1a3012100e300b04064203140253010100) (_C 6 6 (_V 8 0x514202b0625072f052e011904060303) (_J 27 (_V 4 0x229012f011b0104) (_J 27 (_V 6 0x102b012f012e011b01170206) (_J 27 (_C 8 1 (_V 17 0x11c3c15802ab9c30962fc02dc024051f531b1f1a54173012100e300b5409ac0614020100) (_V 16 0xbd0f9d1401440a9806202b002400ab409002a4181d5d1a5619b2169012300e900bb2083c020300)) (_J 27 (_Z 27 15) (_V 18 0x1630a3c31002ab01060aa6ccbc0f002ad03c00a926c6d3864785fc049403bc02c782406202868304640219010500)))))))) (_C 0 0 (_C 7 5 (_J 27 (_V 11 0x10f0229022f032e0120011b041c0116021101100104) (_J 27 (_Z 27 15) (_J 27 (_Z 27 46) (_J 27 (_V 6 0x12a022f032e0120041b0110) (_V 18 0x110f20280a25462f442ec0240c2339201f1b9d1c111604121e112510100c040b05030100))))) (_C 16 2 (_V 6 0x12a01260430012f010a0122) (_J 19 (_V 18 0x4e2d05600aac04b02a5c030c024911e1f1a541747133012100e300b0609ac069603140253010100) (_V 18 0x3c4b444402ab03060a940c002b003000a91f0691c600424297016f0a4f0049003b002c6024088828601830a0d400804142810400)))) (_V 19 0x88b4e450b0b00a802ab20287c25d32ec024471d1f1a28170412100c040b060954063e0314020100)))) (_V 9 0x214302b0926031d031c0119051606050521))) (_V 4 0x2290126011e0103)))) (_C 17 3 (_V 4 0x2270126011f0104) (_C 7 4 (_V 14 0xb141c282027c0240c2326201f1a511c0216100e1210100302210100) (_C 16 1 (_V 16 0x40291428c0240c231620051f1f1a111c0216100e0210100a1022022125010100) (_C 20 0 (_V 3 0x22a0129010d) (_C 5 10 (_V 18 0x20cae00aa20a4a09d78980c002a4302347207c1a08163212400c320b140308210902be010400) (_C 7 5 (_C 19 1 (_V 19 0x23143c2c202a30295027802dc0242e201f1a711c061710121a10100c100b0609100628030100) (_V 18 0x502c202a01a00ab4308cf880147d4c747c68041029c161604122a10100c040b0c07340516210100)) (_C 3 9 (_C 19 1 (_C 16 2 (_V 19 0x1f8b06cae00a8a09c05c02af02000ab80c002a447207c1a1817400c4c0a1809400614034c220902be010400) (_J 21 (_Z 45 21) (_J 21 (_Z 38 21) (_J 15 (_V 17 0x2f0f3c15902f802ec0240620051f1f1a06172412100e240b060910060e020b010100) (_V 6 0x130012b0126102e01170206))))) (_V 3 0x82e012d0105)) (_C 19 1 (_V 3 0x82e012d0106) (_C 9 0 (_V 4 0x102f082e01070105) (_C 7 14 (_V 13 0x60c006002af18233c203e1a661c051901180e16200e14100e210200) (_C 5 29 (_V 14 0x144c5c8c00c002af30232720141f7c1a20180816400e08212902de010400) (_C 19 2 (_V 15 0x5000ac91cc4c8c00c002af47201c1e7c1a18191817400e1809a006090246010400) (_C 17 7 (_V 16 0x6182b302d00ac8c0c300bc308f207c7c68041429c53182f16100e5a05c3042f2114020100) (_C 20 3 (_V 19 0x50340a331032c02f0c231d201f1a2d1c0316100e0910280d0a0a020505030a22032110010100) (_C 5 32 (_V 18 0x64d500d050cc06002af18232c203e1a5e1c0f18041608120410200c080b0a0304213b010200) (_C 16 8 (_V 17 0x50360a352034c02f0c232020051f1f1a391c02160c10100c100a1022022107010100) (_C 6 17 (_V 16 0x1b0df00db00bc308c147c0c747c68045029c561802163012100e300b022114020100) (_C 5 35 (_V 16 0x1110ae1c8dc0c002b603000abcc08c507df0691c60205b0049003b002c2085400804142810400) (_C 19 3 (_V 17 0xd200ae69ce006402b606000abe3881a87be0692464c05d904a0039902cc024069028612020f010800) (_C 9 1 (_V 4 0x103a083901070105) (_C 7 30 (_V 13 0x60ec06002ba18233c203e1a661c051901180e16200e14100e210200) (_C 20 7 (_V 17 0x4880af3d4ec0f802ba5e238e20281ff81a0117800e02440a3644280424881e4488480805f02810800) (_V 17 0x303c18232d203e1a4e1c05190a1802160612080e0510180c060b1807022124010200))))))))))))))))))))))))))) 35 ⟨⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨⟨row10.1,row10.2⟩,⟨row11.1,row11.2⟩⟩⟩,⟨⟨⟨row12.2,row13.1⟩,⟨row13.2,row14.1⟩⟩,⟨⟨row14.2,row15⟩,⟨row16.2,row17⟩⟩⟩⟩,⟨⟨⟨row19,⟨row2,row20⟩⟩,⟨⟨row21.2,row22⟩,⟨row23,row24⟩⟩⟩,⟨⟨⟨row25.1,row25.2⟩,⟨row26,row27⟩⟩,⟨⟨row28,row29⟩,⟨row3,row4⟩⟩⟩⟩⟩,⟨⟨⟨⟨row5,⟨row6,row7⟩⟩,⟨⟨row8,row9⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
 exact _go 14 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L (0:ℤ)) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (0:ℤ)) (_L (u/2))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq186_48) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 4 (_L _cq186_5) (_B 5 (_L _cq186_6) (_L _cq186_31)))) (_B 9 (_B 7 (_L _cq186_0) (_B 8 (_L _cq186_11) (_L _cq186_12))) (_B 10 (_L _cq186_39) (_B 11 (_L _cq186_18) (_L _cq186_9))))) (_B 18 (_B 15 (_B 13 (_L (_p _v4)) (_B 14 (_L _cq186_4) (_L _cq186_13))) (_B 16 (_L _cq186_40) (_B 17 (_L _cq186_10) (_L _cq186_19)))) (_B 21 (_B 19 (_L _cq186_26) (_B 20 (_L _cq186_27) (_L _cq186_28))) (_B 22 (_L _cq186_29) (_B 23 (_L (_p _v11)) (_L _cq186_21)))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_p _v1)) (_B 26 (_L (_p _v13)) (_L _cq186_53))) (_B 28 (_L _cq186_34) (_B 29 (_L _cq186_54) (_L _cq186_57)))) (_B 33 (_B 31 (_L _cq186_55) (_B 32 (_L _cq186_7) (_L (_p _v2)))) (_B 34 (_L _cq186_2) (_B 35 (_L _cq186_1) (_L (_p _v10)))))) (_B 42 (_B 39 (_B 37 (_L (_p _v18)) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22501060123) (_J 11 (_C 5 8 (_V 6 0x10b02260112020d01230101) (_J 15 (_C 20 0 (_V 16 0xa16031b08190d0b8027082602250d2201212a18030d030c400a100710240100) (_C 5 9 (_V 17 0xa16031b08191f285027022501210d120a0f0a0e1d0d28090a080d230a0210010100) (_C 17 3 (_C 9 0 (_J 30 (_C 20 1 (_J 23 (_C 16 2 (_V 11 0x4290328082c01220418010c0207020402240217031e) (_C 7 6 (_V 11 0x41b0210402a062d182c041801150114060e0608041e) (_V 18 0xa16031b0819382b0629112d01130a0f010d1c0a07070106030407240a02100104170100))) (_J 23 (_C 16 2 (_V 12 0x41b402a0528082c012204180213010c020702240217031e) (_C 7 6 (_V 11 0x21b202a032d0c2c081802140113030e03080117021e) (_V 17 0x14160a1b1019582b402a1f2d042502210513140f2c0a0b070b241402200105170200))) (_J 23 (_Z 30 23) (_J 23 (_Z 23 15) (_C 16 2 (_V 15 0x61b10190328182c04250d2202212018060d060706240702060114170200) (_V 16 0xb86c0c40606409402aa782c0e200a15011403131a0f1e0e1e0803061e021e170300)))))) (_V 17 0xa160c1b0819502b902a0a2902250218031503140a0e28090a0805040a02021e0100)) (_C 7 4 (_C 8 0 (_C 7 3 (_V 6 0x128022d0122031f0718010c) (_C 16 2 (_C 17 2 (_V 10 0x42f042e012d02210112020d0107020401240123) (_V 14 0x21b0210012b202a0827042f022c0113010e0409010801060203021e)) (_V 9 0x42b082e0122041f0c180114020e010c0208))) (_V 14 0xa16031b08190c2b082c0b220121071f29180312090d010c03050100)) (_C 16 2 (_V 17 0xa16031b0819112b06291c2c042101130a0f010d07070106030407240a02101e0100) (_C 7 5 (_V 11 0x41b0210402a062d182c041f081801150114060e0608) (_C 6 5 (_V 13 0xa16031b08190d2e0a2d0225012116180814030d0a02081e0100) (_C 17 2 (_V 4 0x22f012e01210104) (_J 26 (_V 15 0xc858986c0440a064c86805c02aa1029322d07150513320f05060804601e0500) (_J 26 (_V 4 0x11a011f01180102) (_J 26 (_Z 45 26) (_J 26 (_V 15 0xc858986c0440a064c86805c02aa102907150513320f0506080432022e1e0500) (_J 26 (_V 5 0x110011a022f0103011e) (_J 26 (_V 4 0x11a022901210104) (_J 26 (_V 17 0xa16031b0d100819111a1c2f282c01130a0f0a0e010d0a0801060e030a021d1e0100) (_J 26 (_V 9 0x41b051a402a08290221051f051801150404) (_J 26 (_Z 13 26) (_J 26 (_V 3 0x11b011a102a) (_J 26 (_V 17 0x2858906c78402064446808402aa3e2f282c12130a0f0a0e0a0801061f030a022e1e0100) (_J 26 (_V 9 0x51a12290721051f051801150512060d0904) (_V 15 0xc858986c0440a06805c02aa1029322d07150513320f0506080432022e1e0500))))))))))))))))))) (_V 15 0xa160819302a06290225052202210a180115021203040223050201010100)) (_C 5 10 (_V 18 0xa16031b0819112a1c2950270d2001130a0f0a0e010d28090a0801060e030a0210010100) (_J 28 (_J 30 (_C 7 5 (_V 6 0x12a022b01220418010c031e) (_J 23 (_C 8 2 (_C 6 9 (_C 16 2 (_V 16 0xa16031b08191c2e032d112b01130a0f010d0707010607240a02100101170100) (_J 17 (_Z 28 17) (_J 17 (_V 4 0x111022901200103) (_V 16 0x1416061b1f11041c1019502e062c0513140f140e140805061402010102170200)))) (_V 14 0xa16031b0d1c08190b2d0e2c0a2b08130a0f08060a02100101170100)) (_C 17 4 (_V 9 0x122d0a2c01150512060d050509040717051e) (_C 7 6 (_V 13 0xa16031b0819062e062d022c082202201618030d030302020100) (_C 16 2 (_V 16 0xa16031b0819102f082e032202180113010d04070106042407020a0101170100) (_J 17 (_Z 28 17) (_J 17 (_V 4 0x111022d01200103) (_C 8 5 (_V 16 0x1416061b1f11041c10190630502f0513140f140e140805061402010102170200) (_V 12 0xa16031b03110819023005220a18030d0502030101170100)))))))) (_J 23 (_V 7 0x21c012a02290120011301030117) (_J 23 (_Z 30 23) (_J 23 (_Z 23 15) (_J 17 (_Z 28 17) (_J 17 (_V 4 0x111022901200103) (_V 15 0x31b031108190229022b042206180113010d01060103060205010a170100)))))))) (_C 5 12 (_V 15 0xa16031b031008190829022b05220a180113010d010604030502091e0100) (_C 8 2 (_V 9 0x21c01100229022c012b011301060103011e) (_C 7 5 (_V 14 0xa16031b0210081906290a2d022c022b0a22021f2018030d03030100) (_C 17 4 (_J 17 (_Z 28 17) (_J 17 (_V 5 0x111011002290103011e) (_C 16 2 (_V 8 0x42f022e012d012b0121010701040124) (_V 17 0xa16031b11110819282f062e0421011f0113090f0a0e010d0a08010603040a020100)))) (_V 15 0x32160f1b031c0b102819182e192232180215051305060c0319021f1e0500)))))) (_J 29 (_Z 29 28) (_C 9 0 (_V 3 0x21c011d302b) (_C 5 32 (_C 17 7 (_V 15 0xa160819062d302b0225052202210a180115021203040223050201010100) (_V 13 0xa160819022d022c302b022505220e1801140103050205010100)) (_V 12 0x28160c1b2019032c08251422022028180315140209010400))))))))) (_C 20 0 (_V 16 0xa16031b08190d0b8027082602250d2201212a18030d030c400a100710240100) (_C 7 5 (_C 5 9 (_V 9 0x229012808270112010e020d040901080123) (_J 23 (_Z 23 15) (_J 23 (_J 28 (_C 17 2 (_C 16 2 (_V 13 0x3100a2a082b0122082104180312060d010c0207050402240323) (_V 10 0x21c03280c2b021f0a1802140113030e03080117)) (_V 7 0x21c022a01290113010f01030117)) (_V 14 0xa16031b091c08190c2802250b220121071f29180312010c03230100)) (_J 23 (_C 7 3 (_V 6 0x22a01290122031f0718010c) (_C 17 2 (_C 16 2 (_V 10 0x12a042c042b02210112020d0107020401240123) (_V 10 0x128042c022b0121011f05180114010e01080104)) (_C 8 0 (_J 28 (_V 18 0xa16031b211c08195027222c3e2b0a1f12131e0f0a0e28090a0812061f030a021a170100) (_V 14 0xa16031b091c08190c2802250b220121071f29180312010c03230100)) (_C 16 2 (_C 7 4 (_V 14 0xa16031b08190a2e062c022b0a22041f22180212070d020501030100) (_V 16 0xa16031b0819082e102d0322012102180113010d04070106042407020a170100)) (_V 11 0x1100328042d022b0122021f0618010e010c01080103))))) (_J 23 (_V 6 0x12902280122031f010c0717) (_C 16 2 (_V 15 0x61b1019182a032904250d2202212018060d060706240702060114170200) (_V 15 0x306c08408066e0a958a02094a088d07c0420298031517142e0e2e0828170400))))))) (_C 5 9 (_V 14 0x1416061b101911290a280425052202210612120d06230f0216010200) (_C 6 9 (_C 6 5 (_V 14 0xa16031b0819252b0a2802250121361810140812130d08230a020100) (_J 28 (_C 8 1 (_C 6 8 (_C 17 3 (_C 16 2 (_V 8 0x1290128042f022e0121010701040124) (_J 23 (_Z 23 15) (_J 23 (_V 16 0x1416061b381c10192f2b502f0425022105141f13140e140814021b011f170200) (_J 23 (_C 17 2 (_V 4 0x12b023001210104) (_V 17 0xa16031b211c08193e30282f222c0a1f12131e0f0a0e0a0812061f030a021a170100)) (_J 23 (_V 17 0xa16031b0819282f282e1521011f111401130a0e010d0a08010614040a023b170100) (_V 16 0x181b401c4019d82f0d221215071408131c0f360e360808064302050150170800)))))) (_V 4 0x22e012d010f0103)) (_V 17 0x1416061b241c10195027252d262c0522022115130a0e28090a0815060f0216010200)) (_C 5 11 (_V 14 0x1416061b10190a28112d102c052202210612120d06050f0216010200) (_C 16 2 (_V 6 0x12a0128042e012d01070124) (_C 4 0 (_J 17 (_Z 28 17) (_J 17 (_V 16 0x32160f1ba9112819322fc82ebe2c321f24155a12430f320e330d32085a050500) (_V 16 0x1416061b13111019012a282e0522022102130a0e020d0a0802060f0203010200))) (_J 17 (_Z 28 17) (_J 17 (_J 26 (_Z 47 26) (_J 26 (_V 4 0x11a011f01180102) (_J 26 (_Z 40 26) (_J 26 (_V 13 0x32160f1b1111111c2819321a5a2f0a2c321f08150b0f8c020500) (_J 26 (_V 9 0x210091a0a2c031f031801150512060d0505) (_J 26 (_Z 26 17) (_J 26 (_V 6 0x111011a022c0112020d0105) (_J 26 (_V 7 0x411041c0210051a031f03180115) (_J 26 (_Z 13 26) (_J 26 (_Z 26 28) (_J 26 (_V 3 0x11a022c0105) (_J 26 (_V 8 0x9110210051a031f031801150512060d) (_V 13 0x32160f1b1111111c281a32285a2f0a2c321f08150b0f8c020500))))))))))))) (_V 16 0xa16031b11110819032a092f282e01210a1f01130a0e010d0a08010613020100))))))) (_V 7 0x61c0510092a0321011505120523))) (_C 17 4 (_V 4 0x22b012a01210104) (_C 5 13 (_V 15 0xa16031b0819022c082b05220a180113030f010d01060403050206010100) (_J 28 (_J 23 (_Z 23 15) (_J 23 (_V 5 0x21c012c012a01130117) (_J 23 (_V 15 0x32160f1b031c2819182b19223218021505130b0f05060c03190214170500) (_J 23 (_V 15 0x32160f1b031c2819182b1922021505130b0f05060c031902140132170500) (_V 15 0xf1b031c2819182b19223218021505130b0f05060c031902140132170500))))) (_J 29 (_Z 29 28) (_C 9 0 (_V 3 0x21c011d302d) (_C 17 7 (_V 15 0xa160819062e302d0225052202210a180115021203040223050201010100) (_V 15 0x1416061b1019062e02250a22141801150113030f010603030a0207010200))))))))))))) (_V 11 0xa16031b0819030b0225022202200a18030d08020100))) 37 ⟨⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨row10.1,⟨row10.2,row13.1⟩⟩⟩,⟨⟨row13.2,⟨row14.1,row14.2⟩⟩,⟨row16.1,⟨row16.2,row18⟩⟩⟩⟩,⟨⟨⟨row2,⟨row20,row21.2⟩⟩,⟨row22,⟨row23,row24⟩⟩⟩,⟨⟨row25.1,⟨row25.2,row26⟩⟩,⟨row27,⟨row28,row29⟩⟩⟩⟩⟩,⟨⟨⟨⟨row3,⟨row30,row35⟩⟩,⟨row36,⟨row37,row38⟩⟩⟩,⟨⟨row39,⟨row4,row5⟩⟩,⟨row6,⟨row7,row8⟩⟩⟩⟩,⟨⟨⟨row9,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
 exact _go 16 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L (0:ℤ))) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 35 (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_49) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_L _cq186_5))) (_B 6 (_B 5 (_L _cq186_6) (_L _cq186_16)) (_B 7 (_L _cq186_17) (_L _cq186_3)))) (_B 12 (_B 10 (_B 9 (_L _cq186_31) (_L _cq186_0)) (_B 11 (_L _cq186_11) (_L _cq186_12))) (_B 14 (_B 13 (_L _cq186_22) (_L _cq186_18)) (_B 15 (_L _cq186_14) (_B 16 (_L _cq186_9) (_L _cq186_20)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_p _v4)) (_L _cq186_4)) (_B 20 (_L _cq186_13) (_L _cq186_10))) (_B 23 (_B 22 (_L _cq186_19) (_L _cq186_26)) (_B 24 (_L _cq186_27) (_B 25 (_L _cq186_28) (_L _cq186_29))))) (_B 30 (_B 28 (_B 27 (_L (_p _v1)) (_L (_p _v13))) (_B 29 (_L (_p _v14)) (_L (_p _v15)))) (_B 32 (_B 31 (_L _cq186_56) (_L _cq186_52)) (_B 33 (_L _cq186_53) (_B 34 (_L _cq186_7) (_L (_p _v2)))))))) (_B 52 (_B 43 (_B 39 (_B 37 (_B 36 (_L _cq186_2) (_L _cq186_1)) (_B 38 (_L (_p _v10)) (_L (_p _v18)))) (_B 41 (_B 40 (_L _0) (_L _0)) (_B 42 (_L _0) (_L _0)))) (_B 47 (_B 45 (_B 44 (_L _0) (_L _0)) (_B 46 (_L _0) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_B 51 (_L _0) (_L _0)))))) (_B 61 (_B 56 (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0))) (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_B 60 (_L _0) (_L _0))))) (_B 65 (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_L _0))) (_B 67 (_B 66 (_L _0) (_L _0)) (_B 68 (_L _0) (_B 69 (_L _0) (_L _0)))))))) (_C 8 (-1) (_V 3 0x22701090125) (_C 9 (-1) (_V 3 0x102801120107) (_C 17 2 (_C 16 2 (_V 13 0x82a0a29012405230321071a031606120111020a050402260325) (_V 17 0x11d021b442a4a293028022728235a1a1f1802161113100e110b25040225061c0100)) (_J 15 (_C 20 0 (_V 14 0x114080f302a022903240c1a011602120311180d060a010306260125) (_C 5 9 (_V 20 0x21d041b292b402a0c29602804270d2410211616081324120d11200c080b0603162527010c1c0200) (_C 17 3 (_C 19 1 (_C 16 2 (_C 0 0 (_V 20 0x11d021b052f2c2e202d072b202a0629302802270c240e1a0c11100c070a040603030726061c0100) (_V 21 0x31d1314061b1c2f442e902d602a382990281c240a1a03171c11300c050a030912061c030526121c0300)) (_J 31 (_C 8 1 (_V 19 0x475d87cd450086d10b807c02ad7029382f302822211d171113100e110b1d093e063803061c0100) (_V 18 0x31d281f061bcc2ede2c8e2f90283a2366211f1944163313300e330b44086f04121c0300)) (_J 31 (_Z 1 31) (_J 31 (_J 32 (_Z 32 31) (_J 32 (_V 4 0x1200121011a0102) (_J 32 (_V 11 0x11f01140320042e022901240221061a0113010b0103) (_J 32 (_V 18 0x1474048029f12140a1b552002500ab458a7c0a2a8842c64145d4038142528182c0c04802821e1c0500) (_J 32 (_V 6 0x11f01140120022901030102) (_J 32 (_V 4 0x120022c01230104) (_J 32 (_V 20 0x11d5a1f1914021b1c20442e302d38293028222101171113100e110b010906061c035a02061c0100) (_J 32 (_V 9 0x520202d082c02230521051a011904060404) (_J 32 (_Z 18 32) (_J 32 (_V 3 0x120082d0106) (_J 32 (_V 20 0x475d87cd450086c708110b807c02ad7029302822211d171113100e110b01093e0638037602061c0100) (_J 32 (_V 9 0x520122c07230521051a0119051606120904) (_V 20 0x51dfe1f45140a2001540ab811c02ad3829f028aa211c1905175513500e550b05098e061c03fe021e1c0500))))))))))))) (_J 31 (_Z 17 31) (_J 31 (_V 18 0x11d521f021b442e202d3e2c3028022722231d181113100e110b04061f040201061c0100) (_J 31 (_Z 26 31) (_J 31 (_Z 34 31) (_J 31 (_C 8 0 (_V 19 0x874dc7c106e20b80b402ad7a294e2f6028111829172213200e220b29095a063d032d010c1c0200) (_C 5 11 (_V 18 0x21d0a1f041b882e20292d300c2f6028111804162213200e220b040810032d010c1c0200) (_C 8 1 (_C 16 3 (_J 30 (_V 19 0x4750478d47c086d10b807c02ad70293831302822211d171113100e110b1d093e063803061c0100) (_J 30 (_Z 1 30) (_J 30 (_V 20 0x4750478d47c086d10b807c02ad70293831302822211d171113100e110b1d093e0638034102061c0100) (_J 30 (_Z 17 30) (_J 30 (_V 7 0x51e042c01300223012101180204) (_J 30 (_Z 26 30) (_J 30 (_Z 31 30) (_J 30 (_Z 35 30) (_J 30 (_V 12 0x11e021f042e102d0429023101170113010b010902060203) (_J 30 (_V 8 0x11e022c043201300123010a01040126) (_J 30 (_V 4 0x11e011f02290103) (_J 30 (_V 4 0x11e022c01230104) (_J 30 (_Z 48 30) (_J 30 (_V 9 0x11e011f102d022902310117010902060103) (_J 30 (_Z 18 30) (_J 30 (_V 3 0x11e082d0106) (_J 30 (_V 8 0x11e011f102d02290130011702060103) (_J 30 (_V 3 0x11e02310109) (_J 16 (_V 18 0x51d1e1e3e1f0a1b01540ab811002ad26290a2ff028aa101d195513500e550b880613030a010500) (_V 3 0x22f01330108)))))))))))))))))))) (_V 18 0x2874506c19802ad802c02a80ac850bc07802a80c2329195518aa13a00eaa0bcc06400414013c1c0a00)) (_V 18 0x11d021b442e7a2c4a313028262322210d19241611131012100e110b24083d04061c0100)))) (_J 31 (_C 8 1 (_V 13 0x61f0514182e302d0629022f011901170613060b010906060303) (_V 18 0x11d081f021b642e5a2c3a2f3028162322210d191c161913100e190b1c082d04061c0100)) (_J 31 (_J 16 (_V 16 0x61d661f0c1b02800ab404802a80422a0100b190b180617600e060950067801241c0600) (_V 19 0x1074dc7c206cd0b808c02ad1829c028172f22181b170d13400e0d0b040946060c035a01181c0400)) (_J 31 (_V 4 0x11f022901220103) (_J 31 (_C 8 0 (_V 18 0x874f47c106e20b80b402ad4e2f60280623111829172213200e220b29095a062d010c1c0200) (_C 5 11 (_V 17 0x21d101f041b882e2d300c2f60280623111804162213200e220b04082d010c1c0200) (_C 8 1 (_C 16 3 (_J 30 (_V 18 0x4750478e07c086d10b807c02ad38313028032322211d171113100e110b1d093e06061c0100) (_J 30 (_Z 1 30) (_J 30 (_V 19 0x4750478e07c086d10b807c02ad38313028032322211d171113100e110b1d093e064102061c0100) (_J 30 (_Z 17 30) (_J 30 (_V 7 0x51e042c01300223012101180204) (_J 30 (_Z 26 30) (_J 30 (_V 4 0x11e011f022c0104) (_J 30 (_Z 35 30) (_J 30 (_V 10 0x11e021f042e102d023101170113010b01090206) (_J 30 (_V 8 0x11e022c043201300123010a01040126) (_J 30 (_Z 31 30) (_J 30 (_V 4 0x11e022c01230104) (_J 30 (_Z 48 30) (_J 30 (_V 7 0x11e011f102d0231011701090206) (_J 30 (_Z 18 30) (_J 30 (_V 3 0x11e082d0106) (_J 30 (_V 6 0x11e011f102d013001170206) (_J 30 (_V 3 0x11e02310109) (_J 16 (_V 18 0x51d1e1e3e1f0a1b01540ab811002ad562c0a2ff028aa101d195513500e550b88062b040a010500) (_V 3 0x22f01330108)))))))))))))))))))) (_V 18 0x2874506c19802ad802c02a80ac850bc07802a80c2329195518aa13a00eaa0bcc06400414013c1c0a00)) (_V 18 0x11d021b442e7a2c4a313028262322210d19241611131012100e110b24083d04061c0100)))) (_J 31 (_V 18 0x21d2d1f041b882e2029602804270a22111804162213200e220b100304252d010c1c0200) (_J 31 (_C 6 6 (_V 8 0x51f0514202d0629072f011904060303) (_C 8 1 (_C 16 3 (_J 30 (_V 18 0x4750478086d10b807c02ad3830382f3028032322211d171113100e110b1d093e06061c0100) (_J 30 (_Z 1 30) (_J 30 (_V 19 0x4750478086d10b807c02ad3830382f3028032322211d171113100e110b1d093e064102061c0100) (_J 30 (_Z 17 30) (_J 30 (_V 7 0x51e011f042c0223012101180204) (_J 30 (_Z 26 30) (_J 30 (_V 4 0x11e022c012f0104) (_J 30 (_Z 35 30) (_J 30 (_V 10 0x11e042e102d0230022f01170113010b01090206) (_J 30 (_V 8 0x11e011f022c04310123010a01040126) (_J 30 (_Z 47 30) (_J 30 (_V 4 0x11e022c01230104) (_J 30 (_Z 31 30) (_J 30 (_V 7 0x11e102d0230012f011701090206) (_J 30 (_Z 18 30) (_J 30 (_V 3 0x11e082d0106) (_J 30 (_V 6 0x11e011f102d012f01170206) (_J 30 (_V 3 0x11e02300109) (_J 16 (_V 19 0x51d1e1e0a1b01540ab811c02ad522c452ff028aa101c1905175513500e550b05098e0629040f010500) (_V 6 0x11f102d012f013201170206)))))))))))))))))))) (_V 19 0x2874506c1b002ad602c02a80ac408bc07802a8271955180a17aa13a00eaa0b0a09d80630041e013c1c0a00)) (_V 18 0x11d021b442e7a2c4a303028262322210d19241611131012100e110b24083d04061c0100))) (_J 31 (_Z 18 31) (_J 31 (_V 3 0x11f082d0106) (_J 31 (_V 19 0x874a47c106e20b80b402ad7a29602804273722111829172213200e220b5a063d032d010c1c0200) (_J 31 (_C 8 0 (_V 3 0x11f022f0109) (_C 6 6 (_V 8 0x51f051406290c300119051606120303) (_C 5 11 (_V 17 0x21d041f041b882e2d311030042f60280623111804162213200e220b2d010c1c0200) (_C 8 1 (_C 16 3 (_J 30 (_V 18 0x4750478086d10b807c02ad383238303028032322211d171113100e110b1d093e06061c0100) (_J 30 (_Z 1 30) (_J 30 (_V 19 0x4750478086d10b807c02ad383238303028032322211d171113100e110b1d093e064102061c0100) (_J 30 (_Z 17 30) (_J 30 (_V 7 0x51e042c01310223012101180204) (_J 30 (_Z 26 30) (_J 30 (_V 4 0x11e022c01300104) (_J 30 (_Z 35 30) (_J 30 (_V 10 0x11e042e102d0232023001170113010b01090206) (_J 30 (_V 8 0x11e022c043301310123010a01040126) (_J 30 (_Z 48 30) (_J 30 (_V 4 0x11e022c01230104) (_J 30 (_Z 49 30) (_J 30 (_V 7 0x11e102d02320130011701090206) (_J 30 (_Z 18 30) (_J 30 (_V 3 0x11e082d0106) (_J 30 (_V 6 0x11e102d0131013001170206) (_J 30 (_V 3 0x11e02320109) (_J 16 (_V 18 0x51d1e1e0a1b01540ab811002ad562c3e300a2ff028aa101d195513500e550b88062b040a010500) (_Z 52 31)))))))))))))))))))) (_V 18 0x2874506c19802ad802c02a80acc50bc07802a80c2329195518aa13a00eaa0bcc06400414013c1c0a00)) (_V 18 0x11d021b442e7a2c4a323028262322210d19241611131012100e110b24083d04061c0100))))) (_C 7 6 (_V 19 0x11f5a14021b02400ab810402ad3e297f2f302822211f1901179013100e900b010982061f03061c0100) (_C 1 0 (_C 5 11 (_V 16 0x11f021b202d14290c312230112f302802270722100e04060a031f01061c0100) (_J 30 (_V 17 0x1d878147c4850286c09402ad1629aa30552ff0280b190517500e05094a060b031e1c0500) (_J 30 (_Z 1 30) (_J 30 (_V 18 0x1d878147c4850286c09402ad1629aa30552ff0280b190517500e05094a060b0376021e1c0500) (_J 30 (_Z 17 30) (_J 30 (_Z 48 30) (_J 30 (_Z 26 30) (_J 30 (_V 8 0x71e0514202d082c0531011904060404) (_J 30 (_Z 35 30) (_J 30 (_Z 47 30) (_J 30 (_V 17 0x111e011f021bb02d0a2c09312230302804190117100e0109160605040b01061c0100) (_J 30 (_V 8 0x71e0514202d06290531011904060303) (_J 30 (_V 4 0x11e022c01230104) (_J 30 (_Z 49 30) (_J 30 (_V 17 0x19078147c286c13402ad8a2caa30552ff02816231f190517500e05099a0645041e1c0500) (_J 30 (_Z 18 30) (_J 30 (_V 3 0x11e082d0106) (_J 30 (_V 9 0x71e0514902d06290c310119071712060303) (_J 30 (_V 16 0x19078147c286c05482acaa30552ff0287a231f195f162e12500e0509a9041e1c0500) (_V 17 0x61e011f021bb02d0a2c09312230112f302804190117100e0109160605040b010100)))))))))))))))))))) (_V 18 0x11f021b442e202d3e2c52303028022722231d181113100e110b04061f040201061c0100)))))))))))))))))))))) (_V 10 0x302d122c07230521051a01190516060509040525)) (_C 16 2 (_V 19 0x31d061b5c2d1a2c602a902806271f240422161a06161f11300c0b0a0d030b260625121c0300) (_J 21 (_C 9 0 (_V 3 0x115102e0107) (_C 6 10 (_V 7 0x215032f0121051a011801160125) (_C 3 16 (_V 14 0x2874506d10c120bc07802ae1427552410230719a00e551114013c1c0a00) (_C 5 22 (_V 15 0x21d041b1b312030602e0427112406231416200e111114250b010c1c0200) (_C 16 5 (_V 18 0x21d041b40320d31602e0427192406230d212d1a0416200e1911100a102604250c1c0200) (_C 20 2 (_V 3 0x2330132010d) (_C 16 6 (_V 18 0x41d081b58348033c02e082725240c23401a0d1808162511400c060a06260825181c0400) (_C 6 13 (_V 16 0x11d021b25354434302e022703235a1a1f1802161113100e110b0225061c0100) (_C 5 27 (_V 17 0x21d041b2d3610358834602e04270623111804162213200e220b04252d010c1c0200) (_C 19 2 (_V 19 0xb1d2714161b06900addd8d970d008402ae52242e2124190b171713b00e5211170b0b09d206421c0b00) (_C 5 30 (_V 16 0x874106c6ce004002b7602e0427112406231416200e1111200514250b010c1c0200) (_C 16 7 (_V 18 0x21d041b40390d38602e0427192406230d212d1a0416200e1911100a102604250c1c0200) (_C 20 3 (_V 3 0x23a0139010d) (_C 5 32 (_C 17 7 (_V 18 0x11d021b4a3c203a3439302e022728235a1a1f1802161113100c110b25040225061c0100) (_V 20 0x21d041b0c3c0e3b403a602e04270d24141a0918041608130d11200c080b060304250e010c1c0200)) (_C 7 16 (_C 0 0 (_V 6 0x33d023c013b0124041a0111) (_C 17 7 (_V 7 0x43e013b02230121051a01180204) (_C 19 3 (_V 21 0x28755850506c10002bfa43ec43d01400ae807802ae4124502111190a1728134111a00c280b0a09800652033c1c0a00) (_V 20 0x11d021bd83f2f3c203a02271e2403233b21911a0e1604131e11100c040b03071b050e25061c0100)))) (_C 16 8 (_V 19 0x21d041b603d103c053b403a602e04271124062304161111200c100a102604250b010c1c0200) (_C 19 3 (_V 19 0x2074406c11002be01680af406002ae1724142216192d1808175a13800e17115a0b080988061801301c0800) (_C 9 1 (_V 4 0x103f083e01070105) (_C 17 12 (_V 16 0x21d041b0c40603f042711240c232c1a0b180416200e1111060404250c1c0200) (_C 6 26 (_V 16 0x21d041b0c410c40603f042711242c1a0b180416200e1111060304250c1c0200) (_C 3 40 (_V 14 0x2874506d1109210407802bf1427552410230719a00e551114013c1c0a00) (_C 19 5 (_V 3 0x84301420106) (_C 9 2 (_V 4 0x1044084301070105) (_C 17 20 (_V 16 0x21d041b0c456044042711240c232c1a0b180416200e1111060404250c1c0200) (_V 16 0x41d081b0c45082722241c1a031907180816400e22110c0706030825181c0400))))))))))))))))))))))))) (_J 21 (_V 4 0x115022c01220103) (_J 16 (_C 6 10 (_V 16 0x11d1f15021b442d062e302802270323221002161113100e110b0225061c0100) (_C 19 1 (_V 16 0x21d0515041b602f112e6028112406230217200e111102090c0606010c1c0200) (_C 17 6 (_V 10 0x1150430102f02230121011a0116020502040125) (_V 16 0x21d0815041b16300427112405220116200e111106070b03012503010c1c0200)))) (_C 3 9 (_V 18 0x11d021b442d702c3e2f3028352222211c2e1d171113100e110b010938034101061c0100) (_C 19 1 (_V 3 0x830012f0106) (_C 17 6 (_V 10 0x1150431103002230121011a0110011602050204) (_V 17 0x41d1515081b183150300827222407100716400e22110c070a050c030101181c0400))))))))))) (_V 15 0x41d0514081b1b0fc028082707240a220d160a12400e07110d25181c0400))))) 39 ⟨⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,row10.1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row12.2⟩⟩⟩,⟨⟨⟨row13.1,row13.2⟩,⟨row14.1,row14.2⟩⟩,⟨⟨row15,row16.2⟩,⟨row17,⟨row18,row19⟩⟩⟩⟩⟩,⟨⟨⟨⟨row2,row20⟩,⟨row21.2,row23⟩⟩,⟨⟨row24,row25.1⟩,⟨row25.2,⟨row26,row27⟩⟩⟩⟩,⟨⟨⟨row3,row30⟩,⟨row31,row32⟩⟩,⟨⟨row33,row34⟩,⟨row35,⟨row4,row5⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨row6,row7⟩,⟨row8,row9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
 exact _go 16 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L (0:ℤ)) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq186_50) (_B 2 (_L (_p _v0)) (_L _cq186_8))) (_B 4 (_L _cq186_5) (_B 5 (_L _cq186_6) (_L _cq186_16)))) (_B 9 (_B 7 (_L _cq186_17) (_B 8 (_L _cq186_3) (_L _cq186_0))) (_B 10 (_L _cq186_11) (_B 11 (_L _cq186_12) (_L _cq186_39))))) (_B 18 (_B 15 (_B 13 (_L _cq186_18) (_B 14 (_L _cq186_9) (_L (_p _v4)))) (_B 16 (_L _cq186_4) (_B 17 (_L _cq186_13) (_L _cq186_10)))) (_B 21 (_B 19 (_L _cq186_26) (_B 20 (_L _cq186_27) (_L _cq186_28))) (_B 23 (_B 22 (_L _cq186_29) (_L (_p _v11))) (_B 24 (_L _cq186_21) (_L (_p _v1))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p _v13)) (_B 27 (_L (_p _v15)) (_L _cq186_52))) (_B 29 (_L _cq186_7) (_B 30 (_L (_p _v2)) (_L _cq186_2)))) (_B 34 (_B 32 (_L _cq186_1) (_B 33 (_L (_p _v10)) (_L (_p _v18)))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22201080120) (_C 9 (-1) (_V 3 0x1023010f0107) (_C 17 2 (_C 16 2 (_V 13 0x8250a24011f051e031c07180312060f010e0209050402210320) (_V 16 0x916011a021924252a2430230a22171e011c431811140910090a150401020100)) (_J 13 (_C 5 8 (_V 6 0x10d02250112020f01200101) (_C 16 1 (_V 9 0x20d08260125011f011c0518010e02090221) (_C 5 9 (_V 18 0x1216021a041933274026082460231422011f14121010280f100a0403142001021e010200) (_C 7 4 (_C 8 0 (_C 19 1 (_V 15 0x3110229042808260624102a011f041801130210010e020a010802060303) (_V 10 0x10d0428102a021f051c0d180112020e02050120)) (_V 14 0x916011a021102190a29072808243023081f051c2318070e04030100)) (_C 3 8 (_C 20 1 (_J 23 (_C 16 2 (_C 17 3 (_V 8 0x1280127022c042b0109010401210117) (_V 18 0x916011a02190a290426142c3023041f081d0e1805130110030e010a05080a0305010100)) (_C 7 6 (_V 10 0x51104290224052c142b01150510050a01030217) (_J 27 (_V 3 0x11b01110117) (_J 27 (_Z 1 27) (_J 27 (_V 4 0x11b011101020117) (_J 27 (_Z 14 27) (_J 27 (_V 17 0x1216021a441b04191429302b6023031f0f140a130c10010e0c0a0a080a0104170200) (_J 27 (_Z 24 27) (_J 27 (_Z 29 27) (_J 27 (_Z 23 27) (_J 27 (_Z 44 27) (_J 27 (_V 18 0x2416041a391b08191229a82ac023162202140913540c15090908152104023e0108170400) (_J 27 (_V 4 0x11b0224011d0103) (_J 27 (_V 15 0x1216021a0e1b04191829102c6023011f01150a130a080102190102170200) (_J 27 (_V 16 0x1216021a211b04193024482b60231422141d01141210120a180302021f010200) (_J 27 (_V 18 0x1216021a0b1b04191429222c802a602301140a13400c10090a08102102021f0104170200) (_J 27 (_Z 15 27) (_J 27 (_Z 41 27) (_J 27 (_V 18 0x1216021a211b041942297224482b60231422351d011421131210120a390302021f010200) (_J 27 (_V 18 0x2416041a0b1b08191229392ca82ac02302140913540c15091408152104023e0108170400) (_V 19 0x1216021b041914291624172c282a6023071d01140a13140c05090a080b03052102021f010200))))))))))))))))))))) (_J 23 (_C 16 2 (_V 8 0x22901280227042b0113010901210117) (_V 18 0x1216021a041942297224482b60231422351d011421131210120a390302021f0121170200)) (_J 23 (_C 8 1 (_V 16 0x916011a091102190e2907281624042b3023011f0218071307080b0317170100) (_V 13 0x916011a0219042903280a2b3023031f0a180115020e03170100)) (_J 23 (_V 15 0x1216021a0419042960231022091f041e05140213070e0208020134170200) (_C 16 2 (_V 15 0x31a06190a241c2b90231e22111f011e3e180e0e0709050307211b170300) (_V 18 0xa1a1419c0299c2401680aac07802a3681d1715051432135a105a0a32084e030a0228015a170a00)))))) (_V 18 0x3616061a02110c19542901b00aa804802a33422181d1315031404133610d80b360a040806020600)) (_C 19 1 (_V 3 0x129082a0106) (_C 9 0 (_V 4 0x102b082a01070105) (_C 6 15 (_V 12 0x1216021a0419062c602b1422091f041e3c180714070e0200) (_C 17 7 (_V 4 0x22d012c011e0104) (_C 16 8 (_V 15 0x1b16031a06191c2e0a2d902b1e22111f011e3e180e0e0709050307210300) (_C 17 8 (_V 16 0x916011a011102192a2f242e302b0a22181e421811140910090a150401020100) (_C 19 3 (_V 19 0x168582868506418002b09c2f01680ab807802ab681d1715051432135a105a0a3208c0064e030a0228010a00) (_C 9 1 (_V 4 0x1031083001070105) (_V 13 0x1216021a041920311422091f021e281801150214070e04070200)))))))))))))) (_V 15 0x2416041a021108190f0dc0232822031f051d40180112020f012001020400))))) 34 ⟨⟨⟨⟨⟨bad,⟨row0,row1⟩⟩,⟨row10.1,⟨row10.2,row11.1⟩⟩⟩,⟨⟨row11.2,⟨row12.2,row13.2⟩⟩,⟨row14.1,⟨row14.2,row16.1⟩⟩⟩⟩,⟨⟨⟨row16.2,⟨row18,row2⟩⟩,⟨row20,⟨row21.2,row23⟩⟩⟩,⟨⟨row25.1,⟨row25.2,row26⟩⟩,⟨⟨row27,row28⟩,⟨row29,row3⟩⟩⟩⟩⟩,⟨⟨⟨⟨row30,⟨row32,row34⟩⟩,⟨row4,⟨row5,row6⟩⟩⟩,⟨⟨row7,⟨row8,row9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);by_contra! bad73
 have bad : 0<= -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
 exact _go 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L v)) (_B 3 (_L e) (_B 4 (_L g) (_L b)))) (_B 7 (_B 6 (_L w) (_L r)) (_B 8 (_L k) (_B 9 (_L (a/2)) (_L (g/16)))))) (_B 15 (_B 12 (_B 11 (_L a) (_L y)) (_B 13 (_L D) (_B 14 (_L M) (_L Fm)))) (_B 18 (_B 16 (_L U) (_B 17 (_L u) (_L ((r-e)/2)))) (_B 19 (_L z) (_B 20 (_L (g/8)) (_L (u/2))))))) (_B 32 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq186_51) (_L (_p _v0))) (_B 3 (_L _cq186_8) (_L _cq186_5))) (_B 6 (_B 5 (_L _cq186_6) (_L _cq186_16)) (_B 7 (_L _cq186_17) (_L _cq186_31)))) (_B 12 (_B 10 (_B 9 (_L _cq186_0) (_L _cq186_11)) (_B 11 (_L _cq186_12) (_L _cq186_22))) (_B 14 (_B 13 (_L _cq186_39) (_L _cq186_18)) (_B 15 (_L _cq186_14) (_L _cq186_9))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq186_20) (_L (_p _v4))) (_B 19 (_L _cq186_4) (_L _cq186_13))) (_B 22 (_B 21 (_L _cq186_40) (_L _cq186_10)) (_B 23 (_L _cq186_19) (_L _cq186_26)))) (_B 28 (_B 26 (_B 25 (_L _cq186_27) (_L _cq186_28)) (_B 27 (_L _cq186_29) (_L (_p _v11)))) (_B 30 (_B 29 (_L _cq186_21) (_L (_p _v1))) (_B 31 (_L (_p _v13)) (_L (_p _v14))))))) (_B 48 (_B 40 (_B 36 (_B 34 (_B 33 (_L (_p _v15)) (_L _cq186_56)) (_B 35 (_L _cq186_52) (_L _cq186_53))) (_B 38 (_B 37 (_L _cq186_34) (_L _cq186_54)) (_B 39 (_L _cq186_55) (_L _cq186_7)))) (_B 44 (_B 42 (_B 41 (_L (_p _v2)) (_L _cq186_2)) (_B 43 (_L _cq186_1) (_L (_p _v10)))) (_B 46 (_B 45 (_L (_p _v18)) (_L _0)) (_B 47 (_L _0) (_L _0))))) (_B 56 (_B 52 (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))) (_B 54 (_B 53 (_L _0) (_L _0)) (_B 55 (_L _0) (_L _0)))) (_B 60 (_B 58 (_B 57 (_L _0) (_L _0)) (_B 59 (_L _0) (_L _0))) (_B 62 (_B 61 (_L _0) (_L _0)) (_B 63 (_L _0) (_L _0))))))) (_C 8 (-1) (_V 3 0x22d0108012b) (_C 17 2 (_C 16 2 (_V 13 0x82f0a2e012a05290327071d03170612011102090504022c032b) (_V 20 0x26c6c888178919c781af02af083a0ab830b411442a909a40a740ca0299441701af0a4e7c48047028e01af0a281074284442b67021c1f0100)) (_J 15 (_C 5 8 (_V 6 0x10f022f01170212012b0101) (_C 20 0 (_V 10 0x20f1030012f012a0127051d0111080d0209022c) (_C 7 4 (_V 21 0x9b1b22205e24e815671e01990ac409c02b002380ab805f42aa02f80a741861384c2c4804582911c0c011c0a2d3828182004702831c1f0100) (_C 5 9 (_V 21 0x26c6c888178919c78068c2b202380ac1a0b830b6d0a8b09f6c5d1c4c07342924d11011c0a2d1c28d00f6cac067c2811c1f0100) (_C 16 2 (_C 17 3 (_J 38 (_J 28 (_V 8 0x23404330132013101090104012c011c) (_J 28 (_J 37 (_V 8 0x22504330232013101180109012c011c) (_V 13 0x6250a340833012a0529041d0317011102090504022c032b0326)) (_J 28 (_Z 38 28) (_J 28 (_V 11 0x43408330332012a0229011102090204022c041c0326) (_V 20 0x22205e24671e036c0acc78cb14c408e02b0682e0c2dbf2a17125811011c0a2e5024d00e50b005482811c1f9b1c0100))))) (_V 20 0x9b1b22205e24671e04540acc06ec2b102380ac184a8d0a405e02a706180b12011c0a2f3824182338b01808707c0f782a60100)) (_V 21 0x74429b6620011a0a9004d429e03760ad018402b306a80ac00b782aa011f0aa00a1029d1218211201a90a440d5028baf09120801bb0a0ebcb0084c281541f0300)) (_C 7 5 (_V 11 0x11503340433022e012a0227061d01130111010a0103) (_J 37 (_C 7 6 (_C 8 1 (_V 12 0x6250515183302360635062e011a01180613060a01080303) (_J 35 (_V 19 0x9b1b22205e2406ad0a941018295671e672322100acc06f02b606d50ad40bf02a7021d0a6b605c2210293011c0a38221028ad8071c1f0100) (_J 35 (_V 4 0x1230127011d0102) (_J 35 (_Z 52 35) (_J 35 (_Z 53 35) (_J 35 (_V 9 0x5150c230a36062e011a0517061205070303) (_J 35 (_V 10 0x42502150123143305350327031d011a0513050a) (_J 35 (_V 9 0x223043302360135011701130212010a0107) (_J 35 (_V 10 0x42502150123103304350327031d011a0413040a) (_J 35 (_Z 18 35) (_J 35 (_Z 35 37) (_J 35 (_V 3 0x12302360107) (_J 35 (_V 11 0x62504150123243309350627061d021a01170913090a) (_V 19 0x3a20a6f308008d02a425a40a945a20295026a0a8ef7902b3099a0ad8957c2b511e80a9c2f8029a04a90a5cbde429306a80a38bde428a04a90a1c09a8282a81f0600)))))))))))))) (_C 5 10 (_V 19 0x26c6c888178919c781af02b302250ad807c82ae0c2dc528bf1901af0a4c5c48047028e01af0a2be40d9c0809a42811c1f0100) (_J 38 (_C 16 3 (_J 34 (_Z 38 34) (_J 34 (_Z 1 34) (_J 34 (_V 3 0x12201020126) (_J 34 (_Z 17 34) (_J 34 (_J 16 (_Z 16 34) (_V 7 0x425042203360238011902180126)) (_J 34 (_Z 29 34) (_J 34 (_Z 40 34) (_J 34 (_J 28 (_Z 28 34) (_J 28 (_V 7 0x22501220136022e01180103011c) (_J 28 (_Z 38 28) (_J 28 (_J 16 (_Z 28 16) (_V 7 0x4250336023801190218041c0126)) (_C 8 0 (_V 8 0x225012202380136022e011801080103) (_C 5 11 (_V 19 0x8881789314899c781af02b302250ae430e007c82aebf1901af0a4c5c48047028e01af0a2be40d9c0809a42811c1f9b1c0100) (_J 33 (_Z 38 33) (_J 33 (_Z 1 33) (_J 33 (_V 3 0x12101020126) (_J 33 (_Z 17 33) (_J 33 (_J 16 (_Z 16 33) (_V 7 0x42104250339023a011902180126)) (_J 33 (_Z 29 33) (_J 33 (_Z 34 33) (_J 33 (_Z 41 33) (_J 33 (_Z 53 33) (_J 33 (_J 16 (_V 17 0x4420bc2402a80a8406182a56622ce1e5b2a048c0a419c68306008e028e0c08730203970a04e07c04d829c0200) (_V 3 0x238013a0107)) (_J 33 (_V 4 0x1210122022e0103) (_J 33 (_J 16 (_V 19 0x2a88007582a4f9210b410a9412e02a202030a7886b02b30eec0a400b7829a1e18086b0a4c163028e086b0a287820080c28201720a06307c0c1c29c0500) (_V 5 0x12102250139013a0118)) (_J 33 (_Z 57 33) (_J 33 (_J 16 (_V 19 0x882001780a93e48427202a5042a0a88067029e1af00acc2fc0290027d0a6860601af029304700a381af028a1808019c0a08bc05c07c09b029c0400) (_V 7 0x9210c250222043a011a04180526)) (_J 33 (_Z 18 33) (_J 33 (_Z 37 33) (_J 33 (_V 7 0x121022501220139022e01180103) (_J 33 (_J 16 (_V 19 0x6620011a0a914c8419742a502f60a8804d429e14340acc23d029001c90a69045c143429303540a38143428a120801350a0a2c05507c074429c0300) (_Z 58 33)) (_J 16 (_V 19 0x88817890708405e42a58e22671e02d80acfe4d40bf0290611a0618b613011c0a3ad82818219c08050c2819b1c0100) (_V 3 0x238013a0107)))))))))))))))))))))))))) (_J 34 (_Z 53 34) (_J 34 (_J 16 (_V 19 0x26c6c888178917494061c2a2671e01980add1ca807802901a1a0618011c0a399824182198b0800808602811c1f0100) (_V 8 0x225012204370236013801180109012c)) (_J 34 (_V 4 0x122022e01280103) (_J 34 (_C 8 0 (_V 6 0x22501220238013601180108) (_C 17 3 (_J 28 (_V 4 0x12202390104011c) (_J 28 (_V 3 0x2380107011c) (_J 28 (_Z 38 28) (_J 28 (_V 7 0x4390136022901190204041c0126) (_J 33 (_Z 38 33) (_J 33 (_Z 1 33) (_J 33 (_V 3 0x12101020126) (_J 33 (_Z 17 33) (_J 33 (_V 19 0x8881789026902a1671e06bc0acc1ec82b90c384436040d0aa40ca029901af0a4c5c48047028e01af0a280f6428467021c1f9b1c0100) (_J 33 (_Z 29 33) (_J 33 (_V 4 0x121012202390104) (_J 33 (_Z 41 33) (_J 33 (_Z 53 33) (_J 33 (_V 19 0x8881789008942a1671e02580ae430e007602b701600aa6fc645c48047028e7609012c0a11d8b19c0809a42811c1f9b1c0100) (_J 33 (_Z 34 33) (_J 33 (_V 4 0x121023901290104) (_J 33 (_V 18 0x22205e2402250a87e4899c781af02b30c383429bf1901af0a4c5c48047028e01af0a299c0809a42811c1f9b1c0100) (_J 33 (_V 7 0x521042508390229011a04040526) (_J 33 (_Z 18 33) (_J 33 (_Z 37 33) (_J 33 (_V 19 0x8881789008942a104330a940c782a2671e06bc0acc30e0d0a6fc64089429801af0a4c047028e01af0a299c0809a42811c1f9b1c0100) (_J 33 (_V 8 0x52112390729011a0517061209040526) (_J 16 (_V 17 0xaa2001d60a92308411842a57a2202030a780b302b93c38086b0ad43bb029001350a68163028e01660a10080c28209bf0a040c1c29c0500) (_V 3 0x238013a0107)))))))))))))))))))))))) (_J 22 (_Z 37 22) (_J 22 (_V 4 0x116023901280103) (_J 16 (_V 19 0x9b1b22205e2401bb0a599c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab011c1f0100) (_V 3 0x238013a0107)))))) (_J 34 (_Z 54 34) (_J 34 (_J 28 (_C 17 3 (_V 8 0x12202380437013501090104012c011c) (_J 22 (_Z 37 22) (_J 22 (_V 4 0x116023801280103) (_J 20 (_V 19 0x9b1b22205e2401bb0a599c780ed02b3612a061801780a53b44c2c48047028eed0a06080602ab011c1f341c0100) (_Z 28 20))))) (_J 28 (_V 7 0xc2509220215011a0418041c0326) (_J 28 (_Z 38 28) (_J 28 (_J 16 (_Z 28 16) (_V 7 0x4250322023801190218041c0126)) (_J 33 (_Z 38 33) (_J 33 (_Z 1 33) (_J 33 (_V 3 0x12101020126) (_J 33 (_Z 17 33) (_J 33 (_J 16 (_Z 16 33) (_V 7 0x421042503220238011902180126)) (_J 33 (_Z 29 33) (_J 33 (_J 20 (_J 22 (_Z 37 22) (_J 22 (_V 19 0x888178918458d0859c7812f02b702de0ad418600bf02940b12011c0a3804bc2890608012f0ab19c080ca02811c1f9b1c0100) (_V 19 0x22205e2401bb0a58d0859c780ed02b3612a061801780a53b44c2c48047028eed0a06080602ab011c1f9b1c0100))) (_Z 20 33)) (_J 33 (_Z 41 33) (_J 33 (_Z 53 33) (_J 33 (_J 16 (_V 19 0x88817890061c2a15d25671e01980add1ca807802901a1a0618011c0a399824182198b0800808602811c1f9b1c0100) (_V 8 0x121022502220437013801180109012c)) (_J 33 (_V 6 0x1210122043701350109012c) (_J 33 (_J 22 (_Z 37 22) (_J 22 (_Z 33 22) (_J 16 (_V 19 0x22205e2401bb0a599c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab011c1f9b1c0100) (_V 5 0x1210225012201380118)))) (_J 33 (_Z 34 33) (_J 33 (_J 22 (_Z 37 22) (_J 22 (_V 6 0x416052104250215011a0326) (_J 16 (_V 19 0x22205e2401bb0a599c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab011c1f9b1c0100) (_V 6 0x11602210225013801180126)))) (_J 33 (_Z 18 33) (_J 33 (_Z 37 33) (_J 33 (_V 8 0x121022502220437013501180109012c) (_J 33 (_J 22 (_Z 37 22) (_J 22 (_V 7 0x91605210215011a051706120326) (_J 16 (_V 19 0x22205e2401bb0a599c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab011c1f9b1c0100) (_Z 56 33)))) (_J 16 (_J 22 (_Z 37 22) (_J 22 (_V 19 0x888178911c58708574959c780ad02b7025c0ad40bf02901a1a0618011c0a3ab4241822b4b19c080a982819b1c0100) (_V 19 0x22205e2401bb0a5870859c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab019b1c0100))) (_V 7 0xc25092202150438011a04180326)))))))))))))))))))))))) (_J 34 (_Z 18 34) (_J 34 (_Z 34 37) (_J 34 (_V 7 0x22501220136022e012801180103) (_J 34 (_C 8 0 (_V 3 0x12202380108) (_C 6 6 (_V 8 0x122023904370135011702120109012c) (_C 17 3 (_J 28 (_V 4 0x23a01390104011c) (_J 28 (_Z 28 34) (_J 28 (_Z 38 28) (_J 28 (_V 7 0x43a0136022901190204041c0126) (_J 33 (_Z 38 33) (_J 33 (_Z 1 33) (_J 33 (_V 3 0x12101020126) (_J 33 (_Z 17 33) (_J 33 (_V 19 0x8881789026902a1671e06bc0acc1ec82ba0c384436040d0aa40ca029901af0a4c5c48047028e01af0a280f6428467021c1f9b1c0100) (_J 33 (_Z 29 33) (_J 33 (_V 4 0x121023a01390104) (_J 33 (_Z 41 33) (_J 33 (_Z 53 33) (_J 33 (_V 19 0x8881789008942a1671e02580ae830e007602b701600aa6fc645c48047028e7609012c0a11d8b19c0809a42811c1f9b1c0100) (_J 33 (_Z 57 33) (_J 33 (_V 4 0x121023a01290104) (_J 33 (_V 18 0x22205e2402250a859c781af02b3f9390c383429bf1901af0a4c5c48047028e01af0a299c0809a42811c1f9b1c0100) (_J 33 (_V 7 0x5210425083a0229011a04040526) (_J 33 (_Z 18 33) (_J 33 (_Z 37 33) (_J 33 (_V 19 0x8881789008942a104330a959c781af02b3031e0ae430e0d0a6fc64089429801af0a4c047028e01af0a299c0809a42811c1f9b1c0100) (_J 33 (_V 8 0x521123a0729011a0517061209040526) (_J 16 (_V 17 0xaa2001d60a92308411842a502030a780b302ba7a393c38086b0ad43bb029001350a68163028e01660a10080c28209bf0a040c1c29c0500) (_Z 59 34)))))))))))))))))))))))) (_J 22 (_Z 37 22) (_J 22 (_V 4 0x116023a01280103) (_J 16 (_V 19 0x9b1b22205e2401bb0a599c780ed02b3612a342901780a401863b44c2c48047028eed0a06080602ab011c1f0100) (_Z 59 34))))))) (_J 20 (_C 5 11 (_V 17 0x9b1b5e242222671e01350ae006bc2b501900ab830b650a00bf02941712011c0a3b200d9c080ca02811c1f0100) (_C 17 3 (_J 28 (_V 8 0x23901380437013501090104012c011c) (_J 28 (_V 7 0xc2502150938011a0418041c0326) (_J 28 (_Z 38 28) (_J 28 (_Z 28 20) (_V 18 0x1789004a42a52222671ecc39523801af0ad5346818600bf0294011c0a38182198119c08069c2811c1f9b1c0100))))) (_J 22 (_Z 37 22) (_J 22 (_V 4 0x116023901280103) (_V 19 0x9b1b5e2401bb0a5888899c780ed02b3612a3429061801780a53b44c2c48047028eed0a06080602ab011c1f0100))))) (_C 8 0 (_V 8 0x22502380136022e0118011401080103) (_J 28 (_Z 28 20) (_J 28 (_V 3 0x2380107011c) (_J 28 (_Z 38 28) (_J 28 (_J 16 (_Z 28 16) (_V 3 0x23801390107)) (_J 16 (_V 19 0x1789005e42a52222671e02d80acfe4d40bf0290611a06188e14b613011c0a3ad82818219c08050c2811c1f9b1c0100) (_V 3 0x23801390107)))))))))))))))))))))))))) (_V 19 0x1360a6d1082f09010f82a5ce1e0d780adc07082a804ac0a9c045429a53190c18035e0a4c08e028e035e0a28302338081500281381f0200)) (_V 17 0x1360a6d1082f09006182a56615ce1e02a80ad56ca812302a7671a0c1802380a383021cc08e07c22242a60200)))) (_C 9 0 (_V 3 0x12401251035) (_C 7 12 (_V 17 0x26c0a6e2080067029e01760ad85e002b5302d04190aa8a0a416a029d541a4d1901360a5c11c028e027d0a4404d82ab701f0400) (_C 3 19 (_V 16 0xc1c29baa2002030a780cec2b703050ad875802b53c2d02b30aa860a5d8680420299058c0a3ac04419702818c1f0500) (_C 19 2 (_V 3 0x83801370106) (_C 17 7 (_V 10 0x639103803290127051d0119011702050304012b) (_C 16 7 (_V 20 0x3070a6ea88007582a402030a7824b02ba1d680ae0f0b4156c2aa01040aa41a0029d019d0a5c163028e03580a44092c28903ad0a14092c2ac019d0aac06e82818c1f0500) (_C 20 3 (_V 3 0x23b013a010d) (_C 5 32 (_V 21 0x4d829b4420bc24ce1eb53c04700aef40e405c02b8182d01680aa80c5029ddb198e139a1102380a2e3828b815a00c082c281381f0200) (_C 6 16 (_V 7 0x115033d013c0239041d01190103) (_C 12 (-1) (_C 9 1 (_V 20 0x136029b01100a802a402a403380a79e8002bf10f80af8cec02bb03810aa809702a801fe0a6809dc299301806760a4d2444676028b06760a28c0201620281e01f0800) (_V 17 0xe8829bcc2001760a9009a829e0be00afd20b414342aa04280a767069dc64054829706a80a380a8c29101520aac0ac0281a81f0600)) (_V 17 0x1360a6d1082f093387808e02be5f3d182d01af0aab9074d0682065445f844544ac0414281381f0200)))))))))))))))))) (_V 17 0x26c0a6e208005e02a4019c0a78092c28f302d01130aa805ec2a801880a77545c081829204700a3b54ae24080538281701f0400)))) 45 ⟨⟨⟨⟨⟨⟨bad,row0⟩,⟨row1,row10.1⟩⟩,⟨⟨row10.2,row11.1⟩,⟨row11.2,row13.1⟩⟩⟩,⟨⟨⟨row13.2,row14.1⟩,⟨row14.2,row15⟩⟩,⟨⟨row16.1,row16.2⟩,⟨row17,row18⟩⟩⟩⟩,⟨⟨⟨⟨row19,row2⟩,⟨row20,row21.2⟩⟩,⟨⟨row22,row23⟩,⟨row24,row25.1⟩⟩⟩,⟨⟨⟨row25.2,row26⟩,⟨row27,row28⟩⟩,⟨⟨row29,row3⟩,⟨row30,row31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨row32,row33⟩,⟨row34,row35⟩⟩,⟨⟨row36,row37⟩,⟨row39,row4⟩⟩⟩,⟨⟨⟨row5,row6⟩,⟨row7,row8⟩⟩,⟨⟨row9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCHD {i b v k r e w g a z u n D:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) :
  0 <= 29*k+15*r-4*e-19*w-7*g+48*i-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16):=by
 exact (uAP0 atThree ii69 ww69 ft yn ex (M:=1) (Fm:=1) (U:=1) (by decide) ⟨by intros; exact le_rfl⟩ (by decide) (by decide) ⟨by intros; exact le_rfl⟩ ⟨by intros; exact le_rfl⟩).2.1
theorem uCHF {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 <= 10*k+3*r-1*e-8*w+26*i-10*b-10*v+1*(a-a%2)+3*(g-g%16)+10*y+8*M:=by
 exact (uAP0 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.1
theorem uCHG {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 <= 17*k+10*r-3*e-12*w-4*g+31*i-34*v+4*(4*D)+1*(a-a%2)+3*(g-g%16)+2*M+6*Fm+1*U:=by
 exact (uAP0 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.1
theorem uCHH {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 <= 9*k+4*r-2*e-8*w+17*i-1*b-2*v+5*(a-a%2)+3*(g-g%16)+9*y+2*M+1*U:=by
 exact (uAP0 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.2.1
theorem uCHI {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 <= 431*k+200*r-52*e-309*w-71*g+911*i-103*b-764*v+71*(4*D)+6*(a-a%2)+94*(g-g%16)+155*y+103*M+28*Fm+34*U:=by
 exact (uAP0 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.2.2
theorem uCHE {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 -> a=1) (ii69:0<g -> i<=e) (ww69:g=8 -> 8<=r -> w<=r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 <= y) (ex:0<g->e=1->0<a->i=0->v=0->1<=y) (mpos:0<=M) (spot:Once71 b k r w g a M) (fn:0<=Fm) (nu72:0<=U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 <= 29*k+15*r-4*e-19*w-7*g+48*i+2*b-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16):=by
 have h := uCHD atThree ii69 ww69 ft yn ex
 have hb : 0 <= b := ft.st.bn
 linarith only [h,hb]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq4cc_0:_F:=(_p (_s (_s _v2 _v3) (_m 2 _v12)))
private abbrev _cq4cc_1:_F:=(_p (_g (_s (_s _v2 _v3) (_m 2 _v12))))
private abbrev _cq4cc_2:_F:=(_p (_s _v5 (_m 8 _v10)))
private abbrev _cq4cc_3:_F:=(_p (_s (_a (_n 7) (_m 8 _v10)) _v5))
private abbrev _cq4cc_4:_F:=(_p (_s _v11 (_m 2 _v9)))
private abbrev _cq4cc_5:_F:=(_p (_s (_a (_n 1) (_m 2 _v9)) _v11))
private abbrev _cq4cc_6:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cq4cc_7:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v4) (_m 4 _v7)) (_m 3 _v6)) _v0))
private abbrev _cq4cc_8:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 3 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10)))))
private abbrev _cq4cc_9:_F:=(_p (_g (_s _v5 (_m 4 _v15))))
private abbrev _cq4cc_10:_F:=(_p (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4))
private abbrev _cq4cc_11:_F:=(_p (_g (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4)))
private abbrev _cq4cc_12:_F:=(_p (_s (_a _v8 _v14) (_m 2 _v16)))
private abbrev _cq4cc_13:_F:=(_p (_a (_s (_n 1) _v14) (_m 2 _v16)))
private abbrev _cq4cc_14:_F:=(_al (_p (_g _v7)) (_p (_s _v3 (_n 1))))
section ProofsThinSite69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
theorem uCcH (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator -> n.finalSource=0 -> 0<n.firstNumerator -> n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 -> n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
private theorem uDiW {i r w g e q t m f c j b a y:ℤ}
    (it:0 <= i) (iu:i<=1) (et:0<=e) (eu:e<=1)
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (h7:(m+1)/2>q-m -> q-m-i-a=2*(g-w))
    (h8:a+b=2*t+y) (h9:y=0\/y=1)
    (out:0<g -> e=0 -> 0<f -> y=0)
    (far:w=2*g+a-r) (hg:g=8) (hr:8<=r) : w<=r+4+i:=by
  by_contra! bad
  have hc:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  have aux:0<f -> e=0 -> y=0:=fun fp e0=>out (by omega) e0 fp
  clear out
  by_cases hd:q<=(m+1)/2+b+i
  ·rw [max_eq_left (by omega)] at h6
   omega
  rw [max_eq_right (by omega)] at h6
  omega
structure Thin69 (i v k r e w g a:ℤ):Prop where
  node:0<g -> i<=e
  width:g=8 -> 8<=r -> w<=r+4+i
private theorem uDiX {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (out:0<n.secondNumerator -> n.finalSource=0 -> 0<n.firstNumerator -> n.initialSource=0)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection ->
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Thin69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have ii:=st.ii
  have iu:kind.lowAllowance<=1:=by cases kind <;> decide
  change Thin69 _ _ _ r _ w _ _
  constructor
  ·intro hg
   by_cases o:kind.isNode=1
   ·rw [p.originY1 o,if_pos hg];exact iu
   have hz:kind.lowAllowance=0:=by clear * - o;cases kind <;> simp_all[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   rw[hz];exact st.en
  intro hg hr
  by_cases u:w<=r+kind.lowAllowance
  ·omega
  have h:=far (by exact lt_of_not_ge u)
  change w=2*n.secondNumerator+n.leading-r at h
  have ep:=p.polar_exact
  unfold TerminalPointNumbers.halfPole at ep
  have pol:(n.effectivePole+1)/2>n.wronskianOrder-n.effectivePole ->
      n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*(n.secondNumerator-w):=by
    unfold w;rw[sub_sub_cancel];exact ep
  exact uDiW ii iu st.en st.eu p.second_factor p.wronskian sr p.middle_lower shift fee
    pol p.first_factor p.first_source_simple out h hg hr
theorem uAXn (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame false j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Thin69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uDiX p (uCcH data x m h p) fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) -> _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsThinSite69
section ProofsTLocalF2Final70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70
section ProofsTZ5Plain67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67
section ProofsTLocalF2Short70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70
section ProofsTLocalF2Wide70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70
section ProofsTLocalF2Guard70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGo (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h14 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h18 : 0 <= D+1 := by omega
 have h19 : 0 <= g /\ 0 <= -(g) := by omega
 have h20 : 0 <= r+i-w := by omega
 have h21 : 0 <= w \/ 0 <= w+k := by omega
 have h22 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by omega
 have h24 : 0 <= 1*D+k-r+w \/ 0 <= 1*D-k+r-w := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L b) (_B 2 (_L k) (_L r))) (_B 4 (_L e) (_B 5 (_L w) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L (a/2)) (_L (g/8))) (_B 12 (_L a) (_L ((r-e)/2)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 1 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10)))))) (_B 2 (_L (_p _v6)) (_L (_p _v11)))) (_B 4 (_L _cq4cc_0) (_B 5 (_L _cq4cc_1) (_L _cq4cc_2)))) (_B 9 (_B 7 (_L _cq4cc_3) (_B 8 (_L _cq4cc_4) (_L _cq4cc_5))) (_B 10 (_L (_p (_a _v8 (_n 1)))) (_B 11 (_L (_p _v5)) (_L (_p (_g _v5))))))) (_B 18 (_B 15 (_B 13 (_L (_p _v0)) (_B 14 (_L (_p (_s (_a _v2 _v6) _v4))) (_L (_al (_p _v4) (_p (_a _v4 _v1)))))) (_B 16 (_L (_al (_p (_g _v7)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v4))))) (_B 17 (_L (_al (_p (_a (_s (_a (_m 1 _v8) _v1) _v2) _v4)) (_p (_s (_a (_s (_m 1 _v8) _v1) _v2) _v4)))) (_L _cq4cc_6)))) (_B 21 (_B 19 (_L (_p _v3)) (_B 20 (_L (_p _v2)) (_L (_p (_a _v1 _v6))))) (_B 23 (_B 22 (_L _cq4cc_7) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21601080102) (_C 10 (-1) (_V 3 0x817010a0106) (_J 14 (_J 16 (_J 15 (_V 11 0x8170216011501120410070f020e070d040b02010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0xa1828170a160d15181403111410170e080c140b05040500) (_V 13 0x1818201708160b1502141012030e070c100b10090c030d010400))) (_J 16 (_J 15 (_V 11 0x81702160115021301120410070f050d040b04010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0x61818170616081501110c100e0e050c0c0b03040d010300) (_V 13 0x12181817061608150c120111020e050c0c0b0c0909030d010300)))))) 22 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h13.1⟩⟩⟩,⟨⟨h13.2,⟨h14.1,h14.2⟩⟩,⟨h18,⟨h19.1,h19.2⟩⟩⟩⟩,⟨⟨⟨h2,⟨h20,h21⟩⟩,⟨h22,⟨h24,h4⟩⟩⟩,⟨⟨h5,⟨h7,h8⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= z := by omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h20 : 0 <= D+1 := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= r-g := by omega
 have h25 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 have h27 : 0 <= r+i-w \/ 0 <= w-2*g-a+r /\ 0 <= -w+2*g+a-r := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq4cc_8) (_L (_p _v6))) (_B 3 (_L (_p (_s _v6 _v0))) (_B 4 (_L (_p _v11)) (_L (_p _v13))))) (_B 7 (_B 6 (_L _cq4cc_0) (_L _cq4cc_1)) (_B 8 (_L (_p (_s _v5 (_m 4 _v15)))) (_B 9 (_L _cq4cc_9) (_L _cq4cc_2))))) (_B 15 (_B 12 (_B 11 (_L _cq4cc_3) (_L _cq4cc_4)) (_B 13 (_L _cq4cc_5) (_B 14 (_L _cq4cc_10) (_L _cq4cc_11)))) (_B 18 (_B 16 (_L _cq4cc_12) (_B 17 (_L (_p (_s _v14 (_m 2 _v16)))) (_L _cq4cc_13))) (_B 19 (_L (_p _v0)) (_B 20 (_L (_p (_a _v8 (_n 1)))) (_L (_p (_s _v5 (_n 4))))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p _v13)) (_L (_p (_g _v13)))) (_B 24 (_L _cq4cc_14) (_B 25 (_L (_p (_s _v2 _v5))) (_L (_al (_p (_s (_a _v4 _v2) (_m 2 _v5))) (_p (_s (_a _v2 _v6) (_m 2 _v5)))))))) (_B 29 (_B 27 (_L (_al (_p (_s (_a _v2 _v6) _v4)) (_bo (_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2)) (_p (_s (_a (_a (_g _v4) (_m 2 _v5)) _v11) _v2))))) (_B 28 (_L (_p _v7)) (_L _cq4cc_6))) (_B 30 (_L (_p _v3)) (_B 31 (_L (_p (_a _v1 _v6))) (_L _cq4cc_7))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x220010c0103) (_C 10 (-1) (_V 3 0x8210114010a) (_J 25 (_C 1 2 (_C 12 2 (_C 16 0 (_C 4 3 (_V 13 0x525062308210220031f011b0619081404130212030603010100) (_C 6 0 (_V 16 0x32605250824062308210220051f091b0219041304120411040d030604040100) (_C 1 0 (_V 6 0x2270125011f031c071b0112) (_V 16 0x52710260224042308210220011f011d071c041804130111010d020601040100)))) (_C 6 0 (_V 15 0x62508240a2208210220061f031d0d1b0718041603140512040f040e0100) (_V 16 0xd250424022318210620081f081d011c0c1802160a130512020f020e01060300))) (_C 15 1 (_V 14 0x824042308210220031f051d011b0119041302120208020503010100) (_V 13 0xc2404220220051f031d031c0c1b031904130412010a03070100))) (_J 26 (_J 23 (_C 12 2 (_V 12 0x623062208210220041a02190b1704130306010207010100) (_C 5 5 (_V 13 0x4240623022208210220021f061d031704130112030506010100) (_C 15 1 (_V 3 0x42501240108) (_C 10 0 (_V 4 0x8260425010a0107) (_V 11 0x8260220031f031d011b011a02190413021202010100))))) (_C 15 1 (_V 13 0x823042240211020161f091a0f19181720130e12020815010800) (_V 13 0x4230220031f011b011a0219031704130212010a010702010100))) (_C 9 0 (_C 16 1 (_C 12 2 (_J 23 (_V 15 0x626042508220821022004180b1704130211020d0306020401020b010100) (_V 13 0x2260222202108200b1f03190a180b171013071201060f010400)) (_C 15 1 (_V 14 0x282712260222202108200b1f151d0319101307120a0809050f010400) (_C 10 0 (_V 4 0x8280427010a0107) (_V 11 0x8280220031f031d011b011902180413021203010100)))) (_J 23 (_C 14 4 (_V 15 0xa26182510210620081f091d0b180117021605120c0f020e010a0c010300) (_C 2 6 (_V 15 0x32706260e240821031d082314180b1706160413060e080c01020b010100) (_C 4 7 (_V 14 0x627062608280220031d03180b1706160413060e010a01020b010100) (_C 15 1 (_V 7 0x1270224082901280123010c0208) (_C 10 0 (_V 4 0x82a0429010a0107) (_V 11 0x82a0220031f031d011b011902180413021203010100)))))) (_V 15 0x425182108200b1f01190d180c1702160e130712020f020e010a0f010400))) (_V 12 0x4240821031f031d011b011a021804130212010b03010100)))) (_V 12 0x8210220021f021e031d031c031902140413011204010100)))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11⟩⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,⟨h13.2,h14.1⟩⟩⟩⟩,⟨⟨⟨h14.2,h15.1⟩,⟨h15.2,⟨h17.1,h17.2⟩⟩⟩,⟨⟨h18,⟨h19.1,h19.2⟩⟩,⟨h2,⟨h20,h21⟩⟩⟩⟩⟩,⟨⟨⟨⟨h22.1,h22.2⟩,⟨h23,⟨h24,h25⟩⟩⟩,⟨⟨h27,⟨h3,h4⟩⟩,⟨h5,⟨h8,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by omega
 have h25 : 0 <= u /\ 0 <= -(u) := by omega
 have h29 : 0 <= r+i-g+1*D := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq4cc_8) (_L (_p _v6))) (_B 3 (_L (_p (_s _v6 _v0))) (_B 4 (_L (_p _v11)) (_L _cq4cc_0)))) (_B 7 (_B 6 (_L _cq4cc_1) (_L (_p (_s _v5 (_m 4 _v15))))) (_B 8 (_L _cq4cc_9) (_B 9 (_L _cq4cc_2) (_L _cq4cc_3))))) (_B 15 (_B 12 (_B 11 (_L _cq4cc_4) (_L _cq4cc_5)) (_B 13 (_L _cq4cc_10) (_B 14 (_L _cq4cc_11) (_L _cq4cc_12)))) (_B 18 (_B 16 (_L (_p (_s _v14 (_m 2 _v16)))) (_B 17 (_L _cq4cc_13) (_L (_p _v0)))) (_B 19 (_L (_p (_s _v5 (_n 4)))) (_B 20 (_L (_p _v13)) (_L (_p (_g _v13)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L _cq4cc_14) (_L (_p (_a (_s _v1 _v2) _v4)))) (_B 24 (_L (_p (_g (_a (_s _v1 _v2) _v4)))) (_B 25 (_L (_p _v14)) (_L (_p (_g _v14)))))) (_B 28 (_B 27 (_L (_p (_a (_s (_a _v2 _v6) _v5) (_m 1 _v8)))) (_L (_p _v7))) (_B 29 (_L _cq4cc_6) (_B 30 (_L (_p _v3)) (_L _cq4cc_7))))) (_B 36 (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x21f010b0103) (_C 16 (-1) (_V 3 0x22001180110) (_C 10 (-1) (_V 3 0x82101120109) (_C 12 1 (_J 21 (_V 11 0x2221821061f081e081d0c1a02160115051101050300) (_V 12 0x2221821061f081e011c0c1a021608150511010501010300)) (_C 1 0 (_V 9 0x3230222011e011d031c071b011601110104) (_C 6 0 (_C 1 1 (_V 9 0x32503240222011e011d041b011601110104) (_J 21 (_C 2 5 (_V 11 0x82508210326021f031d041a02170b15010207010100) (_C 5 5 (_V 15 0x18210c270b261820061f081e091d0a190115021405110c0e020d0c010300) (_C 15 1 (_V 3 0x42801270107) (_C 10 0 (_V 4 0x829042801090106) (_V 14 0x10290220061f081e091d0b1a0119021601150511010e010901010300))))) (_V 15 0x10210220061f081e011c0b1a0116091501140511010e010d010902010300))) (_C 2 5 (_V 11 0x2250c2405230821021f011e031d071c041a01170100) (_C 5 6 (_V 14 0xc260b250d2418211820061f081e091d011c0c19021605110c0e0300) (_C 15 1 (_V 3 0x12604270107) (_C 10 0 (_V 4 0x828042701090106) (_V 15 0x22410280220061f081e091d011c0b1a011601140511010e010d01090300))))))))))) 31 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h12.1⟩⟩⟩,⟨⟨h12.2,h13.1⟩,⟨h13.2,⟨h14.1,h14.2⟩⟩⟩⟩,⟨⟨⟨h15.1,h15.2⟩,⟨h17.1,⟨h17.2,h18⟩⟩⟩,⟨⟨h19.1,⟨h19.2,h2⟩⟩,⟨h21,⟨h22.1,h22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨h23,h24.1⟩,⟨h24.2,⟨h25.1,h25.2⟩⟩⟩,⟨⟨h29,h3⟩,⟨h4,⟨h5,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= z := by omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h20 : 0 <= D+1 := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h25 : 0 <= 2*r+i-4*v-w := by omega
 have h26 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 28 (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq4cc_8) (_B 2 (_L (_p _v6)) (_L (_p (_s _v6 _v0))))) (_B 5 (_B 4 (_L (_p _v11)) (_L (_p _v13))) (_B 6 (_L _cq4cc_0) (_L _cq4cc_1)))) (_B 10 (_B 8 (_L (_p (_s _v5 (_m 4 _v15)))) (_B 9 (_L _cq4cc_9) (_L _cq4cc_2))) (_B 12 (_B 11 (_L _cq4cc_3) (_L _cq4cc_4)) (_B 13 (_L _cq4cc_5) (_L _cq4cc_10))))) (_B 21 (_B 17 (_B 15 (_L _cq4cc_11) (_B 16 (_L _cq4cc_12) (_L (_p (_s _v14 (_m 2 _v16)))))) (_B 19 (_B 18 (_L _cq4cc_13) (_L (_p _v0))) (_B 20 (_L (_p (_a _v8 (_n 1)))) (_L (_p (_s _v5 (_n 4))))))) (_B 24 (_B 22 (_L (_p _v13)) (_B 23 (_L (_p (_g _v13))) (_L _cq4cc_14))) (_B 26 (_B 25 (_L (_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2))) (_L (_p (_g (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2))))) (_B 27 (_L (_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v7)) _v4))) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v2)) (_m 2 _v3)) (_m 5 _v6)) (_n 2)) (_m 5 _v4))))))))) (_B 42 (_B 35 (_B 31 (_B 29 (_L (_al (_p (_g _v7)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11))))) (_B 30 (_L (_p _v7)) (_L _cq4cc_6))) (_B 33 (_B 32 (_L (_p _v3)) (_L (_p (_s (_n 1) _v3)))) (_B 34 (_L _cq4cc_7) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 40 (_B 39 (_L _0) (_L _0)) (_B 41 (_L _0) (_L _0))))) (_B 49 (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0)))) (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x222010c0103) (_C 10 (-1) (_V 3 0x8230114010a) (_C 2 2 (_V 7 0x324011e051d011a011802140103) (_C 12 1 (_C 16 1 (_V 16 0x4260625082302220421051d04180414041303120211020d0306020404030100) (_C 15 1 (_C 8 (-1) (_C 4 5 (_J 28 (_V 17 0xa2902280c2606250a24082302220b1c02180616060f060e0306020301020b010100) (_V 7 0x12902250120011c011802140106)) (_V 14 0x142980272a25182428230a220f21051d031b14130a12200815060500)) (_V 15 0x428082706250524082302220321011d0118021202080306010303010100)) (_V 10 0x82706250320011e051d011a0118020703060103))) (_C 1 2 (_C 3 0 (_C 2 4 (_C 16 0 (_C 6 0 (_V 12 0x32a042905280121041d0318061401120211020d02040303) (_C 1 0 (_V 9 0x22b01280121031e071d0118021401120103) (_V 16 0x72b102a06290228082302220121031f071e021804130311030d030402030100))) (_C 15 1 (_C 6 0 (_V 17 0xc2b08290e260a25082302220821081f151d021804160712040f040e050502030100) (_V 18 0x142b482a0829202518230721191f051e0319041608130412040f040e030c120810050300)) (_V 10 0x82a012802260121031e071d0118011202070103))) (_C 12 2 (_V 4 0x229012801270106) (_C 15 1 (_V 15 0x82a0429082302220321051f011d01180413021202080205010303010100) (_V 14 0xc2a042602220521031f031e0c1d031804130412010a030703030100)))) (_V 13 0x42702260225082302220421051d021804130312010502030100)) (_J 23 (_C 4 4 (_V 14 0x4270626022508230222041f02180b1704130105020301020b010100) (_C 11 0 (_C 5 4 (_V 7 0x229012801270225011f01190105) (_C 15 1 (_V 3 0x42a01290108) (_C 10 0 (_V 4 0x42a082b010a0107) (_C 4 10 (_V 14 0x82a022c082b02220321031f011d0318041302120207030303010100) (_C 2 5 (_V 13 0x52d022c082b02220321031f0d1d031a02180413021202030100) (_C 5 8 (_V 5 0x128022e012d012c0119) (_C 15 2 (_V 3 0x42f012e0108) (_C 1 8 (_C 2 7 (_V 8 0x331082f011e051d011a011802070103) (_C 1 6 (_V 14 0x432082f082b02220521031f031e0c1d031804130412020703030100) (_C 6 0 (_C 4 14 (_V 14 0x234082f082b02220321031f011d0318041302120207030303010100) (_C 1 7 (_V 6 0x235013403330121041d0112) (_C 16 7 (_C 2 8 (_V 10 0x23702360135082f01180111010d020701040103) (_C 15 3 (_V 14 0x228203805370635082b0222031f02190b170413080801020b010100) (_V 14 0xc380333043002220521031f091d031804130412010a030703030100))) (_V 16 0x10360e331230102b04220b21061f2a1d051a041808160912080f080e04030200)))) (_C 15 3 (_V 14 0x1281834093304320431082b02220121031f01190717041306080100) (_V 14 0xc34043002220521031f031e0c1d031804130412010a030703030100))))) (_C 2 8 (_V 13 0x7310630082b0222031f051d041a021804130203010207010100) (_C 15 3 (_V 14 0x228203205310630082b0222031f02190b170413080801020b010100) (_C 10 1 (_V 4 0x8330432010a0107) (_C 5 19 (_V 13 0x234183306220921091f0b1d021a05180c130612050307010300) (_C 2 13 (_V 13 0x7350434083302220321031f0d1d031a04180413021204030100) (_C 15 5 (_V 14 0x8360235083302220321031f011d0118041302120208010303010100) (_C 10 2 (_V 4 0x8370436010a0107) (_V 13 0x83706220921091f0b1d021a05180c130612020a050307010300)))))))))))))))) (_C 4 5 (_V 14 0x4290328062602250823041f02180b170413010c010501020b010100) (_C 9 0 (_C 5 4 (_V 8 0x22a01290225022b011f0119010c0105) (_C 15 1 (_V 3 0x42c012b0108) (_C 10 0 (_V 4 0x82d042c010a0107) (_C 15 2 (_V 14 0x1c28182e482d1b211f1f091d021b131824131212090c060811010900) (_C 12 4 (_C 14 16 (_V 16 0x4280230062f102e082d02220421051d041804130312020d0407030602040100) (_V 16 0x42802300a2f082d02220221011d011b011a0418021604130112020e05060100)) (_C 1 8 (_V 13 0x2280230022f082d02220421041f051d02180413031201050100) (_C 5 13 (_V 14 0x22a083106300a2f082d081f02190b170413020c050501020b010100) (_C 15 3 (_V 3 0x43201310108) (_C 10 1 (_V 4 0x8330432010a0107) (_C 15 5 (_V 14 0x13281834483312221b211f1f091d021b131824131212060811010900) (_C 12 8 (_V 15 0xa28103518340621061d011b011a081808130412020c020a060708060200) (_V 14 0x112806351221171f061d011b0b1818130c12060c060a03050d010600)))))))))))) (_C 1 3 (_V 13 0x62a0225022b08230421041f051d021804130312020b01050100) (_C 2 4 (_V 13 0x222a152c122b1823111f041b0e1821170c130e0b03020d010300) (_C 5 5 (_V 12 0x22a042d032c022b08230221031f03170413011206010100) (_C 15 1 (_V 3 0x42e012d0108) (_C 10 0 (_V 4 0x82f042e010a0107) (_V 13 0x382a182f1b211f1f091d021b131824131212130b060a11010900)))))))))) (_C 4 5 (_V 14 0x52702260825202308220b210818101710130712040508030f010400) (_C 5 5 (_V 13 0x1028032702261825202308220b211817101307120c050f010400) (_C 15 1 (_V 3 0x42901280108) (_C 10 0 (_V 4 0x82a0429010a0107) (_C 12 3 (_V 14 0x182a062b06220921031d011b081808170c1306120306080304010300) (_C 1 8 (_V 13 0x82a022c022b02220421051d0218041704130312010502030100) (_C 5 13 (_V 13 0x402a142d162c10220d21091a0618181720130512060330010800) (_C 15 3 (_V 3 0x42e012d0108) (_C 10 1 (_V 4 0x82f042e010a0107) (_V 13 0x182f12221b21091d021b13181f1724131212060a130311010900)))))))))))))))) 34 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11⟩,⟨h12.1,h12.2⟩⟩⟩,⟨⟨h13.1,⟨h13.2,h14.1⟩⟩,⟨⟨h14.2,h15.1⟩,⟨h15.2,h17.1⟩⟩⟩⟩,⟨⟨⟨h17.2,⟨h18,h19.1⟩⟩,⟨⟨h19.2,h2⟩,⟨h20,h21⟩⟩⟩,⟨⟨h22.1,⟨h22.2,h23⟩⟩,⟨⟨h24.1,h24.2⟩,⟨h25,h26⟩⟩⟩⟩⟩,⟨⟨⟨⟨h27,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h9,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Guard70
end
