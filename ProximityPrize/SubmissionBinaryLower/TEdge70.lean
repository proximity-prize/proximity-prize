import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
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
 t13 : 0<=g /\ 0<=-g
 t14 : 0<=r+i-w
 t15 : 0<=w \/ 0<=k+w
 t16 : 0<=-v \/ 0<=r-2 /\ 0<=-w
 t17 : 0<=-v \/ 0<=w \/ 0<=k+w-1
 t18 : 0<=1-i-v \/ 0<=-e
 t19 : 0<=r-2 \/ 0<=-r \/ 0<=w-2 \/ 0<=-w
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
 t27 : 0<=-v \/ 0<=r-2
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
 t27 : 0<=-v \/ 0<=a-1 /\ 0<=1-a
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
def EdgeRate70.GoodG9 (q:EdgeRate70) (p:ℤ) (h:ℤ) : Prop :=
 8*p<=q.r /\ 0<=p /\ 0<=q.d /\ 0<=q.x /\ 0<=q.c /\
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h -> (0<g -> i<=e) -> ∀ fund:ℤ, 0<=fund -> 8*k-4*w-34-31*i<=fund -> (g=0 -> 20*k+10*w-30*r-60-46*i<=fund) -> 0<=q.value i v k r e g c x D+p*fund
def EdgeRate70.GoodP9 (q:EdgeRate70) (p wt:ℤ) (h:ℤ) : Prop :=
 8*p+wt<=q.r /\ 0<=p /\ 0<=q.d /\ 0<=q.x /\ 0<=q.c /\
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h -> (0<g -> i<=e) -> ∀ δ:ℤ, (δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) -> ∀ fund:ℤ, 0<=fund -> 8*k-4*w-34-31*i<=fund -> (g=0 -> 20*k+10*w-30*r-60-46*i<=fund) -> wt*δ<=q.value i v k r e g c x D+p*fund
theorem EdgeRate70.freeP9 {q:EdgeRate70} {p h:ℤ} (r:q.GoodG9 p h):q.GoodP9 p 0 h:=by
 obtain ⟨hp,hn,hd,hx,hc,f⟩:=r
 refine ⟨by simpa using hp,hn,hd,hx,hc,?_⟩
 intro i v k r e w g a c x D facts gi δ _ fund pos floor cash
 simpa using f facts gi fund pos floor cash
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
