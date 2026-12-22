import ProximityPrize.SubmissionBinaryLower.CpTotal60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47








set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem map_ne48 (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=> vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem source_balance48 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.cross_zero_proportional B hp
 have mn:Ndom≠0:=by
  intro z;have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  map_ne48 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (map_ne48 _ (mul_ne_zero D.g2_ne_zero bn)) (map_ne48 _ mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) yn,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,spatialDegree_algebraMap,locator_degree] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=map_ne48 _ (C_ne_zero.mpr kn)
 rw[spatialDegree_mul (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  spatialDegree_mul (pow_ne_zero 4 cn) yn,spatialDegree_pow B.next_ne,
  spatialDegree_pow cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
set_option maxHeartbeats 36000000
theorem companion_projection6430
  (t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ) (ee:0≤E)
  (nz:0≤z) (zt:z≤t) (za:z≤a) (qa:2*o+1≤a+h) (n0:0≤n₀) (n1:0≤n₁) (nv:0≤v)
  (parts:p=n₀+n₁) (m6:0≤u) (y0:0≤y)
  (m8:a≤t) (m9:h+2≤t) (m10:0≤c)
  (m11:k+c+5≤2*t) (m12:2*o+c+3≤2*t) (m13:o=j+2*y)
  (m14:2097152-b-4*u≤4*Zz) (m15:4*u+2*d≤j)
  (comp:e≤o+t-4∨e≤2*o+2*c-2)
  (pol:e≤k∨e≤2*a+4*r) (rev:2*a+4*r≤k∨2*a+4*r≤e)
  (quartic:b=max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
  (plane:2*(a+r+fo-j-y)≤t-2∨4*(a+r+fo-j-y)≤2*(a+t-o)-c-7)
  (m26:524288+4*v≤r+k+3*p)
  (m29:1048576+o-e+2*Zz+j-2*d≤3*k+10*p-12*v+a-z)
  (den:fo≤d+2*u) (ru:4*r≤b)
  (short46:1000*t+1310*(2*n₀+n₁)≤308200000+1195*v)
  (branch:
   (a+h=3*j-2*d∧fo=d+2*y∧2*(524288+j+y)-e≤2*Zz ∧
    3*(1048576+o-e)+18*Zz+max (4*n₁) (n₁+3*z)≤18*k+4*a+6*d+60*p-72*v ∧
    0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*n₁ ∧
    z≤j-d+p ∧
    ((((Cp60.supplement .fourth (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤40*(k-4*v)-8*(1048576+o-e)-28*Zz+12*a+20*d-12*j-8*z+132*p-16*n₁+8*y+(b+4*r-4194304)+28+4*r+8*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤9*(k-4*v)-12*(Zz)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∧
     0≤16*(k-4*v)-2*(1048576+o-e)-8*Zz+8*a+8*d-6*j-4*z+52*p-16*n₁+4*y+4*r+(b+4*r-4194304+28) ∨
     Cp60.supplement .eighth52 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤17*(k-4*v)-(1048576+o-e)-20*Zz+5*a+10*d-3*j-3*z+56*p-8*n₁+y+2*r+4*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤7*(k-4*v)-2*(1048576+o-e)-5*Zz+2*a-2*z+24*p-8*n₁+r ∧
     0≤22*(k-4*v)-9*(1048576+o-e)-10*Zz+9*a+14*d-12*j+69*p-30*n₁+y+4*r+4*v) ∨
     Cp60.supplement .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤10*(k-4*v)-7*(1048576+o-e)-Zz+4*a+9*d-7*j-2*z+39*p-6*n₁+10*y+5*(u-y+3) ∧
     0≤10*(k-4*v)-2*(1048576+o-e)-10*(Zz)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
     0≤11*(k-4*v)-16*Zz+4*a+8*d-2*z+40*p-4*n₁+8*y+4*(u-y+3) ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-3*(Zz)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∧
     0≤13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*n₁+16*y+8*(u-y+3) ∨
     Cp60.supplement .tilt41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-(1048576+o-e)-2*Zz+a+6*d-3*j+z+10*p-2*n₁+2*y ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-2*(Zz)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
     0≤16*(k-4*v)-8*(1048576+o-e)+4*a-4*z+56*p+4*y+(b+4*r-4194304) ∧
     0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r) ∧
     0≤3*(k-4*v)-2*(1048576+o-e)+a+2*d-j-2*z+11*p) ∨
     Cp60.supplement .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-4*(Zz)+2*(a)+2*(d)-4*(z)+12*(p) ∧
     0≤9*(k-4*v)-(1048576+o-e)-2*Zz+3*a+3*d-2*j-z+33*p-5*n₁+y+(b+4*r-4194304) ∧
     0≤48*(k-4*v)-8*Zz+16*a+184*p-40*n₁+7*(b+4*r-4194304)+8*(E+v) ∧
     0≤48*(k-4*v)-24*Zz+16*a+8*d+176*p-32*n₁+5*(b+4*r-4194304) ∧
     0≤54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304)) ∨
    Cp60.supplement .product (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤6*(k-4*v)+3*a-z+20*p-2*n₁+b+4*r-4194304 ∧
     0≤12*(k-4*v)-1*(1048576+o-e)-6*(Zz)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
     0≤9*(k-4*v)-4*(Zz)+3*(a)+d-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+2*a-z+20*p-n₁+3*v+(b+4*r-4194304) ∨
     Cp60.supplement .quotient (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤7*(k-4*v)-4*(1048576+o-e)-2*Zz+2*a+4*d-3*j+25*p-3*n₁+4*y+2*(u-y)∧0≤ k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
     (0≤41*(k-4*v)-8*(1048576+o-e)-39*Zz+8*a+19*d-5*j+6*z+137*p-14*n₁+6*y+3*(u-y) ∨
     0≤40*(k-4*v)-24*(1048576+o-e)+8*a+16*d-16*j+144*p-16*n₁+16*y+8*(u-y)+(b+4*r-4194304)) ∨
     Cp60.supplement .logarithm (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
   (2*P+j+1≤a+h ∧
    2*(1048576+o-e)+2*Zz≤4*k+P+d+14*p-16*v∧d≤fo ∧
    0≤6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
    (4*(u+y)≤ a+h-2*j+2*(fo-d)∨2*d+4*(u+y)≤2*P) ∧
    (2*(P+r)≤2*y+t-4∨4*(P+r)≤4*y+2*(h+t-o)-c-7) ∧
    (2097152-b-2*(fo-d)≤4*Zz∨524288-r-u≤Zz) ∧
    0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P ∧
    0≤6*(k-4*v)-2*(1048576+o-e)-6*Zz+a+3*d-z+22*p+3*P ∧
    Cp60.persist (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b h P)):
  293804*1000000≤1000000*t+2501795*n₀+1250811*n₁-1061750*v-56231*z ∨
  289850*1000000≤1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z ∨
  271912*1000000≤1000000*t+2150612*n₀+1075118*n₁-1068395*v-131179*z+63*E ∨
  283466*1000000≤1000000*t+2418971*n₀+1209370*n₁-1148532*v-81618*z+124*E ∨
  294145*1000000≤1000000*t+2557810*n₀+1278825*n₁-1148120*v-59318*z+147*E ∨
  288807*1000000≤1000000*t+2505284*n₀+1252538*n₁-1172183*v-72181*z+131*E ∨
  283076*1000000≤1000000*t+2417871*n₀+1208819*n₁-1227965*v-83896*z+118*E ∨
  289010*1000000≤1000000*t+2501623*n₀+1250715*n₁-1154869*v-68043*z+142*E ∨
  293905*1000000≤1000000*t+2548253*n₀+1274035*n₁-1122040*v-57958*z+167*E ∨
  294316*1000000≤1000000*t+2557551*n₀+1278677*n₁-1131422*v-58328*z+34683*E ∨
  295023*1000000≤1000000*t+2559488*n₀+1279636*n₁-1152883*v-56308*z+54093*E ∨
  279826*1000000≤1000000*t+2355499*n₀+1177617*n₁-1136653*v-94010*z+107*E:=by
 have splitC:2*e-2*o-2*t+7-c≤0∨(e≤2*o+2*c-2∧e≤2*a+4*r):=by
  rcases comp with h1|h2
  ·left;linarith only[h1,m10]
  rcases pol with q1|q2
  ·left;linarith only[h2,q1,m11]
  exact Or.inr ⟨h2,q2⟩
 have splitF:b-t+a-2*c+4≤0∨b≤4*c-4:=by
  rw[quartic]
  rcases max_choice (t-a-4) (max (4*c-4) (h-a+2*c-2)) with w|w<;>rw[w]
  ·left;linarith only[m10]
  rcases max_choice (4*c-4) (h-a+2*c-2) with w|w<;>rw[w]
  ·exact Or.inr le_rfl
  ·left;linarith only[m9]
 have fu:b-t+a-4*c+4≤0:=by
  rcases splitF with f|f
  ·linarith only[f,m10]
  ·linarith only[f,m8]
 have ss:4*(a+r+fo-j-y-t)+2*o+c+7≤0:=by
  rcases plane with w|w
  ·linarith only[w,m12]
  ·linarith only[w,m8]
 by_contra fail
 push Not at fail
 obtain ⟨obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11⟩:=fail
 rcases branch with ⟨yh,m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b,paid47,cut⟩
 ·have m18:3*(1048576+o-e)+18*Zz+4*n₁≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_left (4*n₁) (n₁+3*z)]
  have m19:3*(1048576+o-e)+18*Zz+(n₁+3*z)≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_right (4*n₁) (n₁+3*z)]
  rcases rows with (more|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,alt⟩|⟨cut,u0⟩
  ·rcases more with (⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩
   ·simp only[Cp60.supplement] at cut
    rcases comp with compA0|compA0
    ·rcases rev with revA0|revA0
     ·rcases splitF with splitFA0|splitFA0
      ·linarith only[ee,nz,qa,n0,nv,parts,m11,m13,m14,m15,ru,obj2,obj11,fu,yh,cut,compA0,revA0,splitFA0]
      ·linarith only[ee,nz,qa,n0,nv,parts,m10,m11,m13,m14,m15,obj2,obj11,fu,yh,cut,compA0,revA0,splitFA0]
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,obj2,obj11,fu,yh,m17,u4,cut,compA0,revA0]
    ·linarith only[ee,qa,n0,nv,parts,m8,m11,m12,m13,m26,obj2,obj11,fu,ss,yh,m16,m17,u4,cut,compA0]
   ·simp only[Cp60.supplement] at cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases comp with compA0|compA0
     ·linarith only[ee,n0,nv,parts,m8,m10,m11,m13,m14,m15,ru,obj2,obj11,fu,m17,u2,cut,compA0]
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,obj2,obj11,ss,yh,m16,m17,u2,cut,compA0,splitCA0]
    ·linarith only[ee,n0,nv,parts,m9,m11,m13,obj2,obj11,ss,yh,m16,m17,u2,cut,splitCA0,splitCA1]
   ·simp only[Cp60.supplement] at cut
    rcases cut with cut|cut
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,qa,n0,nv,parts,y0,m8,m10,m11,m13,m14,m15,obj2,obj11,fu,yh,u3,u4,cut,splitCA0]
     ·linarith only[ee,qa,n0,nv,parts,y0,m8,m11,m12,m13,m15,obj2,obj11,ss,yh,m16,m17,u3,cut,splitCA0,splitCA1]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,obj2,fu,yh,m17,u2,u3,u4,cut,splitCA0]
     ·linarith only[ee,n0,nv,parts,m8,m11,m12,m13,m15,obj2,ss,m16,m17,u1,u3,u4,cut,splitCA0,splitCA1]
   ·simp only[Cp60.supplement] at cut
    rcases comp with compA0|compA0
    ·linarith only[ee,nz,n0,parts,y0,m8,m9,m10,m11,m13,ru,obj6,obj11,fu,ss,yh,m16,u3,cut,compA0]
    ·linarith only[ee,n0,nv,parts,y0,m8,m11,m12,m13,m26,obj6,obj11,fu,ss,m16,m17,u0,u3,cut,compA0]
  ·simp only[Cp60.supplement] at cut
   rcases cut with cut|cut
   ·rcases comp with compA0|compA0
    ·linarith only[n0,nv,parts,y0,m8,m10,m11,m13,m14,m15,ru,obj11,fu,ss,m16,m17,u1,u2,u3,cut,compA0]
    ·linarith only[n0,nv,parts,y0,m8,m9,m10,m11,m12,m13,m15,obj11,fu,ss,yh,m16,m17,u1,u2,u3,cut,compA0]
   ·rcases splitF with splitFA0|splitFA0
    ·linarith only[zt,n0,nv,parts,y0,m8,m9,m11,m13,m14,m15,ru,obj9,obj10,fu,ss,yh,m16,u2,cut,splitFA0]
    ·rcases rev with revA0|revA0
     ·linarith only[zt,n0,nv,parts,y0,m10,m11,m12,m13,m14,m15,obj9,obj10,fu,ss,m16,u2,cut,revA0,splitFA0]
     ·rcases comp with compA0|compA0
      ·linarith only[zt,za,qa,n0,nv,parts,y0,m9,m10,m11,m13,obj9,obj10,fu,yh,m17,u2,cut,compA0,revA0]
      ·linarith only[zt,n0,nv,parts,y0,m9,m10,m11,m13,obj9,obj10,fu,ss,yh,m16,m17,u2,cut,compA0,revA0,splitFA0]
  ·simp only[Cp60.supplement] at cut
   rcases cut with cut|cut
   ·rcases rev with revA0|revA0
    ·linarith only[ee,n0,nv,parts,m9,m10,m11,ru,short46,obj6,obj7,fu,yh,cut,revA0]
    ·rcases comp with compA0|compA0
     ·linarith only[ee,qa,n0,nv,parts,m9,m10,m11,short46,obj6,obj7,fu,yh,cut,compA0,revA0]
     ·linarith only[ee,qa,n0,nv,parts,m9,m10,m11,m13,short46,obj6,obj7,fu,ss,yh,m16,cut,compA0,revA0]
   ·rcases rev with revA0|revA0
    ·linarith only[ee,za,n0,nv,parts,m9,m11,ru,short46,obj7,fu,yh,u4,cut,revA0]
    ·rcases comp with compA0|compA0
     ·linarith only[ee,qa,n0,nv,parts,m9,m10,m11,m12,short46,obj7,fu,yh,u4,cut,compA0,revA0]
     ·linarith only[ee,za,n0,nv,parts,m9,m11,m12,obj6,obj7,fu,yh,u0,u4,cut,compA0,revA0]
  ·rcases alt with u2|u2
   ·simp only[Cp60.supplement] at cut
    rcases cut with cut|cut
    ·rcases comp with compA0|compA0
     ·linarith only[ee,nz,qa,n0,nv,parts,m8,m10,m11,m15,m26,obj6,yh,m17,u1,cut,compA0]
     ·linarith only[ee,nz,qa,n0,nv,parts,m8,m10,m11,m12,m15,m26,obj6,yh,m17,u1,cut,compA0]
    ·rcases comp with compA0|compA0
     ·linarith only[ee,qa,n0,nv,parts,m8,m9,m10,m11,m13,m15,m26,obj2,obj11,yh,m17,u1,cut,compA0]
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,m15,m26,obj2,obj11,yh,m17,u1,cut,compA0]
   ·simp only[Cp60.supplement] at cut
    rcases cut with cut|cut
    ·rcases comp with compA0|compA0
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,m26,obj6,fu,yh,m17,u1,u2,cut,compA0]
     ·linarith only[ee,nz,qa,n0,nv,parts,m8,m11,m12,m13,m15,m26,obj6,fu,yh,m17,u1,u2,cut,compA0]
    ·rcases comp with compA0|compA0
     ·linarith only[ee,qa,n0,nv,parts,m8,m9,m10,m11,m13,m15,m26,obj2,obj11,yh,m17,u1,cut,compA0]
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,m15,m26,obj2,obj11,yh,m17,u1,cut,compA0]
  ·simp only[Cp60.supplement] at cut
   rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[ee,nz,zt,za,qa,n0,n1,nv,parts,m6,y0,m8,m9,m10,m11,m12,m13,m14,m15,m26,m29,den,ru,short46,obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,fu,ss,yh,m16,m17,m18,m19,m20,jd,u0,cut,splitCA0]
   ·linarith only[ee,za,qa,n0,parts,y0,m9,m11,m13,m29,obj1,obj11,ss,yh,m16,m17,u0,cut,splitCA0,splitCA1]
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·linarith only[w,m12]
   ·linarith only[w,m9]
  simp only[Cp60.persist] at cut
  rcases cut with cut|cut|cut|cut
  ·linarith only[ee,nz,zt,za,qa,n0,n1,nv,parts,m6,y0,m8,m9,m10,m11,m12,m13,m14,m15,m26,m29,den,ru,short46,obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,fu,ss,m27,m28,df,m30,p7b,paid47,bb,cut]
  ·rcases comp with compA0|compA0
   ·linarith only[ee,n0,nv,parts,m8,m9,m10,m11,m14,m15,m26,short46,obj3,fu,m27,p7b,paid47,cut,compA0]
   ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[ee,n0,nv,parts,m8,m9,m11,m14,m15,m26,short46,obj3,obj7,fu,m27,m30,p7b,cut,splitCA0]
    ·rcases poles with polesA0|polesA0
     ·linarith only[ee,za,n0,nv,parts,m11,m13,m14,m15,m26,short46,obj3,fu,ss,m30,p7b,bb,cut,compA0,polesA0,splitCA1]
     ·linarith only[ee,n0,nv,parts,m8,m10,m11,m12,m13,m14,m15,short46,obj11,fu,m30,p7b,bb,cut,compA0,polesA0]
  ·rcases comp with compA0|compA0
   ·linarith only[ee,n0,nv,parts,m6,m8,m9,m11,m14,m15,short46,obj3,fu,m27,p7b,paid47,compA0]
   ·rcases splitF with splitFA0|splitFA0
    ·linarith only[ee,n0,nv,parts,m6,m8,m9,m11,m12,m14,m15,short46,obj3,fu,m27,p7b,paid47,compA0,splitFA0]
    ·rcases pol with polA0|polA0
     ·linarith only[ee,n0,nv,parts,m6,m8,m9,m11,m13,m14,m15,m26,obj3,obj11,fu,ss,m27,df,p7b,cut,compA0,polA0]
     ·rcases poles with polesA0|polesA0
      ·linarith only[ee,n0,nv,parts,m9,m11,m13,m26,obj3,obj11,fu,ss,m27,df,p7b,bb,cut,compA0,polA0,polesA0,splitFA0]
      ·linarith only[ee,qa,n0,nv,parts,m8,m9,m11,m12,m13,m15,ru,obj3,obj11,fu,ss,df,p7b,bb,cut,compA0,polesA0]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,obj11,fu,m27,m28,paid47,bb,cut,splitCA0]
   ·linarith only[ee,n0,parts,m8,m11,m13,m14,m15,m26,obj2,obj11,fu,ss,df,m30,p7b,paid47,bb,cut,splitCA0,splitCA1]
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem native_companion_bound6430 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Φn:A.secondPhi B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<496601)
  (gateI:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308200000+1195*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 293804*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
   1061750*(D.n3:ℤ)-56231*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 289850*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 271912*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 283466*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418971*(D.n0:ℤ)+1209370*(D.n1:ℤ)-
   1148532*(D.n3:ℤ)-81618*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+124*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294145*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557810*(D.n0:ℤ)+1278825*(D.n1:ℤ)-
   1148120*(D.n3:ℤ)-59318*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288807*1000000≤1000000*((D.W_F:ℤ)-5242874)+2505284*(D.n0:ℤ)+1252538*(D.n1:ℤ)-
   1172183*(D.n3:ℤ)-72181*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+131*(B6407H16Total.nativeExceptional D:ℤ) ∨
 283076*1000000≤1000000*((D.W_F:ℤ)-5242874)+2417871*(D.n0:ℤ)+1208819*(D.n1:ℤ)-
   1227965*(D.n3:ℤ)-83896*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+118*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289010*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501623*(D.n0:ℤ)+1250715*(D.n1:ℤ)-
   1154869*(D.n3:ℤ)-68043*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+142*(B6407H16Total.nativeExceptional D:ℤ) ∨
 293905*1000000≤1000000*((D.W_F:ℤ)-5242874)+2548253*(D.n0:ℤ)+1274035*(D.n1:ℤ)-
   1122040*(D.n3:ℤ)-57958*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+167*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294316*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557551*(D.n0:ℤ)+1278677*(D.n1:ℤ)-
   1131422*(D.n3:ℤ)-58328*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+34683*(B6407H16Total.nativeExceptional D:ℤ) ∨
 295023*1000000≤1000000*((D.W_F:ℤ)-5242874)+2559488*(D.n0:ℤ)+1279636*(D.n1:ℤ)-
   1152883*(D.n3:ℤ)-56308*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+54093*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279826*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355499*(D.n0:ℤ)+1177617*(D.n1:ℤ)-
   1136653*(D.n3:ℤ)-94010*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+107*(B6407H16Total.nativeExceptional D:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤ t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2≤ t:=by
  have e:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)≤ pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0≤((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole:=by
  have h:=A.second_phi_infinity B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have degreeBudget:4*dz+2*d₂≤ d₁:=A.second_layer_degree_lower B
 have loss:(1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r):=by
  unfold e E₀
  rw[spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e≤k∨e≤2*a+4*ρ)∧(2*a+4*ρ≤ k∨2*a+4*ρ≤ e):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr locator_structure.2.1)
  have an:=nz _ D.g2_ne_zero
  have rel:E₀=Kd+b:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=spatialDegree_add_le (rel ▸ EN)
  rw[←rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=spatialDegree_add_le (rev ▸ bn')
  rw[←rev,bdeg] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
 have zCap:z≤a:=by
  obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
  have hdn:B6407ScaledShearPullback.denominator (D.gj 2)≠0:=
   fun h=> D.g2_ne_zero (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1≤ a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[←q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=> dep (derivative_of_natDegree_zero z))
  rw[←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
 have den:fo≤d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)≤dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0≤a:=by unfold a;positivity
  have ln:0≤l:=by unfold l;positivity
  have en:0≤ε:=le_max_left _ _
  have v0:0≤(D.n3:ℤ):=by positivity
  change 3*t+4*l<1048576+2*(D.n3:ℤ) at gateI
  have t0:0≤t:=by unfold t;clear * - w0;omega
  clear * - kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.companion_T_degree39 B Rn Tn Φn norm large
 have tr:=Cp60.exactT A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr
 have total:=Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.distance_eq A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay c (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A)
   bill (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
 refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  kcap phiCap fdeg poleBudget degreeBudget comp polar.1 polar.2 rfl
  (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den ru short46 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨A.source_balance48 B bn Pzero,(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
    finite.2.2 Pzero
   linarith only[loss,f]
  ·exact (total.2 Pzero).1
  ·rw[loss]
   simp only[one_mul]
   obtain ⟨aux,row⟩:=(total.2 Pzero).2.2
   have newCost:=plus.1 (cp.same.mpr Pzero)
   generalize c.route=tag at row newCost
   have fresh:=(row true).2
   have aux40:=(row true).1.1
   have add43:=(row true).1.2
   have add45:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=> exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | fourth=>
    left;left;left;left
    refine ⟨newCost,?_⟩
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304+28:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0≤8*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
    exact ⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=> exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | tilt41=>
    left;left
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0≤4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0≤10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (nativeShiftedQuotient s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine ⟨newCost,?_⟩
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤9*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((B6407H16Total.nativeExceptional D:ℤ)+D.n3) at row
    change 0≤6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0≤27*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
    exact ⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine ⟨newCost,?_⟩
    change 0≤6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤12*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
    change 0≤9*(k-4*(D.n3:ℤ))-4*pole+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
    change 0≤6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at fresh
    exact ⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    simp only[Companion32.extra53,ite_true,Companion32.secondCap53,Companion32.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=> exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1≤ a+h:=by
   have hb:=A.first_cross_degree bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.cross_degree_split6438 B bn Pzero
  have odd:d₂≤fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (nativeShiftedQuotient s q r)+2*pole ≤
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[loss,f]
  ·rw[loss]
   exact total.1 Pzero
  ·have split:=A.split_infinity_6434 B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain ⟨route,prod39,paid,paidB⟩:=Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pzero
   rw[loss]
   exact ⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def CrossObjective6430 (D:KerD45Data):Prop:=
 (293804*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
   1061750*(D.n3:ℤ)-56231*((denominator (D.gj 2)).natDegree:ℤ) ∨
 289850*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
 271912*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 283466*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418971*(D.n0:ℤ)+1209370*(D.n1:ℤ)-
   1148532*(D.n3:ℤ)-81618*((denominator (D.gj 2)).natDegree:ℤ)+124*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294145*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557810*(D.n0:ℤ)+1278825*(D.n1:ℤ)-
   1148120*(D.n3:ℤ)-59318*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288807*1000000≤1000000*((D.W_F:ℤ)-5242874)+2505284*(D.n0:ℤ)+1252538*(D.n1:ℤ)-
   1172183*(D.n3:ℤ)-72181*((denominator (D.gj 2)).natDegree:ℤ)+131*(B6407H16Total.nativeExceptional D:ℤ) ∨
 283076*1000000≤1000000*((D.W_F:ℤ)-5242874)+2417871*(D.n0:ℤ)+1208819*(D.n1:ℤ)-
   1227965*(D.n3:ℤ)-83896*((denominator (D.gj 2)).natDegree:ℤ)+118*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289010*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501623*(D.n0:ℤ)+1250715*(D.n1:ℤ)-
   1154869*(D.n3:ℤ)-68043*((denominator (D.gj 2)).natDegree:ℤ)+142*(B6407H16Total.nativeExceptional D:ℤ) ∨
 293905*1000000≤1000000*((D.W_F:ℤ)-5242874)+2548253*(D.n0:ℤ)+1274035*(D.n1:ℤ)-
   1122040*(D.n3:ℤ)-57958*((denominator (D.gj 2)).natDegree:ℤ)+167*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (294316*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557551*(D.n0:ℤ)+1278677*(D.n1:ℤ)-
   1131422*(D.n3:ℤ)-58328*((denominator (D.gj 2)).natDegree:ℤ)+34683*(B6407H16Total.nativeExceptional D:ℤ) ∨
 295023*1000000≤1000000*((D.W_F:ℤ)-5242874)+2559488*(D.n0:ℤ)+1279636*(D.n1:ℤ)-
   1152883*(D.n3:ℤ)-56308*((denominator (D.gj 2)).natDegree:ℤ)+54093*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279826*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355499*(D.n0:ℤ)+1177617*(D.n1:ℤ)-
   1136653*(D.n3:ℤ)-94010*((denominator (D.gj 2)).natDegree:ℤ)+107*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 (284766*1000000≤1000000*((D.W_F:ℤ)-5242874)+2411625*(D.n0:ℤ)+1205709*(D.n1:ℤ)-
   1110330*(D.n3:ℤ)-75537*((denominator (D.gj 2)).natDegree:ℤ)))
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308200000+1195*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤310170000+1142*(D.n3:ℤ)):
  CrossObjective6430 D∨(A.secondPhi B=0∧Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)∧Core48.still (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)):=by
 by_cases h:A.secondPhi B=0
 ·by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inr ⟨h,core_leading48 input h short39 tight42 obj⟩
  left
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have hComp:=native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 input.cap input.primitive
  unfold CrossObjective6430
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
section
def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
  3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308200000+1195*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤310170000+1142*(D.n3:ℤ) ∧
  (¬ CrossObjective6430 D)∧A.secondPhi B=0 ∧
  Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤328000)∧D.n0+D.n1≤17000 ∧
  D.n3≤16500∧217000≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤85000+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤341000:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,h⟩:=h
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤17000:=by exact_mod_cast lo
 have vh:D.n3≤16500:=by exact_mod_cast hi
 refine ⟨by omega,vl,vh,by exact_mod_cast den,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤328000)∧D.n0+D.n1≤17000 ∧
  D.n3≤16500∧217000≤(denominator (D.gj 2)).natDegree:=by
 have:=h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤328000)∧D.n0+D.n1≤17000 ∧
  D.n3≤16500∧217000≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open Fourth47
def abTail48 (D:KerD45Data):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
   1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
   29000*(((tags47 D).card:ℤ)-D.n3)<285195000000
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1310*(2*D.n0+D.n1)≤308200000+1195*D.n3∧D.gj 1≠0∧abTail48 D
theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem AbInput47.high49 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem ab_num47 (t n m v d:ℤ)
  (nn:0≤ n) (mn:0≤ m) (vn:0≤ v)
  (h:2097166+11*v≤7*t+8*(n+m))
  (even:t-d+2097166+8*v≤7*t+8*(n+m)) (deg:d≤t)
  (sh:1000*t+1310*(2*n+m)≤308200000+1195*v)
  (no: ¬ 284766*1000000≤1000000*t+2411625*n+1205709*m-1110330*v-75537*d):
  t+n+m≤335517∧n+m≤51483∧v≤22860∧240758≤ d ∧
   100*t+205*(n+m)≤34630000∧4*t+5*(n+m)≤1048577+d:=by
 push Not at no
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
theorem AbInput47.all60 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335517)∧D.n0+D.n1≤51483 ∧
  D.n3≤22860∧240758≤(denominator (D.gj 2)).natDegree ∧
   100*cost D+205*(D.n0+D.n1)≤34630000 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_⟩:=h
 have even:=f.even60
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have nrow: ¬FourthRow47 D:=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 10 right
  unfold FourthRow47 at paid
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh even adeg ⊢
 unfold wY at high sh lo even adeg ⊢
 have b:=ab_num47 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) nrow
 omega
theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335517)∧D.n0+D.n1≤51483 ∧
  D.n3≤22860∧240758≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335517)∧D.n0+D.n1≤51483 ∧
  D.n3≤22860∧240758≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem AbInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
   100*cost D+205*(D.n0+D.n1)≤34630000 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree:=
 h.all60.2.2.2.2
