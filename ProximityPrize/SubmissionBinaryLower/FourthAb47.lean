import ProximityPrize.SubmissionBinaryLower.CpTotal60
import ProximityPrize.SubmissionBinaryLower.CpBonus61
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
set_option maxHeartbeats 1950000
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
  (short46:1000*t+1310*(2*n₀+n₁)≤308840000+1195*v)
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
     (Cp60.supplement .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
      Cp60.supplement61 .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o) ∧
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
     (Cp60.supplement .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
      Cp60.supplement61 .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o) ∧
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
    Cp60.persist61 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b h P)):
  288639*1000000≤1000000*t+2433406*n₀+1216641*n₁-1084205*v-67601*z ∨
  290559*1000000≤1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z ∨
  272497*1000000≤1000000*t+2150612*n₀+1075118*n₁-1068395*v-131179*z+63*E ∨
  276001*1000000≤1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E ∨
  276899*1000000≤1000000*t+2280921*n₀+1140374*n₁-1126357*v-109203*z+126*E ∨
  277040*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E ∨
  278702*1000000≤1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E ∨
  287597*1000000≤1000000*t+2476003*n₀+1237926*n₁-1146104*v-72630*z+149*E ∨
  277059*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E ∨
  287761*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*v-72576*z+22780*E ∨
  285847*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E ∨
  272278*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E:=by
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
  rcases rows with (more|⟨⟨cut,cut61⟩,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,alt⟩|⟨cut,u0⟩
  ·rcases more with (⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩)|⟨⟨cut,cut61⟩,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩
   ·simp only[Cp60.supplement] at cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases splitF with splitFA0|splitFA0
     ·linarith only[m15,nv,m16,splitCA0,nz,m11,splitFA0,fu,parts,n0,yh,ee,obj5,qa,cut,m14,y0,m20,m13,ru,u4,ss]
     ·rcases rev with revA0|revA0
      ·linarith only[m20,splitCA0,qa,m14,nv,fu,n0,nz,yh,y0,m15,obj4,splitFA0,cut,ru,m11,m13,revA0,parts,ee,u4]
      ·linarith only[obj5,m17,cut,splitCA0,nz,obj6,fu,m13,revA0,m11,nv,parts,m15,qa,m14,ee,n0,m10,yh]
    ·linarith only[m17,m13,nz,splitCA0,yh,cut,fu,ee,m16,qa,parts,m12,m11,n0,obj5,ss,splitCA1,obj6,nv]
   ·simp only[Cp60.supplement] at cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases comp with compA0|compA0
     ·linarith only[n0,compA0,parts,obj6,obj3,ru,m13,m14,m8,cut,m15,m10,u2,m17,ee,m11,nv,fu]
     ·linarith only[obj8,n0,ee,u2,ss,m17,m13,cut,obj6,m16,m8,yh,m12,qa,nv,compA0,splitCA0,m11,parts]
    ·linarith only[m13,obj6,n0,splitCA0,splitCA1,nv,m12,m16,u2,m11,parts,cut,m17,obj8,ss,ee]
   ·simp only[Cp60.supplement] at cut
    simp only[Cp60.supplement61] at cut61
    have rootB:0≤2*(k-4*v)-(1048576+o-e)-Zz+a+2*d-j-z+7*p-3*n₁+2*y+(u-y+3)→False:=by
     intro cut
     rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[m15,u2,yh,m17,obj11,m10,u3,qa,m13,ee,parts,u4,splitCA0,fu,cut,n0,m14,m8,nv,m11]
     ·linarith only[u3,m13,splitCA1,obj11,splitCA0,n0,u1,cut,m17,m8,ee,nv,m15,parts,u4,m16,yh,m11,m9,ss]
    rcases cut with cut|cut
    ·rcases cut61 with cut61|cut
     ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
      ·linarith only[m14,splitCA0,qa,m15,cut,m26,nv,obj3,m13,fu,m8,parts,u3,m11,cut61,n0,yh,m20,ee,obj11,m10]
      ·linarith only[m16,cut61,splitCA0,ee,m11,m13,obj11,parts,u3,m15,splitCA1,qa,m8,cut,yh,nv,ss,n0,obj0,m17,m12]
     ·exact rootB cut
    ·exact rootB cut
   ·simp only[Cp60.supplement] at cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[u1,qa,m14,parts,m10,obj9,n0,cut,nz,yh,nv,splitCA0,m8,m13,y0,ee,fu,m15,m11]
    ·linarith only[m8,m12,m16,n0,obj6,cut,m11,obj7,nv,fu,u3,ss,y0,parts,m13,ee,m17,u0,splitCA0,m26]
  ·simp only[Cp60.supplement] at cut
   simp only[Cp60.supplement61] at cut61
   have evenA:0≤16*(k-4*v)-8*(1048576+o-e)+8*a-8*z+48*p-8*r+16*v+(b+4*r-4194304)+2*(4*u-4*y+b-2*e+4*o)→False:=by
    intro cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[ru,m11,m17,ee,u4,obj10,m14,ss,cut,fu,m16,parts,nv,u2,m8,n0,y0,m13,nz,splitCA0,m15]
    ·linarith only[splitCA0,nz,yh,m16,u4,m13,m9,fu,n0,y0,m17,m15,obj10,obj2,m11,m8,cut,u2,ss,parts,nv,ru]
   rcases cut with cut|cut
   ·exact evenA cut
   ·rcases cut61 with cut|cut61
    ·exact evenA cut
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[u2,obj9,m14,m16,m13,n0,u3,cut,ss,parts,fu,m11,m8,cut61,splitCA0,m17,ee,y0,ru,nv,m15]
     ·rcases splitF with splitFA0|splitFA0
      ·linarith only[splitCA0,m13,ru,n0,fu,splitFA0,m9,qa,parts,obj9,u2,cut61,m16,nv,ss,cut,yh,u3,y0,m17,m11]
      ·linarith only[y0,obj9,cut61,qa,nv,splitCA0,m9,m16,ru,ss,cut,fu,m11,n0,u3,parts,m13,yh,splitFA0,u2,m17]
  ·simp only[Cp60.supplement] at cut
   rcases cut with cut|cut
   ·rcases rev with revA0|revA0
    ·linarith only[cut,m10,fu,ru,parts,za,revA0,yh,nv,m11,n0,nz,obj1,m9]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[m9,zt,nv,n0,m11,qa,n1,ee,fu,parts,splitCA0,cut,yh,m10,revA0,obj9]
     ·linarith only[obj7,fu,n0,m11,m9,m8,n1,parts,zt,cut,ee,revA0,nv,yh,qa,splitCA0]
   ·rcases rev with revA0|revA0
    ·linarith only[parts,obj7,u4,jd,m9,m8,fu,m10,n0,ee,m11,nv,cut,u2,yh,revA0]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[fu,m11,u4,yh,u2,m12,parts,cut,splitCA0,obj7,qa,revA0,n0,ee,m9,m8,nv,jd]
     ·linarith only[u4,zt,nv,ee,parts,splitCA0,revA0,m12,fu,m11,m9,yh,n0,cut,nz,obj7,za]
  ·rcases alt with u2|u2
   ·simp only[Cp60.supplement] at cut
    rcases cut with cut|cut
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[splitCA0,m12,m9,m14,m26,nv,m11,obj5,fu,nz,n0,m8,parts,m15,ee,u1,cut,m13,qa]
     ·linarith only[m11,cut,m12,short46,splitCA1,splitCA0,n1,n0,parts,nv]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[u1,obj3,cut,m13,splitCA0,nv,m17,obj2,ee,m26,qa,yh,m9,m11,m15,m8,m10,parts,n0]
     ·linarith only[u1,m12,ee,parts,m26,m15,obj2,n0,m11,m9,m17,splitCA0,m13,obj3,m8,qa,yh,nv,cut]
   ·simp only[Cp60.supplement] at cut
    rcases cut with cut|cut
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[cut,parts,nv,m11,m8,m17,u1,n0,obj5,splitCA0,qa,nz,m10,m26,m15,yh,ee]
     ·linarith only[short46,m11,m12,nv,splitCA1,cut,n1,parts,splitCA0,n0]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[m10,m11,splitCA0,m13,ee,n0,yh,qa,m17,nv,m8,u1,obj3,m15,m9,obj2,m26,parts,cut]
     ·linarith only[cut,m8,m26,m14,yh,qa,m9,nv,ee,m11,u1,m13,obj3,m12,fu,m15,parts,splitCA0,n0,obj2]
  ·simp only[Cp60.supplement] at cut
   rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[m16,m13,parts,qa,m10,ee,jd,m11,m8,yh,splitCA0,n1,ss,m9,n0,u0,obj10,y0,m26]
   ·linarith only[m11,obj10,n0,n1,splitCA1,m13,nz,u0,m12,m16,m26,splitCA0,ee,za,y0,ss,cut,parts]
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·linarith only[w,m12]
   ·linarith only[w,m9]
  simp only[Cp60.persist61] at cut
  rcases cut with cut|cut|cut|cut
  ·linarith only[fu,obj9,cut,nz,ru,ee,m15,parts,n0,m6,m26,ss,m13,df,m11,n1,za,m27,m9]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[m26,splitCA0,cut,m14,obj7,ee,m27,m30,n0,fu,m9,m8,p7b,nv,m11,m15,obj10,parts,zt]
   ·rcases poles with polesA0|polesA0
    ·linarith only[cut,parts,bb,m13,m27,ss,m26,ee,m11,n0,splitCA0,m14,polesA0,m30,m15,fu,za,nv,splitCA1,obj10,p7b,m9]
    ·linarith only[m15,splitCA0,paid47,p7b,polesA0,zt,m11,m14,m8,m9,m13,n0,ee,bb,fu,nv,parts,ss,qa,m10,obj7,df]
  ·rcases comp with compA0|compA0
   ·linarith only[m27,n0,m11,m8,obj10,m6,compA0,m15,parts,nv,fu,zt,ee,m14,paid47,m9,p7b]
   ·rcases splitF with splitFA0|splitFA0
    ·linarith only[m15,m27,p7b,m14,m8,qa,m9,ee,nv,m6,n0,splitFA0,parts,m26,compA0,m10,m11,obj3,cut,obj7,m13]
    ·rcases pol with polA0|polA0
     ·linarith only[m11,ee,polA0,m9,nv,cut,m15,m27,obj6,m26,m13,compA0,obj10,m8,ss,fu,n0,df,m6,parts,m14,p7b]
     ·rcases poles with polesA0|polesA0
      ·linarith only[splitFA0,ee,compA0,cut,fu,parts,n0,nv,m26,m13,bb,obj10,p7b,m14,m11,m6,obj6,polesA0,polA0,ss,m9,m15]
      ·linarith only[paid47,zt,polesA0,m15,compA0,parts,m11,m9,nv,fu,p7b,n0,bb,ee,obj7,m10,df,m13,qa,m14,ss,m8]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[m9,m14,parts,n0,cut,m15,obj2,splitCA0,paid47,m27,ee,m28,m8,fu,m11,nv,obj10]
   ·linarith only[m13,m9,fu,m14,m8,parts,n0,df,m11,ss,obj5,splitCA0,ee,paid47,m30,m26,obj6,cut,m15,qa,splitCA1,bb]
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1950000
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
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<498851)
  (gateI:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308840000+1195*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 288639*1000000≤1000000*((D.W_F:ℤ)-5242874)+2433406*(D.n0:ℤ)+1216641*(D.n1:ℤ)-
   1084205*(D.n3:ℤ)-67601*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 290559*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 272497*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276001*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276899*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277040*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 278702*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287597*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277059*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287761*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285847*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 272278*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ):=by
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
 have bill61:=Cp60.collect61 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.distance_eq A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay c (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A)
   bill (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
 have plus61:=Cp60.pay61 c (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A)
   bill61 (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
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
   have newCost61:=plus61.1 (cp.same.mpr Pzero)
   generalize c.route=tag at row newCost newCost61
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
   | root41=> exact Or.inl (Or.inl (Or.inr (Or.inl ⟨⟨newCost,newCost61⟩,row,aux40,add45,add43,fresh⟩)))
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
    refine ⟨⟨newCost,newCost61⟩,?_⟩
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
   exact ⟨paidB,paid,plus61.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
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
 (288639*1000000≤1000000*((D.W_F:ℤ)-5242874)+2433406*(D.n0:ℤ)+1216641*(D.n1:ℤ)-
   1084205*(D.n3:ℤ)-67601*((denominator (D.gj 2)).natDegree:ℤ) ∨
 290559*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
 272497*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276001*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276899*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277040*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 278702*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287597*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277059*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (287761*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285847*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 272278*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 (283939*1000000≤1000000*((D.W_F:ℤ)-5242874)+2387289*(D.n0:ℤ)+1193553*(D.n1:ℤ)-
   1106580*(D.n3:ℤ)-79229*((denominator (D.gj 2)).natDegree:ℤ) ∨
 284095*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ)))
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308840000+1195*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤310860000+1142*(D.n3:ℤ)):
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
   left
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
  1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤308840000+1195*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤310860000+1142*(D.n3:ℤ) ∧
  (¬ CrossObjective6430 D)∧A.secondPhi B=0 ∧
  Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤329040)∧D.n0+D.n1≤17700 ∧
  D.n3≤16900∧217000≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤85000+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤341000:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,h⟩:=h
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤17700:=by exact_mod_cast lo
 have vh:D.n3≤16900:=by exact_mod_cast hi
 refine ⟨by omega,vl,vh,by exact_mod_cast den,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤329040)∧D.n0+D.n1≤17700 ∧
  D.n3≤16900∧217000≤(denominator (D.gj 2)).natDegree:=by
 have:=h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤329040)∧D.n0+D.n1≤17700 ∧
  D.n3≤16900∧217000≤(denominator (D.gj 2)).natDegree:=by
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
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<285726000000
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1310*(2*D.n0+D.n1)≤308840000+1195*D.n3∧D.gj 1≠0∧abTail48 D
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
  (sh:1000*t+1310*(2*n+m)≤308840000+1195*v)
  (no: ¬ 284095*1000000≤1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m≤336290∧n+m≤55312∧v≤23352∧236382≤ d ∧
   100*t+205*(n+m)≤34977100∧4*t+5*(n+m)≤1048577+d:=by
 push Not at no
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
theorem AbInput47.all60 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤336290)∧D.n0+D.n1≤55312 ∧
  D.n3≤23352∧236382≤(denominator (D.gj 2)).natDegree ∧
   100*cost D+205*(D.n0+D.n1)≤34977100 ∧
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
  right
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
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤336290)∧D.n0+D.n1≤55312 ∧
  D.n3≤23352∧236382≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤336290)∧D.n0+D.n1≤55312 ∧
  D.n3≤23352∧236382≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem AbInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
   100*cost D+205*(D.n0+D.n1)≤34977100 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree:=
 h.all60.2.2.2.2
