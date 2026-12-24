import ProximityPrize.SubmissionBinaryLower.CompanionPB188
import ProximityPrize.SubmissionBinaryLower.CompanionExtendedCharge63
import ProximityPrize.SubmissionBinaryLower.CompanionNative63
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.CompanionNR63
import ProximityPrize.SubmissionBinaryLower.CompanionQA63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
set_option maxHeartbeats 1950000
theorem persistent_case63
  (t p v z n₀ n₁ a h k e c o r j u d P b Zz E:ℤ)
  (ee:0≤E) (nz:0≤z) (zt:z≤t) (n0:0≤n₀) (n1:0≤n₁) (nv:0≤v)
  (parts:p=n₀+n₁) (m6:0≤u) (m8:a≤t) (m9:h+2≤t) (m10:0≤c)
  (m11:k+c+5≤2*t) (m14:2097152-b-4*u≤4*Zz) (m15:4*u+2*d≤j)
  (m26:524288+4*v≤r+k+3*p)
  (fu:b-t+a-4*c+4≤0)
  (obj10:1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E<287025*1000000)
  (m27:2*P+j+1≤a+h)
  (p7b:0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
  (cut:0≤7*(k-4*v)-3*(1048576+o-e)-6*Zz-d+2*j+24*p+3*P-2*r+2*v)
  (boost:0≤12*(k-4*v)-4*(1048576+o-e)-10*Zz+a+4*d-z+49*p-8*n₁+4*P-2*r+(r-524288))
  (new63:0≤23*(k-4*v)-9*(1048576+o-e)-20*Zz+7*a+5*d+2*j-7*z+89*p-13*n₁-4*r+5*v+9*P)
  (splitCA0:2*e-2*o-2*t+7-c≤0):
  CompanionPrice63.Persistent63 t n₀ n₁ v E z:=by
    have plane63:79*t+61*(n₀+n₁+E)≤23400000:=by linarith only[boost,cut,ee,fu,m11,m14,m15,m26,m27,m8,m9,n0,nv,obj10,p7b,parts,splitCA0,zt]
    have ec63:E+3*v≤3599:=by linarith only[boost,cut,fu,m11,m14,m15,m26,m27,m8,m9,n0,new63,nv,obj10,p7b,parts,splitCA0,zt]
    have up63:t≤275000:=by linarith only[boost,ee,fu,m11,m14,m15,m26,m27,m6,m8,m9,n0,nv,obj10,p7b,parts,splitCA0,zt]
    have tight63:1000*t+1317*(n₀+n₁)≤312344919+1142*v:=by linarith only[ee,fu,m11,m14,m15,m26,m27,m8,m9,n0,n1,new63,obj10,p7b,parts,splitCA0,zt]
    have row63:284892*1000000≤1000000*t+2399676*n₀+1199732*n₁-1119614*v-80004*z:=by linarith only[boost,cut,fu,m10,m11,m14,m15,m26,m27,m8,m9,n0,new63,nv,p7b,parts,splitCA0]
    exact ⟨ec63,up63,fun q hq=>CompanionPrice63.cross_pass q hq t n₀ n₁ v E z
     n0 n1 nv ee nz plane63 ec63 tight63 up63 zt row63⟩
theorem companion_joint63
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
  (short46:1000*t+1310*(2*n₀+n₁)≤310202242+1195*v)
  (branch:
   (a+h=3*j-2*d∧fo=d+2*y∧2*(524288+j+y)-e≤2*Zz ∧
    3*(1048576+o-e)+18*Zz+max (4*n₁) (n₁+3*z)≤18*k+4*a+6*d+60*p-72*v ∧
    0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*n₁ ∧
    z≤j-d+p ∧
    ((((Cp60.supplement63 .fourth (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤40*(k-4*v)-8*(1048576+o-e)-28*Zz+12*a+20*d-12*j-8*z+132*p-16*n₁+8*y+(b+4*r-4194304)+28+4*r+8*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤9*(k-4*v)-12*(Zz)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∧
     0≤16*(k-4*v)-2*(1048576+o-e)-8*Zz+8*a+8*d-6*j-4*z+52*p-16*n₁+4*y+4*r+(b+4*r-4194304+28) ∨
     Cp60.supplement63 .eighth52 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤17*(k-4*v)-(1048576+o-e)-20*Zz+5*a+10*d-3*j-3*z+56*p-8*n₁+y+2*r+4*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤7*(k-4*v)-2*(1048576+o-e)-5*Zz+2*a-2*z+24*p-8*n₁+r ∧
     0≤22*(k-4*v)-9*(1048576+o-e)-10*Zz+9*a+14*d-12*j+69*p-30*n₁+y+4*r+4*v) ∨
     Cp60.supplement63 .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤10*(k-4*v)-7*(1048576+o-e)-Zz+4*a+9*d-7*j-2*z+39*p-6*n₁+10*y+5*(u-y+3) ∧
     0≤10*(k-4*v)-2*(1048576+o-e)-10*(Zz)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
     0≤11*(k-4*v)-16*Zz+4*a+8*d-2*z+40*p-4*n₁+8*y+4*(u-y+3) ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-3*(Zz)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∧
     0≤13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*n₁+16*y+8*(u-y+3) ∨
     Cp60.supplement63 .tilt41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-(1048576+o-e)-2*Zz+a+6*d-3*j+z+10*p-2*n₁+2*y ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-2*(Zz)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
     0≤16*(k-4*v)-8*(1048576+o-e)+4*a-4*z+56*p+4*y+(b+4*r-4194304) ∧
     0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r) ∧
     0≤3*(k-4*v)-2*(1048576+o-e)+a+2*d-j-2*z+11*p) ∨
     Cp60.supplement63 .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-4*(Zz)+2*(a)+2*(d)-4*(z)+12*(p) ∧
     0≤9*(k-4*v)-(1048576+o-e)-2*Zz+3*a+3*d-2*j-z+33*p-5*n₁+y+(b+4*r-4194304) ∧
     0≤48*(k-4*v)-8*Zz+16*a+184*p-40*n₁+7*(b+4*r-4194304)+8*(E+v) ∧
     0≤48*(k-4*v)-24*Zz+16*a+8*d+176*p-32*n₁+5*(b+4*r-4194304) ∧
     0≤54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304)) ∨
    Cp60.supplement63 .product (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤6*(k-4*v)+3*a-z+20*p-2*n₁+b+4*r-4194304 ∧
     0≤12*(k-4*v)-1*(1048576+o-e)-6*(Zz)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
     0≤9*(k-4*v)-4*(Zz)+3*(a)+d-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+2*a-z+20*p-n₁+3*v+(b+4*r-4194304) ∨
     Cp60.supplement63 .quotient (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤7*(k-4*v)-4*(1048576+o-e)-2*Zz+2*a+4*d-3*j+25*p-3*n₁+4*y+2*(u-y)∧0≤ k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
     (0≤41*(k-4*v)-8*(1048576+o-e)-39*Zz+8*a+19*d-5*j+6*z+137*p-14*n₁+6*y+3*(u-y) ∨
     0≤40*(k-4*v)-24*(1048576+o-e)+8*a+16*d-16*j+144*p-16*n₁+16*y+8*(u-y)+(b+4*r-4194304)) ∨
     Cp60.supplement63 .logarithm (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
   (2*P+j+1≤a+h ∧
    2*(1048576+o-e)+2*Zz≤4*k+P+d+14*p-16*v∧d≤fo ∧
    0≤6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
    (4*(u+y)≤ a+h-2*j+2*(fo-d)∨2*d+4*(u+y)≤2*P) ∧
    (2*(P+r)≤2*y+t-4∨4*(P+r)≤4*y+2*(h+t-o)-c-7) ∧
    (2097152-b-2*(fo-d)≤4*Zz∨524288-r-u≤Zz) ∧
    0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P ∧
    0≤6*(k-4*v)-2*(1048576+o-e)-6*Zz+a+3*d-z+22*p+3*P ∧
    Cp60.persist63 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b h P)):
  CompanionPB188.Paid t n₀ n₁ v E z ∨ CompanionPrice63.Persistent63 t n₀ n₁ v E z ∨ (
  (290048*1000000≤1000000*t+2433406*n₀+1216641*n₁-1084205*v-67601*z ∨
  292130*1000000≤1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z ∨
  273747*1000000≤1000000*t+2150612*n₀+1075118*n₁-1068395*v-131179*z+63*E ∨
  276925*1000000≤1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E ∨
  277836*1000000≤1000000*t+2280921*n₀+1140374*n₁-1126357*v-109203*z+126*E ∨
  277982*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E ∨
  279690*1000000≤1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E ∨
  288808*1000000≤1000000*t+2476003*n₀+1237926*n₁-1146104*v-72630*z+149*E ∨
  278008*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E ∨
  288975*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*v-72576*z+22780*E ∨
  287025*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E ∨
  273118*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E) ∨ CompanionNR63.Paid t n₀ n₁ v E z ∨ CompanionQA63.Paid t n₀ n₁ v E z):=by
 by_cases unpaidCompanionPB188:CompanionPB188.Paid t n₀ n₁ v E z
 ·exact Or.inl unpaidCompanionPB188
 apply Or.inr
 by_cases unpaid63:CompanionPrice63.Persistent63 t n₀ n₁ v E z
 ·exact Or.inl unpaid63
 apply Or.inr
 by_cases unpaidCompanionNR63:CompanionNR63.Paid t n₀ n₁ v E z
 ·exact Or.inr (Or.inl unpaidCompanionNR63)
 by_cases unpaidCompanionQA63:CompanionQA63.Paid t n₀ n₁ v E z
 ·exact Or.inr (Or.inr unpaidCompanionQA63)
 apply Or.inl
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
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost,four63⟩:=cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases splitF with splitFA0|splitFA0
     ·rcases four63 with fourActive|fourFlat
      ·linarith only[cut,ee,fu,m11,m13,m14,m15,m16,n0,nv,obj3,obj5,parts,qa,ru,splitCA0,splitFA0,ss,yh,fourActive]
      ·linarith only[cut,ee,m10,m11,m13,m14,m15,m16,m17,n0,nv,obj6,parts,qa,ru,splitCA0,splitFA0,ss,u4,yh,fourFlat]
     ·rcases rev with revA0|revA0
      ·rcases four63 with fourActive|fourFlat
       ·linarith only[cut,ee,m10,m11,m13,m14,m15,m8,n0,nv,obj3,obj5,parts,qa,revA0,splitCA0,splitFA0,yh,fourActive]
       ·linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m17,n0,nv,obj6,parts,qa,revA0,splitCA0,splitFA0,u4,yh,fourFlat]
      ·rcases four63 with fourActive|fourFlat
       ·linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m17,n0,nv,obj3,obj5,parts,qa,revA0,splitCA0,splitFA0,yh,fourActive]
       ·linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m17,n0,nv,obj6,parts,qa,revA0,splitCA0,splitFA0,u4,yh,fourFlat]
    ·rcases four63 with fourActive|fourFlat
     ·linarith only[boost,cut,ee,fu,m11,m13,m16,m17,m9,n0,nv,obj11,obj4,parts,qa,ru,splitCA0,ss,y0,yh,fourActive]
     ·linarith only[cut,ee,fu,m11,m13,m16,m17,m9,n0,nv,obj5,parts,qa,splitCA0,splitCA1,ss,u4,yh,za,fourFlat]
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost,newEight⟩:=cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases comp with compA0|compA0
     ·linarith only[compA0,cut,ee,fu,m10,m11,m13,m14,m15,m17,m8,n0,newEight,nv,obj11,parts,ru,u2]
     ·linarith only[compA0,cut,ee,m11,m12,m13,m16,m17,m8,n0,newEight,nv,obj11,parts,qa,splitCA0,ss,u2,yh]
    ·linarith only[cut,ee,m11,m13,m16,m17,m8,m9,n0,newEight,nv,obj11,parts,splitCA0,splitCA1,ss,u2,yh]
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,cut61,boost,newHa,haU63⟩|⟨cut,boost,newHb⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases haU63 with newHaUActive|newHaUFlat
      ·linarith only[cut,cut61,ee,fu,m10,m11,m13,m14,m15,m17,m8,n0,newHaUActive,nv,obj11,parts,qa,splitCA0,u3,yh,zt]
      ·linarith only[boost,cut,ee,fu,m10,m11,m13,m14,m15,m16,m17,m29,m8,n0,newHaUFlat,obj11,obj3,parts,qa,splitCA0,ss,yh]
     ·linarith only[cut61,ee,m11,m12,m13,m15,m16,m17,m8,n0,newHa,nv,obj11,obj3,parts,qa,splitCA0,splitCA1,ss,u3,yh]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[boost,cut,ee,fu,m10,m11,m13,m14,m15,m17,m26,m8,n0,newHb,nv,obj11,parts,qa,splitCA0,u1,yh]
     ·linarith only[boost,ee,m11,m12,m13,m15,m16,m17,m8,n0,newHb,obj2,obj3,parts,qa,splitCA0,splitCA1,ss,u1,y0,yh]
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost⟩:=cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m16,m17,m29,m8,n0,nv,nz,obj7,parts,splitCA0,ss,u3,y0]
    ·apply unpaidCompanionNR63
     have p0:E+3*v≤37199:=by linarith only[cut,fu,m11,m12,m13,m16,m17,m26,m8,n0,nv,obj10,parts,splitCA0,splitCA1,ss,u0,u3,y0]
     have p1:t≤304300:=by linarith only[ee,fu,jd,m11,m12,m13,m16,m17,m29,m8,n0,n1,obj11,parts,splitCA0,ss,u2]
     have p2:2756*z+2404*(n₀+n₁)+2402*E-250*v≤1394982172:=by linarith only[cut,m11,m12,m13,m16,m17,m26,m8,n0,nv,obj10,parts,qa,splitCA0,ss,u0,y0,yh,zt]
     have p3:t+2755*z+2404*(n₀+n₁)+2402*E-250*v≤1394982173:=by linarith only[cut,m11,m12,m13,m16,m17,m26,m8,n0,nv,obj10,parts,qa,splitCA0,ss,u0,y0,yh,zt]
     have p4:282344*1000000≤1000000*t+2356255*n₀+1178006*n₁-1117213*v+120*E-87914*z:=by linarith only[boost,cut,ee,fu,m11,m12,m13,m16,m17,m8,n0,nv,parts,splitCA0,splitCA1,ss,u0,u3,y0]
     exact ⟨p0,p1,fun q hq=>CompanionNR63.cross_pass q hq t n₀ n₁ v E z n0 n1 nv ee nz p2 p3 p4⟩
  ·simp only[Cp60.supplement63] at cut
   rcases cut with ⟨cut,newEa⟩|⟨cut,cut61,boost⟩
   ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[cut,ee,fu,m10,m11,m13,m15,m16,m17,m8,m9,n0,newEa,nv,obj6,parts,ru,splitCA0,ss,u4,y0,yh]
    ·linarith only[cut,ee,fu,m11,m13,m15,m16,m17,m8,m9,n0,newEa,nv,nz,obj10,parts,ru,splitCA0,ss,u4,y0,yh]
   ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[boost,cut,ee,fu,m10,m11,m13,m16,m17,m8,n0,nv,nz,obj6,obj7,parts,ru,splitCA0,ss]
    ·rcases splitF with splitFA0|splitFA0
     ·linarith only[boost,cut,fu,m11,m13,m16,m17,m8,m9,n0,nv,nz,obj6,obj7,parts,qa,ru,splitCA0,ss,u2,yh]
     ·linarith only[boost,cut,ee,fu,m11,m13,m16,m17,m8,m9,n0,nv,nz,obj9,parts,ru,splitCA0,ss,u2,y0,yh]
  ·simp only[Cp60.supplement63] at cut
   rcases cut with cut|⟨cut,newPb⟩
   ·rcases rev with revA0|revA0
    ·linarith only[cut,m10,fu,ru,parts,za,revA0,yh,nv,m11,n0,nz,obj1,m9]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[m9,zt,nv,n0,m11,qa,n1,ee,fu,parts,splitCA0,cut,yh,m10,revA0,obj9]
     ·linarith only[obj7,fu,n0,m11,m9,m8,n1,parts,zt,cut,ee,revA0,nv,yh,qa,splitCA0]
   ·rcases rev with revA0|revA0
    ·linarith only[cut,ee,fu,m10,m11,m8,m9,n0,newPb,nv,obj10,parts,revA0,u2,u4,yh]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[cut,ee,fu,m10,m11,m13,m16,m8,m9,n0,newPb,nv,obj7,parts,revA0,splitCA0,ss,u2,u4,yh]
     ·exact unpaidCompanionPB188 (CompanionPB188.case188 ee nz zt za qa n0 n1 nv parts m8 m9 m11 m13 m16 yh fu ss obj7 obj9 obj10 u0 u2 u4 cut newPb revA0 splitCA0 splitF)
  ·rcases alt with u2|u2
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,boost⟩|⟨cut,newqb⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·apply unpaidCompanionQA63
      have p0:E+3*v≤59199:=by linarith only[boost,cut,m10,m11,m13,m15,m17,m26,m8,m9,n0,nv,obj10,parts,qa,splitCA0,u1,y0,yh]
      have p1:t≤178200:=by linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m26,m8,m9,n0,nv,obj5,parts,qa,splitCA0,u1]
      have p2:3026*z+1918*(n₀+n₁)+1916*E-760*v≤339383110:=by linarith only[cut,m10,m11,m15,m17,m26,m8,n0,nv,obj10,obj4,parts,qa,splitCA0,u1,yh]
      have p3:t+3025*z+1918*(n₀+n₁)+1916*E-760*v≤339383111:=by linarith only[cut,m10,m11,m15,m17,m26,m8,n0,nv,obj10,obj5,parts,qa,splitCA0,u1,yh]
      have p4:281392*1000000≤1000000*t+2361365*n₀+1180560*n₁-1151473*v+89*E-97145*z:=by linarith only[boost,cut,ee,m10,m11,m13,m15,m17,m26,m8,m9,n0,nv,parts,qa,splitCA0,u1,y0,yh]
      exact ⟨p0,p1,fun q hq=>CompanionQA63.cross_pass q hq t n₀ n₁ v E z n0 n1 nv ee nz p2 p3 p4⟩
     ·linarith only[m11,cut,m12,short46,splitCA1,splitCA0,n1,n0,parts,nv]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[cut,ee,m10,m11,m13,m15,m17,m26,m8,m9,n0,newqb,nv,obj11,parts,qa,splitCA0,u1,yh]
     ·linarith only[cut,ee,m11,m12,m13,m15,m17,m8,n0,n1,obj0,obj2,parts,splitCA0,splitCA1,u1,zt]
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,boost⟩|⟨cut,newqb⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·apply unpaidCompanionQA63
      have p0:E+3*v≤59199:=by linarith only[boost,cut,fu,m10,m11,m13,m14,m15,m26,m8,m9,n0,nv,obj10,parts,qa,splitCA0,u1,y0,yh]
      have p1:t≤178200:=by linarith only[cut,ee,fu,m10,m11,m13,m14,m15,m26,m8,m9,n0,nv,obj5,parts,qa,splitCA0,u1]
      have p2:3026*z+1918*(n₀+n₁)+1916*E-760*v≤339383110:=by linarith only[cut,m10,m11,m15,m17,m26,m8,n0,nv,obj10,obj4,parts,qa,splitCA0,u1,yh]
      have p3:t+3025*z+1918*(n₀+n₁)+1916*E-760*v≤339383111:=by linarith only[cut,m10,m11,m15,m17,m26,m8,n0,nv,obj10,obj5,parts,qa,splitCA0,u1,yh]
      have p4:281392*1000000≤1000000*t+2361365*n₀+1180560*n₁-1151473*v+89*E-97145*z:=by linarith only[boost,cut,ee,m10,m11,m13,m15,m17,m26,m8,m9,n0,nv,parts,qa,splitCA0,u1,y0,yh]
      exact ⟨p0,p1,fun q hq=>CompanionQA63.cross_pass q hq t n₀ n₁ v E z n0 n1 nv ee nz p2 p3 p4⟩
     ·linarith only[short46,m11,m12,nv,splitCA1,cut,n1,parts,splitCA0,n0]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[cut,ee,m10,m11,m13,m15,m17,m26,m8,m9,n0,newqb,nv,obj11,parts,qa,splitCA0,u1,yh]
     ·linarith only[cut,ee,m11,m12,m13,m15,m17,m8,n0,n1,obj0,obj2,parts,splitCA0,splitCA1,u1,zt]
  ·simp only[Cp60.supplement63] at cut
   rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[m16,m13,parts,qa,m10,ee,jd,m11,m8,yh,splitCA0,n1,ss,m9,n0,u0,obj10,y0,m26]
   ·linarith only[m11,obj10,n0,n1,splitCA1,m13,nz,u0,m12,m16,m26,splitCA0,ee,za,y0,ss,cut,parts]
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·linarith only[w,m12]
   ·linarith only[w,m9]
  simp only[Cp60.persist63] at cut
  rcases cut with cut|⟨cut,boost,new63⟩|⟨cut,boost⟩|cut
  ·linarith only[bb,cut,fu,m10,m11,m13,m15,m6,n0,n1,nv,nz,parts,short46,za]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·exact (unpaid63 (persistent_case63 t p v z n₀ n₁ a h k e c o r j u d P b Zz E
     ee nz zt n0 n1 nv parts m6 m8 m9 m10 m11 m14 m15 m26 fu obj10 m27 p7b cut boost new63 splitCA0)).elim
   ·rcases poles with polesA0|polesA0
    ·linarith only[bb,boost,ee,fu,m11,m13,m14,m15,m26,m27,m9,n0,n1,nv,obj10,p7b,parts,polesA0,splitCA0,splitCA1,ss,za]
    ·linarith only[bb,cut,ee,fu,m11,m12,m13,m14,m15,m8,m9,n0,nv,nz,obj10,p7b,parts,polesA0,qa,splitCA0,zt]
  ·rcases comp with compA0|compA0
   ·linarith only[compA0,cut,ee,fu,m11,m13,m14,m15,m26,m27,m6,m8,m9,n0,nv,obj10,p7b,paid47,parts,qa]
   ·rcases splitF with splitFA0|splitFA0
    ·linarith only[compA0,cut,ee,fu,m11,m12,m13,m14,m15,m26,m27,m6,m8,m9,n0,nv,obj10,p7b,paid47,parts,splitFA0]
    ·rcases pol with polA0|polA0
     ·apply unpaidCompanionNR63
      have p0:E+3*v≤37199:=by linarith only[bb,boost,compA0,cut,m11,m13,m14,m15,m26,m27,m8,m9,n0,nv,obj10,obj6,p7b,parts,polA0,splitFA0]
      have p1:t≤304300:=by linarith only[compA0,df,ee,m11,m13,m14,m15,m26,m27,m6,m8,m9,n0,nv,obj10,obj6,p7b,parts,polA0,splitFA0,ss]
      have p2:2756*z+2404*(n₀+n₁)+2402*E-250*v≤1394982172:=by linarith only[compA0,df,fu,m11,m13,m14,m15,m26,m27,m30,m6,m8,m9,n0,nv,obj10,p7b,parts,polA0,ss,zt]
      have p3:t+2755*z+2404*(n₀+n₁)+2402*E-250*v≤1394982173:=by linarith only[compA0,df,fu,m11,m13,m14,m15,m26,m27,m30,m6,m8,m9,n0,nv,obj10,p7b,parts,polA0,ss,zt]
      have p4:282344*1000000≤1000000*t+2356255*n₀+1178006*n₁-1117213*v+120*E-87914*z:=by linarith only[bb,boost,compA0,cut,ee,fu,m11,m13,m14,m15,m26,m27,m8,m9,n0,nv,nz,p7b,parts,polA0]
      exact ⟨p0,p1,fun q hq=>CompanionNR63.cross_pass q hq t n₀ n₁ v E z n0 n1 nv ee nz p2 p3 p4⟩
     ·rcases poles with polesA0|polesA0
      ·apply unpaidCompanionNR63
       have p0:E+3*v≤37199:=by linarith only[bb,boost,compA0,cut,m11,m13,m26,m27,m8,m9,n0,nv,obj10,obj6,p7b,parts,polA0,polesA0,splitFA0,ss]
       have p1:t≤304300:=by linarith only[bb,compA0,df,ee,m11,m13,m14,m15,m26,m8,n0,nv,obj10,obj6,p7b,parts,polA0,polesA0,splitFA0,ss]
       have p2:2756*z+2404*(n₀+n₁)+2402*E-250*v≤1394982172:=by linarith only[bb,boost,compA0,fu,m11,m12,m13,m14,m15,m26,m27,m6,m9,n0,nv,obj10,p7b,parts,polesA0,ss,za]
       have p3:t+2755*z+2404*(n₀+n₁)+2402*E-250*v≤1394982173:=by linarith only[bb,boost,compA0,fu,m11,m12,m13,m14,m15,m26,m27,m6,m9,n0,nv,obj10,p7b,parts,polesA0,ss,za]
       have p4:282344*1000000≤1000000*t+2356255*n₀+1178006*n₁-1117213*v+120*E-87914*z:=by linarith only[bb,boost,compA0,cut,ee,fu,m11,m13,m26,m27,m9,n0,nv,nz,p7b,parts,polA0,polesA0,splitFA0,ss]
       exact ⟨p0,p1,fun q hq=>CompanionNR63.cross_pass q hq t n₀ n₁ v E z n0 n1 nv ee nz p2 p3 p4⟩
      ·linarith only[bb,compA0,cut,df,ee,fu,m11,m12,m13,m14,m15,m8,m9,n0,nv,obj10,obj2,p7b,parts,polesA0,qa,ss]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[cut,ee,fu,m11,m14,m15,m27,m28,m8,m9,n0,nz,obj6,obj7,paid47,parts,splitCA0]
   ·rcases poles with branch62|branch62;{linarith only[bb,branch62,cut,ee,fu,m11,m13,m28,m8,n0,nz,obj6,obj7,paid47,parts,splitCA0,splitCA1,ss]};{linarith only[bb,branch62,cut,df,ee,fu,m11,m12,m13,m14,m15,m30,m8,n0,obj6,obj8,paid47,parts,splitCA0,splitCA1,ss]}
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
