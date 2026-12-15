import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Project the signed companion rows.  Each derivative case has an
interpolation plan whose price is covered by its signed degree bound. -/
theorem companion_projection6430
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z E : ℤ) (ee : 0 ≤ E)
    (nz : 0 ≤ z) (zt : z ≤ t) (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀+n₁) (m6 : 0 ≤ u) (y0 : 0 ≤ y)
    (m8 : a ≤ t) (m9 : h+2 ≤ t) (m10 : 0 ≤ c)
    (m11 : k+c+5 ≤ 2*t) (m12 : 2*o+c+3 ≤ 2*t) (m13 : o = j+2*y)
    (m14 : 2097152-b-4*u ≤ 4*Z) (m15 : 4*u+2*d ≤ j)
    (comp : e ≤ o+t-4 ∨ e ≤ 2*o+2*c-2)
    (pol : e ≤ k ∨ e ≤ 2*a+4*r)
    (quartic : b = max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
    (plane : 2*(a+r+fo-j-y) ≤ t-2 ∨ 4*(a+r+fo-j-y) ≤ 2*(a+t-o)-c-7)
    (m26 : 524288+4*v ≤ r+k+3*p)
    (m29 : 1048576+o-e+2*Z+j-2*d ≤ 3*k+10*p-12*v+a-z)
    (den : fo ≤ d+2*u) (ru : 4*r ≤ b)
    (short46 : 1000*t+1310*(2*n₀+n₁)≤299825000+1195*v)
    (branch :
      (fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v ∧
       0 ≤ 15*(k-4*v)-20*Z+3*a+6*d+2*j-z+50*p-2*n₁ ∧
       z ≤ j-d+p ∧
       (((0≤10*(k-4*v)-13*Z+3*a+4*d-2*z+33*p-4*n₁+r+v ∧
          0≤16*(k-4*v)-10*(1048576+o-e)+7*(a)+8*(d)-12*(j)-2*(z)+51*(p)-16*(n₁)+3*(y)+4*(r) ∧
          0≤3*(k-4*v)-1*(1048576+o-e)-2*(Z)+1*(a)+6*(d)-3*(j)-1*(z)+10*(p)+1*(y)+2*(v) ∧
          0≤9*(k-4*v)-12*(Z)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∨
          0≤5*(k-4*v)-7*Z+2*a+3*d-2*z+18*p-n₁+2*y+(u-y+3) ∧
          0≤10*(k-4*v)-2*(1048576+o-e)-10*(Z)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
          0≤2*(k-4*v)-3*(Z)+2*(a)+2*(d)-2*(z)+9*(p)-5*(n₁)+4*(y)+2*(u-y+3)+1*(r) ∧
          0≤3*(k-4*v)-1*(1048576+o-e)-3*(Z)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∨
          0≤13*(k-4*v)-17*(Z)+4*(a)+6*(d)-2*(z)+42*(p)-4*(n₁)+1*(r) ∧
          0≤3*(k-4*v)-1*(1048576+o-e)-2*(Z)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
          0≤17*(k-4*v)-6*(1048576+o-e)+4*a-4*z+58*p+4*y+(b+4*r-4194304)+(4*r-2097152) ∧
          0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r)) ∨
         0≤3*(k-4*v)-4*(Z)+2*(a)+2*(d)-4*(z)+12*(p) ∧
          0≤9*(k-4*v)-4*Z+3*a+2*d-z+34*p-6*n₁+(b+4*r-4194304) ∧
          0≤9*(k-4*v)-4*(Z)+4*(a)-2*(z)+32*(p)-4*(n₁)+1*(b+4*r-4194304)+4*(E+v) ∧
          0≤21*(k-4*v)-20*(Z)+6*(a)+4*(d)+68*(p)-4*(n₁)+1*(b+4*r-4194304)) ∨
        0≤24*(k-4*v)-24*Z+6*a+8*d-z+80*p-5*n₁+b+4*r-4194304 ∧
          0≤12*(k-4*v)-1*(1048576+o-e)-6*(Z)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
          0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
          0≤9*(k-4*v)-4*(Z)+3*(a)+2*(d)-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∨
         0 ≤ 109*(k-4*v)-6*(1048576+o-e)-146*Z+34*a+68*d+9*j-19*z+403*p-40*n₁+76*y+38*(u-y) ∧ 0≤k-4*v-2*Z+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∨
         0 ≤ k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
      (2*P+j+1 ≤ a+h ∧
       2*(1048576+o-e)+2*Z ≤ 4*k+P+d+14*p-16*v ∧ d ≤ fo ∧
       0 ≤ 6*(k-4*v)-4*(1048576+o-e)-2*Z+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
       (4*(u+y)≤a+h-2*j+2*(fo-d) ∨ 2*d+4*(u+y)≤2*P) ∧
       (2*(P+r) ≤ 2*y+t-4 ∨ 4*(P+r) ≤ 4*y+2*(h+t-o)-c-7) ∧
       (2097152-b-2*(fo-d) ≤ 4*Z ∨ 524288-r-u ≤ Z) ∧
       0≤5*(k-4*v)-2*(1048576+o-e)-4*Z+2*d+18*p+2*P ∧
       (0≤2*(k-4*v)-8*d+5*j+8*p+2*P+(b-2097152) ∨
        0≤k-4*v-(1048576+o-e)-d+j-z+5*p+P ∨
        0≤17*(k-4*v)-6*(1048576+o-e)-14*Z+3*a+7*d-2*j-z+62*p+3*P))) :
    284650*1000000 ≤ 1000000*t+2501795*n₀+1250811*n₁-1061750*v-56231*z ∨
    281376*1000000 ≤ 1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z ∨
    266587*1000000 ≤ 1000000*t+2156902*n₀+1078262*n₁-1072722*v-131563*z+60*E ∨
    276124*1000000 ≤ 1000000*t+2418971*n₀+1209370*n₁-1148532*v-81618*z+124*E ∨
    284956*1000000 ≤ 1000000*t+2557810*n₀+1278825*n₁-1148120*v-59318*z+147*E ∨
    279085*1000000 ≤ 1000000*t+2468949*n₀+1234373*n₁-1135797*v-71136*z+141*E ∨
    284665*1000000 ≤ 1000000*t+2548253*n₀+1274035*n₁-1122040*v-57958*z+167*E ∨
    285123*1000000 ≤ 1000000*t+2557551*n₀+1278677*n₁-1131422*v-58328*z+34683*E := by
  have splitC : 2*e-2*o-2*t+7-c ≤ 0 ∨ (e ≤ 2*o+2*c-2 ∧ e ≤ 2*a+4*r) := by
    rcases comp with h1|h2
    · left; linarith only [h1,m10]
    rcases pol with q1|q2
    · left; linarith only [h2,q1,m11]
    exact Or.inr ⟨h2,q2⟩
  have splitF : b-t+a-2*c+4 ≤ 0 ∨ b ≤ 4*c-4 := by
    rw [quartic]
    rcases max_choice (t-a-4) (max (4*c-4) (h-a+2*c-2)) with w|w <;> rw [w]
    · left; linarith only [m10]
    rcases max_choice (4*c-4) (h-a+2*c-2) with w|w <;> rw [w]
    · exact Or.inr le_rfl
    · left; linarith only [m9]
  have fu : b-t+a-4*c+4 ≤ 0 := by
    rcases splitF with f|f
    · linarith only [f,m10]
    · linarith only [f,m8]
  have ss : 4*(a+r+fo-j-y-t)+2*o+c+7 ≤ 0 := by
    rcases plane with w|w
    · linarith only [w,m12]
    · linarith only [w,m8]
  rcases branch with ⟨m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b,paid47⟩
  · have m18 : 3*(1048576+o-e)+18*Z+4*n₁ ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_left (4*n₁) (n₁+3*z)]
    have m19 : 3*(1048576+o-e)+18*Z+(n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_right (4*n₁) (n₁+3*z)]
    rcases rows with (more|⟨row,extra,plus46,row47⟩)|⟨row,extra,newpr,plus46⟩|⟨row,extra⟩|row
    · rcases more with ⟨nt0,nt1,nt2,nt3⟩|⟨nt0,nt1,nt2,nt3⟩|⟨nt0,nt1,nt2,nt3⟩
      · by_cases good3 : 276124*1000000 ≤ 1000000*t+2418971*n₀+1209370*n₁-1148532*v-81618*z+124*E
        · right; right; right; left; exact good3
        have op3 := lt_of_not_ge good3
        right; right; right; right; right; left
        rcases comp with c0|c2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,fu,ss,m16,m17,ee,ru,c0,nt1,nt2,nt3,op3]
        rcases pol with p0|p2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m15,den,ss,m16,m17,ee,c2,p0,nt1,nt2,nt3,op3]
        · linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,fu,ss,m16,m17,c2,p2,ee,nt1,nt2,nt3,op3]
      · right; right; right; left
        rcases comp with c0|c2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,m29,den,fu,ss,m16,m17,ee,c0,nt0,nt1,nt2]
        rcases pol with p0|p2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
          linarith only [n0,nv,parts,m8,m11,m12,m14,m15,m29,den,fu,ss,m16,m17,ee,c2,p0,nt0,nt1,nt2]
        · linarith only [n0,nv,parts,m8,m11,m12,m13,m15,m29,ss,m16,m17,c2,p2,ee,nt0,nt1,nt2]
      · by_cases good2 : 266587*1000000 ≤ 1000000*t+2156902*n₀+1078262*n₁-1072722*v-131563*z+60*E
        · right; right; left; exact good2
        have op2 := lt_of_not_ge good2
        right; right; right; left
        rcases comp with c0|c2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,fu,ss,m16,m17,ee,ru,c0,nt1,nt2,nt3,op2]
        rcases pol with p0|p2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
          linarith only [n0,nv,parts,m8,m10,m11,m13,fu,ss,m16,m17,ee,ru,c2,p0,nt1,nt2,nt3,op2]
        · linarith only [n0,nv,parts,m11,m12,m13,m15,m29,den,fu,ss,m16,m17,c2,ee,ru,nt0,nt1,nt2,nt3]
    · by_cases good4 : 284956*1000000 ≤ 1000000*t+2557810*n₀+1278825*n₁-1148120*v-59318*z+147*E
      · right; right; right; right; left; exact good4
      have op4 := lt_of_not_ge good4
      by_cases good5 : 279085*1000000 ≤ 1000000*t+2468949*n₀+1234373*n₁-1135797*v-71136*z+141*E
      · right; right; right; right; right; left; exact good5
      have op5 := lt_of_not_ge good5
      by_cases good6 : 284665*1000000 ≤ 1000000*t+2548253*n₀+1274035*n₁-1122040*v-57958*z+167*E
      · right; right; right; right; right; right; left; exact good6
      have op6 := lt_of_not_ge good6
      right; right; right; right; right; right; right
      rcases comp with c0|c2
      · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
        linarith only [n0,nv,parts,y0,m11,m13,m14,m15,fu,ss,m16,m17,row,ru,extra,c0,plus46,op4,op5,op6]
      rcases pol with p0|p2
      · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
        linarith only [n0,nv,parts,m8,m10,m11,m13,fu,ss,m16,m17,row,cc,ru,extra,c2,plus46,row47,op5]
      · linarith only [zt,n0,nv,parts,m8,m11,m12,m13,fu,ss,m16,m17,row,c2,ru,extra,plus46,row47,op4]
    · by_cases good4 : 284956*1000000 ≤ 1000000*t+2557810*n₀+1278825*n₁-1148120*v-59318*z+147*E
      · right; right; right; right; left; exact good4
      have op4 := lt_of_not_ge good4
      by_cases good5 : 279085*1000000 ≤ 1000000*t+2468949*n₀+1234373*n₁-1135797*v-71136*z+141*E
      · right; right; right; right; right; left; exact good5
      have op5 := lt_of_not_ge good5
      right; right; right; right; right; right; left
      rcases comp with c0|c2
      · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
        linarith only [n0,nv,parts,y0,m8,m11,m13,m14,m15,fu,ss,m16,m17,ee,ru,extra,c0,newpr,plus46,op5]
      rcases pol with p0|p2
      · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
        linarith only [n0,nv,parts,y0,m8,m11,m13,m29,fu,ss,m16,m17,ee,ru,extra,c2,p0,newpr,plus46,op4]
      · linarith only [n0,nv,parts,y0,m11,m12,m13,m29,fu,ss,m16,m17,row,c2,ee,ru,extra,newpr,plus46,op4]
    · right; right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [nz,n0,nv,parts,m8,m10,m11,m12,m14,m15,den,fu,m16,m17,row,cc,ee,extra]
      · linarith only [nz,n0,nv,parts,m8,m11,m12,m13,m15,ss,m16,m17,row,c2,p2,ee,extra]
    · by_cases good1 : 281376*1000000 ≤ 1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z
      · right; left; exact good1
      have op1 := lt_of_not_ge good1
      by_cases good2 : 266587*1000000 ≤ 1000000*t+2156902*n₀+1078262*n₁-1072722*v-131563*z+60*E
      · right; right; left; exact good2
      have op2 := lt_of_not_ge good2
      right; right; right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,parts,m6,y0,m10,m11,m12,m13,m14,m15,fu,m19,m17,row,cc,ee,jd,op1,op2]
      · linarith only [n0,nv,parts,m6,y0,m11,m12,m13,m15,m29,ss,m16,m17,row,c2,p2,ee,jd,op2]
  · have bb : 4*(P+r-y-t)+2*o+c+11 ≤ 0 := by
      rcases first with w|w
      · linarith only [w,m12]
      · linarith only [w,m9]
    right; left
    rcases paid47 with extra|extra|extra
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,m8,m9,m10,m11,m14,m15,m29,fu,m27,cc,m30,p7b,extra]
      · rcases splitF with fa|f2
        · linarith only [n0,nv,parts,m8,m10,m11,m12,m13,m14,m15,m29,bb,c2,p2,fa,m30,p7b,extra]
        · rcases poles with poleA|poleB
          · linarith only [zt,n0,nv,parts,m8,m11,m12,m13,m29,ss,bb,df,c2,p2,f2,poleA,p7b,extra]
          · rcases cross38 with nb|pb
            · linarith only [zt,n0,nv,parts,m9,m10,m11,m12,m13,m29,ss,bb,c2,f2,poleB,m30,nb,p7b,ru,extra]
            · linarith only [zt,n0,nv,parts,m8,m10,m11,m13,m29,fu,bb,c2,poleB,pb,p7b,ru,extra]
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith only [zt,n0,nv,parts,m8,m9,m10,m11,m14,m15,fu,m27,cc,m30,p7b,extra]
      · rcases splitF with fa|f2
        · linarith only [zt,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,bb,m27,c2,p2,fa,m30,p7b,extra]
        · rcases poles with poleA|poleB
          · linarith only [zt,n0,nv,parts,m11,m12,m13,fu,ss,bb,c2,p2,f2,poleA,m30,p7b,extra]
          · rcases cross38 with nb|pb
            · linarith only [zt,n0,nv,parts,m9,m10,m11,m12,m15,ss,bb,m27,c2,f2,poleB,m30,nb,p7b,ru,extra]
            · linarith only [zt,n0,nv,parts,m8,m9,m10,m11,m12,bb,m27,c2,poleB,m30,pb,p7b,extra]
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith only [zt,n0,nv,parts,m8,m9,m11,m14,m15,fu,m27,cc,p7b,extra]
      · rcases splitF with fa|f2
        · linarith only [zt,n0,nv,parts,m8,m9,m11,m12,m14,m15,fu,m27,c2,fa,p7b,extra]
        · rcases poles with poleA|poleB
          · linarith only [zt,n0,nv,parts,m8,m11,m12,m13,m29,ss,bb,df,c2,p2,f2,poleA,p7b,extra]
          · rcases cross38 with nb|pb
            · linarith only [zt,n0,nv,parts,m9,m10,m11,m13,m14,m15,ss,bb,c2,p2,f2,poleB,nb,p7b,extra]
            · linarith only [zt,n0,nv,parts,m8,m10,m11,m13,m14,m15,bb,c2,f2,poleB,pb,p7b,extra]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
