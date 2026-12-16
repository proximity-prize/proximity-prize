import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option Elab.async false

/-- Project the signed companion rows.  Each derivative case has an
interpolation plan whose price is covered by its signed degree bound. -/
theorem companion_projection6430
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z E : ℤ) (ee : 0 ≤ E)
    (nz : 0 ≤ z) (zt : z ≤ t) (za : z ≤ a) (qa : 2*o+1 ≤ a+h) (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀+n₁) (m6 : 0 ≤ u) (y0 : 0 ≤ y)
    (m8 : a ≤ t) (m9 : h+2 ≤ t) (m10 : 0 ≤ c)
    (m11 : k+c+5 ≤ 2*t) (m12 : 2*o+c+3 ≤ 2*t) (m13 : o = j+2*y)
    (m14 : 2097152-b-4*u ≤ 4*Z) (m15 : 4*u+2*d ≤ j)
    (comp : e ≤ o+t-4 ∨ e ≤ 2*o+2*c-2)
    (pol : e ≤ k ∨ e ≤ 2*a+4*r) (rev : 2*a+4*r ≤ k ∨ 2*a+4*r ≤ e)
    (quartic : b = max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
    (plane : 2*(a+r+fo-j-y) ≤ t-2 ∨ 4*(a+r+fo-j-y) ≤ 2*(a+t-o)-c-7)
    (m26 : 524288+4*v ≤ r+k+3*p)
    (m29 : 1048576+o-e+2*Z+j-2*d ≤ 3*k+10*p-12*v+a-z)
    (den : fo ≤ d+2*u) (ru : 4*r ≤ b)
    (short46 : 1000*t+1310*(2*n₀+n₁)≤301115000+1195*v)
    (branch :
      (a+h = 3*j-2*d ∧ fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v ∧
       0 ≤ 15*(k-4*v)-20*Z+3*a+6*d+2*j-z+50*p-2*n₁ ∧
       z ≤ j-d+p ∧
       (((0≤10*(k-4*v)-13*Z+3*a+4*d-2*z+33*p-4*n₁+r+v ∧
          0≤12*(k-4*v)-(1048576+o-e)-13*Z+5*a+7*d-3*j-2*z+39*p-12*n₁+y+3*r+v ∧
          0≤9*(k-4*v)-(1048576+o-e)-10*Z+2*a+4*d-j-3*z+31*p+3*v ∧
          0≤9*(k-4*v)-12*(Z)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∨
          0≤2*(k-4*v)-3*Z+a+2*d-z+8*p-n₁+2*y+(u-y+3) ∧
          0≤10*(k-4*v)-2*(1048576+o-e)-10*(Z)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
          0≤3*(k-4*v)-5*Z+2*a+4*d-2*z+13*p-2*n₁+7*y+3*(u-y+3) ∧
          0≤3*(k-4*v)-1*(1048576+o-e)-3*(Z)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∨
          0≤13*(k-4*v)-17*(Z)+4*(a)+6*(d)-2*(z)+42*(p)-4*(n₁)+1*(r) ∧
          0≤3*(k-4*v)-1*(1048576+o-e)-2*(Z)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
          0≤17*(k-4*v)-6*(1048576+o-e)+4*a-4*z+58*p+4*y+(b+4*r-4194304)+(4*r-2097152) ∧
          0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r)) ∨
         0≤3*(k-4*v)-4*(Z)+2*(a)+2*(d)-4*(z)+12*(p) ∧
          0≤18*(k-4*v)-(1048576+o-e)-6*Z+5*a+4*d-j-z+68*p-12*n₁+2*(b+4*r-4194304) ∧
          0≤9*(k-4*v)-4*(Z)+4*(a)-2*(z)+32*(p)-4*(n₁)+1*(b+4*r-4194304)+4*(E+v) ∧
          0≤21*(k-4*v)-20*(Z)+6*(a)+4*(d)+68*(p)-4*(n₁)+1*(b+4*r-4194304)) ∨
        0≤24*(k-4*v)-24*Z+6*a+8*d-z+80*p-5*n₁+b+4*r-4194304 ∧
          0≤12*(k-4*v)-1*(1048576+o-e)-6*(Z)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
          0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
          0≤9*(k-4*v)-4*(Z)+3*(a)+2*(d)-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∨
         0≤7*(k-4*v)-4*(1048576+o-e)-2*Z+2*a+4*d-3*j+25*p-3*n₁+4*y+2*(u-y) ∧ 0≤ k-4*v-2*Z+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∨
         0 ≤ k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
      (2*P+j+1 ≤ a+h ∧
       2*(1048576+o-e)+2*Z ≤ 4*k+P+d+14*p-16*v ∧ d ≤ fo ∧
       0 ≤ 6*(k-4*v)-4*(1048576+o-e)-2*Z+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
       (4*(u+y)≤ a+h-2*j+2*(fo-d) ∨ 2*d+4*(u+y)≤2*P) ∧
       (2*(P+r) ≤ 2*y+t-4 ∨ 4*(P+r) ≤ 4*y+2*(h+t-o)-c-7) ∧
       (2097152-b-2*(fo-d) ≤ 4*Z ∨ 524288-r-u ≤ Z) ∧
       0≤4*(k-4*v)-(1048576+o-e)-4*Z+a+d-z+14*p+P ∧
       (0≤2*(k-4*v)-8*d+5*j+8*p+2*P+(b-2097152) ∨
        0≤ k-4*v-(1048576+o-e)-d+j-z+5*p+P ∨
        0≤17*(k-4*v)-6*(1048576+o-e)-14*Z+3*a+7*d-2*j-z+62*p+3*P))) :
    286057*1000000 ≤ 1000000*t+2501795*n₀+1250811*n₁-1061750*v-56231*z ∨
    282679*1000000 ≤ 1000000*t+2486881*n₀+1243338*n₁-1104114*v-63521*z ∨
    267457*1000000 ≤ 1000000*t+2156902*n₀+1078262*n₁-1072722*v-131563*z+60*E ∨
    277321*1000000 ≤ 1000000*t+2418971*n₀+1209370*n₁-1148532*v-81618*z+124*E ∨
    286424*1000000 ≤ 1000000*t+2557810*n₀+1278825*n₁-1148120*v-59318*z+147*E ∨
    280374*1000000 ≤ 1000000*t+2468949*n₀+1234373*n₁-1135797*v-71136*z+141*E ∨
    286155*1000000 ≤ 1000000*t+2548253*n₀+1274035*n₁-1122040*v-57958*z+167*E ∨
    286530*1000000 ≤ 1000000*t+2557551*n₀+1278677*n₁-1131422*v-58328*z+34683*E ∨
    287092*1000000 ≤ 1000000*t+2559488*n₀+1279636*n₁-1152883*v-56308*z+54093*E ∨
    274199*1000000 ≤ 1000000*t+2355499*n₀+1177617*n₁-1136653*v-94010*z+107*E := by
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
  by_contra fail
  push Not at fail
  obtain ⟨obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9⟩:=fail
  rcases branch with ⟨yh,m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b,paid47⟩
  · have m18 : 3*(1048576+o-e)+18*Z+4*n₁ ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_left (4*n₁) (n₁+3*z)]
    have m19 : 3*(1048576+o-e)+18*Z+(n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_right (4*n₁) (n₁+3*z)]
    rcases rows with (more|⟨row,extra,plus46,row47⟩)|⟨row,extra,newpr,plus46⟩|⟨row,extra⟩|row
    · rcases more with ⟨nt0,nt1,nt2,nt3⟩|⟨nt0,nt1,nt2,nt3⟩|⟨nt0,nt1,nt2,nt3⟩
      · rcases comp with c0|c2
        · linarith
        rcases pol with p0|p2 <;> linarith
      · rcases comp with c0|c2
        · linarith
        rcases pol with p0|p2 <;> linarith
      · rcases comp with c0|c2
        · linarith
        rcases pol with p0|p2 <;> linarith
    · rcases rev with k2|e2 <;> rcases comp with c0|c2
      · linarith
      · rcases pol with p0|p2 <;> linarith
      · linarith
      · rcases pol with p0|p2 <;> linarith
    · rcases rev with k2|e2 <;> rcases comp with c0|c2
      · linarith
      · rcases pol with p0|p2 <;> linarith
      · linarith
      · rcases pol with p0|p2 <;> linarith
    · rcases splitC with cc|⟨c2,p2⟩ <;> linarith
    · rcases splitC with cc|⟨c2,p2⟩ <;> linarith
  · have bb : 4*(P+r-y-t)+2*o+c+11 ≤ 0 := by
      rcases first with w|w
      · linarith only [w,m12]
      · linarith only [w,m9]
    rcases paid47 with extra|extra|extra
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith
      · rcases splitF with fa|f2
        · linarith
        · rcases poles with poleA|poleB
          · linarith
          · rcases cross38 with nb|pb
            · linarith
            · linarith
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith
      · rcases splitF with fa|f2
        · linarith
        · rcases poles with poleA|poleB
          · linarith
          · rcases cross38 with nb|pb
            · linarith
            · linarith
    · rcases splitC with cc|⟨c2,p2⟩
      · linarith
      · rcases splitF with fa|f2
        · linarith
        · rcases poles with poleA|poleB
          · linarith
          · rcases cross38 with nb|pb
            · linarith
            · linarith

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
