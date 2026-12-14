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
    (branch :
      (fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v ∧
       0 ≤ 15*(k-4*v)-20*Z+3*a+6*d+2*j-z+50*p-2*n₁ ∧
       z ≤ j-d+p ∧
       (((0≤13*(k-4*v)-17*Z+5*a+5*d-5*z+44*p-4*n₁+r ∧ 0≤28*(k-4*v)-37*Z+7*a+12*d-3*z+90*p-4*n₁+r+2*(E+v) ∨
          0≤5*(k-4*v)-7*Z+2*a+3*d-2*z+18*p-n₁+2*y+(u-y+3) ∧ 0≤8*(k-4*v)-11*Z+2*a+5*d+29*p-4*n₁+2*y+(u-y+3) ∨
          0≤13*(k-4*v)-17*Z+5*a+5*d-5*z+44*p-4*n₁+r ∧ 0≤4*(4*(k-4*v)-2*(1048576+o-e)+a+13*p+y)+(b+4*r-4194304)) ∨
         0≤42*(k-4*v)-48*Z+12*a+16*d-5*z+136*p-3*n₁+(b+4*r-4194304) ∧ 0≤9*(k-4*v)-4*Z+3*a+2*d-z+34*p-6*n₁+(b+4*r-4194304)) ∨
        0≤24*(k-4*v)-24*Z+6*a+8*d-z+80*p-5*n₁+b+4*r-4194304 ∧ 0≤6*(k-4*v)+3*a-z+20*p-2*n₁+(b+4*r-4194304) ∨
         0 ≤ 109*(k-4*v)-6*(1048576+o-e)-146*Z+34*a+68*d+9*j-19*z+403*p-40*n₁+76*y+38*(u-y) ∧ 0≤k-4*v-2*Z+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∨
         0 ≤ k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
      (2*P+j+1 ≤ a+h ∧
       2*(1048576+o-e)+2*Z ≤ 4*k+P+d+14*p-16*v ∧ d ≤ fo ∧
       0 ≤ 6*(k-4*v)-4*(1048576+o-e)-2*Z+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
       (4*(u+y)≤a+h-2*j+2*(fo-d) ∨ 2*d+4*(u+y)≤2*P) ∧
       (2*(P+r) ≤ 2*y+t-4 ∨ 4*(P+r) ≤ 4*y+2*(h+t-o)-c-7) ∧
       (2097152-b-2*(fo-d) ≤ 4*Z ∨ 524288-r-u ≤ Z) ∧
       0≤5*(k-4*v)-2*(1048576+o-e)-4*Z+2*d+18*p+2*P)) :
    281129*1000000 ≤ 1000000*t+2501797*n₀+1250812*n₁-1061749*v-56232*z ∨
    278117*1000000 ≤ 1000000*t+2486883*n₀+1243340*n₁-1104113*v-63521*z ∨
    271757*1000000 ≤ 1000000*t+2358636*n₀+1179185*n₁-1110476*v-85757*z+136*E ∨
    274280*1000000 ≤ 1000000*t+2428972*n₀+1214369*n₁-1130926*v-76245*z+144*E ∨
    279636*1000000 ≤ 1000000*t+2509181*n₀+1254479*n₁-1106501*v-59673*z+36027*E ∨
    277568*1000000 ≤ 1000000*t+2486266*n₀+1243011*n₁-1120518*v-65614*z+29605*E ∨
    281148*1000000 ≤ 1000000*t+2548255*n₀+1274037*n₁-1122039*v-57958*z+168*E := by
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
  rcases branch with ⟨m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b⟩
  · have m18 : 3*(1048576+o-e)+18*Z+4*n₁ ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_left (4*n₁) (n₁+3*z)]
    have m19 : 3*(1048576+o-e)+18*Z+(n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_right (4*n₁) (n₁+3*z)]
    rcases rows with (more|⟨row,extra⟩)|⟨row,extra⟩|⟨row,extra⟩|row
    · rcases more with ⟨aux40,extra⟩|⟨fresh,extra⟩|⟨aux40,extra⟩
      · by_cases good2 : 271757*1000000 ≤ 1000000*t+2358636*n₀+1179185*n₁-1110476*v-85757*z+136*E
        · right; right; left; exact good2
        have op2 := lt_of_not_ge good2
        right; right; right; right; right; left
        rcases comp with c0|c2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [c0,m10]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,m29,fu,m17,ee,ru,aux40,extra,c0,op2]
        rcases pol with p0|p2
        · have cc : 2*e-2*o-2*t+7-c ≤ 0 := by linarith only [p0,m11,c2]
          linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,m29,fu,ss,m16,m17,cc,ee,aux40,extra,c2,op2]
        · linarith only [n0,nv,parts,m8,m11,m12,m13,m29,ss,m16,m17,c2,p2,ee,aux40,extra,op2]
      · by_cases good3 : 274280*1000000 ≤ 1000000*t+2428972*n₀+1214369*n₁-1130926*v-76245*z+144*E
        · right; right; right; left; exact good3
        have op3 := lt_of_not_ge good3
        right; right; right; right; right; left
        rcases splitC with cc|⟨c2,p2⟩
        · linarith only [n0,nv,parts,m6,m8,m11,m12,m13,m14,m15,den,fu,m16,m17,cc,ee,extra,fresh,op3]
        · linarith only [n0,nv,parts,y0,m8,m10,m11,m12,m13,m15,ss,m16,m17,c2,p2,ee,extra,fresh,op3]
      · by_cases good2 : 271757*1000000 ≤ 1000000*t+2358636*n₀+1179185*n₁-1110476*v-85757*z+136*E
        · right; right; left; exact good2
        have op2 := lt_of_not_ge good2
        right; right; right; left
        rcases splitC with cc|⟨c2,p2⟩
        · linarith only [n0,nv,parts,m8,m10,m11,m13,m14,m15,m29,fu,ss,m16,m17,cc,ee,ru,aux40,extra,op2]
        · linarith only [n0,nv,parts,m8,m11,m12,m13,m29,fu,ss,m16,m17,c2,p2,ee,aux40,extra,op2]
    · right; right; right; right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [zt,n0,nv,parts,m6,y0,m11,m13,m14,m15,m29,fu,ss,m18,m16,m17,cc,ee,ru,extra]
      · linarith only [zt,n0,nv,parts,m6,y0,m11,m12,m13,m15,fu,ss,m18,m16,m17,row,c2,ee,ru,extra]
    · right; right; right; right; right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,y0,m8,m11,m13,m14,m15,m29,fu,ss,m18,m16,m17,row,cc,ee,ru,extra]
      · linarith only [n0,nv,parts,y0,m8,m11,m12,m13,m29,fu,ss,m16,m17,row,c2,ee,ru,jd,extra]
    · right; right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [nz,n0,nv,parts,m8,m10,m11,m12,m14,m15,den,fu,m16,m17,row,cc,ee,extra]
      · linarith only [nz,n0,nv,parts,m8,m11,m12,m13,m15,ss,m16,m17,row,c2,p2,ee,extra]
    · right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m6,y0,m10,m11,m12,m13,m15,row,cc,jd]
      · linarith only [n0,n1,nv,parts,m6,y0,m11,m12,m15,m26,m29,ss,m16,m17,row,c2,p2]
  · have bb : 4*(P+r-y-t)+2*o+c+11 ≤ 0 := by
      rcases first with w|w
      · linarith only [w,m12]
      · linarith only [w,m9]
    right; left
    rcases splitC with cc|⟨c2,p2⟩
    · linarith only [zt,n0,nv,parts,m6,m8,m9,m10,m11,m14,m15,m29,fu,m27,cc,p7b]
    · rcases splitF with fa|f2
      · rcases cross38 with nb|pb
        · linarith only [zt,n0,nv,parts,m9,m11,m13,m14,m15,m29,fu,ss,bb,df,c2,p2,fa,nb,p7b]
        · linarith only [zt,n0,nv,parts,m8,m9,m10,m11,m14,m15,m29,ss,bb,m27,df,c2,p2,fa,pb,p7b]
      · rcases poles with poleA|poleB
        · linarith only [zt,n0,nv,parts,m10,m11,m13,m29,ss,bb,df,c2,p2,f2,poleA,p7b]
        · rcases cross38 with nb|pb
          · linarith only [zt,n0,nv,parts,m9,m10,m11,m14,m15,m29,ss,bb,m27,df,c2,p2,f2,poleB,nb,p7b]
          · linarith only [zt,n0,nv,parts,m10,m11,m29,ss,bb,df,c2,poleB,pb,p7b]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
