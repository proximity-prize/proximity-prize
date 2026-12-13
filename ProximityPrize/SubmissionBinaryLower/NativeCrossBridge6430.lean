import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Project the signed companion rows.  Each derivative case has an
interpolation plan whose price is covered by its signed degree bound. -/
theorem companion_projection6430
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z : ℤ)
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
    (den : fo ≤ d+2*u)
    (branch :
      (fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v ∧
       0 ≤ 15*(k-4*v)-20*Z+3*a+6*d+2*j-z+50*p-2*n₁ ∧
        (0 ≤ 15*(k-4*v)-20*Z+4*a+7*d-2*z+48*p ∨
         0 ≤ 51*(k-4*v)-56*Z+16*a+22*d-8*z+170*p-8*n₁+3*(b-2097152) ∨
         0 ≤ 22*(k-4*v)-32*Z+7*a+14*d+3*j-4*z+81*p-6*n₁+16*y+8*(u-y) ∨
         0 ≤ k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
      (2*P+j+1 ≤ a+h ∧
       2*(1048576+o-e)+2*Z ≤ 4*k+P+d+14*p-16*v ∧ d ≤ fo ∧
       (2*(P+r) ≤ 2*y+t-4 ∨ 4*(P+r) ≤ 4*y+2*(h+t-o)-c-7) ∧
       (2097152-b-2*(fo-d) ≤ 4*Z ∨ 524288-r-u ≤ Z) ∧
       (0 ≤ 2*(k-4*v)-8*d+5*j+8*p+2*P+(b-2097152) ∨
        0 ≤ k-4*v-(1048576+o-e)+d-z+5*p+P ∨
        0 ≤ 18*(k-4*v)-8*(1048576+o-e)-10*Z+4*a+6*d-3*j-z+65*p-6*n₁))) :
    277593*1000000 ≤ 1000000*t+2550967*n₀+1275392*n₁-1189521*v-59482*z ∨
    274866*1000000 ≤ 1000000*t+2486888*n₀+1243344*n₁-1104112*v-63522*z := by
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
  rcases branch with ⟨m16,m17,gain,m20,rows⟩ | ⟨m27,m28,df,first,poles,rows⟩
  · have m18 : 3*(1048576+o-e)+18*Z+4*n₁ ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_left (4*n₁) (n₁+3*z)]
    have m19 : 3*(1048576+o-e)+18*Z+(n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_right (4*n₁) (n₁+3*z)]
    rcases rows with row|row|row|row
    · left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,m8,m11,m12,m13,m14,m15,m29,m16,m17,m18,y0,den,row,cc,fu]
      · linarith only [n0,nv,parts,m8,m11,m12,m13,m15,m29,m16,m17,m18,ss,y0,den,row,c2,p2]
    · by_cases good : 277593*1000000 ≤ 1000000*t+2550967*n₀+1275392*n₁-1189521*v-59482*z
      · exact Or.inl good
      have opp := lt_of_not_ge good
      right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,m8,m11,m13,m14,m15,m16,m17,m19,m20,y0,den,row,cc,fu,opp]
      · linarith only [n0,nv,parts,m8,m11,m12,m13,m26,m29,m16,m17,ss,y0,row,c2,p2,fu,opp]
    · right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m8,m10,m11,m13,m14,m15,m16,m17,m20,y0,den,row,cc,fu]
      · linarith only [n0,n1,nv,parts,m8,m11,m12,m13,m15,m16,m17,m20,ss,y0,den,row,c2,p2]
    · left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,zt,parts,m10,m11,m12,m13,m15,m26,m16,m17,m20,ss,y0,den,row,cc]
      · linarith only [n0,n1,nv,parts,m11,m12,m15,m26,m29,m16,m17,ss,y0,den,row,c2,p2]
  · have bb : 4*(P+r-y-t)+2*o+c+11 ≤ 0 := by
      rcases first with w|w
      · linarith only [w,m12]
      · linarith only [w,m9]
    rcases rows with nzrow|nzrow|nzrow
    · by_cases good : 277593*1000000 ≤ 1000000*t+2550967*n₀+1275392*n₁-1189521*v-59482*z
      · exact Or.inl good
      have opp := lt_of_not_ge good
      right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,m8,m9,m10,m11,m14,m15,m29,m27,m28,nzrow,cc,fu,opp]
      · rcases splitF with fa|f2
        · linarith only [n0,nv,parts,m8,m11,m12,m13,m14,m15,m29,m28,bb,nzrow,c2,p2,fu,fa,opp]
        · rcases poles with poleA|poleB
          · linarith only [n0,nv,parts,m11,m12,m13,m29,m28,df,bb,ss,nzrow,c2,p2,fu,f2,poleA,opp]
          · linarith only [n0,nv,parts,m8,m11,m12,m13,m14,m15,m29,m28,df,bb,ss,nzrow,c2,f2,poleB,opp]
    · left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,nv,parts,m8,m9,m10,m11,m13,m14,m15,m26,m27,m28,df,ss,den,nzrow,cc,fu]
      · rcases splitF with fa|f2
        · linarith only [n0,nv,parts,m11,m12,m13,m14,m15,m26,m29,m28,df,bb,ss,den,nzrow,c2,p2,fu]
        · rcases poles with poleA|poleB
          · linarith only [n0,nv,parts,m11,m12,m13,m15,m26,m29,m28,df,bb,ss,den,nzrow,c2,p2,fu,poleA]
          · linarith only [n0,nv,parts,m11,m12,m13,m14,m15,m26,m29,m28,df,bb,ss,den,nzrow,c2,p2,fu]
    · right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m8,m10,m11,m14,m15,m29,df,den,nzrow,cc,fu]
      · rcases splitF with fa|f2
        · linarith only [n0,n1,nv,parts,m8,m11,m12,m14,m15,m29,df,den,nzrow,c2,fu,fa]
        · rcases poles with poleA|poleB
          · linarith only [n0,n1,nv,parts,m11,m12,m13,m15,m29,df,ss,den,nzrow,c2,p2,fu,f2,poleA]
          · linarith only [n0,n1,nv,parts,m11,m12,m13,m14,m15,m29,df,ss,nzrow,c2,p2,fu,f2,poleB]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
