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
    (den : fo ≤ d+2*u)
    (firstBudget : 4*y+2*j ≤ a+h)
    (eCap : 2*e ≤ 2*o+a+h+b)
    (branch :
      (fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v ∧
       0 ≤ 15*(k-4*v)-20*Z+3*a+6*d+2*j-z+50*p-2*n₁ ∧
       0 ≤ 9*(k-4*v)-12*Z+2*a+6*d+30*p-2*n₁ ∧
       a+h+2*d = 3*j ∧
        ((0 ≤ 33*(k-4*v)-(1048576+o-e)-42*Z+8*a+13*d-3*z+105*p+(E+v) ∧
          0 ≤ 9*(k-4*v)-12*Z+2*a+4*d+28*p ∧
          0 ≤ 3*(k-4*v)-4*Z+2*a+4*d-4*z+12*p ∧
          0 ≤ 21*(k-4*v)-28*Z+10*a+12*d-16*z+76*p+8*(E+v)) ∨
         (0 ≤ 234*(k-4*v)-260*Z+72*a+104*d-36*z+780*p-36*n₁+13*(b-2097152) ∧
          0 ≤ 6*(k-4*v)-4*Z+2*a-2*z+20*p+(b-2097152)) ∨
         (0 ≤ 109*(k-4*v)-6*(1048576+o-e)-146*Z+34*a+68*d+9*j-19*z+403*p-40*n₁+76*y+38*(u-y) ∧
          0 ≤ (k-4*v)-2*Z+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
          0 ≤ 2*(k-4*v)-8*(1048576+o-e)+12*Z+a+4*d-8*j+z+12*p-4*n₁+8*y+4*(u-y)) ∨
         (0 ≤ 109*(k-4*v)-6*(1048576+o-e)-146*Z+34*a+68*d+9*j-19*z+403*p-40*n₁+76*y+38*(u-y) ∧
          0 ≤ (k-4*v)-2*Z+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
          0 ≤ 14*(k-4*v)-6*(1048576+o-e)-8*Z+3*a+4*d-2*j-z+50*p-4*n₁) ∨
         0 ≤ k-4*v-(1048576+o-e)+d+5*p-n₁+y+0))) :
    278374*1000000 ≤ 1000000*t+2503246*n₀+1251537*n₁-1061813*v-56084*z ∨
    275525*1000000 ≤ 1000000*t+2486891*n₀+1243347*n₁-1104111*v-63522*z ∨
    279152*1000000 ≤ 1000000*t+2562169*n₀+1281003*n₁-1132148*v-57519*z+27691*E := by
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
  rcases branch with ⟨m16,m17,gain,m20,aux36,hEq,rows⟩
  · have m18 : 3*(1048576+o-e)+18*Z+4*n₁ ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_left (4*n₁) (n₁+3*z)]
    have m19 : 3*(1048576+o-e)+18*Z+(n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v := by
      linarith only [gain,le_max_right (4*n₁) (n₁+3*z)]
    rcases rows with ⟨row,aux38,even38B,exceptional⟩ | ⟨row,row38⟩ | ⟨row,qf3,qf2⟩ | ⟨row,qf3,qlog⟩ | row
    · right; right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [zt,n0,nv,parts,y0,m8,m9,m10,m11,m12,m13,m14,m15,m29,fu,m17,hEq,eCap,row,aux36,aux38,even38B,exceptional,cc,ee]
      · linarith only [zt,n0,nv,parts,y0,m8,m9,m10,m11,m12,m13,m29,ss,m16,m17,hEq,eCap,row,aux36,aux38,even38B,exceptional,c2,p2,ee]
    · right; right
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [ee,n0,nv,parts,m6,y0,m8,m11,m13,m14,m15,m26,fu,ss,m16,m17,m18,cc,row,row38,m9,m10,m12,m19,m20,m29,hEq,firstBudget,eCap,aux36,zt]
      · linarith only [ee,zt,n0,nv,parts,y0,m11,m13,m29,fu,ss,m16,m17,aux36,c2,p2,row,row38,m6,m8,m9,m10,m12,m14,m15,m18,m19,m20,m26,hEq,firstBudget,eCap]
    · right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m8,m10,m11,m14,m15,den,fu,m16,cc,row,qf3,qf2]
      · linarith only [n0,n1,nv,parts,m8,m11,m12,m13,m15,ss,m16,c2,p2,row,qf3,qf2]
    · right; left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m8,m10,m11,m12,m13,m14,m15,fu,cc,qf3,qlog]
      · linarith only [n0,n1,nv,parts,m8,m11,m12,m13,m15,m26,ss,m16,m17,c2,p2,qf3,qlog]
    · left
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [n0,n1,nv,parts,m6,m8,m10,m11,m12,m14,m15,m29,den,fu,m16,m17,row,cc]
      · linarith only [n0,n1,nv,parts,m6,y0,m11,m12,m15,m26,m29,ss,m16,m17,row,c2,p2]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
