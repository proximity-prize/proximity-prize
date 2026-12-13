import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Project the signed companion rows. The variable b encodes four times the fourth bound.
The branches share a single threshold, with no deficit or exceptional-count term. -/
theorem companion_projection6430
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z : ℤ)
    (nz : 0 ≤ z) (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀+n₁) (m6 : 0 ≤ u)
    (m8 : a ≤ t) (m9 : h+2 ≤ t) (m10 : 0 ≤ c)
    (m11 : k+c+5 ≤ 2*t) (m12 : 2*o+c+3 ≤ 2*t) (m13 : o = j+2*y)
    (m14 : 2097152-b-4*u ≤ 4*Z) (m15 : 4*u+2*d ≤ j)
    (comp : e ≤ o+t-4 ∨ e ≤ 2*o+2*c-2)
    (pol : e ≤ k ∨ e ≤ 2*a+4*r)
    (quartic : b = max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
    (plane : 2*(a+r+fo-j-y) ≤ t-2 ∨ 4*(a+r+fo-j-y) ≤ 2*(a+t-o)-c-7)
    (branch :
      (fo = d+2*y ∧ 2*(524288+j+y)-e ≤ 2*Z ∧
       3*(1048576+o-e)+18*Z+max (4*n₁) (n₁+3*z) ≤ 18*k+4*a+6*d+60*p-72*v) ∨
      (524288+4*v ≤ r+k+3*p ∧ 2*P+j+1 ≤ a+h ∧
       2*(1048576+o-e)+2*Z ≤ 4*k+P+d+14*p-16*v ∧
       1048576+o-e+2*Z+j-2*d ≤ 3*k+10*p-12*v+a-z ∧ d ≤ fo ∧
       (2*(P+r) ≤ 2*y+t-4 ∨ 4*(P+r) ≤ 4*y+2*(h+t-o)-c-7))) :
    273144*10000 ≤ 10000*t+25547*n₀+12777*n₁-11410*v-593*z := by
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
  rcases branch with ⟨m16,m17,m18⟩ | ⟨m26,m27,m28,m29,df,first⟩
  · let gain := max (4*n₁) (n₁+3*z)
    have low : 12583035+gain ≤ 46*t+60*p-72*v := by
      dsimp only [gain]
      rcases splitC with cc|⟨c2,p2⟩
      · linarith only [m8,m10,m11,m13,m14,m15,m17,m18,fu,cc]
      · linarith only [m8,m11,m12,m13,m16,m17,m18,c2,p2,ss]
    have g₁ : 4*n₁ ≤ gain := le_max_left _ _
    have g₂ : n₁+3*z ≤ gain := le_max_right _ _
    have gc : 12722*n₁+27278*z ≤ 10000*gain := by linarith only [g₁,g₂]
    linarith only [low,gc,parts,n0,n1,nv,nz]
  · rcases splitC with cc|⟨c2,p2⟩
    · have low : 46137793+10*z ≤ 168*t+212*p-248*v := by
        linarith only [m6,m8,m9,m10,m11,m14,m15,m27,m28,m29,fu,cc]
      linarith only [low,parts,n0,n1,nv,nz]
    have aa : 4*(a+r+d-j-y-t)+2*o+c+7 ≤ 0 := by linarith only [ss,df]
    rcases splitF with fa|f2
    · have low : 92275596+20*z ≤ 336*t+424*p-496*v := by
        linarith only [m9,m10,m11,m12,m13,m14,m15,m27,m28,m29,fa,c2,p2,aa]
      linarith only [low,parts,n0,n1,nv,nz]
    have bb : 4*(P+r-y-t)+2*o+c+11 ≤ 0 := by
      rcases first with w|w
      · linarith only [w,m12]
      · linarith only [w,m9]
    have low : 192939906+42*z ≤ 706*t+900*p-1064*v := by
      linarith only [m8,m11,m12,m13,m14,m15,m26,m28,m29,f2,c2,p2,aa,bb]
    linarith only [low,parts,n0,n1,nv,nz]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
