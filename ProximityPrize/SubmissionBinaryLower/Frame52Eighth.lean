import Mathlib.Tactic
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame528 {o g a y m k l R T d pole₀ π₀ zd i e b H : ℤ}
    (s0 : o = 2*d+y)
    (s4 : i ≤ e)
    (s7 : H+i ≤ 1)
    (s9 : y ≥ 0)
    (s15 : (a%2) ≤ 1)
    (s16 : (a%2) ≤ a)
    (s17 : (a%2) ≤ d+y+i)
    (s21 : 2*o+y-a ≥ -i)
    (s23 : l ≤ 2*pole₀-o)
    (s24 : zd ≥ 0)
    (s25 : 4*R ≥ -m-2*i-2*a)
    (s26 : T+k+3*i ≥ 0)
    (s28 : 4*T ≥ -π₀-1)
    (s29 : 4*R ≥ -π₀-1+e)
    (s32 : 17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H ≥ 0)
    (s34 : 10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H ≥ 0)
    (s35 : 12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H ≥ 0)
    (s37 : π₀ ≤ 2*m+a+3*i ∨ π₀ ≤ 4*m+4*i-e)
    (s38 : pole₀ ≤ 0 ∨ pole₀ ≤ -zd-R ∨ pole₀ ≤ -g-T)
    (s41 : m = 0 ∨ k ≥ m-2*i+b)
    (s43 : pole₀ ≤ 0 ∨ l = 2*pole₀-o)
    (s44 : 2*R ≥ 2*d+2*y-2*g-2*a ∨ 4*R ≥ 2*y-8*g-2*a+m-2)
    (s47 : i = 0 ∧ b = 0 ∨ i = 1 ∧ b = 0 ∨ i = 1 ∧ b = 1)
    (s51 : k = -2*i ∨ k ≥ 2-2*i)
    (s59 : e = 0 ∨ g = 0 ∧ y = 0 ∨ g ≥ 1 ∧ y = 1)
    (s62 : (a%2) = 1 ∨ k = 0 ∨ k ≥ 4)
    (s64 : 2*(o+2*g) ≥ 3*m ∨ 2*R = o+2*g-m-i-a)
    (s127 : l-y ≤ 0 ∨ l-y ≥ 2)
    (s134 : a-(a%2) ≤ 2 ∨ a-(a%2) ≥ 4)
    (s181 : o+2*g-l-2*a-4*R ≤ 0 ∨ o+2*g-l-2*a-4*R ≥ 8)
    (s199 : R-T ≤ 0 ∨ R-T ≥ 8) :
    0 ≤ 7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R := by
  by_contra! hneg
  have hc : 7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R ≤ -1 := by clear * - hneg; omega
  rcases s47 with s47 | s47 | s47
  · rcases s41 with s41 | s41
    · rcases s51 with s51 | s51
      · rcases s134 with s134 | s134
        · linarith only [hc, s0, s7, s9, s17, s21, s23, s25, s34, s41, s47, s51, s134]
        · linarith only [hc, s0, s7, s9, s15, s21, s23, s25, s34, s41, s47, s51, s134]
      · linarith only [hc, s0, s7, s9, s15, s17, s21, s23, s25, s34, s41, s47, s51]
    · rcases s134 with s134 | s134
      · linarith only [hc, s0, s7, s9, s17, s21, s23, s25, s34, s41, s47, s134]
      · linarith only [hc, s0, s7, s9, s15, s21, s23, s25, s34, s41, s47, s134]
  · rcases s41 with s41 | s41
    · rcases s51 with s51 | s51
      · linarith only [hc, s0, s7, s9, s15, s16, s21, s23, s25, s34, s41, s47, s51]
      · linarith only [hc, s0, s7, s9, s15, s16, s21, s23, s25, s34, s41, s47, s51]
    · linarith only [hc, s0, s7, s9, s15, s16, s21, s23, s25, s34, s41, s47]
  · rcases s51 with s51 | s51
    · rcases s62 with s62 | s62 | s62
      · rcases s38 with s38 | s38 | s38
        · rcases s59 with s59 | s59 | s59
          · linarith only [hc, s4, s47, s59]
          · rcases s41 with s41 | s41
            · linarith only [hc, s16, s21, s23, s25, s38, s41, s47, s51, s59, s62]
            · linarith only [hc, s16, s21, s23, s25, s38, s41, s47, s51, s59, s62]
          · rcases s41 with s41 | s41
            · linarith only [hc, s16, s21, s23, s25, s38, s41, s47, s51, s59, s62]
            · linarith only [hc, s16, s21, s23, s25, s38, s41, s47, s51, s59, s62]
        · rcases s41 with s41 | s41
          · rcases s37 with s37 | s37
            · rcases s127 with s127 | s127
              · linarith only [hc, s0, s4, s7, s15, s21, s23, s25, s29, s35, s37, s38, s41, s47, s51, s127]
              · linarith only [hc, s0, s7, s9, s21, s23, s32, s38, s47, s51, s62, s127]
            · rcases s127 with s127 | s127
              · linarith only [hc, s0, s4, s7, s15, s21, s23, s25, s29, s35, s37, s38, s41, s47, s51, s127]
              · linarith only [hc, s0, s7, s9, s21, s23, s32, s38, s47, s51, s62, s127]
          · rcases s127 with s127 | s127
            · linarith only [hc, s0, s7, s15, s23, s25, s32, s35, s38, s41, s47, s51, s127]
            · linarith only [hc, s0, s7, s9, s21, s23, s32, s38, s47, s51, s62, s127]
        · rcases s59 with s59 | s59 | s59
          · linarith only [hc, s4, s47, s59]
          · rcases s181 with s181 | s181
            · rcases s43 with s43 | s43
              · linarith only [hc, s16, s21, s23, s43, s47, s51, s59, s62, s181]
              · rcases s199 with s199 | s199
                · rcases s127 with s127 | s127
                  · linarith only [hc, s15, s38, s43, s47, s51, s59, s127, s181, s199]
                  · linarith only [hc, s0, s7, s9, s21, s23, s26, s34, s38, s47, s51, s59, s62, s127, s199]
                · linarith only [hc, s16, s21, s23, s26, s38, s47, s51, s59, s62, s199]
            · rcases s41 with s41 | s41
              · linarith only [hc, s15, s16, s23, s25, s26, s38, s41, s47, s59, s181]
              · linarith only [hc, s15, s16, s23, s25, s26, s38, s41, s47, s51, s59, s181]
          · rcases s41 with s41 | s41
            · linarith only [hc, s16, s21, s23, s25, s26, s38, s41, s47, s51, s59, s62]
            · linarith only [hc, s16, s21, s23, s25, s26, s38, s41, s47, s51, s59, s62]
      · linarith only [hc, s47, s51, s62]
      · linarith only [hc, s47, s51, s62]
    · rcases s38 with s38 | s38 | s38
      · rcases s41 with s41 | s41
        · linarith only [hc, s0, s7, s16, s21, s23, s25, s34, s38, s41, s47, s51]
        · linarith only [hc, s0, s7, s16, s21, s23, s25, s34, s38, s41, s47, s51]
      · rcases s37 with s37 | s37
        · rcases s41 with s41 | s41
          · linarith only [hc, s0, s4, s7, s9, s15, s21, s23, s24, s29, s35, s37, s38, s41, s47, s51]
          · linarith only [hc, s0, s4, s7, s9, s15, s21, s23, s24, s29, s35, s37, s38, s41, s47, s51]
        · rcases s41 with s41 | s41
          · linarith only [hc, s0, s4, s7, s9, s15, s21, s23, s24, s29, s35, s37, s38, s41, s47, s51]
          · linarith only [hc, s0, s4, s7, s9, s15, s21, s23, s24, s29, s35, s37, s38, s41, s47, s51]
      · rcases s37 with s37 | s37
        · rcases s59 with s59 | s59 | s59
          · linarith only [hc, s4, s47, s59]
          · rcases s41 with s41 | s41
            · rcases s64 with s64 | s64
              · linarith only [hc, s15, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
              · linarith only [hc, s15, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
            · rcases s64 with s64 | s64
              · linarith only [hc, s15, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
              · linarith only [hc, s15, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
          · rcases s41 with s41 | s41
            · linarith only [hc, s15, s16, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59]
            · linarith only [hc, s15, s16, s21, s23, s25, s28, s37, s38, s41, s47, s51, s59]
        · rcases s64 with s64 | s64
          · rcases s199 with s199 | s199
            · rcases s41 with s41 | s41
              · rcases s44 with s44 | s44
                · linarith only [hc, s0, s4, s7, s9, s15, s23, s29, s34, s37, s38, s41, s44, s47, s51, s64, s199]
                · linarith only [hc, s4, s9, s15, s16, s23, s29, s37, s38, s41, s44, s47, s51, s64, s199]
              · rcases s44 with s44 | s44
                · linarith only [hc, s0, s4, s7, s9, s15, s23, s29, s34, s37, s38, s41, s44, s47, s51, s64, s199]
                · linarith only [hc, s4, s9, s15, s16, s23, s29, s37, s38, s41, s44, s47, s51, s64, s199]
            · rcases s41 with s41 | s41
              · linarith only [hc, s0, s4, s7, s9, s15, s16, s23, s28, s34, s37, s38, s41, s47, s51, s64, s199]
              · linarith only [hc, s0, s4, s7, s9, s15, s16, s23, s28, s34, s37, s38, s41, s47, s51, s64, s199]
          · rcases s59 with s59 | s59 | s59
            · linarith only [hc, s4, s47, s59]
            · rcases s41 with s41 | s41
              · linarith only [hc, s4, s15, s16, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
              · rcases s44 with s44 | s44
                · linarith only [hc, s0, s4, s9, s15, s23, s25, s28, s37, s38, s41, s44, s47, s51, s59, s64]
                · linarith only [hc, s4, s9, s15, s16, s23, s28, s37, s38, s41, s44, s47, s51, s59, s64]
            · rcases s41 with s41 | s41
              · linarith only [hc, s4, s15, s16, s23, s25, s28, s37, s38, s41, s47, s51, s59, s64]
              · rcases s44 with s44 | s44
                · linarith only [hc, s0, s4, s15, s16, s23, s25, s28, s37, s38, s41, s44, s47, s59, s64]
                · linarith only [hc, s4, s15, s16, s23, s25, s28, s37, s38, s41, s44, s47, s59, s64]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
