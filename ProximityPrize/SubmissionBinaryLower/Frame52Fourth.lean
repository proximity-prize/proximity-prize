import Mathlib.Tactic
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame524 {o g a y m k l R T d pole₀ π₀ zd i e b v H : ℤ}
    (s0 : o = 2*d+y)
    (s4 : i ≤ e)
    (s6 : H ≥ 0)
    (s9 : y ≥ 0)
    (s10 : y ≤ 1)
    (s13 : a ≥ 0)
    (s15 : (a%2) ≤ 1)
    (s16 : (a%2) ≤ a)
    (s17 : (a%2) ≤ d+y+i)
    (s19 : 2*(o+2*g) ≥ m)
    (s20 : k ≥ m-2*i)
    (s23 : l ≤ 2*pole₀-o)
    (s24 : zd ≥ 0)
    (s25 : 4*R ≥ -m-2*i-2*a)
    (s26 : T+k+3*i ≥ 0)
    (s27 : 4*pole₀ ≤ π₀+1-y)
    (s28 : 4*T ≥ -π₀-1)
    (s29 : 4*R ≥ -π₀-1+e)
    (s31 : 9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H ≥ 0)
    (s32 : 17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H ≥ 0)
    (s33 : 9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H ≥ 0)
    (s35 : 12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H ≥ 0)
    (s36 : v = R+T-4 ∨ v = R+T)
    (s37 : π₀ ≤ 2*m+a+3*i ∨ π₀ ≤ 4*m+4*i-e)
    (s38 : pole₀ ≤ 0 ∨ pole₀ ≤ -zd-R ∨ pole₀ ≤ -g-T)
    (s44 : 2*R ≥ 2*d+2*y-2*g-2*a ∨ 4*R ≥ 2*y-8*g-2*a+m-2)
    (s47 : i = 0 ∧ b = 0 ∨ i = 1 ∧ b = 0 ∨ i = 1 ∧ b = 1)
    (s60 : k+2*i ≥ 4 ∨ k+2*i = 2 ∨ k+2*i = 0)
    (s85 : pole₀ ≤ 0 ∨ pole₀ ≥ 1)
    (s111 : d ≤ 2 ∨ d ≥ 3)
    (s121 : zd ≤ 0 ∨ zd ≥ 1)
    (s181 : o+2*g-l-2*a-4*R ≤ 0 ∨ o+2*g-l-2*a-4*R ≥ 8)
    (s192 : o-l+2*zd-2*a-4*R ≤ -8 ∨ o-l+2*zd-2*a-4*R ≥ 0)
    (s198 : v-2*T ≤ -8 ∨ v-2*T ≥ 0)
    (s199 : v-2*T ≤ 0 ∨ v-2*T ≥ 8) :
    0 ≤ 10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H := by
  by_contra! hneg
  have hc : 10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H ≤ -1 := by clear * - hneg; omega
  rcases s199 with s199 | s199
  · rcases s36 with s36 | s36
    · rcases s198 with s198 | s198
      · rcases s60 with s60 | s60 | s60
        · rcases s47 with s47 | s47 | s47
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
        · rcases s47 with s47 | s47 | s47
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
        · rcases s47 with s47 | s47 | s47
          · rcases s37 with s37 | s37
            · rcases s85 with s85 | s85
              · linarith only [hc, s0, s4, s6, s10, s20, s23, s24, s29, s31, s32, s35, s36, s37, s47, s60, s85, s198]
              · linarith only [hc, s0, s4, s10, s20, s23, s24, s27, s29, s31, s33, s36, s37, s47, s60, s85, s198]
            · linarith only [hc, s0, s4, s6, s10, s20, s23, s24, s25, s29, s31, s33, s35, s36, s37, s47, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
          · rcases s37 with s37 | s37
            · linarith only [hc, s4, s15, s20, s23, s24, s29, s32, s36, s37, s47, s60, s198]
            · linarith only [hc, s4, s15, s20, s23, s24, s25, s29, s32, s36, s37, s47, s60, s198]
      · rcases s38 with s38 | s38 | s38
        · rcases s47 with s47 | s47 | s47
          · linarith only [hc, s0, s6, s10, s13, s17, s23, s24, s26, s31, s32, s35, s38, s47, s198]
          · linarith only [hc, s0, s6, s10, s13, s17, s23, s24, s26, s31, s32, s35, s38, s47, s198]
          · linarith only [hc, s0, s6, s10, s13, s17, s23, s24, s26, s31, s32, s35, s38, s47, s198]
        · linarith only [hc, s0, s6, s10, s13, s15, s17, s20, s23, s24, s25, s26, s32, s35, s36, s38, s198]
        · rcases s37 with s37 | s37
          · linarith only [hc, s0, s6, s10, s13, s15, s20, s23, s24, s26, s28, s31, s32, s35, s37, s198]
          · rcases s60 with s60 | s60 | s60
            · rcases s192 with s192 | s192
              · rcases s47 with s47 | s47 | s47
                · linarith only [hc, s0, s4, s6, s10, s15, s19, s23, s24, s26, s28, s33, s36, s37, s38, s47, s60, s192, s199]
                · linarith only [hc, s0, s4, s6, s10, s15, s19, s23, s24, s26, s28, s33, s36, s37, s38, s47, s60, s192, s199]
                · linarith only [hc, s0, s4, s6, s10, s15, s19, s23, s24, s25, s26, s28, s32, s35, s36, s37, s38, s47, s198]
              · rcases s47 with s47 | s47 | s47
                · rcases s44 with s44 | s44
                  · linarith only [hc, s0, s6, s15, s20, s23, s25, s26, s31, s38, s44, s47, s192, s198]
                  · rcases s181 with s181 | s181
                    · rcases s111 with s111 | s111
                      · rcases s121 with s121 | s121
                        · linarith only [hc, s0, s4, s6, s16, s23, s28, s33, s36, s37, s44, s47, s60, s111, s121, s181, s192]
                        · linarith only [hc, s0, s4, s6, s16, s23, s26, s28, s32, s33, s36, s37, s44, s47, s121, s181, s192, s198]
                      · linarith only [hc, s0, s4, s9, s23, s24, s26, s27, s31, s36, s37, s38, s44, s47, s60, s111, s181, s199]
                    · linarith only [hc, s0, s4, s6, s10, s16, s23, s24, s25, s26, s28, s36, s37, s38, s44, s47, s60, s181]
                · rcases s44 with s44 | s44
                  · linarith only [hc, s0, s6, s15, s20, s23, s25, s26, s31, s38, s44, s47, s192, s198]
                  · rcases s121 with s121 | s121
                    · rcases s181 with s181 | s181
                      · linarith only [hc, s0, s4, s6, s9, s15, s20, s23, s28, s36, s37, s38, s44, s47, s60, s121, s181, s192, s199]
                      · linarith only [hc, s0, s4, s6, s10, s15, s20, s23, s24, s25, s28, s35, s36, s37, s38, s44, s47, s60, s181]
                    · linarith only [hc, s0, s4, s6, s10, s15, s16, s20, s23, s28, s35, s36, s37, s38, s44, s47, s121, s192, s198]
                · linarith only [hc, s0, s4, s6, s10, s15, s19, s23, s24, s25, s26, s27, s32, s35, s36, s37, s38, s47, s198]
            · rcases s47 with s47 | s47 | s47
              · rcases s192 with s192 | s192
                · linarith only [hc, s0, s6, s10, s13, s15, s23, s24, s26, s33, s36, s47, s60, s192, s198]
                · linarith only [hc, s0, s4, s6, s10, s13, s15, s20, s23, s24, s26, s27, s36, s37, s47, s60, s192, s198]
              · rcases s192 with s192 | s192
                · linarith only [hc, s0, s6, s10, s13, s15, s23, s24, s26, s33, s36, s47, s60, s192, s198]
                · linarith only [hc, s0, s4, s6, s10, s13, s15, s20, s23, s24, s26, s27, s36, s37, s47, s60, s192, s198]
              · linarith only [hc, s0, s4, s6, s10, s15, s19, s20, s23, s24, s26, s27, s35, s36, s37, s38, s47, s60, s198]
            · linarith only [hc, s16, s23, s24, s26, s32, s60, s198]
    · rcases s47 with s47 | s47 | s47
      · rcases s60 with s60 | s60 | s60
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
      · rcases s60 with s60 | s60 | s60
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
      · rcases s60 with s60 | s60 | s60
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
        · linarith only [hc, s15, s20, s23, s24, s25, s26, s32, s36, s47, s60]
  · rcases s36 with s36 | s36
    · linarith only [hc, s0, s6, s10, s16, s20, s23, s24, s25, s26, s31, s32, s35, s36, s199]
    · linarith only [hc, s0, s6, s10, s16, s20, s23, s24, s25, s26, s31, s32, s35, s36, s199]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
