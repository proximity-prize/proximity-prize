import Mathlib.Tactic
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 8000000 in
theorem frame521 {o g a y m k l R T d pole₀ π₀ zd i e b v H : ℤ}
    (s0 : o = 2*d+y)
    (s1 : i ≥ 0)
    (s2 : b ≤ i)
    (s4 : i ≤ e)
    (s6 : H ≥ 0)
    (s7 : H+i ≤ 1)
    (s11 : g ≥ 0)
    (s21 : 2*o+y-a ≥ -i)
    (s23 : l ≤ 2*pole₀-o)
    (s25 : 4*R ≥ -m-2*i-2*a)
    (s26 : T+k+3*i ≥ 0)
    (s28 : 4*T ≥ -π₀-1)
    (s31 : 2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v ≥ 0)
    (s32 : 10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H ≥ 0)
    (s33 : 3*k-l-3*pole₀+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v ≥ 0)
    (s34 : 3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v ≥ 0)
    (s36 : π₀ ≤ 2*m+a+3*i ∨ π₀ ≤ 4*m+4*i-e)
    (s37 : pole₀ ≤ 0 ∨ pole₀ ≤ -zd-R ∨ pole₀ ≤ -g-T)
    (s43 : 2*R ≥ 2*d+2*y-2*g-2*a ∨ 4*R ≥ 2*y-8*g-2*a+m-2)
    (s44 : (a%2) = 0 ∨ (a%2) = 1)
    (s45 : y = 0 ∨ y = 1)
    (s52 : (a%2) = 1 ∨ a = 0 ∨ a ≥ 2)
    (s53 : d = -1 ∨ d = 0 ∨ d ≥ 1)
    (s55 : zd = 0 ∨ zd ≥ 1)
    (s61 : (a%2) = 1 ∨ k = 0 ∨ k ≥ 4)
    (s63 : 2*(o+2*g) ≥ 3*m ∨ 2*R = o+2*g-m-i-a)
    (s70 : k = m-2*i ∨ k ≥ m-2*i+1)
    (s73 : b = 0 ∨ m = 0 ∨ k ≥ m-2*i+1)
    (s74 : g-zd = v ∨ g-zd = v+2)
    (s78 : R-T-3*v ≤ 4 ∨ R-T-3*v ≥ 8)
    (s79 : v ≤ -4 ∨ v ≥ 0)
    (s80 : k+2*(a%2)-4*v ≤ 12 ∨ k+2*(a%2)-4*v ≥ 16)
    (s82 : pole₀-3*v ≤ 12 ∨ pole₀-3*v ≥ 13) :
    0 ≤ 10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v := by
  rcases s70 with s70 | s70
  · rcases s73 with s73 | s73 | s73
    · rcases s37 with s37 | s37 | s37
      · rcases s44 with s44 | s44
        · rcases s61 with s61 | s61 | s61
          · clear * - s44 s61; omega
          · clear * - s0 s1 s11 s21 s23 s31 s34 s37 s44 s45 s61 s73 s74 s79; omega
          · clear * - s0 s1 s11 s21 s23 s31 s34 s37 s44 s45 s61 s73 s74; omega
        · rcases s45 with s45 | s45
          · clear * - s0 s1 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s73 s74 s79; omega
          · clear * - s0 s1 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s73 s74 s79; omega
      · rcases s53 with s53 | s53 | s53
        · clear * - s0 s6 s7 s21 s23 s31 s44 s45 s53 s73; omega
        · clear * - s1 s7 s11 s23 s25 s31 s32 s37 s53 s55 s70 s73 s74 s79; omega
        · clear * - s1 s7 s11 s23 s25 s31 s32 s37 s53 s55 s70 s73 s74 s79; omega
      · rcases s55 with s55 | s55
        · rcases s63 with s63 | s63
          · clear * - s0 s1 s7 s11 s23 s26 s31 s32 s34 s37 s44 s45 s55 s63 s70 s73; omega
          · rcases s43 with s43 | s43
            · rcases s44 with s44 | s44
              · clear * - s0 s1 s23 s25 s26 s34 s37 s43 s44 s45 s55 s63 s70 s73 s74 s78; omega
              · clear * - s0 s1 s23 s25 s26 s33 s34 s37 s43 s44 s45 s55 s63 s70 s73 s74 s78; omega
            · clear * - s0 s1 s7 s23 s26 s31 s32 s34 s37 s43 s44 s55 s63 s70 s73; omega
        · rcases s44 with s44 | s44
          · rcases s74 with s74 | s74
            · rcases s63 with s63 | s63
              · clear * - s0 s1 s7 s11 s23 s31 s32 s44 s45 s53 s55 s63 s70 s73 s74; omega
              · clear * - s0 s1 s7 s23 s25 s31 s32 s43 s44 s53 s55 s63 s70 s73 s74; omega
            · rcases s82 with s82 | s82
              · rcases s45 with s45 | s45
                · clear * - s0 s1 s21 s23 s26 s33 s37 s44 s45 s55 s73 s74 s80 s82; omega
                · rcases s53 with s53 | s53 | s53
                  · clear * - s0 s7 s21 s23 s31 s32 s33 s44 s45 s53 s73; omega
                  · clear * - s0 s1 s7 s23 s26 s31 s32 s33 s37 s44 s45 s52 s53 s55 s73 s74 s80 s82; omega
                  · clear * - s0 s1 s7 s23 s26 s31 s32 s33 s37 s44 s45 s53 s55 s73 s74 s80 s82; omega
              · rcases s43 with s43 | s43
                · clear * - s0 s1 s7 s11 s21 s23 s26 s31 s32 s37 s43 s44 s45 s52 s55 s63 s70 s73 s74 s82; omega
                · clear * - s0 s1 s7 s11 s23 s31 s32 s43 s44 s45 s52 s63 s70 s73 s74 s82; omega
          · rcases s53 with s53 | s53 | s53
            · clear * - s0 s1 s7 s21 s23 s32 s33 s44 s45 s53 s73; omega
            · clear * - s0 s1 s7 s21 s23 s32 s33 s44 s45 s53 s73; omega
            · clear * - s0 s1 s7 s11 s21 s23 s25 s26 s32 s33 s37 s43 s44 s45 s53 s55 s63 s70 s73 s74; omega
    · rcases s61 with s61 | s61 | s61
      · clear * - s0 s2 s6 s7 s11 s21 s23 s31 s32 s45 s55 s61 s70 s73 s74 s79; omega
      · rcases s79 with s79 | s79
        · rcases s52 with s52 | s52 | s52
          · clear * - s0 s2 s7 s11 s21 s23 s31 s32 s45 s52 s61 s70 s73 s74 s79; omega
          · clear * - s2 s7 s11 s23 s31 s32 s44 s52 s61 s70 s73 s74 s79; omega
          · clear * - s0 s2 s7 s11 s21 s23 s31 s32 s45 s52 s61 s70 s73 s74 s79; omega
        · rcases s52 with s52 | s52 | s52
          · clear * - s0 s2 s7 s21 s23 s31 s32 s45 s52 s55 s61 s70 s73 s79; omega
          · clear * - s2 s7 s23 s31 s32 s44 s52 s55 s61 s70 s73 s79; omega
          · clear * - s0 s2 s7 s21 s23 s31 s32 s45 s52 s55 s61 s70 s73 s79; omega
      · clear * - s1 s61 s70 s73; omega
    · clear * - s70 s73; omega
  · rcases s37 with s37 | s37 | s37
    · rcases s44 with s44 | s44
      · rcases s52 with s52 | s52 | s52
        · clear * - s44 s52; omega
        · clear * - s1 s2 s11 s23 s31 s34 s37 s44 s52 s61 s74; omega
        · clear * - s0 s1 s2 s11 s21 s23 s34 s37 s44 s45 s52 s61 s74; omega
      · rcases s74 with s74 | s74
        · clear * - s0 s2 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s53 s74; omega
        · clear * - s0 s2 s6 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s74 s79; omega
    · rcases s53 with s53 | s53 | s53
      · rcases s44 with s44 | s44
        · clear * - s0 s2 s21 s23 s25 s31 s34 s37 s44 s45 s53 s55 s61 s70; omega
        · clear * - s0 s2 s6 s7 s21 s23 s31 s44 s45 s53; omega
      · clear * - s1 s2 s7 s11 s23 s25 s32 s34 s37 s53 s55 s70 s74 s79; omega
      · clear * - s1 s2 s7 s11 s23 s25 s32 s34 s37 s53 s55 s70 s74 s79; omega
    · rcases s36 with s36 | s36
      · rcases s45 with s45 | s45
        · clear * - s0 s2 s6 s7 s11 s21 s23 s28 s31 s32 s34 s36 s37 s44 s45 s70 s74 s79; omega
        · rcases s61 with s61 | s61 | s61
          · clear * - s0 s2 s6 s7 s11 s21 s23 s26 s28 s31 s34 s36 s37 s45 s61 s70 s74 s79; omega
          · clear * - s0 s1 s2 s11 s21 s23 s28 s31 s34 s36 s37 s44 s45 s61 s70 s74 s79; omega
          · clear * - s0 s1 s2 s11 s21 s23 s28 s31 s34 s36 s37 s44 s45 s61 s70 s74; omega
      · rcases s44 with s44 | s44
        · rcases s52 with s52 | s52 | s52
          · clear * - s44 s52; omega
          · clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s34 s36 s37 s43 s44 s45 s52 s63 s70 s74; omega
          · clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s34 s36 s37 s43 s44 s45 s52 s63 s70 s74; omega
        · clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s32 s33 s34 s36 s37 s43 s44 s45 s63 s70 s74; omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
