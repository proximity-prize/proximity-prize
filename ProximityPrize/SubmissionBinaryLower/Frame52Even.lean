import Mathlib.Tactic
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 8000000 in
theorem frame523 {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex : ℤ}
    (s0 : o = 2*d+y)
    (s1 : i ≥ 0)
    (s2 : b ≤ i)
    (s4 : i ≤ e)
    (s6 : H ≥ 0)
    (s8 : Ex ≥ H)
    (s13 : a ≥ 0)
    (s16 : (a%2) ≤ a)
    (s18 : m ≥ 0)
    (s19 : 2*(o+2*g) ≥ m)
    (s20 : k ≥ m-2*i)
    (s21 : 2*o+y-a ≥ -i)
    (s24 : zd ≥ 0)
    (s26 : T+k+3*i ≥ 0)
    (s28 : 4*T ≥ -π₀-1)
    (s29 : 4*R ≥ -π₀-1+e)
    (s32 : 21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v ≥ 0)
    (s36 : 2*v ≥ R+T-2)
    (s37 : π₀ ≤ 2*m+a+3*i ∨ π₀ ≤ 4*m+4*i-e)
    (s39 : 4*R ≥ m-2*i-2*a ∨ 2*R ≥ o+2*g-m-i-a)
    (s43 : pole₀ ≤ 0 ∨ l = 2*pole₀-o)
    (s44 : 2*R ≥ 2*d+2*y-2*g-2*a ∨ 4*R ≥ 2*y-8*g-2*a+m-2)
    (s46 : y = 0 ∨ y = 1)
    (s54 : d = -1 ∨ d = 0 ∨ d ≥ 1)
    (s59 : e = 0 ∨ g = 0 ∧ y = 0 ∨ g ≥ 1 ∧ y = 1)
    (s61 : (a%2) = 0 ∨ k = -2 ∨ k = 2 ∨ k ≥ 6)
    (s62 : (a%2) = 1 ∨ k = 0 ∨ k ≥ 4)
    (s65 : pole₀ ≤ 0 ∨ 4*pole₀ ≤ π₀-4*zd ∨ 4*pole₀ ≤ -y-4*T)
    (s69 : e = 0 ∨ i = 1 ∨ a = 0 ∨ Ex ≥ 1)
    (s73 : m = 0 ∨ a ≥ m-e+i ∨ m ≥ a+e-i+2)
    (s74 : b = 0 ∨ m = 0 ∨ k ≥ m-2*i+1)
    (s75 : v ≤ -2 ∨ v ≥ -1)
    (s76 : R ≤ -1 ∨ R ≥ 0)
    (s77 : a-(a%2) ≤ 2 ∨ a-(a%2) ≥ 4)
    (s83 : v-T ≤ -2 ∨ v-T ≥ 0)
    (s86 : 2*y-o-l+2*g-2*a ≤ -8 ∨ 2*y-o-l+2*g-2*a ≥ -4)
    (s91 : v-T ≤ 0 ∨ v-T ≥ 2)
    (s94 : a-(a%2) ≤ 6 ∨ a-(a%2) ≥ 8) :
    0 ≤ 6*k-pole₀+2*a+23*i-5*b+7*v+Ex := by
  rcases s91 with s91 | s91
  · rcases s43 with s43 | s43
    · rcases s37 with s37 | s37
      · rcases s61 with s61 | s61 | s61 | s61
        · rcases s62 with s62 | s62 | s62
          · clear * - s61 s62; omega
          · clear * - s1 s2 s4 s6 s8 s13 s20 s26 s28 s29 s36 s37 s43 s61 s62 s76 s77 s83; omega
          · clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s62; omega
        · clear * - s2 s4 s6 s8 s16 s18 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
        · clear * - s1 s2 s4 s6 s8 s16 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
        · clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s61; omega
      · rcases s62 with s62 | s62 | s62
        · rcases s61 with s61 | s61 | s61 | s61
          · clear * - s61 s62; omega
          · clear * - s1 s2 s4 s6 s8 s16 s19 s20 s28 s29 s36 s37 s39 s43 s61 s62 s83; omega
          · clear * - s1 s2 s4 s6 s8 s16 s19 s20 s26 s28 s29 s36 s37 s39 s43 s61 s62 s74 s83; omega
          · clear * - s1 s2 s4 s6 s8 s19 s20 s26 s28 s36 s37 s39 s43 s61 s91; omega
        · clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s29 s36 s37 s39 s43 s62 s74 s83; omega
        · clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s36 s37 s39 s43 s62; omega
    · rcases s37 with s37 | s37
      · rcases s77 with s77 | s77
        · rcases s65 with s65 | s65 | s65
          · rcases s76 with s76 | s76
            · clear * - s1 s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s61 s65 s76 s77 s83; omega
            · clear * - s1 s2 s6 s8 s13 s16 s18 s20 s26 s28 s36 s37 s62 s65 s76 s83; omega
          · rcases s61 with s61 | s61 | s61 | s61
            · clear * - s1 s2 s4 s6 s8 s13 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s76 s77 s83; omega
            · clear * - s2 s4 s6 s8 s16 s18 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s83; omega
            · clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65 s83; omega
            · clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65; omega
          · rcases s83 with s83 | s83
            · clear * - s1 s2 s4 s6 s8 s18 s20 s29 s36 s37 s46 s65 s83; omega
            · rcases s61 with s61 | s61 | s61 | s61
              · rcases s62 with s62 | s62 | s62
                · clear * - s61 s62; omega
                · clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
                · clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s83; omega
              · rcases s62 with s62 | s62 | s62
                · clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
                · clear * - s61 s62; omega
                · clear * - s61 s62; omega
              · clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
              · clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
        · rcases s75 with s75 | s75
          · rcases s61 with s61 | s61 | s61 | s61
            · rcases s65 with s65 | s65 | s65
              · clear * - s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s65 s75 s83; omega
              · clear * - s2 s4 s6 s8 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s75 s83 s94; omega
              · clear * - s2 s4 s6 s8 s20 s26 s28 s29 s36 s37 s46 s61 s62 s65 s75 s83; omega
            · clear * - s2 s4 s6 s8 s18 s20 s24 s26 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
            · clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
            · clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75; omega
          · rcases s61 with s61 | s61 | s61 | s61
            · rcases s65 with s65 | s65 | s65
              · clear * - s1 s2 s6 s8 s61 s62 s65 s75 s77; omega
              · clear * - s1 s2 s6 s8 s20 s24 s37 s61 s62 s65 s75 s77; omega
              · clear * - s1 s2 s6 s8 s26 s46 s61 s62 s65 s75 s77; omega
            · rcases s62 with s62 | s62 | s62
              · clear * - s2 s6 s8 s18 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
              · clear * - s61 s62; omega
              · clear * - s61 s62; omega
            · rcases s62 with s62 | s62 | s62
              · clear * - s1 s2 s6 s8 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
              · clear * - s61 s62; omega
              · clear * - s61 s62; omega
            · clear * - s1 s2 s6 s8 s13 s20 s24 s26 s37 s46 s61 s65 s75; omega
      · rcases s83 with s83 | s83
        · rcases s65 with s65 | s65 | s65
          · clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s65 s76 s83; omega
          · clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s24 s29 s36 s37 s39 s65 s76 s83; omega
          · clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s46 s65 s76 s83; omega
        · rcases s74 with s74 | s74 | s74
          · rcases s73 with s73 | s73 | s73
            · clear * - s1 s4 s6 s8 s13 s24 s26 s28 s37 s46 s65 s73 s74 s83; omega
            · rcases s65 with s65 | s65 | s65
              · clear * - s1 s6 s8 s13 s16 s20 s26 s28 s37 s62 s65 s73 s74 s83; omega
              · rcases s69 with s69 | s69 | s69 | s69
                · clear * - s1 s6 s8 s24 s26 s28 s37 s65 s69 s73 s74 s83; omega
                · clear * - s6 s8 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
                · clear * - s1 s6 s8 s13 s16 s19 s20 s24 s26 s28 s36 s37 s39 s62 s65 s69 s73 s74 s83 s91; omega
                · clear * - s1 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
              · rcases s69 with s69 | s69 | s69 | s69
                · clear * - s1 s6 s8 s26 s28 s37 s46 s65 s69 s73 s74 s83; omega
                · clear * - s6 s8 s20 s28 s37 s46 s65 s69 s73 s74 s83; omega
                · clear * - s1 s6 s8 s13 s16 s19 s20 s26 s28 s36 s37 s39 s46 s62 s65 s69 s73 s74 s83 s91; omega
                · rcases s62 with s62 | s62 | s62
                  · rcases s59 with s59 | s59 | s59
                    · clear * - s1 s26 s28 s37 s46 s59 s65 s69 s73 s74 s83; omega
                    · clear * - s0 s1 s16 s20 s26 s28 s32 s36 s37 s39 s43 s59 s62 s65 s69 s73 s74 s83 s86; omega
                    · clear * - s1 s20 s28 s37 s59 s65 s69 s73 s74 s83; omega
                  · clear * - s13 s20 s26 s28 s37 s46 s62 s65 s69 s73 s74 s83; omega
                  · clear * - s0 s1 s20 s26 s28 s32 s36 s37 s39 s46 s59 s62 s65 s69 s73 s74 s83; omega
            · rcases s39 with s39 | s39
              · clear * - s1 s4 s6 s8 s13 s20 s24 s36 s37 s39 s46 s65 s73 s74 s91; omega
              · rcases s61 with s61 | s61 | s61 | s61
                · rcases s62 with s62 | s62 | s62
                  · clear * - s61 s62; omega
                  · clear * - s0 s4 s6 s8 s13 s19 s20 s26 s32 s36 s39 s59 s62 s73 s74; omega
                  · rcases s54 with s54 | s54 | s54
                    · clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s46 s54 s62 s74 s91; omega
                    · clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s43 s44 s46 s54 s61 s62 s74 s77 s86 s91; omega
                    · clear * - s0 s1 s4 s6 s8 s20 s32 s36 s39 s44 s46 s54 s62 s73 s74 s91; omega
                · clear * - s0 s4 s6 s8 s16 s19 s20 s32 s36 s39 s59 s61 s62 s73 s74 s91; omega
                · rcases s62 with s62 | s62 | s62
                  · clear * - s0 s4 s6 s8 s16 s19 s20 s21 s32 s36 s39 s54 s59 s61 s62 s73 s74 s91; omega
                  · clear * - s61 s62; omega
                  · clear * - s61 s62; omega
                · clear * - s0 s1 s4 s6 s8 s19 s20 s32 s36 s39 s44 s46 s61 s73 s74 s91; omega
          · rcases s62 with s62 | s62 | s62
            · rcases s61 with s61 | s61 | s61 | s61
              · clear * - s61 s62; omega
              · clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
              · clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
              · clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
            · clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
            · clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
          · clear * - s1 s2 s4 s6 s8 s13 s19 s24 s28 s36 s37 s39 s46 s65 s74 s83; omega
  · rcases s39 with s39 | s39
    · clear * - s2 s4 s6 s8 s13 s18 s20 s24 s26 s28 s36 s37 s39 s46 s65 s91; omega
    · clear * - s0 s2 s4 s6 s8 s13 s18 s19 s20 s26 s28 s32 s36 s37 s39 s44 s46 s91; omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
