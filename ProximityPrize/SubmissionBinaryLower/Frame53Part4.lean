import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 20183800 in
theorem companionFrame53_4 {k l s a d o Z i b t R H T v g e m C J W : ℤ}
  (s0 : 0 ≤ i)
  (s1 : 0 ≤ b)
  (s2 : 0 ≤ i-b)
  (s3 : 0 ≤ -i+e)
  (s4 : 0 ≤ 1-e)
  (s5 : 0 ≤ H)
  (s6 : 0 ≤ 1-i-H)
  (s8 : 0 ≤ -2*d+o)
  (s9 : 0 ≤ 1+2*d-o)
  (s10 : 0 ≤ g)
  (s11 : 0 ≤ a)
  (s12 : 0 ≤ -a-2*d+3*o+i)
  (s13 : 0 ≤ Z)
  (s14 : 0 ≤ 1-Z)
  (s15 : 0 ≤ a-Z)
  (s16 : 0 ≤ m)
  (s17 : 0 ≤ 2*o+4*g-m)
  (s18 : 0 ≤ k+2*i-m)
  (s19 : 0 ≤ s)
  (s20 : 0 ≤ t)
  (s21 : 0 ≤ k+3*i+T)
  (s22 : 0 ≤ 1+4*R-e+C)
  (s23 : 0 ≤ 1+4*T+C)
  (s24 : 0 ≤ -l+2*s-o)
  (s25 : 0 ≤ 2*a+2*i+4*R+m)
  (s26 : 0 ≤ k+2*i)
  (s27 : 0 ≤ 1+2*d+i)
  (s29 : 0 ≤ a+i+2*R+m)
  (s30 : 0 ≤ -d+o-Z+i)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32 : 0 ≤ l+2*a-o-2*t+2*J)
  (s33 : 0 ≤ -l-2*a+o+2*t-2*J)
  (s34 : 0 ≤ -k+2*a-4*H+2*W)
  (s35 : 0 ≤ k-2*a+4*H-2*W)
  (s40 : 0 ≤ 9*k-l-2*s+3*a+3*d-2*o-Z+33*i-5*b+t+8*v)
  (s42 : 0 ≤ 3*k-4*s+2*a+2*d-4*Z+12*i)
  (s43 : 0 ≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
  (s44 : 0 ≤ 2-R-T+2*v)
  (s50 : 0 ≤ -s ∨ 0 ≤ l-2*s+o)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s52 : 0 ≤ a+3*i+2*m-C ∨ 0 ≤ 4*i-e+4*m-C)
  (s53 : 0 ≤ -l+2*i ∨ 0 ≤ -l-o+2*i-2*g+2*m)
  (s54 : 0 ≤ 2*a+2*i+4*R-m ∨ 0 ≤ a-o+i+2*R-2*g+m)
  (s55 : 0 ≤ 2*o+4*g-3*m ∨ 0 ≤ a-o+i+2*R-2*g+m ∧ 0 ≤ -a+o-i-2*R+2*g-m)
  (s56 : 0 ≤ -e ∨ 0 ≤ -g ∧ 0 ≤ 2*d-o ∨ 0 ≤ -1+g ∧ 0 ≤ -1-2*d+o)
  (s57 : 0 ≤ -b ∨ 0 ≤ -1+a ∨ 0 ≤ -1+k+2*i-m)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s59 : 0 ≤ -b ∨ 0 ≤ -a ∨ 0 ≤ -2+a ∨ 0 ≤ 1+k ∨ 0 ≤ R)
  (s60 : 0 ≤ a-i+e-m ∨ 0 ≤ -2-a+i-e+m)
  (s61 : 0 ≤ -s ∨ 0 ≤ -s-t-R ∨ 0 ≤ -s-T-g)
  (s62 : 0 ≤ -s ∨ 0 ≤ -4*s-4*t+C ∨ 0 ≤ -4*s+2*d-o-4*T)
  (s63 : 0 ≤ 2*a+2*d-2*o+2*R+2*g ∨ 0 ≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s65 : 0 ≤ -g ∨ 0 ≤ a+2*d-i+4*g+e-m)
  (s68 : 0 ≤ a-i+e-m ∨ 0 ≤ k-Z+i+e-m)
  (s74 : 0 ≤ k+l-o+4*H-2*g ∨ 0 ≤ k-2*a-4*R+4*H)
  (s75 : 0 ≤ 21*k-20*s+6*a+4*d+68*i-4*b+8*v)
  (s81 : 0 ≤ -J ∨ 0 ≤ -2+J)
  (s82 : 0 ≤ T-v ∨ 0 ≤ -2-T+v)
  (s83 : 0 ≤ -v ∨ 0 ≤ -1+v)
  (s86 : 0 ≤ -2-W ∨ 0 ≤ W)
  (s87 : 0 ≤ -4-k-2*Z ∨ 0 ≤ k+2*Z)
  (s97 : 0 ≤ -2-2*v+J ∨ 0 ≤ 2*v-J)
  (s115 : 0 ≤ -a+Z ∨ 0 ≤ -2+a-Z)
  (s116 : 0 ≤ -k ∨ 0 ≤ -2+k)
  (s119 : 0 ≤ 2*d-o ∨ 0 ≤ -1-2*d+o)
  (s121 : 0 ≤ -a ∨ 0 ≤ -1+a)
  (s122 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s123 : 0 ≤ -o ∨ 0 ≤ -1+o)
  (s127 : 0 ≤ -1-R ∨ 0 ≤ R)
  (s130 : 0 ≤ -2*v+W ∨ 0 ≤ -2+2*v-W)
  (s131 : 0 ≤ -2-2*v-W ∨ 0 ≤ 2*v+W)
  (s155 : 0 ≤ -4+k+2*Z ∨ 0 ≤ -k-2*Z)
  (s159 : 0 ≤ t-g ∨ 0 ≤ -2-t+g)
  (s160 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s162 : 0 ≤ -g ∨ 0 ≤ -1+g)
  (s174 : 0 ≤ -Z ∨ 0 ≤ -1+Z)
  (s188 : 0 ≤ -k+W ∨ 0 ≤ -2+k-W)
  (s231 : 0 ≤ 2*d-J ∨ 0 ≤ -2-2*d+J)
  (s253 : 0 ≤ -2+T-v ∨ 0 ≤ -T+v)
  (s257 : 0 ≤ -s ∨ 0 ≤ -1+s)
  (s262 : 0 ≤ -R ∨ 0 ≤ -1+R)
  (s265 : 0 ≤ 2*v-2*J ∨ 0 ≤ -2-2*v+2*J)
  (s266 : 0 ≤ -2-2*v ∨ 0 ≤ 2*v)
  (s272 : 0 ≤ -2-2*i-T-v ∨ 0 ≤ 2*i+T+v)
  (s285 : 0 ≤ -d ∨ 0 ≤ -1+d)
  (s314 : 0 ≤ -2-k+2*l ∨ 0 ≤ k-2*l)
  (s333 : 0 ≤ -2-R+T ∨ 0 ≤ -2+R-T ∨ 0 ≤ -R-T+2*v)
  (s336 : 0 ≤ -1-o ∨ 0 ≤ o)
  (s345 : 0 ≤ -2+2*d-J ∨ 0 ≤ -2*d+J)
  (s355 : 0 ≤ -2-k+2*d ∨ 0 ≤ k-2*d)
  (s370 : 0 ≤ -l ∨ 0 ≤ -1+l)
  (s403 : 0 ≤ -2-k ∨ 0 ≤ k)
  (s474 : 0 ≤ -2-2*d-2*v+J ∨ 0 ≤ 2*d+2*v-J)
  (s481 : 0 ≤ -4-k-2*Z-2*J ∨ 0 ≤ k+2*Z+2*J)
  (s544 : 0 ≤ -2*J+W ∨ 0 ≤ -2+2*J-W)
  (s561 : 0 ≤ -W ∨ 0 ≤ -2+W)
  (s562 : 0 ≤ -2+T-3*v ∨ 0 ≤ -T+3*v)
  (s570 : 0 ≤ -k+R-T ∨ 0 ≤ -2+k-R+T)
  (s594 : 0 ≤ a-i+e-m ∨ 0 ≤ -2-a+i-e+m)
  (s595 : 0 ≤ -2+t-g ∨ 0 ≤ -t+g)
  (s596 : 0 ≤ -t ∨ 0 ≤ -1+t)
  (s641 : 0 ≤ -s+e ∨ 0 ≤ -1+s-e)
  (s655 : 0 ≤ k+2*T ∨ 0 ≤ -2-k-2*T)
  (s656 : 0 ≤ -2-k-2*v ∨ 0 ≤ k+2*v)
  (s704 : 0 ≤ -2-2*k+2*d-2*v ∨ 0 ≤ 2*k-2*d+2*v)
  (s753 : 0 ≤ -2+6*d-2*o-J ∨ 0 ≤ -6*d+2*o+J)
  (s766 : 0 ≤ -H ∨ 0 ≤ -1+H)
  (s823 : 0 ≤ 2-W ∨ 0 ≤ -4+W)
  (s866 : 0 ≤ 4+a-i+e-m ∨ 0 ≤ -6-a+i-e+m)
  (s879 : 0 ≤ 2+a-i+e-m ∨ 0 ≤ -4-a+i-e+m)
  (s963 : 0 ≤ -k+2*Z ∨ 0 ≤ -4+k-2*Z)
  (s1004 : 0 ≤ -k+2*Z+4*e ∨ 0 ≤ -4+k-2*Z-4*e)
  (s1059 : 0 ≤ 6+a-i+e-m ∨ 0 ≤ -8-a+i-e+m)
  (s1070 : 0 ≤ -k+2*Z+8*e ∨ 0 ≤ -4+k-2*Z-8*e)
  (s1164 : 0 ≤ 6-R+T ∨ 0 ≤ -10+R-T ∨ 0 ≤ -R-T+2*v)
  (s1222 : 0 ≤ 2-J ∨ 0 ≤ -4+J)
  (s1259 : 0 ≤ -k-2*v ∨ 0 ≤ -2+k+2*v)
  (s1313 : 0 ≤ -2-2*i-2*v ∨ 0 ≤ 2*i+2*v)
  (s1317 : 0 ≤ -1+s-d ∨ 0 ≤ -s+d)
  (s1334 : 0 ≤ -2*v-2*W ∨ 0 ≤ -2+2*v+2*W)
  (s1338 : 0 ≤ -2*d+R-T ∨ 0 ≤ -2+2*d-R+T)
  (s1386 : 0 ≤ -4-2*l-2*i-2*v-J ∨ 0 ≤ 2+2*l+2*i+2*v+J)
  (s1403 : 0 ≤ -1+d-m ∨ 0 ≤ -d+m)
  (s1452 : 0 ≤ -2+2*d+T+v ∨ 0 ≤ -2*d-T-v)
  (s1547 : 0 ≤ -2-2*s-4*v ∨ 0 ≤ 2*s+4*v)
  (s1578 : 0 ≤ -2-3*t+g ∨ 0 ≤ 3*t-g)
  (s1579 : 0 ≤ -t-g ∨ 0 ≤ -2+t+g)
  (s1621 : 0 ≤ -2*d-2*v ∨ 0 ≤ -2+2*d+2*v)
  (s1948 : 0 ≤ -2+2*d-J-W ∨ 0 ≤ -2*d+J+W)
  (s2003 : 0 ≤ 2-R+T ∨ 0 ≤ -6+R-T ∨ 0 ≤ -R-T+2*v)
  (s2341 : 0 ≤ -1+k-s ∨ 0 ≤ -k+s)
  (s2346 : 0 ≤ -1-s-T ∨ 0 ≤ s+T)
  (s2584 : 0 ≤ -2-k+2*s ∨ 0 ≤ k-2*s)
  (s3544 : 0 ≤ -2-2*d+2*o-J ∨ 0 ≤ 2*d-2*o+J) :
  0 ≤ 3*k-l+2*a+4*d-3*o-2*Z+12*i-2*b+2*t+2*v := by
 by_contra! hneg
 have hc : 3*k-l+2*a+4*d-3*o-2*Z+12*i-2*b+2*t+2*v ≤ -1 := by clear * - hneg; omega
 rcases s83 with s83 | s83
 ·rcases s87 with s87 | s87
  ·linarith only [s3,s4,s13,s16,s18,s87]
  ·rcases s81 with s81 | s81
   ·rcases s116 with s116 | s116
    ·rcases s56 with s56 | s56 | s56
     ·rcases s123 with s123 | s123
      ·linarith only [hc,s2,s3,s9,s19,s20,s24,s31,s40,s42,s56,s116,s123]
      ·rcases s155 with s155 | s155
       ·linarith only [s14,s116,s155]
       ·linarith only [hc,s2,s3,s9,s20,s24,s26,s32,s40,s56,s75,s81,s123,s155]
     ·linarith only [hc,s2,s14,s15,s20,s24,s32,s40,s42,s56,s75,s81,s116]
     ·rcases s160 with s160 | s160
      ·rcases s115 with s115 | s115
       ·linarith only [s1,s19,s20,s24,s32,s40,s42,s56,s81,s83,s115,s116,s160]
       ·rcases s266 with s266 | s266
        ·linarith only [hc,s1,s9,s14,s20,s24,s32,s40,s81,s116,s160,s266]
        ·linarith only [hc,s0,s2,s9,s20,s24,s26,s32,s42,s75,s81,s115,s266]
      ·rcases s314 with s314 | s314
       ·rcases s257 with s257 | s257
        ·linarith only [hc,s2,s9,s14,s15,s16,s18,s20,s24,s40,s160,s257,s314]
        ·rcases s336 with s336 | s336
         ·linarith only [hc,s2,s3,s4,s12,s15,s20,s24,s27,s31,s40,s336]
         ·rcases s122 with s122 | s122
          ·linarith only [s9,s122,s336]
          ·rcases s345 with s345 | s345
           ·rcases s97 with s97 | s97
            ·rcases s130 with s130 | s130
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s257]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s2,s3,s6,s9,s14,s20,s22,s24,s32,s35,s40,s51,s61,s130,s160,s314,s345]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s2,s3,s9,s14,s18,s20,s22,s24,s32,s40,s51,s54,s61,s160,s314,s345]
                ·linarith only [hc,s2,s9,s14,s18,s20,s24,s32,s40,s54,s56,s61,s122,s160,s345]
               ·linarith only [hc,s2,s3,s9,s14,s18,s20,s22,s24,s32,s40,s51,s61,s122,s160,s345]
              ·rcases s86 with s86 | s86
               ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s21,s24,s32,s34,s40,s56,s61,s86,s314,s345]
               ·linarith only [s3,s4,s6,s20,s21,s24,s32,s35,s56,s61,s86,s116,s345]
             ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s24,s33,s34,s75,s81,s97,s130,s314]
            ·linarith only [hc,s2,s9,s14,s16,s18,s20,s24,s31,s32,s97,s122,s160,s345]
           ·linarith only [hc,s2,s9,s15,s33,s43,s81,s87,s160,s257,s345]
       ·linarith only [hc,s2,s9,s14,s16,s18,s20,s24,s32,s40,s81,s160,s314]
    ·rcases s266 with s266 | s266
     ·rcases s122 with s122 | s122
      ·linarith only [hc,s2,s9,s12,s15,s20,s24,s31,s40,s122]
      ·rcases s155 with s155 | s155
       ·rcases s50 with s50 | s50
        ·linarith only [hc,s0,s2,s9,s20,s24,s30,s32,s40,s50,s81,s116,s122]
        ·rcases s60 with s60 | s60
         ·rcases s257 with s257 | s257
          ·linarith only [hc,s0,s2,s9,s14,s15,s20,s24,s32,s40,s81,s116,s257]
          ·rcases s596 with s596 | s596
           ·rcases s52 with s52 | s52
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s257]
             ·rcases s333 with s333 | s333 | s333
              ·linarith only [hc,s0,s2,s9,s14,s18,s20,s24,s25,s44,s52,s62,s116,s266,s333]
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s0,s2,s9,s14,s18,s20,s23,s24,s44,s52,s56,s60,s62,s116,s333]
               ·linarith only [hc,s2,s14,s18,s20,s23,s24,s30,s32,s44,s52,s56,s62,s81,s116,s333]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [s61,s257]
                ·linarith only [hc,s2,s4,s9,s14,s18,s20,s23,s24,s44,s52,s60,s61,s116,s257,s333]
                ·linarith only [hc,s2,s4,s9,s14,s18,s20,s23,s24,s44,s52,s56,s60,s61,s116,s257,s333]
              ·rcases s54 with s54 | s54
               ·linarith only [hc,s0,s2,s9,s14,s18,s20,s23,s24,s52,s54,s62,s116,s266,s333]
               ·linarith only [hc,s0,s2,s9,s10,s15,s18,s20,s23,s24,s42,s52,s54,s116,s155,s333]
             ·rcases s82 with s82 | s82
              ·rcases s655 with s655 | s655
               ·linarith only [hc,s0,s2,s4,s9,s14,s15,s20,s24,s25,s44,s60,s62,s257,s655]
               ·rcases s333 with s333 | s333 | s333
                ·linarith only [hc,s2,s3,s9,s14,s18,s20,s22,s24,s44,s52,s60,s62,s116,s333,s655]
                ·linarith only [hc,s2,s4,s9,s14,s18,s20,s23,s24,s44,s52,s60,s62,s116,s333,s655]
                ·linarith only [hc,s2,s9,s14,s18,s20,s23,s24,s25,s52,s62,s82,s116,s333,s655]
              ·linarith only [hc,s2,s4,s9,s14,s18,s20,s23,s24,s52,s60,s62,s82,s116,s266]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s257]
             ·rcases s82 with s82 | s82
              ·rcases s333 with s333 | s333 | s333
               ·linarith only [hc,s0,s2,s9,s14,s18,s20,s24,s25,s44,s61,s116,s333]
               ·linarith only [hc,s0,s2,s4,s9,s14,s20,s21,s23,s24,s44,s52,s60,s61,s257,s333]
               ·linarith only [hc,s0,s2,s9,s14,s18,s20,s24,s25,s61,s82,s116,s333]
              ·linarith only [hc,s0,s2,s4,s9,s14,s15,s20,s21,s24,s25,s60,s61,s82,s116]
             ·rcases s253 with s253 | s253
              ·linarith only [hc,s0,s2,s9,s10,s14,s18,s20,s24,s25,s32,s40,s44,s61,s81,s253,s257]
              ·rcases s656 with s656 | s656
               ·rcases s160 with s160 | s160
                ·rcases s345 with s345 | s345
                 ·rcases s115 with s115 | s115
                  ·linarith only [hc,s1,s4,s14,s20,s23,s24,s32,s40,s52,s60,s81,s115,s160,s253,s345,s656]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s0,s2,s9,s10,s14,s20,s21,s24,s40,s44,s61,s63,s75,s115]
                   ·linarith only [hc,s0,s2,s3,s9,s10,s14,s20,s21,s23,s24,s44,s52,s61,s63,s115,s253]
                 ·linarith only [s4,s9,s15,s23,s33,s50,s52,s60,s155,s253,s257,s345,s596,s656]
                ·linarith only [hc,s2,s4,s9,s10,s14,s20,s23,s24,s32,s40,s52,s60,s61,s81,s116,s160]
               ·linarith only [hc,s0,s2,s4,s9,s10,s20,s23,s24,s32,s42,s52,s60,s61,s81,s155,s656]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s2,s3,s9,s14,s22,s23,s24,s32,s40,s42,s44,s51,s75,s81,s116,s596]
            ·linarith only [hc,s2,s4,s9,s14,s23,s24,s25,s32,s40,s42,s44,s51,s60,s75,s81,s116,s596]
            ·linarith only [hc,s2,s4,s9,s14,s22,s23,s24,s32,s40,s42,s44,s51,s60,s81,s116,s596]
         ·rcases s68 with s68 | s68
          ·linarith only [s60,s68]
          ·rcases s370 with s370 | s370
           ·linarith only [hc,s0,s2,s9,s15,s18,s20,s21,s25,s32,s44,s60,s68,s81,s122,s370]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s2,s3,s9,s15,s20,s22,s23,s24,s32,s42,s44,s51,s60,s68,s75,s81,s155]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s0,s2,s11,s15,s20,s24,s40,s60,s61,s68,s122,s370]
             ·linarith only [hc,s0,s2,s9,s15,s18,s20,s21,s24,s25,s40,s44,s60,s61,s68,s370]
             ·rcases s561 with s561 | s561
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s2,s4,s5,s9,s15,s20,s23,s25,s32,s34,s44,s51,s53,s60,s68,s81,s155,s561]
               ·rcases s174 with s174 | s174
                ·linarith only [hc,s0,s2,s5,s9,s20,s24,s32,s34,s40,s75,s81,s155,s174,s561]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s2,s4,s5,s9,s20,s23,s24,s34,s40,s42,s44,s51,s53,s60,s63,s68,s174,s561]
                 ·linarith only [hc,s2,s4,s5,s9,s20,s23,s34,s44,s51,s53,s60,s63,s68,s116,s174,s561]
              ·rcases s159 with s159 | s159
               ·rcases s62 with s62 | s62 | s62
                ·linarith only [hc,s1,s2,s3,s11,s17,s21,s24,s25,s44,s60,s62,s68,s122,s159,s370]
                ·rcases s174 with s174 | s174
                 ·rcases s55 with s55 | s55
                  ·linarith only [hc,s2,s3,s9,s10,s24,s32,s40,s51,s55,s60,s62,s75,s81,s155,s159,s174]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s0,s2,s3,s9,s11,s21,s24,s40,s44,s51,s55,s61,s62,s63,s155,s159,s174]
                   ·rcases s162 with s162 | s162
                    ·linarith only [hc,s0,s2,s3,s20,s21,s24,s32,s44,s51,s55,s62,s63,s68,s81,s155,s162,s174]
                    ·linarith only [hc,s0,s2,s9,s11,s18,s21,s24,s40,s44,s55,s75,s159,s162,s174]
                 ·rcases s656 with s656 | s656
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s2,s4,s9,s10,s15,s17,s23,s24,s42,s44,s51,s60,s63,s68,s159,s174,s656]
                   ·rcases s56 with s56 | s56 | s56
                    ·linarith only [hc,s0,s2,s9,s15,s23,s24,s44,s51,s56,s60,s62,s63,s68,s159,s174,s656]
                    ·linarith only [hc,s2,s4,s15,s20,s23,s24,s44,s51,s56,s60,s62,s63,s68,s174,s656]
                    ·linarith only [hc,s1,s2,s9,s15,s18,s21,s24,s32,s40,s44,s51,s56,s62,s63,s68,s81,s159,s174]
                  ·linarith only [hc,s1,s2,s9,s10,s24,s32,s42,s81,s159,s174,s656]
                ·rcases s174 with s174 | s174
                 ·rcases s55 with s55 | s55
                  ·linarith only [hc,s2,s3,s9,s10,s21,s23,s24,s32,s40,s51,s55,s60,s62,s81,s155,s159,s174]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s1,s2,s3,s9,s11,s21,s23,s24,s32,s40,s51,s55,s61,s63,s81,s155,s159,s174]
                   ·rcases s162 with s162 | s162
                    ·linarith only [hc,s1,s2,s3,s20,s21,s23,s24,s32,s44,s51,s55,s62,s63,s75,s81,s155,s162,s174]
                    ·linarith only [hc,s1,s2,s3,s9,s11,s18,s23,s24,s40,s44,s51,s55,s75,s159,s162,s174]
                 ·rcases s188 with s188 | s188
                  ·linarith only [s1,s2,s6,s15,s35,s60,s68,s174,s188]
                  ·rcases s963 with s963 | s963
                   ·linarith only [s14,s188,s561,s963]
                   ·rcases s55 with s55 | s55
                    ·rcases s63 with s63 | s63
                     ·linarith only [hc,s0,s2,s9,s10,s21,s23,s24,s32,s44,s51,s55,s61,s63,s68,s81,s159,s174,s963]
                     ·linarith only [hc,s0,s2,s9,s21,s23,s24,s32,s44,s51,s55,s61,s62,s63,s68,s81,s159,s174,s963]
                    ·rcases s63 with s63 | s63
                     ·linarith only [hc,s0,s2,s9,s10,s21,s24,s42,s44,s63,s159,s174,s963]
                     ·linarith only [hc,s0,s2,s9,s21,s23,s24,s32,s42,s44,s51,s55,s61,s63,s68,s81,s159,s174,s963]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s0,s2,s9,s15,s20,s21,s23,s24,s44,s51,s54,s60,s61,s68,s155,s159]
                ·rcases s82 with s82 | s82
                 ·linarith only [hc,s1,s2,s15,s18,s20,s24,s44,s54,s60,s61,s68,s82,s122,s159]
                 ·rcases s1004 with s1004 | s1004
                  ·linarith only [hc,s2,s4,s9,s15,s20,s21,s23,s24,s51,s61,s68,s82,s159,s1004]
                  ·rcases s53 with s53 | s53
                   ·linarith only [hc,s2,s9,s20,s23,s32,s51,s53,s68,s81,s82,s155,s266,s370,s1004]
                   ·rcases s174 with s174 | s174
                    ·rcases s57 with s57 | s57 | s57
                     ·rcases s570 with s570 | s570
                      ·linarith only [hc,s9,s11,s20,s21,s24,s44,s57,s61,s159,s174,s570]
                      ·rcases s265 with s265 | s265
                       ·linarith only [hc,s0,s9,s18,s20,s21,s24,s31,s32,s44,s54,s57,s122,s159,s174,s265]
                       ·rcases s65 with s65 | s65
                        ·linarith only [s20,s65,s159]
                        ·rcases s481 with s481 | s481
                         ·rcases s63 with s63 | s63
                          ·linarith only [hc,s0,s9,s11,s18,s21,s33,s44,s54,s57,s63,s265,s481,s570]
                          ·linarith only [hc,s9,s11,s18,s20,s21,s33,s44,s53,s54,s57,s63,s65,s265,s481,s570]
                         ·rcases s63 with s63 | s63
                          ·linarith only [hc,s0,s9,s11,s18,s33,s44,s54,s57,s63,s174,s265,s570]
                          ·linarith only [hc,s0,s9,s11,s18,s20,s24,s33,s44,s53,s54,s57,s61,s63,s68,s174,s481,s570]
                     ·linarith only [hc,s1,s2,s9,s18,s20,s21,s24,s31,s44,s54,s57,s159,s174]
                     ·linarith only [hc,s2,s3,s9,s11,s20,s23,s24,s31,s42,s44,s51,s54,s57,s159,s174]
                    ·rcases s1164 with s1164 | s1164 | s1164
                     ·linarith only [hc,s1,s2,s9,s15,s20,s23,s24,s30,s42,s44,s51,s54,s68,s159,s174,s1004,s1164]
                     ·rcases s1070 with s1070 | s1070
                      ·linarith only [hc,s2,s4,s9,s15,s20,s21,s44,s53,s68,s159,s1070,s1164]
                      ·rcases s63 with s63 | s63
                       ·linarith only [hc,s1,s2,s9,s15,s20,s23,s24,s42,s44,s51,s53,s54,s63,s68,s174,s1070,s1164]
                       ·linarith only [hc,s1,s2,s9,s15,s20,s23,s44,s51,s53,s63,s68,s174,s1070]
                     ·linarith only [hc,s2,s4,s9,s15,s20,s21,s24,s42,s54,s68,s159,s174,s1164]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s0,s2,s11,s18,s20,s23,s24,s25,s32,s44,s51,s60,s61,s68,s81,s122,s155]
             ·linarith only [hc,s0,s2,s11,s15,s18,s20,s22,s23,s24,s25,s44,s51,s60,s61,s68,s122]
             ·linarith only [hc,s0,s2,s11,s15,s17,s18,s20,s23,s24,s25,s32,s44,s51,s60,s61,s68,s81,s122]
       ·linarith only [s13,s116,s155]
     ·linarith only [hc,s0,s2,s9,s11,s20,s24,s31,s32,s42,s81,s116,s266]
   ·rcases s130 with s130 | s130
    ·rcases s272 with s272 | s272
     ·rcases s74 with s74 | s74
      ·rcases s116 with s116 | s116
       ·linarith only [hc,s6,s9,s10,s11,s15,s21,s24,s33,s40,s43,s74,s75,s81,s116,s272]
       ·rcases s561 with s561 | s561
        ·linarith only [hc,s2,s5,s9,s10,s14,s15,s24,s33,s34,s40,s42,s74,s75,s81,s561]
        ·rcases s285 with s285 | s285
         ·linarith only [hc,s0,s2,s9,s11,s15,s19,s20,s33,s40,s81,s116,s285]
         ·rcases s51 with s51 | s51 | s51
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s1,s2,s3,s6,s10,s14,s15,s20,s22,s23,s24,s44,s51,s61,s74,s116,s285]
           ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s22,s23,s24,s44,s51,s61,s116]
           ·linarith only [hc,s1,s2,s3,s9,s10,s14,s15,s20,s22,s23,s24,s44,s51,s61,s116]
          ·rcases s60 with s60 | s60
           ·rcases s155 with s155 | s155
            ·rcases s1313 with s1313 | s1313
             ·rcases s82 with s82 | s82
              ·rcases s345 with s345 | s345
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s2,s6,s10,s14,s20,s24,s32,s35,s40,s61,s74,s116,s345,s561]
                ·linarith only [hc,s0,s2,s4,s6,s10,s14,s20,s23,s24,s25,s32,s35,s40,s44,s51,s60,s61,s74,s345,s561]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s1,s2,s6,s8,s14,s24,s33,s44,s61,s63,s74,s81,s82,s116,s345]
                 ·rcases s56 with s56 | s56 | s56
                  ·linarith only [hc,s0,s2,s6,s10,s14,s15,s20,s23,s24,s32,s35,s44,s51,s56,s60,s61,s63,s345,s561]
                  ·rcases s1334 with s1334 | s1334
                   ·rcases s333 with s333 | s333 | s333
                    ·linarith only [hc,s0,s2,s3,s14,s20,s24,s25,s44,s56,s61,s63,s116,s333]
                    ·rcases s1403 with s1403 | s1403
                     ·linarith only [hc,s0,s2,s6,s8,s10,s15,s20,s23,s24,s35,s44,s51,s60,s61,s74,s333,s561,s1334,s1403]
                     ·linarith only [hc,s0,s2,s4,s15,s18,s21,s33,s44,s56,s60,s63,s81,s82,s1403]
                    ·linarith only [hc,s0,s2,s3,s14,s20,s24,s25,s56,s61,s63,s82,s116,s333]
                   ·linarith only [hc,s1,s2,s4,s6,s10,s15,s20,s23,s24,s35,s51,s56,s60,s61,s82,s155,s1334]
                  ·linarith only [hc,s1,s2,s4,s6,s9,s14,s23,s24,s25,s33,s40,s44,s51,s56,s60,s61,s74,s81,s345]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s1,s2,s4,s9,s15,s23,s33,s44,s51,s54,s60,s116,s155,s345]
                ·linarith only [hc,s1,s2,s9,s10,s15,s18,s21,s33,s44,s54,s81,s116,s155,s345]
              ·linarith only [hc,s0,s2,s4,s6,s9,s10,s20,s23,s24,s33,s42,s51,s60,s74,s75,s81,s82,s1313]
             ·linarith only [hc,s0,s2,s4,s6,s9,s10,s20,s21,s23,s24,s42,s51,s60,s74,s155,s272,s1313]
            ·linarith only [s13,s116,s155]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s2,s3,s6,s9,s10,s15,s18,s20,s24,s40,s60,s61,s74,s116]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s1,s2,s3,s9,s15,s18,s20,s21,s24,s44,s54,s60,s61,s116]
             ·linarith only [hc,s1,s2,s9,s10,s15,s18,s19,s20,s21,s33,s44,s54,s61,s81]
            ·rcases s155 with s155 | s155
             ·rcases s68 with s68 | s68
              ·linarith only [s60,s68]
              ·rcases s345 with s345 | s345
               ·rcases s62 with s62 | s62 | s62
                ·linarith only [hc,s1,s2,s15,s18,s20,s21,s24,s25,s32,s44,s60,s62,s68,s155,s345]
                ·rcases s562 with s562 | s562
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s33,s44,s60,s61,s63,s68,s81,s345,s562]
                  ·rcases s174 with s174 | s174
                   ·rcases s879 with s879 | s879
                    ·rcases s159 with s159 | s159
                     ·linarith only [hc,s1,s2,s4,s9,s18,s20,s23,s24,s44,s51,s62,s63,s155,s159,s174,s879]
                     ·linarith only [hc,s1,s2,s4,s9,s20,s21,s23,s24,s25,s44,s51,s61,s155,s159,s174,s879]
                    ·rcases s1259 with s1259 | s1259
                     ·rcases s58 with s58 | s58 | s58
                      ·rcases s704 with s704 | s704
                       ·rcases s355 with s355 | s355
                        ·rcases s766 with s766 | s766
                         ·rcases s866 with s866 | s866
                          ·linarith only [hc,s0,s10,s11,s18,s20,s21,s24,s44,s51,s58,s62,s63,s74,s75,s174,s355,s766,s866]
                          ·rcases s823 with s823 | s823
                           ·linarith only [hc,s3,s5,s9,s20,s21,s24,s33,s34,s44,s58,s61,s63,s68,s74,s75,s81,s174,s823,s866]
                           ·rcases s1164 with s1164 | s1164 | s1164
                            ·linarith only [hc,s0,s3,s8,s11,s20,s23,s24,s35,s44,s51,s58,s61,s63,s74,s174,s355,s766,s823,s1164]
                            ·rcases s1059 with s1059 | s1059
                             ·linarith only [s4,s23,s35,s44,s51,s766,s823,s1059,s1164,s1259]
                             ·rcases s474 with s474 | s474
                              ·rcases s54 with s54 | s54
                               ·linarith only [hc,s0,s3,s9,s11,s21,s33,s44,s54,s58,s174,s474,s1059]
                               ·linarith only [hc,s3,s9,s11,s18,s21,s33,s44,s54,s58,s63,s174,s355,s474,s1164]
                              ·linarith only [hc,s10,s20,s21,s24,s32,s58,s61,s174,s474,s1259]
                            ·linarith only [hc,s3,s9,s11,s20,s21,s23,s24,s35,s51,s58,s61,s63,s74,s174,s355,s766,s823,s1164,s1259]
                         ·rcases s1222 with s1222 | s1222
                          ·rcases s1621 with s1621 | s1621
                           ·linarith only [hc,s3,s6,s20,s21,s24,s32,s44,s58,s61,s63,s68,s75,s174,s355,s766,s879,s1222,s1621]
                           ·linarith only [hc,s10,s20,s21,s24,s32,s58,s61,s174,s355,s1222,s1621]
                          ·rcases s1452 with s1452 | s1452
                           ·linarith only [hc,s0,s6,s10,s11,s20,s21,s24,s58,s61,s74,s174,s1452]
                           ·rcases s131 with s131 | s131
                            ·rcases s54 with s54 | s54
                             ·rcases s121 with s121 | s121
                              ·rcases s1164 with s1164 | s1164 | s1164
                               ·linarith only [s3,s6,s21,s23,s34,s44,s51,s54,s121,s131,s766,s1164]
                               ·rcases s1059 with s1059 | s1059
                                ·linarith only [s4,s6,s21,s23,s34,s44,s51,s121,s131,s766,s1059,s1164]
                                ·rcases s1948 with s1948 | s1948
                                 ·linarith only [hc,s3,s6,s20,s21,s24,s32,s34,s44,s51,s54,s58,s62,s75,s121,s174,s766,s1259,s1452,s1948]
                                 ·linarith only [hc,s0,s3,s6,s9,s11,s21,s33,s35,s44,s54,s58,s68,s174,s1059,s1948]
                               ·linarith only [s3,s6,s21,s23,s34,s51,s54,s121,s131,s766,s1164,s1259]
                              ·linarith only [hc,s0,s3,s9,s20,s21,s24,s33,s44,s51,s54,s58,s61,s62,s63,s121,s174,s1222,s1452]
                             ·rcases s1338 with s1338 | s1338
                              ·linarith only [hc,s9,s11,s21,s33,s44,s58,s174,s1222,s1259,s1338]
                              ·linarith only [hc,s0,s10,s18,s20,s24,s44,s51,s54,s58,s62,s68,s174,s1259,s1338]
                            ·linarith only [hc,s0,s6,s9,s11,s21,s33,s35,s58,s131,s174,s1222,s1452]
                        ·rcases s54 with s54 | s54
                         ·linarith only [hc,s3,s9,s11,s21,s23,s33,s44,s51,s54,s58,s81,s155,s174,s355,s704]
                         ·linarith only [hc,s9,s11,s18,s21,s33,s44,s54,s58,s63,s68,s81,s155,s174,s355,s704]
                       ·linarith only [hc,s0,s9,s11,s33,s58,s81,s174,s704,s1259]
                      ·linarith only [s3,s11,s58,s879]
                      ·linarith only [hc,s1,s2,s3,s9,s11,s20,s23,s24,s44,s51,s58,s61,s63,s174,s879]
                     ·linarith only [hc,s1,s2,s9,s10,s11,s20,s21,s24,s61,s174,s1259]
                   ·rcases s766 with s766 | s766
                    ·rcases s56 with s56 | s56 | s56
                     ·linarith only [hc,s0,s2,s9,s15,s20,s23,s24,s33,s44,s51,s56,s61,s62,s63,s68,s74,s81,s174,s766]
                     ·linarith only [hc,s0,s2,s15,s18,s20,s21,s24,s35,s44,s51,s56,s62,s63,s68,s174,s561,s766]
                     ·rcases s54 with s54 | s54
                      ·linarith only [hc,s0,s2,s9,s15,s20,s21,s23,s24,s33,s44,s51,s54,s56,s61,s68,s74,s81,s174,s766]
                      ·linarith only [hc,s0,s2,s9,s15,s18,s20,s21,s24,s33,s44,s54,s56,s61,s81]
                    ·rcases s188 with s188 | s188
                     ·linarith only [s0,s6,s15,s35,s60,s68,s174,s188]
                     ·rcases s2003 with s2003 | s2003 | s2003
                      ·linarith only [hc,s0,s2,s9,s20,s24,s25,s34,s44,s60,s61,s63,s68,s174,s188,s766,s2003]
                      ·rcases s56 with s56 | s56 | s56
                       ·linarith only [hc,s0,s2,s9,s15,s20,s23,s24,s44,s51,s56,s61,s62,s63,s68,s174,s2003]
                       ·linarith only [hc,s0,s2,s15,s18,s20,s23,s24,s34,s44,s51,s56,s62,s63,s68,s174,s188,s766]
                       ·rcases s54 with s54 | s54
                        ·rcases s1164 with s1164 | s1164 | s1164
                         ·linarith only [hc,s0,s2,s9,s14,s20,s21,s23,s24,s34,s44,s51,s54,s56,s61,s68,s188,s766,s1164]
                         ·linarith only [hc,s0,s2,s9,s15,s18,s20,s21,s23,s24,s44,s51,s54,s56,s61,s68,s1164]
                         ·linarith only [hc,s0,s2,s9,s14,s15,s18,s20,s23,s24,s34,s51,s54,s56,s61,s68,s188,s766,s1164]
                        ·linarith only [hc,s0,s2,s4,s9,s15,s20,s21,s24,s33,s44,s54,s56,s61,s68,s81,s174]
                      ·linarith only [hc,s0,s2,s9,s14,s15,s20,s21,s23,s24,s34,s51,s61,s63,s68,s188,s766,s2003]
                 ·linarith only [hc,s1,s2,s9,s15,s18,s20,s21,s24,s51,s60,s62,s68,s155,s562]
                ·rcases s1259 with s1259 | s1259
                 ·rcases s174 with s174 | s174
                  ·rcases s879 with s879 | s879
                   ·rcases s115 with s115 | s115
                    ·linarith only [hc,s1,s2,s4,s20,s23,s24,s25,s32,s44,s51,s62,s115,s155,s174,s345,s879]
                    ·rcases s54 with s54 | s54
                     ·linarith only [hc,s1,s2,s3,s9,s20,s21,s24,s44,s54,s60,s62,s115,s174]
                     ·linarith only [hc,s1,s2,s9,s10,s18,s20,s21,s24,s33,s44,s54,s62,s81,s115]
                   ·rcases s704 with s704 | s704
                    ·rcases s63 with s63 | s63
                     ·linarith only [hc,s2,s9,s11,s20,s21,s24,s33,s44,s61,s63,s81,s155,s174,s704,s1259]
                     ·rcases s58 with s58 | s58 | s58
                      ·rcases s82 with s82 | s82
                       ·linarith only [hc,s0,s3,s20,s24,s25,s32,s44,s58,s61,s63,s68,s82,s155,s174,s345,s879]
                       ·rcases s160 with s160 | s160
                        ·rcases s1547 with s1547 | s1547
                         ·rcases s866 with s866 | s866
                          ·rcases s56 with s56 | s56 | s56
                           ·rcases s121 with s121 | s121
                            ·linarith only [hc,s0,s9,s20,s21,s23,s24,s51,s56,s58,s82,s121,s174,s866,s1547]
                            ·linarith only [hc,s0,s9,s20,s21,s23,s24,s51,s56,s58,s62,s82,s121,s174,s866]
                           ·linarith only [hc,s0,s11,s20,s21,s23,s24,s44,s51,s56,s58,s63,s82,s174,s866,s1547]
                           ·rcases s54 with s54 | s54
                            ·linarith only [hc,s0,s9,s11,s20,s21,s23,s24,s44,s51,s54,s56,s58,s61,s82,s174,s866]
                            ·linarith only [hc,s9,s11,s18,s20,s21,s24,s44,s54,s56,s58,s61,s160,s174,s704]
                          ·rcases s1579 with s1579 | s1579
                           ·rcases s1164 with s1164 | s1164 | s1164
                            ·linarith only [hc,s0,s3,s8,s11,s18,s20,s24,s44,s58,s62,s63,s174,s866,s1164,s1579]
                            ·linarith only [hc,s0,s3,s9,s11,s20,s21,s23,s24,s44,s51,s58,s63,s174,s1164,s1547,s1579]
                            ·linarith only [hc,s3,s11,s20,s21,s24,s58,s63,s174,s866,s1164,s1259,s1547,s1579]
                           ·rcases s54 with s54 | s54
                            ·linarith only [hc,s0,s3,s9,s11,s21,s24,s44,s54,s58,s61,s174,s866,s1579]
                            ·linarith only [hc,s3,s9,s11,s18,s21,s24,s44,s54,s58,s61,s75,s160,s174,s704,s866,s1579]
                         ·linarith only [hc,s11,s20,s21,s24,s58,s62,s160,s174,s1259,s1547]
                        ·linarith only [hc,s3,s6,s9,s11,s20,s21,s23,s24,s33,s44,s51,s58,s61,s62,s63,s74,s81,s160,s174]
                      ·linarith only [s3,s11,s58,s879]
                      ·linarith only [hc,s1,s2,s3,s9,s11,s20,s23,s24,s44,s51,s58,s61,s63,s174,s879]
                    ·linarith only [hc,s1,s2,s9,s11,s33,s81,s174,s704,s1259]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s33,s44,s60,s61,s63,s68,s81,s174,s1259]
                   ·rcases s58 with s58 | s58 | s58
                    ·rcases s963 with s963 | s963
                     ·linarith only [s6,s15,s35,s60,s68,s561,s963]
                     ·rcases s1164 with s1164 | s1164 | s1164
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s0,s9,s15,s20,s23,s24,s44,s51,s54,s58,s62,s68,s174,s963,s1164]
                       ·linarith only [hc,s0,s9,s15,s20,s23,s24,s33,s44,s51,s54,s58,s61,s63,s68,s81,s174,s963,s1164]
                      ·rcases s54 with s54 | s54
                       ·rcases s56 with s56 | s56 | s56
                        ·linarith only [hc,s0,s9,s10,s15,s20,s23,s24,s44,s51,s56,s58,s61,s63,s68,s174,s1164]
                        ·linarith only [hc,s0,s15,s18,s20,s23,s24,s44,s51,s54,s56,s58,s62,s68,s174,s1164]
                        ·linarith only [hc,s0,s9,s15,s18,s20,s23,s24,s44,s51,s54,s56,s58,s61,s68,s174,s1164]
                       ·rcases s56 with s56 | s56 | s56
                        ·linarith only [hc,s0,s9,s15,s20,s23,s24,s33,s44,s51,s54,s56,s58,s62,s63,s68,s81,s174,s1164]
                        ·linarith only [hc,s0,s15,s18,s20,s23,s24,s44,s51,s56,s58,s62,s63,s68,s174,s1164]
                        ·linarith only [hc,s0,s9,s15,s18,s20,s23,s24,s33,s44,s51,s54,s56,s58,s61,s68,s81,s174]
                      ·linarith only [hc,s0,s9,s15,s20,s21,s23,s24,s51,s58,s61,s63,s68,s174,s963,s1164]
                    ·linarith only [s3,s15,s58,s60,s174]
                    ·rcases s2003 with s2003 | s2003 | s2003
                     ·rcases s54 with s54 | s54
                      ·linarith only [hc,s1,s2,s3,s15,s20,s24,s32,s44,s54,s58,s60,s62,s174,s345,s2003]
                      ·linarith only [hc,s1,s2,s3,s10,s14,s15,s20,s24,s33,s44,s54,s58,s60,s62,s81,s345,s2003]
                     ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s23,s24,s44,s51,s58,s61,s62,s63,s2003]
                     ·linarith only [hc,s1,s2,s9,s15,s20,s23,s24,s51,s58,s60,s61,s63,s68,s174,s2003]
                 ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s62,s1259]
               ·linarith only [hc,s1,s2,s9,s15,s18,s21,s25,s33,s44,s60,s68,s155,s345]
             ·linarith only [s13,s116,s155]
          ·linarith only [hc,s0,s2,s3,s11,s14,s18,s22,s23,s33,s44,s51,s81,s116,s272,s285]
      ·rcases s54 with s54 | s54
       ·rcases s51 with s51 | s51 | s51
        ·rcases s561 with s561 | s561
         ·rcases s116 with s116 | s116
          ·rcases s333 with s333 | s333 | s333
           ·linarith only [s0,s3,s6,s22,s44,s51,s74,s116,s272,s333]
           ·linarith only [s6,s23,s34,s44,s51,s74,s116,s272,s333,s561]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s2,s3,s9,s14,s20,s21,s22,s23,s24,s51,s61,s116,s272,s333]
            ·linarith only [hc,s2,s3,s9,s14,s20,s21,s22,s23,s24,s51,s61,s116,s272,s333]
            ·linarith only [hc,s2,s3,s9,s10,s14,s20,s21,s22,s23,s24,s51,s61,s116,s272,s333]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s2,s3,s9,s14,s15,s20,s22,s23,s24,s44,s51,s61,s116]
           ·linarith only [hc,s0,s2,s3,s9,s14,s15,s20,s22,s23,s24,s44,s51,s61,s116]
           ·linarith only [hc,s0,s2,s3,s9,s10,s14,s15,s20,s22,s23,s24,s44,s51,s61,s116]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s1,s2,s6,s9,s15,s20,s23,s24,s25,s35,s44,s51,s54,s61,s272,s561]
          ·linarith only [hc,s1,s2,s6,s9,s15,s20,s23,s24,s25,s35,s44,s51,s54,s61,s272,s561]
          ·linarith only [hc,s1,s2,s6,s9,s10,s15,s20,s23,s24,s25,s35,s44,s51,s54,s61,s272,s561]
        ·rcases s879 with s879 | s879
         ·rcases s115 with s115 | s115
          ·rcases s333 with s333 | s333 | s333
           ·linarith only [s1,s2,s14,s16,s44,s54,s115,s272,s333]
           ·rcases s116 with s116 | s116
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s2,s9,s15,s20,s21,s24,s44,s61,s116,s272,s333]
             ·linarith only [hc,s2,s3,s9,s14,s15,s20,s21,s23,s24,s44,s51,s54,s61,s116,s333]
             ·rcases s60 with s60 | s60
              ·linarith only [s4,s6,s14,s21,s23,s51,s60,s74,s115,s116,s333]
              ·rcases s82 with s82 | s82
               ·linarith only [hc,s2,s3,s9,s10,s15,s18,s20,s24,s44,s54,s60,s61,s82,s87,s116]
               ·linarith only [hc,s2,s3,s6,s9,s10,s15,s18,s20,s23,s24,s51,s54,s61,s74,s82,s116]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s44,s61,s116,s333]
             ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s21,s23,s24,s44,s51,s54,s61,s333]
             ·rcases s62 with s62 | s62 | s62
              ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s44,s62,s116,s333]
              ·rcases s60 with s60 | s60
               ·rcases s174 with s174 | s174
                ·linarith only [hc,s1,s2,s4,s9,s20,s23,s24,s44,s51,s60,s62,s115,s116,s174,s333]
                ·rcases s82 with s82 | s82
                 ·rcases s262 with s262 | s262
                  ·rcases s58 with s58 | s58 | s58
                   ·rcases s345 with s345 | s345
                    ·rcases s641 with s641 | s641
                     ·linarith only [hc,s0,s4,s14,s20,s21,s24,s32,s44,s58,s262,s333,s345,s641]
                     ·linarith only [s14,s20,s23,s51,s60,s62,s115,s262,s333,s641]
                    ·linarith only [hc,s0,s9,s15,s18,s23,s33,s44,s51,s58,s60,s116,s174,s333,s345]
                   ·linarith only [hc,s2,s3,s9,s15,s20,s23,s24,s44,s51,s58,s62,s116,s262,s333]
                   ·linarith only [hc,s2,s9,s14,s15,s20,s23,s24,s44,s51,s54,s58,s60,s62,s262,s333]
                  ·linarith only [hc,s1,s2,s9,s10,s15,s20,s24,s44,s61,s82,s116,s262]
                 ·linarith only [hc,s1,s2,s4,s9,s14,s15,s18,s20,s21,s24,s51,s60,s62,s82]
               ·rcases s155 with s155 | s155
                ·rcases s2003 with s2003 | s2003 | s2003
                 ·linarith only [hc,s1,s2,s3,s9,s10,s15,s18,s20,s24,s44,s54,s60,s61,s155,s2003]
                 ·linarith only [hc,s1,s2,s4,s6,s9,s14,s20,s23,s24,s44,s51,s62,s74,s115,s879,s2003]
                 ·rcases s121 with s121 | s121
                  ·linarith only [hc,s1,s2,s4,s9,s15,s20,s23,s24,s51,s54,s62,s121,s155,s879,s2003]
                  ·rcases s56 with s56 | s56 | s56
                   ·rcases s68 with s68 | s68
                    ·linarith only [s60,s68]
                    ·linarith only [hc,s0,s2,s9,s20,s23,s24,s51,s54,s56,s62,s68,s121,s155,s879,s2003]
                   ·linarith only [hc,s1,s2,s3,s10,s14,s15,s20,s21,s24,s54,s56,s60,s61,s2003]
                   ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s21,s24,s54,s56,s60,s61,s2003]
                ·linarith only [s11,s115,s116,s155]
              ·rcases s60 with s60 | s60
               ·rcases s121 with s121 | s121
                ·linarith only [hc,s0,s2,s4,s9,s15,s20,s23,s24,s44,s51,s60,s62,s116,s121,s333]
                ·rcases s562 with s562 | s562
                 ·rcases s50 with s50 | s50
                  ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s44,s50,s116,s333]
                  ·rcases s595 with s595 | s595
                   ·linarith only [hc,s1,s2,s9,s10,s14,s15,s18,s23,s24,s44,s51,s60,s62,s333,s595]
                   ·rcases s56 with s56 | s56 | s56
                    ·linarith only [hc,s0,s2,s9,s14,s20,s23,s24,s44,s51,s56,s60,s62,s115,s116,s333]
                    ·rcases s656 with s656 | s656
                     ·rcases s2584 with s2584 | s2584
                      ·rcases s160 with s160 | s160
                       ·rcases s474 with s474 | s474
                        ·linarith only [s4,s21,s23,s33,s44,s50,s51,s54,s56,s60,s121,s160,s474,s595,s2584]
                        ·linarith only [s8,s10,s14,s20,s21,s24,s32,s61,s115,s160,s474,s656]
                       ·linarith only [hc,s2,s4,s10,s14,s20,s23,s24,s44,s51,s54,s56,s60,s61,s115,s116,s160]
                      ·linarith only [hc,s0,s2,s15,s20,s21,s24,s44,s56,s333,s2584]
                     ·linarith only [hc,s0,s2,s4,s10,s14,s15,s20,s23,s24,s51,s56,s60,s61,s562,s656]
                    ·rcases s345 with s345 | s345
                     ·linarith only [s4,s14,s20,s23,s24,s32,s51,s56,s60,s61,s115,s345]
                     ·linarith only [hc,s1,s2,s9,s15,s18,s23,s33,s44,s51,s60,s116,s121,s333,s345]
                 ·linarith only [hc,s1,s2,s9,s15,s20,s21,s24,s62,s116,s562]
               ·rcases s562 with s562 | s562
                ·rcases s2003 with s2003 | s2003 | s2003
                 ·rcases s262 with s262 | s262
                  ·linarith only [hc,s2,s3,s9,s15,s18,s20,s24,s44,s54,s60,s62,s116,s262,s2003]
                  ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s20,s24,s44,s60,s62,s262,s2003]
                 ·linarith only [hc,s1,s2,s4,s6,s9,s14,s20,s23,s24,s44,s51,s62,s74,s115,s879,s2003]
                 ·linarith only [hc,s2,s9,s14,s15,s20,s21,s23,s24,s51,s54,s62,s116,s562,s879,s2003]
                ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s20,s21,s24,s60,s62,s562]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s21,s23,s24,s51,s54,s61,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s20,s21,s23,s24,s51,s54,s61,s272,s333]
            ·rcases s56 with s56 | s56 | s56
             ·rcases s60 with s60 | s60
              ·rcases s127 with s127 | s127
               ·linarith only [s3,s14,s23,s51,s54,s56,s115,s127,s272,s333]
               ·linarith only [s0,s14,s23,s51,s56,s60,s115,s127,s272,s333]
              ·rcases s266 with s266 | s266
               ·rcases s174 with s174 | s174
                ·linarith only [s3,s23,s51,s54,s56,s115,s174,s266,s333,s879]
                ·rcases s68 with s68 | s68
                 ·linarith only [s60,s68]
                 ·linarith only [hc,s0,s2,s9,s10,s15,s20,s23,s24,s51,s54,s56,s60,s61,s68,s174,s333]
               ·linarith only [hc,s0,s2,s9,s10,s15,s20,s21,s24,s61,s266,s272]
             ·linarith only [hc,s1,s2,s3,s10,s14,s15,s20,s21,s23,s24,s51,s54,s56,s61,s272,s333]
             ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s21,s23,s24,s51,s54,s56,s61,s272,s333]
          ·rcases s333 with s333 | s333 | s333
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [hc,s1,s2,s3,s9,s14,s18,s20,s22,s24,s44,s51,s54,s62,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s18,s20,s22,s24,s44,s51,s54,s62,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s18,s20,s22,s24,s44,s51,s54,s62,s272,s333]
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [hc,s1,s2,s9,s20,s21,s24,s44,s62,s115,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s18,s20,s21,s24,s44,s51,s54,s62,s115,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s20,s21,s22,s24,s44,s51,s54,s62,s115]
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [hc,s1,s2,s3,s9,s14,s20,s21,s22,s24,s51,s54,s62,s115,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s18,s20,s21,s24,s51,s54,s62,s115,s272,s333]
            ·linarith only [hc,s1,s2,s3,s9,s14,s20,s21,s22,s24,s51,s54,s62,s115,s333]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s20,s21,s24,s44,s54,s61,s879]
          ·linarith only [hc,s2,s3,s9,s11,s15,s18,s19,s20,s21,s24,s44,s54,s61,s879]
          ·rcases s82 with s82 | s82
           ·linarith only [hc,s1,s2,s3,s9,s10,s11,s15,s18,s20,s24,s44,s54,s61,s82,s879]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s1,s2,s3,s6,s9,s11,s15,s18,s20,s21,s24,s33,s44,s61,s63,s74,s81,s879]
            ·rcases s58 with s58 | s58 | s58
             ·rcases s562 with s562 | s562
              ·rcases s2003 with s2003 | s2003 | s2003
               ·linarith only [hc,s0,s3,s9,s15,s18,s20,s24,s54,s58,s61,s63,s82,s562,s879,s2003]
               ·rcases s50 with s50 | s50
                ·linarith only [hc,s0,s6,s9,s11,s15,s20,s21,s24,s50,s58,s74,s82,s2003]
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [hc,s0,s6,s9,s11,s15,s20,s21,s24,s58,s62,s74,s82,s2003]
                 ·rcases s866 with s866 | s866
                  ·rcases s1578 with s1578 | s1578
                   ·linarith only [hc,s0,s9,s14,s15,s20,s21,s23,s24,s44,s51,s54,s58,s61,s866,s1578,s2003]
                   ·rcases s56 with s56 | s56 | s56
                    ·rcases s753 with s753 | s753
                     ·rcases s119 with s119 | s119
                      ·rcases s68 with s68 | s68
                       ·linarith only [s68,s879]
                       ·linarith only [hc,s0,s15,s20,s21,s24,s51,s56,s58,s62,s68,s82,s119,s866]
                      ·rcases s121 with s121 | s121
                       ·linarith only [s20,s24,s32,s51,s56,s62,s119,s121,s753,s866]
                       ·rcases s115 with s115 | s115
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s879]
                         ·linarith only [hc,s0,s9,s20,s23,s24,s44,s51,s54,s56,s58,s62,s68,s115,s121,s879]
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s879]
                         ·linarith only [hc,s0,s3,s9,s20,s21,s24,s44,s51,s54,s58,s61,s62,s63,s68,s115,s879]
                     ·linarith only [hc,s0,s6,s9,s11,s15,s21,s33,s58,s74,s82,s753,s2003]
                    ·rcases s68 with s68 | s68
                     ·linarith only [s68,s879]
                     ·linarith only [hc,s0,s15,s18,s20,s21,s24,s44,s51,s54,s56,s58,s62,s68,s866,s2003]
                    ·linarith only [hc,s0,s9,s14,s15,s21,s23,s24,s44,s51,s54,s56,s58,s61,s866,s1578,s2003]
                  ·rcases s1164 with s1164 | s1164 | s1164
                   ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s44,s54,s58,s61,s63,s866,s1164]
                   ·rcases s1059 with s1059 | s1059
                    ·rcases s56 with s56 | s56 | s56
                     ·linarith only [hc,s0,s6,s9,s14,s20,s21,s23,s24,s44,s51,s56,s58,s62,s74,s1059,s1164]
                     ·linarith only [hc,s0,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s62,s1059,s1164]
                     ·linarith only [hc,s0,s9,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s61,s1059,s1164]
                    ·rcases s1259 with s1259 | s1259
                     ·rcases s162 with s162 | s162
                      ·rcases s1547 with s1547 | s1547
                       ·linarith only [hc,s0,s3,s9,s14,s15,s20,s21,s24,s44,s58,s63,s162,s1059,s1547]
                       ·rcases s474 with s474 | s474
                        ·linarith only [hc,s3,s9,s11,s15,s18,s33,s50,s51,s58,s62,s474,s1259,s1547]
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s1059]
                         ·linarith only [hc,s9,s15,s18,s20,s21,s24,s32,s44,s51,s58,s62,s63,s68,s162,s474,s1059,s1259]
                      ·linarith only [hc,s0,s3,s9,s14,s15,s20,s21,s24,s44,s54,s58,s61,s162,s1059]
                     ·linarith only [hc,s0,s3,s9,s15,s18,s20,s24,s51,s58,s62,s1259]
                   ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s24,s51,s54,s58,s62,s562,s1164]
                 ·rcases s866 with s866 | s866
                  ·rcases s1259 with s1259 | s1259
                   ·rcases s1578 with s1578 | s1578
                    ·linarith only [hc,s0,s9,s14,s15,s20,s21,s23,s24,s44,s51,s54,s58,s61,s866,s1578,s2003]
                    ·rcases s56 with s56 | s56 | s56
                     ·rcases s1547 with s1547 | s1547
                      ·rcases s121 with s121 | s121
                       ·linarith only [hc,s0,s9,s10,s15,s21,s23,s24,s51,s56,s58,s82,s121,s866,s1547,s1578]
                       ·rcases s68 with s68 | s68
                        ·linarith only [s68,s879]
                        ·rcases s174 with s174 | s174
                         ·linarith only [hc,s0,s3,s9,s21,s24,s44,s54,s58,s62,s63,s121,s174,s879,s1578]
                         ·linarith only [hc,s0,s9,s10,s15,s23,s24,s51,s56,s58,s62,s68,s82,s174,s866,s1578]
                      ·linarith only [hc,s3,s10,s15,s21,s24,s56,s58,s62,s1259,s1547,s1578]
                     ·rcases s121 with s121 | s121
                      ·linarith only [hc,s0,s10,s15,s20,s21,s23,s24,s44,s51,s54,s56,s58,s61,s82,s121,s866]
                      ·rcases s68 with s68 | s68
                       ·linarith only [s68,s879]
                       ·rcases s1164 with s1164 | s1164 | s1164
                        ·linarith only [hc,s0,s10,s20,s21,s23,s24,s44,s51,s54,s56,s58,s61,s68,s121,s879,s1164]
                        ·linarith only [hc,s0,s4,s6,s10,s14,s20,s21,s23,s24,s44,s51,s56,s58,s61,s74,s866,s1164]
                        ·linarith only [hc,s20,s21,s23,s24,s51,s54,s56,s58,s61,s63,s68,s121,s879,s1164,s1259]
                     ·linarith only [hc,s0,s9,s14,s15,s21,s23,s24,s44,s51,s54,s56,s58,s61,s866,s1578,s2003]
                   ·linarith only [hc,s0,s4,s9,s14,s15,s20,s23,s24,s51,s58,s62,s562,s866,s1259]
                  ·rcases s1164 with s1164 | s1164 | s1164
                   ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s44,s54,s58,s62,s866,s1164]
                   ·rcases s1059 with s1059 | s1059
                    ·rcases s56 with s56 | s56 | s56
                     ·linarith only [hc,s0,s6,s9,s14,s20,s21,s23,s24,s44,s51,s56,s58,s62,s74,s1059,s1164]
                     ·linarith only [hc,s0,s10,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s61,s1059,s1164]
                     ·linarith only [hc,s0,s9,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s61,s1059,s1164]
                    ·rcases s162 with s162 | s162
                     ·rcases s2346 with s2346 | s2346
                      ·linarith only [hc,s0,s3,s9,s14,s15,s20,s21,s24,s44,s58,s63,s162,s1059,s2346]
                      ·linarith only [hc,s0,s3,s14,s15,s20,s21,s24,s44,s58,s62,s63,s162,s1059,s2346]
                     ·linarith only [hc,s0,s3,s9,s14,s15,s20,s21,s24,s44,s54,s58,s61,s162,s1059]
                   ·linarith only [hc,s0,s3,s9,s14,s20,s21,s23,s24,s51,s54,s58,s62,s562,s1164]
               ·linarith only [hc,s0,s3,s9,s14,s20,s21,s23,s24,s51,s54,s58,s61,s63,s562,s2003]
              ·linarith only [hc,s0,s3,s9,s10,s11,s15,s18,s20,s21,s24,s58,s61,s562,s879]
             ·linarith only [s3,s11,s58,s879]
             ·rcases s62 with s62 | s62 | s62
              ·linarith only [hc,s1,s2,s3,s9,s11,s15,s20,s23,s24,s51,s58,s62,s82,s879]
              ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s23,s24,s44,s51,s54,s58,s62,s82]
              ·linarith only [hc,s1,s2,s3,s9,s14,s15,s20,s23,s24,s44,s51,s54,s58,s62,s82]
        ·linarith only [hc,s1,s2,s9,s14,s18,s19,s23,s33,s42,s43,s44,s51,s54,s81,s272]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s1,s2,s6,s9,s10,s14,s18,s21,s23,s33,s44,s51,s54,s74,s81,s272]
        ·rcases s333 with s333 | s333 | s333
         ·linarith only [hc,s1,s2,s9,s10,s15,s18,s19,s27,s33,s42,s44,s54,s81,s272,s333]
         ·rcases s594 with s594 | s594
          ·rcases s155 with s155 | s155
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [hc,s0,s2,s6,s9,s10,s14,s15,s23,s33,s44,s51,s54,s56,s74,s81,s155,s594]
            ·rcases s2003 with s2003 | s2003 | s2003
             ·linarith only [hc,s1,s2,s6,s10,s15,s18,s33,s44,s54,s56,s74,s81,s155,s2003]
             ·linarith only [hc,s1,s2,s4,s6,s10,s14,s21,s23,s33,s44,s51,s54,s56,s74,s81,s594,s2003]
             ·linarith only [hc,s1,s2,s4,s6,s10,s15,s18,s21,s33,s54,s56,s74,s81,s155,s594,s2003]
            ·linarith only [hc,s0,s2,s4,s6,s9,s15,s18,s21,s33,s44,s54,s56,s74,s81,s155,s594]
           ·linarith only [hc,s2,s4,s6,s9,s10,s13,s20,s21,s23,s24,s33,s40,s51,s54,s74,s81,s155,s333,s594]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s20,s21,s24,s44,s61,s333,s594]
           ·linarith only [hc,s1,s2,s9,s10,s15,s18,s20,s21,s24,s33,s44,s54,s61,s81,s333]
           ·rcases s231 with s231 | s231
            ·rcases s262 with s262 | s262
             ·linarith only [hc,s1,s2,s9,s10,s15,s18,s21,s33,s44,s54,s81,s262]
             ·rcases s82 with s82 | s82
              ·linarith only [hc,s1,s2,s3,s9,s10,s11,s15,s18,s20,s24,s44,s61,s82,s262,s594]
              ·rcases s58 with s58 | s58 | s58
               ·rcases s62 with s62 | s62 | s62
                ·linarith only [hc,s0,s9,s15,s20,s21,s24,s58,s62,s82,s272]
                ·rcases s879 with s879 | s879
                 ·rcases s68 with s68 | s68
                  ·linarith only [s68,s594]
                  ·rcases s56 with s56 | s56 | s56
                   ·linarith only [hc,s0,s9,s15,s20,s21,s24,s51,s56,s58,s62,s68,s82,s879]
                   ·linarith only [hc,s0,s4,s15,s20,s21,s24,s51,s56,s58,s62,s68,s82,s879]
                   ·linarith only [hc,s0,s4,s9,s15,s20,s21,s23,s24,s51,s56,s58,s61,s68,s82,s879]
                 ·rcases s562 with s562 | s562
                  ·rcases s2003 with s2003 | s2003 | s2003
                   ·linarith only [s82,s262,s562,s2003]
                   ·rcases s704 with s704 | s704
                    ·rcases s50 with s50 | s50
                     ·linarith only [hc,s0,s3,s9,s15,s18,s20,s23,s24,s32,s50,s51,s58,s82,s231,s879]
                     ·rcases s866 with s866 | s866
                      ·rcases s160 with s160 | s160
                       ·rcases s2341 with s2341 | s2341
                        ·rcases s56 with s56 | s56 | s56
                         ·rcases s68 with s68 | s68
                          ·linarith only [s68,s879]
                          ·linarith only [hc,s0,s9,s15,s20,s23,s24,s51,s56,s58,s68,s82,s866,s2341]
                         ·linarith only [hc,s0,s3,s15,s18,s20,s23,s24,s44,s51,s56,s58,s262,s2341]
                         ·linarith only [hc,s0,s9,s14,s15,s18,s20,s21,s24,s44,s54,s56,s58,s704,s2341]
                        ·rcases s544 with s544 | s544
                         ·linarith only [hc,s6,s15,s18,s20,s24,s32,s35,s51,s62,s75,s81,s160,s544,s704,s866,s2341]
                         ·rcases s1222 with s1222 | s1222
                          ·rcases s766 with s766 | s766
                           ·linarith only [s18,s20,s21,s51,s62,s74,s160,s262,s766,s866,s2003,s2341]
                           ·linarith only [hc,s3,s9,s14,s18,s20,s23,s24,s34,s44,s51,s58,s62,s160,s262,s544,s766,s879,s1222]
                          ·rcases s1317 with s1317 | s1317
                           ·linarith only [s9,s18,s20,s33,s50,s51,s62,s160,s866,s1222,s1317,s2341]
                           ·linarith only [hc,s0,s6,s10,s15,s18,s20,s21,s24,s54,s58,s74,s82,s1317,s2341]
                       ·linarith only [hc,s4,s6,s9,s11,s15,s20,s21,s24,s44,s51,s58,s62,s74,s160,s262,s866]
                      ·rcases s1164 with s1164 | s1164 | s1164
                       ·linarith only [hc,s3,s9,s10,s11,s15,s18,s20,s24,s44,s54,s58,s61,s262,s704,s866,s1164]
                       ·rcases s1259 with s1259 | s1259
                        ·rcases s53 with s53 | s53
                         ·linarith only [hc,s6,s9,s10,s14,s15,s18,s20,s21,s44,s53,s54,s58,s74,s1164,s1259]
                         ·rcases s56 with s56 | s56 | s56
                          ·rcases s1059 with s1059 | s1059
                           ·linarith only [hc,s9,s10,s14,s20,s21,s44,s53,s56,s58,s1059,s1164,s1259]
                           ·rcases s2346 with s2346 | s2346
                            ·rcases s63 with s63 | s63
                             ·linarith only [hc,s3,s14,s15,s18,s20,s21,s44,s53,s56,s58,s63,s704,s1059]
                             ·rcases s68 with s68 | s68
                              ·linarith only [s68,s1059]
                              ·linarith only [hc,s0,s9,s15,s20,s21,s23,s24,s44,s51,s54,s56,s58,s63,s68,s704,s1059,s2346]
                            ·rcases s2341 with s2341 | s2341
                             ·linarith only [hc,s0,s9,s15,s20,s24,s44,s58,s262,s2341,s2346]
                             ·rcases s121 with s121 | s121
                              ·linarith only [hc,s1,s3,s10,s15,s18,s20,s24,s44,s54,s56,s75,s121,s1164,s1259,s2341,s2346]
                              ·rcases s68 with s68 | s68
                               ·linarith only [s68,s1059]
                               ·linarith only [hc,s3,s9,s10,s20,s24,s44,s53,s54,s56,s58,s68,s75,s121,s1059,s2341,s2346]
                          ·linarith only [hc,s0,s10,s14,s15,s18,s20,s21,s24,s44,s54,s56,s58,s75,s262,s1164]
                          ·linarith only [hc,s9,s14,s15,s18,s20,s21,s33,s44,s53,s54,s56,s58,s81,s704]
                        ·linarith only [hc,s0,s9,s10,s15,s20,s21,s24,s58,s61,s1259]
                       ·linarith only [hc,s3,s9,s10,s14,s15,s18,s20,s21,s24,s33,s51,s54,s58,s62,s81,s704,s1164]
                    ·linarith only [hc,s0,s9,s10,s11,s15,s20,s24,s33,s58,s61,s75,s81,s562,s704]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s9,s14,s15,s18,s21,s33,s54,s58,s63,s81,s562,s2003]
                    ·linarith only [hc,s0,s3,s9,s14,s15,s18,s20,s21,s24,s33,s54,s58,s61,s63,s81,s562,s2003]
                  ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s51,s58,s62,s562,s879]
                ·rcases s879 with s879 | s879
                 ·rcases s56 with s56 | s56 | s56
                  ·linarith only [hc,s0,s9,s14,s15,s20,s21,s23,s24,s51,s56,s58,s62,s82,s879]
                  ·linarith only [hc,s0,s14,s15,s18,s20,s23,s24,s51,s56,s58,s62,s82,s879]
                  ·linarith only [hc,s0,s9,s14,s15,s18,s20,s23,s24,s51,s56,s58,s61,s82,s879]
                 ·rcases s2003 with s2003 | s2003 | s2003
                  ·linarith only [hc,s0,s3,s11,s15,s18,s20,s24,s32,s58,s62,s82,s231,s262,s879,s2003]
                  ·rcases s1259 with s1259 | s1259
                   ·rcases s866 with s866 | s866
                    ·rcases s56 with s56 | s56 | s56
                     ·rcases s355 with s355 | s355
                      ·rcases s1547 with s1547 | s1547
                       ·rcases s121 with s121 | s121
                        ·linarith only [hc,s0,s9,s15,s20,s21,s23,s24,s51,s56,s58,s82,s121,s866,s1547]
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s879]
                         ·linarith only [hc,s0,s9,s10,s20,s21,s23,s24,s44,s51,s54,s56,s58,s62,s68,s121,s355]
                       ·linarith only [hc,s3,s15,s20,s21,s24,s56,s58,s62,s1259,s1547]
                      ·linarith only [hc,s0,s9,s11,s15,s21,s23,s33,s44,s51,s56,s58,s81,s355,s866,s2003]
                     ·rcases s68 with s68 | s68
                      ·linarith only [s68,s879]
                      ·rcases s1164 with s1164 | s1164 | s1164
                       ·linarith only [hc,s0,s10,s15,s18,s20,s21,s24,s44,s54,s56,s58,s68,s75,s262,s879,s1164]
                       ·linarith only [hc,s0,s4,s6,s10,s14,s20,s21,s23,s24,s44,s51,s56,s58,s61,s74,s866,s1164]
                       ·linarith only [hc,s10,s15,s20,s21,s24,s56,s58,s61,s262,s1164,s1259]
                     ·linarith only [hc,s0,s9,s15,s18,s20,s21,s24,s33,s44,s54,s56,s58,s61,s81]
                    ·rcases s1164 with s1164 | s1164 | s1164
                     ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s44,s58,s62,s262,s866,s1164]
                     ·rcases s1059 with s1059 | s1059
                      ·rcases s56 with s56 | s56 | s56
                       ·linarith only [hc,s9,s14,s20,s21,s23,s24,s44,s51,s56,s58,s62,s1059,s1164,s1259]
                       ·linarith only [hc,s0,s10,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s61,s1059,s1164]
                       ·linarith only [hc,s0,s9,s14,s15,s18,s20,s23,s24,s44,s51,s56,s58,s61,s1059,s1164]
                      ·rcases s1578 with s1578 | s1578
                       ·linarith only [hc,s0,s3,s9,s15,s18,s20,s23,s24,s33,s44,s51,s54,s58,s61,s81,s1578]
                       ·rcases s159 with s159 | s159
                        ·rcases s56 with s56 | s56 | s56
                         ·rcases s2341 with s2341 | s2341
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s6,s9,s14,s15,s21,s24,s33,s44,s58,s63,s74,s81,s159,s1164,s2341]
                           ·linarith only [hc,s0,s3,s9,s14,s15,s21,s24,s44,s58,s63,s159,s1059,s2341]
                          ·linarith only [hc,s3,s10,s14,s15,s18,s20,s21,s24,s44,s54,s56,s58,s62,s75,s1059,s2341]
                         ·linarith only [hc,s0,s10,s14,s15,s18,s20,s21,s24,s44,s54,s56,s58,s75,s262,s1164]
                         ·linarith only [hc,s0,s3,s9,s15,s18,s23,s24,s33,s44,s51,s54,s56,s58,s61,s81,s159]
                        ·linarith only [hc,s0,s3,s9,s15,s18,s23,s24,s33,s44,s51,s54,s58,s61,s81,s159,s1578]
                     ·linarith only [hc,s9,s15,s20,s21,s24,s58,s62,s262,s1164,s1259]
                   ·linarith only [hc,s0,s3,s9,s15,s18,s20,s23,s24,s51,s58,s62,s1259]
                  ·linarith only [hc,s0,s9,s15,s20,s21,s24,s58,s62,s262,s2003]
               ·linarith only [s3,s11,s58,s594]
               ·linarith only [hc,s1,s2,s3,s9,s10,s15,s20,s23,s24,s33,s44,s51,s54,s58,s61,s81]
            ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s21,s33,s44,s231,s333,s594]
         ·rcases s1259 with s1259 | s1259
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s1,s2,s9,s10,s15,s18,s20,s21,s24,s33,s54,s61,s81,s272,s333]
           ·linarith only [hc,s1,s2,s9,s10,s15,s18,s19,s20,s21,s33,s54,s61,s81,s333]
           ·linarith only [hc,s2,s9,s10,s15,s18,s20,s21,s24,s33,s54,s61,s81,s333,s1259]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s1,s2,s9,s10,s15,s18,s20,s21,s24,s33,s54,s61,s81,s272,s333]
           ·linarith only [hc,s1,s2,s9,s10,s15,s18,s19,s20,s21,s33,s54,s61,s81,s333]
           ·linarith only [hc,s1,s2,s9,s10,s15,s20,s21,s24,s61,s1259]
        ·linarith only [hc,s1,s2,s9,s10,s15,s17,s18,s19,s23,s33,s42,s44,s51,s54,s81,s272]
     ·rcases s74 with s74 | s74
      ·rcases s285 with s285 | s285
       ·linarith only [hc,s0,s2,s9,s11,s15,s19,s33,s42,s43,s81,s285]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s2,s6,s10,s15,s18,s20,s24,s25,s33,s40,s44,s61,s74,s81,s272,s285]
        ·rcases s54 with s54 | s54
         ·linarith only [hc,s0,s2,s6,s10,s15,s20,s24,s25,s33,s40,s44,s54,s61,s74,s81,s272,s285]
         ·linarith only [hc,s0,s2,s6,s9,s10,s15,s18,s19,s20,s33,s44,s54,s61,s74,s81,s272,s285]
        ·linarith only [hc,s1,s2,s6,s10,s15,s20,s21,s24,s61,s74,s272,s285]
      ·rcases s1386 with s1386 | s1386
       ·rcases s333 with s333 | s333 | s333
        ·rcases s62 with s62 | s62 | s62
         ·rcases s231 with s231 | s231
          ·rcases s127 with s127 | s127
           ·rcases s155 with s155 | s155
            ·linarith only [hc,s0,s2,s9,s14,s15,s18,s20,s24,s25,s44,s62,s155,s333]
            ·linarith only [hc,s2,s9,s18,s20,s24,s25,s26,s44,s62,s127,s155,s333]
           ·rcases s155 with s155 | s155
            ·linarith only [hc,s0,s2,s9,s14,s15,s20,s24,s44,s62,s127,s155,s333]
            ·linarith only [hc,s0,s2,s20,s24,s26,s32,s44,s62,s127,s155,s231,s333]
          ·linarith only [hc,s0,s2,s9,s11,s15,s16,s18,s25,s33,s44,s231,s333]
         ·rcases s403 with s403 | s403
          ·rcases s51 with s51 | s51 | s51
           ·rcases s59 with s59 | s59 | s59 | s59 | s59
            ·linarith only [hc,s3,s9,s14,s15,s16,s18,s20,s22,s24,s44,s51,s59,s62,s333,s403]
            ·linarith only [s15,s59,s87,s403]
            ·linarith only [s3,s6,s16,s18,s22,s51,s59,s74,s403]
            ·linarith only [s59,s403]
            ·linarith only [s6,s15,s16,s18,s59,s74,s87,s403]
           ·linarith only [s3,s5,s6,s15,s18,s22,s51,s74,s87,s403]
           ·linarith only [hc,s3,s5,s6,s15,s18,s19,s22,s27,s33,s35,s43,s51,s74,s81,s87,s130,s403]
          ·rcases s127 with s127 | s127
           ·rcases s54 with s54 | s54
            ·rcases s51 with s51 | s51 | s51
             ·rcases s257 with s257 | s257
              ·linarith only [hc,s0,s2,s3,s9,s14,s20,s22,s24,s44,s51,s127,s257,s333,s403]
              ·linarith only [hc,s0,s2,s3,s9,s14,s20,s22,s24,s44,s51,s62,s257,s272,s403]
             ·linarith only [hc,s2,s3,s9,s14,s18,s20,s22,s24,s44,s51,s54,s62,s127,s333,s403]
             ·linarith only [hc,s2,s3,s9,s18,s22,s27,s30,s33,s44,s51,s54,s81,s127,s333,s403]
            ·linarith only [hc,s2,s9,s10,s15,s18,s19,s25,s30,s33,s43,s44,s54,s81,s127,s333]
           ·rcases s231 with s231 | s231
            ·rcases s155 with s155 | s155
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s1,s2,s9,s14,s19,s20,s24,s44,s51,s62,s127,s155,s333]
              ·linarith only [hc,s1,s2,s3,s9,s14,s15,s18,s20,s24,s44,s51,s62,s127,s155,s333]
              ·linarith only [hc,s1,s2,s14,s15,s18,s19,s20,s30,s33,s44,s51,s62,s81,s127,s231,s333]
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s0,s2,s9,s20,s24,s32,s44,s51,s62,s127,s155,s231,s333,s403]
              ·linarith only [hc,s2,s3,s9,s11,s18,s20,s24,s32,s44,s51,s62,s127,s155,s231,s333,s403]
              ·linarith only [hc,s2,s3,s18,s19,s20,s22,s33,s43,s44,s51,s81,s83,s155,s231,s333,s403,s1386]
            ·linarith only [hc,s0,s2,s9,s11,s15,s33,s44,s127,s231,s333,s403]
         ·linarith only [hc,s2,s5,s6,s14,s16,s18,s19,s20,s24,s25,s35,s62,s130,s272,s333]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s2,s6,s9,s11,s15,s20,s21,s24,s61,s74,s83,s272,s333]
         ·linarith only [hc,s2,s6,s9,s11,s15,s20,s21,s24,s61,s74,s83,s272,s333]
         ·linarith only [hc,s2,s6,s9,s10,s11,s15,s20,s21,s24,s61,s74,s83,s272,s333]
        ·rcases s285 with s285 | s285
         ·linarith only [hc,s2,s9,s15,s18,s19,s20,s25,s33,s42,s43,s81,s272,s285,s333,s1386]
         ·rcases s3544 with s3544 | s3544
          ·rcases s561 with s561 | s561
           ·rcases s54 with s54 | s54
            ·rcases s115 with s115 | s115
             ·rcases s116 with s116 | s116
              ·rcases s155 with s155 | s155
               ·linarith only [s14,s116,s155]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s2,s9,s16,s18,s20,s24,s25,s32,s61,s115,s155,s272,s333,s3544]
                ·rcases s160 with s160 | s160
                 ·linarith only [s9,s16,s20,s24,s26,s32,s54,s61,s115,s155,s160,s3544]
                 ·rcases s59 with s59 | s59 | s59 | s59 | s59
                  ·linarith only [hc,s9,s14,s15,s16,s20,s24,s54,s59,s61,s87,s160,s272,s333]
                  ·linarith only [hc,s2,s9,s15,s16,s20,s24,s54,s59,s61,s87,s160,s272,s333]
                  ·linarith only [s14,s59,s115]
                  ·linarith only [hc,s2,s9,s15,s16,s20,s24,s54,s59,s61,s155,s160,s272,s333]
                  ·linarith only [hc,s2,s6,s9,s15,s20,s24,s59,s61,s74,s87,s160,s272,s333]
                ·rcases s56 with s56 | s56 | s56
                 ·linarith only [s3,s9,s10,s20,s21,s24,s32,s56,s61,s115,s116,s155,s3544]
                 ·linarith only [hc,s2,s10,s15,s16,s18,s20,s21,s24,s54,s56,s61,s155,s333]
                 ·linarith only [hc,s2,s9,s15,s16,s18,s20,s21,s24,s54,s56,s61,s155,s333]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s0,s2,s9,s14,s15,s20,s24,s25,s54,s61,s116,s272,s333]
               ·linarith only [hc,s0,s2,s9,s14,s15,s20,s24,s25,s54,s61,s116,s272,s333]
               ·linarith only [hc,s0,s2,s9,s10,s15,s20,s24,s61,s116,s272]
             ·rcases s62 with s62 | s62 | s62
              ·linarith only [hc,s0,s2,s9,s14,s16,s18,s20,s24,s54,s62,s115,s272,s333]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s0,s2,s3,s6,s9,s16,s18,s20,s21,s22,s24,s35,s51,s62,s115,s130,s333]
               ·linarith only [hc,s0,s2,s3,s9,s16,s18,s20,s22,s24,s51,s62,s115,s272,s333]
               ·linarith only [hc,s0,s2,s3,s9,s18,s19,s20,s21,s22,s33,s51,s62,s81,s115,s333]
              ·linarith only [hc,s2,s9,s16,s18,s20,s24,s62,s115,s272]
            ·linarith only [hc,s2,s6,s9,s10,s14,s18,s20,s33,s34,s54,s74,s81,s272,s285,s333,s561,s1386]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s1,s2,s6,s9,s15,s18,s20,s24,s25,s32,s35,s61,s272,s333,s561,s3544]
            ·linarith only [hc,s1,s2,s6,s9,s15,s18,s20,s24,s25,s32,s35,s61,s272,s333,s561,s3544]
            ·linarith only [hc,s2,s6,s9,s10,s15,s19,s20,s24,s32,s35,s61,s83,s272,s561,s3544]
          ·linarith only [hc,s2,s11,s15,s16,s18,s25,s33,s83,s272,s333,s3544]
       ·rcases s285 with s285 | s285
        ·linarith only [hc,s1,s2,s9,s11,s15,s19,s33,s40,s81,s83,s285,s1386]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s2,s11,s15,s16,s18,s24,s33,s61,s83,s285,s1386]
         ·rcases s160 with s160 | s160
          ·linarith only [hc,s2,s15,s18,s20,s24,s25,s33,s61,s81,s83,s160,s285,s1386]
          ·rcases s59 with s59 | s59 | s59 | s59 | s59
           ·linarith only [hc,s9,s15,s16,s18,s20,s24,s25,s33,s59,s61,s81,s160,s1386]
           ·linarith only [hc,s2,s9,s15,s18,s20,s24,s25,s44,s59,s61,s87,s160,s272]
           ·linarith only [hc,s2,s6,s9,s14,s18,s20,s24,s25,s33,s35,s59,s61,s81,s130,s1386]
           ·linarith only [hc,s2,s9,s15,s18,s20,s24,s25,s33,s59,s61,s81,s160,s1386]
           ·linarith only [hc,s2,s6,s9,s11,s15,s20,s24,s44,s59,s61,s74,s160,s272]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [hc,s2,s3,s10,s11,s15,s24,s26,s33,s56,s61,s83,s272,s285,s1386]
          ·linarith only [hc,s2,s10,s15,s20,s24,s26,s56,s61,s272]
          ·linarith only [hc,s2,s5,s6,s9,s15,s20,s21,s24,s33,s56,s61,s87,s272,s285,s1386]
    ·rcases s155 with s155 | s155
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s1,s2,s5,s9,s14,s20,s24,s34,s61,s83,s130,s155]
      ·linarith only [hc,s1,s2,s5,s9,s14,s18,s20,s24,s25,s34,s61,s130,s155]
      ·linarith only [hc,s1,s2,s5,s9,s10,s14,s20,s21,s24,s34,s61,s83,s130,s155]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s2,s5,s9,s16,s18,s20,s24,s34,s61,s83,s130,s155]
      ·linarith only [hc,s2,s5,s9,s16,s18,s20,s24,s25,s34,s61,s130,s155]
      ·linarith only [hc,s2,s5,s9,s10,s14,s16,s18,s20,s21,s24,s34,s61,s83,s130]
 ·rcases s127 with s127 | s127
  ·rcases s61 with s61 | s61 | s61
   ·linarith only [hc,s1,s2,s9,s15,s16,s18,s20,s24,s61,s83]
   ·linarith only [hc,s1,s2,s9,s14,s16,s18,s20,s24,s25,s61,s83,s127]
   ·linarith only [hc,s2,s9,s10,s14,s18,s20,s21,s24,s25,s61,s83,s127]
  ·rcases s61 with s61 | s61 | s61
   ·linarith only [hc,s1,s2,s9,s15,s16,s18,s20,s24,s61,s83]
   ·linarith only [hc,s1,s2,s9,s15,s16,s18,s20,s24,s61,s83,s127]
   ·linarith only [hc,s1,s2,s9,s10,s15,s19,s20,s21,s24,s61,s83]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
