import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 11626900 in
theorem companionFrame53_1 {k l s a d o Z i b t R H T g e m C J W : ℤ}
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
  (s28 : 0 ≤ 1+2*o+i)
  (s29 : 0 ≤ a+i+2*R+m)
  (s30 : 0 ≤ -d+o-Z+i)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32 : 0 ≤ l+2*a-o-2*t+2*J)
  (s33 : 0 ≤ -l-2*a+o+2*t-2*J)
  (s34 : 0 ≤ -k+2*a-4*H+2*W)
  (s35 : 0 ≤ k-2*a+4*H-2*W)
  (s40 : 0 ≤ 9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (s41 : 0 ≤ 17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (s42 : 0 ≤ 7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (s43 : 0 ≤ 17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (s50 : 0 ≤ -s ∨ 0 ≤ l-2*s+o)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s52 : 0 ≤ a+3*i+2*m-C ∨ 0 ≤ 4*i-e+4*m-C)
  (s53 : 0 ≤ -l+2*i ∨ 0 ≤ -l-o+2*i-2*g+2*m)
  (s54 : 0 ≤ 2*a+2*i+4*R-m ∨ 0 ≤ a-o+i+2*R-2*g+m)
  (s55 : 0 ≤ 2*o+4*g-3*m ∨ 0 ≤ a-o+i+2*R-2*g+m ∧ 0 ≤ -a+o-i-2*R+2*g-m)
  (s56 : 0 ≤ -e ∨ 0 ≤ -g ∧ 0 ≤ 2*d-o ∨ 0 ≤ -1+g ∧ 0 ≤ -1-2*d+o)
  (s57 : 0 ≤ -b ∨ 0 ≤ -1+a ∨ 0 ≤ -1+k+2*i-m)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s60 : 0 ≤ a-i+e-m ∨ 0 ≤ -2-a+i-e+m)
  (s61 : 0 ≤ -s ∨ 0 ≤ -s-t-R ∨ 0 ≤ -s-T-g)
  (s62 : 0 ≤ -s ∨ 0 ≤ -4*s-4*t+C ∨ 0 ≤ -4*s+2*d-o-4*T)
  (s63 : 0 ≤ 2*a+2*d-2*o+2*R+2*g ∨ 0 ≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s68 : 0 ≤ a-i+e-m ∨ 0 ≤ k-Z+i+e-m)
  (s74 : 0 ≤ k+l-o+4*H-2*g ∨ 0 ≤ k-2*a-4*R+4*H)
  (s75 : 0 ≤ 12*k-l-13*s+5*a+7*d-3*o-2*Z+39*i-12*b+t+3*R+H)
  (s83 : 0 ≤ -2-W ∨ 0 ≤ W)
  (s85 : 0 ≤ -a+Z ∨ 0 ≤ -2+a-Z)
  (s86 : 0 ≤ -k ∨ 0 ≤ -2+k)
  (s87 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s92 : 0 ≤ -R+T ∨ 0 ≤ -8+R-T)
  (s93 : 0 ≤ t-g ∨ 0 ≤ -4-t+g)
  (s94 : 0 ≤ -4-k-2*Z ∨ 0 ≤ k+2*Z)
  (s96 : 0 ≤ -s ∨ 0 ≤ -1+s)
  (s97 : 0 ≤ -g ∨ 0 ≤ -1+g)
  (s115 : 0 ≤ 2*T-W ∨ 0 ≤ -2-2*T+W)
  (s121 : 0 ≤ 1-g ∨ 0 ≤ -2+g)
  (s122 : 0 ≤ -R ∨ 0 ≤ -1+R)
  (s123 : 0 ≤ -2*R-W ∨ 0 ≤ -4+2*R+W)
  (s124 : 0 ≤ -4+2*R-3*W ∨ 0 ≤ -2*R+3*W)
  (s130 : 0 ≤ t+2*R-g-J ∨ 0 ≤ -4-t-2*R+g+J)
  (s133 : 0 ≤ -2-2*R-W ∨ 0 ≤ 2*R+W)
  (s144 : 0 ≤ -2*t-R+T+2*g ∨ 0 ≤ -8+2*t+R-T-2*g)
  (s167 : 0 ≤ -9*R+T-4*W ∨ 0 ≤ -8+9*R-T+4*W)
  (s217 : 0 ≤ 8+2*t-2*g ∨ 0 ≤ -16-2*t+2*g)
  (s258 : 0 ≤ -t ∨ 0 ≤ -1+t)
  (s264 : 0 ≤ 30+a-i+e-m ∨ 0 ≤ -32-a+i-e+m)
  (s276 : 0 ≤ -8-6*t-2*R+2*T+6*g ∨ 0 ≤ 6*t+2*R-2*T-6*g)
  (s301 : 0 ≤ -8-8*t-3*R-T+2*J ∨ 0 ≤ 8*t+3*R+T-2*J)
  (s317 : 0 ≤ -2*t+2*R-2*T-6*g ∨ 0 ≤ -8+2*t-2*R+2*T+6*g)
  (s325 : 0 ≤ -2*d-W ∨ 0 ≤ -2+2*d+W)
  (s330 : 0 ≤ -l+o ∨ 0 ≤ -2+l-o)
  (s345 : 0 ≤ -4*d-2*R+W ∨ 0 ≤ -4+4*d+2*R-W)
  (s350 : 0 ≤ -8-16*d-R+T ∨ 0 ≤ 16*d+R-T)
  (s363 : 0 ≤ -W ∨ 0 ≤ -2+W)
  (s365 : 0 ≤ -H ∨ 0 ≤ -1+H)
  (s367 : 0 ≤ -o ∨ 0 ≤ -1+o)
  (s370 : 0 ≤ -1+s-d ∨ 0 ≤ -s+d)
  (s397 : 0 ≤ -k-2*Z-4*R ∨ 0 ≤ -4+k+2*Z+4*R)
  (s422 : 0 ≤ -4+k-2*Z ∨ 0 ≤ -k+2*Z)
  (s431 : 0 ≤ k-2*o ∨ 0 ≤ -2-k+2*o)
  (s439 : 0 ≤ -2+k-2*H ∨ 0 ≤ -k+2*H)
  (s445 : 0 ≤ -1+s-H ∨ 0 ≤ -s+H)
  (s494 : 0 ≤ 2+a-i+e-m ∨ 0 ≤ -4-a+i-e+m)
  (s530 : 0 ≤ k-2*Z+4*R ∨ 0 ≤ -4-k+2*Z-4*R)
  (s534 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s557 : 0 ≤ -d ∨ 0 ≤ -1+d)
  (s603 : 0 ≤ -2*o-W ∨ 0 ≤ -2+2*o+W)
  (s659 : 0 ≤ k-2*s+a-Z ∨ 0 ≤ -2-k+2*s-a+Z)
  (s670 : 0 ≤ -1-H+g ∨ 0 ≤ H-g)
  (s760 : 0 ≤ -8-8*d-8*t-4*R+2*J ∨ 0 ≤ 8*d+8*t+4*R-2*J)
  (s787 : 0 ≤ -4+t-g ∨ 0 ≤ -t+g)
  (s792 : 0 ≤ -3*R-T+2*J ∨ 0 ≤ -8+3*R+T-2*J)
  (s801 : 0 ≤ -8-8*d-4*R+2*J ∨ 0 ≤ 8*d+4*R-2*J)
  (s848 : 0 ≤ -4-4*d-2*W ∨ 0 ≤ 4*d+2*W)
  (s1014 : 0 ≤ -8-3*R-T+2*J ∨ 0 ≤ 3*R+T-2*J)
  (s1059 : 0 ≤ -8*d ∨ 0 ≤ -8+8*d)
  (s1110 : 0 ≤ -4-5*t+g ∨ 0 ≤ 5*t-g)
  (s1347 : 0 ≤ k-l+o ∨ 0 ≤ -2-k+l-o)
  (s1359 : 0 ≤ -2*g+W ∨ 0 ≤ -2+2*g-W)
  (s1361 : 0 ≤ -4+k+2*Z-4*g ∨ 0 ≤ -k-2*Z+4*g)
  (s1368 : 0 ≤ -4-4*d-2*R-4*g+W ∨ 0 ≤ 4*d+2*R+4*g-W)
  (s1477 : 0 ≤ 16*d+4*R+2*W ∨ 0 ≤ -8-16*d-4*R-2*W)
  (s1535 : 0 ≤ 6+a-i+e-m ∨ 0 ≤ -8-a+i-e+m)
  (s1545 : 0 ≤ a-2*o-Z ∨ 0 ≤ -2-a+2*o+Z)
  (s1664 : 0 ≤ -2-k-2*R+W ∨ 0 ≤ k+2*R-W)
  (s1698 : 0 ≤ -2-2*d+2*g-W ∨ 0 ≤ 2*d-2*g+W)
  (s1733 : 0 ≤ 4+a-i+e-m ∨ 0 ≤ -6-a+i-e+m)
  (s1848 : 0 ≤ Z-g ∨ 0 ≤ -1-Z+g)
  (s1852 : 0 ≤ -2*d-2*i-W ∨ 0 ≤ -2+2*d+2*i+W)
  (s1913 : 0 ≤ 2*R-3*W ∨ 0 ≤ -4-2*R+3*W)
  (s1999 : 0 ≤ -k-2*a-4*R ∨ 0 ≤ -4+k+2*a+4*R)
  (s2055 : 0 ≤ 20+a-i+e-m ∨ 0 ≤ -22-a+i-e+m)
  (s2092 : 0 ≤ -4*t ∨ 0 ≤ -4+4*t)
  (s2278 : 0 ≤ -4+2*R+8*g-3*W ∨ 0 ≤ -2*R-8*g+3*W) :
  0 ≤ 6*k-l-6*s+a+10*d-4*o+21*i-2*b+t+4*H := by
 by_contra! hneg
 have hc : 6*k-l-6*s+a+10*d-4*o+21*i-2*b+t+4*H ≤ -1 := by clear * - hneg; omega
 rcases s87 with s87 | s87
 ·rcases s56 with s56 | s56 | s56
  ·linarith only [s3,s27,s56,s87]
  ·linarith only [s16,s17,s56,s87]
  ·rcases s83 with s83 | s83
   ·linarith only [s3,s4,s5,s9,s12,s16,s18,s34,s83,s87]
   ·rcases s61 with s61 | s61 | s61
    ·linarith only [hc,s2,s9,s11,s16,s18,s20,s24,s27,s35,s61,s83,s87]
    ·linarith only [hc,s6,s9,s11,s13,s18,s20,s24,s25,s27,s35,s61,s75,s83,s87]
    ·rcases s51 with s51 | s51 | s51
     ·linarith only [hc,s2,s9,s11,s19,s20,s21,s23,s24,s28,s35,s51,s56,s61,s83]
     ·rcases s57 with s57 | s57 | s57
      ·rcases s92 with s92 | s92
       ·linarith only [hc,s5,s9,s12,s18,s19,s20,s24,s29,s35,s56,s57,s61,s83,s87,s92]
       ·rcases s55 with s55 | s55
        ·linarith only [hc,s3,s9,s11,s20,s21,s23,s24,s27,s35,s51,s55,s56,s57,s61,s83,s87]
        ·rcases s93 with s93 | s93
         ·linarith only [hc,s3,s5,s9,s13,s17,s21,s23,s24,s27,s31,s51,s55,s57,s61,s87,s92,s93]
         ·rcases s167 with s167 | s167
          ·linarith only [hc,s3,s4,s5,s9,s12,s18,s20,s24,s25,s34,s55,s57,s61,s87,s93,s167]
          ·rcases s217 with s217 | s217
           ·linarith only [hc,s3,s5,s9,s11,s17,s21,s23,s24,s27,s35,s51,s55,s57,s61,s87,s167,s217]
           ·rcases s144 with s144 | s144
            ·linarith only [hc,s3,s5,s9,s12,s18,s20,s23,s24,s27,s51,s55,s57,s61,s87,s144,s217]
            ·rcases s264 with s264 | s264
             ·linarith only [hc,s4,s5,s9,s12,s21,s23,s24,s27,s51,s55,s57,s61,s87,s144,s217,s264]
             ·rcases s50 with s50 | s50
              ·linarith only [hc,s0,s3,s5,s9,s11,s17,s18,s21,s24,s27,s50,s55,s57,s144,s264]
              ·rcases s130 with s130 | s130
               ·rcases s133 with s133 | s133
                ·rcases s276 with s276 | s276
                 ·linarith only [hc,s5,s9,s12,s20,s21,s24,s27,s32,s57,s61,s130,s276]
                 ·rcases s258 with s258 | s258
                  ·linarith only [s3,s4,s9,s11,s23,s25,s51,s55,s87,s258,s276]
                  ·rcases s317 with s317 | s317
                   ·linarith only [s3,s4,s9,s11,s23,s25,s51,s55,s87,s258,s317]
                   ·linarith only [hc,s5,s9,s12,s13,s21,s24,s31,s32,s34,s57,s61,s87,s130,s133,s317]
                ·linarith only [hc,s3,s6,s9,s11,s20,s21,s23,s24,s27,s35,s51,s55,s57,s61,s87,s133]
               ·linarith only [hc,s0,s5,s9,s11,s18,s20,s25,s33,s50,s55,s57,s87,s130]
      ·linarith only [s5,s6,s9,s12,s57,s87]
      ·linarith only [hc,s2,s3,s5,s9,s11,s17,s20,s23,s24,s27,s51,s57,s61,s87]
     ·linarith only [hc,s2,s6,s11,s18,s20,s21,s23,s24,s27,s35,s51,s56,s61,s83]
 ·rcases s94 with s94 | s94
  ·linarith only [s3,s4,s13,s16,s18,s94]
  ·rcases s330 with s330 | s330
   ·rcases s74 with s74 | s74
    ·rcases s367 with s367 | s367
     ·linarith only [hc,s2,s5,s12,s13,s16,s18,s19,s20,s31,s87,s330,s367]
     ·rcases s365 with s365 | s365
      ·rcases s96 with s96 | s96
       ·linarith only [hc,s0,s2,s10,s11,s20,s24,s74,s87,s96,s365,s367]
       ·rcases s50 with s50 | s50
        ·linarith only [s50,s96]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [s62,s96]
         ·rcases s422 with s422 | s422
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s1,s2,s5,s9,s12,s13,s20,s24,s51,s62,s422]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [s61,s96]
            ·linarith only [hc,s0,s2,s3,s5,s9,s13,s18,s20,s25,s51,s61,s62,s330,s422]
            ·rcases s92 with s92 | s92
             ·linarith only [hc,s0,s2,s5,s9,s10,s13,s18,s20,s21,s25,s61,s92,s330,s422]
             ·rcases s55 with s55 | s55
              ·linarith only [hc,s0,s2,s3,s5,s9,s13,s20,s21,s23,s24,s40,s51,s55,s61,s422]
              ·linarith only [hc,s0,s3,s5,s9,s11,s13,s18,s20,s23,s24,s40,s43,s51,s55,s61,s92,s330]
           ·linarith only [hc,s0,s2,s5,s9,s12,s13,s18,s20,s24,s51,s62,s422]
          ·rcases s86 with s86 | s86
           ·rcases s51 with s51 | s51 | s51
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [s1,s3,s10,s12,s13,s24,s31,s56,s74,s86,s96,s365]
             ·linarith only [hc,s2,s10,s12,s20,s24,s51,s56,s62,s74,s96,s330,s365]
             ·linarith only [s56,s74,s86,s330,s365]
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [s3,s18,s20,s51,s56,s62,s86,s96]
             ·linarith only [hc,s2,s3,s5,s13,s18,s20,s24,s31,s51,s56,s62,s86,s96,s330]
             ·linarith only [s56,s74,s86,s330,s365]
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [s1,s3,s10,s12,s13,s24,s31,s56,s74,s86,s96,s365]
             ·linarith only [hc,s2,s10,s12,s18,s20,s24,s51,s56,s62,s74,s96,s330]
             ·linarith only [s56,s74,s86,s330,s365]
           ·rcases s53 with s53 | s53
            ·linarith only [hc,s0,s2,s9,s10,s15,s20,s50,s53,s74,s86,s365,s422]
            ·rcases s60 with s60 | s60
             ·rcases s56 with s56 | s56 | s56
              ·rcases s83 with s83 | s83
               ·rcases s557 with s557 | s557
                ·linarith only [hc,s0,s2,s5,s9,s20,s34,s50,s83,s86,s330,s557]
                ·linarith only [hc,s2,s3,s5,s9,s10,s18,s20,s34,s40,s50,s53,s56,s83,s422,s557]
               ·linarith only [hc,s0,s2,s9,s10,s20,s35,s50,s53,s56,s60,s83,s86,s87,s365]
              ·linarith only [hc,s0,s2,s5,s10,s18,s20,s40,s50,s53,s56,s86,s330,s422]
              ·linarith only [hc,s0,s2,s4,s5,s9,s18,s20,s50,s53,s56,s60,s87,s330]
             ·linarith only [hc,s2,s3,s5,s9,s18,s20,s40,s60,s86,s330,s422]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s2,s5,s10,s20,s21,s23,s24,s51,s62,s74,s87,s96,s330]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [s61,s96]
           ·rcases s83 with s83 | s83
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [hc,s2,s3,s5,s9,s20,s21,s24,s34,s56,s62,s83,s87,s330]
             ·linarith only [hc,s0,s5,s13,s20,s21,s34,s42,s56,s61,s62,s83,s87,s330]
             ·linarith only [hc,s0,s2,s5,s9,s20,s21,s34,s56,s62,s74,s83,s330]
            ·linarith only [hc,s0,s2,s9,s18,s20,s24,s25,s35,s61,s83,s87,s96,s365]
           ·rcases s60 with s60 | s60
            ·rcases s115 with s115 | s115
             ·linarith only [hc,s2,s5,s9,s10,s20,s21,s24,s34,s62,s74,s87,s115]
             ·rcases s56 with s56 | s56 | s56
              ·rcases s83 with s83 | s83
               ·linarith only [hc,s2,s3,s5,s9,s20,s21,s34,s56,s62,s83,s115,s330]
               ·linarith only [hc,s0,s2,s20,s23,s24,s35,s51,s56,s60,s62,s83,s87,s96,s365,s367]
              ·linarith only [hc,s2,s5,s10,s13,s20,s21,s35,s40,s56,s61,s94,s115,s330]
              ·linarith only [hc,s0,s2,s4,s5,s9,s20,s21,s23,s24,s51,s56,s60,s61,s87,s330]
            ·rcases s92 with s92 | s92
             ·linarith only [hc,s0,s2,s3,s5,s9,s18,s20,s24,s25,s60,s62,s87,s92,s96]
             ·rcases s56 with s56 | s56 | s56
              ·rcases s55 with s55 | s55
               ·rcases s363 with s363 | s363
                ·linarith only [hc,s2,s3,s5,s9,s20,s21,s24,s34,s55,s56,s60,s61,s62,s363]
                ·linarith only [hc,s0,s2,s3,s9,s11,s13,s20,s21,s23,s24,s35,s40,s51,s55,s61,s363,s365]
               ·linarith only [hc,s0,s1,s3,s5,s9,s11,s13,s20,s21,s23,s24,s43,s51,s55,s61,s92,s330]
              ·linarith only [hc,s2,s3,s5,s10,s11,s13,s18,s20,s21,s40,s56,s60,s61,s330]
              ·linarith only [hc,s0,s2,s5,s9,s11,s20,s21,s56,s61,s330]
          ·rcases s86 with s86 | s86
           ·linarith only [hc,s2,s5,s9,s18,s20,s21,s23,s24,s51,s62,s86,s87,s330]
           ·linarith only [hc,s0,s2,s5,s9,s18,s20,s21,s23,s50,s51,s62,s86,s330]
      ·rcases s62 with s62 | s62 | s62
       ·linarith only [hc,s0,s2,s9,s11,s16,s18,s20,s24,s62,s87,s365]
       ·rcases s445 with s445 | s445
        ·rcases s52 with s52 | s52
         ·rcases s370 with s370 | s370
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s2,s6,s9,s12,s18,s20,s52,s53,s62,s365,s370]
           ·linarith only [hc,s2,s6,s9,s10,s12,s18,s20,s52,s53,s62,s365,s445]
          ·linarith only [hc,s0,s2,s10,s13,s18,s20,s24,s31,s52,s62,s74,s370,s445]
         ·linarith only [hc,s0,s2,s3,s9,s13,s18,s20,s24,s31,s52,s62,s330,s365]
        ·linarith only [hc,s0,s2,s9,s12,s13,s16,s18,s20,s24,s31,s365,s445]
       ·linarith only [hc,s0,s2,s9,s11,s20,s21,s62,s330,s365]
    ·rcases s301 with s301 | s301
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s0,s1,s3,s5,s9,s13,s16,s18,s20,s21,s22,s33,s41,s51,s75,s301]
      ·linarith only [hc,s0,s1,s3,s5,s9,s13,s18,s20,s21,s22,s24,s25,s33,s43,s51,s301,s330]
      ·linarith only [hc,s0,s1,s3,s5,s9,s12,s13,s18,s20,s22,s23,s25,s33,s41,s51,s301]
     ·rcases s350 with s350 | s350
      ·rcases s760 with s760 | s760
       ·linarith only [hc,s0,s2,s5,s9,s13,s16,s18,s20,s25,s31,s33,s41,s87,s760]
       ·rcases s365 with s365 | s365
        ·rcases s792 with s792 | s792
         ·linarith only [hc,s2,s5,s9,s12,s13,s18,s25,s31,s33,s40,s87,s94,s330,s350,s792]
         ·rcases s258 with s258 | s258
          ·rcases s96 with s96 | s96
           ·linarith only [hc,s0,s1,s9,s13,s16,s18,s24,s32,s74,s75,s96,s258,s365,s760]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [s61,s96]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s96]
             ·rcases s50 with s50 | s50
              ·linarith only [s50,s96]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s1,s3,s9,s20,s22,s24,s32,s51,s62,s74,s75,s94,s96,s365,s760]
               ·rcases s557 with s557 | s557
                ·rcases s534 with s534 | s534
                 ·rcases s86 with s86 | s86
                  ·linarith only [s3,s18,s20,s51,s62,s86,s96,s534]
                  ·linarith only [hc,s0,s2,s5,s9,s32,s50,s61,s86,s330,s557,s760]
                 ·linarith only [hc,s9,s13,s32,s50,s61,s74,s75,s258,s330,s365,s534,s557,s760]
                ·linarith only [hc,s0,s2,s3,s5,s9,s18,s20,s24,s25,s51,s61,s62,s330,s557]
               ·rcases s53 with s53 | s53
                ·linarith only [hc,s2,s3,s9,s18,s22,s32,s50,s51,s53,s62,s74,s96,s258,s365,s760]
                ·rcases s431 with s431 | s431
                 ·linarith only [hc,s0,s2,s5,s18,s20,s50,s51,s62,s87,s96,s330,s431]
                 ·rcases s557 with s557 | s557
                  ·rcases s56 with s56 | s56 | s56
                   ·linarith only [s3,s9,s10,s18,s50,s53,s56,s96,s431,s557]
                   ·linarith only [s50,s56,s96,s330,s557]
                   ·linarith only [hc,s0,s2,s5,s9,s18,s20,s50,s51,s53,s56,s62,s87,s330]
                  ·linarith only [hc,s0,s2,s5,s9,s10,s18,s20,s50,s51,s53,s62,s330,s557]
             ·linarith only [hc,s2,s9,s12,s20,s24,s32,s62,s74,s87,s350,s365,s792]
            ·linarith only [hc,s2,s9,s10,s12,s20,s24,s32,s61,s74,s87,s350,s365,s792]
          ·rcases s801 with s801 | s801
           ·linarith only [hc,s2,s5,s9,s12,s13,s18,s25,s31,s33,s40,s87,s94,s330,s801]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s1,s9,s13,s16,s18,s24,s32,s61,s74,s75,s258,s365,s801]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s0,s2,s3,s9,s16,s18,s22,s24,s32,s51,s61,s74,s258,s365,s801]
             ·linarith only [hc,s0,s2,s3,s5,s9,s18,s22,s24,s32,s51,s61,s258,s330,s801]
             ·linarith only [hc,s0,s2,s3,s9,s12,s18,s22,s32,s51,s61,s74,s258,s330,s365,s801]
            ·linarith only [hc,s2,s9,s10,s12,s24,s32,s61,s74,s87,s301,s350,s365,s792]
        ·rcases s53 with s53 | s53
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s2,s3,s6,s9,s13,s20,s22,s24,s31,s43,s51,s53,s74,s365]
          ·linarith only [hc,s0,s2,s3,s9,s13,s18,s20,s22,s24,s31,s43,s51,s53,s74,s365]
          ·linarith only [hc,s2,s3,s9,s13,s16,s18,s20,s22,s24,s31,s51,s53,s74,s94,s365]
         ·linarith only [hc,s2,s9,s10,s13,s18,s20,s24,s31,s53,s330,s365]
      ·rcases s60 with s60 | s60
       ·rcases s787 with s787 | s787
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s5,s9,s10,s13,s22,s40,s42,s43,s51,s74,s87,s330,s787]
         ·linarith only [hc,s2,s3,s5,s9,s10,s13,s18,s22,s40,s42,s43,s51,s74,s87,s330,s787]
         ·linarith only [hc,s2,s3,s5,s6,s9,s10,s12,s13,s18,s22,s40,s51,s74,s330,s787]
        ·rcases s258 with s258 | s258
         ·rcases s365 with s365 | s365
          ·rcases s122 with s122 | s122
           ·rcases s1059 with s1059 | s1059
            ·rcases s56 with s56 | s56 | s56
             ·rcases s86 with s86 | s86
              ·linarith only [hc,s1,s3,s13,s19,s21,s32,s42,s56,s74,s86,s258,s301,s350,s365,s1059]
              ·rcases s50 with s50 | s50
               ·linarith only [hc,s0,s2,s5,s9,s11,s20,s50,s86,s330]
               ·linarith only [hc,s0,s2,s5,s9,s11,s20,s50,s86,s330,s1059]
             ·linarith only [hc,s0,s1,s5,s12,s13,s19,s20,s43,s56,s122,s330,s1059]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [hc,s0,s2,s24,s32,s56,s61,s74,s122,s258,s301,s350,s365,s1059]
              ·rcases s86 with s86 | s86
               ·rcases s534 with s534 | s534
                ·linarith only [s1,s13,s19,s21,s32,s56,s74,s75,s86,s258,s301,s350,s365,s534,s1059]
                ·linarith only [hc,s9,s12,s13,s32,s61,s74,s75,s258,s301,s330,s350,s365,s534,s1059]
               ·linarith only [hc,s0,s2,s5,s9,s12,s32,s61,s86,s258,s301,s330,s350,s1059]
              ·linarith only [hc,s0,s2,s5,s9,s21,s24,s32,s56,s61,s87,s122,s258,s301,s330]
            ·rcases s96 with s96 | s96
             ·linarith only [hc,s0,s1,s5,s9,s13,s16,s18,s20,s24,s74,s75,s96,s1059]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s96]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s1,s3,s9,s20,s22,s24,s51,s61,s74,s75,s94,s96,s365,s1059]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s0,s2,s3,s5,s9,s18,s20,s22,s24,s51,s54,s61,s96,s1059]
                ·linarith only [hc,s0,s2,s3,s5,s9,s10,s18,s20,s22,s24,s51,s54,s61,s330,s1059]
               ·rcases s53 with s53 | s53
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [s62,s96]
                 ·linarith only [hc,s0,s2,s3,s9,s12,s18,s20,s22,s51,s53,s62,s74,s1059]
                 ·linarith only [hc,s2,s5,s9,s18,s20,s21,s23,s24,s51,s53,s62,s1059]
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [s62,s96]
                 ·linarith only [hc,s0,s2,s3,s5,s9,s10,s12,s18,s20,s22,s51,s53,s62,s74,s1059]
                 ·linarith only [hc,s0,s2,s5,s9,s18,s20,s21,s23,s24,s51,s62,s330,s1059]
              ·rcases s92 with s92 | s92
               ·linarith only [hc,s0,s2,s5,s9,s10,s21,s24,s32,s61,s92,s258,s301,s330,s1059]
               ·linarith only [hc,s2,s5,s9,s13,s20,s21,s24,s32,s40,s43,s74,s92,s301,s330]
           ·rcases s53 with s53 | s53
            ·linarith only [hc,s1,s2,s9,s11,s13,s20,s41,s53,s74,s87,s122,s365]
            ·linarith only [hc,s0,s1,s4,s9,s10,s11,s13,s20,s41,s53,s60,s74,s87,s122,s365]
          ·rcases s53 with s53 | s53
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s2,s3,s6,s9,s13,s20,s22,s24,s31,s43,s51,s53,s74,s365]
            ·linarith only [hc,s0,s2,s3,s9,s13,s18,s20,s22,s24,s31,s43,s51,s53,s74,s365]
            ·linarith only [hc,s2,s3,s9,s13,s18,s20,s22,s24,s26,s31,s51,s53,s74,s94,s365]
           ·linarith only [hc,s2,s9,s10,s13,s18,s20,s24,s31,s53,s330,s365]
         ·rcases s122 with s122 | s122
          ·rcases s363 with s363 | s363
           ·rcases s56 with s56 | s56 | s56
            ·rcases s422 with s422 | s422
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [hc,s0,s2,s5,s9,s13,s24,s32,s34,s61,s87,s122,s301,s350,s363,s422]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s0,s2,s3,s5,s9,s12,s13,s22,s24,s51,s61,s258,s422]
               ·linarith only [hc,s0,s2,s3,s5,s9,s13,s18,s20,s22,s25,s51,s61,s330,s422]
               ·linarith only [hc,s0,s2,s3,s5,s9,s12,s13,s18,s22,s51,s61,s74,s258,s330,s422]
              ·linarith only [hc,s0,s2,s5,s9,s13,s21,s34,s61,s258,s330,s363,s422,s787]
             ·rcases s439 with s439 | s439
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s0,s1,s5,s9,s12,s41,s53,s74,s258,s422,s439]
               ·linarith only [hc,s0,s1,s5,s9,s12,s18,s41,s53,s74,s258,s330,s422,s439,s787]
              ·rcases s801 with s801 | s801
               ·linarith only [hc,s2,s3,s9,s12,s13,s18,s21,s25,s26,s31,s33,s40,s56,s350,s439,s801]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s2,s9,s24,s26,s32,s61,s74,s122,s258,s439,s801]
                ·rcases s51 with s51 | s51 | s51
                 ·linarith only [hc,s0,s2,s3,s9,s12,s22,s24,s26,s32,s51,s61,s74,s258,s801]
                 ·linarith only [hc,s0,s2,s3,s9,s18,s21,s22,s24,s32,s51,s61,s74,s258,s350,s439,s801]
                 ·linarith only [hc,s0,s2,s3,s9,s12,s18,s22,s24,s32,s51,s61,s74,s258,s439,s801]
                ·linarith only [hc,s2,s3,s9,s21,s24,s32,s34,s56,s61,s87,s122,s258,s363,s439,s787,s801]
            ·linarith only [s56,s258,s787]
            ·rcases s801 with s801 | s801
             ·linarith only [hc,s2,s5,s9,s12,s13,s18,s21,s25,s33,s40,s43,s94,s330,s350,s801]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [hc,s0,s5,s9,s13,s16,s18,s24,s32,s61,s74,s75,s122,s258,s801]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s0,s2,s3,s9,s12,s16,s18,s22,s24,s32,s51,s61,s74,s258,s801]
               ·linarith only [hc,s0,s2,s3,s5,s9,s18,s22,s24,s32,s51,s61,s258,s330,s801]
               ·linarith only [hc,s0,s2,s3,s5,s9,s12,s18,s22,s24,s32,s51,s61,s74,s258,s801]
              ·linarith only [hc,s2,s5,s9,s13,s21,s24,s32,s34,s56,s61,s75,s122,s258,s330,s363,s801]
           ·linarith only [hc,s0,s1,s5,s9,s11,s13,s35,s43,s75,s122,s258,s330,s363]
          ·linarith only [hc,s0,s2,s9,s11,s13,s24,s31,s40,s74,s122,s258,s330]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s2,s3,s5,s9,s11,s18,s24,s32,s60,s61,s74,s87,s301,s350]
        ·linarith only [hc,s0,s2,s3,s5,s9,s11,s18,s20,s24,s25,s60,s61,s87]
        ·rcases s92 with s92 | s92
         ·linarith only [hc,s0,s2,s3,s5,s9,s10,s11,s18,s24,s25,s32,s60,s61,s87,s92,s301]
         ·linarith only [hc,s2,s5,s9,s13,s20,s21,s24,s32,s40,s43,s74,s92,s301,s330]
   ·rcases s53 with s53 | s53
    ·linarith only [hc,s2,s3,s4,s5,s12,s20,s31,s40,s53,s87,s94,s330]
    ·rcases s61 with s61 | s61 | s61
     ·linarith only [hc,s2,s5,s10,s13,s18,s20,s24,s31,s53,s61,s87,s330]
     ·rcases s56 with s56 | s56 | s56
      ·rcases s603 with s603 | s603
       ·linarith only [s1,s3,s5,s9,s12,s13,s20,s24,s34,s43,s56,s61,s87,s330,s603]
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s2,s9,s10,s13,s20,s24,s31,s35,s53,s54,s61,s330,s603]
        ·linarith only [hc,s0,s2,s9,s10,s13,s18,s20,s24,s31,s35,s54,s61,s330,s603]
      ·linarith only [hc,s0,s5,s10,s12,s13,s18,s20,s40,s42,s43,s53,s56,s61,s330]
      ·linarith only [hc,s2,s5,s9,s12,s13,s18,s20,s25,s53,s56,s61,s75,s87,s330]
     ·rcases s55 with s55 | s55
      ·linarith only [hc,s2,s3,s4,s5,s11,s15,s20,s21,s31,s53,s55,s61,s87,s94,s330]
      ·rcases s60 with s60 | s60
       ·rcases s56 with s56 | s56 | s56
        ·rcases s97 with s97 | s97
         ·rcases s63 with s63 | s63
          ·rcases s83 with s83 | s83
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [s1,s3,s5,s12,s13,s24,s34,s42,s53,s55,s56,s62,s83,s87,s97,s330]
            ·rcases s1059 with s1059 | s1059
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [s3,s5,s8,s21,s22,s24,s34,s51,s53,s55,s56,s61,s83,s87,s97,s330]
              ·linarith only [s1,s3,s5,s9,s12,s13,s24,s34,s43,s51,s55,s56,s62,s83,s97,s330,s1059]
              ·linarith only [s3,s9,s12,s17,s20,s24,s51,s56,s62,s97,s330,s1059]
             ·rcases s92 with s92 | s92
              ·linarith only [hc,s2,s5,s9,s10,s12,s18,s20,s21,s24,s55,s61,s92,s1059]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [s3,s5,s21,s23,s34,s51,s53,s55,s56,s83,s92,s97,s330]
               ·rcases s848 with s848 | s848
                ·rcases s124 with s124 | s124
                 ·rcases s431 with s431 | s431
                  ·linarith only [hc,s0,s2,s3,s5,s9,s12,s20,s24,s34,s51,s55,s62,s97,s124,s431]
                  ·rcases s345 with s345 | s345
                   ·linarith only [hc,s2,s3,s9,s10,s18,s20,s24,s35,s51,s55,s56,s62,s345,s431,s848]
                   ·linarith only [hc,s2,s3,s5,s9,s10,s20,s21,s24,s34,s51,s55,s56,s61,s62,s345,s848]
                 ·linarith only [s3,s9,s12,s17,s55,s56,s97,s124,s848]
                ·linarith only [hc,s0,s2,s3,s20,s21,s24,s35,s51,s55,s61,s62,s63,s97,s848]
               ·linarith only [s8,s23,s51,s55,s92,s97]
            ·rcases s1059 with s1059 | s1059
             ·linarith only [s3,s5,s9,s12,s21,s24,s34,s56,s62,s83,s330,s1059]
             ·rcases s92 with s92 | s92
              ·linarith only [hc,s2,s5,s9,s10,s12,s18,s20,s21,s24,s55,s62,s92,s1059]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [s3,s5,s21,s23,s34,s51,s53,s55,s56,s83,s92,s97,s330]
               ·rcases s848 with s848 | s848
                ·rcases s124 with s124 | s124
                 ·linarith only [hc,s2,s3,s5,s9,s12,s20,s21,s23,s24,s34,s51,s55,s56,s62,s97,s124]
                 ·linarith only [s3,s9,s12,s17,s55,s56,s97,s124,s848]
                ·linarith only [hc,s0,s2,s3,s5,s13,s20,s21,s23,s35,s43,s51,s53,s55,s62,s63,s97,s848]
               ·linarith only [s8,s23,s51,s55,s92,s97]
           ·linarith only [hc,s0,s2,s9,s13,s20,s21,s31,s35,s53,s55,s61,s63,s83,s87,s97,s330]
          ·linarith only [hc,s2,s3,s5,s12,s13,s17,s20,s40,s42,s53,s55,s56,s63,s97,s330]
         ·linarith only [hc,s2,s5,s9,s12,s20,s21,s53,s56,s60,s61,s97]
        ·linarith only [hc,s0,s5,s13,s17,s20,s21,s24,s41,s53,s55,s56,s61]
        ·linarith only [hc,s2,s4,s5,s9,s12,s20,s21,s53,s56,s60,s61]
       ·rcases s367 with s367 | s367
        ·linarith only [hc,s0,s5,s12,s13,s20,s21,s24,s31,s41,s53,s55,s61,s87,s367]
        ·rcases s92 with s92 | s92
         ·linarith only [hc,s2,s3,s5,s9,s17,s18,s20,s24,s25,s60,s61,s87,s92,s330]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [s3,s4,s11,s19,s23,s51,s53,s55,s61,s92,s330]
          ·rcases s123 with s123 | s123
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s2,s3,s5,s18,s20,s23,s24,s34,s50,s51,s60,s87,s92,s123,s330]
            ·rcases s93 with s93 | s93
             ·rcases s63 with s63 | s63
              ·rcases s58 with s58 | s58 | s58
               ·rcases s68 with s68 | s68
                ·linarith only [s60,s68]
                ·rcases s56 with s56 | s56 | s56
                 ·rcases s1535 with s1535 | s1535
                  ·rcases s121 with s121 | s121
                   ·rcases s494 with s494 | s494
                    ·rcases s670 with s670 | s670
                     ·rcases s848 with s848 | s848
                      ·linarith only [hc,s3,s5,s9,s12,s18,s34,s50,s53,s56,s58,s93,s670,s848]
                      ·linarith only [hc,s0,s5,s9,s18,s35,s50,s53,s56,s58,s93,s494,s670,s848]
                     ·linarith only [hc,s0,s3,s9,s17,s21,s53,s55,s58,s60,s61,s63,s93,s670]
                    ·linarith only [hc,s0,s3,s5,s13,s17,s24,s40,s55,s58,s63,s93,s121,s494]
                   ·linarith only [hc,s0,s5,s9,s12,s21,s53,s56,s58,s61,s93,s121,s1535]
                  ·rcases s1368 with s1368 | s1368
                   ·linarith only [hc,s0,s3,s9,s12,s21,s35,s50,s53,s55,s58,s61,s63,s93,s1368,s1535]
                   ·linarith only [hc,s0,s3,s5,s9,s21,s24,s34,s53,s55,s58,s61,s63,s93,s1368,s1535]
                 ·linarith only [hc,s5,s12,s13,s20,s24,s40,s56,s58]
                 ·rcases s1545 with s1545 | s1545
                  ·rcases s325 with s325 | s325
                   ·rcases s1733 with s1733 | s1733
                    ·rcases s121 with s121 | s121
                     ·rcases s494 with s494 | s494
                      ·rcases s1852 with s1852 | s1852
                       ·rcases s1347 with s1347 | s1347
                        ·linarith only [hc,s0,s5,s9,s13,s18,s50,s53,s56,s58,s93,s1347,s1545]
                        ·rcases s1848 with s1848 | s1848
                         ·linarith only [s5,s9,s12,s24,s34,s40,s56,s60,s68,s1347,s1848,s1852]
                         ·rcases s659 with s659 | s659
                          ·linarith only [hc,s5,s9,s12,s13,s24,s56,s58,s60,s68,s93,s659,s1347]
                          ·rcases s534 with s534 | s534
                           ·linarith only [s4,s5,s34,s40,s50,s53,s121,s325,s494,s534,s659,s1848]
                           ·rcases s1913 with s1913 | s1913
                            ·linarith only [hc,s3,s5,s6,s9,s18,s34,s50,s53,s55,s58,s60,s93,s1852,s1913]
                            ·linarith only [hc,s9,s17,s18,s35,s50,s53,s55,s58,s93,s121,s534,s1852,s1913]
                       ·linarith only [hc,s4,s9,s18,s23,s35,s51,s53,s56,s58,s61,s93,s325,s494,s1852]
                      ·linarith only [s3,s5,s17,s18,s34,s55,s63,s121,s325,s494]
                     ·linarith only [hc,s4,s5,s9,s12,s18,s34,s50,s53,s58,s93,s121,s325,s1733]
                    ·linarith only [hc,s5,s9,s12,s13,s18,s34,s50,s53,s55,s58,s63,s68,s93,s325,s1733]
                   ·rcases s1733 with s1733 | s1733
                    ·linarith only [hc,s0,s9,s18,s23,s35,s50,s51,s53,s55,s58,s61,s63,s93,s325,s1733]
                    ·rcases s121 with s121 | s121
                     ·linarith only [s0,s3,s55,s56,s63,s121,s1733]
                     ·rcases s1368 with s1368 | s1368
                      ·linarith only [hc,s0,s3,s9,s12,s18,s35,s50,s53,s55,s58,s63,s93,s1368,s1733]
                      ·linarith only [hc,s0,s5,s9,s13,s18,s34,s50,s53,s55,s58,s93,s121,s1368,s1545]
                  ·linarith only [hc,s0,s5,s9,s18,s40,s50,s53,s55,s56,s58,s63,s93,s1545]
               ·linarith only [s3,s11,s58,s60]
               ·linarith only [hc,s0,s2,s3,s5,s9,s17,s50,s53,s55,s58,s60,s63,s93]
              ·linarith only [hc,s2,s3,s5,s9,s13,s18,s21,s40,s43,s50,s53,s55,s63,s87,s92,s93]
             ·rcases s397 with s397 | s397
              ·rcases s85 with s85 | s85
               ·rcases s1359 with s1359 | s1359
                ·rcases s534 with s534 | s534
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s1,s18,s20,s24,s35,s55,s63,s75,s85,s87,s367,s397,s534,s1359]
                  ·linarith only [hc,s1,s3,s5,s11,s18,s20,s24,s55,s63,s75,s85,s367,s397,s534]
                 ·linarith only [hc,s1,s5,s9,s11,s20,s24,s35,s53,s55,s75,s85,s87,s534,s1359]
                ·linarith only [hc,s5,s9,s14,s18,s20,s34,s43,s50,s53,s55,s75,s85,s87,s1359]
               ·rcases s1014 with s1014 | s1014
                ·rcases s63 with s63 | s63
                 ·rcases s1110 with s1110 | s1110
                  ·rcases s2092 with s2092 | s2092
                   ·rcases s130 with s130 | s130
                    ·rcases s1698 with s1698 | s1698
                     ·rcases s58 with s58 | s58 | s58
                      ·rcases s534 with s534 | s534
                       ·rcases s1999 with s1999 | s1999
                        ·linarith only [s1,s9,s12,s13,s17,s24,s25,s32,s34,s43,s130,s534,s1698,s1999,s2092]
                        ·linarith only [hc,s0,s5,s9,s20,s21,s34,s50,s53,s55,s58,s61,s1698,s1999]
                       ·rcases s1664 with s1664 | s1664
                        ·rcases s1368 with s1368 | s1368
                         ·linarith only [hc,s3,s6,s9,s20,s23,s25,s35,s51,s53,s55,s58,s61,s63,s534,s1368]
                         ·linarith only [hc,s3,s4,s9,s18,s20,s23,s25,s35,s51,s53,s58,s61,s63,s1368,s1664]
                        ·linarith only [hc,s3,s5,s9,s18,s20,s23,s24,s34,s51,s55,s58,s61,s63,s534,s1664]
                      ·linarith only [s3,s5,s6,s11,s23,s33,s51,s58,s92,s330,s1014,s2092]
                      ·linarith only [hc,s2,s5,s9,s17,s20,s50,s53,s55,s58,s63]
                     ·linarith only [hc,s0,s2,s20,s21,s35,s50,s53,s55,s61,s63,s1698]
                    ·linarith only [hc,s2,s5,s9,s18,s20,s25,s33,s50,s55,s63,s130]
                   ·rcases s1999 with s1999 | s1999
                    ·rcases s58 with s58 | s58 | s58
                     ·rcases s534 with s534 | s534
                      ·rcases s1698 with s1698 | s1698
                       ·rcases s130 with s130 | s130
                        ·rcases s2278 with s2278 | s2278
                         ·linarith only [s5,s9,s12,s21,s24,s32,s34,s61,s130,s534,s1999,s2278]
                         ·linarith only [s9,s12,s17,s55,s534,s1698,s2278]
                        ·linarith only [hc,s0,s5,s9,s18,s25,s33,s50,s55,s58,s63,s130,s2092]
                       ·linarith only [hc,s17,s21,s24,s35,s53,s58,s61,s63,s1698,s1999,s2092]
                      ·rcases s1368 with s1368 | s1368
                       ·linarith only [hc,s6,s9,s25,s35,s50,s53,s55,s58,s63,s534,s1368,s2092]
                       ·linarith only [hc,s5,s9,s18,s34,s50,s53,s55,s58,s63,s534,s1368,s2092]
                     ·linarith only [hc,s2,s3,s5,s6,s18,s23,s33,s34,s50,s51,s55,s58,s87,s123,s1014,s1110,s1999,s2092]
                     ·linarith only [hc,s2,s5,s9,s25,s50,s53,s55,s58,s63,s2092]
                    ·linarith only [hc,s0,s2,s5,s9,s18,s50,s53,s55,s63,s1999,s2092]
                  ·rcases s1477 with s1477 | s1477
                   ·linarith only [hc,s0,s2,s5,s9,s18,s35,s50,s53,s55,s63,s93,s1110,s1477]
                   ·rcases s58 with s58 | s58 | s58
                    ·rcases s534 with s534 | s534
                     ·rcases s1999 with s1999 | s1999
                      ·rcases s2278 with s2278 | s2278
                       ·linarith only [s5,s9,s12,s18,s34,s55,s534,s1999,s2278]
                       ·rcases s365 with s365 | s365
                        ·linarith only [s12,s35,s63,s365,s534,s1477,s1999,s2278]
                        ·linarith only [hc,s0,s9,s12,s21,s53,s55,s58,s61,s63,s93,s365,s1110]
                      ·linarith only [hc,s0,s5,s9,s18,s34,s50,s53,s55,s58,s93,s1110,s1477,s1999]
                     ·rcases s1368 with s1368 | s1368
                      ·linarith only [hc,s3,s6,s9,s12,s23,s24,s35,s51,s55,s58,s61,s63,s93,s534,s1110,s1368]
                      ·linarith only [hc,s3,s5,s9,s18,s23,s24,s34,s51,s55,s58,s61,s63,s93,s534,s1110,s1368]
                    ·linarith only [hc,s3,s5,s6,s13,s18,s23,s33,s34,s50,s51,s55,s58,s75,s87,s92,s93,s123,s330,s1014]
                    ·linarith only [hc,s2,s5,s9,s25,s50,s53,s55,s58,s63,s93,s1110]
                 ·rcases s2055 with s2055 | s2055
                  ·linarith only [hc,s2,s3,s5,s9,s13,s21,s33,s50,s53,s55,s61,s63,s85,s87,s93,s1014,s2055]
                  ·rcases s1359 with s1359 | s1359
                   ·linarith only [hc,s0,s2,s3,s9,s13,s18,s20,s35,s50,s53,s55,s63,s85,s1359]
                   ·rcases s58 with s58 | s58 | s58
                    ·rcases s534 with s534 | s534
                     ·rcases s1361 with s1361 | s1361
                      ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s50,s53,s55,s58,s63,s85,s1361]
                      ·rcases s530 with s530 | s530
                       ·linarith only [hc,s0,s5,s9,s13,s20,s21,s34,s53,s55,s58,s61,s85,s530,s1359]
                       ·linarith only [hc,s5,s9,s13,s18,s20,s21,s53,s55,s58,s61,s87,s530,s534,s1361]
                     ·linarith only [hc,s3,s5,s9,s13,s18,s20,s23,s24,s51,s55,s58,s61,s63,s85,s87,s534]
                    ·linarith only [s3,s11,s58,s2055]
                    ·linarith only [hc,s0,s2,s3,s5,s9,s20,s23,s24,s34,s51,s55,s58,s61,s63,s87,s1359]
                ·linarith only [hc,s2,s5,s9,s12,s18,s20,s32,s50,s53,s55,s61,s87,s92,s1014]
              ·linarith only [hc,s0,s2,s5,s9,s15,s18,s20,s34,s40,s50,s53,s55,s123,s397]
           ·linarith only [hc,s0,s3,s5,s9,s11,s13,s18,s20,s23,s35,s43,s51,s53,s55,s61,s123]
          ·linarith only [hc,s2,s5,s9,s12,s18,s20,s21,s23,s51,s53,s55,s61,s87,s92]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
