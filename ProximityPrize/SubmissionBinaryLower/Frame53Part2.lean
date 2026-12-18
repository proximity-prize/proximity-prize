import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 17650000 in
theorem companionFrame53_2 {k l s a d o Z i b t R H T v g e m C J W : ℤ}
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
  (s20 : 0 ≤ t)
  (s21 : 0 ≤ k+3*i+T)
  (s22 : 0 ≤ 1+4*R-e+C)
  (s23 : 0 ≤ 1+4*T+C)
  (s24 : 0 ≤ -l+2*s-o)
  (s25 : 0 ≤ 2*a+2*i+4*R+m)
  (s27 : 0 ≤ 1+2*d+i)
  (s30 : 0 ≤ -d+o-Z+i)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32 : 0 ≤ l+2*a-o-2*t+2*J)
  (s33 : 0 ≤ -l-2*a+o+2*t-2*J)
  (s34 : 0 ≤ -k+2*a-4*H+2*W)
  (s35 : 0 ≤ k-2*a+4*H-2*W)
  (s40 : 0 ≤ 10*k-2*l-10*s+3*a+6*d-2*o-Z+34*i-2*b+4*t+H+2*v)
  (s41 : 0 ≤ 10*k-7*l-s+4*a+9*d-7*o-2*Z+39*i-6*b+10*t+5*v)
  (s42 : 0 ≤ 3*k-l-3*s+2*a+2*d-3*Z+13*i-b+6*t+3*v)
  (s43 : 0 ≤ 11*k-16*s+4*a+8*d-2*Z+40*i-4*b+8*t+4*v)
  (s44 : 0 ≤ 2+t+v-g)
  (s50 : 0 ≤ -s ∨ 0 ≤ l-2*s+o)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s53 : 0 ≤ -l+2*i ∨ 0 ≤ -l-o+2*i-2*g+2*m)
  (s55 : 0 ≤ 2*o+4*g-3*m ∨ 0 ≤ a-o+i+2*R-2*g+m ∧ 0 ≤ -a+o-i-2*R+2*g-m)
  (s56 : 0 ≤ -e ∨ 0 ≤ -g ∧ 0 ≤ 2*d-o ∨ 0 ≤ -1+g ∧ 0 ≤ -1-2*d+o)
  (s57 : 0 ≤ -b ∨ 0 ≤ -1+a ∨ 0 ≤ -1+k+2*i-m)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s60 : 0 ≤ a-i+e-m ∨ 0 ≤ -2-a+i-e+m)
  (s61 : 0 ≤ -s ∨ 0 ≤ -s-t-R ∨ 0 ≤ -s-T-g)
  (s62 : 0 ≤ -s ∨ 0 ≤ -4*s-4*t+C ∨ 0 ≤ -4*s+2*d-o-4*T)
  (s63 : 0 ≤ 2*a+2*d-2*o+2*R+2*g ∨ 0 ≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s65 : 0 ≤ -g ∨ 0 ≤ a+2*d-i+4*g+e-m)
  (s68 : 0 ≤ a-i+e-m ∨ 0 ≤ k-Z+i+e-m)
  (s75 : 0 ≤ 2*k-3*s+a+2*d-Z+8*i-b+2*t+v)
  (s76 : 0 ≤ 3*k-5*s+2*a+4*d-2*Z+13*i-2*b+7*t+3*v)
  (s81 : 0 ≤ -R+T ∨ 0 ≤ -4+R-T)
  (s82 : 0 ≤ -4-v ∨ 0 ≤ v)
  (s86 : 0 ≤ -2+t-g ∨ 0 ≤ -2-t+g ∨ 0 ≤ t+v-g)
  (s88 : 0 ≤ -a+Z ∨ 0 ≤ -2+a-Z)
  (s92 : 0 ≤ 1-d ∨ 0 ≤ -2+d)
  (s95 : 0 ≤ -1-R ∨ 0 ≤ R)
  (s113 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s114 : 0 ≤ -e ∨ 0 ≤ -1+e)
  (s115 : 0 ≤ -Z ∨ 0 ≤ -1+Z)
  (s117 : 0 ≤ -a ∨ 0 ≤ -1+a)
  (s118 : 0 ≤ -d ∨ 0 ≤ -1+d)
  (s126 : 0 ≤ 4+a-i+e-m ∨ 0 ≤ -6-a+i-e+m)
  (s131 : 0 ≤ -b ∨ 0 ≤ -1+b)
  (s132 : 0 ≤ -H ∨ 0 ≤ -1+H)
  (s144 : 0 ≤ 8+a-i+e-m ∨ 0 ≤ -10-a+i-e+m)
  (s147 : 0 ≤ 4-k-2*Z-v ∨ 0 ≤ -8+k+2*Z+v)
  (s150 : 0 ≤ 8-R+T ∨ 0 ≤ -12+R-T)
  (s169 : 0 ≤ 10+a-i+e-m ∨ 0 ≤ -12-a+i-e+m)
  (s179 : 0 ≤ 12+a-i+e-m ∨ 0 ≤ -14-a+i-e+m)
  (s184 : 0 ≤ 14+a-i+e-m ∨ 0 ≤ -16-a+i-e+m)
  (s187 : 0 ≤ 8-W ∨ 0 ≤ -10+W)
  (s216 : 0 ≤ -4-R+T+2*W ∨ 0 ≤ R-T-2*W)
  (s247 : 0 ≤ 2*d-o ∨ 0 ≤ -1-2*d+o)
  (s277 : 0 ≤ 2*d-W ∨ 0 ≤ -2-2*d+W)
  (s315 : 0 ≤ 1-m ∨ 0 ≤ -2+m)
  (s334 : 0 ≤ -4+4*d-R+T ∨ 0 ≤ -4*d+R-T)
  (s353 : 0 ≤ -g ∨ 0 ≤ -1+g)
  (s356 : 0 ≤ -R ∨ 0 ≤ -1+R)
  (s360 : 0 ≤ 2+a-i+e-m ∨ 0 ≤ -4-a+i-e+m)
  (s364 : 0 ≤ -2*R-W ∨ 0 ≤ -2+2*R+W)
  (s377 : 0 ≤ -1-Z-R ∨ 0 ≤ Z+R)
  (s381 : 0 ≤ -1-R-g ∨ 0 ≤ R+g)
  (s382 : 0 ≤ -2-2*g+W ∨ 0 ≤ 2*g-W)
  (s398 : 0 ≤ -1+d-g ∨ 0 ≤ -d+g)
  (s401 : 0 ≤ -R-g ∨ 0 ≤ -1+R+g)
  (s402 : 0 ≤ -4+R-T-4*g ∨ 0 ≤ -R+T+4*g)
  (s432 : 0 ≤ -2-2*R-W ∨ 0 ≤ 2*R+W)
  (s434 : 0 ≤ -2*g+W ∨ 0 ≤ -2+2*g-W)
  (s436 : 0 ≤ k+2*Z-4*g ∨ 0 ≤ -4-k-2*Z+4*g)
  (s447 : 0 ≤ -t ∨ 0 ≤ -1+t)
  (s452 : 0 ≤ -v ∨ 0 ≤ -4+v)
  (s488 : 0 ≤ -2-2*H-2*g+W ∨ 0 ≤ 2*H+2*g-W)
  (s560 : 0 ≤ -5*R+T-v ∨ 0 ≤ -4+5*R-T+v)
  (s561 : 0 ≤ -4-R+T-v+2*W ∨ 0 ≤ R-T+v-2*W)
  (s569 : 0 ≤ -1+d-R-g ∨ 0 ≤ -d+R+g)
  (s574 : 0 ≤ -2*R-4*g+W ∨ 0 ≤ -2+2*R+4*g-W)
  (s605 : 0 ≤ -4-2*g+W ∨ 0 ≤ 2+2*g-W)
  (s609 : 0 ≤ -2*d+2*R+W ∨ 0 ≤ -2+2*d-2*R-W)
  (s659 : 0 ≤ 1-R-g ∨ 0 ≤ -2+R+g)
  (s709 : 0 ≤ -4-4*R-8*g+2*W ∨ 0 ≤ 4*R+8*g-2*W)
  (s770 : 0 ≤ -3*R-T+v-8*g ∨ 0 ≤ -4+3*R+T-v+8*g)
  (s839 : 0 ≤ -R+H-g ∨ 0 ≤ -1+R-H+g)
  (s855 : 0 ≤ -2-4*H-2*g+W ∨ 0 ≤ 4*H+2*g-W)
  (s890 : 0 ≤ -R+T-v+4*g ∨ 0 ≤ -4+R-T+v-4*g)
  (s968 : 0 ≤ 2*g-W ∨ 0 ≤ -2-2*g+W)
  (s1049 : 0 ≤ -2+2*d+2*g-W ∨ 0 ≤ -2*d-2*g+W)
  (s1086 : 0 ≤ 2*d-2*R-W ∨ 0 ≤ -2-2*d+2*R+W)
  (s1131 : 0 ≤ -6*d+2*o+2*R+W ∨ 0 ≤ -2+6*d-2*o-2*R-W)
  (s1225 : 0 ≤ 4-4*d+4*R+2*W ∨ 0 ≤ -8+4*d-4*R-2*W)
  (s1469 : 0 ≤ -1+d-H ∨ 0 ≤ -d+H)
  (s1484 : 0 ≤ -1+d-t ∨ 0 ≤ -d+t)
  (s1496 : 0 ≤ -4*b-v ∨ 0 ≤ -4+4*b+v)
  (s1497 : 0 ≤ -1+d-i ∨ 0 ≤ -d+i)
  (s1500 : 0 ≤ -1-i-R ∨ 0 ≤ i+R)
  (s1528 : 0 ≤ -2*H-2*g+W ∨ 0 ≤ -2+2*H+2*g-W)
  (s1723 : 0 ≤ 4*d-9*R+T-4*g ∨ 0 ≤ -4-4*d+9*R-T+4*g)
  (s1832 : 0 ≤ -i-t ∨ 0 ≤ -1+i+t)
  (s2013 : 0 ≤ -4*H-2*g+W ∨ 0 ≤ -2+4*H+2*g-W)
  (s2076 : 0 ≤ 2*d+4*g-2*W ∨ 0 ≤ -2-2*d-4*g+2*W)
  (s2124 : 0 ≤ -6*H-2*g+W ∨ 0 ≤ -2+6*H+2*g-W)
  (s2242 : 0 ≤ 4*R-8*H+4*g ∨ 0 ≤ -4-4*R+8*H-4*g)
  (s2403 : 0 ≤ -4+2*d ∨ 0 ≤ 2-2*d)
  (s2536 : 0 ≤ -a-Z ∨ 0 ≤ -2+a+Z)
  (s2540 : 0 ≤ -1-a+d ∨ 0 ≤ a-d)
  (s2565 : 0 ≤ 2-2*a ∨ 0 ≤ -4+2*a)
  (s2670 : 0 ≤ -1+Z-t ∨ 0 ≤ -Z+t)
  (s2806 : 0 ≤ -R-g+e ∨ 0 ≤ -1+R+g-e)
  (s2998 : 0 ≤ -3*R-T-8*g ∨ 0 ≤ -4+3*R+T+8*g)
  (s3039 : 0 ≤ -Z-2*R ∨ 0 ≤ -1+Z+2*R)
  (s3066 : 0 ≤ -v-4*g-4*J ∨ 0 ≤ -4+v+4*g+4*J)
  (s3090 : 0 ≤ -4+5*R-T-4*g ∨ 0 ≤ -5*R+T+4*g)
  (s3153 : 0 ≤ -Z-R ∨ 0 ≤ -1+Z+R)
  (s3164 : 0 ≤ -2-a+3*Z ∨ 0 ≤ a-3*Z)
  (s3258 : 0 ≤ -4-4*d+R-T ∨ 0 ≤ 4*d-R+T)
  (s3278 : 0 ≤ -2*d+W ∨ 0 ≤ -2+2*d-W)
  (s3932 : 0 ≤ 4*d-R+T+4*J ∨ 0 ≤ -4-4*d+R-T-4*J)
  (s3960 : 0 ≤ 6+a-i+e-m ∨ 0 ≤ -8-a+i-e+m)
  (s4027 : 0 ≤ -2*g+2*J+W ∨ 0 ≤ -2+2*g-2*J-W) :
  0 ≤ 8*k-13*s+5*a+9*d-5*Z+33*i-4*b+16*t+7*v := by
 by_contra! hneg
 have hc : 8*k-13*s+5*a+9*d-5*Z+33*i-4*b+16*t+7*v ≤ -1 := by clear * - hneg; omega
 rcases s61 with s61 | s61 | s61
 ·linarith only [hc,s0,s1,s10,s15,s16,s18,s44,s61,s76]
 ·rcases s86 with s86 | s86 | s86
  ·linarith only [hc,s1,s10,s14,s16,s18,s25,s44,s61,s75,s76,s86]
  ·linarith only [hc,s1,s14,s16,s18,s20,s25,s44,s61,s75,s76,s86]
  ·linarith only [hc,s1,s10,s14,s16,s18,s20,s25,s61,s75,s76,s86]
 ·rcases s82 with s82 | s82
  ·rcases s51 with s51 | s51 | s51
   ·linarith only [hc,s1,s3,s4,s10,s14,s15,s23,s44,s51,s61,s75,s76,s82]
   ·rcases s50 with s50 | s50
    ·linarith only [hc,s1,s10,s15,s44,s50,s75,s76,s82]
    ·rcases s53 with s53 | s53
     ·linarith only [hc,s9,s10,s15,s44,s50,s53,s75,s82]
     ·rcases s147 with s147 | s147
      ·linarith only [hc,s5,s6,s9,s10,s13,s15,s41,s42,s44,s50,s82,s147]
      ·rcases s62 with s62 | s62 | s62
       ·linarith only [hc,s1,s2,s9,s14,s15,s20,s42,s50,s62,s82,s147]
       ·rcases s179 with s179 | s179
        ·linarith only [hc,s2,s4,s9,s10,s15,s17,s41,s42,s44,s50,s51,s62,s82,s179]
        ·rcases s58 with s58 | s58 | s58
         ·rcases s184 with s184 | s184
          ·linarith only [hc,s0,s4,s9,s10,s11,s13,s42,s43,s44,s50,s51,s58,s62,s82,s184]
          ·rcases s150 with s150 | s150
           ·linarith only [hc,s0,s3,s9,s10,s11,s13,s18,s25,s42,s44,s50,s58,s61,s82,s150,s184]
           ·rcases s55 with s55 | s55
            ·linarith only [hc,s0,s3,s9,s10,s14,s15,s43,s44,s51,s55,s58,s62,s82,s179]
            ·rcases s63 with s63 | s63
             ·linarith only [hc,s0,s9,s11,s21,s41,s42,s44,s50,s53,s55,s58,s61,s63,s82,s150]
             ·linarith only [hc,s0,s3,s10,s14,s15,s43,s44,s51,s55,s58,s62,s63,s82,s179]
         ·linarith only [s3,s11,s58,s179]
         ·rcases s150 with s150 | s150
          ·linarith only [hc,s2,s3,s9,s10,s11,s13,s17,s25,s42,s44,s50,s58,s61,s82,s150,s179]
          ·rcases s55 with s55 | s55
           ·linarith only [hc,s1,s2,s3,s9,s10,s11,s14,s44,s51,s55,s58,s62,s82,s179]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s1,s2,s3,s9,s15,s21,s41,s42,s44,s50,s53,s55,s63,s82,s150,s179]
            ·linarith only [hc,s1,s2,s3,s9,s10,s11,s15,s21,s44,s50,s53,s55,s58,s63,s82,s150]
       ·rcases s169 with s169 | s169
        ·linarith only [hc,s2,s4,s9,s10,s15,s23,s41,s42,s44,s50,s51,s62,s82,s147,s169]
        ·rcases s131 with s131 | s131
         ·rcases s179 with s179 | s179
          ·linarith only [hc,s0,s4,s9,s10,s11,s13,s23,s42,s43,s44,s50,s51,s62,s82,s131,s179]
          ·rcases s55 with s55 | s55
           ·linarith only [hc,s0,s3,s9,s10,s14,s15,s23,s43,s44,s51,s55,s62,s82,s131,s179]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s0,s3,s11,s13,s41,s42,s44,s50,s53,s55,s63,s75,s82,s131,s179]
            ·linarith only [hc,s0,s3,s13,s15,s21,s42,s44,s50,s53,s55,s62,s63,s75,s82,s131,s179]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s2,s3,s56,s131]
          ·rcases s184 with s184 | s184
           ·linarith only [hc,s2,s4,s5,s6,s10,s11,s13,s23,s42,s43,s44,s50,s51,s56,s61,s82,s184]
           ·rcases s187 with s187 | s187
            ·linarith only [hc,s2,s3,s4,s5,s10,s11,s13,s34,s42,s43,s44,s50,s56,s82,s187]
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s2,s3,s6,s10,s15,s35,s43,s44,s50,s53,s55,s56,s82,s131,s169,s187]
             ·rcases s63 with s63 | s63
              ·linarith only [s2,s3,s8,s55,s56,s63,s131,s184]
              ·linarith only [hc,s2,s3,s6,s10,s15,s35,s43,s44,s50,s53,s55,s63,s82,s131,s169,s187]
          ·rcases s65 with s65 | s65
           ·linarith only [s56,s65]
           ·linarith only [hc,s0,s2,s4,s14,s15,s43,s44,s50,s53,s56,s65,s82,s169]
   ·linarith only [hc,s1,s10,s14,s15,s17,s18,s23,s30,s44,s51,s61,s75,s76,s82]
  ·rcases s51 with s51 | s51 | s51
   ·linarith only [hc,s1,s10,s14,s15,s20,s23,s43,s51,s61,s75,s76,s82]
   ·rcases s81 with s81 | s81
    ·linarith only [hc,s1,s3,s10,s14,s15,s18,s20,s22,s25,s51,s61,s75,s76,s81,s82]
    ·rcases s315 with s315 | s315
     ·linarith only [hc,s1,s3,s10,s14,s15,s20,s21,s23,s43,s51,s61,s76,s82,s315]
     ·rcases s62 with s62 | s62 | s62
      ·linarith only [hc,s1,s10,s15,s20,s21,s61,s62,s76,s82]
      ·rcases s60 with s60 | s60
       ·linarith only [hc,s1,s4,s14,s18,s20,s51,s60,s62,s76,s82]
       ·rcases s55 with s55 | s55
        ·linarith only [hc,s0,s2,s3,s9,s15,s20,s21,s43,s51,s55,s60,s61,s62,s76,s82]
        ·rcases s356 with s356 | s356
         ·rcases s68 with s68 | s68
          ·linarith only [s60,s68]
          ·rcases s353 with s353 | s353
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s0,s2,s3,s8,s20,s21,s30,s51,s55,s62,s63,s68,s81,s82,s353]
            ·linarith only [hc,s0,s2,s3,s8,s15,s20,s21,s51,s55,s62,s63,s68,s81,s82,s353,s356]
           ·rcases s377 with s377 | s377
            ·rcases s117 with s117 | s117
             ·rcases s126 with s126 | s126
              ·linarith only [hc,s1,s4,s15,s18,s20,s23,s51,s61,s76,s82,s117,s126,s353]
              ·rcases s50 with s50 | s50
               ·linarith only [hc,s0,s2,s11,s13,s20,s27,s50,s68,s82,s126]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s3,s20,s21,s23,s42,s44,s50,s51,s55,s61,s63,s76]
                ·rcases s86 with s86 | s86 | s86
                 ·linarith only [hc,s2,s3,s15,s42,s43,s50,s51,s55,s62,s63,s75,s82,s86,s117,s353,s356]
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s2,s5,s6,s9,s11,s13,s18,s20,s50,s53,s55,s63,s68,s82,s126,s356]
                  ·rcases s434 with s434 | s434
                   ·rcases s56 with s56 | s56 | s56
                    ·rcases s401 with s401 | s401
                     ·linarith only [hc,s2,s3,s13,s20,s42,s43,s50,s55,s56,s63,s76,s117,s401]
                     ·rcases s92 with s92 | s92
                      ·linarith only [hc,s1,s3,s15,s41,s50,s56,s76,s92,s117]
                      ·rcases s968 with s968 | s968
                       ·linarith only [hc,s2,s3,s5,s15,s20,s21,s34,s44,s56,s61,s92,s117,s968]
                       ·rcases s488 with s488 | s488
                        ·rcases s609 with s609 | s609
                         ·rcases s132 with s132 | s132
                          ·linarith only [hc,s0,s1,s9,s11,s15,s35,s44,s50,s53,s55,s76,s132,s488,s609]
                          ·rcases s1049 with s1049 | s1049
                           ·rcases s1086 with s1086 | s1086
                            ·rcases s770 with s770 | s770
                             ·rcases s855 with s855 | s855
                              ·linarith only [hc,s0,s2,s3,s9,s11,s15,s20,s35,s44,s50,s53,s55,s63,s132,s609,s855]
                              ·linarith only [hc,s0,s2,s6,s15,s20,s21,s34,s43,s117,s609,s770,s855,s1049]
                             ·linarith only [hc,s2,s3,s15,s20,s21,s34,s44,s56,s61,s117,s132,s488,s770,s1086]
                            ·linarith only [hc,s0,s2,s6,s9,s11,s15,s20,s35,s44,s50,s53,s55,s488,s1049,s1086]
                           ·linarith only [hc,s0,s1,s6,s9,s11,s15,s35,s44,s50,s53,s55,s76,s401,s488,s1049]
                         ·rcases s770 with s770 | s770
                          ·rcases s605 with s605 | s605
                           ·rcases s132 with s132 | s132
                            ·rcases s709 with s709 | s709
                             ·linarith only [hc,s0,s2,s3,s8,s11,s15,s20,s35,s44,s50,s53,s55,s63,s132,s401,s709]
                             ·rcases s1225 with s1225 | s1225
                              ·linarith only [hc,s0,s2,s3,s9,s11,s15,s20,s23,s35,s50,s51,s53,s55,s132,s605,s709,s770,s1225]
                              ·linarith only [hc,s2,s3,s5,s15,s20,s34,s40,s44,s50,s56,s117,s605,s709,s1225]
                            ·rcases s839 with s839 | s839
                             ·linarith only [s3,s8,s18,s34,s55,s56,s63,s117,s609,s839]
                             ·linarith only [hc,s0,s2,s3,s15,s20,s34,s43,s44,s50,s53,s55,s63,s117,s132,s609,s839]
                           ·linarith only [hc,s2,s3,s5,s15,s20,s21,s34,s43,s56,s117,s401,s605,s609,s770]
                          ·linarith only [hc,s2,s3,s5,s15,s20,s21,s34,s44,s56,s61,s117,s609,s770,s968]
                        ·linarith only [hc,s2,s3,s15,s20,s21,s34,s44,s56,s61,s92,s117,s488]
                    ·linarith only [s20,s56,s86]
                    ·rcases s118 with s118 | s118
                     ·linarith only [hc,s1,s3,s6,s9,s11,s15,s35,s40,s42,s50,s53,s55,s63,s76,s118,s434]
                     ·rcases s113 with s113 | s113
                      ·rcases s401 with s401 | s401
                       ·linarith only [hc,s1,s3,s15,s42,s43,s50,s55,s56,s63,s76,s113,s117,s401]
                       ·rcases s968 with s968 | s968
                        ·linarith only [hc,s1,s5,s15,s21,s34,s44,s61,s76,s113,s117,s968]
                        ·rcases s447 with s447 | s447
                         ·rcases s2013 with s2013 | s2013
                          ·rcases s132 with s132 | s132
                           ·rcases s609 with s609 | s609
                            ·linarith only [hc,s0,s1,s9,s11,s15,s35,s44,s50,s53,s55,s76,s132,s609,s968]
                            ·rcases s605 with s605 | s605
                             ·rcases s709 with s709 | s709
                              ·linarith only [hc,s0,s2,s3,s15,s20,s35,s44,s50,s53,s55,s56,s63,s117,s132,s609,s709]
                              ·rcases s1131 with s1131 | s1131
                               ·linarith only [hc,s0,s2,s9,s11,s15,s20,s35,s44,s50,s53,s55,s132,s605,s709,s1131]
                               ·linarith only [hc,s2,s5,s15,s18,s20,s34,s40,s44,s50,s55,s56,s113,s117,s709,s1131]
                             ·linarith only [s5,s18,s34,s55,s56,s113,s117,s605,s609]
                           ·rcases s1049 with s1049 | s1049
                            ·rcases s2242 with s2242 | s2242
                             ·rcases s2076 with s2076 | s2076
                              ·linarith only [hc,s2,s15,s20,s21,s34,s43,s44,s61,s113,s117,s132,s2076]
                              ·linarith only [hc,s0,s2,s3,s9,s11,s15,s20,s35,s44,s50,s53,s55,s63,s132,s2076,s2242]
                             ·linarith only [s0,s3,s6,s18,s34,s55,s56,s63,s117,s1049,s2242]
                            ·linarith only [hc,s0,s1,s6,s9,s11,s15,s35,s50,s53,s55,s76,s401,s447,s1049,s2013]
                          ·linarith only [hc,s0,s1,s6,s15,s21,s34,s44,s61,s76,s117,s2013]
                         ·linarith only [hc,s0,s1,s9,s15,s41,s43,s44,s50,s53,s55,s117,s401,s447]
                      ·rcases s57 with s57 | s57 | s57
                       ·rcases s364 with s364 | s364
                        ·linarith only [s3,s5,s6,s55,s56,s63,s117,s118,s364,s434]
                        ·rcases s968 with s968 | s968
                         ·rcases s1497 with s1497 | s1497
                          ·rcases s770 with s770 | s770
                           ·linarith only [hc,s5,s6,s9,s15,s20,s21,s34,s40,s50,s53,s55,s57,s117,s364,s770,s968]
                           ·linarith only [hc,s9,s11,s15,s18,s20,s23,s44,s51,s55,s57,s61,s68,s113,s770,s1497]
                          ·linarith only [hc,s3,s6,s9,s11,s15,s20,s23,s35,s44,s51,s55,s57,s61,s113,s364,s434,s1497]
                         ·linarith only [hc,s3,s6,s11,s15,s20,s35,s40,s44,s50,s53,s55,s57,s63,s113,s968]
                       ·linarith only [s57,s117]
                       ·linarith only [hc,s2,s3,s15,s20,s44,s50,s53,s55,s57,s63,s76,s113]
                   ·linarith only [hc,s1,s4,s5,s13,s21,s34,s44,s50,s53,s61,s68,s76,s117,s434]
                 ·linarith only [hc,s0,s1,s3,s15,s20,s23,s43,s51,s55,s61,s63,s76,s86,s117]
             ·rcases s50 with s50 | s50
              ·linarith only [hc,s0,s2,s11,s13,s20,s21,s27,s50,s81,s82,s377]
              ·rcases s56 with s56 | s56 | s56
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s3,s20,s21,s23,s42,s44,s50,s51,s55,s61,s63,s76]
                ·rcases s86 with s86 | s86 | s86
                 ·linarith only [hc,s0,s2,s3,s10,s11,s15,s17,s43,s51,s62,s63,s75,s82,s86,s377]
                 ·rcases s144 with s144 | s144
                  ·linarith only [hc,s0,s1,s20,s21,s23,s51,s56,s61,s68,s76,s82,s86,s144]
                  ·rcases s277 with s277 | s277
                   ·rcases s88 with s88 | s88
                    ·rcases s53 with s53 | s53
                     ·linarith only [hc,s1,s3,s20,s42,s50,s53,s55,s56,s68,s76,s86,s88,s117,s144,s377]
                     ·linarith only [hc,s0,s2,s5,s20,s34,s42,s44,s50,s53,s55,s56,s63,s68,s88,s117,s277,s377]
                    ·rcases s402 with s402 | s402
                     ·linarith only [hc,s0,s2,s3,s9,s20,s21,s23,s43,s44,s51,s55,s61,s63,s82,s88,s402]
                     ·linarith only [hc,s1,s3,s5,s20,s21,s23,s34,s42,s44,s50,s51,s55,s56,s61,s63,s68,s76,s277,s402]
                   ·rcases s2536 with s2536 | s2536
                    ·linarith only [s13,s117,s2536]
                    ·rcases s2565 with s2565 | s2565
                     ·rcases s53 with s53 | s53
                      ·linarith only [hc,s1,s3,s20,s42,s50,s53,s55,s56,s68,s75,s76,s86,s377,s2536,s2565]
                      ·rcases s401 with s401 | s401
                       ·linarith only [hc,s2,s3,s20,s42,s50,s53,s55,s56,s63,s68,s76,s401,s2536,s2565]
                       ·linarith only [hc,s0,s2,s9,s20,s44,s50,s53,s55,s56,s63,s68,s117,s401,s2536]
                     ·rcases s447 with s447 | s447
                      ·rcases s452 with s452 | s452
                       ·linarith only [hc,s0,s1,s3,s6,s23,s35,s44,s51,s55,s61,s63,s76,s277,s447,s452,s2536,s2565]
                       ·rcases s53 with s53 | s53
                        ·linarith only [hc,s1,s3,s10,s11,s20,s43,s50,s53,s55,s56,s68,s76,s377,s452,s2536]
                        ·rcases s381 with s381 | s381
                         ·linarith only [hc,s1,s3,s8,s20,s21,s44,s50,s53,s55,s61,s63,s68,s76,s381]
                         ·rcases s560 with s560 | s560
                          ·linarith only [hc,s1,s3,s13,s21,s42,s44,s50,s55,s56,s61,s68,s76,s381,s447,s560]
                          ·linarith only [hc,s0,s2,s9,s20,s21,s44,s50,s53,s55,s56,s63,s68,s560,s2536,s2565]
                      ·linarith only [hc,s0,s2,s3,s9,s23,s41,s42,s44,s50,s51,s55,s61,s63,s68,s447,s2565]
                 ·linarith only [hc,s0,s20,s23,s41,s50,s51,s55,s56,s61,s63,s68,s76,s86,s117]
               ·linarith only [s56,s353]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s1,s20,s21,s23,s42,s44,s50,s51,s55,s56,s61,s63,s68,s76]
                ·rcases s88 with s88 | s88
                 ·rcases s144 with s144 | s144
                  ·linarith only [hc,s1,s4,s21,s23,s42,s50,s51,s55,s56,s61,s63,s68,s76,s88,s117,s144,s377]
                  ·rcases s1496 with s1496 | s1496
                   ·linarith only [hc,s1,s3,s9,s23,s42,s44,s50,s51,s55,s61,s63,s68,s88,s117,s144,s377,s1496]
                   ·rcases s169 with s169 | s169
                    ·linarith only [hc,s2,s4,s20,s23,s51,s55,s56,s61,s63,s68,s76,s88,s117,s169,s377,s1496]
                    ·rcases s2540 with s2540 | s2540
                     ·rcases s53 with s53 | s53
                      ·linarith only [hc,s5,s6,s20,s44,s50,s53,s55,s56,s63,s68,s76,s88,s117,s169,s377]
                      ·rcases s401 with s401 | s401
                       ·linarith only [hc,s20,s44,s50,s53,s56,s63,s68,s76,s88,s117,s401,s2540]
                       ·rcases s58 with s58 | s58 | s58
                        ·rcases s114 with s114 | s114
                         ·linarith only [hc,s0,s9,s20,s44,s50,s53,s55,s58,s63,s68,s88,s114,s117,s401]
                         ·rcases s890 with s890 | s890
                          ·linarith only [hc,s4,s9,s21,s42,s44,s50,s55,s58,s61,s68,s76,s88,s117,s890,s2540]
                          ·rcases s113 with s113 | s113
                           ·rcases s2806 with s2806 | s2806
                            ·linarith only [hc,s4,s14,s20,s21,s50,s53,s55,s56,s58,s61,s63,s88,s113,s890,s2806]
                            ·linarith only [hc,s0,s9,s15,s20,s21,s44,s50,s53,s55,s58,s61,s63,s114,s117,s2806]
                           ·linarith only [hc,s4,s9,s20,s44,s50,s53,s55,s58,s63,s68,s88,s113,s117,s401]
                        ·linarith only [s58,s315]
                        ·linarith only [hc,s1,s2,s3,s9,s15,s20,s44,s50,s53,s55,s58,s63,s117,s401]
                     ·linarith only [hc,s1,s4,s9,s21,s23,s42,s50,s51,s55,s61,s63,s68,s76,s88,s117,s2540]
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s2,s4,s5,s6,s9,s11,s20,s21,s50,s53,s55,s56,s60,s68,s81,s82,s356]
                  ·rcases s381 with s381 | s381
                   ·linarith only [hc,s1,s13,s20,s21,s44,s50,s53,s55,s56,s61,s63,s68,s76,s381]
                   ·rcases s58 with s58 | s58 | s58
                    ·rcases s560 with s560 | s560
                     ·linarith only [hc,s0,s1,s9,s13,s21,s44,s50,s53,s55,s61,s76,s88,s381,s560]
                     ·linarith only [hc,s0,s9,s13,s20,s21,s44,s50,s53,s55,s58,s61,s63,s68,s88,s560]
                    ·linarith only [s58,s315]
                    ·linarith only [hc,s1,s2,s3,s20,s44,s50,s53,s55,s58,s63,s76,s88]
            ·rcases s86 with s86 | s86 | s86
             ·linarith only [hc,s0,s2,s9,s10,s14,s15,s43,s51,s55,s62,s68,s75,s82,s86,s377]
             ·rcases s144 with s144 | s144
              ·rcases s402 with s402 | s402
               ·linarith only [hc,s0,s2,s4,s9,s20,s21,s23,s51,s55,s61,s68,s82,s86,s144,s402]
               ·rcases s50 with s50 | s50
                ·linarith only [hc,s0,s2,s4,s12,s18,s20,s27,s50,s55,s60,s68,s82,s86,s356]
                ·linarith only [hc,s1,s4,s9,s15,s21,s23,s42,s44,s50,s51,s55,s61,s68,s76,s144,s377,s402]
              ·rcases s402 with s402 | s402
               ·rcases s169 with s169 | s169
                ·linarith only [hc,s0,s2,s4,s9,s14,s20,s21,s23,s51,s55,s61,s82,s86,s169,s402]
                ·rcases s334 with s334 | s334
                 ·rcases s53 with s53 | s53
                  ·rcases s50 with s50 | s50
                   ·linarith only [hc,s0,s2,s11,s13,s20,s50,s68,s81,s82,s169,s334]
                   ·linarith only [hc,s2,s5,s6,s9,s10,s11,s13,s18,s20,s50,s53,s55,s68,s82,s169,s356]
                  ·rcases s50 with s50 | s50
                   ·linarith only [hc,s0,s2,s3,s11,s18,s20,s50,s68,s81,s82,s169,s334]
                   ·rcases s56 with s56 | s56 | s56
                    ·rcases s179 with s179 | s179
                     ·linarith only [hc,s0,s2,s11,s13,s20,s50,s53,s56,s61,s68,s82,s86,s179,s334,s377]
                     ·rcases s2998 with s2998 | s2998
                      ·rcases s115 with s115 | s115
                       ·rcases s1723 with s1723 | s1723
                        ·rcases s63 with s63 | s63
                         ·linarith only [hc,s0,s2,s11,s20,s21,s42,s43,s50,s53,s55,s63,s82,s115,s402]
                         ·linarith only [hc,s0,s2,s3,s11,s20,s43,s50,s53,s55,s61,s63,s82,s115,s377,s1723]
                        ·linarith only [s0,s3,s9,s11,s23,s51,s55,s356,s1723,s2998]
                       ·rcases s63 with s63 | s63
                        ·linarith only [hc,s0,s2,s20,s42,s50,s53,s55,s56,s63,s68,s82,s115,s179,s334,s377,s2998]
                        ·linarith only [hc,s0,s2,s15,s20,s44,s50,s53,s55,s56,s61,s63,s68,s82,s115,s334,s377]
                      ·linarith only [hc,s0,s2,s9,s11,s13,s20,s44,s50,s53,s55,s56,s61,s68,s334,s356,s2998]
                    ·linarith only [s20,s56,s86]
                    ·rcases s3039 with s3039 | s3039
                     ·rcases s88 with s88 | s88
                      ·rcases s115 with s115 | s115
                       ·rcases s179 with s179 | s179
                        ·linarith only [hc,s0,s2,s4,s18,s20,s55,s56,s61,s82,s86,s88,s115,s179,s334,s356]
                        ·rcases s2998 with s2998 | s2998
                         ·rcases s1723 with s1723 | s1723
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s2,s20,s56,s61,s63,s68,s82,s88,s115,s179,s334,s377,s1723]
                           ·linarith only [hc,s2,s3,s6,s20,s40,s50,s55,s56,s61,s63,s68,s82,s88,s115,s377,s1723]
                          ·linarith only [s0,s3,s9,s11,s23,s51,s55,s356,s1723,s2998]
                         ·linarith only [hc,s0,s2,s9,s11,s18,s20,s44,s50,s53,s55,s61,s115,s334,s356,s2998]
                       ·rcases s95 with s95 | s95
                        ·rcases s63 with s63 | s63
                         ·linarith only [s14,s56,s63,s88,s95,s334,s402]
                         ·rcases s184 with s184 | s184
                          ·linarith only [hc,s2,s4,s14,s20,s44,s50,s53,s55,s56,s61,s63,s68,s88,s95,s184,s334]
                          ·rcases s452 with s452 | s452
                           ·linarith only [hc,s1,s2,s44,s50,s53,s55,s56,s61,s63,s68,s88,s95,s115,s184,s334,s452]
                           ·linarith only [hc,s1,s2,s9,s14,s15,s18,s20,s50,s53,s55,s63,s68,s377,s452]
                        ·linarith only [s95,s115,s3039]
                      ·linarith only [hc,s0,s2,s4,s9,s14,s20,s43,s50,s53,s55,s68,s82,s88,s377]
                     ·rcases s63 with s63 | s63
                      ·linarith only [hc,s0,s2,s4,s20,s21,s44,s50,s53,s55,s56,s61,s63,s68,s169,s334]
                      ·linarith only [hc,s0,s2,s9,s15,s20,s21,s50,s53,s55,s61,s63,s68,s82,s356,s3039]
                 ·linarith only [s0,s3,s9,s15,s23,s51,s55,s334,s377,s402]
               ·linarith only [hc,s0,s2,s9,s14,s15,s20,s21,s23,s44,s51,s55,s61,s68,s144,s377,s402]
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s0,s2,s14,s15,s20,s21,s23,s51,s55,s61,s63,s68,s76,s81,s86,s377]
              ·linarith only [hc,s0,s2,s9,s15,s20,s21,s23,s51,s55,s61,s63,s68,s76,s86,s353,s377]
         ·linarith only [hc,s0,s2,s3,s9,s11,s15,s20,s21,s23,s43,s51,s55,s61,s82,s356]
      ·rcases s50 with s50 | s50
       ·linarith only [hc,s0,s1,s15,s18,s20,s50,s76,s82,s315]
       ·rcases s55 with s55 | s55
        ·linarith only [hc,s1,s2,s3,s9,s15,s20,s21,s23,s51,s55,s61,s62,s76,s82]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s1,s2,s3,s20,s21,s23,s42,s44,s50,s51,s55,s61,s63,s76]
         ·rcases s360 with s360 | s360
          ·linarith only [hc,s1,s2,s4,s9,s14,s15,s20,s21,s23,s51,s55,s61,s63,s81,s82,s360]
          ·rcases s353 with s353 | s353
           ·linarith only [hc,s1,s2,s3,s14,s15,s20,s23,s42,s43,s50,s51,s55,s62,s63,s82,s353,s360]
           ·rcases s53 with s53 | s53
            ·linarith only [hc,s1,s2,s3,s9,s11,s15,s18,s20,s43,s50,s53,s82,s360]
            ·rcases s118 with s118 | s118
             ·linarith only [hc,s1,s5,s6,s9,s15,s40,s42,s50,s76,s118]
             ·rcases s86 with s86 | s86 | s86
              ·linarith only [hc,s2,s3,s6,s9,s11,s15,s40,s42,s50,s53,s55,s63,s75,s82,s86,s353]
              ·rcases s56 with s56 | s56 | s56
               ·rcases s144 with s144 | s144
                ·rcases s68 with s68 | s68
                 ·linarith only [s68,s360]
                 ·linarith only [hc,s0,s1,s20,s21,s50,s53,s56,s61,s68,s76,s82,s86,s144]
                ·rcases s3258 with s3258 | s3258
                 ·rcases s447 with s447 | s447
                  ·rcases s452 with s452 | s452
                   ·linarith only [hc,s1,s3,s9,s11,s13,s21,s23,s44,s51,s55,s56,s63,s76,s447,s452,s3258]
                   ·rcases s68 with s68 | s68
                    ·linarith only [hc,s0,s1,s14,s15,s20,s50,s53,s55,s56,s63,s68,s75,s76,s452]
                    ·rcases s115 with s115 | s115
                     ·rcases s2403 with s2403 | s2403
                      ·rcases s382 with s382 | s382
                       ·rcases s132 with s132 | s132
                        ·rcases s609 with s609 | s609
                         ·linarith only [hc,s0,s1,s9,s11,s35,s44,s50,s53,s55,s76,s115,s132,s382,s609]
                         ·rcases s401 with s401 | s401
                          ·linarith only [hc,s0,s2,s3,s8,s13,s20,s35,s42,s44,s50,s53,s55,s63,s132,s382,s401]
                          ·rcases s561 with s561 | s561
                           ·linarith only [hc,s0,s2,s3,s11,s20,s35,s44,s50,s53,s55,s61,s63,s115,s132,s401,s561,s609]
                           ·rcases s88 with s88 | s88
                            ·rcases s247 with s247 | s247
                             ·linarith only [hc,s2,s3,s5,s20,s21,s34,s43,s50,s53,s55,s56,s61,s88,s115,s247,s561]
                             ·rcases s605 with s605 | s605
                              ·rcases s709 with s709 | s709
                               ·linarith only [hc,s2,s3,s5,s20,s23,s34,s40,s50,s51,s55,s56,s63,s88,s115,s247,s561,s709]
                               ·rcases s1131 with s1131 | s1131
                                ·linarith only [hc,s0,s2,s3,s9,s11,s20,s23,s35,s50,s51,s53,s55,s115,s132,s561,s605,s709,s1131]
                                ·linarith only [hc,s2,s3,s5,s18,s20,s34,s40,s44,s50,s55,s56,s88,s115,s247,s709,s1131]
                              ·linarith only [s3,s5,s18,s34,s55,s56,s88,s115,s247,s605,s609]
                            ·linarith only [hc,s0,s2,s9,s13,s20,s35,s43,s44,s50,s53,s55,s88,s132,s382,s401]
                        ·rcases s2013 with s2013 | s2013
                         ·rcases s1086 with s1086 | s1086
                          ·rcases s401 with s401 | s401
                           ·linarith only [hc,s0,s2,s3,s8,s13,s20,s35,s42,s44,s50,s53,s55,s63,s132,s401,s2013]
                           ·rcases s88 with s88 | s88
                            ·rcases s770 with s770 | s770
                             ·rcases s855 with s855 | s855
                              ·rcases s839 with s839 | s839
                               ·linarith only [hc,s0,s2,s3,s8,s11,s20,s35,s44,s50,s53,s55,s63,s115,s132,s839,s855]
                               ·rcases s609 with s609 | s609
                                ·linarith only [hc,s0,s2,s3,s9,s11,s20,s23,s35,s50,s51,s53,s55,s115,s609,s770,s839,s855]
                                ·linarith only [hc,s0,s2,s3,s11,s20,s34,s43,s44,s50,s53,s55,s63,s115,s132,s609,s839]
                              ·linarith only [hc,s0,s2,s6,s20,s21,s34,s43,s88,s115,s401,s770,s855,s1086]
                             ·linarith only [hc,s2,s3,s11,s20,s21,s34,s44,s56,s61,s115,s132,s770,s1086,s2013]
                            ·linarith only [hc,s0,s2,s9,s13,s20,s35,s43,s44,s50,s53,s55,s88,s132,s401,s2013]
                          ·linarith only [hc,s0,s1,s6,s9,s11,s35,s44,s50,s53,s55,s76,s115,s1086,s2013]
                         ·rcases s2540 with s2540 | s2540
                          ·rcases s88 with s88 | s88
                           ·linarith only [hc,s0,s2,s6,s20,s21,s34,s44,s61,s88,s115,s2013,s2403]
                           ·linarith only [hc,s0,s2,s6,s20,s21,s34,s44,s61,s88,s115,s2013,s2540]
                          ·linarith only [hc,s0,s1,s3,s6,s35,s50,s53,s55,s63,s76,s115,s382,s447,s2403,s2540]
                       ·rcases s2540 with s2540 | s2540
                        ·rcases s88 with s88 | s88
                         ·linarith only [hc,s2,s3,s5,s20,s21,s34,s44,s56,s61,s88,s115,s382,s2403]
                         ·linarith only [hc,s2,s3,s5,s20,s21,s34,s44,s56,s61,s88,s115,s382,s2540]
                        ·rcases s1528 with s1528 | s1528
                         ·linarith only [hc,s0,s1,s3,s35,s50,s53,s55,s63,s76,s115,s447,s1528,s2403,s2540]
                         ·linarith only [hc,s1,s3,s20,s21,s34,s41,s44,s50,s56,s61,s76,s115,s1528]
                      ·linarith only [hc,s1,s3,s11,s43,s56,s76,s115,s447,s2403]
                     ·rcases s401 with s401 | s401
                      ·linarith only [hc,s0,s2,s20,s42,s44,s50,s53,s55,s56,s63,s68,s76,s115,s401]
                      ·linarith only [hc,s0,s2,s9,s15,s20,s44,s50,s53,s55,s56,s63,s68,s115,s401]
                  ·rcases s1484 with s1484 | s1484
                   ·linarith only [hc,s0,s2,s3,s9,s15,s42,s43,s44,s50,s53,s55,s63,s447,s1484]
                   ·linarith only [hc,s1,s3,s9,s15,s41,s42,s44,s50,s53,s55,s56,s63,s76,s1484]
                 ·rcases s398 with s398 | s398
                  ·rcases s169 with s169 | s169
                   ·rcases s68 with s68 | s68
                    ·linarith only [s68,s144]
                    ·linarith only [hc,s0,s2,s13,s20,s50,s53,s56,s68,s82,s86,s169,s398]
                   ·rcases s402 with s402 | s402
                    ·rcases s95 with s95 | s95
                     ·rcases s179 with s179 | s179
                      ·rcases s2536 with s2536 | s2536
                       ·linarith only [s13,s20,s23,s51,s56,s86,s95,s179,s402,s2536]
                       ·rcases s377 with s377 | s377
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s169]
                         ·linarith only [hc,s0,s2,s20,s23,s44,s50,s51,s53,s55,s56,s63,s68,s82,s179,s377,s402,s2536]
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s169]
                         ·linarith only [hc,s0,s2,s9,s15,s20,s50,s53,s55,s56,s63,s68,s82,s377,s2536]
                      ·rcases s3090 with s3090 | s3090
                       ·rcases s452 with s452 | s452
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s144]
                         ·linarith only [hc,s0,s2,s3,s8,s20,s23,s43,s44,s50,s51,s53,s55,s63,s68,s95,s452,s3090]
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s144]
                         ·linarith only [hc,s0,s2,s3,s9,s15,s20,s23,s43,s44,s50,s51,s53,s55,s63,s68,s452,s3090]
                       ·rcases s452 with s452 | s452
                        ·rcases s447 with s447 | s447
                         ·linarith only [hc,s0,s2,s3,s8,s15,s18,s42,s44,s50,s55,s61,s63,s179,s447,s452,s3090]
                         ·linarith only [hc,s0,s2,s3,s14,s15,s43,s44,s50,s53,s55,s63,s82,s402,s447,s3258]
                        ·linarith only [hc,s0,s2,s3,s8,s14,s15,s20,s43,s44,s50,s53,s55,s61,s63,s452,s3258]
                     ·rcases s334 with s334 | s334
                      ·rcases s179 with s179 | s179
                       ·linarith only [hc,s0,s2,s9,s15,s20,s21,s50,s53,s55,s56,s61,s82,s86,s95,s179,s334]
                       ·rcases s2998 with s2998 | s2998
                        ·rcases s184 with s184 | s184
                         ·linarith only [hc,s0,s2,s9,s15,s20,s21,s50,s53,s55,s56,s61,s82,s86,s95,s184,s2998]
                         ·rcases s3932 with s3932 | s3932
                          ·rcases s3153 with s3153 | s3153
                           ·linarith only [hc,s0,s2,s3,s11,s13,s18,s20,s33,s43,s50,s55,s61,s63,s82,s3153,s3932]
                           ·rcases s68 with s68 | s68
                            ·linarith only [s68,s184]
                            ·linarith only [hc,s0,s2,s9,s15,s20,s43,s50,s53,s55,s56,s63,s68,s82,s3153]
                          ·linarith only [s0,s3,s9,s11,s20,s23,s32,s51,s53,s55,s95,s2998,s3932]
                        ·linarith only [hc,s0,s2,s3,s9,s11,s15,s18,s20,s44,s50,s53,s55,s61,s179,s334,s2998]
                      ·linarith only [s0,s3,s9,s11,s23,s51,s55,s95,s334,s402]
                    ·linarith only [hc,s2,s3,s13,s18,s20,s42,s50,s53,s55,s61,s82,s169,s398,s402]
                  ·linarith only [hc,s0,s2,s3,s8,s18,s20,s42,s44,s50,s53,s55,s61,s144,s398,s3258]
               ·linarith only [s20,s56,s86]
               ·rcases s277 with s277 | s277
                ·rcases s68 with s68 | s68
                 ·linarith only [s68,s360]
                 ·rcases s3153 with s3153 | s3153
                  ·rcases s3960 with s3960 | s3960
                   ·linarith only [hc,s4,s9,s20,s21,s23,s42,s50,s51,s61,s76,s82,s86,s3960]
                   ·rcases s434 with s434 | s434
                    ·rcases s144 with s144 | s144
                     ·rcases s95 with s95 | s95
                      ·rcases s132 with s132 | s132
                       ·rcases s452 with s452 | s452
                        ·rcases s88 with s88 | s88
                         ·linarith only [hc,s4,s9,s20,s23,s35,s42,s50,s51,s55,s61,s76,s86,s88,s95,s132,s144,s277,s434,s452]
                         ·linarith only [hc,s0,s2,s13,s20,s23,s35,s50,s51,s53,s55,s61,s63,s82,s86,s88,s132,s144,s434]
                        ·linarith only [hc,s0,s2,s4,s5,s15,s20,s34,s40,s50,s53,s55,s63,s68,s144,s277,s452]
                       ·linarith only [hc,s0,s2,s4,s18,s20,s34,s50,s53,s55,s63,s68,s82,s86,s132,s144,s277]
                      ·linarith only [hc,s2,s4,s5,s9,s11,s20,s21,s34,s50,s53,s55,s61,s82,s86,s95,s144,s277,s3153]
                     ·rcases s402 with s402 | s402
                      ·rcases s169 with s169 | s169
                       ·linarith only [hc,s0,s2,s4,s9,s20,s21,s23,s51,s55,s61,s68,s82,s86,s169,s402]
                       ·rcases s1500 with s1500 | s1500
                        ·rcases s179 with s179 | s179
                         ·rcases s117 with s117 | s117
                          ·linarith only [s0,s3,s23,s51,s56,s63,s117,s179,s402,s1500]
                          ·rcases s334 with s334 | s334
                           ·linarith only [hc,s0,s2,s18,s20,s23,s44,s50,s51,s53,s55,s56,s61,s63,s68,s179,s334,s1500]
                           ·linarith only [s3,s9,s23,s51,s55,s63,s117,s179,s334,s402]
                         ·rcases s117 with s117 | s117
                          ·rcases s452 with s452 | s452
                           ·linarith only [hc,s0,s2,s3,s5,s15,s34,s43,s44,s55,s56,s63,s68,s117,s277,s452,s1500]
                           ·linarith only [hc,s0,s2,s5,s15,s20,s34,s43,s44,s50,s53,s55,s63,s68,s117,s277,s452]
                          ·rcases s452 with s452 | s452
                           ·linarith only [hc,s0,s2,s3,s43,s44,s50,s53,s55,s56,s63,s68,s117,s179,s452,s1500]
                           ·linarith only [hc,s0,s2,s4,s5,s15,s20,s34,s43,s44,s50,s53,s55,s63,s68,s277,s452]
                        ·rcases s3066 with s3066 | s3066
                         ·rcases s334 with s334 | s334
                          ·rcases s179 with s179 | s179
                           ·linarith only [hc,s2,s4,s20,s21,s50,s53,s55,s56,s61,s82,s86,s179,s334,s1500,s3153]
                           ·rcases s57 with s57 | s57 | s57
                            ·rcases s113 with s113 | s113
                             ·rcases s4027 with s4027 | s4027
                              ·rcases s117 with s117 | s117
                               ·rcases s132 with s132 | s132
                                ·rcases s216 with s216 | s216
                                 ·linarith only [hc,s0,s3,s9,s11,s20,s23,s33,s35,s50,s51,s57,s61,s63,s82,s132,s216,s1500,s3153,s4027]
                                 ·linarith only [s1,s3,s5,s13,s20,s23,s24,s32,s34,s43,s51,s55,s56,s82,s113,s117,s216,s1500,s3066,s4027]
                                ·rcases s184 with s184 | s184
                                 ·rcases s114 with s114 | s114
                                  ·linarith only [s1,s13,s20,s24,s32,s34,s43,s55,s56,s86,s113,s114,s117,s132,s184,s277,s3066,s3153]
                                  ·linarith only [s20,s32,s44,s53,s55,s56,s63,s113,s114,s117,s179,s1500,s3066]
                                 ·rcases s3278 with s3278 | s3278
                                  ·linarith only [hc,s0,s3,s6,s9,s11,s18,s20,s35,s44,s50,s53,s55,s57,s184,s1500,s3153,s3278]
                                  ·linarith only [hc,s3,s20,s24,s32,s34,s43,s44,s53,s56,s57,s63,s113,s117,s132,s1500,s3066,s3153,s3278]
                               ·linarith only [hc,s9,s20,s21,s43,s50,s53,s55,s57,s61,s82,s113,s117,s1500,s3153]
                              ·linarith only [hc,s5,s9,s11,s18,s20,s32,s34,s44,s50,s53,s55,s57,s61,s113,s334,s1500,s3153,s4027]
                             ·linarith only [hc,s4,s11,s20,s23,s43,s44,s51,s55,s56,s57,s61,s63,s68,s82,s113,s334]
                            ·linarith only [hc,s2,s9,s20,s23,s43,s44,s50,s51,s53,s55,s57,s61,s63,s68,s179,s1500,s3153]
                            ·linarith only [hc,s2,s3,s9,s11,s15,s20,s44,s50,s53,s55,s57,s61,s63,s82,s334,s1500]
                          ·rcases s968 with s968 | s968
                           ·linarith only [s3,s5,s6,s9,s21,s23,s34,s51,s55,s334,s402,s968,s1500]
                           ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s35,s50,s51,s53,s55,s82,s169,s334,s402,s968,s1500]
                         ·linarith only [hc,s0,s2,s9,s11,s13,s18,s20,s33,s43,s50,s55,s82,s3066,s3153]
                      ·linarith only [hc,s0,s2,s4,s18,s20,s44,s55,s56,s61,s68,s144,s277,s402,s434]
                    ·linarith only [hc,s5,s6,s18,s20,s23,s34,s44,s50,s51,s53,s55,s61,s63,s68,s76,s277,s434,s3960]
                  ·linarith only [hc,s0,s2,s4,s9,s15,s18,s20,s50,s53,s55,s63,s68,s82,s3153]
                ·rcases s144 with s144 | s144
                 ·rcases s113 with s113 | s113
                  ·rcases s402 with s402 | s402
                   ·linarith only [hc,s0,s2,s6,s9,s11,s15,s20,s23,s35,s50,s51,s53,s55,s63,s82,s86,s144,s277,s402]
                   ·linarith only [hc,s1,s9,s15,s18,s21,s23,s42,s50,s51,s55,s61,s63,s76,s86,s113,s144,s402]
                  ·linarith only [hc,s1,s4,s6,s11,s15,s20,s35,s50,s53,s76,s86,s113,s118,s144,s277]
                 ·rcases s68 with s68 | s68
                  ·linarith only [s68,s144]
                  ·rcases s2670 with s2670 | s2670
                   ·rcases s401 with s401 | s401
                    ·rcases s3164 with s3164 | s3164
                     ·linarith only [hc,s20,s23,s42,s44,s50,s51,s53,s55,s56,s61,s63,s68,s76,s401,s2670,s3164]
                     ·linarith only [hc,s0,s2,s20,s21,s44,s50,s53,s55,s61,s63,s68,s76,s2670,s3164]
                    ·rcases s114 with s114 | s114
                     ·linarith only [hc,s0,s2,s9,s15,s20,s44,s50,s53,s55,s63,s68,s114,s401,s2670]
                     ·rcases s2540 with s2540 | s2540
                      ·rcases s890 with s890 | s890
                       ·linarith only [hc,s0,s2,s4,s15,s20,s21,s44,s55,s56,s61,s68,s890,s2540,s2670]
                       ·rcases s58 with s58 | s58 | s58
                        ·rcases s88 with s88 | s88
                         ·rcases s839 with s839 | s839
                          ·linarith only [hc,s0,s6,s14,s18,s20,s21,s50,s53,s55,s56,s58,s63,s88,s114,s839,s890]
                          ·rcases s382 with s382 | s382
                           ·rcases s132 with s132 | s132
                            ·rcases s2806 with s2806 | s2806
                             ·linarith only [hc,s0,s4,s15,s20,s35,s44,s50,s53,s55,s56,s58,s63,s132,s382,s2670,s2806]
                             ·linarith only [hc,s0,s9,s15,s20,s21,s44,s50,s53,s55,s58,s61,s63,s114,s2670,s2806]
                            ·linarith only [hc,s0,s9,s15,s18,s20,s44,s50,s53,s55,s58,s63,s114,s132,s839,s2670]
                           ·linarith only [hc,s4,s5,s9,s20,s21,s23,s34,s50,s51,s53,s55,s58,s68,s88,s382,s401,s890,s2670]
                         ·linarith only [hc,s0,s4,s9,s20,s43,s44,s50,s53,s55,s58,s68,s88,s401,s2670]
                        ·linarith only [s58,s315]
                        ·linarith only [hc,s2,s9,s15,s20,s23,s44,s50,s51,s53,s55,s58,s63,s114,s401,s890,s2670]
                      ·linarith only [hc,s1,s9,s14,s18,s44,s50,s53,s55,s76,s401,s2540]
                   ·rcases s1469 with s1469 | s1469
                    ·rcases s1832 with s1832 | s1832
                     ·rcases s382 with s382 | s382
                      ·rcases s132 with s132 | s132
                       ·rcases s609 with s609 | s609
                        ·linarith only [hc,s0,s1,s9,s11,s35,s44,s50,s53,s55,s76,s132,s382,s609,s1832,s2670]
                        ·rcases s88 with s88 | s88
                         ·rcases s659 with s659 | s659
                          ·linarith only [s0,s3,s5,s34,s55,s56,s63,s68,s88,s609,s659,s1832,s2670]
                          ·rcases s574 with s574 | s574
                           ·rcases s1131 with s1131 | s1131
                            ·linarith only [hc,s0,s2,s9,s11,s20,s35,s44,s50,s53,s55,s132,s574,s659,s1131,s2670]
                            ·linarith only [hc,s2,s3,s5,s20,s34,s40,s44,s50,s55,s56,s63,s88,s1131,s1832,s2670]
                           ·linarith only [hc,s2,s5,s9,s20,s21,s34,s44,s50,s53,s55,s61,s88,s574,s609,s1832,s2670]
                         ·linarith only [hc,s0,s2,s3,s13,s20,s35,s43,s44,s50,s53,s55,s63,s88,s132,s382]
                       ·rcases s2540 with s2540 | s2540
                        ·rcases s88 with s88 | s88
                         ·rcases s574 with s574 | s574
                          ·rcases s569 with s569 | s569
                           ·rcases s1086 with s1086 | s1086
                            ·rcases s2124 with s2124 | s2124
                             ·rcases s609 with s609 | s609
                              ·linarith only [hc,s0,s2,s3,s9,s11,s20,s35,s44,s50,s53,s55,s63,s132,s609,s2124,s2670]
                              ·linarith only [hc,s2,s3,s20,s34,s43,s44,s55,s56,s63,s88,s132,s609,s1832,s2670]
                             ·linarith only [s0,s6,s18,s34,s55,s56,s88,s1086,s1832,s2124,s2670]
                            ·linarith only [hc,s0,s1,s6,s9,s11,s35,s44,s50,s53,s55,s76,s569,s1086,s1832,s2670]
                           ·linarith only [hc,s0,s1,s6,s9,s11,s35,s50,s53,s55,s76,s569,s574,s1469,s1832,s2670]
                          ·linarith only [hc,s2,s9,s11,s20,s21,s34,s44,s50,s53,s55,s61,s76,s132,s574,s2670]
                         ·linarith only [hc,s0,s2,s3,s13,s20,s21,s44,s50,s53,s55,s61,s63,s88,s2540]
                        ·linarith only [hc,s0,s1,s3,s6,s35,s50,s53,s55,s63,s76,s382,s1469,s1832,s2540,s2670]
                      ·rcases s88 with s88 | s88
                       ·linarith only [hc,s1,s5,s18,s20,s34,s44,s50,s53,s76,s88,s382,s1832,s2670]
                       ·rcases s432 with s432 | s432
                        ·linarith only [hc,s1,s3,s5,s20,s21,s34,s44,s50,s53,s55,s56,s61,s63,s76,s432,s1832,s2670]
                        ·rcases s132 with s132 | s132
                         ·rcases s2540 with s2540 | s2540
                          ·linarith only [hc,s2,s5,s20,s21,s34,s44,s61,s88,s382,s1832,s2540,s2670]
                          ·linarith only [hc,s0,s1,s9,s21,s35,s50,s53,s55,s61,s76,s132,s432,s1832,s2540,s2670]
                         ·linarith only [hc,s1,s20,s21,s34,s41,s44,s50,s61,s76,s132,s382,s1832,s2670]
                     ·rcases s436 with s436 | s436
                      ·rcases s58 with s58 | s58 | s58
                       ·rcases s115 with s115 | s115
                        ·rcases s1497 with s1497 | s1497
                         ·rcases s117 with s117 | s117
                          ·rcases s447 with s447 | s447
                           ·rcases s382 with s382 | s382
                            ·linarith only [hc,s3,s6,s11,s35,s40,s44,s50,s53,s55,s58,s63,s115,s382,s447,s1832]
                            ·rcases s770 with s770 | s770
                             ·linarith only [hc,s4,s5,s6,s13,s20,s23,s34,s40,s50,s51,s55,s56,s58,s68,s117,s382,s770,s1497]
                             ·linarith only [hc,s3,s9,s11,s18,s23,s44,s51,s55,s58,s61,s115,s436,s447,s770,s1832]
                           ·rcases s1484 with s1484 | s1484
                            ·linarith only [hc,s3,s11,s43,s44,s50,s53,s55,s58,s63,s115,s447,s1484,s1832]
                            ·linarith only [hc,s9,s11,s13,s41,s42,s50,s58,s1484,s1497,s1832]
                          ·linarith only [hc,s3,s21,s43,s44,s50,s53,s55,s58,s61,s63,s115,s117,s1497,s1832]
                         ·linarith only [hc,s1,s3,s11,s44,s50,s53,s55,s63,s76,s115,s118,s436,s1497]
                        ·linarith only [hc,s4,s9,s15,s23,s42,s44,s50,s51,s55,s58,s61,s63,s68,s115,s1832,s2670]
                       ·linarith only [s58,s315]
                       ·linarith only [hc,s2,s3,s15,s23,s44,s50,s51,s53,s55,s58,s61,s63,s76,s1832]
                      ·linarith only [hc,s2,s5,s6,s11,s13,s18,s20,s23,s44,s51,s61,s68,s118,s436]
                    ·linarith only [hc,s1,s2,s6,s9,s15,s42,s43,s50,s76,s1469,s2670]
              ·rcases s68 with s68 | s68
               ·linarith only [s68,s360]
               ·linarith only [hc,s0,s2,s3,s15,s20,s43,s50,s53,s55,s63,s68,s86,s118]
   ·linarith only [hc,s1,s10,s14,s15,s17,s18,s20,s23,s30,s31,s51,s61,s76,s82]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
