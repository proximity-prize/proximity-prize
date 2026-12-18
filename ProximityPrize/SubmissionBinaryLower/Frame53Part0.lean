import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 12391600 in
theorem companionFrame53_0 {k l s a d o Z i b t R H T v g e m C J W : ℤ}
  (s0 : 0 ≤ i)
  (s1 : 0 ≤ b)
  (s2 : 0 ≤ i-b)
  (s3 : 0 ≤ -i+e)
  (s4 : 0 ≤ 1-e)
  (s5 : 0 ≤ H)
  (s6 : 0 ≤ 1-i-H)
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
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32 : 0 ≤ l+2*a-o-2*t+2*J)
  (s33 : 0 ≤ -l-2*a+o+2*t-2*J)
  (s34 : 0 ≤ -k+2*a-4*H+2*W)
  (s35 : 0 ≤ k-2*a+4*H-2*W)
  (s40 : 0 ≤ 9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (s41 : 0 ≤ 17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (s42 : 0 ≤ 9*k-12*s+2*a+4*d-2*Z+30*i+2*H)
  (s43 : 0 ≤ 10*k-2*l-7*s+3*a+5*d-3*o-2*Z+33*i-4*b+2*t+R+2*H+v)
  (s44 : 0 ≤ 4-R-T+v)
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
  (s65 : 0 ≤ -g ∨ 0 ≤ a+2*d-i+4*g+e-m)
  (s67 : 0 ≤ -R-T+v ∨ 0 ≤ -4-R+T ∨ 0 ≤ -4+R-T)
  (s82 : 0 ≤ -12+2*R-W ∨ 0 ≤ 8-2*R+W)
  (s84 : 0 ≤ 2*T-v ∨ 0 ≤ -8-2*T+v)
  (s85 : 0 ≤ -4+t-g ∨ 0 ≤ -t+g)
  (s88 : 0 ≤ -t ∨ 0 ≤ -1+t)
  (s93 : 0 ≤ -12+4*t+2*R-W ∨ 0 ≤ 8-4*t-2*R+W)
  (s96 : 0 ≤ -W ∨ 0 ≤ -2+W)
  (s97 : 0 ≤ -H ∨ 0 ≤ -1+H)
  (s132 : 0 ≤ 2*R-W ∨ 0 ≤ -4-2*R+W)
  (s133 : 0 ≤ -k-2*Z ∨ 0 ≤ -4+k+2*Z)
  (s134 : 0 ≤ -k ∨ 0 ≤ -2+k)
  (s135 : 0 ≤ -m ∨ 0 ≤ -1+m)
  (s136 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s137 : 0 ≤ -g ∨ 0 ≤ -1+g)
  (s140 : 0 ≤ -1-R ∨ 0 ≤ R)
  (s143 : 0 ≤ -J ∨ 0 ≤ -1+J)
  (s167 : 0 ≤ -4-R+T ∨ 0 ≤ R-T)
  (s171 : 0 ≤ -1-l ∨ 0 ≤ l)
  (s200 : 0 ≤ t-g ∨ 0 ≤ -4-t+g)
  (s201 : 0 ≤ -8+2*R-v ∨ 0 ≤ -2*R+v)
  (s212 : 0 ≤ -4-2*R-W ∨ 0 ≤ 2*R+W)
  (s223 : 0 ≤ 1-g ∨ 0 ≤ -2+g)
  (s267 : 0 ≤ -1-d+g ∨ 0 ≤ d-g)
  (s270 : 0 ≤ 6*R-2*T-2*W ∨ 0 ≤ -8-6*R+2*T+2*W)
  (s273 : 0 ≤ 4+a-i+e-m ∨ 0 ≤ -6-a+i-e+m)
  (s299 : 0 ≤ -d ∨ 0 ≤ -1+d)
  (s303 : 0 ≤ -1-J ∨ 0 ≤ J)
  (s304 : 0 ≤ -4-4*d-t+g ∨ 0 ≤ 4*d+t-g)
  (s316 : 0 ≤ -4+J-W ∨ 0 ≤ -J+W)
  (s326 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s339 : 0 ≤ -4-2*R+J ∨ 0 ≤ 2*R-J)
  (s342 : 0 ≤ -a+Z ∨ 0 ≤ -2+a-Z)
  (s344 : 0 ≤ 2*d-o ∨ 0 ≤ -1-2*d+o)
  (s354 : 0 ≤ -a ∨ 0 ≤ -1+a)
  (s357 : 0 ≤ -8+2*R-2*T-4*W ∨ 0 ≤ -2*R+2*T+4*W)
  (s383 : 0 ≤ J-W ∨ 0 ≤ -4-J+W)
  (s431 : 0 ≤ -2-W ∨ 0 ≤ W)
  (s447 : 0 ≤ 2+a-i+e-m ∨ 0 ≤ -4-a+i-e+m)
  (s529 : 0 ≤ 2*R+4*g-W ∨ 0 ≤ -4-2*R-4*g+W)
  (s543 : 0 ≤ -a+Z-2*t ∨ 0 ≤ -2+a-Z+2*t)
  (s555 : 0 ≤ -3*t-g ∨ 0 ≤ -4+3*t+g)
  (s568 : 0 ≤ -1+H-g ∨ 0 ≤ -H+g)
  (s599 : 0 ≤ -s ∨ 0 ≤ -1+s)
  (s639 : 0 ≤ -4-k-2*Z ∨ 0 ≤ k+2*Z)
  (s652 : 0 ≤ -2-k ∨ 0 ≤ k)
  (s668 : 0 ≤ -4+2*R-W ∨ 0 ≤ -2*R+W)
  (s728 : 0 ≤ -1-d+o ∨ 0 ≤ d-o)
  (s730 : 0 ≤ l-d ∨ 0 ≤ -1-l+d)
  (s859 : 0 ≤ -4+2*R+W ∨ 0 ≤ -2*R-W)
  (s873 : 0 ≤ -5*R+T ∨ 0 ≤ -4+5*R-T)
  (s950 : 0 ≤ -1-o ∨ 0 ≤ o)
  (s1320 : 0 ≤ -J-W ∨ 0 ≤ -4+J+W)
  (s1321 : 0 ≤ -4+J-3*W ∨ 0 ≤ -J+3*W)
  (s1359 : 0 ≤ -2-k+2*s ∨ 0 ≤ k-2*s)
  (s2139 : 0 ≤ 12+a-i+e-m ∨ 0 ≤ -14-a+i-e+m)
  (s2185 : 0 ≤ 10*R-2*T ∨ 0 ≤ -8-10*R+2*T) :
  0 ≤ 3*k-l+a+5*d-3*o+10*i-b+2*t+H+v := by
 by_contra! hneg
 have hc : 3*k-l+a+5*d-3*o+10*i-b+2*t+H+v ≤ -1 := by clear * - hneg; omega
 rcases s82 with s82 | s82
 ·linarith only [hc,s2,s3,s4,s5,s9,s11,s13,s16,s18,s20,s21,s24,s31,s34,s44,s82]
 ·rcases s93 with s93 | s93
  ·linarith only [hc,s2,s3,s4,s5,s9,s11,s13,s16,s18,s21,s24,s31,s34,s44,s93]
  ·rcases s84 with s84 | s84
   ·rcases s140 with s140 | s140
    ·rcases s136 with s136 | s136
     ·rcases s67 with s67 | s67 | s67
      ·linarith only [hc,s2,s5,s6,s9,s12,s13,s18,s20,s24,s25,s43,s67,s84,s136,s140]
      ·linarith only [hc,s2,s5,s6,s9,s12,s13,s18,s20,s24,s25,s43,s44,s67,s136,s140]
      ·rcases s96 with s96 | s96
       ·linarith only [s3,s4,s5,s9,s12,s21,s34,s67,s96,s136,s140]
       ·rcases s212 with s212 | s212
        ·linarith only [s5,s6,s9,s12,s18,s25,s34,s136,s212]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s2,s9,s11,s20,s21,s24,s27,s35,s44,s61,s67,s96,s136,s140]
         ·linarith only [hc,s2,s6,s9,s11,s20,s21,s24,s27,s35,s44,s61,s67,s136,s212]
         ·linarith only [hc,s2,s6,s9,s11,s12,s17,s20,s24,s25,s35,s44,s61,s84,s96,s136,s212]
     ·rcases s201 with s201 | s201
      ·rcases s55 with s55 | s55
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s2,s5,s9,s11,s20,s21,s24,s44,s61,s136,s140,s201]
        ·linarith only [hc,s2,s3,s4,s5,s9,s11,s18,s20,s21,s24,s25,s44,s61,s136,s201]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s4,s5,s9,s10,s12,s20,s21,s23,s24,s44,s51,s61,s140,s201]
         ·rcases s200 with s200 | s200
          ·rcases s54 with s54 | s54
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s2,s3,s4,s5,s9,s20,s21,s23,s24,s44,s51,s55,s61,s63,s140,s200,s201]
            ·linarith only [hc,s2,s3,s4,s5,s9,s21,s23,s24,s44,s51,s54,s55,s61,s63,s140,s200,s201]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s2,s3,s4,s5,s9,s20,s21,s23,s24,s44,s51,s55,s61,s63,s140,s200,s201]
            ·linarith only [hc,s2,s3,s4,s5,s9,s21,s23,s24,s44,s51,s54,s55,s61,s63,s140,s200,s201]
          ·linarith only [hc,s2,s3,s5,s9,s11,s18,s20,s21,s23,s24,s25,s44,s51,s61,s84,s136,s200]
         ·linarith only [hc,s2,s3,s4,s5,s9,s12,s20,s21,s23,s24,s44,s51,s55,s61,s140,s201]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s2,s3,s4,s5,s9,s12,s13,s20,s21,s23,s24,s43,s44,s51,s140,s201]
        ·rcases s273 with s273 | s273
         ·rcases s304 with s304 | s304
          ·linarith only [hc,s2,s5,s6,s9,s12,s13,s18,s20,s24,s31,s44,s55,s84,s136,s140,s304]
          ·rcases s200 with s200 | s200
           ·rcases s339 with s339 | s339
            ·linarith only [hc,s2,s5,s6,s9,s10,s11,s18,s21,s25,s33,s44,s55,s339]
            ·rcases s223 with s223 | s223
             ·rcases s212 with s212 | s212
              ·rcases s63 with s63 | s63
               ·linarith only [hc,s2,s3,s5,s9,s13,s21,s23,s24,s34,s42,s43,s44,s51,s55,s63,s200,s201,s212,s223]
               ·rcases s58 with s58 | s58 | s58
                ·linarith only [hc,s3,s5,s9,s13,s18,s21,s23,s24,s34,s43,s44,s51,s55,s58,s63,s200,s201,s212,s223]
                ·linarith only [s3,s5,s6,s23,s44,s51,s58,s140,s201]
                ·linarith only [hc,s2,s3,s5,s6,s9,s13,s23,s24,s34,s43,s44,s51,s55,s58,s63,s200,s201,s212,s223]
              ·rcases s342 with s342 | s342
               ·rcases s344 with s344 | s344
                ·linarith only [hc,s0,s1,s5,s11,s23,s24,s32,s43,s44,s51,s55,s140,s200,s201,s273,s339,s342,s344]
                ·rcases s267 with s267 | s267
                 ·rcases s63 with s63 | s63
                  ·linarith only [s9,s23,s44,s51,s55,s63,s201,s223,s267,s273]
                  ·linarith only [hc,s2,s6,s9,s23,s24,s35,s43,s44,s51,s55,s63,s140,s200,s201,s212,s223,s267,s273,s342]
                 ·rcases s63 with s63 | s63
                  ·linarith only [s14,s63,s140,s267,s342,s344]
                  ·linarith only [hc,s3,s14,s21,s23,s24,s32,s35,s43,s44,s51,s55,s63,s84,s140,s200,s212,s267,s339,s342,s344]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s2,s3,s9,s13,s21,s23,s24,s35,s43,s44,s51,s55,s63,s140,s200,s201,s212,s342]
                ·linarith only [hc,s0,s2,s3,s9,s13,s21,s23,s24,s35,s43,s44,s51,s55,s63,s140,s200,s201,s212,s342]
             ·linarith only [hc,s2,s3,s5,s9,s13,s18,s23,s24,s40,s43,s44,s51,s55,s84,s136,s140,s200,s223]
           ·linarith only [hc,s2,s5,s9,s13,s18,s20,s21,s24,s42,s43,s44,s55,s84,s140,s200,s304]
         ·rcases s200 with s200 | s200
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s0,s2,s3,s5,s9,s13,s18,s24,s43,s44,s63,s84,s136,s140,s200,s273]
           ·linarith only [hc,s0,s2,s3,s5,s9,s11,s13,s18,s24,s43,s44,s55,s63,s84,s136,s200,s273]
          ·linarith only [hc,s0,s2,s3,s5,s9,s11,s13,s18,s20,s24,s43,s44,s55,s84,s136,s200,s273]
        ·linarith only [hc,s2,s3,s4,s5,s9,s12,s13,s18,s20,s21,s23,s24,s43,s44,s51,s140,s201]
      ·rcases s67 with s67 | s67 | s67
       ·rcases s167 with s167 | s167
        ·linarith only [hc,s0,s2,s5,s9,s12,s13,s16,s18,s20,s21,s24,s25,s43,s67,s167]
        ·rcases s599 with s599 | s599
         ·linarith only [hc,s2,s5,s9,s16,s18,s20,s21,s24,s25,s67,s136,s140,s167,s599]
         ·rcases s383 with s383 | s383
          ·rcases s543 with s543 | s543
           ·linarith only [hc,s5,s9,s16,s18,s20,s24,s25,s43,s136,s140,s201,s543,s599]
           ·rcases s134 with s134 | s134
            ·rcases s58 with s58 | s58 | s58
             ·linarith only [hc,s5,s9,s13,s20,s21,s24,s33,s34,s42,s43,s58,s67,s134,s167,s383,s543]
             ·rcases s639 with s639 | s639
              ·linarith only [s3,s4,s13,s21,s140,s167,s639]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s2,s3,s5,s9,s20,s21,s22,s24,s43,s51,s67,s136,s140,s167,s543,s639]
               ·linarith only [hc,s2,s3,s5,s9,s13,s20,s21,s22,s24,s43,s51,s58,s67,s136,s140,s167,s543]
               ·linarith only [hc,s2,s3,s5,s9,s13,s20,s21,s22,s24,s43,s51,s58,s67,s136,s140,s167,s639]
             ·linarith only [hc,s2,s5,s9,s13,s16,s20,s21,s24,s25,s33,s34,s43,s58,s67,s84,s134,s383]
            ·linarith only [hc,s0,s2,s5,s9,s13,s18,s20,s21,s24,s25,s33,s34,s43,s67,s84,s134,s383]
          ·linarith only [hc,s2,s9,s12,s13,s18,s20,s21,s24,s25,s31,s32,s35,s43,s67,s136,s201,s383]
       ·rcases s339 with s339 | s339
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s5,s9,s13,s16,s18,s20,s22,s24,s33,s43,s44,s51,s67,s140,s339]
         ·linarith only [hc,s0,s2,s3,s5,s9,s13,s18,s20,s22,s24,s25,s33,s43,s44,s51,s67,s140,s339]
         ·linarith only [hc,s0,s2,s3,s5,s16,s18,s22,s25,s33,s44,s51,s67,s136,s339]
        ·rcases s316 with s316 | s316
         ·linarith only [hc,s0,s2,s5,s9,s13,s16,s18,s20,s21,s24,s33,s34,s43,s44,s201,s316,s339]
         ·rcases s599 with s599 | s599
          ·linarith only [hc,s0,s2,s9,s16,s18,s20,s24,s32,s35,s44,s67,s136,s316,s339,s599]
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [s62,s599]
           ·rcases s431 with s431 | s431
            ·rcases s652 with s652 | s652
             ·linarith only [hc,s1,s3,s4,s6,s12,s13,s20,s24,s32,s35,s43,s136,s201,s316,s339,s652]
             ·rcases s326 with s326 | s326
              ·rcases s132 with s132 | s132
               ·rcases s50 with s50 | s50
                ·linarith only [s50,s599]
                ·rcases s133 with s133 | s133
                 ·rcases s730 with s730 | s730
                  ·linarith only [s1,s9,s12,s13,s24,s31,s133,s326,s599,s730]
                  ·rcases s51 with s51 | s51 | s51
                   ·rcases s171 with s171 | s171
                    ·linarith only [hc,s0,s2,s9,s20,s32,s35,s50,s171,s201,s316,s339,s599,s652]
                    ·linarith only [hc,s0,s2,s3,s9,s13,s20,s22,s24,s32,s35,s43,s51,s171,s201,s316,s652,s730]
                   ·linarith only [s3,s13,s18,s20,s51,s62,s133,s326,s599]
                   ·linarith only [hc,s0,s2,s3,s9,s18,s20,s22,s32,s35,s50,s51,s201,s316,s599,s652,s730]
                 ·linarith only [hc,s0,s2,s5,s9,s12,s14,s20,s24,s32,s34,s43,s44,s67,s132,s133,s339]
               ·linarith only [hc,s0,s1,s6,s9,s12,s13,s20,s24,s32,s35,s43,s132,s201,s339,s431]
              ·linarith only [hc,s2,s5,s9,s12,s13,s20,s24,s32,s43,s44,s67,s136,s326,s339,s652]
            ·linarith only [hc,s0,s2,s6,s9,s13,s20,s24,s31,s32,s35,s136,s201,s339,s431,s599]
           ·linarith only [hc,s2,s6,s9,s12,s20,s21,s24,s32,s35,s44,s62,s67,s316,s339,s599]
       ·linarith only [s67,s84,s201]
    ·rcases s52 with s52 | s52
     ·rcases s96 with s96 | s96
      ·rcases s85 with s85 | s85
       ·linarith only [s10,s85,s93,s96,s140]
       ·rcases s339 with s339 | s339
        ·rcases s201 with s201 | s201
         ·linarith only [hc,s2,s5,s9,s11,s13,s16,s18,s20,s21,s23,s24,s33,s43,s44,s52,s201,s339]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s0,s2,s5,s9,s11,s16,s18,s20,s24,s33,s61,s140,s201,s339]
          ·linarith only [hc,s0,s2,s5,s9,s11,s16,s18,s20,s24,s33,s61,s140,s201,s339]
          ·linarith only [hc,s0,s2,s5,s9,s11,s20,s21,s24,s26,s33,s61,s85,s140,s201,s339]
        ·rcases s134 with s134 | s134
         ·rcases s326 with s326 | s326
          ·rcases s316 with s316 | s316
           ·rcases s67 with s67 | s67 | s67
            ·linarith only [hc,s2,s5,s9,s13,s20,s21,s24,s26,s33,s34,s40,s67,s84,s316,s326,s339]
            ·linarith only [hc,s0,s2,s5,s9,s13,s20,s24,s26,s33,s34,s40,s44,s67,s140,s316,s339]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s0,s2,s5,s9,s11,s20,s21,s24,s26,s33,s34,s44,s61,s67,s316]
             ·linarith only [s19,s20,s21,s61,s67,s134,s326]
             ·linarith only [hc,s2,s5,s9,s10,s11,s20,s21,s24,s33,s34,s44,s61,s67,s134,s316,s326]
           ·rcases s136 with s136 | s136
            ·linarith only [s27,s136,s326]
            ·rcases s97 with s97 | s97
             ·rcases s67 with s67 | s67 | s67
              ·linarith only [hc,s1,s13,s20,s21,s24,s32,s35,s43,s67,s97,s134,s136,s140,s316,s326]
              ·linarith only [hc,s1,s13,s20,s24,s32,s35,s43,s44,s67,s97,s134,s136,s140,s316,s326]
              ·linarith only [hc,s2,s11,s13,s20,s21,s24,s32,s35,s40,s44,s67,s97,s134,s136,s316,s326]
             ·rcases s67 with s67 | s67 | s67
              ·linarith only [hc,s2,s9,s13,s20,s21,s24,s26,s31,s34,s67,s96,s97,s140,s326]
              ·linarith only [hc,s0,s2,s9,s13,s20,s24,s26,s31,s34,s44,s67,s96,s97,s140]
              ·linarith only [hc,s2,s9,s13,s20,s21,s24,s31,s34,s44,s67,s96,s97,s134,s326]
          ·rcases s67 with s67 | s67 | s67
           ·linarith only [hc,s2,s5,s9,s11,s13,s16,s18,s20,s24,s27,s43,s67,s84,s140,s326]
           ·linarith only [hc,s2,s5,s9,s11,s13,s16,s18,s20,s24,s27,s43,s44,s67,s140,s326]
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [s3,s56,s326]
            ·linarith only [hc,s2,s5,s11,s13,s17,s18,s20,s21,s23,s24,s26,s43,s44,s52,s56,s67]
            ·rcases s639 with s639 | s639
             ·linarith only [s5,s6,s13,s16,s18,s639]
             ·rcases s599 with s599 | s599
              ·linarith only [hc,s2,s5,s9,s12,s15,s20,s21,s24,s26,s44,s67,s326,s599,s639]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [s61,s599]
               ·linarith only [hc,s2,s5,s6,s9,s12,s18,s20,s23,s24,s26,s44,s52,s61,s67,s599]
               ·linarith only [hc,s2,s5,s6,s9,s12,s18,s20,s21,s23,s24,s44,s52,s56,s61,s67,s599]
         ·rcases s67 with s67 | s67 | s67
          ·linarith only [hc,s0,s2,s5,s9,s13,s20,s24,s27,s34,s40,s67,s84,s96,s134,s140]
          ·linarith only [hc,s0,s2,s5,s9,s13,s20,s24,s27,s34,s40,s44,s67,s96,s134,s140]
          ·rcases s55 with s55 | s55
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s2,s5,s9,s12,s18,s20,s23,s24,s34,s44,s52,s61,s67,s96,s134]
            ·linarith only [hc,s2,s5,s9,s12,s18,s19,s20,s23,s24,s44,s52,s61,s67,s134]
            ·linarith only [hc,s0,s2,s5,s9,s10,s18,s20,s23,s24,s44,s52,s55,s61,s67,s134]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s2,s5,s9,s12,s18,s20,s23,s24,s34,s44,s52,s61,s67,s96,s134]
            ·linarith only [hc,s2,s5,s9,s12,s18,s19,s20,s23,s24,s44,s52,s61,s67,s134]
            ·linarith only [hc,s0,s2,s5,s9,s10,s18,s20,s23,s24,s34,s44,s52,s55,s61,s67,s96,s134]
      ·rcases s60 with s60 | s60
       ·rcases s134 with s134 | s134
        ·rcases s136 with s136 | s136
         ·linarith only [s6,s11,s27,s35,s96,s134,s136]
         ·rcases s383 with s383 | s383
          ·rcases s67 with s67 | s67 | s67
           ·linarith only [hc,s0,s2,s9,s11,s13,s16,s18,s20,s21,s24,s33,s35,s43,s67,s96,s140,s383]
           ·linarith only [hc,s0,s2,s9,s11,s13,s16,s18,s20,s24,s33,s35,s43,s44,s67,s96,s140,s383]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s2,s9,s11,s16,s18,s20,s21,s24,s33,s35,s44,s61,s67,s96,s383]
            ·linarith only [s4,s6,s18,s19,s20,s23,s35,s52,s60,s61,s67,s96,s134]
            ·linarith only [hc,s2,s6,s9,s10,s11,s20,s21,s24,s33,s35,s44,s61,s67,s96,s134,s383]
          ·linarith only [s1,s6,s11,s12,s13,s20,s24,s31,s32,s35,s96,s134,s136,s383]
        ·rcases s67 with s67 | s67 | s67
         ·linarith only [hc,s0,s2,s9,s11,s13,s18,s20,s23,s24,s31,s35,s52,s67,s96,s134,s140]
         ·linarith only [hc,s0,s2,s9,s11,s13,s20,s24,s31,s35,s44,s67,s96,s134,s140]
         ·linarith only [hc,s0,s2,s4,s9,s13,s18,s20,s23,s24,s31,s35,s44,s52,s60,s67,s96,s134]
       ·rcases s67 with s67 | s67 | s67
        ·linarith only [hc,s0,s2,s3,s9,s11,s13,s18,s20,s23,s24,s31,s35,s52,s60,s67,s96,s140]
        ·linarith only [hc,s0,s2,s3,s9,s11,s13,s18,s20,s24,s31,s35,s44,s60,s67,s96,s140]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s0,s2,s3,s9,s11,s12,s18,s20,s23,s24,s35,s44,s52,s60,s61,s67,s96]
         ·linarith only [hc,s2,s3,s9,s11,s12,s18,s19,s20,s23,s24,s35,s44,s52,s60,s61,s67,s96]
         ·linarith only [hc,s0,s2,s3,s9,s10,s11,s17,s18,s20,s23,s24,s35,s44,s52,s60,s61,s67,s96]
     ·rcases s60 with s60 | s60
      ·rcases s53 with s53 | s53
       ·rcases s326 with s326 | s326
        ·rcases s303 with s303 | s303
         ·rcases s134 with s134 | s134
          ·rcases s136 with s136 | s136
           ·linarith only [s27,s136,s326]
           ·rcases s67 with s67 | s67 | s67
            ·linarith only [hc,s2,s5,s9,s13,s20,s21,s24,s26,s32,s40,s67,s136,s140,s303,s326]
            ·linarith only [hc,s0,s2,s5,s9,s13,s20,s24,s26,s32,s42,s44,s67,s136,s140,s303]
            ·linarith only [hc,s2,s9,s13,s20,s21,s24,s32,s35,s40,s44,s67,s82,s134,s136,s303,s326]
          ·rcases s67 with s67 | s67 | s67
           ·linarith only [hc,s0,s2,s5,s9,s20,s32,s53,s67,s84,s134,s140,s303]
           ·linarith only [hc,s0,s2,s5,s9,s20,s32,s44,s53,s67,s134,s140,s303]
           ·linarith only [hc,s2,s5,s9,s20,s21,s32,s44,s53,s67,s134,s303]
         ·rcases s67 with s67 | s67 | s67
          ·rcases s136 with s136 | s136
           ·linarith only [s27,s136,s326]
           ·rcases s599 with s599 | s599
            ·rcases s431 with s431 | s431
             ·linarith only [hc,s0,s2,s5,s9,s20,s21,s24,s26,s33,s34,s67,s140,s303,s431,s599]
             ·rcases s134 with s134 | s134
              ·rcases s132 with s132 | s132
               ·rcases s316 with s316 | s316
                ·linarith only [hc,s0,s2,s9,s11,s20,s21,s24,s26,s33,s35,s67,s140,s316,s431,s599]
                ·linarith only [hc,s0,s2,s9,s20,s24,s26,s32,s35,s67,s84,s132,s136,s316,s599]
               ·linarith only [s0,s6,s11,s35,s132,s134,s140]
              ·linarith only [hc,s0,s2,s5,s9,s11,s20,s24,s67,s84,s134,s136,s140,s599]
            ·linarith only [hc,s1,s5,s9,s11,s13,s20,s24,s41,s43,s67,s84,s140,s326,s599]
          ·rcases s136 with s136 | s136
           ·linarith only [s27,s136,s326]
           ·rcases s431 with s431 | s431
            ·linarith only [hc,s0,s2,s5,s9,s13,s20,s24,s26,s33,s34,s40,s44,s67,s140,s303,s431]
            ·rcases s668 with s668 | s668
             ·linarith only [hc,s0,s2,s5,s9,s11,s13,s20,s24,s26,s40,s44,s67,s136,s431,s668]
             ·rcases s354 with s354 | s354
              ·rcases s339 with s339 | s339
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s2,s5,s9,s11,s20,s24,s26,s33,s44,s61,s67,s140,s339]
                ·linarith only [hc,s0,s2,s5,s9,s11,s20,s24,s26,s33,s44,s61,s67,s140,s339]
                ·linarith only [s10,s19,s61,s67,s140]
               ·linarith only [hc,s2,s9,s13,s20,s24,s26,s32,s35,s42,s44,s67,s136,s339,s354,s668]
              ·linarith only [hc,s0,s2,s9,s13,s20,s24,s26,s33,s35,s42,s44,s67,s140,s303,s354,s668]
          ·rcases s136 with s136 | s136
           ·linarith only [s27,s136,s326]
           ·rcases s431 with s431 | s431
            ·linarith only [hc,s2,s5,s9,s13,s20,s21,s24,s33,s34,s40,s44,s67,s93,s303,s326,s431]
            ·rcases s134 with s134 | s134
             ·rcases s171 with s171 | s171
              ·rcases s1320 with s1320 | s1320
               ·linarith only [hc,s0,s2,s9,s20,s21,s26,s32,s35,s44,s67,s136,s171,s431,s1320]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s2,s9,s11,s20,s21,s24,s26,s33,s35,s44,s61,s67,s1320]
                ·linarith only [s19,s20,s21,s61,s67,s134,s326]
                ·linarith only [hc,s2,s9,s10,s11,s20,s21,s24,s33,s35,s44,s61,s67,s134,s326,s1320]
              ·linarith only [hc,s2,s13,s20,s21,s24,s31,s33,s40,s44,s67,s134,s136,s171,s303,s326]
             ·rcases s56 with s56 | s56 | s56
              ·linarith only [hc,s0,s2,s9,s13,s20,s21,s23,s24,s35,s42,s44,s52,s53,s56,s60,s67,s134,s431]
              ·linarith only [hc,s0,s2,s4,s5,s13,s18,s20,s23,s24,s43,s44,s52,s53,s56,s60,s67,s134]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s0,s2,s4,s5,s9,s20,s21,s23,s24,s44,s52,s60,s61,s67,s134,s136]
               ·linarith only [hc,s2,s4,s5,s9,s18,s19,s20,s23,s24,s33,s44,s52,s60,s61,s67,s303]
               ·linarith only [hc,s0,s2,s4,s5,s9,s20,s21,s23,s24,s44,s52,s53,s56,s60,s61,s67,s134]
        ·rcases s67 with s67 | s67 | s67
         ·linarith only [hc,s2,s5,s9,s11,s12,s13,s16,s18,s20,s24,s43,s67,s84,s140,s326]
         ·linarith only [hc,s2,s5,s9,s11,s12,s13,s16,s18,s20,s24,s43,s44,s67,s140,s326]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s3,s56,s326]
          ·linarith only [hc,s2,s4,s5,s13,s17,s20,s21,s23,s24,s26,s43,s44,s52,s56,s60,s67,s326]
          ·rcases s639 with s639 | s639
           ·linarith only [s5,s6,s13,s16,s18,s639]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s2,s3,s5,s9,s12,s15,s18,s20,s23,s24,s26,s44,s52,s61,s67,s326,s639]
            ·linarith only [hc,s2,s4,s5,s6,s9,s12,s19,s20,s21,s23,s24,s44,s52,s60,s61,s67]
            ·rcases s58 with s58 | s58 | s58
             ·linarith only [hc,s3,s5,s9,s15,s18,s20,s23,s24,s44,s52,s53,s56,s58,s60,s61,s67,s326,s639]
             ·linarith only [hc,s2,s3,s5,s9,s12,s15,s18,s20,s23,s24,s44,s52,s56,s58,s61,s67,s326,s639]
             ·linarith only [hc,s2,s5,s6,s9,s20,s23,s24,s27,s44,s52,s56,s58,s60,s61,s67]
       ·rcases s65 with s65 | s65
        ·rcases s56 with s56 | s56 | s56
         ·rcases s136 with s136 | s136
          ·linarith only [s9,s16,s17,s65,s136]
          ·rcases s1321 with s1321 | s1321
           ·rcases s67 with s67 | s67 | s67
            ·linarith only [hc,s2,s3,s5,s9,s10,s18,s20,s21,s26,s33,s34,s53,s56,s67,s140,s1321]
            ·linarith only [hc,s2,s5,s9,s10,s18,s20,s26,s33,s34,s44,s53,s67,s140,s1321]
            ·linarith only [hc,s2,s3,s5,s9,s10,s18,s20,s21,s26,s33,s34,s44,s53,s56,s67,s1321]
           ·rcases s67 with s67 | s67 | s67
            ·rcases s97 with s97 | s97
             ·linarith only [hc,s0,s2,s10,s11,s20,s32,s35,s53,s56,s60,s67,s84,s97,s136,s140,s1321]
             ·rcases s339 with s339 | s339
              ·linarith only [hc,s0,s2,s9,s10,s11,s18,s20,s21,s26,s33,s53,s67,s97,s140,s339]
              ·linarith only [hc,s2,s9,s10,s18,s20,s32,s53,s67,s84,s97,s136,s339]
            ·rcases s859 with s859 | s859
             ·linarith only [hc,s0,s2,s6,s9,s11,s13,s20,s24,s26,s31,s35,s44,s67,s859]
             ·linarith only [hc,s0,s2,s9,s10,s13,s18,s20,s24,s32,s35,s42,s44,s53,s67,s136,s140,s859,s1321]
            ·rcases s134 with s134 | s134
             ·rcases s96 with s96 | s96
              ·linarith only [hc,s2,s3,s9,s10,s18,s20,s21,s32,s35,s44,s53,s56,s67,s96,s134,s136,s1321]
              ·rcases s383 with s383 | s383
               ·linarith only [hc,s2,s3,s9,s10,s11,s18,s20,s21,s33,s35,s44,s53,s56,s67,s96,s134,s383]
               ·linarith only [hc,s2,s3,s6,s11,s13,s20,s21,s24,s31,s32,s35,s44,s56,s67,s134,s136,s383]
             ·rcases s55 with s55 | s55
              ·linarith only [hc,s0,s2,s9,s10,s20,s21,s23,s32,s35,s44,s52,s53,s55,s56,s60,s67,s134,s1321]
              ·linarith only [hc,s0,s2,s9,s10,s20,s21,s23,s32,s35,s44,s52,s53,s55,s56,s60,s67,s140,s1321]
         ·rcases s67 with s67 | s67 | s67
          ·linarith only [hc,s0,s2,s5,s11,s13,s17,s19,s20,s21,s23,s24,s43,s52,s56,s60,s67,s140]
          ·linarith only [hc,s0,s1,s5,s11,s12,s13,s19,s20,s24,s43,s44,s56,s67,s140]
          ·linarith only [hc,s2,s4,s5,s11,s13,s17,s20,s21,s23,s24,s31,s43,s44,s52,s56,s60,s67]
         ·linarith only [s56,s65]
        ·rcases s67 with s67 | s67 | s67
         ·rcases s431 with s431 | s431
          ·linarith only [hc,s2,s5,s9,s10,s16,s17,s18,s20,s34,s53,s67,s84,s140,s431]
          ·rcases s137 with s137 | s137
           ·rcases s56 with s56 | s56 | s56
            ·rcases s316 with s316 | s316
             ·linarith only [hc,s0,s2,s5,s9,s10,s11,s18,s20,s21,s26,s33,s53,s67,s140,s316,s431]
             ·rcases s97 with s97 | s97
              ·linarith only [hc,s0,s2,s13,s20,s24,s32,s35,s43,s53,s56,s60,s65,s67,s84,s97,s137,s140,s316,s431]
              ·rcases s339 with s339 | s339
               ·linarith only [hc,s0,s2,s6,s9,s10,s11,s20,s21,s33,s35,s53,s56,s60,s67,s140,s316,s339]
               ·linarith only [hc,s0,s2,s9,s18,s20,s21,s26,s32,s53,s56,s65,s67,s97,s137,s140,s339]
            ·linarith only [hc,s0,s2,s5,s11,s13,s17,s19,s20,s21,s23,s24,s43,s52,s56,s60,s67,s140]
            ·linarith only [s56,s137]
           ·linarith only [hc,s2,s5,s9,s11,s18,s20,s21,s27,s35,s53,s67,s84,s137,s140,s431]
         ·rcases s135 with s135 | s135
          ·rcases s137 with s137 | s137
           ·rcases s136 with s136 | s136
            ·linarith only [s9,s16,s17,s136,s137]
            ·rcases s132 with s132 | s132
             ·rcases s316 with s316 | s316
              ·linarith only [hc,s0,s2,s5,s9,s10,s11,s20,s26,s33,s34,s44,s53,s67,s135,s140,s316]
              ·linarith only [hc,s2,s9,s10,s20,s26,s32,s35,s44,s53,s67,s132,s135,s136,s316]
             ·linarith only [hc,s0,s2,s9,s10,s11,s20,s26,s35,s44,s53,s67,s132,s135,s136,s140]
           ·linarith only [hc,s2,s5,s9,s11,s13,s16,s18,s19,s20,s27,s41,s44,s53,s67,s137,s140]
          ·linarith only [hc,s0,s2,s5,s9,s11,s13,s18,s20,s24,s27,s40,s44,s67,s135,s140]
         ·rcases s134 with s134 | s134
          ·rcases s56 with s56 | s56 | s56
           ·rcases s1320 with s1320 | s1320
            ·rcases s136 with s136 | s136
             ·linarith only [s3,s27,s56,s136]
             ·linarith only [hc,s2,s3,s9,s10,s18,s20,s21,s32,s35,s44,s53,s56,s67,s82,s134,s136,s1320]
            ·linarith only [hc,s2,s3,s9,s10,s11,s18,s20,s21,s33,s35,s44,s53,s56,s67,s134,s1320]
           ·linarith only [hc,s2,s4,s5,s11,s13,s17,s20,s21,s23,s24,s31,s43,s44,s52,s56,s60,s67]
           ·rcases s200 with s200 | s200
            ·linarith only [hc,s2,s4,s5,s9,s12,s18,s23,s35,s44,s52,s53,s56,s60,s67,s93,s200]
            ·linarith only [hc,s2,s4,s5,s9,s12,s18,s20,s23,s35,s44,s52,s53,s60,s67,s93,s200]
          ·rcases s55 with s55 | s55
           ·rcases s354 with s354 | s354
            ·linarith only [hc,s0,s2,s4,s5,s9,s10,s20,s23,s44,s52,s53,s55,s60,s67,s134,s354]
            ·rcases s383 with s383 | s383
             ·rcases s56 with s56 | s56 | s56
              ·rcases s431 with s431 | s431
               ·linarith only [hc,s2,s3,s5,s9,s10,s18,s20,s21,s33,s34,s44,s53,s56,s67,s134,s383,s431]
               ·linarith only [hc,s0,s2,s9,s10,s20,s21,s23,s33,s35,s44,s52,s53,s56,s60,s67,s134,s383,s431]
              ·linarith only [hc,s2,s5,s10,s18,s20,s23,s33,s34,s44,s52,s53,s56,s60,s67,s134,s354,s383]
              ·linarith only [hc,s2,s5,s9,s18,s20,s23,s33,s34,s44,s52,s53,s56,s60,s67,s134,s354,s383]
             ·linarith only [hc,s0,s2,s6,s9,s18,s20,s23,s32,s35,s44,s52,s53,s55,s60,s67,s134,s354,s383]
           ·linarith only [hc,s2,s4,s5,s9,s10,s20,s21,s44,s53,s55,s60,s67]
      ·rcases s67 with s67 | s67 | s67
       ·linarith only [hc,s0,s2,s3,s5,s9,s11,s13,s18,s20,s24,s27,s40,s60,s67,s84,s140]
       ·linarith only [hc,s0,s2,s3,s5,s9,s11,s13,s18,s20,s24,s31,s44,s60,s67,s140]
       ·rcases s1320 with s1320 | s1320
        ·rcases s599 with s599 | s599
         ·linarith only [hc,s2,s3,s5,s9,s11,s18,s20,s23,s24,s27,s32,s34,s44,s52,s60,s67,s599,s1320]
         ·rcases s96 with s96 | s96
          ·rcases s136 with s136 | s136
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [s61,s599]
            ·linarith only [s20,s61,s140,s599]
            ·rcases s859 with s859 | s859
             ·linarith only [hc,s2,s3,s9,s11,s17,s18,s20,s24,s27,s35,s44,s60,s61,s84,s96,s136,s859]
             ·linarith only [s5,s6,s9,s12,s21,s34,s67,s96,s136,s859]
           ·rcases s200 with s200 | s200
            ·rcases s55 with s55 | s55
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s599]
              ·linarith only [s20,s61,s140,s599]
              ·rcases s56 with s56 | s56 | s56
               ·rcases s88 with s88 | s88
                ·rcases s730 with s730 | s730
                 ·linarith only [s1,s3,s5,s9,s13,s24,s34,s43,s44,s55,s56,s60,s61,s84,s88,s96,s140,s200,s730]
                 ·linarith only [hc,s0,s2,s3,s5,s9,s10,s18,s20,s24,s32,s34,s44,s60,s61,s84,s140,s730,s1320]
                ·linarith only [hc,s2,s3,s5,s9,s21,s24,s32,s34,s44,s55,s56,s60,s61,s67,s88,s96,s140,s1320]
               ·linarith only [hc,s2,s3,s4,s5,s13,s18,s20,s23,s24,s32,s34,s43,s44,s52,s55,s56,s60,s67,s1320]
               ·rcases s57 with s57 | s57 | s57
                ·linarith only [hc,s3,s5,s9,s11,s18,s21,s23,s24,s34,s44,s52,s55,s56,s57,s61,s67,s96,s200]
                ·linarith only [hc,s2,s3,s5,s9,s18,s23,s24,s34,s44,s52,s55,s56,s57,s61,s67,s96,s140,s200]
                ·linarith only [hc,s2,s3,s4,s5,s9,s23,s24,s34,s44,s52,s56,s57,s60,s61,s96,s136,s140,s200]
             ·rcases s56 with s56 | s56 | s56
              ·rcases s88 with s88 | s88
               ·rcases s730 with s730 | s730
                ·linarith only [hc,s1,s3,s5,s9,s13,s24,s34,s43,s44,s55,s56,s60,s84,s88,s96,s140,s200,s730]
                ·linarith only [hc,s0,s2,s3,s5,s9,s10,s18,s20,s32,s34,s44,s55,s60,s84,s140,s730,s1320]
               ·linarith only [hc,s2,s3,s5,s9,s13,s21,s24,s34,s40,s44,s55,s56,s60,s67,s88,s96,s140,s200]
              ·linarith only [hc,s2,s3,s4,s5,s13,s18,s20,s23,s24,s32,s34,s43,s44,s52,s55,s56,s67,s140,s1320]
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s2,s3,s4,s5,s9,s18,s23,s32,s34,s44,s52,s53,s55,s56,s60,s67,s200,s1320]
               ·linarith only [hc,s2,s3,s4,s5,s9,s18,s23,s34,s44,s52,s53,s55,s56,s67,s96,s140,s200]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s599]
             ·linarith only [s20,s61,s140,s599]
             ·linarith only [hc,s2,s3,s5,s6,s9,s18,s20,s23,s24,s34,s44,s52,s61,s96,s136,s140,s200,s599]
          ·rcases s950 with s950 | s950
           ·linarith only [hc,s2,s6,s11,s13,s20,s24,s27,s28,s31,s35,s44,s84,s96,s140,s950]
           ·rcases s97 with s97 | s97
            ·rcases s136 with s136 | s136
             ·linarith only [s9,s136,s950]
             ·rcases s555 with s555 | s555
              ·rcases s55 with s55 | s55
               ·linarith only [hc,s3,s9,s11,s13,s20,s23,s24,s32,s35,s41,s42,s44,s52,s55,s60,s67,s96,s97,s555,s1320]
               ·linarith only [hc,s2,s3,s5,s9,s13,s20,s23,s24,s32,s34,s40,s43,s44,s52,s55,s67,s96,s140,s555,s1320]
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s2,s3,s9,s11,s18,s20,s23,s32,s35,s44,s52,s53,s96,s97,s136,s140,s1320]
               ·linarith only [hc,s0,s2,s9,s13,s18,s24,s32,s35,s40,s44,s53,s84,s96,s97,s136,s140,s555,s1320]
            ·rcases s136 with s136 | s136
             ·linarith only [s9,s136,s950]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s2,s3,s6,s9,s18,s20,s23,s32,s34,s44,s52,s53,s60,s97,s136,s140,s1320]
              ·rcases s55 with s55 | s55
               ·linarith only [hc,s2,s3,s6,s9,s18,s20,s23,s32,s34,s44,s52,s53,s55,s60,s97,s136,s140,s1320]
               ·linarith only [hc,s2,s3,s6,s9,s18,s20,s23,s32,s34,s44,s52,s53,s55,s67,s97,s136,s140,s1320]
        ·rcases s299 with s299 | s299
         ·linarith only [hc,s0,s2,s3,s6,s9,s11,s18,s23,s33,s35,s44,s52,s67,s299,s1320]
         ·rcases s1359 with s1359 | s1359
          ·rcases s339 with s339 | s339
           ·rcases s54 with s54 | s54
            ·rcases s447 with s447 | s447
             ·rcases s62 with s62 | s62 | s62
              ·linarith only [hc,s2,s5,s9,s11,s20,s21,s24,s33,s44,s62,s67,s339]
              ·linarith only [hc,s2,s4,s5,s9,s20,s21,s24,s33,s44,s52,s62,s67,s339,s447]
              ·linarith only [hc,s2,s4,s5,s9,s20,s21,s23,s24,s33,s44,s52,s62,s67,s339,s447]
             ·linarith only [hc,s0,s2,s3,s5,s9,s11,s13,s18,s20,s24,s33,s43,s44,s54,s84,s339,s447]
            ·linarith only [hc,s0,s2,s3,s5,s9,s10,s11,s18,s23,s33,s44,s52,s54,s67,s140,s339]
           ·rcases s85 with s85 | s85
            ·linarith only [hc,s0,s2,s6,s9,s10,s11,s13,s21,s24,s31,s35,s44,s85,s93,s140]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s2,s3,s9,s11,s18,s20,s23,s24,s35,s44,s52,s60,s61,s299,s339,s1320,s1359]
             ·linarith only [s3,s6,s11,s18,s19,s20,s23,s35,s52,s61,s67,s339,s1320,s1359]
             ·rcases s88 with s88 | s88
              ·rcases s668 with s668 | s668
               ·linarith only [hc,s2,s3,s5,s9,s10,s11,s18,s20,s24,s33,s34,s44,s60,s61,s84,s668,s1320,s1359]
               ·rcases s50 with s50 | s50
                ·linarith only [s6,s11,s21,s35,s50,s67,s339,s668,s1320,s1359]
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [s6,s11,s21,s35,s62,s67,s339,s668,s1320,s1359]
                 ·rcases s447 with s447 | s447
                  ·rcases s143 with s143 | s143
                   ·linarith only [hc,s0,s2,s4,s6,s9,s20,s23,s24,s32,s35,s44,s52,s62,s67,s143,s299,s447,s1320]
                   ·rcases s326 with s326 | s326
                    ·rcases s56 with s56 | s56 | s56
                     ·rcases s354 with s354 | s354
                      ·linarith only [s6,s20,s21,s35,s52,s56,s62,s67,s326,s354,s447,s668,s1359]
                      ·linarith only [hc,s0,s2,s9,s18,s20,s21,s24,s33,s35,s44,s52,s56,s62,s67,s354,s447,s1320]
                     ·linarith only [hc,s0,s2,s4,s11,s18,s20,s21,s24,s33,s35,s44,s52,s56,s62,s67,s447,s1320]
                     ·linarith only [hc,s2,s4,s9,s20,s21,s23,s24,s33,s35,s44,s52,s56,s61,s143,s326,s339,s447,s1320,s1359]
                    ·linarith only [hc,s2,s4,s6,s9,s11,s20,s23,s24,s33,s35,s44,s52,s62,s326,s339,s447,s668,s1320]
                  ·rcases s55 with s55 | s55
                   ·linarith only [hc,s2,s3,s6,s9,s11,s18,s20,s24,s32,s35,s44,s55,s61,s84,s339,s447,s1320,s1359]
                   ·rcases s270 with s270 | s270
                    ·rcases s568 with s568 | s568
                     ·linarith only [hc,s0,s1,s3,s6,s11,s13,s20,s24,s32,s34,s43,s44,s55,s61,s84,s270,s339,s447,s568]
                     ·rcases s97 with s97 | s97
                      ·linarith only [hc,s0,s2,s3,s9,s11,s18,s20,s24,s32,s35,s44,s55,s61,s84,s97,s339,s447,s1320]
                      ·linarith only [s6,s11,s18,s33,s35,s44,s50,s55,s61,s84,s88,s97,s568,s1320,s1359]
                    ·linarith only [hc,s0,s2,s3,s6,s9,s10,s11,s20,s24,s35,s44,s55,s61,s67,s140,s270,s447]
                 ·rcases s447 with s447 | s447
                  ·rcases s143 with s143 | s143
                   ·linarith only [hc,s0,s2,s4,s6,s11,s20,s23,s24,s32,s35,s44,s52,s62,s67,s143,s299,s447,s1320]
                   ·rcases s555 with s555 | s555
                    ·rcases s56 with s56 | s56 | s56
                     ·rcases s354 with s354 | s354
                      ·linarith only [hc,s2,s6,s20,s21,s23,s24,s33,s35,s44,s52,s56,s62,s67,s143,s354,s447,s668,s1359]
                      ·linarith only [hc,s0,s2,s9,s20,s21,s23,s24,s33,s35,s44,s52,s56,s62,s67,s354,s447,s1320]
                     ·linarith only [hc,s0,s2,s11,s13,s18,s20,s21,s23,s24,s33,s35,s43,s44,s52,s56,s67,s339,s447,s1320]
                     ·linarith only [s20,s56,s555]
                    ·linarith only [hc,s2,s4,s6,s9,s21,s23,s24,s33,s35,s44,s52,s61,s88,s339,s447,s555,s668,s1320,s1359]
                  ·rcases s55 with s55 | s55
                   ·linarith only [hc,s2,s3,s6,s9,s11,s18,s20,s24,s32,s35,s44,s55,s61,s84,s339,s447,s1320,s1359]
                   ·rcases s137 with s137 | s137
                    ·linarith only [hc,s0,s1,s3,s11,s13,s20,s24,s32,s35,s43,s44,s55,s62,s84,s137,s140,s339,s447,s1320]
                    ·linarith only [hc,s2,s3,s6,s9,s11,s18,s33,s35,s44,s50,s55,s61,s84,s88,s137,s447,s1320,s1359]
              ·linarith only [hc,s0,s2,s9,s11,s21,s24,s32,s35,s44,s61,s84,s85,s88,s299,s339,s1320]
          ·linarith only [hc,s0,s2,s9,s11,s20,s21,s24,s33,s35,s44,s67,s1320,s1359]
   ·rcases s357 with s357 | s357
    ·linarith only [hc,s2,s3,s4,s5,s9,s12,s13,s20,s21,s24,s31,s34,s43,s44,s84,s357]
    ·rcases s65 with s65 | s65
     ·linarith only [hc,s2,s5,s9,s11,s13,s17,s20,s21,s24,s25,s35,s42,s43,s44,s65,s84,s357]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s2,s9,s11,s13,s18,s20,s21,s24,s25,s27,s35,s40,s41,s61,s84,s357]
      ·linarith only [hc,s2,s6,s9,s11,s13,s18,s20,s21,s24,s25,s27,s35,s41,s61,s84,s357]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s9,s11,s13,s16,s18,s20,s21,s23,s24,s27,s35,s40,s43,s51,s84,s357]
       ·rcases s2139 with s2139 | s2139
        ·linarith only [hc,s2,s4,s5,s9,s11,s13,s20,s21,s23,s24,s27,s31,s35,s41,s51,s84,s357,s2139]
        ·rcases s55 with s55 | s55
         ·linarith only [hc,s2,s3,s5,s9,s11,s13,s18,s20,s21,s24,s25,s43,s44,s55,s61,s2139]
         ·rcases s58 with s58 | s58 | s58
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s0,s3,s5,s9,s10,s11,s18,s20,s21,s44,s53,s55,s58,s2139]
           ·rcases s873 with s873 | s873
            ·rcases s859 with s859 | s859
             ·linarith only [hc,s0,s6,s9,s11,s13,s18,s20,s24,s35,s43,s44,s53,s55,s58,s859,s873]
             ·rcases s728 with s728 | s728
              ·rcases s2185 with s2185 | s2185
               ·linarith only [hc,s3,s5,s9,s11,s13,s18,s20,s23,s24,s34,s43,s44,s51,s53,s55,s58,s859,s2139,s2185]
               ·rcases s354 with s354 | s354
                ·linarith only [hc,s4,s5,s9,s13,s18,s20,s24,s34,s42,s44,s55,s58,s65,s354,s728,s859,s2185]
                ·rcases s212 with s212 | s212
                 ·rcases s63 with s63 | s63
                  ·rcases s529 with s529 | s529
                   ·linarith only [hc,s5,s9,s18,s20,s21,s34,s44,s53,s55,s58,s84,s212,s357,s529,s728]
                   ·linarith only [hc,s0,s9,s13,s17,s20,s21,s24,s31,s35,s43,s44,s53,s55,s58,s63,s84,s529]
                  ·linarith only [hc,s0,s3,s5,s9,s18,s20,s21,s34,s44,s53,s55,s58,s63,s84,s212,s728]
                 ·linarith only [hc,s0,s9,s13,s18,s20,s21,s24,s31,s35,s43,s44,s53,s55,s58,s84,s212,s354]
              ·rcases s212 with s212 | s212
               ·linarith only [hc,s3,s5,s6,s12,s17,s18,s20,s23,s34,s44,s51,s53,s55,s58,s84,s212,s728]
               ·linarith only [hc,s6,s11,s12,s17,s18,s20,s21,s35,s44,s53,s55,s58,s84,s212,s728]
            ·linarith only [hc,s0,s3,s5,s9,s11,s13,s18,s20,s21,s24,s43,s44,s53,s55,s58,s873,s2139]
          ·linarith only [s3,s11,s58,s2139]
          ·linarith only [hc,s2,s3,s5,s9,s20,s23,s24,s27,s44,s51,s55,s58,s61,s65,s84]
       ·linarith only [hc,s2,s6,s9,s13,s18,s19,s20,s23,s24,s25,s27,s31,s35,s41,s51,s84,s357]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
