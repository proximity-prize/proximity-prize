import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_16 {k l s a d o Z i b t R H T v g e m C V : ℤ}
  (s0 : 0 ≤ i)
  (s2 : 0 ≤ i-b)
  (s3 : 0 ≤ -i+e)
  (s4 : 0 ≤ 1-e)
  (s5 : 0 ≤ H)
  (s6 : 0 ≤ 1-i-H)
  (s8 : 0 ≤ -2*d+o)
  (s9 : 0 ≤ 1+2*d-o)
  (s10 : 0 ≤ g)
  (s12 : 0 ≤ -a-2*d+3*o+i)
  (s13 : 0 ≤ Z)
  (s17 : 0 ≤ 2*o+4*g-m)
  (s18 : 0 ≤ k+2*i-m)
  (s20 : 0 ≤ t)
  (s21 : 0 ≤ k+3*i+T)
  (s22 : 0 ≤ 1+4*R-e+C)
  (s23 : 0 ≤ 1+4*T+C)
  (s24 : 0 ≤ -l+2*s-o)
  (s25 : 0 ≤ 2*a+2*i+4*R+m)
  (s26 : 0 ≤ k+2*i)
  (s27 : 0 ≤ 1+2*d+i)
  (s29 : 0 ≤ a+i+2*R+m)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s40 : 0 ≤ k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (s41 : 0 ≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (s42 : 0 ≤ 1+t+v-g)
  (s43 : 0 ≤ 2-R-T+2*V)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s53 : 0 ≤ -l+2*i ∨ 0 ≤ -l-o+2*i-2*g+2*m)
  (s55 : 0 ≤ 2*o+4*g-3*m ∨ 0 ≤ a-o+i+2*R-2*g+m ∧ 0 ≤ -a+o-i-2*R+2*g-m)
  (s56 : 0 ≤ -e ∨ 0 ≤ -g ∧ 0 ≤ 2*d-o ∨ 0 ≤ -1+g ∧ 0 ≤ -1-2*d+o)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s61 : 0 ≤ -s ∨ 0 ≤ -s-t-R ∨ 0 ≤ -s-T-g)
  (s63 : 0 ≤ 2*a+2*d-2*o+2*R+2*g ∨ 0 ≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s83 : 0 ≤ -2+T-V ∨ 0 ≤ -T+V)
  (s87 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s91 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s92 : 0 ≤ -1-o ∨ 0 ≤ o)
  (s104 : 0 ≤ -v ∨ 0 ≤ -2+v)
  (s106 : 0 ≤ -o ∨ 0 ≤ -1+o)
  (s124 : 0 ≤ -1-i-R ∨ 0 ≤ i+R)
  (s156 : 0 ≤ d-o ∨ 0 ≤ -1-d+o)
  (s173 : 0 ≤ -1+t-g ∨ 0 ≤ -1-t+g ∨ 0 ≤ t+v-g)
  (s329 : 0 ≤ 2-R+T ∨ 0 ≤ -6+R-T ∨ 0 ≤ -R-T+2*V)
  (s344 : 0 ≤ 1-s ∨ 0 ≤ -2+s) :
  0 ≤ 5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V := by
 by_contra! hneg
 have hc : 5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V ≤ -1 := by clear * - hneg; omega
 rcases s87 with s87 | s87
 ·rcases s91 with s91 | s91
  ·linarith only [s27,s87,s91]
  ·rcases s83 with s83 | s83
   ·rcases s173 with s173 | s173 | s173
    ·linarith only [hc,s2,s9,s10,s12,s13,s18,s21,s24,s25,s26,s31,s42,s43,s83,s87,s173]
    ·linarith only [hc,s2,s9,s12,s13,s18,s20,s21,s24,s25,s26,s31,s42,s43,s83,s87,s173]
    ·linarith only [hc,s2,s9,s10,s12,s13,s18,s20,s21,s24,s25,s26,s31,s43,s83,s87,s173]
   ·rcases s53 with s53 | s53
    ·linarith only [hc,s2,s21,s24,s26,s41,s53,s83]
    ·rcases s106 with s106 | s106
     ·linarith only [hc,s2,s12,s13,s18,s21,s24,s25,s31,s41,s43,s83,s87,s91,s106]
     ·rcases s156 with s156 | s156
      ·linarith only [s8,s106,s156]
      ·rcases s55 with s55 | s55
       ·linarith only [hc,s2,s10,s18,s21,s24,s41,s53,s55,s83,s91,s156]
       ·rcases s63 with s63 | s63
        ·rcases s173 with s173 | s173 | s173
         ·linarith only [hc,s2,s17,s18,s21,s42,s53,s55,s63,s83,s173]
         ·rcases s104 with s104 | s104
          ·rcases s329 with s329 | s329 | s329
           ·linarith only [hc,s2,s9,s12,s18,s20,s24,s41,s43,s53,s55,s173,s329]
           ·linarith only [hc,s2,s17,s18,s21,s42,s43,s53,s55,s63,s104,s329]
           ·linarith only [hc,s2,s9,s12,s18,s20,s21,s24,s41,s42,s53,s55,s63,s173,s329]
          ·linarith only [hc,s2,s9,s17,s18,s20,s21,s24,s41,s43,s53,s63,s104]
         ·linarith only [hc,s2,s17,s18,s20,s21,s43,s53,s55,s63,s83,s91,s173]
        ·linarith only [hc,s0,s2,s3,s13,s18,s21,s24,s40,s41,s43,s53,s55,s63,s83,s106,s156]
 ·rcases s92 with s92 | s92
  ·linarith only [hc,s2,s5,s6,s9,s12,s13,s18,s21,s24,s29,s31,s41,s43,s92]
  ·rcases s91 with s91 | s91
   ·linarith only [s9,s91,s92]
   ·rcases s56 with s56 | s56 | s56
    ·linarith only [s3,s56,s87]
    ·rcases s61 with s61 | s61 | s61
     ·linarith only [hc,s2,s10,s18,s20,s21,s24,s26,s29,s41,s42,s43,s56,s61,s87,s92]
     ·rcases s83 with s83 | s83
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s10,s12,s20,s22,s24,s26,s41,s42,s43,s51,s56,s61,s83,s87]
       ·linarith only [hc,s2,s3,s10,s12,s18,s20,s22,s24,s25,s41,s42,s43,s51,s56,s61,s83,s87]
       ·linarith only [hc,s2,s3,s10,s12,s18,s20,s22,s24,s26,s41,s42,s43,s51,s56,s61,s83,s87]
      ·linarith only [hc,s2,s3,s4,s10,s12,s13,s18,s20,s21,s24,s25,s31,s41,s42,s56,s61,s83]
     ·rcases s83 with s83 | s83
      ·linarith only [hc,s2,s10,s12,s18,s20,s21,s24,s25,s26,s42,s43,s56,s61,s83]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s4,s10,s12,s13,s21,s23,s24,s31,s41,s51,s56,s61,s83]
       ·rcases s58 with s58 | s58 | s58
        ·linarith only [hc,s3,s10,s13,s17,s18,s20,s23,s24,s25,s31,s42,s43,s51,s56,s58,s61,s87]
        ·linarith only [hc,s2,s3,s10,s12,s13,s18,s23,s24,s31,s41,s51,s58,s61,s83,s87]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s2,s3,s10,s17,s20,s23,s24,s41,s42,s43,s51,s56,s58,s61,s63,s87]
         ·linarith only [hc,s2,s3,s12,s17,s23,s24,s41,s43,s51,s58,s61,s63,s83,s87]
       ·linarith only [hc,s2,s10,s12,s18,s21,s23,s24,s41,s51,s56,s61,s83]
    ·rcases s124 with s124 | s124
     ·rcases s344 with s344 | s344
      ·linarith only [hc,s2,s18,s20,s21,s24,s25,s26,s42,s43,s56,s87,s91,s124,s344]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s9,s12,s13,s20,s21,s22,s24,s31,s42,s43,s51,s56,s87,s124]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [s61,s344]
        ·linarith only [hc,s2,s3,s12,s18,s20,s21,s22,s24,s25,s42,s43,s51,s56,s61,s87,s91]
        ·rcases s58 with s58 | s58 | s58
         ·linarith only [hc,s3,s9,s13,s17,s18,s20,s23,s24,s25,s31,s42,s43,s51,s56,s58,s61,s87]
         ·linarith only [s3,s4,s23,s51,s56,s58,s61,s344]
         ·linarith only [hc,s2,s3,s9,s13,s17,s20,s23,s24,s25,s31,s42,s43,s51,s56,s58,s61,s87]
       ·rcases s53 with s53 | s53
        ·linarith only [hc,s2,s3,s9,s18,s20,s21,s22,s26,s42,s43,s51,s53,s56,s87,s124]
        ·linarith only [hc,s2,s3,s4,s9,s12,s13,s18,s23,s24,s25,s40,s41,s43,s51,s53,s56]
     ·linarith only [hc,s2,s3,s4,s13,s20,s21,s24,s26,s31,s41,s42,s43,s56,s91,s124]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
