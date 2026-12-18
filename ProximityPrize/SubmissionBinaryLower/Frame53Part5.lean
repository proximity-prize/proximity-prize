import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_5 {k l s a d o Z i b R H T v g e m C : ℤ}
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
  (s12 : 0 ≤ -a-2*d+3*o+i)
  (s13 : 0 ≤ Z)
  (s14 : 0 ≤ 1-Z)
  (s15 : 0 ≤ a-Z)
  (s16 : 0 ≤ m)
  (s18 : 0 ≤ k+2*i-m)
  (s21 : 0 ≤ k+3*i+T)
  (s22 : 0 ≤ 1+4*R-e+C)
  (s23 : 0 ≤ 1+4*T+C)
  (s24 : 0 ≤ -l+2*s-o)
  (s25 : 0 ≤ 2*a+2*i+4*R+m)
  (s26 : 0 ≤ k+2*i)
  (s30 : 0 ≤ -d+o-Z+i)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s40 : 0 ≤ 6*k+3*a-Z+20*i-2*b+4*v)
  (s41 : 0 ≤ 12*k-l-6*s+4*a-o-Z+40*i-3*b+4*v)
  (s42 : 0 ≤ 6*k+4*a+2*d-4*Z+22*i-2*b+4*v)
  (s43 : 0 ≤ 9*k-4*s+3*a+d-Z+30*i-2*b+4*v)
  (s44 : 0 ≤ 1-R-T+v)
  (s45 : 0 ≤ k+l-o+4*H-2*g ∨ 0 ≤ k-2*a-4*R+4*H)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s52 : 0 ≤ a+3*i+2*m-C ∨ 0 ≤ 4*i-e+4*m-C)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s60 : 0 ≤ a-i+e-m ∨ 0 ≤ -2-a+i-e+m)
  (s81 : 0 ≤ -2-v ∨ 0 ≤ v)
  (s85 : 0 ≤ -a+Z ∨ 0 ≤ -2+a-Z)
  (s87 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s102 : 0 ≤ -2+2*R-v ∨ 0 ≤ -2*R+v)
  (s108 : 0 ≤ -d+R ∨ 0 ≤ -1+d-R)
  (s124 : 0 ≤ 2-k ∨ 0 ≤ -4+k)
  (s155 : 0 ≤ -k ∨ 0 ≤ -2+k)
  (s167 : 0 ≤ -k+a-Z ∨ 0 ≤ -2+k-a+Z)
  (s170 : 0 ≤ -k-2*R ∨ 0 ≤ -2+k+2*R)
  (s172 : 0 ≤ -3-R-T ∨ 0 ≤ 1+R+T ∨ 0 ≤ -R-T+v)
  (s173 : 0 ≤ -i ∨ 0 ≤ -1+i)
  (s224 : 0 ≤ -k-2*i ∨ 0 ≤ -2+k+2*i)
  (s347 : 0 ≤ -7-R-T ∨ 0 ≤ 5+R+T ∨ 0 ≤ -R-T+v)
  (s451 : 0 ≤ -H ∨ 0 ≤ -1+H) :
  0 ≤ 6*k+2*a-Z+20*i-b+3*H+4*v := by
 by_contra! hneg
 have hc : 6*k+2*a-Z+20*i-b+3*H+4*v ≤ -1 := by clear * - hneg; omega
 rcases s81 with s81 | s81
 ·rcases s87 with s87 | s87
  ·linarith only [hc,s1,s3,s4,s5,s9,s12,s40,s87]
  ·rcases s108 with s108 | s108
   ·linarith only [hc,s0,s1,s5,s21,s40,s42,s44,s81,s87,s108]
   ·rcases s102 with s102 | s102
    ·rcases s124 with s124 | s124
     ·rcases s172 with s172 | s172 | s172
      ·rcases s60 with s60 | s60
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s2,s5,s6,s14,s21,s23,s44,s51,s102,s172]
        ·rcases s85 with s85 | s85
         ·rcases s173 with s173 | s173
          ·linarith only [s1,s14,s21,s40,s85,s102,s124,s172,s173]
          ·rcases s224 with s224 | s224
           ·linarith only [s3,s5,s6,s18,s21,s22,s51,s172,s224]
           ·linarith only [hc,s2,s4,s5,s14,s23,s25,s44,s51,s60,s85,s173,s224]
         ·rcases s173 with s173 | s173
          ·linarith only [hc,s2,s5,s13,s21,s44,s85,s102,s124,s173]
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [hc,s5,s14,s18,s21,s25,s44,s58,s85,s102,s173]
           ·linarith only [s3,s5,s6,s23,s44,s51,s58,s102,s172]
           ·linarith only [hc,s2,s3,s5,s14,s23,s25,s44,s51,s58,s85,s102,s173]
        ·linarith only [hc,s2,s5,s12,s14,s18,s21,s23,s40,s44,s51,s102,s172]
       ·rcases s173 with s173 | s173
        ·linarith only [hc,s1,s3,s5,s18,s40,s60,s124,s173]
        ·linarith only [hc,s3,s5,s14,s18,s21,s25,s40,s44,s60,s173]
      ·rcases s45 with s45 | s45
       ·linarith only [hc,s0,s1,s8,s10,s21,s24,s30,s40,s41,s44,s45,s102,s108,s172]
       ·linarith only [hc,s0,s1,s5,s15,s40,s44,s45,s102,s172]
      ·linarith only [hc,s5,s14,s18,s21,s25,s40,s102,s124,s172]
     ·rcases s167 with s167 | s167
      ·linarith only [hc,s2,s5,s14,s18,s21,s25,s44,s102,s124,s167]
      ·rcases s170 with s170 | s170
       ·rcases s347 with s347 | s347 | s347
        ·linarith only [hc,s0,s2,s5,s14,s18,s21,s25,s44,s167,s347]
        ·linarith only [hc,s0,s2,s5,s14,s18,s25,s44,s124,s170,s347]
        ·linarith only [hc,s0,s2,s5,s14,s18,s21,s25,s124,s347]
       ·linarith only [hc,s0,s5,s15,s21,s40,s44,s170]
    ·rcases s155 with s155 | s155
     ·rcases s52 with s52 | s52
      ·rcases s173 with s173 | s173
       ·rcases s172 with s172 | s172 | s172
        ·linarith only [hc,s2,s3,s5,s14,s18,s21,s22,s44,s52,s155,s172,s173]
        ·rcases s45 with s45 | s45
         ·rcases s451 with s451 | s451
          ·linarith only [s1,s10,s12,s13,s24,s31,s43,s45,s81,s87,s155,s173,s451]
          ·linarith only [hc,s0,s1,s14,s26,s40,s44,s172,s451]
         ·rcases s451 with s451 | s451
          ·linarith only [s1,s3,s13,s18,s22,s40,s45,s52,s81,s155,s173,s451]
          ·linarith only [hc,s0,s1,s14,s26,s40,s44,s172,s451]
        ·linarith only [hc,s2,s3,s5,s14,s18,s21,s22,s52,s81,s155,s172,s173]
       ·linarith only [hc,s2,s3,s5,s14,s16,s18,s22,s52,s102,s173]
      ·linarith only [hc,s2,s3,s5,s14,s18,s22,s25,s52,s81,s102,s155]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s0,s2,s3,s5,s14,s22,s51,s102,s155]
      ·linarith only [hc,s0,s2,s3,s5,s14,s18,s22,s25,s51,s102,s155]
      ·linarith only [hc,s0,s2,s3,s5,s12,s14,s18,s22,s51,s102,s155]
 ·linarith only [hc,s0,s5,s15,s16,s18,s40,s81]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
