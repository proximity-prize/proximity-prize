import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_6 {k l s a d o Z i b t R T v g e m C : ℤ}
  (s0 : 0 ≤ i)
  (s1 : 0 ≤ b)
  (s2 : 0 ≤ i-b)
  (s3 : 0 ≤ -i+e)
  (s4 : 0 ≤ 1-e)
  (s8 : 0 ≤ -2*d+o)
  (s9 : 0 ≤ 1+2*d-o)
  (s10 : 0 ≤ g)
  (s11 : 0 ≤ a)
  (s12 : 0 ≤ -a-2*d+3*o+i)
  (s13 : 0 ≤ Z)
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
  (s26 : 0 ≤ k+2*i)
  (s27 : 0 ≤ 1+2*d+i)
  (s31 : 0 ≤ 15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s40 : 0 ≤ k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (s41 : 0 ≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (s42 : 0 ≤ 1+t+v-g)
  (s50 : 0 ≤ -s ∨ 0 ≤ l-2*s+o)
  (s51 : 0 ≤ a+3*i-C ∨ 0 ≤ 4*i-e+4*m-C ∨ 0 ≤ 2*a+2*d-3*o+2*i+2*m-C)
  (s53 : 0 ≤ -l+2*i ∨ 0 ≤ -l-o+2*i-2*g+2*m)
  (s55 : 0 ≤ 2*o+4*g-3*m ∨ 0 ≤ a-o+i+2*R-2*g+m ∧ 0 ≤ -a+o-i-2*R+2*g-m)
  (s56 : 0 ≤ -e ∨ 0 ≤ -g ∧ 0 ≤ 2*d-o ∨ 0 ≤ -1+g ∧ 0 ≤ -1-2*d+o)
  (s58 : 0 ≤ -b ∨ 0 ≤ -m ∨ 0 ≤ -1+k+2*i-m)
  (s61 : 0 ≤ -s ∨ 0 ≤ -s-t-R ∨ 0 ≤ -s-T-g)
  (s62 : 0 ≤ -s ∨ 0 ≤ -4*s-4*t+C ∨ 0 ≤ -4*s+2*d-o-4*T)
  (s63 : 0 ≤ 2*a+2*d-2*o+2*R+2*g ∨ 0 ≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s82 : 0 ≤ -2-v ∨ 0 ≤ v)
  (s85 : 0 ≤ -s ∨ 0 ≤ -1+s)
  (s87 : 0 ≤ -1-d ∨ 0 ≤ d)
  (s89 : 0 ≤ -t ∨ 0 ≤ -1+t)
  (s94 : 0 ≤ -R+T ∨ 0 ≤ -4+R-T)
  (s122 : 0 ≤ -1+t-g ∨ 0 ≤ -1-t+g ∨ 0 ≤ t+v-g)
  (s170 : 0 ≤ -a-2*d+Z ∨ 0 ≤ -2+a+2*d-Z) :
  0 ≤ 15*k-l-19*s+4*a+9*d+53*i-6*b+8*t+4*v := by
 by_contra! hneg
 have hc : 15*k-l-19*s+4*a+9*d+53*i-6*b+8*t+4*v ≤ -1 := by clear * - hneg; omega
 rcases s85 with s85 | s85
 ·linarith only [hc,s0,s2,s9,s13,s16,s18,s27,s31,s40,s41,s85]
 ·rcases s50 with s50 | s50
  ·linarith only [s50,s85]
  ·rcases s87 with s87 | s87
   ·linarith only [hc,s1,s3,s4,s9,s12,s13,s31,s41,s50,s85,s87]
   ·rcases s61 with s61 | s61 | s61
    ·linarith only [s61,s85]
    ·rcases s62 with s62 | s62 | s62
     ·linarith only [s62,s85]
     ·rcases s89 with s89 | s89
      ·rcases s82 with s82 | s82
       ·linarith only [s10,s42,s82,s89]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s2,s3,s9,s13,s16,s18,s20,s22,s24,s31,s51,s61,s62,s82,s87]
        ·linarith only [hc,s0,s2,s3,s13,s18,s20,s24,s25,s31,s51,s61,s62,s82,s85,s87]
        ·linarith only [hc,s2,s3,s12,s13,s16,s18,s20,s22,s24,s31,s51,s61,s62,s82,s87]
      ·linarith only [hc,s2,s3,s4,s9,s10,s13,s18,s24,s25,s26,s31,s42,s61,s87,s89]
     ·linarith only [hc,s2,s3,s4,s12,s13,s18,s20,s21,s25,s40,s41,s50,s61,s62,s87]
    ·rcases s62 with s62 | s62 | s62
     ·linarith only [s62,s85]
     ·rcases s51 with s51 | s51 | s51
      ·rcases s56 with s56 | s56 | s56
       ·linarith only [hc,s2,s3,s10,s12,s13,s20,s21,s24,s40,s51,s56,s61,s62,s85,s87]
       ·linarith only [hc,s2,s3,s4,s10,s13,s16,s18,s20,s21,s40,s41,s50,s51,s56,s61,s62]
       ·linarith only [hc,s2,s3,s4,s13,s16,s18,s21,s23,s24,s40,s51,s56,s61,s87]
      ·rcases s58 with s58 | s58 | s58
       ·rcases s94 with s94 | s94
        ·rcases s122 with s122 | s122 | s122
         ·linarith only [hc,s0,s3,s9,s10,s13,s17,s18,s24,s25,s40,s51,s58,s61,s62,s87,s94,s122]
         ·linarith only [hc,s0,s12,s13,s18,s20,s21,s24,s25,s40,s42,s58,s61,s87,s94,s122]
         ·linarith only [hc,s0,s10,s13,s18,s20,s21,s24,s25,s31,s58,s61,s85,s87,s94,s122]
        ·rcases s170 with s170 | s170
         ·linarith only [hc,s1,s3,s9,s15,s18,s20,s31,s40,s41,s50,s51,s62,s85,s170]
         ·rcases s55 with s55 | s55
          ·linarith only [hc,s3,s9,s10,s11,s13,s18,s20,s21,s24,s40,s51,s55,s58,s61,s62,s170]
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s0,s3,s9,s17,s20,s21,s23,s41,s42,s50,s51,s55,s58,s61,s63,s94]
           ·rcases s53 with s53 | s53
            ·linarith only [hc,s3,s9,s11,s13,s20,s21,s40,s42,s50,s51,s53,s55,s58,s61,s62,s63,s94]
            ·linarith only [hc,s3,s8,s11,s13,s21,s31,s40,s41,s50,s53,s55,s58,s61,s63,s94]
       ·linarith only [s3,s4,s20,s51,s58,s62,s85]
       ·rcases s55 with s55 | s55
        ·linarith only [hc,s0,s2,s3,s9,s11,s13,s20,s23,s24,s40,s51,s55,s58,s61,s62,s87]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s0,s2,s3,s9,s13,s17,s20,s23,s24,s40,s42,s51,s55,s58,s61,s62,s63]
         ·linarith only [hc,s0,s2,s3,s11,s12,s13,s20,s23,s24,s40,s51,s55,s58,s61,s62,s63,s87]
      ·linarith only [hc,s2,s10,s12,s18,s20,s21,s41,s42,s50,s51,s61,s62,s87]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s2,s3,s4,s13,s16,s18,s21,s23,s40,s41,s50,s51,s62]
      ·rcases s58 with s58 | s58 | s58
       ·rcases s55 with s55 | s55
        ·linarith only [hc,s3,s11,s13,s18,s21,s23,s40,s41,s50,s51,s55,s58,s61,s62]
        ·rcases s63 with s63 | s63
         ·rcases s122 with s122 | s122 | s122
          ·linarith only [hc,s0,s3,s10,s13,s17,s21,s23,s31,s41,s42,s50,s51,s55,s58,s62,s63,s122]
          ·linarith only [hc,s0,s3,s9,s17,s20,s21,s23,s41,s42,s50,s51,s55,s58,s61,s63,s122]
          ·linarith only [hc,s0,s3,s12,s13,s20,s23,s31,s41,s50,s51,s55,s58,s62,s63,s85,s87,s122]
         ·rcases s53 with s53 | s53
          ·linarith only [hc,s3,s11,s13,s20,s21,s23,s40,s41,s42,s50,s51,s53,s55,s58,s62,s63,s87]
          ·rcases s94 with s94 | s94
           ·linarith only [hc,s3,s10,s12,s13,s18,s21,s22,s24,s25,s40,s51,s53,s58,s62,s85,s94]
           ·linarith only [hc,s3,s8,s11,s13,s21,s31,s40,s41,s50,s53,s55,s58,s61,s63,s94]
       ·linarith only [hc,s2,s3,s11,s13,s18,s21,s23,s40,s41,s50,s51,s58,s62]
       ·rcases s53 with s53 | s53
        ·linarith only [hc,s2,s3,s4,s11,s13,s16,s23,s40,s50,s51,s53,s58,s62]
        ·rcases s55 with s55 | s55
         ·linarith only [hc,s2,s3,s4,s10,s11,s13,s23,s40,s50,s51,s53,s55,s58,s62,s87]
         ·rcases s63 with s63 | s63
          ·linarith only [hc,s2,s3,s9,s13,s17,s20,s23,s40,s42,s50,s51,s53,s55,s58,s61,s62,s63]
          ·linarith only [hc,s2,s3,s10,s11,s13,s17,s23,s40,s50,s51,s53,s55,s58,s61,s63,s87]
      ·linarith only [hc,s2,s3,s4,s12,s13,s18,s21,s23,s40,s41,s50,s51,s62]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
