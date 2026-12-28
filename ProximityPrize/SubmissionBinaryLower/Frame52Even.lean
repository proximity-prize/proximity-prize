import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
section
section UnitFrame53Part3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem uBge {k l s a d o Z i b e:ℤ}
  (m:0 ≤ i)
  (f:0≤b)
  (n:0 ≤ -i+e)
  (p:0≤1-e)
  (q:0≤1+2*d-o)
  (r:0 ≤ -a-2*d+3*o+i)
  (t:0≤1-Z)
  (g:0≤a-Z)
  (h:0 ≤ -l+2*s-o)
  (u:0 ≤ -d+o-Z+i)
  (j:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0 ≤ -1-d∨0≤d)
  (v:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases c with c|c
 ·linarith only[hc,f,n,p,q,r,g,h,j,c]
 ·linarith only[hc,m,f,t,g,h,u,j,c]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame53Part3

section UnitFrame52Fourth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem uCGk {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s6:H≥0)
  (s9:y≥0)
  (s10:y≤1)
  (s13:a≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s27:4*pole₀≤π₀+1-y)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s31:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H≥0)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s33:9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s36:v=R+T-4∨v=R+T)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s60:k+2*i≥4∨k+2*i=2∨k+2*i=0)
  (s85:pole₀≤0∨pole₀≥1)
  (s111:d≤2∨d≥3)
  (s121:zd≤0∨zd≥1)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s192:o-l+2*zd-2*a-4*R ≤ -8∨o-l+2*zd-2*a-4*R≥0)
  (s198:v-2*T ≤ -8∨v-2*T≥0)
  (s199:v-2*T≤0∨v-2*T≥8) :
  0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H:=by
 by_contra! hneg
 have hc:10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H ≤ -1:=by clear * - hneg; omega
 rcases s199 with s199 | s199;rcases s36 with s36 | s36;rcases s198 with s198 | s198;rcases s60 with s60 | s60 | s60;rcases s47 with s47 | s47 | s47;rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s47 with s47 | s47 | s47;rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s47 with s47 | s47 | s47;rcases s37 with s37 | s37;rcases s85 with s85 | s85;linarith only[hc,s0,s4,s6,s10,s20,s23,s24,s29,s31,s32,s35,s36,s37,s47,s60,s85,s198];linarith only[hc,s0,s4,s10,s20,s23,s24,s27,s29,s31,s33,s36,s37,s47,s60,s85,s198]
 linarith only[hc,s0,s4,s6,s10,s20,s23,s24,s25,s29,s31,s33,s35,s36,s37,s47,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s37 with s37 | s37;linarith only[hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47,s60,s198];linarith only[hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47,s60,s198];rcases s38 with s38 | s38 | s38;rcases s47 with s47 | s47 | s47;linarith only[hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47,s198];linarith only[hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47,s198];linarith only[hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47,s198];linarith only[hc,s0,s6,s10,s13,s15,s17,s20,s23,s24,s25,s26,s32,s35,s36,s38,s198];rcases s37 with s37 | s37;linarith only[hc,s0,s6,s10,s13,s15,s20,s23,s24,s26,s28,s31,s32,s35,s37,s198];rcases s60 with s60 | s60 | s60;rcases s192 with s192 | s192;rcases s47 with s47 | s47 | s47;linarith only[hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47,s60,s192,s199];linarith only[hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47,s60,s192,s199];linarith only[hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s28,s32,s35,s36,s37,s38,s47,s198];rcases s47 with s47 | s47 | s47;rcases s44 with s44 | s44;linarith only[hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47,s192,s198]
 rcases s181 with s181 | s181;rcases s111 with s111 | s111;rcases s121 with s121 | s121;linarith only[hc,s0,s4,s6,s16,s23,s28,s33,s36,s37,s44,s47,s60,s111,s121,s181,s192];linarith only[hc,s0,s4,s6,s16,s23,s26,s28,s32,s33,s36,s37,s44,s47,s121,s181,s192,s198];linarith only[hc,s0,s4,s9,s23,s24,s26,s27,s31,s36,s37,s38,s44,s47,s60,s111,s181,s199];linarith only[hc,s0,s4,s6,s10,s16,s23,s24,s25,s26,s28,s36,s37,s38,s44,s47,s60,s181];rcases s44 with s44 | s44;linarith only[hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47,s192,s198];rcases s121 with s121 | s121;rcases s181 with s181 | s181;linarith only[hc,s0,s4,s6,s9,s15,s20,s23,s28,s36,s37,s38,s44,s47,s60,s121,s181,s192,s199];linarith only[hc,s0,s4,s6,s10,s15,s20,s23,s24,s25,s28,s35,s36,s37,s38,s44,s47,s60,s181];linarith only[hc,s0,s4,s6,s10,s15,s16,s20,s23,s28,s35,s36,s37,s38,s44,s47,s121,s192,s198];linarith only[hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s27,s32,s35,s36,s37,s38,s47,s198];rcases s47 with s47 | s47 | s47;rcases s192 with s192 | s192;linarith only[hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47,s60,s192,s198];linarith only[hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47,s60,s192,s198];rcases s192 with s192 | s192;linarith only[hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47,s60,s192,s198];linarith only[hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47,s60,s192,s198]
 linarith only[hc,s0,s4,s6,s10,s15,s19,s20,s23,s24,s26,s27,s35,s36,s37,s38,s47,s60,s198];linarith only[hc,s16,s23,s24,s26,s32,s60,s198];rcases s47 with s47 | s47 | s47;rcases s60 with s60 | s60 | s60;linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];rcases s60 with s60 | s60 | s60;linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];rcases s60 with s60 | s60 | s60;linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];linarith only[hc,s15,s20,s23,s24,s25,s26,s32,s36,s47,s60];rcases s36 with s36 | s36;linarith only[hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199];linarith only[hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Fourth

section UnitFrame52Eighth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem uCGl {o g a y m k l R T d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s7:H+i≤1)
  (s9:y≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s34:10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s41:m=0∨k≥m-2*i+b)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s51:k = -2*i∨k≥2-2*i)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s64:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s127:l-y≤0∨l-y≥2)
  (s134:a-(a%2)≤2∨a-(a%2)≥4)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s199:R-T≤0∨R-T≥8) :
  0≤7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R:=by
 by_contra! hneg
 have hc:7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R ≤ -1:=by clear * - hneg; omega
 rcases s47 with s47 | s47 | s47;rcases s41 with s41 | s41;rcases s51 with s51 | s51;rcases s134 with s134 | s134;linarith only[hc,s0,s7,s9,s17,s21,s23,s25,s34,s41,s47,s51,s134];linarith only[hc,s0,s7,s9,s15,s21,s23,s25,s34,s41,s47,s51,s134];linarith only[hc,s0,s7,s9,s15,s17,s21,s23,s25,s34,s41,s47,s51];rcases s134 with s134 | s134;linarith only[hc,s0,s7,s9,s17,s21,s23,s25,s34,s41,s47,s134];linarith only[hc,s0,s7,s9,s15,s21,s23,s25,s34,s41,s47,s134];rcases s41 with s41 | s41;rcases s51 with s51 | s51;linarith only[hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47,s51];linarith only[hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47,s51];linarith only[hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47];rcases s51 with s51 | s51;rcases s62 with s62 | s62 | s62;rcases s38 with s38 | s38 | s38;rcases s59 with s59 | s59 | s59;linarith only[hc,s4,s47,s59];rcases s41 with s41 | s41;linarith only[hc,s16,s21,s23,s25,s38,s41,s47,s51,s59,s62];linarith only[hc,s16,s21,s23,s25,s38,s41,s47,s51,s59,s62];rcases s41 with s41 | s41;linarith only[hc,s16,s21,s23,s25,s38,s41,s47,s51,s59,s62];linarith only[hc,s16,s21,s23,s25,s38,s41,s47,s51,s59,s62];rcases s41 with s41 | s41;rcases s37 with s37 | s37;rcases s127 with s127 | s127;linarith only[hc,s0,s4,s7,s15,s21,s23,s25,s29,s35,s37,s38,s41,s47,s51,s127];linarith only[hc,s0,s7,s9,s21,s23,s32,s38,s47,s51,s62,s127]
 rcases s127 with s127 | s127;linarith only[hc,s0,s4,s7,s15,s21,s23,s25,s29,s35,s37,s38,s41,s47,s51,s127];linarith only[hc,s0,s7,s9,s21,s23,s32,s38,s47,s51,s62,s127];rcases s127 with s127 | s127;linarith only[hc,s0,s7,s15,s23,s25,s32,s35,s38,s41,s47,s51,s127];linarith only[hc,s0,s7,s9,s21,s23,s32,s38,s47,s51,s62,s127];rcases s59 with s59 | s59 | s59;linarith only[hc,s4,s47,s59];rcases s181 with s181 | s181;rcases s43 with s43 | s43;linarith only[hc,s16,s21,s23,s43,s47,s51,s59,s62,s181];rcases s199 with s199 | s199;rcases s127 with s127 | s127;linarith only[hc,s15,s38,s43,s47,s51,s59,s127,s181,s199];linarith only[hc,s0,s7,s9,s21,s23,s26,s34,s38,s47,s51,s59,s62,s127,s199];linarith only[hc,s16,s21,s23,s26,s38,s47,s51,s59,s62,s199];rcases s41 with s41 | s41;linarith only[hc,s15,s16,s23,s25,s26,s38,s41,s47,s59,s181];linarith only[hc,s15,s16,s23,s25,s26,s38,s41,s47,s51,s59,s181];rcases s41 with s41 | s41;linarith only[hc,s16,s21,s23,s25,s26,s38,s41,s47,s51,s59,s62];linarith only[hc,s16,s21,s23,s25,s26,s38,s41,s47,s51,s59,s62];linarith only[hc,s47,s51,s62];linarith only[hc,s47,s51,s62];rcases s38 with s38 | s38 | s38;rcases s41 with s41 | s41;linarith only[hc,s0,s7,s16,s21,s23,s25,s34,s38,s41,s47,s51];linarith only[hc,s0,s7,s16,s21,s23,s25,s34,s38,s41,s47,s51];rcases s37 with s37 | s37;rcases s41 with s41 | s41;linarith only[hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47,s51]
 linarith only[hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47,s51];rcases s41 with s41 | s41;linarith only[hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47,s51];linarith only[hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47,s51];rcases s37 with s37 | s37;rcases s59 with s59 | s59 | s59;linarith only[hc,s4,s47,s59];rcases s41 with s41 | s41;rcases s64 with s64 | s64;linarith only[hc,s15,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];linarith only[hc,s15,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];rcases s64 with s64 | s64;linarith only[hc,s15,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];linarith only[hc,s15,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];rcases s41 with s41 | s41;linarith only[hc,s15,s16,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59];linarith only[hc,s15,s16,s21,s23,s25,s28,s37,s38,s41,s47,s51,s59];rcases s64 with s64 | s64;rcases s199 with s199 | s199;rcases s41 with s41 | s41;rcases s44 with s44 | s44;linarith only[hc,s0,s4,s7,s9,s15,s23,s29,s34,s37,s38,s41,s44,s47,s51,s64,s199];linarith only[hc,s4,s9,s15,s16,s23,s29,s37,s38,s41,s44,s47,s51,s64,s199];rcases s44 with s44 | s44;linarith only[hc,s0,s4,s7,s9,s15,s23,s29,s34,s37,s38,s41,s44,s47,s51,s64,s199];linarith only[hc,s4,s9,s15,s16,s23,s29,s37,s38,s41,s44,s47,s51,s64,s199];rcases s41 with s41 | s41;linarith only[hc,s0,s4,s7,s9,s15,s16,s23,s28,s34,s37,s38,s41,s47,s51,s64,s199]
 linarith only[hc,s0,s4,s7,s9,s15,s16,s23,s28,s34,s37,s38,s41,s47,s51,s64,s199];rcases s59 with s59 | s59 | s59;linarith only[hc,s4,s47,s59];rcases s41 with s41 | s41;linarith only[hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];rcases s44 with s44 | s44;linarith only[hc,s0,s4,s9,s15,s23,s25,s28,s37,s38,s41,s44,s47,s51,s59,s64];linarith only[hc,s4,s9,s15,s16,s23,s28,s37,s38,s41,s44,s47,s51,s59,s64];rcases s41 with s41 | s41;linarith only[hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s47,s51,s59,s64];rcases s44 with s44 | s44;linarith only[hc,s0,s4,s15,s16,s23,s25,s28,s37,s38,s41,s44,s47,s59,s64];linarith only[hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s44,s47,s59,s64]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Eighth

section UnitFrame52Even
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem uCGj {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s8:Ex≥H)
  (s13:a≥0)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s24:zd≥0)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v≥0)
  (s36:2*v≥R+T-2)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s46:y=0∨y=1)
  (s54:d = -1∨d=0∨d≥1)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s65:pole₀≤0∨4*pole₀≤π₀-4*zd∨4*pole₀ ≤ -y-4*T)
  (s69:e=0∨i=1∨a=0∨Ex≥1)
  (s73:m=0∨a≥m-e+i∨m≥a+e-i+2)
  (s74:b=0∨m=0∨k≥m-2*i+1)
  (s75:v ≤ -2∨v ≥ -1)
  (s76:R ≤ -1∨R≥0)
  (s77:a-(a%2)≤2∨a-(a%2)≥4)
  (s83:v-T ≤ -2∨v-T≥0)
  (s86:2*y-o-l+2*g-2*a ≤ -8∨2*y-o-l+2*g-2*a ≥ -4)
  (s91:v-T≤0∨v-T≥2)
  (s94:a-(a%2)≤6∨a-(a%2)≥8) :
  0≤6*k-pole₀+2*a+23*i-5*b+7*v+Ex:=by
 rcases s91 with s91 | s91
 ·rcases s43 with s43 | s43
  ·rcases s37 with s37 | s37
   ·rcases s61 with s61 | s61 | s61 | s61
    ·rcases s62 with s62 | s62 | s62
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s26 s28 s29 s36 s37 s43 s61 s62 s76 s77 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s62; omega
    ·clear * - s2 s4 s6 s8 s16 s18 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s16 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s61; omega
   ·rcases s62 with s62 | s62 | s62
    ·rcases s61 with s61 | s61 | s61 | s61
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s28 s29 s36 s37 s39 s43 s61 s62 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s26 s28 s29 s36 s37 s39 s43 s61 s62 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s19 s20 s26 s28 s36 s37 s39 s43 s61 s91; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s29 s36 s37 s39 s43 s62 s74 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s36 s37 s39 s43 s62; omega
  ·rcases s37 with s37 | s37
   ·rcases s77 with s77 | s77
    ·rcases s65 with s65 | s65 | s65
     ·rcases s76 with s76 | s76
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s61 s65 s76 s77 s83; omega
      ·clear * - s1 s2 s6 s8 s13 s16 s18 s20 s26 s28 s36 s37 s62 s65 s76 s83; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·clear * - s1 s2 s4 s6 s8 s13 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s76 s77 s83; omega
      ·clear * - s2 s4 s6 s8 s16 s18 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65; omega
     ·rcases s83 with s83 | s83
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s29 s36 s37 s46 s65 s83; omega
      ·rcases s61 with s61 | s61 | s61 | s61
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s61 s62; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s83; omega
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s61 s62; omega
        ·clear * - s61 s62; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
    ·rcases s75 with s75 | s75
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s65 s75 s83; omega
       ·clear * - s2 s4 s6 s8 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s75 s83 s94; omega
       ·clear * - s2 s4 s6 s8 s20 s26 s28 s29 s36 s37 s46 s61 s62 s65 s75 s83; omega
      ·clear * - s2 s4 s6 s8 s18 s20 s24 s26 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s2 s6 s8 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s20 s24 s37 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s26 s46 s61 s62 s65 s75 s77; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s2 s6 s8 s18 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s1 s2 s6 s8 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·clear * - s1 s2 s6 s8 s13 s20 s24 s26 s37 s46 s61 s65 s75; omega
   ·rcases s83 with s83 | s83
    ·rcases s65 with s65 | s65 | s65
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s24 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s46 s65 s76 s83; omega
    ·rcases s74 with s74 | s74 | s74
     ·rcases s73 with s73 | s73 | s73
      ·clear * - s1 s4 s6 s8 s13 s24 s26 s28 s37 s46 s65 s73 s74 s83; omega
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s6 s8 s13 s16 s20 s26 s28 s37 s62 s65 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s24 s26 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s24 s26 s28 s36 s37 s39 s62 s65 s69 s73 s74 s83 s91; omega
        ·clear * - s1 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s26 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s26 s28 s36 s37 s39 s46 s62 s65 s69 s73 s74 s83 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·rcases s59 with s59 | s59 | s59
          ·clear * - s1 s26 s28 s37 s46 s59 s65 s69 s73 s74 s83; omega
          ·clear * - s0 s1 s16 s20 s26 s28 s32 s36 s37 s39 s43 s59 s62 s65 s69 s73 s74 s83 s86; omega
          ·clear * - s1 s20 s28 s37 s59 s65 s69 s73 s74 s83; omega
         ·clear * - s13 s20 s26 s28 s37 s46 s62 s65 s69 s73 s74 s83; omega
         ·clear * - s0 s1 s20 s26 s28 s32 s36 s37 s39 s46 s59 s62 s65 s69 s73 s74 s83; omega
      ·rcases s39 with s39 | s39
       ·clear * - s1 s4 s6 s8 s13 s20 s24 s36 s37 s39 s46 s65 s73 s74 s91; omega
       ·rcases s61 with s61 | s61 | s61 | s61
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s61 s62; omega
         ·clear * - s0 s4 s6 s8 s13 s19 s20 s26 s32 s36 s39 s59 s62 s73 s74; omega
         ·rcases s54 with s54 | s54 | s54
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s46 s54 s62 s74 s91; omega
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s43 s44 s46 s54 s61 s62 s74 s77 s86 s91; omega
          ·clear * - s0 s1 s4 s6 s8 s20 s32 s36 s39 s44 s46 s54 s62 s73 s74 s91; omega
        ·clear * - s0 s4 s6 s8 s16 s19 s20 s32 s36 s39 s59 s61 s62 s73 s74 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s0 s4 s6 s8 s16 s19 s20 s21 s32 s36 s39 s54 s59 s61 s62 s73 s74 s91; omega
         ·clear * - s61 s62; omega
         ·clear * - s61 s62; omega
        ·clear * - s0 s1 s4 s6 s8 s19 s20 s32 s36 s39 s44 s46 s61 s73 s74 s91; omega
     ·rcases s62 with s62 | s62 | s62
      ·rcases s61 with s61 | s61 | s61 | s61
       ·clear * - s61 s62; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s19 s24 s28 s36 s37 s39 s46 s65 s74 s83; omega
 ·rcases s39 with s39 | s39
  ·clear * - s2 s4 s6 s8 s13 s18 s20 s24 s26 s28 s36 s37 s39 s46 s65 s91; omega
  ·clear * - s0 s2 s4 s6 s8 s13 s18 s19 s20 s26 s28 s32 s36 s37 s39 s44 s46 s91; omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Even
end

section
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem uCGi {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s7:H+i≤1)
  (s11:g≥0)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s31:2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v≥0)
  (s32:10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H≥0)
  (s33:3*k-l-3*pole₀+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v≥0)
  (s34:3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v≥0)
  (s36:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s37:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s43:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s44:(a%2)=0∨(a%2)=1)
  (s45:y=0∨y=1)
  (s52:(a%2)=1∨a=0∨a≥2)
  (s53:d = -1∨d=0∨d≥1)
  (s55:zd=0∨zd≥1)
  (s61:(a%2)=1∨k=0∨k≥4)
  (s63:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s70:k=m-2*i∨k≥m-2*i+1)
  (s73:b=0∨m=0∨k≥m-2*i+1)
  (s74:g-zd=v∨g-zd=v+2)
  (s78:R-T-3*v≤4∨R-T-3*v≥8)
  (s79:v ≤ -4∨v≥0)
  (s80:k+2*(a%2)-4*v≤12∨k+2*(a%2)-4*v≥16)
  (s82:pole₀-3*v≤12∨pole₀-3*v≥13) :
  0≤10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v:=by
 rcases s70 with s70 | s70
 ·rcases s73 with s73 | s73 | s73
  ·rcases s37 with s37 | s37 | s37
   ·rcases s44 with s44 | s44
    ·rcases s61 with s61 | s61 | s61
     ·clear * - s44 s61; omega
     ·clear * - s0 s1 s11 s21 s23 s31 s34 s37 s44 s45 s61 s73 s74 s79; omega
     ·clear * - s0 s1 s11 s21 s23 s31 s34 s37 s44 s45 s61 s73 s74; omega
    ·rcases s45 with s45 | s45
     ·clear * - s0 s1 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s73 s74 s79; omega
     ·clear * - s0 s1 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s73 s74 s79; omega
   ·rcases s53 with s53 | s53 | s53
    ·clear * - s0 s6 s7 s21 s23 s31 s44 s45 s53 s73; omega
    ·clear * - s1 s7 s11 s23 s25 s31 s32 s37 s53 s55 s70 s73 s74 s79; omega
    ·clear * - s1 s7 s11 s23 s25 s31 s32 s37 s53 s55 s70 s73 s74 s79; omega
   ·rcases s55 with s55 | s55
    ·rcases s63 with s63 | s63
     ·clear * - s0 s1 s7 s11 s23 s26 s31 s32 s34 s37 s44 s45 s55 s63 s70 s73; omega
     ·rcases s43 with s43 | s43
      ·rcases s44 with s44 | s44
       ·clear * - s0 s1 s23 s25 s26 s34 s37 s43 s44 s45 s55 s63 s70 s73 s74 s78; omega
       ·clear * - s0 s1 s23 s25 s26 s33 s34 s37 s43 s44 s45 s55 s63 s70 s73 s74 s78; omega
      ·clear * - s0 s1 s7 s23 s26 s31 s32 s34 s37 s43 s44 s55 s63 s70 s73; omega
    ·rcases s44 with s44 | s44
     ·rcases s74 with s74 | s74
      ·rcases s63 with s63 | s63
       ·clear * - s0 s1 s7 s11 s23 s31 s32 s44 s45 s53 s55 s63 s70 s73 s74; omega
       ·clear * - s0 s1 s7 s23 s25 s31 s32 s43 s44 s53 s55 s63 s70 s73 s74; omega
      ·rcases s82 with s82 | s82
       ·rcases s45 with s45 | s45
        ·clear * - s0 s1 s21 s23 s26 s33 s37 s44 s45 s55 s73 s74 s80 s82; omega
        ·rcases s53 with s53 | s53 | s53
         ·clear * - s0 s7 s21 s23 s31 s32 s33 s44 s45 s53 s73; omega
         ·clear * - s0 s1 s7 s23 s26 s31 s32 s33 s37 s44 s45 s52 s53 s55 s73 s74 s80 s82; omega
         ·clear * - s0 s1 s7 s23 s26 s31 s32 s33 s37 s44 s45 s53 s55 s73 s74 s80 s82; omega
       ·rcases s43 with s43 | s43
        ·clear * - s0 s1 s7 s11 s21 s23 s26 s31 s32 s37 s43 s44 s45 s52 s55 s63 s70 s73 s74 s82; omega
        ·clear * - s0 s1 s7 s11 s23 s31 s32 s43 s44 s45 s52 s63 s70 s73 s74 s82; omega
     ·rcases s53 with s53 | s53 | s53
      ·clear * - s0 s1 s7 s21 s23 s32 s33 s44 s45 s53 s73; omega
      ·clear * - s0 s1 s7 s21 s23 s32 s33 s44 s45 s53 s73; omega
      ·clear * - s0 s1 s7 s11 s21 s23 s25 s26 s32 s33 s37 s43 s44 s45 s53 s55 s63 s70 s73 s74; omega
  ·rcases s61 with s61 | s61 | s61
   ·clear * - s0 s2 s6 s7 s11 s21 s23 s31 s32 s45 s55 s61 s70 s73 s74 s79; omega
   ·rcases s79 with s79 | s79
    ·rcases s52 with s52 | s52 | s52
     ·clear * - s0 s2 s7 s11 s21 s23 s31 s32 s45 s52 s61 s70 s73 s74 s79; omega
     ·clear * - s2 s7 s11 s23 s31 s32 s44 s52 s61 s70 s73 s74 s79; omega
     ·clear * - s0 s2 s7 s11 s21 s23 s31 s32 s45 s52 s61 s70 s73 s74 s79; omega
    ·rcases s52 with s52 | s52 | s52
     ·clear * - s0 s2 s7 s21 s23 s31 s32 s45 s52 s55 s61 s70 s73 s79; omega
     ·clear * - s2 s7 s23 s31 s32 s44 s52 s55 s61 s70 s73 s79; omega
     ·clear * - s0 s2 s7 s21 s23 s31 s32 s45 s52 s55 s61 s70 s73 s79; omega
   ·clear * - s1 s61 s70 s73; omega
  ·clear * - s70 s73; omega
 ·rcases s37 with s37 | s37 | s37
  ·rcases s44 with s44 | s44
   ·rcases s52 with s52 | s52 | s52
    ·clear * - s44 s52; omega
    ·clear * - s1 s2 s11 s23 s31 s34 s37 s44 s52 s61 s74; omega
    ·clear * - s0 s1 s2 s11 s21 s23 s34 s37 s44 s45 s52 s61 s74; omega
   ·rcases s74 with s74 | s74
    ·clear * - s0 s2 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s53 s74; omega
    ·clear * - s0 s2 s6 s7 s11 s21 s23 s31 s32 s34 s37 s44 s45 s74 s79; omega
  ·rcases s53 with s53 | s53 | s53
   ·rcases s44 with s44 | s44
    ·clear * - s0 s2 s21 s23 s25 s31 s34 s37 s44 s45 s53 s55 s61 s70; omega
    ·clear * - s0 s2 s6 s7 s21 s23 s31 s44 s45 s53; omega
   ·clear * - s1 s2 s7 s11 s23 s25 s32 s34 s37 s53 s55 s70 s74 s79; omega
   ·clear * - s1 s2 s7 s11 s23 s25 s32 s34 s37 s53 s55 s70 s74 s79; omega
  ·rcases s36 with s36 | s36
   ·rcases s45 with s45 | s45
    ·clear * - s0 s2 s6 s7 s11 s21 s23 s28 s31 s32 s34 s36 s37 s44 s45 s70 s74 s79; omega
    ·rcases s61 with s61 | s61 | s61
     ·clear * - s0 s2 s6 s7 s11 s21 s23 s26 s28 s31 s34 s36 s37 s45 s61 s70 s74 s79; omega
     ·clear * - s0 s1 s2 s11 s21 s23 s28 s31 s34 s36 s37 s44 s45 s61 s70 s74 s79; omega
     ·clear * - s0 s1 s2 s11 s21 s23 s28 s31 s34 s36 s37 s44 s45 s61 s70 s74; omega
   ·rcases s44 with s44 | s44
    ·rcases s52 with s52 | s52 | s52
     ·clear * - s44 s52; omega
     ·clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s34 s36 s37 s43 s44 s45 s52 s63 s70 s74; omega
     ·clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s34 s36 s37 s43 s44 s45 s52 s63 s70 s74; omega
    ·clear * - s0 s1 s2 s4 s6 s7 s11 s23 s25 s28 s31 s32 s33 s34 s36 s37 s43 s44 s45 s63 s70 s74; omega
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
