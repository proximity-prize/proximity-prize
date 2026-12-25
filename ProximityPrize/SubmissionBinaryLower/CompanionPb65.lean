import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
private theorem cert65pb_0 {k l s a d o z i b yy R H T v g e m mc pi xr yr uu rA zp:ℤ}
  (a0:0≤ -2-(o+T-z)∨0≤ (o+T-z)-(0)) (a1:0≤ 0-(i)∨0≤ (i)-(1)) (a10:0≤ -xr∨0≤ -yr) (a11:0≤ 0-(l-o)∨0≤ (l-o)-(2)) (a12:0≤ 2-(k)∨0≤ (k)-(4)) (a13:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a14:0≤ a+e-i-m∨0≤ -zp) (a15:0≤ -1-(d)∨0≤ (d)-(0)) (a16:0≤ 0-(z)∨0≤ (z)-(1)) (a17:0≤ 0-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(2)) (a18:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a19:0≤ a+2*R+i-mc∨0≤ a+2*R+i-o-2*g+m) (a2:0≤ 0-(k)∨0≤ (k)-(2)) (a20:0≤ -4-(o-2*d-z+R-rA)∨0≤ (o-2*d-z+R-rA)-(-2)) (a21:0≤ -2-(l-o)∨0≤ (l-o)-(0)) (a22:0≤ k+4*H-o-2*g+l∨0≤ k+4*H-2*a-4*R) (a23:0≤ -1-(k+a+2*o-2*z+5*i-2*T+2*v)) (a24:0≤ i) (a25:0≤ e-i) (a26:0≤ 1-e) (a27:0≤ b) (a28:0≤ H) (a29:0≤ e-H) (a3:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a30:0≤ a-z) (a31:0≤ 1-z) (a32:0≤ m) (a33:0≤ zp) (a34:0≤ 1-zp) (a35:0≤ 2*o+4*g-m) (a36:0≤ k+2*i-m) (a37:0≤ 2*mc-m) (a38:0≤ 3*m+4*i-2*l) (a39:0≤ 1+2*d-o) (a4:0≤ -2-(o-2*d-z+R-rA)∨0≤ (o-2*d-z+R-rA)-(0)) (a40:0≤ g) (a41:0≤ s) (a42:0≤ k+3*i+T) (a43:0≤ 4*R+pi+1-e) (a44:0≤ 4*T+pi+1) (a45:0≤ yy) (a46:0≤ 2*a+4*R+2*i+m) (a47:0≤ -(k+4*H-2*a-4*R-2*xr)) (a48:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a49:0≤ o+2*g+T-a-2*R-uu) (a5:0≤ -2-(uu)∨0≤ (uu)-(0)) (a50:0≤ -(o+2*g+T-a-2*R-uu)) (a51:0≤ 2*s-o-l) (a52:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a53:0≤ 3*o-2*d-a+i) (a54:0≤ 1+2*d+i) (a55:0≤ v-R-T+1) (a56:0≤ 1-rA) (a57:0≤ v-R-T+rA) (a58:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v) (a59:0≤ k+a-d+2*o-z+4*i-2*T+2*v) (a6:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a7:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a8:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a9:0≤ 0-(uu)∨0≤ (uu)-(2)):False:=by
 rcases a0 with q1|q54;{rcases a1 with q2|q53;{rcases a2 with q3|q4;{linarith only[q1,q2,q3,a54,a31,a53,a30,a42]};{rcases a3 with q5|q28;{rcases a4 with q6|q27;{rcases a5 with q7|q8;{linarith only[q4,a50,a23,q6,q7,a56,a31,a35,a53,a44,q5,a30,a24,a55]};{rcases a6 with q9|q18;{rcases a7 with q10|q11;{linarith only[a23,q10,a31,a53,a30,a24,a59]};{rcases a8 with q12|q17;{rcases a9 with q13|q14;{linarith only[q11,a50,q6,q12,q2,q13,a56,a31,a35,a44,q5]};{rcases a10 with q15|q16;{linarith only[q4,q11,a47,q6,q15,q12,a56,a31,a28]};{linarith only[q14,a48,q1,q9,q16,q2,a39,a31,a53,a49,a45]}}};{linarith only[q17,a23,q1,a39,a31,a46,a58,a53,a24,a36,a55]}}};{rcases a10 with q19|q20;{linarith only[q4,a47,a23,q6,q19,a56,a31,a53,a28,a30,a24,a55]};{rcases a11 with q21|q22;{linarith only[q4,q8,a48,a23,q1,q6,q20,q21,a56,a31,a53,a30,a24,a49,a55]};{rcases a8 with q23|q26;{rcases a12 with q24|q25;{linarith only[q22,a48,q6,q18,q20,q23,q2,a56,a31,a35,q24,a53,a44,q5,a36]};{linarith only[q25,a48,a23,q6,q18,q20,a56,a31,a35,a53,a44,q5,a30,a24,a55]}};{linarith only[q26,q22,a48,a23,q18,q20,a39,a31,a46,a35,a58,a53,a24,a55]}}}}}};{linarith only[q4,q27,a23,q1,a54,a53,a44,q5,a30,a24,a36,a57]}};{rcases a4 with q29|q52;{rcases a13 with q30|q41;{rcases a10 with q31|q32;{linarith only[q4,a47,a23,q29,q31,a56,a31,a53,a28,a30,a24,a55]};{rcases a14 with q33|q34;{linarith only[q30,a34,q33]};{rcases a12 with q35|q36;{linarith only[a23,q30,q29,q34,q2,a56,a46,q35,a53,a30,a25,a36,a59]};{rcases a15 with q37|q38;{linarith only[q37,q2,a54]};{rcases a7 with q39|q40;{linarith only[a23,q39,a31,a53,a30,a24,a59]};{linarith only[q38,q36,q40,a48,a23,q30,q32,q34,a31,a52,a46,a35,a51,a27,a25,a24,a55]}}}}}};{rcases a5 with q42|q43;{linarith only[q41,q4,a50,a23,q29,q42,a56,a31,a35,a53,a44,q28,a30,a24,a42,a55,a33]};{rcases a7 with q44|q45;{linarith only[a23,q44,a31,a53,a30,a24,a59]};{rcases a8 with q46|q51;{rcases a10 with q47|q48;{linarith only[q4,q45,a47,q29,q47,q46,a56,a31,a28]};{rcases a15 with q49|q50;{linarith only[q49,q2,a54]};{linarith only[q50,q45,q43,a48,a23,q1,q48,q46,a31,a52,a46,a35,a51,a27,a24,a49,a55]}}};{linarith only[q51,a23,q1,a39,a31,a46,a58,a53,a24,a36,a55]}}}}};{linarith only[q4,q52,a23,a54,a30,a24,a59,a57]}}}};{linarith only[q53,a23,a39,a31,a53,a30,a59]}};{rcases a9 with q55|q62;{rcases a7 with q56|q57;{linarith only[a23,q56,a31,a53,a30,a24,a59]};{rcases a16 with q58|q59;{linarith only[a23,q58,a54,a24,a59]};{rcases a4 with q60|q61;{linarith only[q54,q57,a50,a23,q60,q55,a56,a31,a58,a53,a40,a24,a55]};{linarith only[q61,q59,a23,a54,a39,a52,a30,a27,a41,a57]}}}};{rcases a17 with q63|q86;{rcases a7 with q64|q65;{linarith only[a23,q64,a31,a53,a30,a24,a59]};{rcases a16 with q66|q67;{linarith only[a23,q66,a54,a24,a59]};{rcases a15 with q68|q69;{linarith only[q68,a23,a39,a53,a30,a59]};{rcases a4 with q70|q85;{rcases a2 with q71|q72;{linarith only[q69,q65,a23,q70,q63,q71,a56,a31,a34,a46,a25,a36,a59]};{rcases a18 with q73|q78;{rcases a19 with q74|q75;{linarith only[q69,q72,q65,a23,q70,q63,a56,a31,a34,a37,a28,q74,a29,a24,a55]};{rcases a20 with q76|q77;{linarith only[q65,a23,q76,a56,a31,a46,a53,a36,a55]};{linarith only[q69,q72,q65,q77,a23,a31,q73,q75,a24,a36,a55,a57]}}};{rcases a6 with q79|q82;{rcases a10 with q80|q81;{linarith only[q69,q72,q65,a47,a23,q80,a31,a28,a24,a55]};{linarith only[q69,q72,q65,a48,a23,q79,q81,q63,a31,a34,q78,a37,a53,a28,a29,a24,a55,a45]}};{rcases a10 with q83|q84;{linarith only[q69,q72,q65,a47,a23,q83,a31,a28,a24,a55]};{linarith only[q62,a48,q82,q84,a49]}}}}};{linarith only[q69,q85,q67,a23,a39,a52,a30,a27,a24,a41,a57]}}}}};{rcases a3 with q87|q100;{rcases a8 with q88|q93;{rcases a7 with q89|q90;{linarith only[a23,q89,a31,a53,a30,a24,a59]};{rcases a4 with q91|q92;{linarith only[q86,q90,q91,q88,a26,a56,a31,a43,q87,a32,a33]};{linarith only[q86,q92,a23,q88,a54,a39,a26,a52,a27,a24,a32,a41,a57,a33]}}};{rcases a2 with q94|q99;{rcases a21 with q95|q98;{rcases a22 with q96|q97;{linarith only[q93,a23,q95,q94,a39,a31,a53,a43,q87,a29,a40,a24,a36,q96,a55]};{linarith only[q93,a23,q94,a39,a31,a53,a43,q87,a29,a36,q97,a59,a55]}};{linarith only[q93,q98,a23,q94,a39,a31,a38,a53,a36,a59]}};{linarith only[q86,q93,q99,a23,a39,a31,a53,a43,q87,a24,a36,a55,a33]}}};{rcases a8 with q101|q106;{rcases a7 with q102|q103;{linarith only[a23,q102,a31,a53,a30,a24,a59]};{rcases a4 with q104|q105;{linarith only[q86,q103,q104,q101,a26,a56,a31,a43,q100,a33]};{linarith only[q86,q105,a23,q101,a54,a39,a26,a52,a27,a24,a32,a41,a57,a33]}}};{linarith only[q86,q106,a23,a39,a31,a53,a43,q100,a24,a36,a55,a33]}}}}}

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem local65pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (pr:Prior .pb k l s a d o i b yy P R H T v) :
 0≤k+a+2*o-2*(a%2)+5*i-2*T+2*v:=by
 have h0:=r.data.site
 have h1:=r.data.parity37
 have h2:=r.data.leading
 have h3:=r.data.middle
 have h4:=r.data.factor
 have h5:=r.data.wronskian
 have h6:=r.data.plane
 have h7:=r.data.plane_upper
 have h8:=r.data.determinant
 have h9:=r.data.companion
 have h10:=r.data.source
 have h11:=r.data.second_source
 have h12:=r.data.denominator
 have h13:=r.data.second_factor
 have h14:=r.data.second_wronskian
 have h15:=r.data.polar
 have h16:=r.data.polar_lower
 have h17:=r.data.leading_odd
 have h18:=r.data.quartic
 have h19:=r.data.fourth
 have h20:=r.data.second_companion
 have u0:=r.bs
 have u1:=r.g0
 have u2:=r.g1
 have u3:=r.node
 have u4:=r.par
 have u5:=r.s0
 have u6:=r.boost
 have u7:=r.h0
 have u8:=r.hc
 have u9:=r.hh
 have u10:=r.tp
 have u11:=r.ro
 have u12:=r.one
 have u13:=r.sharp
 have u14:=r.sharper
 have u15:=r.yr
 have u16:=r.red
 have u17:=r.ke
 have u18:=r.tr
 have u19:=r.large
 have px63:=r63pb r pr
 have px:=charge r pr
 simp only[grade] at px
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ne:=spec.new
 simp only[Tag.extra] at ne
 obtain ⟨s0,s1,s2,s3,s4,s5⟩:=r.ze rfl
 have op:=spec.old rfl
 simp only[Tag.route,Route.point] at op
 have prev:=(pr.2 rfl).1
 subst s0 s1 s5
 by_contra! hbad
 have bad:0≤ -1-(k+a+2*o-2*(a%2)+5*i-2*T+2*v):=by clear * - hbad;omega
 refine cert65pb_0 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (mc:=((m+1)/2)) (pi:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (rA:=((R+T)%2)) (zp:=((a+e-i-m)%2)) ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
 ·clear * - ne eu;omega
 ·clear * - ;omega
 ·clear * - tz;omega
 ·clear * - ey;omega
 ·clear * - u17;omega
 ·clear * - ;omega
 ·clear * - h1 h6 h0 h2;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - u13 h5 h14;omega
 ·clear * - h16 h5;omega
 ·clear * - u17;omega
 ·clear * - ne eu op h13;omega
 ·clear * - ey;omega
 ·clear * - u18 h5;omega
 ·clear * - bad;omega
 ·clear * - h0;omega
 ·clear * - h0;omega
 ·clear * - h0;omega
 ·clear * - u0;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - h18 h3 h6;omega
 ·clear * - h2;omega
 ·clear * - ;omega
 ·clear * - h6;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - h7 h5;omega
 ·clear * - h8;omega
 ·clear * - ;omega
 ·clear * - h9 h5 h7 h6;omega
 ·clear * - h11 h13;omega
 ·clear * - ne eu op h13;omega
 ·clear * - u1;omega
 ·clear * - u5;omega
 ·clear * - u10;omega
 ·clear * - u11;omega
 ·clear * - h19;omega
 ·clear * - u15;omega
 ·clear * - h16 h5 h6 h7;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ne;omega
 ·clear * - eu;omega
 ·clear * - s2;omega
 ·clear * - prev;omega
 ·clear * - h4 h3 h13;omega
 ·clear * - h4 h3 h13 h11 h0 h2;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - px;omega
 ·clear * - px63;omega
 ·clear * - u19;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ne;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
