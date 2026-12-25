import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
private theorem cert65eb_0 {k l s a d o z i yy R H T g e m mc pi xr yr rA zp:ℤ}
  (a10:0≤ 2*i-l∨0≤ 2*i+2*m-o-2*g-l) (a11:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a12:0≤ 2-(a-z)∨0≤ (a-z)-(4)) (a14:0≤ 0-(d)∨0≤ (d)-(1)) (a15:0≤ 0-(xr)∨0≤ (xr)-(4)) (a16:0≤ yr-xr∨0≤ yr) (a18:0≤ 0-(g-yy)∨0≤ (g-yy)-(4)) (a20:0≤ a+3*i-pi∨0≤ 4*i-e+4*m-pi∨0≤ 2*m+2*a+2*i-3*o+2*d-pi) (a21:0≤ 4-(a-z)∨0≤ (a-z)-(6)) (a22:0≤ -4-(R-T-rA)∨0≤ (R-T-rA)-(0)) (a23:0≤ 0-(R-T-rA)∨0≤ (R-T-rA)-(4)) (a24:0≤ 0-(rA)∨0≤ (rA)-(2)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a27:0≤ -1-(d)∨0≤ (d)-(0)) (a28:0≤ 0-(k)∨0≤ (k)-(2)) (a31:0≤ -1-(k-s+d+2*z+i)) (a32:0≤ e-i) (a33:0≤ 1-e) (a35:0≤ H) (a37:0≤ 1-H-i) (a40:0≤ z) (a42:0≤ zp) (a43:0≤ 1-zp) (a44:0≤ 2*o+4*g-m) (a45:0≤ k+2*i-m) (a46:0≤ 2*mc-m) (a47:0≤ 3*m+4*i-2*l) (a48:0≤ o-2*d) (a49:0≤ 1+2*d-o) (a5:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a50:0≤ g) (a51:0≤ k+3*i+T) (a52:0≤ 4*R+pi+1-e) (a53:0≤ 4*T+pi+1) (a54:0≤ yy) (a55:0≤ 2*a+4*R+2*i+m) (a56:0≤ k+4*H-2*a-4*R-2*xr) (a57:0≤ -(k+4*H-2*a-4*R-2*xr)) (a58:0≤ o+2*g-l-2*a-4*R-2*yr) (a59:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a62:0≤ 3*o-2*d-a+i) (a63:0≤ 1+2*d+i) (a64:0≤ 2-rA) (a65:0≤ rA) (a7:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a8:0≤ -xr∨0≤ -yr) (a9:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (q1:0≤ a+3*i+2*m-pi) (q11:0≤ l-2*s+o) (q57:0≤ k+4*H-2*a-4*R) (q63:0≤ (k)-(0)) (q65:0≤ (i)-(1)):False:=by
 rcases a7 with q66|q111;{rcases a8 with q67|q88;{rcases a16 with q68|q78;{rcases a10 with q69|q70;{linarith only[q63,a31,a49,q69,q11,a40]};{rcases a18 with q71|q77;{rcases a11 with q72|⟨q73,q74⟩|⟨q75,q76⟩;{linarith only[q65,q72,a32]};{linarith only[q63,a57,a31,a33,q74,q70,a35,a32,a45,q11,a58,q68,a40]};{linarith only[q63,a57,a31,q66,q67,q71,a49,a37,q70,a62,a35,q75,a45,q11,a40]}};{linarith only[q77,a31,a63,a37,q70,a35,a45,q11,a54,a40]}}};{rcases a10 with q79|q80;{linarith only[q63,a31,a49,q79,q11,a40]};{rcases a18 with q81|q87;{rcases a11 with q82|⟨q83,q84⟩|⟨q85,q86⟩;{linarith only[q65,q82,a32]};{linarith only[q63,a57,a31,q67,a33,q84,q80,a35,a32,a45,q11,a58,q78,a40]};{linarith only[q63,a57,a31,q66,q67,q81,a49,a37,q80,a62,a35,q85,a45,q11,a40]}};{linarith only[q87,a31,a63,a37,q80,a35,a45,q11,a54,a40]}}}};{rcases a10 with q89|q90;{linarith only[q63,a31,a49,q89,q11,a40]};{rcases a16 with q91|q101;{rcases a20 with q92|q93|q96;{linarith only[q65,q63,a31,q66,a49,a62,a52,q92,a32,q11,a54,a40]};{rcases a18 with q94|q95;{linarith only[q63,a57,a31,q66,q94,a49,a33,a52,q93,a35,a32,a45,q11,a58,q91,a40]};{linarith only[q95,a59,a31,q66,q88,a49,a37,q90,a62,a45,q57,q11,a54,a40]}};{rcases a18 with q97|q100;{rcases a14 with q98|q99;{linarith only[q65,q63,a57,a31,q66,q88,q98,q97,a49,a62,a35,q11,a58,q91,a40]};{linarith only[q99,q63,a57,a31,a37,q90,q96,a52,a35,a32,a45,q57,q11,a58,q91,a40]}};{linarith only[q100,a59,a31,q66,q88,a49,a37,q90,a62,a45,q57,q11,a54,a40]}}};{rcases a11 with q102|⟨q103,q104⟩|⟨q107,q108⟩;{linarith only[q65,q102,a32]};{rcases a21 with q105|q106;{linarith only[q65,q63,a59,a31,q66,q88,q104,a62,q105,a50,q11,a54,a40]};{linarith only[q106,a31,a37,q104,q90,a52,a35,q1,a32,a45,q11,a58,q101,a40]}};{rcases a18 with q109|q110;{linarith only[a59,a31,q66,q88,q109,a49,a37,q90,a62,q107,a45,q57,q11,a40]};{linarith only[q110,a59,a31,q66,q88,a49,a37,q90,a62,a45,q57,q11,a54,a40]}}}}}};{rcases a5 with q112|q118;{rcases a9 with q113|⟨q114,q115⟩;{linarith only[q65,q63,a31,q111,q112,a49,a46,a47,a53,q1,q11,q113,a40]};{rcases a8 with q116|q117;{linarith only[q65,q63,a57,a31,q111,q116,q112,a49,a53,a35,q1,q11,q114,a40]};{linarith only[q65,q63,a59,a31,q111,q117,q112,a49,a44,a53,q1,q11,q114,a40]}}};{rcases a16 with q119|q131;{rcases a22 with q120|q121;{linarith only[q63,a31,q120,q111,a49,a37,a64,a62,a52,a35,q1,a32,a50,a45,q11,a40]};{rcases a11 with q122|⟨q123,q124⟩|⟨q125,q126⟩;{linarith only[q65,q122,a32]};{linarith only[q63,a57,a31,q111,a33,q124,a35,a32,a51,q11,a58,q119,a40]};{rcases a23 with q127|q130;{rcases a24 with q128|q129;{linarith only[q63,a31,q111,q127,q128,a49,a33,a62,a52,q1,a32,q125,a45,q11,a40]};{linarith only[q121,q118,q129,a57,a31,q111,a49,a37,a33,a53,q1,a32,a45,q57,q11,a58,q119,a40]}};{linarith only[q130,q118,a57,a31,q111,a49,a37,a53,a35,q1,a45,q57,q11,a58,a65,q119,a40]}}}};{rcases a25 with q132|q133;{linarith only[q118,a31,q132,q111,a49,a37,a43,a44,a53,a35,q1,a32,a45,q11,a40]};{rcases a22 with q134|q135;{linarith only[q63,a31,q134,q111,a49,a37,a64,a62,a52,a35,q1,a32,a50,a45,q11,a40]};{rcases a26 with q136|q160;{rcases a23 with q137|q159;{rcases a24 with q138|q158;{rcases a27 with q139|q140;{linarith only[q118,q139,a49,a37,a62,a35,a40]};{rcases a12 with q141|q142;{linarith only[q140,q65,q63,a31,q111,q137,q138,a55,q136,a44,q141,q11,a40]};{rcases a20 with q143|q144|q151;{linarith only[q142,q65,q63,a31,q111,a49,a52,a53,q143,a32,q11,a58,q131,a40]};{rcases a21 with q145|q148;{rcases a15 with q146|q147;{linarith only[q65,q63,a57,a31,q111,q137,q138,q146,a49,q145,a35,q11,a58,q131,a40]};{linarith only[q65,q147,a31,q111,q137,q138,a49,a37,a55,a44,q145,a45,a56,q11,a40]}};{rcases a28 with q149|q150;{linarith only[q148,q149,a37,a33,a52,q144,a32,a45,q57,a40]};{linarith only[q150,a31,q111,q137,q138,a49,a37,a62,a52,a35,q1,a32,a50,a45,q11,a40]}}};{rcases a14 with q152|q155;{rcases a15 with q153|q154;{linarith only[q65,q63,a57,a31,q111,q137,q152,q138,q153,a49,a62,a35,q11,a58,q131,a40]};{linarith only[q154,a31,q111,q137,q152,q138,a49,a37,a55,a44,a62,a45,a56,q11,a40]}};{rcases a21 with q156|q157;{linarith only[q155,q63,a31,q111,q137,q138,a37,q151,a52,q156,a35,a32,a50,a45,q11,a48,a40]};{linarith only[q157,q155,a31,q111,a37,q151,a52,a35,q1,a32,a45,a51,q11,a58,q131,a40]}}}}}};{linarith only[q135,q133,q158,a31,q111,a49,a37,a33,a53,q1,a32,a45,q57,q11,a58,q131,a40,a42]}};{linarith only[q159,q133,a31,q111,a49,a37,a33,a53,a35,q1,a45,q57,q11,a58,a65,q131,a40,a42]}};{rcases a23 with q161|q173;{rcases a24 with q162|q172;{rcases a15 with q163|q171;{rcases a10 with q164|q165;{linarith only[q63,a31,a49,q164,q11,a40]};{rcases a11 with q166|⟨q167,q168⟩|⟨q169,q170⟩;{linarith only[q65,q166,a32]};{linarith only[q63,a31,q167,q160,q165,a46,a32,a45,q11,a58,q131,a40]};{linarith only[q63,a57,a31,q111,q161,q162,q163,a49,a33,q165,a62,a35,a32,q169,a45,q11,a40]}}};{linarith only[q171,a31,q111,q161,q162,a49,a37,a55,q160,a46,a62,a52,q1,a32,a45,a56,q11,a40]}};{linarith only[q135,q133,q172,a31,q111,a49,a37,a33,a53,a35,q1,a45,q57,q11,a58,q131,a40,a42]}};{linarith only[q173,q133,a31,q111,a49,a37,a33,a53,a35,q1,a45,q57,q11,a58,a65,q131,a40,a42]}}}}}}}

private theorem cert65eb_1 {k l s a d o z i b yy R H T g e m mc pi xr yr rA zp:ℤ}
  (a1:0≤ -s∨0≤ l-2*s+o) (a10:0≤ 2*i-l∨0≤ 2*i+2*m-o-2*g-l) (a11:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a12:0≤ 2-(a-z)∨0≤ (a-z)-(4)) (a13:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a14:0≤ 0-(d)∨0≤ (d)-(1)) (a15:0≤ 0-(xr)∨0≤ (xr)-(4)) (a16:0≤ yr-xr∨0≤ yr) (a17:0≤ -g∨0≤ -yy) (a18:0≤ 0-(g-yy)∨0≤ (g-yy)-(4)) (a19:0≤ 0-(z)∨0≤ (z)-(1)) (a2:0≤ k+4*H-o-2*g+l∨0≤ k+4*H-2*a-4*R) (a20:0≤ a+3*i-pi∨0≤ 4*i-e+4*m-pi∨0≤ 2*m+2*a+2*i-3*o+2*d-pi) (a21:0≤ 4-(a-z)∨0≤ (a-z)-(6)) (a22:0≤ -4-(R-T-rA)∨0≤ (R-T-rA)-(0)) (a23:0≤ 0-(R-T-rA)∨0≤ (R-T-rA)-(4)) (a24:0≤ 0-(rA)∨0≤ (rA)-(2)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a27:0≤ -1-(d)∨0≤ (d)-(0)) (a28:0≤ 0-(k)∨0≤ (k)-(2)) (a3:0≤ -2-(k)∨0≤ (k)-(0)) (a31:0≤ -1-(k-s+d+2*z+i)) (a32:0≤ e-i) (a33:0≤ 1-e) (a34:0≤ b) (a35:0≤ H) (a37:0≤ 1-H-i) (a38:0≤ a) (a39:0≤ a-z) (a4:0≤ -4-(k-2*z)∨0≤ (k-2*z)-(0)) (a40:0≤ z) (a41:0≤ m) (a42:0≤ zp) (a43:0≤ 1-zp) (a44:0≤ 2*o+4*g-m) (a45:0≤ k+2*i-m) (a46:0≤ 2*mc-m) (a47:0≤ 3*m+4*i-2*l) (a48:0≤ o-2*d) (a49:0≤ 1+2*d-o) (a5:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a50:0≤ g) (a51:0≤ k+3*i+T) (a52:0≤ 4*R+pi+1-e) (a53:0≤ 4*T+pi+1) (a54:0≤ yy) (a55:0≤ 2*a+4*R+2*i+m) (a56:0≤ k+4*H-2*a-4*R-2*xr) (a57:0≤ -(k+4*H-2*a-4*R-2*xr)) (a58:0≤ o+2*g-l-2*a-4*R-2*yr) (a59:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a6:0≤ 0-(i)∨0≤ (i)-(1)) (a60:0≤ 2*s-o-l) (a61:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a62:0≤ 3*o-2*d-a+i) (a63:0≤ 1+2*d+i) (a64:0≤ 2-rA) (a65:0≤ rA) (a7:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a8:0≤ -xr∨0≤ -yr) (a9:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (q1:0≤ a+3*i+2*m-pi):False:=by
 rcases a1 with q2|q11;{rcases a2 with q3|q6;{rcases a3 with q4|q5;{linarith only[q4,q2,a63,a37,a44,a60,a62,a38,a45,q3,a41]};{linarith only[q5,a31,q2,a63,a49,a61,a62,a34,a40]}};{rcases a3 with q7|q10;{rcases a4 with q8|q9;{linarith only[a31,q8,q2,a49,a37,a55,a62,a39,a45,q6,a41]};{linarith only[q9,q7,a40]}};{linarith only[q10,a31,q2,a63,a49,a61,a62,a34,a40]}}};{rcases a2 with q12|q57;{rcases a3 with q13|q16;{rcases a4 with q14|q15;{linarith only[a31,q14,a49,a37,a33,a44,a47,a32,a45,q12,q11]};{linarith only[q15,q13,a40]}};{rcases a5 with q17|q29;{rcases a6 with q18|q19;{linarith only[q16,a31,q17,q18,a63,a49,a61,a34,a40]};{rcases a7 with q20|q23;{rcases a8 with q21|q22;{linarith only[q19,q16,a57,a31,q20,q21,q17,a63,a35,q11,a54,a40]};{linarith only[q19,q16,a59,a31,q20,q22,q17,a63,a55,a44,a62,q11,a54,a40]}};{rcases a9 with q24|⟨q25,q26⟩;{linarith only[q19,q16,a31,q23,q17,a49,a46,a47,a53,q1,q11,q24,a40]};{rcases a8 with q27|q28;{linarith only[q19,q16,a57,a31,q23,q27,q17,a49,a53,a35,q1,q11,q25,a40]};{linarith only[q19,q16,a59,a31,q23,q28,q17,a49,a44,a53,q1,q11,q25,a40]}}}}};{rcases a6 with q30|q31;{linarith only[q16,a31,q30,a49,a47,a45,q11,a40]};{rcases a10 with q32|q33;{linarith only[q16,a31,a49,q32,q11,a40]};{rcases a11 with q34|⟨q35,q36⟩|⟨q51,q52⟩;{linarith only[q31,q34,a32]};{rcases a12 with q37|q43;{rcases a13 with q38|q39|q40;{linarith only[q29,q31,q16,a31,q38,q36,a62,a40]};{linarith only[q16,a31,q35,a37,q36,a44,q37,a35,q1,a45,q39,a54,a40]};{rcases a14 with q41|q42;{linarith only[q29,q41,a37,q36,a62,a35,a40]};{linarith only[q42,q16,a31,a37,q40,q37,a53,a35,q1,a45,a48,a40]}}};{rcases a15 with q44|q47;{rcases a16 with q45|q46;{linarith only[q16,a57,a31,a33,q36,q33,a35,a32,a45,q11,a58,q45,a40]};{linarith only[q16,a57,a31,q44,a33,q36,q33,a35,a32,a45,q11,a58,q46,a40]}};{rcases a13 with q48|q49|q50;{linarith only[q43,q31,q47,a31,q48,a37,a55,q36,a62,a45,a56,a40]};{linarith only[q47,a31,a37,a33,a55,q36,a62,q1,a32,a45,a56,q49,a54,a40]};{linarith only[q47,a31,a37,a33,a55,q36,q50,a62,a53,q1,a32,a45,a56,a40]}}}};{rcases a17 with q53|q54;{linarith only[q53,q51]};{rcases a18 with q55|q56;{linarith only[q54,q55,q51]};{linarith only[q29,q56,a31,a49,a37,q33,a62,a35,a45,q11,a54,a40]}}}}}}}};{rcases a3 with q58|q63;{rcases a19 with q59|q62;{rcases a4 with q60|q61;{linarith only[q60,q59,a37,a55,a45,q57]};{linarith only[q61,q58,a40]}};{linarith only[q62,a31,a49,a37,a55,a47,a35,a45,q57,q11]}};{rcases a6 with q64|q65;{linarith only[q63,a31,q64,a49,a47,a45,q11,a40]};{exact cert65eb_0 a10 a11 a12 a14 a15 a16 a18 a20 a21 a22 a23 a24 a25 a26 a27 a28 a31 a32 a33 a35 a37 a40 a42 a43 a44 a45 a46 a47 a48 a49 a5 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a62 a63 a64 a65 a7 a8 a9 q1 q11 q57 q63 q65}}}}

private theorem cert65eb_2 {k l s a d o z i b yy R H T g e m mc pi xr yr rA:ℤ}
  (a10:0≤ 2*i-l∨0≤ 2*i+2*m-o-2*g-l) (a11:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a12:0≤ 2-(a-z)∨0≤ (a-z)-(4)) (a15:0≤ 0-(xr)∨0≤ (xr)-(4)) (a16:0≤ yr-xr∨0≤ yr) (a17:0≤ -g∨0≤ -yy) (a18:0≤ 0-(g-yy)∨0≤ (g-yy)-(4)) (a21:0≤ 4-(a-z)∨0≤ (a-z)-(6)) (a23:0≤ 0-(R-T-rA)∨0≤ (R-T-rA)-(4)) (a26:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a31:0≤ -1-(k-s+d+2*z+i)) (a32:0≤ e-i) (a33:0≤ 1-e) (a34:0≤ b) (a35:0≤ H) (a37:0≤ 1-H-i) (a38:0≤ a) (a40:0≤ z) (a44:0≤ 2*o+4*g-m) (a45:0≤ k+2*i-m) (a46:0≤ 2*mc-m) (a47:0≤ 3*m+4*i-2*l) (a48:0≤ o-2*d) (a49:0≤ 1+2*d-o) (a5:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a50:0≤ g) (a51:0≤ k+3*i+T) (a52:0≤ 4*R+pi+1-e) (a54:0≤ yy) (a55:0≤ 2*a+4*R+2*i+m) (a56:0≤ k+4*H-2*a-4*R-2*xr) (a57:0≤ -(k+4*H-2*a-4*R-2*xr)) (a58:0≤ o+2*g-l-2*a-4*R-2*yr) (a6:0≤ 0-(i)∨0≤ (i)-(1)) (a61:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a62:0≤ 3*o-2*d-a+i) (a63:0≤ 1+2*d+i) (a64:0≤ 2-rA) (a65:0≤ rA) (a7:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (q174:0≤ 4*i-e+4*m-pi) (q184:0≤ l-2*s+o) (q189:0≤ (k)-(0)):False:=by
 rcases a5 with q190|q249;{rcases a6 with q191|q192;{linarith only[q189,a31,q190,q191,a63,a49,a61,a34,a40]};{rcases a10 with q193|q194;{linarith only[q189,a31,a49,q193,q184,a40]};{rcases a26 with q195|q222;{rcases a16 with q196|q211;{rcases a18 with q197|q210;{rcases a17 with q198|q204;{rcases a11 with q199|⟨q200,q201⟩|⟨q202,q203⟩;{linarith only[q192,q199,a32]};{linarith only[q189,a57,a31,a33,q201,q194,a35,a32,a45,q184,a58,q196,a40]};{linarith only[q198,q202]}};{rcases a11 with q205|⟨q206,q207⟩|⟨q208,q209⟩;{linarith only[q192,q205,a32]};{linarith only[q189,a57,a31,a33,q207,q194,a35,a32,a45,q184,a58,q196,a40]};{linarith only[q204,q197,q208]}}};{linarith only[q210,a31,a63,a33,q194,a32,a45,q184,a54,a40]}};{rcases a15 with q212|q217;{rcases a23 with q213|q216;{rcases a7 with q214|q215;{linarith only[q192,q189,a57,a31,q214,q190,q212,a63,a35,q184,a54,a40]};{linarith only[q192,q189,a57,a31,q215,q213,q190,q212,a49,a64,a35,q184,a58,q211,a40]}};{linarith only[q216,a57,a31,q212,a49,a37,q194,a35,a38,a45,a51,q184,a58,a65,q211,a40]}};{rcases a18 with q218|q221;{rcases a17 with q219|q220;{linarith only[q192,q217,a31,q219,q190,a37,a55,q195,a44,a47,a56,q184,a48,a40]};{linarith only[q192,q217,a31,q220,q190,q218,a37,a55,q195,a44,a47,a56,q184,a48,a40]}};{linarith only[q221,a31,a63,a33,q194,a32,a45,q184,a54,a40]}}}};{rcases a16 with q223|q238;{rcases a18 with q224|q237;{rcases a17 with q225|q231;{rcases a11 with q226|⟨q227,q228⟩|⟨q229,q230⟩;{linarith only[q192,q226,a32]};{linarith only[q189,a57,a31,a33,q228,q194,a35,a32,a45,q184,a58,q223,a40]};{linarith only[q225,q229]}};{rcases a11 with q232|⟨q233,q234⟩|⟨q235,q236⟩;{linarith only[q192,q232,a32]};{linarith only[q189,a57,a31,a33,q234,q194,a35,a32,a45,q184,a58,q223,a40]};{linarith only[q231,q224,q235]}}};{linarith only[q237,a31,a63,a33,q194,a32,a45,q184,a54,a40]}};{rcases a15 with q239|q244;{rcases a23 with q240|q243;{rcases a7 with q241|q242;{linarith only[q192,q189,a57,a31,q241,q190,q239,a63,a35,q184,a54,a40]};{linarith only[q192,q189,a57,a31,q242,q240,q190,q239,a49,a64,a35,q184,a58,q238,a40]}};{linarith only[q243,a57,a31,q239,a49,a37,q194,a35,a38,a45,a51,q184,a58,a65,q238,a40]}};{rcases a18 with q245|q248;{rcases a17 with q246|q247;{linarith only[q192,q244,a31,q246,a37,a55,q222,a46,a47,a32,a56,q184,a48,a40]};{linarith only[q192,q244,a31,q247,q245,a37,a55,q222,a46,a47,a32,a56,q184,a48,a40]}};{linarith only[q248,a31,a63,a33,q194,a32,a45,q184,a54,a40]}}}}}}};{rcases a6 with q250|q251;{linarith only[q189,a31,q250,a49,a47,a45,q184,a40]};{rcases a10 with q252|q253;{linarith only[q189,a31,a49,q252,q184,a40]};{rcases a11 with q254|⟨q255,q256⟩|⟨q275,q276⟩;{linarith only[q251,q254,a32]};{rcases a12 with q257|q264;{rcases a26 with q258|q261;{rcases a16 with q259|q260;{linarith only[q189,a57,a31,a33,q256,q253,a35,a32,a45,q184,a58,q259,a40]};{linarith only[q251,q189,a31,q255,q258,a44,q257,a47,q184,a58,a48,q260,a40]}};{rcases a16 with q262|q263;{linarith only[q189,a57,a31,a33,q256,q253,a35,a32,a45,q184,a58,q262,a40]};{linarith only[q189,a31,q255,q261,q253,a46,a32,a45,q184,a58,q263,a40]}}};{rcases a15 with q265|q268;{rcases a16 with q266|q267;{linarith only[q189,a57,a31,a33,q256,q253,a35,a32,a45,q184,a58,q266,a40]};{linarith only[q189,a57,a31,q265,a37,q256,q253,a35,a45,q184,a58,q267,a40]}};{rcases a7 with q269|q270;{linarith only[q268,a31,q269,a37,a55,q256,a62,a52,q174,a35,a32,a45,a56,q184,a54,a40]};{rcases a21 with q271|q274;{rcases a26 with q272|q273;{linarith only[q251,q268,a31,q255,a37,a55,q272,a44,a47,q271,a56,q184,a48,a40]};{linarith only[q264,q251,q268,a31,q255,a37,q273,q253,a46,a62,a32,a56,q184,a48,a40]}};{linarith only[q274,a31,q270,a37,q256,a62,a35,a50,a51,q184,a40]}}}}};{rcases a18 with q277|q280;{rcases a17 with q278|q279;{linarith only[q278,q275]};{linarith only[q279,q277,q275]}};{linarith only[q249,q280,a31,a49,a37,q253,a62,a35,a45,q184,a54,a40]}}}}}

private theorem cert65eb_3 {k l s a d o z i yy R H T g e m mc pi xr yr rA:ℤ}
  (a11:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a12:0≤ 2-(a-z)∨0≤ (a-z)-(4)) (a14:0≤ 0-(d)∨0≤ (d)-(1)) (a15:0≤ 0-(xr)∨0≤ (xr)-(4)) (a16:0≤ yr-xr∨0≤ yr) (a17:0≤ -g∨0≤ -yy) (a18:0≤ 0-(g-yy)∨0≤ (g-yy)-(4)) (a22:0≤ -4-(R-T-rA)∨0≤ (R-T-rA)-(0)) (a23:0≤ 0-(R-T-rA)∨0≤ (R-T-rA)-(4)) (a24:0≤ 0-(rA)∨0≤ (rA)-(2)) (a26:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a27:0≤ -1-(d)∨0≤ (d)-(0)) (a29:0≤ 2-(k)∨0≤ (k)-(4)) (a30:0≤ 0-(k-2*z)∨0≤ (k-2*z)-(4)) (a31:0≤ -1-(k-s+d+2*z+i)) (a32:0≤ e-i) (a33:0≤ 1-e) (a35:0≤ H) (a37:0≤ 1-H-i) (a38:0≤ a) (a39:0≤ a-z) (a40:0≤ z) (a44:0≤ 2*o+4*g-m) (a45:0≤ k+2*i-m) (a46:0≤ 2*mc-m) (a47:0≤ 3*m+4*i-2*l) (a48:0≤ o-2*d) (a49:0≤ 1+2*d-o) (a5:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a50:0≤ g) (a51:0≤ k+3*i+T) (a52:0≤ 4*R+pi+1-e) (a53:0≤ 4*T+pi+1) (a54:0≤ yy) (a55:0≤ 2*a+4*R+2*i+m) (a56:0≤ k+4*H-2*a-4*R-2*xr) (a57:0≤ -(k+4*H-2*a-4*R-2*xr)) (a58:0≤ o+2*g-l-2*a-4*R-2*yr) (a59:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a62:0≤ 3*o-2*d-a+i) (a63:0≤ 1+2*d+i) (a64:0≤ 2-rA) (a65:0≤ rA) (a8:0≤ -xr∨0≤ -yr) (q174:0≤ 4*i-e+4*m-pi) (q184:0≤ l-2*s+o) (q281:0≤ k+4*H-2*a-4*R) (q285:0≤ (k)-(0)) (q287:0≤ (i)-(1)) (q311:0≤ -l-o-2*g-2*T):False:=by
 rcases a16 with q312|q332;{rcases a23 with q313|q331;{rcases a11 with q314|⟨q315,q316⟩|⟨q317,q318⟩;{linarith only[q287,q314,a32]};{linarith only[q285,a57,a31,q311,a33,q316,a35,a32,a51,q184,a58,q312,a40]};{rcases a8 with q319|q326;{rcases a27 with q320|q321;{linarith only[q287,q285,a57,q320,a31,q311,q319,q313,a49,a64,a62,a35,q184,a58,q312,a40]};{rcases a18 with q322|q325;{rcases a17 with q323|q324;{linarith only[q323,q317]};{linarith only[q324,q322,q317]}};{linarith only[q321,q325,a31,q311,a37,a35,a51,q184,a54,a40]}}};{rcases a18 with q327|q330;{rcases a17 with q328|q329;{linarith only[q328,q317]};{linarith only[q329,q327,q317]}};{linarith only[q330,a59,a31,q311,q326,q313,a49,a37,a64,a62,a51,q281,q184,a54,a40]}}}};{linarith only[q331,a57,a31,q311,a49,a37,a35,a38,a51,q281,q184,a58,a65,q312,a40]}};{rcases a26 with q333|q372;{rcases a23 with q334|q363;{rcases a5 with q335|q338;{rcases a15 with q336|q337;{linarith only[q287,q285,a57,a31,q311,q334,q335,q336,a49,a64,a35,q184,a58,q332,a40]};{linarith only[q287,q337,a31,q311,q334,q335,a63,a37,a55,q333,a44,a64,a45,a56,q184,a40]}};{rcases a27 with q339|q340;{linarith only[q338,q339,a49,a37,a62,a35,a40]};{rcases a14 with q341|q358;{rcases a22 with q342|q343;{linarith only[q285,a31,q342,q311,a49,a37,a44,a64,a52,q174,a35,a32,a45,q184,a40]};{rcases a12 with q344|q349;{rcases a18 with q345|q348;{rcases a17 with q346|q347;{linarith only[q287,q285,a31,q346,q341,q333,a44,q344,a52,q174,a32,q184,a58,q332,a40]};{linarith only[q287,q285,a31,q347,q341,q345,q333,a44,q344,a47,q184,a58,q332,a40]}};{linarith only[q340,q348,a31,q311,a37,a35,a51,q184,a54,a40]}};{rcases a15 with q350|q353;{rcases a24 with q351|q352;{linarith only[q287,q285,a57,a31,q311,q334,q341,q351,q350,a49,a62,a35,q184,a58,q332,a40]};{linarith only[q343,q349,q352,a57,a31,q311,q350,a49,a37,a35,a51,q184,a58,q332,a40]}};{rcases a24 with q354|q355;{linarith only[q353,a31,q311,q334,q341,q354,a49,a37,a55,a44,a62,a45,a56,q184,a40]};{rcases a29 with q356|q357;{linarith only[q343,q349,q355,q353,a37,q356,a35,a51,a56,a40]};{linarith only[q357,a31,q311,q334,q341,a49,a55,a44,a64,a62,q184,a40]}}}}}};{rcases a22 with q359|q360;{linarith only[q358,a31,q359,q311,a37,a64,a52,q174,a35,a32,a50,a45,q184,a40]};{rcases a24 with q361|q362;{linarith only[q358,a31,q311,q334,q361,a37,a52,q174,a35,a32,a50,a45,q184,a40]};{linarith only[q360,q358,q362,a31,q311,a37,q333,a35,a51,q184,a58,q332,a40]}}}}}};{rcases a27 with q364|q371;{rcases a30 with q365|q366;{linarith only[q363,a31,q311,q365,a49,a37,a35,a39,a51,q281,q184,a58,a65,q332]};{rcases a18 with q367|q370;{rcases a17 with q368|q369;{linarith only[q363,q287,q366,q364,a31,q368,a49,q333,a44,a53,q174,a32,q184,a58,a65,q332,a40]};{linarith only[q363,q287,q366,q364,a31,q369,q367,a49,q333,a44,a53,q174,a32,q184,a58,a65,q332,a40]}};{linarith only[q370,a31,q311,a63,a37,a35,a51,q184,a54,a40]}}};{linarith only[q363,q371,a31,q311,a37,q333,a35,a51,q184,a58,a65,q332,a40]}}};{rcases a15 with q373|q387;{rcases a23 with q374|q386;{rcases a27 with q375|q376;{linarith only[q287,q285,a57,q375,a31,q311,q374,q373,a49,a64,a62,a35,q184,a58,q332,a40]};{rcases a11 with q377|⟨q378,q379⟩|⟨q380,q381⟩;{linarith only[q287,q377,a32]};{linarith only[q285,a57,a31,q378,q311,q373,q372,q379,a46,a53,q174,a35,a32,a51,q184,a58,q332,a40]};{rcases a18 with q382|q385;{rcases a17 with q383|q384;{linarith only[q383,q380]};{linarith only[q384,q382,q380]}};{linarith only[q376,q385,a31,q311,a37,a35,a51,q184,a54,a40]}}}};{linarith only[q386,a57,a31,q311,q373,a49,a37,a35,a38,a51,q184,a58,a65,q332,a40]}};{rcases a18 with q388|q391;{rcases a17 with q389|q390;{linarith only[q287,q387,a31,q389,a37,a55,q372,a46,a47,a32,a56,q184,a48,a40]};{linarith only[q287,q387,a31,q390,q388,a37,a55,q372,a46,a47,a32,a56,q184,a48,a40]}};{linarith only[q391,a31,q311,a63,a37,a35,a51,q184,a54,a40]}}}}

private theorem cert65eb_4 {k l s a d o z i b yy R H T g e m mc pi xr yr rA zp:ℤ}
  (a0:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a1:0≤ -s∨0≤ l-2*s+o) (a10:0≤ 2*i-l∨0≤ 2*i+2*m-o-2*g-l) (a11:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a12:0≤ 2-(a-z)∨0≤ (a-z)-(4)) (a13:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a14:0≤ 0-(d)∨0≤ (d)-(1)) (a15:0≤ 0-(xr)∨0≤ (xr)-(4)) (a16:0≤ yr-xr∨0≤ yr) (a17:0≤ -g∨0≤ -yy) (a18:0≤ 0-(g-yy)∨0≤ (g-yy)-(4)) (a19:0≤ 0-(z)∨0≤ (z)-(1)) (a2:0≤ k+4*H-o-2*g+l∨0≤ k+4*H-2*a-4*R) (a20:0≤ a+3*i-pi∨0≤ 4*i-e+4*m-pi∨0≤ 2*m+2*a+2*i-3*o+2*d-pi) (a21:0≤ 4-(a-z)∨0≤ (a-z)-(6)) (a22:0≤ -4-(R-T-rA)∨0≤ (R-T-rA)-(0)) (a23:0≤ 0-(R-T-rA)∨0≤ (R-T-rA)-(4)) (a24:0≤ 0-(rA)∨0≤ (rA)-(2)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ 2*d+2*g+2*a+2*R-2*o∨0≤ 2*d+4*g+a+2*R-o-mc+1-e+i) (a27:0≤ -1-(d)∨0≤ (d)-(0)) (a28:0≤ 0-(k)∨0≤ (k)-(2)) (a29:0≤ 2-(k)∨0≤ (k)-(4)) (a3:0≤ -2-(k)∨0≤ (k)-(0)) (a30:0≤ 0-(k-2*z)∨0≤ (k-2*z)-(4)) (a31:0≤ -1-(k-s+d+2*z+i)) (a32:0≤ e-i) (a33:0≤ 1-e) (a34:0≤ b) (a35:0≤ H) (a36:0≤ e-H) (a37:0≤ 1-H-i) (a38:0≤ a) (a39:0≤ a-z) (a4:0≤ -4-(k-2*z)∨0≤ (k-2*z)-(0)) (a40:0≤ z) (a41:0≤ m) (a42:0≤ zp) (a43:0≤ 1-zp) (a44:0≤ 2*o+4*g-m) (a45:0≤ k+2*i-m) (a46:0≤ 2*mc-m) (a47:0≤ 3*m+4*i-2*l) (a48:0≤ o-2*d) (a49:0≤ 1+2*d-o) (a5:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a50:0≤ g) (a51:0≤ k+3*i+T) (a52:0≤ 4*R+pi+1-e) (a53:0≤ 4*T+pi+1) (a54:0≤ yy) (a55:0≤ 2*a+4*R+2*i+m) (a56:0≤ k+4*H-2*a-4*R-2*xr) (a57:0≤ -(k+4*H-2*a-4*R-2*xr)) (a58:0≤ o+2*g-l-2*a-4*R-2*yr) (a59:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a6:0≤ 0-(i)∨0≤ (i)-(1)) (a60:0≤ 2*s-o-l) (a61:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a62:0≤ 3*o-2*d-a+i) (a63:0≤ 1+2*d+i) (a64:0≤ 2-rA) (a65:0≤ rA) (a7:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a8:0≤ -xr∨0≤ -yr) (a9:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):False:=by
 rcases a0 with q1|q174;{exact cert65eb_1 a1 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a2 a20 a21 a22 a23 a24 a25 a26 a27 a28 a3 a31 a32 a33 a34 a35 a37 a38 a39 a4 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a5 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a6 a60 a61 a62 a63 a64 a65 a7 a8 a9 q1};{rcases a1 with q175|q184;{rcases a2 with q176|q179;{rcases a3 with q177|q178;{linarith only[q177,q175,a63,a37,a44,a60,a62,a38,a45,q176,a41]};{linarith only[q178,a31,q175,a63,a49,a61,a62,a34,a40]}};{rcases a3 with q180|q183;{rcases a4 with q181|q182;{linarith only[a31,q181,q175,a49,a37,a55,a62,a52,q174,a39,a32,a45,q179]};{linarith only[q182,q180,a40]}};{linarith only[q183,a31,q175,a63,a49,a61,a62,a34,a40]}}};{rcases a2 with q185|q281;{rcases a3 with q186|q189;{rcases a4 with q187|q188;{linarith only[a31,q187,a49,a37,a33,a44,a47,a32,a45,q185,q184]};{linarith only[q188,q186,a40]}};{exact cert65eb_2 a10 a11 a12 a15 a16 a17 a18 a21 a23 a26 a31 a32 a33 a34 a35 a37 a38 a40 a44 a45 a46 a47 a48 a49 a5 a50 a51 a52 a54 a55 a56 a57 a58 a6 a61 a62 a63 a64 a65 a7 q174 q184 q189}};{rcases a3 with q282|q285;{rcases a4 with q283|q284;{linarith only[a31,q283,a49,a37,a47,a52,q174,a35,a39,a32,a45,q281,q184]};{linarith only[q284,q282,a40]}};{rcases a6 with q286|q287;{linarith only[q285,a31,q286,a49,a37,a61,a62,a52,q174,a34,a36,a45,q281,a40]};{rcases a7 with q288|q311;{rcases a8 with q289|q300;{rcases a16 with q290|q295;{rcases a10 with q291|q292;{linarith only[q285,a31,a49,q291,q184,a40]};{rcases a18 with q293|q294;{linarith only[q285,a57,a31,q288,q293,a49,a33,a52,q174,a35,a32,a45,q184,a58,q290,a40]};{linarith only[q294,a31,a63,a37,q292,a35,a45,q184,a54,a40]}}};{rcases a10 with q296|q297;{linarith only[q285,a31,a49,q296,q184,a40]};{rcases a18 with q298|q299;{linarith only[q285,a57,a31,q288,q289,q298,a49,a33,a52,q174,a35,a32,a45,q184,a58,q295,a40]};{linarith only[q299,a31,a63,a37,q297,a35,a45,q184,a54,a40]}}}};{rcases a10 with q301|q302;{linarith only[q285,a31,a49,q301,q184,a40]};{rcases a16 with q303|q306;{rcases a18 with q304|q305;{linarith only[q285,a57,a31,q288,q304,a49,a33,a52,q174,a35,a32,a45,q184,a58,q303,a40]};{linarith only[q305,a59,a31,q288,q300,a49,a37,q302,a62,a45,q281,q184,a54,a40]}};{rcases a15 with q307|q310;{rcases a18 with q308|q309;{linarith only[q285,a57,a31,q288,q308,q307,a49,a33,a52,q174,a35,a32,a45,q184,a58,q306,a40]};{linarith only[q309,a59,a31,q288,q300,a49,a37,q302,a62,a45,q281,q184,a54,a40]}};{linarith only[q287,q310,a59,a31,q288,q300,a49,a37,a62,a52,q174,a32,a50,a45,a56,q184,a54,a40]}}}}};{exact cert65eb_3 a11 a12 a14 a15 a16 a17 a18 a22 a23 a24 a26 a27 a29 a30 a31 a32 a33 a35 a37 a38 a39 a40 a44 a45 a46 a47 a48 a49 a5 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a62 a63 a64 a65 a8 q174 q184 q281 q285 q287 q311}}}}}}

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem local65eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (pr:Prior .eb k l s a d o i b yy P R H T v) :
 0≤k-s+d+2*(a%2)+i:=by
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
 have half:=ne.1
 rcases half with ⟨fa,fb,fc,fd,fe,ff⟩
 by_contra! hbad
 have bad:0≤ -1-(k-s+d+2*(a%2)+i):=by clear * - hbad;omega
 refine cert65eb_4 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (mc:=((m+1)/2)) (pi:=π₀) (xr:=xr) (yr:=yr) (rA:=((R-T)%4)) (zp:=((a+e-i-m)%2)) ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
 ·clear * - h18 h3 h6;omega
 ·clear * - s4;omega
 ·clear * - h9 h5;omega
 ·clear * - u3 h13 h0;omega
 ·clear * - ;omega
 ·clear * - h20 h13;omega
 ·clear * - ;omega
 ·clear * - ne fa fb fc fd fe ff;omega
 ·clear * - ty;omega
 ·clear * - u16;omega
 ·clear * - ne fa fb fc fd fe ff;omega
 ·clear * - ;omega
 ·clear * - u18 h5;omega
 ·clear * - h18 h4 h13;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - u13 h5 h14;omega
 ·clear * - ;omega
 ·clear * - u17;omega
 ·clear * - u17;omega
 ·clear * - u17;omega
 ·clear * - fa fb fc fd fe ff ex;omega
 ·clear * - bad;omega
 ·clear * - h0;omega
 ·clear * - h0;omega
 ·clear * - u0;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - h2;omega
 ·clear * - h2;omega
 ·clear * - fa fb fc fd fe ff ex;omega
 ·clear * - ;omega
 ·clear * - h6;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - h7 h5;omega
 ·clear * - h8;omega
 ·clear * - ;omega
 ·clear * - h9 h5 h7 h6;omega
 ·clear * - h11 h13;omega
 ·clear * - h11 h13;omega
 ·clear * - ;omega
 ·clear * - u1;omega
 ·clear * - u10;omega
 ·clear * - u11;omega
 ·clear * - h19;omega
 ·clear * - u15;omega
 ·clear * - h16 h5 h6 h7;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ;omega
 ·clear * - s2;omega
 ·clear * - prev;omega
 ·clear * - h4 h3 h13;omega
 ·clear * - h4 h3 h13 h11 h0 h2;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - u19;omega
 ·clear * - tz;omega
 ·clear * - h15 h5;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
