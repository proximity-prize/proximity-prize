import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
private theorem cert65qb_0 {k l s a d o z i b yy R H T v g e m pi xr yr zz rA rB zp:ℤ}
  (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a12:0≤ -2-(k)∨0≤ (k)-(0)) (a13:0≤ -8-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(-4)) (a14:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a15:0≤ 0-(i)∨0≤ (i)-(1)) (a16:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a17:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a18:0≤ -4-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(0)) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a2:0≤ 0-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(2)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a38:0≤ H) (a39:0≤ e-H) (a4:0≤ 0-(k)∨0≤ (k)-(2)) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a43:0≤ m) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a50:0≤ o-2*d) (a51:0≤ 1+2*d-o) (a52:0≤ g) (a53:0≤ s) (a54:0≤ k+3*i+T) (a55:0≤ 4*R+pi+1-e) (a56:0≤ 4*T+pi+1) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a6:0≤ -2-(l-o)∨0≤ (l-o)-(0)) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a62:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a68:0≤ v-g+yy+1) (a7:0≤ 0-(e)∨0≤ (e)-(1)) (a70:0≤ 1-rA) (a71:0≤ v-g+yy+zz+1) (a72:0≤ v-g+yy+zz+xr-yr+1) (a73:0≤ v-g+yy+zz+rB) (a76:0≤ 1-rB) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a79:0≤ 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v) (a8:0≤ 0-(d)∨0≤ (d)-(1)) (a9:0≤ yr-xr∨0≤ yr) (q1:0≤ -2-(g-yy-rA)) (q3:0≤ (z)-(1)):False:=by
 rcases a2 with q4|q64;{rcases a3 with q5|q6;{linarith only[q3,q5,a51,a36,a66,a41,a35]};{rcases a4 with q7|q55;{rcases a5 with q8|q42;{rcases a6 with q9|q12;{rcases a7 with q10|q11;{linarith only[a62,a33,q9,q10,q7,a42,a65,a64,a41,a37,a39,a52,a34,a59,a63,a50,a72]};{linarith only[q11,a33,q9,q4,q7,a42,a45,a65,a64,a41,a37,a47,a63,a50,a71]}};{rcases a8 with q13|q26;{rcases a9 with q14|q25;{rcases a10 with q15|q18;{rcases a11 with q16|q17;{linarith only[q12,a33,q1,q16,q8,a70,a42,a58,a66,a41,a52,a47,a43,a68]};{linarith only[a33,q1,q17,q15,q13,q8,a70,a66,a41,a52,a54,a68]}};{rcases a12 with q19|q22;{rcases a13 with q20|q21;{linarith only[a33,q20,a76,a42,a49,a47,a63,a71]};{linarith only[q21,a33,q19,a49,a41,a47,a63,a73]}};{rcases a11 with q23|q24;{linarith only[q18,a33,q1,q23,q7,a70,a42,a46,a41,a54,a43,a63,a68,a71]};{linarith only[q22,q3,a60,a33,q24,q13,q8,a66,a38,a41,a54,a61,a63,a71,q14]}}}};{linarith only[a33,q1,q13,q8,a70,a46,a49,a66,a41,a52,a47,a61,a68,q25]}};{rcases a14 with q27|q41;{rcases a15 with q28|q29;{linarith only[q26,q12,q27,q28,q7,a42,a65,a64,a37,a50]};{rcases a16 with q30|q33;{rcases a11 with q31|q32;{linarith only[q26,q29,q12,a33,q1,q31,q27,a70,a42,a55,q30,a35,a52,a47,a50,a68]};{linarith only[q26,q29,a33,q32,a42,a56,q30,a41,a52,a47,a63,a50,a71]}};{rcases a17 with q34|q35|q36;{linarith only[q26,q12,q34,a64,a50]};{linarith only[q26,a33,q1,q7,a40,a70,a42,a64,q33,a38,a41,a35,a52,a47,a63,a50,q35,a71]};{rcases a11 with q37|q38;{linarith only[q26,q29,a33,q1,q37,a70,a42,a55,q33,a35,a52,a47,a50,a68]};{rcases a9 with q39|q40;{linarith only[q26,q29,a60,a33,q38,a42,q36,a64,a38,a41,a54,a61,a63,a50,a71,q39]};{linarith only[q26,q29,a33,q1,q7,a70,a42,a65,q36,a79,a64,a41,a37,a61,a50,a68,q40]}}}}}};{linarith only[q41,q26,a33,q7,a42,a65,a64,a37,a63,a50,a71]}}}};{rcases a10 with q43|q46;{rcases a11 with q44|q45;{linarith only[q6,q42,a62,a33,q1,q44,q4,a70,a42,a45,a58,a39,a52,a34,a47,a59,a63,a68,a72]};{linarith only[q6,q42,a62,a33,q45,q43,q4,q7,a42,a45,a79,a37,a39,a52,a34,a47,a59,a63,a72]}};{rcases a15 with q47|q48;{linarith only[q6,q42,q3,a62,a33,q4,q47,q7,a45,a65,a64,a41,a37,a39,a52,a47,a59,a63,a72]};{rcases a12 with q49|q50;{linarith only[q6,q42,a62,a33,q49,a40,a42,a65,a64,a38,a41,a37,a52,a59,a63,a72]};{rcases a11 with q51|q52;{linarith only[q46,q48,a33,q1,q51,a70,a42,a46,a54,a43,a68]};{rcases a9 with q53|q54;{linarith only[q48,q50,a60,a33,q52,a42,a38,a41,a54,a61,a63,a71,q53]};{linarith only[q46,q6,q42,a33,q1,q7,a70,a42,a65,a46,a64,a49,a41,a37,a54,a61,a68,q54]}}}}}}};{rcases a18 with q56|q59;{rcases a14 with q57|q58;{linarith only[q55,q56,q57,a76,a42]};{linarith only[q58,a33,a42,a78,a37]}};{rcases a9 with q60|q63;{rcases a11 with q61|q62;{linarith only[q55,q59,a33,q1,q61,a70,a42,a58,a46,a41,a34,a63,a73]};{linarith only[q59,a60,a33,q62,a38,a41,a34,a54,a61,a63,a73,q60]}};{linarith only[q55,a33,q1,a70,a42,a65,a46,a64,a49,a66,a41,a37,a34,a61,a50,a68,q63]}}}}};{rcases a3 with q65|q66;{linarith only[q64,q65,a51,a36,a66,a43,a44]};{rcases a5 with q67|q80;{rcases a6 with q68|q77;{rcases a19 with q69|q70;{linarith only[q64,a62,a33,q68,q69,a36,a42,a65,a64,a49,a41,a37,a52,a34,a59,a63,a50,a72,a44]};{rcases a8 with q71|q72;{linarith only[q3,a33,q68,q71,q67,a66,a41,a47,a43,a63,a71]};{rcases a11 with q73|q74;{linarith only[q72,a33,q1,q73,a70,a42,a65,a64,a66,a37,a52,a34,a47,a43,a50,a68]};{rcases a4 with q75|q76;{linarith only[q70,q72,a33,q74,q75,a40,a42,a41,a52,a54,a63,a50,a71]};{linarith only[q64,q76,a33,q68,q74,a36,a42,a49,a52,a34,a54,a63,a71,a44]}}}}};{rcases a14 with q78|q79;{linarith only[q64,q77,q78,q67,a36,a42,a49,a66,a43,a44]};{linarith only[q79,a33,a42,a78,a37]}}};{rcases a4 with q81|q90;{rcases a19 with q82|q85;{rcases a14 with q83|q84;{linarith only[q64,q66,q80,a62,a33,q82,q83,q81,a36,a42,a65,a64,a37,a52,a59,a43,a63,a72,a44]};{linarith only[q84,a33,q81,a42,a49,a47,a63,a71]}};{rcases a9 with q86|q89;{rcases a11 with q87|q88;{linarith only[q85,q80,a60,a33,q1,q87,a70,a42,a65,a41,a37,a52,a47,a43,a61,a63,a53,a68,a71,q86]};{linarith only[q85,a60,a33,q88,a42,a41,a34,a47,a54,a43,a61,a63,a71,q86]}};{linarith only[q66,q80,a33,q1,q81,a70,a42,a65,a64,a41,a37,a52,a34,a61,a68,q89]}}};{linarith only[q64,q90,a33,a36,a42,a78,a49,a37,a34,a63,a71,a44]}}}}

private theorem cert65qb_1 {k l s a d o z i b yy R H T v g e m mc pi xr yr zz rA rB rC zp:ℤ}
  (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a14:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a17:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a21:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (a24:0≤ -2-(yr-rC)∨0≤ (yr-rC)-(0)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ a+e-i-m∨0≤ -zp) (a27:0≤ 2-(k)∨0≤ (k)-(4)) (a28:0≤ 0-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(4)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a39:0≤ e-H) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a48:0≤ 2*mc-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a51:0≤ 1+2*d-o) (a56:0≤ 4*T+pi+1) (a57:0≤ yy) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a62:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a67:0≤ 1+2*d+i) (a68:0≤ v-g+yy+1) (a69:0≤ v-g+yy+rA) (a7:0≤ 0-(e)∨0≤ (e)-(1)) (a73:0≤ v-g+yy+zz+rB) (a74:0≤ rB) (a75:0≤ rC) (a77:0≤ 1-rC) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a9:0≤ yr-xr∨0≤ yr) (q155:0≤ (k)-(2)) (q156:0≤ a+3*i+2*m-pi) (q160:0≤ (k-2*a-2*rB)-(0)) (q168:0≤ (xr-rB)-(2)) (q91:0≤ (g-yy-rA)-(0)) (q93:0≤ (z)-(1)):False:=by
 rcases a7 with q169|q182;{rcases a24 with q170|q173;{rcases a11 with q171|q172;{linarith only[q160,q168,a62,a33,q170,q171,q169,a67,a77,a42,a46,a49,a66,a39,a34,a59,a63,a74,a73,a57]};{linarith only[q168,a62,a33,q170,q172,q169,a77,a42,a46,a56,q156,a41,a39,a34,a47,a59,a63,a73]}};{rcases a25 with q174|q181;{rcases a26 with q175|q176;{linarith only[q174,a45,q175]};{rcases a27 with q177|q178;{linarith only[q93,q174,q176,q169,q177,a41,a35,a47]};{rcases a11 with q179|q180;{linarith only[q178,a33,q179,a67,a42,a58,a46,a66,a34,a68,a57]};{linarith only[q178,q173,a33,q180,a67,a42,a46,a66,a56,q156,a41,a34,a47,a61,a75,a68,a57]}}}};{linarith only[q181,q160,q168,a33,q169,a42,a58,a49,a39,a34,a59,a63,a74,a73,a44]}}};{rcases a19 with q183|q214;{rcases a24 with q184|q198;{rcases a17 with q185|q186|q190;{linarith only[q168,a62,a33,q184,q185,q183,a67,a77,a42,a46,a64,a49,a66,a41,a34,a59,a63,a74,a73]};{rcases a21 with q187|⟨q188,q189⟩;{linarith only[q168,a62,a33,q184,q183,a67,a77,a42,a48,a64,a66,q156,a41,a34,a59,q187,a63,q186,a74,a68,a73,a57]};{linarith only[q168,a62,a33,q184,q183,a67,a77,a42,a64,a66,q156,a41,a34,a47,a59,q188,q186,a74,a68,a57]}};{rcases a28 with q191|q194;{rcases a14 with q192|q193;{linarith only[q168,a62,a33,q184,q183,q192,q191,a51,a77,a42,q190,a46,a64,a66,a56,q156,a47,a59,a63,a68,a73,a57]};{linarith only[q193,a33,a42,a78,a37]}};{rcases a21 with q195|⟨q196,q197⟩;{linarith only[q194,q168,a62,a33,q184,q183,a67,a77,a42,q190,a48,a64,a66,a56,q156,a41,a34,a59,q195,a74,a68,a57]};{linarith only[q194,a33,a67,a42,q190,a64,a66,a56,q156,a41,a34,a47,q196,a74,a68,a57]}}}};{rcases a25 with q199|q202;{rcases a11 with q200|q201;{linarith only[q182,q91,a33,q199,q200,a67,a42,a45,a58,a66,a41,a34,a47,a69,a57]};{linarith only[q182,q91,q168,a33,q199,q201,q183,a67,a42,a45,a46,a66,a56,q156,a41,a34,a47,a59,a63,a69,a73,a57]}};{rcases a17 with q203|q204|q209;{linarith only[q155,q160,q168,a33,q203,q183,a67,a58,a64,a66,a41,a34,a47,a59,a63,a73]};{rcases a5 with q205|q206;{linarith only[q202,q91,q168,a33,q183,q205,a36,a42,a64,a66,q156,a41,a34,a47,a59,q204,a74,a69,a57,a44]};{rcases a3 with q207|q208;{linarith only[q202,q155,q160,q207,a33,a67,a51,a36,a49,a66,a41,a63,a73,a44]};{linarith only[q202,q208,q91,q160,q206,q168,a33,q183,a36,a42,a64,q156,a34,a47,a59,q204,a74,a69,a57,a44]}}};{rcases a3 with q210|q211;{linarith only[q202,q155,q160,q210,a33,a67,a51,a36,a49,a66,a41,a63,a73,a44]};{rcases a10 with q212|q213;{linarith only[q211,q91,q155,a33,q212,a42,a58,q209,a64,a66,a41,a34,a47,a69,a57]};{linarith only[q213,q202,q211,q160,q168,q198,a33,q183,a36,a42,q209,a64,a66,a56,q156,a34,a59,a61,a74,a75,a68,a57,a44]}}}}}};{rcases a9 with q215|q216;{linarith only[q214,q155,q168,a60,a33,a67,a42,a65,a64,a66,a41,a37,a34,a61,a74,a68,q215,a57]};{rcases a17 with q217|q218|q231;{linarith only[q155,q160,q93,a33,q217,a67,a64,a66,a41,a34,a63,a73]};{rcases a25 with q219|q224;{rcases a27 with q220|q221;{linarith only[q214,q182,q93,q219,a40,a45,q220,a41,a47]};{rcases a11 with q222|q223;{linarith only[q221,a33,q222,a67,a42,a58,a46,a66,a34,a68,a57]};{linarith only[q221,a33,q223,a67,a42,a46,a66,a56,q156,a41,a34,a47,a61,a68,q216,a57]}}};{rcases a10 with q225|q230;{rcases a11 with q226|q229;{rcases a3 with q227|q228;{linarith only[q214,q227,a67,a40]};{linarith only[q228,q91,q155,a33,q226,a42,a58,a66,a41,a34,a47,a69,a57]}};{linarith only[q155,q160,a33,q229,q225,a42,a58,a46,a41,a34,a63,a73]}};{linarith only[q230,q224,q168,a33,a51,a40,a36,a42,a64,a66,a56,q156,a34,a47,a59,a61,q218,a74,a68,q216,a57,a44]}}};{rcases a25 with q232|q237;{rcases a27 with q233|q234;{linarith only[q214,q182,q93,q232,a40,a45,q233,a41,a47]};{rcases a11 with q235|q236;{linarith only[q234,a33,q235,a67,a42,a58,a46,a66,a34,a68,a57]};{linarith only[q234,a33,q236,a67,a42,a46,a66,a56,q156,a41,a34,a47,a61,a68,q216,a57]}}};{rcases a10 with q238|q239;{linarith only[q160,a33,q238,a42,a58,q231,a64,a66,a41,a34,a47,a63,a73]};{linarith only[q239,q237,q168,a33,a51,a40,a36,a42,q231,a64,a66,a56,q156,a34,a47,a59,a61,a74,a68,q216,a57,a44]}}}}}}

private theorem cert65qb_2 {k l s a d o z i b yy R H T v g e m pi xr yr zz rA rB rC zp:ℤ}
  (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a15:0≤ 0-(i)∨0≤ (i)-(1)) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a24:0≤ -2-(yr-rC)∨0≤ (yr-rC)-(0)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ a+e-i-m∨0≤ -zp) (a27:0≤ 2-(k)∨0≤ (k)-(4)) (a28:0≤ 0-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(4)) (a29:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a30:0≤ 2-(R-T)∨0≤ (R-T)-(4)) (a31:0≤ 0-(rA)∨0≤ (rA)-(1)) (a32:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a38:0≤ H) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a50:0≤ o-2*d) (a51:0≤ 1+2*d-o) (a54:0≤ k+3*i+T) (a56:0≤ 4*T+pi+1) (a57:0≤ yy) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a67:0≤ 1+2*d+i) (a68:0≤ v-g+yy+1) (a69:0≤ v-g+yy+rA) (a70:0≤ 1-rA) (a73:0≤ v-g+yy+zz+rB) (a74:0≤ rB) (a75:0≤ rC) (a76:0≤ 1-rB) (a77:0≤ 1-rC) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a79:0≤ 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v) (a8:0≤ 0-(d)∨0≤ (d)-(1)) (a9:0≤ yr-xr∨0≤ yr) (q155:0≤ (k)-(2)) (q240:0≤ 4*i-e+4*m-pi) (q244:0≤ (k-2*a-2*rB)-(0)) (q252:0≤ (xr-rB)-(2)) (q288:0≤ (e)-(1)) (q91:0≤ (g-yy-rA)-(0)) (q93:0≤ (z)-(1)):False:=by
 rcases a19 with q289|q347;{rcases a24 with q290|q293;{rcases a9 with q291|q292;{linarith only[q252,q290,a77,a74,q291]};{linarith only[q290,a77,q292]}};{rcases a10 with q294|q307;{rcases a27 with q295|q304;{rcases a25 with q296|q299;{rcases a11 with q297|q298;{linarith only[q288,q91,a33,q296,q297,a51,a42,a45,a58,q295,a66,a41,a47,a69,a57]};{linarith only[q288,q91,q244,a33,q296,q298,q294,a67,a45,a58,a46,q295,a66,a41,a47,a63,a69,a73,a57]}};{rcases a11 with q300|q303;{rcases a3 with q301|q302;{linarith only[q299,q155,q244,q301,a33,q300,a67,a51,a36,a58,a66,a41,a63,a73,a57,a44]};{linarith only[q302,q91,q155,a33,q300,a42,a58,a66,a41,a34,a47,a69,a57]}};{linarith only[q155,q244,a33,q303,q294,a42,a58,a46,a41,a34,a63,a73]}}};{rcases a11 with q305|q306;{linarith only[q304,a33,q305,a67,a42,a58,a46,a66,a34,a68,a57]};{linarith only[q91,q304,a33,q306,q294,a67,a42,a58,a46,a49,a66,a34,a69,a57]}}};{rcases a15 with q308|q329;{rcases a27 with q309|q310;{linarith only[q307,q252,q93,q289,q308,q309,a41,a54,a59,a74]};{rcases a28 with q311|q320;{rcases a3 with q312|q313;{linarith only[q312,q308,a67]};{rcases a29 with q314|q319;{rcases a5 with q315|q318;{rcases a8 with q316|q317;{linarith only[q310,q316,q308,q311,q315,a76,a66]};{linarith only[q307,q317,q91,q293,a33,q311,a76,a42,a65,a79,a64,a37,a34,a61,a50,a75,a68,a69,a57]}};{linarith only[q307,q313,q318,q293,a33,q314,q311,a70,a76,a42,a65,a78,a79,a64,a37,a34,a61,a75,a68]}};{linarith only[q313,q319,q252,q293,a33,q289,q311,a76,a42,a65,a64,a66,a37,a34,a59,a61,a75,a68,a69,a57]}}};{rcases a11 with q321|q322;{linarith only[q320,a33,q321,a67,a58,a46,a66,a41,a34,a74,a68,a57]};{rcases a5 with q323|q326;{rcases a8 with q324|q325;{linarith only[q93,q324,q308,q323,a66,a41]};{linarith only[q325,q293,a33,q322,a42,a79,a37,a34,a61,a50,a75]}};{rcases a3 with q327|q328;{linarith only[q327,q308,a67]};{linarith only[q328,q326,q293,a33,q322,a42,a79,a37,a34,a61,a75]}}}}}};{rcases a11 with q330|q331;{linarith only[q329,q155,a33,q330,a51,a42,a58,a46,a66,a41,a68,a57]};{rcases a30 with q332|q333;{linarith only[q329,q155,a33,q331,a51,a42,a58,a46,q332,a49,a66,a41,a68,a57]};{rcases a27 with q334|q335;{linarith only[q333,q293,a33,q331,a51,a36,a42,q334,a66,a41,a35,a54,a61,a75,a68,a57]};{rcases a29 with q336|q337;{linarith only[q329,q335,q293,a33,q336,a70,a42,a46,a49,a41,a47,a61,a75,a68]};{rcases a31 with q338|q339;{linarith only[q329,q293,a33,q338,a51,a42,a46,a49,a66,a41,a47,a61,a75,a69,a57]};{rcases a3 with q340|q341;{linarith only[q93,q340,a51,a40,a66,a38,a41]};{rcases a32 with q342|⟨q343,q344⟩|⟨q345,q346⟩;{linarith only[q288,q342]};{linarith only[q337,q339,q343,a57]};{linarith only[q341,q329,q293,a33,q331,a42,a79,a37,a61,q346,a75]}}}}}}}}}}};{rcases a9 with q348|q349;{linarith only[q347,q155,q252,a60,a33,a67,a42,a65,a64,a66,a41,a37,a34,a61,a74,a68,q348,a57]};{rcases a10 with q350|q355;{rcases a11 with q351|q354;{rcases a3 with q352|q353;{linarith only[q347,q352,a67,a40]};{linarith only[q353,q91,q155,a33,q351,a42,a58,a66,a41,a34,a47,a69,a57]}};{linarith only[q155,q244,a33,q354,q350,a42,a58,a46,a41,a34,a63,a73]}};{rcases a28 with q356|q373;{rcases a27 with q357|q360;{rcases a11 with q358|q359;{linarith only[q355,q244,a33,q358,a67,a42,a79,q357,a66,a41,a37,a54,a63,a73,a57]};{linarith only[q347,q355,q244,q93,a33,q359,a40,q357,a41,a54,a61,a63,a73,q349]}};{rcases a26 with q361|q362;{linarith only[q355,q360,q244,a33,a51,a36,a42,a49,a66,a56,q240,q361,a34,a61,a74,a68,q349,a57]};{rcases a25 with q363|q372;{rcases a3 with q364|q365;{linarith only[q347,q364,a67,a40]};{rcases a5 with q366|q369;{rcases a8 with q367|q368;{linarith only[q347,q360,q367,q356,q366,a40,a76,a66]};{linarith only[q355,q368,q91,a33,q356,a76,a42,a65,a79,a64,a37,a34,a61,a50,a68,a69,q349,a57]}};{rcases a11 with q370|q371;{linarith only[q355,q365,q288,q369,a33,q363,q370,q362,a42,a79,a46,a41,a37,a34,a47,a68,a57]};{linarith only[q365,q369,a33,q371,a42,a79,a37,a34,a61,q349]}}}};{linarith only[q355,q372,q360,q244,a33,a51,a36,a42,a49,a66,a56,q240,a34,a61,a74,a68,q349,a57,a44]}}}};{rcases a11 with q374|q375;{linarith only[q373,a33,q374,a67,a58,a46,a66,a41,a34,a74,a68,a57]};{rcases a5 with q376|q379;{rcases a8 with q377|q378;{linarith only[q347,q93,q377,q376,a40,a66,a41]};{linarith only[q378,a33,q375,a42,a79,a37,a34,a61,a50,q349]}};{rcases a3 with q380|q381;{linarith only[q347,q380,a67,a40]};{linarith only[q381,q379,a33,q375,a42,a79,a37,a34,a61,q349]}}}}}}}

private theorem cert65qb_3 {k l s a d o z i b yy R H T v g e m mc pi xr yr zz rA rB rC zp:ℤ}
  (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a14:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a15:0≤ 0-(i)∨0≤ (i)-(1)) (a16:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a17:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a18:0≤ -4-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(0)) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a21:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (a23:0≤ 0-(xr-rB)∨0≤ (xr-rB)-(2)) (a24:0≤ -2-(yr-rC)∨0≤ (yr-rC)-(0)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ a+e-i-m∨0≤ -zp) (a27:0≤ 2-(k)∨0≤ (k)-(4)) (a28:0≤ 0-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(4)) (a29:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a30:0≤ 2-(R-T)∨0≤ (R-T)-(4)) (a31:0≤ 0-(rA)∨0≤ (rA)-(1)) (a32:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a38:0≤ H) (a39:0≤ e-H) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a48:0≤ 2*mc-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a50:0≤ o-2*d) (a51:0≤ 1+2*d-o) (a54:0≤ k+3*i+T) (a56:0≤ 4*T+pi+1) (a57:0≤ yy) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a62:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a67:0≤ 1+2*d+i) (a68:0≤ v-g+yy+1) (a69:0≤ v-g+yy+rA) (a7:0≤ 0-(e)∨0≤ (e)-(1)) (a70:0≤ 1-rA) (a73:0≤ v-g+yy+zz+rB) (a74:0≤ rB) (a75:0≤ rC) (a76:0≤ 1-rB) (a77:0≤ 1-rC) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a79:0≤ 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v) (a8:0≤ 0-(d)∨0≤ (d)-(1)) (a9:0≤ yr-xr∨0≤ yr) (q155:0≤ (k)-(2)) (q91:0≤ (g-yy-rA)-(0)) (q93:0≤ (z)-(1)):False:=by
 rcases a16 with q156|q240;{rcases a18 with q157|q160;{rcases a14 with q158|q159;{linarith only[q155,q157,q158,a76,a42]};{linarith only[q159,a33,a42,a78,a37]}};{rcases a23 with q161|q168;{rcases a9 with q162|q165;{rcases a11 with q163|q164;{linarith only[q155,q160,q93,a60,a33,q163,q161,a67,a66,a38,a41,a34,a63,a73,a57]};{linarith only[q155,q160,a60,a33,q164,a42,a56,a38,q156,a41,a34,a47,a61,a63,a73,q162]}};{rcases a11 with q166|q167;{linarith only[q155,q160,q93,a60,a33,q166,q161,a67,a66,a38,a41,a34,a63,a73,a57]};{linarith only[q160,q93,a60,a33,q167,q161,a56,a38,q156,a41,a34,a47,a61,a63,a73,q165]}}};{exact cert65qb_1 a10 a11 a14 a17 a19 a21 a24 a25 a26 a27 a28 a3 a33 a34 a35 a36 a37 a39 a40 a41 a42 a44 a45 a46 a47 a48 a49 a5 a51 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a7 a73 a74 a75 a77 a78 a9 q155 q156 q160 q168 q91 q93}}};{rcases a18 with q241|q244;{rcases a14 with q242|q243;{linarith only[q155,q241,q242,a76,a42]};{linarith only[q243,a33,a42,a78,a37]}};{rcases a23 with q245|q252;{rcases a9 with q246|q249;{rcases a11 with q247|q248;{linarith only[q155,q244,q93,a60,a33,q247,q245,a67,a66,a38,a41,a34,a63,a73,a57]};{linarith only[q244,a60,a33,q248,a38,a41,a34,a54,a61,a63,a73,q246]}};{rcases a11 with q250|q251;{linarith only[q155,q244,q93,a60,a33,q250,q245,a67,a66,a38,a41,a34,a63,a73,a57]};{linarith only[q244,q93,a60,a33,q251,q245,a67,a66,a38,a41,a34,a54,a61,a63,a68,a73,q249,a57]}}};{rcases a7 with q253|q288;{rcases a24 with q254|q257;{rcases a9 with q255|q256;{linarith only[q252,q254,a77,a74,q255]};{linarith only[q254,a77,q256]}};{rcases a14 with q258|q287;{rcases a10 with q259|q266;{rcases a25 with q260|q265;{rcases a11 with q261|q264;{rcases a3 with q262|q263;{linarith only[q262,q253,a67,a35]};{linarith only[q263,q91,q155,a33,q261,a42,a58,a66,a41,a34,a47,a69,a57]}};{linarith only[q244,q252,a33,q260,q264,q259,a42,a45,a58,a46,a41,a39,a34,a47,a59,a63,a73]}};{linarith only[q265,q252,a33,q258,q253,a42,a58,a49,a39,a34,a59,a63,a74,a73,a44]}};{rcases a27 with q267|q268;{linarith only[q266,q252,q93,q253,q267,a41,a39,a35,a54,a59,a74]};{rcases a28 with q269|q278;{rcases a5 with q270|q275;{rcases a11 with q271|q272;{linarith only[q266,q91,q268,a33,q271,q270,a42,a79,a66,a41,a37,a34,a69,a57]};{rcases a8 with q273|q274;{linarith only[q268,q273,q253,q269,q270,a76,a66,a35]};{linarith only[q274,q257,a33,q272,a42,a79,a37,a34,a61,a50,a75]}}};{rcases a3 with q276|q277;{linarith only[q276,q253,a67,a35]};{linarith only[q266,q277,q275,q252,a33,q258,q253,q269,a76,a42,a65,a79,a64,a37,a39,a35,a59]}}};{rcases a11 with q279|q280;{linarith only[q278,a33,q279,a67,a58,a46,a66,a41,a34,a74,a68,a57]};{rcases a5 with q281|q284;{rcases a8 with q282|q283;{linarith only[q93,q282,q253,q281,a66,a41,a35]};{linarith only[q283,q257,a33,q280,a42,a79,a37,a34,a61,a50,a75]}};{rcases a3 with q285|q286;{linarith only[q285,q253,a67,a35]};{linarith only[q286,q284,q257,a33,q280,a42,a79,a37,a34,a61,a75]}}}}}}};{linarith only[q287,a33,a42,a78,a37]}}};{exact cert65qb_2 a10 a11 a15 a19 a24 a25 a26 a27 a28 a29 a3 a30 a31 a32 a33 a34 a35 a36 a37 a38 a40 a41 a42 a44 a45 a46 a47 a49 a5 a50 a51 a54 a56 a57 a58 a59 a60 a61 a63 a64 a65 a66 a67 a68 a69 a70 a73 a74 a75 a76 a77 a78 a79 a8 a9 q155 q240 q244 q252 q288 q91 q93}}}}

private theorem cert65qb_4 {k l s a d o z i b yy R H T v g e m mc pi xr yr zz rA rB rC zp:ℤ}
  (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a12:0≤ -2-(k)∨0≤ (k)-(0)) (a13:0≤ -8-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(-4)) (a14:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a15:0≤ 0-(i)∨0≤ (i)-(1)) (a16:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a17:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a18:0≤ -4-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(0)) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a20:0≤ 0-(o-z+R-rB)∨0≤ (o-z+R-rB)-(2)) (a21:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (a22:0≤ -2-(o-z+R-rB)∨0≤ (o-z+R-rB)-(0)) (a23:0≤ 0-(xr-rB)∨0≤ (xr-rB)-(2)) (a24:0≤ -2-(yr-rC)∨0≤ (yr-rC)-(0)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ a+e-i-m∨0≤ -zp) (a27:0≤ 2-(k)∨0≤ (k)-(4)) (a28:0≤ 0-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(4)) (a29:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a30:0≤ 2-(R-T)∨0≤ (R-T)-(4)) (a31:0≤ 0-(rA)∨0≤ (rA)-(1)) (a32:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a38:0≤ H) (a39:0≤ e-H) (a4:0≤ 0-(k)∨0≤ (k)-(2)) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a43:0≤ m) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a48:0≤ 2*mc-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a50:0≤ o-2*d) (a51:0≤ 1+2*d-o) (a52:0≤ g) (a53:0≤ s) (a54:0≤ k+3*i+T) (a55:0≤ 4*R+pi+1-e) (a56:0≤ 4*T+pi+1) (a57:0≤ yy) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a6:0≤ -2-(l-o)∨0≤ (l-o)-(0)) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a62:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a67:0≤ 1+2*d+i) (a68:0≤ v-g+yy+1) (a69:0≤ v-g+yy+rA) (a7:0≤ 0-(e)∨0≤ (e)-(1)) (a70:0≤ 1-rA) (a71:0≤ v-g+yy+zz+1) (a72:0≤ v-g+yy+zz+xr-yr+1) (a73:0≤ v-g+yy+zz+rB) (a74:0≤ rB) (a75:0≤ rC) (a76:0≤ 1-rB) (a77:0≤ 1-rC) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a79:0≤ 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v) (a8:0≤ 0-(d)∨0≤ (d)-(1)) (a9:0≤ yr-xr∨0≤ yr) (q91:0≤ (g-yy-rA)-(0)) (q93:0≤ (z)-(1)):False:=by
 rcases a4 with q94|q155;{rcases a6 with q95|q108;{rcases a19 with q96|q97;{linarith only[a62,a33,q95,q96,q94,a42,a65,a64,a41,a37,a52,a34,a59,a63,a50,a72]};{rcases a10 with q98|q101;{rcases a11 with q99|q100;{linarith only[q91,a33,q95,q99,a42,a41,a34,a47,a43,a63,a69,a71,a57]};{linarith only[q91,a33,q95,q100,q98,a42,a41,a52,a34,a47,a43,a63,a69,a71,a57]}};{rcases a20 with q102|q103;{linarith only[q101,a33,q95,q102,a76,a42,a41,a34,a54,a63,a71]};{rcases a11 with q104|q105;{linarith only[q101,q103,a33,q104,a41,a34,a54,a63,a73,a57]};{rcases a9 with q106|q107;{linarith only[q97,a60,a33,q105,a42,a41,a34,a47,a54,a43,a61,a63,a71,q106]};{linarith only[q101,q103,a33,q105,q94,a42,a79,a41,a37,a54,a61,a63,a50,a74,a73,q107]}}}}}};{rcases a15 with q109|q110;{linarith only[q108,q93,q109,q94,a65,a64,a66,a37,a53]};{rcases a16 with q111|q140;{rcases a17 with q112|q113|q123;{linarith only[q110,a33,q112,a51,a42,a64,a66,a41,a47,a43,a63,a71]};{rcases a21 with q114|⟨q119,q120⟩;{rcases a11 with q115|q116;{linarith only[q91,q110,a33,q115,a51,a42,a49,a66,a41,a47,a43,a69,a57]};{rcases a13 with q117|q118;{linarith only[a33,q117,a76,a42,a49,a47,a63,a71]};{linarith only[q110,q118,a33,q116,a42,a48,a49,a56,q111,a41,a54,q114,a63,a73]}}};{rcases a12 with q121|q122;{linarith only[q91,q110,a62,a33,q121,a51,a40,a42,a49,a66,a41,a47,a59,q119,a63,a69,a72,a57]};{linarith only[q110,q122,a33,a51,a42,a64,a66,q111,a41,a47,q119,q113,a68,a57]}}};{rcases a10 with q124|q125;{linarith only[q91,q110,a33,q124,a51,a42,q123,a64,a49,a66,a41,a47,a43,a69,a57]};{rcases a9 with q126|q139;{rcases a22 with q127|q132;{rcases a12 with q128|q129;{linarith only[q125,q128,q127,a51,a40,a76,a42,a66,a38,a41,a54]};{rcases a11 with q130|q131;{linarith only[q125,q110,a33,q130,a51,a42,a66,a56,q111,a41,a47,a63,a71,a57]};{linarith only[q110,q129,a60,a33,q131,a42,a56,a38,q111,a41,a47,a61,a63,a71,q126]}}};{rcases a12 with q133|q136;{rcases a13 with q134|q135;{linarith only[a33,q134,a76,a42,a49,a47,a63,a71]};{linarith only[q135,a33,q133,a49,a41,a47,a63,a73]}};{rcases a11 with q137|q138;{linarith only[q125,q110,q136,q132,a33,q137,a42,a56,q111,a41,a47,a63,a73,a57]};{linarith only[q110,q136,a60,a33,q138,a42,a56,a38,q111,a41,a47,a61,a63,a71,q126]}}}};{linarith only[q125,q110,a33,a51,a42,q123,a64,a66,a56,q111,a41,a47,a61,a68,q139,a57]}}}};{rcases a9 with q141|q148;{rcases a12 with q142|q145;{rcases a13 with q143|q144;{linarith only[a33,q143,a76,a42,a49,a47,a63,a71]};{linarith only[q144,a33,q142,a49,a41,a47,a63,a73]}};{rcases a11 with q146|q147;{linarith only[q110,q145,a60,a33,q146,a51,a42,a66,a38,a41,a61,a68,q141,a57]};{linarith only[q110,q145,a60,a33,q147,a42,a38,a41,a54,a61,a63,a71,q141]}}};{rcases a12 with q149|q150;{linarith only[q91,a33,q149,a51,a40,a42,a49,a66,a55,q140,a41,a35,a47,a59,a63,a69,a72,q148,a57]};{rcases a23 with q151|q152;{linarith only[q110,q150,a60,a33,q151,a51,a76,a42,a49,a66,a38,a41,a47,a61,a68,q148,a57]};{rcases a18 with q153|q154;{linarith only[q91,q110,q152,a33,q153,q94,a51,a40,a42,a58,a49,a66,a47,a59,a69,a57]};{linarith only[q154,q93,q94,a41,a74]}}}}}}}};{exact cert65qb_3 a10 a11 a14 a15 a16 a17 a18 a19 a21 a23 a24 a25 a26 a27 a28 a29 a3 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a44 a45 a46 a47 a48 a49 a5 a50 a51 a54 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a7 a70 a73 a74 a75 a76 a77 a78 a79 a8 a9 q155 q91 q93}

private theorem cert65qb_5 {k l s a d o z i b yy R H T v g e m mc pi xr yr zz rA rB rC zp:ℤ}
  (a0:0≤ -2-(g-yy-rA)∨0≤ (g-yy-rA)-(0)) (a1:0≤ 0-(z)∨0≤ (z)-(1)) (a10:0≤ 0-(R-T)∨0≤ (R-T)-(2)) (a11:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*g-2*T) (a12:0≤ -2-(k)∨0≤ (k)-(0)) (a13:0≤ -8-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(-4)) (a14:0≤ 0-(a-z)∨0≤ (a-z)-(2)) (a15:0≤ 0-(i)∨0≤ (i)-(1)) (a16:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi) (a17:0≤ -s∨0≤ pi-4*yy-4*s∨0≤ 2*d-o-4*T-4*s) (a18:0≤ -4-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(0)) (a19:0≤ 0-(H)∨0≤ (H)-(1)) (a2:0≤ 0-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(2)) (a20:0≤ 0-(o-z+R-rB)∨0≤ (o-z+R-rB)-(2)) (a21:0≤ o+2*g-m-mc∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R) (a22:0≤ -2-(o-z+R-rB)∨0≤ (o-z+R-rB)-(0)) (a23:0≤ 0-(xr-rB)∨0≤ (xr-rB)-(2)) (a24:0≤ -2-(yr-rC)∨0≤ (yr-rC)-(0)) (a25:0≤ -2-(a+e-i-m-zp)∨0≤ (a+e-i-m-zp)-(0)) (a26:0≤ a+e-i-m∨0≤ -zp) (a27:0≤ 2-(k)∨0≤ (k)-(4)) (a28:0≤ 0-(k-2*a-2*rB)∨0≤ (k-2*a-2*rB)-(4)) (a29:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2)) (a3:0≤ -1-(d)∨0≤ (d)-(0)) (a30:0≤ 2-(R-T)∨0≤ (R-T)-(4)) (a31:0≤ 0-(rA)∨0≤ (rA)-(1)) (a32:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ g-1∧0≤ o-2*d-1) (a33:0≤ -1-(k-l+o-2*z+5*i+2*yy-R+v)) (a34:0≤ i) (a35:0≤ e-i) (a36:0≤ 1-e) (a37:0≤ b) (a38:0≤ H) (a39:0≤ e-H) (a4:0≤ 0-(k)∨0≤ (k)-(2)) (a40:0≤ 1-H-i) (a41:0≤ a-z) (a42:0≤ 1-z) (a43:0≤ m) (a44:0≤ zp) (a45:0≤ 1-zp) (a46:0≤ 2*o+4*g-m) (a47:0≤ k+2*i-m) (a48:0≤ 2*mc-m) (a49:0≤ 3*m+4*i-2*l) (a5:0≤ 0-(o-2*d)∨0≤ (o-2*d)-(1)) (a50:0≤ o-2*d) (a51:0≤ 1+2*d-o) (a52:0≤ g) (a53:0≤ s) (a54:0≤ k+3*i+T) (a55:0≤ 4*R+pi+1-e) (a56:0≤ 4*T+pi+1) (a57:0≤ yy) (a58:0≤ 2*a+4*R+2*i+m) (a59:0≤ k+4*H-2*a-4*R-2*xr) (a6:0≤ -2-(l-o)∨0≤ (l-o)-(0)) (a60:0≤ -(k+4*H-2*a-4*R-2*xr)) (a61:0≤ o+2*g-l-2*a-4*R-2*yr) (a62:0≤ -(o+2*g-l-2*a-4*R-2*yr)) (a63:0≤ o+g+yy-a-R-zz) (a64:0≤ 2*s-o-l) (a65:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (a66:0≤ 3*o-2*d-a+i) (a67:0≤ 1+2*d+i) (a68:0≤ v-g+yy+1) (a69:0≤ v-g+yy+rA) (a7:0≤ 0-(e)∨0≤ (e)-(1)) (a70:0≤ 1-rA) (a71:0≤ v-g+yy+zz+1) (a72:0≤ v-g+yy+zz+xr-yr+1) (a73:0≤ v-g+yy+zz+rB) (a74:0≤ rB) (a75:0≤ rC) (a76:0≤ 1-rB) (a77:0≤ 1-rC) (a78:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v) (a79:0≤ 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v) (a8:0≤ 0-(d)∨0≤ (d)-(1)) (a9:0≤ yr-xr∨0≤ yr):False:=by
 rcases a0 with q1|q91;{rcases a1 with q2|q3;{linarith only[a33,q2,a78,a41,a37]};{exact cert65qb_0 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a2 a3 a33 a34 a35 a36 a37 a38 a39 a4 a40 a41 a42 a43 a44 a45 a46 a47 a49 a5 a50 a51 a52 a53 a54 a55 a56 a58 a59 a6 a60 a61 a62 a63 a64 a65 a66 a68 a7 a70 a71 a72 a73 a76 a78 a79 a8 a9 q1 q3}};{rcases a1 with q92|q93;{linarith only[a33,q92,a78,a41,a37]};{exact cert65qb_4 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a3 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a4 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a5 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a6 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a7 a70 a71 a72 a73 a74 a75 a76 a77 a78 a79 a8 a9 q91 q93}}

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem local65qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (pr:Prior .qb k l s a d o i b yy P R H T v) :
 0≤k-l+o-2*(a%2)+5*i+2*yy-R+v:=by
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
 have px63:=r63qb r pr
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
 have gpay:=ne.2.2
 rcases gpay with ⟨ga,gb⟩
 by_contra! hbad
 have bad:0≤ -1-(k-l+o-2*(a%2)+5*i+2*yy-R+v):=by clear * - hbad;omega
 refine cert65qb_5 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (mc:=((m+1)/2)) (pi:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (rA:=((g-yy)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) (zp:=((a+e-i-m)%2)) ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - u19;omega
 ·clear * - u17;omega
 ·clear * - ne ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - h18 h3 h6;omega
 ·clear * - h20 h13;omega
 ·clear * - ne ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ne eu op;omega
 ·clear * - h15 h5;omega
 ·clear * - ne eu op;omega
 ·clear * - ne;omega
 ·clear * - ne;omega
 ·clear * - ;omega
 ·clear * - h1 h6 h0 h2;omega
 ·clear * - u17;omega
 ·clear * - ne ex;omega
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - u3 h13 h0;omega
 ·clear * - bad;omega
 ·clear * - h0;omega
 ·clear * - h0;omega
 ·clear * - h0;omega
 ·clear * - u0;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - u17;omega
 ·clear * - u7 u8 u9;omega
 ·clear * - h2;omega
 ·clear * - ;omega
 ·clear * - h6;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - h7 h5;omega
 ·clear * - h8;omega
 ·clear * - ;omega
 ·clear * - h9 h5 h7 h6;omega
 ·clear * - ;omega
 ·clear * - h11 h13;omega
 ·clear * - h11 h13;omega
 ·clear * - u1;omega
 ·clear * - u5;omega
 ·clear * - u10;omega
 ·clear * - u11;omega
 ·clear * - h19;omega
 ·clear * - u15;omega
 ·clear * - h16 h5 h6 h7;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - s2;omega
 ·clear * - prev;omega
 ·clear * - h4 h3 h13;omega
 ·clear * - h4 h3 h13 h11 h0 h2;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - ga gb;omega
 ·clear * - ga gb;omega
 ·clear * - ga gb;omega
 ·clear * - ne;omega
 ·clear * - ne;omega
 ·clear * - ne;omega
 ·clear * - ne;omega
 ·clear * - px;omega
 ·clear * - px63;omega
 ·clear * - ;omega
 ·clear * - ty;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
