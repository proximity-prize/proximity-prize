import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionQa71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQa71
section ProofsCompanionQb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDwb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<= i)
 (b1:0<= -i+e)
 (d4:0<= 1-e)
 (y:0<= H)
 (t:0<= 1-i-H)
 (P:0<= a)
 (a8:0<= a-z)
 (E:0<= z)
 (e1:0<= 1-z)
 (b8:0<= m)
 (b2:bZAT o g m)
 (d6:0<= k+2*i-m)
 (Q:0<= -2*d+o)
 (b9:0<= 1+2*d-o)
 (u:bZDN a d o i)
 (a3:0<= g)
 (a5:0<= yy)
 (j:0<= -l+2*s-o)
 (A:0<= k+3*i+T)
 (d8:bZAh T π₀)
 (c2:bZEO a i π₀ e m d o)
 (r:bZm l i m)
 (e5:bZAK a i R m)
 (n:bZd b m k i)
 (V:bZq k a R H xr)
 (K:bZj k a R H xr)
 (G:bZl l a o R g yr)
 (D:bZh l a o R g yr)
 (d5:bZAs a o R T g uu)
 (d0:bZBJ a o R T g uu)
 (d9:0<= a-o-yy+R-g+zz)
 (h:bZF3 a o yy R g zz)
 (w:bZAR xr yr)
 (b3:bZ2 yr uu zz)
 (d2:0<= 1+yy+v-g)
 (F:bZFx yy v g zz)
 (I:bZFv yy v g xr yr zz)
 (J:0<= k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:bZAY R T)
 (a6:bZH s)
 (c6:bZAB d)
 (c7:bZH yr)
 (old62:0<= 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ucd:bZZ s)
 (uei:bZAA R T)
 (ufF:0<= (0)-(R-1*T+xr+uu)\/0<= (R-1*T+xr+uu)-(2))
 (udP:0<= (-2)-(k-1*xr-1*uu)\/0<= (k-1*xr-1*uu)-(0))
 (plusde:bZPB s l o)
 (plusintD2:bZBZ d)
 (ub1:bZO b a k R)
 (uds:0<= -k\/0<= k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! bad62;rcases plusde with plusde|plusde;obtain ubd|ubd:=ubd;obtain c6|c6:=c6;clear*-G I J K P a8 b2 b8 b9 bad62 c6 d6 h old62 ubd plusde u y;lia;clear*-G I J K a3 a8 b0 b8 bad62 c6 d6 h j old62 ubd plusde u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-G I K P a8 b2 b8 bad62 d6 e5 h j ucp ubn ubd plusde t u;lia;obtain ufF|ufF:=ufF;clear*-G I K P a8 b8 b9 bad62 d5 d6 h j ud9 ucp ubn ubd ufF plusde t;lia;clear*-G I K P a8 b9 bad62 d0 d6 e5 h j ud9 ucp ubn ubd ufF plusde t;lia;obtain ubd|ubd:=ubd;obtain a6|a6:=a6;obtain c6|c6:=c6;clear*-J P a8 b9 bad62 c6 old62 ubd plusde u y;lia;clear*-G I J K a3 a6 a8 b0 b8 bad62 c6 d6 h j old62 ubd u y;lia;obtain c6|c6:=c6;clear*-J P a8 b9 bad62 c6 old62 ubd plusde u y;lia;obtain uds|uds:=uds;clear*-G I J K a3 a6 a8 b0 bad62 d6 e1 h old62 ubd plusde uds r;lia;rcases w with w|w;obtain b3|b3:=b3;clear*-A D F J V a8 b0 b3 bad62 d5 h ubd plusde uds w y;lia;clear*-D V a5 b0 b3 bad62 c6 d2 d9 e1 ubd plusde uds w y;lia;obtain b3|b3:=b3
 clear*-A D J b0 b3 bad62 d5 ubd u w y;lia;clear*-D J a5 b0 b3 b9 bad62 d2 d6 d9 e1 ubd plusde uds r u w y;lia;rcases w with w|w;obtain ufF|ufF:=ufF;rcases W with W|W;obtain udP|udP:=udP;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b2 b8 bad62 d5 d6 h j ucp ubn ubd ufF t u;lia;obtain b3|b3:=b3;obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-A D J K b3 bad62 d5 d6 ubd udP ub1 r u y;lia;clear*-ucp ub3 plusintD2 ub1 u;lia;clear*-D V W a3 a6 b2 b3 b8 d5 d6 ub3 ufF plusde ub1 y;lia;clear*-D V a3 a6 b3 d5 ucp ub3 ufF udP plusde plusintD2 ub1 u y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D W a3 a6 b3 d5 plusde ub1;lia;clear*-A D I K Q a3 b3 bad62 d5 e1 h ubn ubd ufF udP plusde plusintD2 t;lia;obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-J bad62 e1 old62 ubd plusde ub1 y;lia
 clear*-ucp ub3 plusintD2 ub1 u;lia;clear*-D V a5 a6 b2 b3 d5 d6 d9 e5 ub3 ufF plusde ub1 y;lia;clear*-D V a5 a6 b3 d5 d9 ucp ub3 ufF plusde plusintD2 ub1 u w y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D a5 a6 b3 d9 plusde ub1;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-I K Q a3 a5 b3 bad62 d5 d6 e1 n ubn ubd ufF plusde plusintD2 r t;lia;clear*-D Q a3 a5 b3 bad62 d2 d9 e1 n ubn ubd plusde plusintD2 r y;lia;obtain b3|b3:=b3;clear*-D I W a8 b3 b8 b9 bad62 d5 d6 e1 h ucp ubn ubd ufF plusde u y;lia;obtain c6|c6:=c6;clear*-D I a5 a8 b3 b8 b9 bad62 c6 d5 d6 d9 ucp ubn ubd ufF plusde u y;lia;clear*-D I K a5 b3 b9 bad62 c6 d5 d6 d9 e1 ucp ubn ubd ufF plusde r t u;lia;obtain a6|a6:=a6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-G I K P W a6 a8 b2 b8 bad62 d5 d6 h j ucp ubn ubd udP t u;lia;clear*-G I K W a6 a8 b9 bad62 d5 h j old62 ud9 ucp ubn ubd udP t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 bad62 c6 d5 old62 ubn ubd ufF plusde u w y;lia
 obtain b3|b3:=b3;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-D F I V W a3 a6 b3 bad62 d5 e1 h ucp ubn ubd udP plusde u y;lia;clear*-D I W b3 b9 bad62 c6 d5 e1 h ucp ubn ubd ufF udP plusde u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-D F I V W a3 a5 a6 b3 bad62 d5 d9 e1 ucp ubn ubd udP plusde u y;lia;clear*-D I W a5 b3 b9 bad62 c6 d5 d9 e1 ucp ubn ubd ufF udP plusde u y;lia;obtain a6|a6:=a6;obtain c2|c2|c2:=c2;clear*-G I K P W a6 a8 b2 b8 b9 bad62 c2 d8 h old62 ubn ubd t;lia;clear*-A G I K P W a6 a8 b1 b2 b9 bad62 c2 d8 h j ud9 ubn ubd t;lia;clear*-G I K P W a6 a8 b2 b9 bad62 c2 d6 d8 h j old62 ud9 ubn ubd t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 bad62 c6 d5 old62 ubn ubd ufF plusde u w y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain plusintD2|plusintD2:=plusintD2;clear*-A D V W a6 a8 bad62 old62 ucr ucp ub3 ubn plusde plusintD2 w y;lia
 obtain uei|uei:=uei;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;clear*-A D I K Q W a3 a8 b3 bad62 c2 d5 d8 e1 h ubn ubd plusde plusintD2 t;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-A D I K P Q W a3 a8 b1 b3 bad62 c2 d5 d8 h n ubn ubd plusde plusintD2 t;lia;clear*-D Q V a3 a5 b1 b3 bad62 c2 d2 d5 d8 e1 n ubn ubd uei plusde plusintD2 w y;lia;clear*-D F Q V W a3 a5 b3 bad62 c2 d2 d5 d6 d8 e1 h ubn ubd plusde plusintD2 w y;lia;clear*-A D Q V W a3 a5 b3 bad62 d2 d9 e1 ubn ubd plusde plusintD2 w y;lia;obtain c2|c2|c2:=c2;obtain b3|b3:=b3;clear*-A D I K Q a3 a8 b3 bad62 c2 d5 d8 e1 h ubn ubd uei plusde plusintD2 t;lia;clear*-A D F I K a3 a5 a6 b3 bad62 c2 d8 d9 e1 ubn ubd uei plusde plusintD2 u;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;obtain b3|b3:=b3;clear*-A D I K P Q a3 a8 b1 b3 bad62 c2 d5 d8 h n ubn ubd uei plusde plusintD2 t;lia;clear*-A D I K P Q a5 a6 a8 b1 b2 b3 bad62 c2 d8 d9 n ubn uei plusde plusintD2 t;lia;obtain ucd|ucd:=ucd;clear*-F G I K P Q a3 a8 b1 bad62 c2 d8 h j n ubn ubd ucd uei plusintD2 t;lia
 obtain uds|uds:=uds;obtain ubc|ubc|ubc|ubc:=ubc;obtain b3|b3:=b3;clear*-D F V a3 a8 b3 bad62 c2 d4 d5 d8 h n ubc ucp ubn ubd uei plusde uds w y;lia;clear*-D F I K Q a5 b2 b3 bad62 c2 d4 d8 d9 e1 n ubc ubn ucd uei plusde plusintD2 uds;lia;obtain b3|b3:=b3;clear*-D a3 b1 b3 c2 d5 d8 ubc ub3 ucd plusde;lia;clear*-D a5 b1 b3 c2 d8 d9 ubc ub3 ucd uei plusde;lia;obtain b3|b3:=b3;clear*-D F V a3 a8 b3 bad62 c2 d4 d5 d8 h n ubc ucp ubn ubd uei plusde uds w y;lia;clear*-D F I K Q a5 a8 b2 b3 bad62 c2 d8 d9 e1 n ubc ubn uei plusde plusintD2 uds y;lia;clear*-E b1 n ubc;lia;obtain b3|b3:=b3;clear*-D F V a3 a5 a8 b1 b3 bad62 c2 d2 d5 d8 h n ucp ubn ubd plusde uds w y;lia;clear*-D F V a5 b1 b3 bad62 c2 d2 d5 d8 d9 e1 n ucp ubn ubd ucd uei ufF plusde w y;lia;obtain b3|b3:=b3;clear*-D F Q V a3 a8 b3 bad62 c2 d5 d6 d8 e1 h ubn ubd uei plusde plusintD2 w y;lia;clear*-D F Q a5 b2 b3 bad62 c2 d6 d8 d9 e1 ucr ubn ubd uei plusde plusintD2 y;lia;clear*-ucr ucp;lia
 obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-A G I K P W a8 bad62 c6 d5 h j ucr ucp ubn ubd ucd ufF t;lia;obtain b3|b3:=b3;obtain uei|uei:=uei;clear*-A D V a5 b3 bad62 c6 d2 d5 e1 ucr ucp ubn ubd uei plusde w y;lia;obtain c2|c2|c2:=c2;clear*-A D F I K b3 b9 bad62 c2 d5 d8 e1 h old62 ucp ubn ubd ucd uei plusde;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-D b1 b3 c2 d5 d8 n ucp ub3 ucd plusde;lia;clear*-D F V a5 a8 b1 b3 b9 bad62 c2 d2 d5 d8 h n ucp ubn ubd ucd plusde w y;lia;clear*-D F V b3 bad62 c2 c6 d5 d6 d8 e1 h ucr ucp ubn ubd ucd uei plusde w y;lia;clear*-A D F V W a5 b3 bad62 c6 d5 d9 e1 ucp ubn ubd ucd ufF plusde w y;lia;obtain uei|uei:=uei;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;clear*-A K P b3 c7 ub3 ufF udP t w;lia;rcases W with W|W;rcases n with n|n|n;clear*-A D J b3 bad62 c7 d5 n ubd u y;lia;clear*-D I J K W a5 a8 b3 b9 bad62 d2 d5 e1 e5 h n ubn ubd ufF plusde t;lia
 clear*-D K W a5 a8 b3 b9 bad62 c7 d2 d5 e1 e5 n ubn ubd ufF plusde y;lia;clear*-A D P V W a5 a8 b3 b9 bad62 c7 d2 d5 ubn ubd plusde w y;lia;obtain c7|c7:=c7;clear*-D K a5 a8 b3 b9 bad62 c7 d0 d2 d9 e1 ubn ubd ufF plusde t u w;lia;obtain a6|a6:=a6;rcases n with n|n|n;clear*-G I J K a6 a8 b9 bad62 d0 d6 e1 h n old62 ubd ufF r u y;lia;clear*-G I K P a6 a8 b9 bad62 d0 e5 h j n ud9 ubn ubd ufF t;lia;clear*-D I K a5 a6 a8 b8 b9 bad62 c7 d2 e5 h n ubn ubd plusde u;lia;obtain c6|c6:=c6;clear*-D V a5 a6 a8 b3 b9 bad62 c6 d2 d6 d9 e5 ub3 ubn plusde u w y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-D J K Q a5 bad62 c7 d0 d2 d6 e1 n ucr ubd ufF plusde r u y;lia;clear*-D J K a5 b3 bad62 d0 d2 d9 e1 e5 n ucr ubn ubd ufF plusde t;lia;clear*-D J K a5 b3 bad62 c7 d0 d2 d9 e1 e5 n ucr ubn ubd ufF plusde y;lia;clear*-ucr ucp;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;clear*-ucr ucp;lia
 obtain ucd|ucd:=ucd;clear*-G I J K a5 b3 b8 bad62 c6 d6 e1 h j ucr ucp ubn ubd ucd t;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-D a5 b3 b9 bad62 d2 d6 d9 e1 n ucp ubn ubd ucd plusde r y;lia;clear*-D a5 b3 bad62 c6 d2 d9 e1 n ucr ucp ubn ubd plusde r y;lia;obtain b3|b3:=b3;clear*-D V a5 a8 b3 b9 bad62 d2 d5 e1 ubn ubd uei ufF udP plusde w y;lia;clear*-D V a5 a8 b3 b9 bad62 d2 d9 e1 ubn ubd uei ufF udP plusde u w y;lia;obtain b3|b3:=b3;clear*-A D P V a5 a8 b3 b9 bad62 d2 d5 ubn ubd uei ufF plusde w y;lia;clear*-A D V a5 a8 b3 b9 bad62 d0 d2 d9 ud9 ubn ubd uei ufF plusde u w y;lia;rcases W with W|W;obtain udP|udP:=udP;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P c6 ucp ub3 u;lia;obtain ufF|ufF:=ufF;clear*-D I V a8 b8 b9 bad62 c6 d5 d6 h ucp ubn ubd ufF plusde u w y;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b9 bad62 d0 d6 e5 h j ucp ubn ubd ufF t u;lia;obtain b3|b3:=b3
 clear*-D W a6 b2 b3 b9 c6 d5 e5 ub3 plusde u;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-a6 b9 c6 n ub3 plusde r;lia;clear*-D a5 a6 a8 b3 b9 bad62 c6 d2 d9 e5 n ucp ubn ubd plusde u y;lia;obtain a6|a6:=a6;clear*-G I K P Q a6 a8 b2 b8 bad62 c6 d6 e5 h j ubn ubd t;lia;obtain b3|b3:=b3;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-A D J K b3 bad62 d5 d6 ubd udP ub1 r u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain plusintD2|plusintD2:=plusintD2;clear*-ucp ub3 plusintD2 ub1 u;lia;clear*-A D Q W a3 a5 b3 bad62 d2 d5 d6 e1 e5 ubn ubd plusde plusintD2 u y;lia;clear*-A D I K W a5 b3 bad62 c6 d2 d5 d6 e1 e5 h ucp ubn ubd plusde u;lia;clear*-D J Q W a3 a6 b2 b3 bad62 d5 d6 e5 ubn ubd plusde ub1 y;lia;obtain ufF|ufF:=ufF;clear*-D F V a3 b3 b9 bad62 c6 d5 e1 h ubn ubd ufF udP plusde ub1 u y;lia;rcases n with n|n|n;clear*-A D J K b3 bad62 d5 d6 n ubd udP r u y;lia;clear*-D J K W a5 b3 bad62 c6 d2 d5 e1 e5 n ubn ubd ufF plusde ub1 t;lia
 obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;clear*-D J K W a5 b3 bad62 c6 c7 d2 d5 e1 e5 n ubn ubd ufF plusde y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D W a3 a6 b3 d5 plusde ub1;lia;obtain ufF|ufF:=ufF;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-J bad62 e1 old62 ubd plusde ub1 y;lia;clear*-ucp ub3 plusintD2 ub1 u;lia;clear*-D V a5 a6 b2 b3 d5 d6 d9 e5 ub3 ufF plusde ub1 y;lia;clear*-D V a3 a6 d5 ucp ub3 ufF plusde plusintD2 ub1 u w y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D a5 a6 b3 d9 plusde ub1;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-I K Q a3 a5 b3 bad62 d5 d6 e1 n ubn ubd ufF plusde plusintD2 r t;lia;clear*-D Q a3 a5 b3 bad62 d2 d9 e1 n ubn ubd plusde plusintD2 r y;lia;clear*-D I K a5 b3 bad62 c6 d5 d6 d9 e1 ucp ubn ubd ufF plusde r u w;lia;obtain c7|c7:=c7;obtain ucp|ucp|ucp:=ucp
 clear*-b1 ucp ubd;lia;clear*-D K a3 a5 b2 b3 bad62 c7 d0 d2 d9 e1 e5 ucp ubn ubd ufF plusde t u;lia;clear*-D K a5 b3 b9 bad62 c6 c7 d0 d2 d9 e1 ucp ubn ubd ufF plusde t u;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-D J K Q a5 bad62 c7 d0 d2 d6 e1 n ucr ubd ufF plusde r u y;lia;clear*-D J K a5 b3 bad62 d0 d2 d9 e1 e5 n ucr ubn ubd ufF plusde t;lia;clear*-D J K a5 b3 bad62 c7 d0 d2 d9 e1 e5 n ucr ubn ubd ufF plusde y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-G I J K a5 b3 b8 bad62 c6 d6 e1 h j ucr ucp ubn ubd ucd t;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-D a5 b3 b9 bad62 d2 d6 d9 e1 n ucp ubn ubd ucd plusde r y;lia;clear*-D a5 b3 bad62 c6 d2 d9 e1 n ucr ucp ubn ubd plusde r y;lia;clear*-D F I V W a3 a8 b2 b8 b9 bad62 d5 e1 h ubn ubd udP plusde w y;lia;obtain a6|a6:=a6;clear*-A F I K P W a6 a8 b9 bad62 h j ud9 ubn ubd w y;lia
 obtain ufF|ufF:=ufF;clear*-A D J V W a3 a5 a6 a8 bad62 d2 d5 e1 ubn ubd ufF plusde w y;lia;obtain uei|uei:=uei;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P c6 ucp ub3 u;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-a6 b9 c6 n ub3 plusde r;lia;obtain b3|b3:=b3;clear*-K b3 c7 e5 n udP t;lia;clear*-G K W a5 b3 b9 c7 d0 d9 e5 n ud9 udP r t u;lia;obtain ubc|ubc|ubc|ubc:=ubc;clear*-a6 b9 c6 d4 ubc ub3 plusde r u;lia;clear*-a6 b9 c6 ubc ub3 plusde r;lia;clear*-D a5 a8 b9 bad62 c6 c7 d2 d4 e5 ubc ubn ubd plusde r u y;lia;rcases n with n|n|n;clear*-J b1 bad62 d6 n old62 ubc ubd plusde y;lia;clear*-A E I K P W a6 b1 b9 bad62 c6 c7 h n ubc ubn plusde r t;lia;clear*-E b1 n ubc;lia;clear*-D V a5 a6 a8 b9 bad62 c6 d2 d5 ucp ubn ubd uei udP plusde u w y;lia;obtain ucd|ucd:=ucd;obtain c7|c7:=c7;clear*-G K P Q a5 a8 bad62 c6 c7 d0 d2 j ubn ubd ucd ufF t;lia
 clear*-A D P Q W a5 a8 b2 bad62 c6 c7 d2 e5 ubn ubd ucd plusde y;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-A D J K P W a5 a8 b9 bad62 d0 d2 n ubn ubd ucd ufF plusde r w;lia;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;obtain c2|c2|c2:=c2;clear*-D J K P Q W b3 b8 bad62 c2 d5 d8 n ubn ubd ucd udP plusde t;lia;clear*-D J a5 a8 b1 b3 bad62 c2 c6 c7 d2 d5 d8 e1 e5 n ubn ubd plusde y;lia;clear*-D K W a5 a8 b2 b3 bad62 c2 c6 c7 d2 d5 d8 e1 n ubn ubd udP plusde u;lia;clear*-A D K W a5 b3 bad62 c6 d0 d2 d9 e1 e5 n ubn ubd ucd udP plusde t u;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain plusintD2|plusintD2:=plusintD2;obtain c2|c2|c2:=c2;clear*-D V W a5 a8 bad62 c2 d2 d5 d8 e1 ucp ubn ubd ucd udP plusde plusintD2 w y;lia;clear*-D V a5 b1 b2 bad62 c2 d2 d5 d8 e1 ucp ubn ubd ucd uei udP plusde plusintD2 u w y;lia;clear*-D V W a5 a8 b2 bad62 c2 d2 d5 d8 e1 n ucp ubn ubd udP plusde u w y;lia;clear*-A D J Q V a3 a5 bad62 d2 d5 e1 ubn ubd uei udP plusde plusintD2 w y;lia
 clear*-A D V a5 bad62 c6 d2 d5 e1 ucp ubn ubd ucd uei udP plusde u w y;lia;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P c6 ucp ub3 u;lia;obtain ucd|ucd:=ucd;clear*-A D P a5 a8 b9 bad62 d2 ud9 ucp ubn ubd ucd uei plusde w y;lia;obtain c2|c2|c2:=c2;clear*-D I K P a5 a8 b9 bad62 c2 c6 d2 d6 d8 h ubn ubd uei plusde r t w;lia;obtain uds|uds:=uds;clear*-A D P a5 a8 b9 bad62 c6 d2 old62 ubn ubd uei plusde uds w y;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-D I K P a5 a8 b1 b9 bad62 c2 c6 d2 d8 h n ubn ucd uei plusde uds r w;lia;obtain ubc|ubc|ubc|ubc:=ubc;clear*-D a5 b9 bad62 c2 c6 d2 d4 d8 e1 ubc ubn ubd uei plusde uds r u w y;lia;clear*-D I K P a5 a8 b1 b9 bad62 c2 c6 d2 d8 h ubc ubn ucd uei plusde uds r w;lia;obtain udP|udP:=udP;obtain b3|b3:=b3;clear*-D K a5 a8 b3 b9 bad62 c2 c6 d2 d4 d5 d8 e5 ubc ubn ubd udP plusde t u;lia;clear*-D K a5 a8 b2 b3 b9 bad62 c2 c6 d0 d2 d8 d9 e5 n ubc ubn ubd uei udP plusde u;lia
 clear*-D V a5 a8 b2 b9 bad62 c2 c6 d2 d4 d5 d8 ubc ubn ubd udP plusde u w y;lia;clear*-E b1 n ubc;lia;obtain b3|b3:=b3;clear*-D a5 a8 b2 b3 b9 bad62 c2 d2 d5 d6 d8 e1 ubn ubd uei plusde u w y;lia;clear*-D a5 b2 b3 b9 bad62 c2 c6 d2 d6 d8 d9 e1 ubn ubd ucd uei plusde u y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-A D J Q a5 b2 bad62 d2 d6 e1 n ucr ubd uei plusde r w y;lia;clear*-A D J P a3 a5 a8 bad62 c6 d2 n ubn ubd uei plusde r w y;lia;clear*-A D J Q a5 b2 bad62 d2 e1 n ucr ubn ubd uei plusde r w y;lia;obtain uds|uds:=uds;clear*-A D P a5 a8 b9 bad62 d2 d6 ubn uei plusde uds r w y;lia;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;clear*-D K P a5 a8 b3 b9 bad62 c2 d2 d5 d8 ubn ubd uei ufF plusde uds t;lia;rcases n with n|n|n;clear*-J bad62 e1 n old62 ubd plusde y;lia;clear*-D K P a5 a8 b1 b3 b9 bad62 c2 d2 d5 d8 n ubn ubd uei ufF plusde uds w;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;clear*-D J a5 b1 b3 bad62 c2 c6 c7 d2 d5 d8 e1 e5 n ucr ubn ubd plusde y;lia
 clear*-D J V a5 b1 b2 bad62 c2 c6 d2 d5 d8 e1 n ucr ubn ubd udP plusde w y;lia;clear*-D a5 b2 b3 bad62 c2 c6 d2 d5 d6 d8 e1 ucr ubn ubd uei plusde u w y;lia;clear*-A D a3 a5 b2 b3 bad62 c6 d2 d9 e1 ucr ubn ubd uei plusde r y;lia
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have old62:=row_d r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine uDwb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r7;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - ty;omega
 .clear * - tw;omega
 .clear * - ex ey je op we;omega
 .clear * - nc;omega
 .clear * - nd;omega
 .clear * - pa;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r32 r30 r18 na nb;omega
 .clear * - r32 r30 r18 na nb;omega
 .clear * - r32 r30 r18 na nb;omega
 .clear * - r32 r30 r18 na nb;omega
 .clear * - r47;omega
 .clear * - ;omega
 .clear * - r40;omega
 .clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQb71
