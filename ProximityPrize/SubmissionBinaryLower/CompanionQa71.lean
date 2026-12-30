import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionQa71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQa71
section ProofsCompanionQb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem K2 {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rB rC:ℤ}
 (b0:0<=i)
 (b1:0<= -i+e)
 (d4:0<=1-e)
 (y:0<=H)
 (t:0<=1-i-H)
 (P:0<=a)
 (a8:0<=a-z)
 (E:0<=z)
 (e1:0<=1-z)
 (b8:0<=m)
 (b2:UQ o g m)
 (d6:0<=k+2*i-m)
 (Q:0<= -2*d+o)
 (b9:0<=1+2*d-o)
 (u:AM0 a d o i)
 (a3:0<=g)
 (a5:0<=yy)
 (j:0<= -l+2*s-o)
 (A:0<=k+3*i+T)
 (d8:WL T KZ)
 (c2:Czp a i KZ e m d o)
 (r:UI l i m)
 (e5:Xp a i R m)
 (n:bZd b m k i)
 (V:Ye k a R H xr)
 (K:VA k a R H xr)
 (G:WN l a o R g yr)
 (D:VV l a o R g yr)
 (d5:Wp a o R T g uu)
 (d0:sY a o R T g uu)
 (d9:0<=a-o-yy+R-g+zz)
 (h:ZP a o yy R g zz)
 (w:AFl xr yr)
 (b3:qZ yr uu zz)
 (d2:0<=1+yy+v-g)
 (F:AFz yy v g zz)
 (I:AFZ yy v g xr yr zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:AMZ R T)
 (a6:Qk s)
 (c6:ACw d)
 (c7:Qk yr)
 (OD:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (RL:vU a e i m k z)
 (ucr:pX e g o d)
 (ud9:0<=1+o)
 (ucp:BFA e o d g)
 (ub3:0<=1-i)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ucd:bZZ s)
 (uei:AQe R T)
 (ufF:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(2))
 (udP:0<=(-2)-(k-1*xr-1*uu)\/0<=(k-1*xr-1*uu)-(0))
 (ASW:I6e s l o)
 (ArK:ASt d)
 (oP:bZO b a k R)
 (uds:0<= -k\/0<=k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! MB;rcases ASW with ASW|ASW;obtain ZS|ZS:=ZS;obtain c6|c6:=c6;clear*-G I J K P a8 b2 b8 b9 MB c6 d6 h OD ZS ASW u y;lia;clear*-G I J K a3 a8 b0 b8 MB c6 d6 h j OD ZS ASW u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-G I K P a8 b2 b8 MB d6 e5 h j ucp mV ZS ASW t u;lia;obtain ufF|ufF:=ufF;clear*-G I K P a8 b8 b9 MB d5 d6 h j ud9 ucp mV ZS ufF ASW t;lia;clear*-G I K P a8 b9 MB d0 d6 e5 h j ud9 ucp mV ZS ufF ASW t;lia;obtain ZS|ZS:=ZS;obtain a6|a6:=a6;obtain c6|c6:=c6;clear*-J P a8 b9 MB c6 OD ZS ASW u y;lia;clear*-G I J K a3 a6 a8 b0 b8 MB c6 d6 h j OD ZS u y;lia;obtain c6|c6:=c6;clear*-J P a8 b9 MB c6 OD ZS ASW u y;lia;obtain uds|uds:=uds;clear*-G I J K a3 a6 a8 b0 MB d6 e1 h OD ZS ASW uds r;lia;rcases w with w|w;obtain b3|b3:=b3;clear*-A D F J V a8 b0 b3 MB d5 h ZS ASW uds w y;lia;clear*-D V a5 b0 b3 MB c6 d2 d9 e1 ZS ASW uds w y;lia;obtain b3|b3:=b3
 clear*-A D J b0 b3 MB d5 ZS u w y;lia;clear*-D J a5 b0 b3 b9 MB d2 d6 d9 e1 ZS ASW uds r u w y;lia;rcases w with w|w;obtain ufF|ufF:=ufF;rcases W with W|W;obtain udP|udP:=udP;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b2 b8 MB d5 d6 h j ucp mV ZS ufF t u;lia;obtain b3|b3:=b3;obtain ArK|ArK:=ArK;obtain oP|oP|oP|oP|oP|oP|oP:=oP;clear*-mV oP;lia;clear*-A D J K b3 MB d5 d6 ZS udP oP r u y;lia;clear*-ucp ub3 ArK oP u;lia;clear*-D V W a3 a6 b2 b3 b8 d5 d6 ub3 ufF ASW oP y;lia;clear*-D V a3 a6 b3 d5 ucp ub3 ufF udP ASW ArK oP u y;lia;clear*-b8 d6 ub3 oP;lia;clear*-D W a3 a6 b3 d5 ASW oP;lia;clear*-A D I K Q a3 b3 MB d5 e1 h mV ZS ufF udP ASW ArK t;lia;obtain ArK|ArK:=ArK;obtain oP|oP|oP|oP|oP|oP|oP:=oP;clear*-mV oP;lia;clear*-J MB e1 OD ZS ASW oP y;lia
 clear*-ucp ub3 ArK oP u;lia;clear*-D V a5 a6 b2 b3 d5 d6 d9 e5 ub3 ufF ASW oP y;lia;clear*-D V a5 a6 b3 d5 d9 ucp ub3 ufF ASW ArK oP u w y;lia;clear*-b8 d6 ub3 oP;lia;clear*-D a5 a6 b3 d9 ASW oP;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-I K Q a3 a5 b3 MB d5 d6 e1 n mV ZS ufF ASW ArK r t;lia;clear*-D Q a3 a5 b3 MB d2 d9 e1 n mV ZS ASW ArK r y;lia;obtain b3|b3:=b3;clear*-D I W a8 b3 b8 b9 MB d5 d6 e1 h ucp mV ZS ufF ASW u y;lia;obtain c6|c6:=c6;clear*-D I a5 a8 b3 b8 b9 MB c6 d5 d6 d9 ucp mV ZS ufF ASW u y;lia;clear*-D I K a5 b3 b9 MB c6 d5 d6 d9 e1 ucp mV ZS ufF ASW r t u;lia;obtain a6|a6:=a6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-G I K P W a6 a8 b2 b8 MB d5 d6 h j ucp mV ZS udP t u;lia;clear*-G I K W a6 a8 b9 MB d5 h j OD ud9 ucp mV ZS udP t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 MB c6 d5 OD mV ZS ufF ASW u w y;lia
 obtain b3|b3:=b3;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-D F I V W a3 a6 b3 MB d5 e1 h ucp mV ZS udP ASW u y;lia;clear*-D I W b3 b9 MB c6 d5 e1 h ucp mV ZS ufF udP ASW u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-D F I V W a3 a5 a6 b3 MB d5 d9 e1 ucp mV ZS udP ASW u y;lia;clear*-D I W a5 b3 b9 MB c6 d5 d9 e1 ucp mV ZS ufF udP ASW u y;lia;obtain a6|a6:=a6;obtain c2|c2|c2:=c2;clear*-G I K P W a6 a8 b2 b8 b9 MB c2 d8 h OD mV ZS t;lia;clear*-A G I K P W a6 a8 b1 b2 b9 MB c2 d8 h j ud9 mV ZS t;lia;clear*-G I K P W a6 a8 b2 b9 MB c2 d6 d8 h j OD ud9 mV ZS t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 MB c6 d5 OD mV ZS ufF ASW u w y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ZS;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain ArK|ArK:=ArK;clear*-A D V W a6 a8 MB OD ucr ucp ub3 mV ASW ArK w y;lia
 obtain uei|uei:=uei;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;clear*-A D I K Q W a3 a8 b3 MB c2 d5 d8 e1 h mV ZS ASW ArK t;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-A D I K P Q W a3 a8 b1 b3 MB c2 d5 d8 h n mV ZS ASW ArK t;lia;clear*-D Q V a3 a5 b1 b3 MB c2 d2 d5 d8 e1 n mV ZS uei ASW ArK w y;lia;clear*-D F Q V W a3 a5 b3 MB c2 d2 d5 d6 d8 e1 h mV ZS ASW ArK w y;lia;clear*-A D Q V W a3 a5 b3 MB d2 d9 e1 mV ZS ASW ArK w y;lia;obtain c2|c2|c2:=c2;obtain b3|b3:=b3;clear*-A D I K Q a3 a8 b3 MB c2 d5 d8 e1 h mV ZS uei ASW ArK t;lia;clear*-A D F I K a3 a5 a6 b3 MB c2 d8 d9 e1 mV ZS uei ASW ArK u;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;obtain b3|b3:=b3;clear*-A D I K P Q a3 a8 b1 b3 MB c2 d5 d8 h n mV ZS uei ASW ArK t;lia;clear*-A D I K P Q a5 a6 a8 b1 b2 b3 MB c2 d8 d9 n mV uei ASW ArK t;lia;obtain ucd|ucd:=ucd;clear*-F G I K P Q a3 a8 b1 MB c2 d8 h j n mV ZS ucd uei ArK t;lia
 obtain uds|uds:=uds;obtain RL|RL|RL|RL:=RL;obtain b3|b3:=b3;clear*-D F V a3 a8 b3 MB c2 d4 d5 d8 h n RL ucp mV ZS uei ASW uds w y;lia;clear*-D F I K Q a5 b2 b3 MB c2 d4 d8 d9 e1 n RL mV ucd uei ASW ArK uds;lia;obtain b3|b3:=b3;clear*-D a3 b1 b3 c2 d5 d8 RL ub3 ucd ASW;lia;clear*-D a5 b1 b3 c2 d8 d9 RL ub3 ucd uei ASW;lia;obtain b3|b3:=b3;clear*-D F V a3 a8 b3 MB c2 d4 d5 d8 h n RL ucp mV ZS uei ASW uds w y;lia;clear*-D F I K Q a5 a8 b2 b3 MB c2 d8 d9 e1 n RL mV uei ASW ArK uds y;lia;clear*-E b1 n RL;lia;obtain b3|b3:=b3;clear*-D F V a3 a5 a8 b1 b3 MB c2 d2 d5 d8 h n ucp mV ZS ASW uds w y;lia;clear*-D F V a5 b1 b3 MB c2 d2 d5 d8 d9 e1 n ucp mV ZS ucd uei ufF ASW w y;lia;obtain b3|b3:=b3;clear*-D F Q V a3 a8 b3 MB c2 d5 d6 d8 e1 h mV ZS uei ASW ArK w y;lia;clear*-D F Q a5 b2 b3 MB c2 d6 d8 d9 e1 ucr mV ZS uei ASW ArK y;lia;clear*-ucr ucp;lia
 obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-A G I K P W a8 MB c6 d5 h j ucr ucp mV ZS ucd ufF t;lia;obtain b3|b3:=b3;obtain uei|uei:=uei;clear*-A D V a5 b3 MB c6 d2 d5 e1 ucr ucp mV ZS uei ASW w y;lia;obtain c2|c2|c2:=c2;clear*-A D F I K b3 b9 MB c2 d5 d8 e1 h OD ucp mV ZS ucd uei ASW;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-D b1 b3 c2 d5 d8 n ucp ub3 ucd ASW;lia;clear*-D F V a5 a8 b1 b3 b9 MB c2 d2 d5 d8 h n ucp mV ZS ucd ASW w y;lia;clear*-D F V b3 MB c2 c6 d5 d6 d8 e1 h ucr ucp mV ZS ucd uei ASW w y;lia;clear*-A D F V W a5 b3 MB c6 d5 d9 e1 ucp mV ZS ucd ufF ASW w y;lia;obtain uei|uei:=uei;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;clear*-A K P b3 c7 ub3 ufF udP t w;lia;rcases W with W|W;rcases n with n|n|n;clear*-A D J b3 MB c7 d5 n ZS u y;lia;clear*-D I J K W a5 a8 b3 b9 MB d2 d5 e1 e5 h n mV ZS ufF ASW t;lia
 clear*-D K W a5 a8 b3 b9 MB c7 d2 d5 e1 e5 n mV ZS ufF ASW y;lia;clear*-A D P V W a5 a8 b3 b9 MB c7 d2 d5 mV ZS ASW w y;lia;obtain c7|c7:=c7;clear*-D K a5 a8 b3 b9 MB c7 d0 d2 d9 e1 mV ZS ufF ASW t u w;lia;obtain a6|a6:=a6;rcases n with n|n|n;clear*-G I J K a6 a8 b9 MB d0 d6 e1 h n OD ZS ufF r u y;lia;clear*-G I K P a6 a8 b9 MB d0 e5 h j n ud9 mV ZS ufF t;lia;clear*-D I K a5 a6 a8 b8 b9 MB c7 d2 e5 h n mV ZS ASW u;lia;obtain c6|c6:=c6;clear*-D V a5 a6 a8 b3 b9 MB c6 d2 d6 d9 e5 ub3 mV ASW u w y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ZS;lia;rcases n with n|n|n;clear*-D J K Q a5 MB c7 d0 d2 d6 e1 n ucr ZS ufF ASW r u y;lia;clear*-D J K a5 b3 MB d0 d2 d9 e1 e5 n ucr mV ZS ufF ASW t;lia;clear*-D J K a5 b3 MB c7 d0 d2 d9 e1 e5 n ucr mV ZS ufF ASW y;lia;clear*-ucr ucp;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ZS;lia;clear*-ucr ucp;lia
 obtain ucd|ucd:=ucd;clear*-G I J K a5 b3 b8 MB c6 d6 e1 h j ucr ucp mV ZS ucd t;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-D a5 b3 b9 MB d2 d6 d9 e1 n ucp mV ZS ucd ASW r y;lia;clear*-D a5 b3 MB c6 d2 d9 e1 n ucr ucp mV ZS ASW r y;lia;obtain b3|b3:=b3;clear*-D V a5 a8 b3 b9 MB d2 d5 e1 mV ZS uei ufF udP ASW w y;lia;clear*-D V a5 a8 b3 b9 MB d2 d9 e1 mV ZS uei ufF udP ASW u w y;lia;obtain b3|b3:=b3;clear*-A D P V a5 a8 b3 b9 MB d2 d5 mV ZS uei ufF ASW w y;lia;clear*-A D V a5 a8 b3 b9 MB d0 d2 d9 ud9 mV ZS uei ufF ASW u w y;lia;rcases W with W|W;obtain udP|udP:=udP;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-P c6 ucp ub3 u;lia;obtain ufF|ufF:=ufF;clear*-D I V a8 b8 b9 MB c6 d5 d6 h ucp mV ZS ufF ASW u w y;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b9 MB d0 d6 e5 h j ucp mV ZS ufF t u;lia;obtain b3|b3:=b3
 clear*-D W a6 b2 b3 b9 c6 d5 e5 ub3 ASW u;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-a6 b9 c6 n ub3 ASW r;lia;clear*-D a5 a6 a8 b3 b9 MB c6 d2 d9 e5 n ucp mV ZS ASW u y;lia;obtain a6|a6:=a6;clear*-G I K P Q a6 a8 b2 b8 MB c6 d6 e5 h j mV ZS t;lia;obtain b3|b3:=b3;obtain oP|oP|oP|oP|oP|oP|oP:=oP;clear*-mV oP;lia;clear*-A D J K b3 MB d5 d6 ZS udP oP r u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain ArK|ArK:=ArK;clear*-ucp ub3 ArK oP u;lia;clear*-A D Q W a3 a5 b3 MB d2 d5 d6 e1 e5 mV ZS ASW ArK u y;lia;clear*-A D I K W a5 b3 MB c6 d2 d5 d6 e1 e5 h ucp mV ZS ASW u;lia;clear*-D J Q W a3 a6 b2 b3 MB d5 d6 e5 mV ZS ASW oP y;lia;obtain ufF|ufF:=ufF;clear*-D F V a3 b3 b9 MB c6 d5 e1 h mV ZS ufF udP ASW oP u y;lia;rcases n with n|n|n;clear*-A D J K b3 MB d5 d6 n ZS udP r u y;lia;clear*-D J K W a5 b3 MB c6 d2 d5 e1 e5 n mV ZS ufF ASW oP t;lia
 obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;clear*-D J K W a5 b3 MB c6 c7 d2 d5 e1 e5 n mV ZS ufF ASW y;lia;clear*-b8 d6 ub3 oP;lia;clear*-D W a3 a6 b3 d5 ASW oP;lia;obtain ufF|ufF:=ufF;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain ArK|ArK:=ArK;obtain oP|oP|oP|oP|oP|oP|oP:=oP;clear*-mV oP;lia;clear*-J MB e1 OD ZS ASW oP y;lia;clear*-ucp ub3 ArK oP u;lia;clear*-D V a5 a6 b2 b3 d5 d6 d9 e5 ub3 ufF ASW oP y;lia;clear*-D V a3 a6 d5 ucp ub3 ufF ASW ArK oP u w y;lia;clear*-b8 d6 ub3 oP;lia;clear*-D a5 a6 b3 d9 ASW oP;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-I K Q a3 a5 b3 MB d5 d6 e1 n mV ZS ufF ASW ArK r t;lia;clear*-D Q a3 a5 b3 MB d2 d9 e1 n mV ZS ASW ArK r y;lia;clear*-D I K a5 b3 MB c6 d5 d6 d9 e1 ucp mV ZS ufF ASW r u w;lia;obtain c7|c7:=c7;obtain ucp|ucp|ucp:=ucp
 clear*-b1 ucp ZS;lia;clear*-D K a3 a5 b2 b3 MB c7 d0 d2 d9 e1 e5 ucp mV ZS ufF ASW t u;lia;clear*-D K a5 b3 b9 MB c6 c7 d0 d2 d9 e1 ucp mV ZS ufF ASW t u;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ZS;lia;rcases n with n|n|n;clear*-D J K Q a5 MB c7 d0 d2 d6 e1 n ucr ZS ufF ASW r u y;lia;clear*-D J K a5 b3 MB d0 d2 d9 e1 e5 n ucr mV ZS ufF ASW t;lia;clear*-D J K a5 b3 MB c7 d0 d2 d9 e1 e5 n ucr mV ZS ufF ASW y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-G I J K a5 b3 b8 MB c6 d6 e1 h j ucr ucp mV ZS ucd t;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-D a5 b3 b9 MB d2 d6 d9 e1 n ucp mV ZS ucd ASW r y;lia;clear*-D a5 b3 MB c6 d2 d9 e1 n ucr ucp mV ZS ASW r y;lia;clear*-D F I V W a3 a8 b2 b8 b9 MB d5 e1 h mV ZS udP ASW w y;lia;obtain a6|a6:=a6;clear*-A F I K P W a6 a8 b9 MB h j ud9 mV ZS w y;lia
 obtain ufF|ufF:=ufF;clear*-A D J V W a3 a5 a6 a8 MB d2 d5 e1 mV ZS ufF ASW w y;lia;obtain uei|uei:=uei;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-P c6 ucp ub3 u;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-a6 b9 c6 n ub3 ASW r;lia;obtain b3|b3:=b3;clear*-K b3 c7 e5 n udP t;lia;clear*-G K W a5 b3 b9 c7 d0 d9 e5 n ud9 udP r t u;lia;obtain RL|RL|RL|RL:=RL;clear*-a6 b9 c6 d4 RL ub3 ASW r u;lia;clear*-a6 b9 c6 RL ub3 ASW r;lia;clear*-D a5 a8 b9 MB c6 c7 d2 d4 e5 RL mV ZS ASW r u y;lia;rcases n with n|n|n;clear*-J b1 MB d6 n OD RL ZS ASW y;lia;clear*-A E I K P W a6 b1 b9 MB c6 c7 h n RL mV ASW r t;lia;clear*-E b1 n RL;lia;clear*-D V a5 a6 a8 b9 MB c6 d2 d5 ucp mV ZS uei udP ASW u w y;lia;obtain ucd|ucd:=ucd;obtain c7|c7:=c7;clear*-G K P Q a5 a8 MB c6 c7 d0 d2 j mV ZS ucd ufF t;lia
 clear*-A D P Q W a5 a8 b2 MB c6 c7 d2 e5 mV ZS ucd ASW y;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-A D J K P W a5 a8 b9 MB d0 d2 n mV ZS ucd ufF ASW r w;lia;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;obtain c2|c2|c2:=c2;clear*-D J K P Q W b3 b8 MB c2 d5 d8 n mV ZS ucd udP ASW t;lia;clear*-D J a5 a8 b1 b3 MB c2 c6 c7 d2 d5 d8 e1 e5 n mV ZS ASW y;lia;clear*-D K W a5 a8 b2 b3 MB c2 c6 c7 d2 d5 d8 e1 n mV ZS udP ASW u;lia;clear*-A D K W a5 b3 MB c6 d0 d2 d9 e1 e5 n mV ZS ucd udP ASW t u;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;obtain ArK|ArK:=ArK;obtain c2|c2|c2:=c2;clear*-D V W a5 a8 MB c2 d2 d5 d8 e1 ucp mV ZS ucd udP ASW ArK w y;lia;clear*-D V a5 b1 b2 MB c2 d2 d5 d8 e1 ucp mV ZS ucd uei udP ASW ArK u w y;lia;clear*-D V W a5 a8 b2 MB c2 d2 d5 d8 e1 n ucp mV ZS udP ASW u w y;lia;clear*-A D J Q V a3 a5 MB d2 d5 e1 mV ZS uei udP ASW ArK w y;lia
 clear*-A D V a5 MB c6 d2 d5 e1 ucp mV ZS ucd uei udP ASW u w y;lia;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ZS;lia;clear*-P c6 ucp ub3 u;lia;obtain ucd|ucd:=ucd;clear*-A D P a5 a8 b9 MB d2 ud9 ucp mV ZS ucd uei ASW w y;lia;obtain c2|c2|c2:=c2;clear*-D I K P a5 a8 b9 MB c2 c6 d2 d6 d8 h mV ZS uei ASW r t w;lia;obtain uds|uds:=uds;clear*-A D P a5 a8 b9 MB c6 d2 OD mV ZS uei ASW uds w y;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-D I K P a5 a8 b1 b9 MB c2 c6 d2 d8 h n mV ucd uei ASW uds r w;lia;obtain RL|RL|RL|RL:=RL;clear*-D a5 b9 MB c2 c6 d2 d4 d8 e1 RL mV ZS uei ASW uds r u w y;lia;clear*-D I K P a5 a8 b1 b9 MB c2 c6 d2 d8 h RL mV ucd uei ASW uds r w;lia;obtain udP|udP:=udP;obtain b3|b3:=b3;clear*-D K a5 a8 b3 b9 MB c2 c6 d2 d4 d5 d8 e5 RL mV ZS udP ASW t u;lia;clear*-D K a5 a8 b2 b3 b9 MB c2 c6 d0 d2 d8 d9 e5 n RL mV ZS uei udP ASW u;lia
 clear*-D V a5 a8 b2 b9 MB c2 c6 d2 d4 d5 d8 RL mV ZS udP ASW u w y;lia;clear*-E b1 n RL;lia;obtain b3|b3:=b3;clear*-D a5 a8 b2 b3 b9 MB c2 d2 d5 d6 d8 e1 mV ZS uei ASW u w y;lia;clear*-D a5 b2 b3 b9 MB c2 c6 d2 d6 d8 d9 e1 mV ZS ucd uei ASW u y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ZS;lia;rcases n with n|n|n;clear*-A D J Q a5 b2 MB d2 d6 e1 n ucr ZS uei ASW r w y;lia;clear*-A D J P a3 a5 a8 MB c6 d2 n mV ZS uei ASW r w y;lia;clear*-A D J Q a5 b2 MB d2 e1 n ucr mV ZS uei ASW r w y;lia;obtain uds|uds:=uds;clear*-A D P a5 a8 b9 MB d2 d6 mV uei ASW uds r w y;lia;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;clear*-D K P a5 a8 b3 b9 MB c2 d2 d5 d8 mV ZS uei ufF ASW uds t;lia;rcases n with n|n|n;clear*-J MB e1 n OD ZS ASW y;lia;clear*-D K P a5 a8 b1 b3 b9 MB c2 d2 d5 d8 n mV ZS uei ufF ASW uds w;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;clear*-K b3 c7 e5 n udP t;lia;clear*-D J a5 b1 b3 MB c2 c6 c7 d2 d5 d8 e1 e5 n ucr mV ZS ASW y;lia
 clear*-D J V a5 b1 b2 MB c2 c6 d2 d5 d8 e1 n ucr mV ZS udP ASW w y;lia;clear*-D a5 b2 b3 MB c2 c6 d2 d5 d6 d8 e1 ucr mV ZS uei ASW u w y;lia;clear*-A D a3 a5 b2 b3 MB c6 d2 d9 e1 ucr mV ZS uei ASW r y;lia
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem Pdq (r:Cell .qb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have OD:=Hgy r pr
 simp only[ABY] at OD
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine K2 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OA
 .exact OB r9
 .clear * - NG r8;omega
 .exact OB NZ
 .clear * - Nu LQ;omega
 .clear * - Nu LQ;omega
 .clear * - LQ PZ r6 r7;omega
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .exact OB Sj
 .exact OB Pr
 .clear * - LQ Oo PZ r7;omega
 .clear * - NG OI r8 r9;omega
 .clear * - NG O6 r8 r9;omega
 .clear * - r0 r3 Vo;omega
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tw
 .clear * - ex ey je op we;omega
 .exact OB nc
 .exact OB nd
 .exact OB pa
 .clear * - ex ey je op we;omega
 .exact OA
 .exact OA
 .exact OA
 .exact OB OD
 .clear * - VR NA r0 NZ;omega
 .clear * - PT PZ LQ r0;omega
 .clear * - r0 r7 r6 r5 OZ;omega
 .clear * - PT PZ LQ r0;omega
 .exact OB r0
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - NA My LQ na nb;omega
 .clear * - NA My LQ na nb;omega
 .clear * - NA My LQ na nb;omega
 .clear * - NA My LQ na nb;omega
 .exact OB TM
 .exact OA
 .exact OB Tw
 .exact OB NA
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQb71
