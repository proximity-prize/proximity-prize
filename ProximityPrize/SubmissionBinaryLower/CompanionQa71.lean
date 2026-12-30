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
private lemma uDwb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}(b0:0<= i)(b1:0<= -i+e)(d4:0<= 1-e)(y:0<= H)(t:0<= 1-i-H)(P:0<= a)(a8:0<= a-z)(E:0<= z)(x:0<= 1-z)(b8:0<= m)(b2:bZAT o g m)(d6:0<= k+2*i-m)(Q:0<= -2*d+o)(b9:0<= 1+2*d-o)(u:bZDN a d o i)(a3:0<= g)(p:0<= yy)(j:0<= -l+2*s-o)(A:0<= k+3*i+T)(d8:bZAh T π₀)(c2:bZEO a i π₀ e m d o)(r:bZm l i m)(e5:bZAK a i R m)(n:bZd b m k i)(V:bZq k a R H xr)(K:bZj k a R H xr)(G:bZl l a o R g yr)(D:bZh l a o R g yr)(d5:bZAs a o R T g uu)(d0:bZBJ a o R T g uu)(d9:0<= a-o-yy+R-g+zz)(h:bZF3 a o yy R g zz)(w:bZAR xr yr)(c:bZ2 yr uu zz)(d2:0<= 1+yy+v-g)(F:bZFx yy v g zz)(I:bZFv yy v g xr yr zz)(J:0<= k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)(W:bZAY R T)(a6:bZH s)(q:bZAB d)(c7:bZH yr)(ab:0<= 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)(ubc:bZC a e i m k z)(ucr:bZR e g o d)(ud9:0<= 1+o)(ucp:bZDV e o d g)(ub3:0<= 1-i)(ubn:0<= 1-b)(ubd:bZs b i)(ucd:bZZ s)(uei:bZAA R T)(ufF:0<= (0)-(R-1*T+xr+uu)\/0<= (R-1*T+xr+uu)-(2))(udP:0<= (-2)-(k-1*xr-1*uu)\/0<= (k-1*xr-1*uu)-(0))(f:bZPB s l o)(aa:bZBZ d)(ub1:bZO b a k R)(uds:0<= -k\/0<= k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! bad62;rcases f with f|f;obtain ubd|ubd:=ubd;obtain q|q:=q;clear*-G I J K P a8 b2 b8 b9 bad62 q d6 h ab ubd f u y;lia;clear*-G I J K a3 a8 b0 b8 bad62 q d6 h j ab ubd f u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-G I K P a8 b2 b8 bad62 d6 e5 h j ucp ubn ubd f t u;lia;obtain ufF|ufF:=ufF;clear*-G I K P a8 b8 b9 bad62 d5 d6 h j ud9 ucp ubn ubd ufF f t;lia;clear*-G I K P a8 b9 bad62 d0 d6 e5 h j ud9 ucp ubn ubd ufF f t;lia;obtain ubd|ubd:=ubd;obtain a6|a6:=a6;obtain q|q:=q;clear*-J P a8 b9 bad62 q ab ubd f u y;lia;clear*-G I J K a3 a6 a8 b0 b8 bad62 q d6 h j ab ubd u y;lia;obtain q|q:=q;clear*-J P a8 b9 bad62 q ab ubd f u y;lia;obtain uds|uds:=uds;clear*-G I J K a3 a6 a8 b0 bad62 d6 x h ab ubd f uds r;lia;rcases w with w|w;obtain c|c:=c;clear*-A D F J V a8 b0 c bad62 d5 h ubd f uds w y;lia;clear*-D V p b0 c bad62 q d2 d9 x ubd f uds w y;lia;obtain c|c:=c
 clear*-A D J b0 c bad62 d5 ubd u w y;lia;clear*-D J p b0 c b9 bad62 d2 d6 d9 x ubd f uds r u w y;lia;rcases w with w|w;obtain ufF|ufF:=ufF;rcases W with W|W;obtain udP|udP:=udP;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b2 b8 bad62 d5 d6 h j ucp ubn ubd ufF t u;lia;obtain c|c:=c;obtain aa|aa:=aa;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-A D J K c bad62 d5 d6 ubd udP ub1 r u y;lia;clear*-ucp ub3 aa ub1 u;lia;clear*-D V W a3 a6 b2 c b8 d5 d6 ub3 ufF f ub1 y;lia;clear*-D V a3 a6 c d5 ucp ub3 ufF udP f aa ub1 u y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D W a3 a6 c d5 f ub1;lia;clear*-A D I K Q a3 c bad62 d5 x h ubn ubd ufF udP f aa t;lia;obtain aa|aa:=aa;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-J bad62 x ab ubd f ub1 y;lia
 clear*-ucp ub3 aa ub1 u;lia;clear*-D V p a6 b2 c d5 d6 d9 e5 ub3 ufF f ub1 y;lia;clear*-D V p a6 c d5 d9 ucp ub3 ufF f aa ub1 u w y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D p a6 c d9 f ub1;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-I K Q a3 p c bad62 d5 d6 x n ubn ubd ufF f aa r t;lia;clear*-D Q a3 p c bad62 d2 d9 x n ubn ubd f aa r y;lia;obtain c|c:=c;clear*-D I W a8 c b8 b9 bad62 d5 d6 x h ucp ubn ubd ufF f u y;lia;obtain q|q:=q;clear*-D I p a8 c b8 b9 bad62 q d5 d6 d9 ucp ubn ubd ufF f u y;lia;clear*-D I K p c b9 bad62 q d5 d6 d9 x ucp ubn ubd ufF f r t u;lia;obtain a6|a6:=a6;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-G I K P W a6 a8 b2 b8 bad62 d5 d6 h j ucp ubn ubd udP t u;lia;clear*-G I K W a6 a8 b9 bad62 d5 h j ab ud9 ucp ubn ubd udP t;lia;obtain q|q:=q;clear*-D V a6 a8 b9 bad62 q d5 ab ubn ubd ufF f u w y;lia
 obtain c|c:=c;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-D F I V W a3 a6 c bad62 d5 x h ucp ubn ubd udP f u y;lia;clear*-D I W c b9 bad62 q d5 x h ucp ubn ubd ufF udP f u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-D F I V W a3 p a6 c bad62 d5 d9 x ucp ubn ubd udP f u y;lia;clear*-D I W p c b9 bad62 q d5 d9 x ucp ubn ubd ufF udP f u y;lia;obtain a6|a6:=a6;obtain c2|c2|c2:=c2;clear*-G I K P W a6 a8 b2 b8 b9 bad62 c2 d8 h ab ubn ubd t;lia;clear*-A G I K P W a6 a8 b1 b2 b9 bad62 c2 d8 h j ud9 ubn ubd t;lia;clear*-G I K P W a6 a8 b2 b9 bad62 c2 d6 d8 h j ab ud9 ubn ubd t;lia;obtain q|q:=q;clear*-D V a6 a8 b9 bad62 q d5 ab ubn ubd ufF f u w y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain aa|aa:=aa;clear*-A D V W a6 a8 bad62 ab ucr ucp ub3 ubn f aa w y;lia
 obtain uei|uei:=uei;obtain c|c:=c;obtain c2|c2|c2:=c2;clear*-A D I K Q W a3 a8 c bad62 c2 d5 d8 x h ubn ubd f aa t;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-A D I K P Q W a3 a8 b1 c bad62 c2 d5 d8 h n ubn ubd f aa t;lia;clear*-D Q V a3 p b1 c bad62 c2 d2 d5 d8 x n ubn ubd uei f aa w y;lia;clear*-D F Q V W a3 p c bad62 c2 d2 d5 d6 d8 x h ubn ubd f aa w y;lia;clear*-A D Q V W a3 p c bad62 d2 d9 x ubn ubd f aa w y;lia;obtain c2|c2|c2:=c2;obtain c|c:=c;clear*-A D I K Q a3 a8 c bad62 c2 d5 d8 x h ubn ubd uei f aa t;lia;clear*-A D F I K a3 p a6 c bad62 c2 d8 d9 x ubn ubd uei f aa u;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;obtain c|c:=c;clear*-A D I K P Q a3 a8 b1 c bad62 c2 d5 d8 h n ubn ubd uei f aa t;lia;clear*-A D I K P Q p a6 a8 b1 b2 c bad62 c2 d8 d9 n ubn uei f aa t;lia;obtain ucd|ucd:=ucd;clear*-F G I K P Q a3 a8 b1 bad62 c2 d8 h j n ubn ubd ucd uei aa t;lia
 obtain uds|uds:=uds;obtain ubc|ubc|ubc|ubc:=ubc;obtain c|c:=c;clear*-D F V a3 a8 c bad62 c2 d4 d5 d8 h n ubc ucp ubn ubd uei f uds w y;lia;clear*-D F I K Q p b2 c bad62 c2 d4 d8 d9 x n ubc ubn ucd uei f aa uds;lia;obtain c|c:=c;clear*-D a3 b1 c c2 d5 d8 ubc ub3 ucd f;lia;clear*-D p b1 c c2 d8 d9 ubc ub3 ucd uei f;lia;obtain c|c:=c;clear*-D F V a3 a8 c bad62 c2 d4 d5 d8 h n ubc ucp ubn ubd uei f uds w y;lia;clear*-D F I K Q p a8 b2 c bad62 c2 d8 d9 x n ubc ubn uei f aa uds y;lia;clear*-E b1 n ubc;lia;obtain c|c:=c;clear*-D F V a3 p a8 b1 c bad62 c2 d2 d5 d8 h n ucp ubn ubd f uds w y;lia;clear*-D F V p b1 c bad62 c2 d2 d5 d8 d9 x n ucp ubn ubd ucd uei ufF f w y;lia;obtain c|c:=c;clear*-D F Q V a3 a8 c bad62 c2 d5 d6 d8 x h ubn ubd uei f aa w y;lia;clear*-D F Q p b2 c bad62 c2 d6 d8 d9 x ucr ubn ubd uei f aa y;lia;clear*-ucr ucp;lia
 obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-A G I K P W a8 bad62 q d5 h j ucr ucp ubn ubd ucd ufF t;lia;obtain c|c:=c;obtain uei|uei:=uei;clear*-A D V p c bad62 q d2 d5 x ucr ucp ubn ubd uei f w y;lia;obtain c2|c2|c2:=c2;clear*-A D F I K c b9 bad62 c2 d5 d8 x h ab ucp ubn ubd ucd uei f;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-D b1 c c2 d5 d8 n ucp ub3 ucd f;lia;clear*-D F V p a8 b1 c b9 bad62 c2 d2 d5 d8 h n ucp ubn ubd ucd f w y;lia;clear*-D F V c bad62 c2 q d5 d6 d8 x h ucr ucp ubn ubd ucd uei f w y;lia;clear*-A D F V W p c bad62 q d5 d9 x ucp ubn ubd ucd ufF f w y;lia;obtain uei|uei:=uei;obtain udP|udP:=udP;obtain c|c:=c;obtain c7|c7:=c7;clear*-A K P c c7 ub3 ufF udP t w;lia;rcases W with W|W;rcases n with n|n|n;clear*-A D J c bad62 c7 d5 n ubd u y;lia;clear*-D I J K W p a8 c b9 bad62 d2 d5 x e5 h n ubn ubd ufF f t;lia
 clear*-D K W p a8 c b9 bad62 c7 d2 d5 x e5 n ubn ubd ufF f y;lia;clear*-A D P V W p a8 c b9 bad62 c7 d2 d5 ubn ubd f w y;lia;obtain c7|c7:=c7;clear*-D K p a8 c b9 bad62 c7 d0 d2 d9 x ubn ubd ufF f t u w;lia;obtain a6|a6:=a6;rcases n with n|n|n;clear*-G I J K a6 a8 b9 bad62 d0 d6 x h n ab ubd ufF r u y;lia;clear*-G I K P a6 a8 b9 bad62 d0 e5 h j n ud9 ubn ubd ufF t;lia;clear*-D I K p a6 a8 b8 b9 bad62 c7 d2 e5 h n ubn ubd f u;lia;obtain q|q:=q;clear*-D V p a6 a8 c b9 bad62 q d2 d6 d9 e5 ub3 ubn f u w y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-D J K Q p bad62 c7 d0 d2 d6 x n ucr ubd ufF f r u y;lia;clear*-D J K p c bad62 d0 d2 d9 x e5 n ucr ubn ubd ufF f t;lia;clear*-D J K p c bad62 c7 d0 d2 d9 x e5 n ucr ubn ubd ufF f y;lia;clear*-ucr ucp;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;clear*-ucr ucp;lia
 obtain ucd|ucd:=ucd;clear*-G I J K p c b8 bad62 q d6 x h j ucr ucp ubn ubd ucd t;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-D p c b9 bad62 d2 d6 d9 x n ucp ubn ubd ucd f r y;lia;clear*-D p c bad62 q d2 d9 x n ucr ucp ubn ubd f r y;lia;obtain c|c:=c;clear*-D V p a8 c b9 bad62 d2 d5 x ubn ubd uei ufF udP f w y;lia;clear*-D V p a8 c b9 bad62 d2 d9 x ubn ubd uei ufF udP f u w y;lia;obtain c|c:=c;clear*-A D P V p a8 c b9 bad62 d2 d5 ubn ubd uei ufF f w y;lia;clear*-A D V p a8 c b9 bad62 d0 d2 d9 ud9 ubn ubd uei ufF f u w y;lia;rcases W with W|W;obtain udP|udP:=udP;obtain q|q:=q;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P q ucp ub3 u;lia;obtain ufF|ufF:=ufF;clear*-D I V a8 b8 b9 bad62 q d5 d6 h ucp ubn ubd ufF f u w y;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b9 bad62 d0 d6 e5 h j ucp ubn ubd ufF t u;lia;obtain c|c:=c
 clear*-D W a6 b2 c b9 q d5 e5 ub3 f u;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-a6 b9 q n ub3 f r;lia;clear*-D p a6 a8 c b9 bad62 q d2 d9 e5 n ucp ubn ubd f u y;lia;obtain a6|a6:=a6;clear*-G I K P Q a6 a8 b2 b8 bad62 q d6 e5 h j ubn ubd t;lia;obtain c|c:=c;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-A D J K c bad62 d5 d6 ubd udP ub1 r u y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain aa|aa:=aa;clear*-ucp ub3 aa ub1 u;lia;clear*-A D Q W a3 p c bad62 d2 d5 d6 x e5 ubn ubd f aa u y;lia;clear*-A D I K W p c bad62 q d2 d5 d6 x e5 h ucp ubn ubd f u;lia;clear*-D J Q W a3 a6 b2 c bad62 d5 d6 e5 ubn ubd f ub1 y;lia;obtain ufF|ufF:=ufF;clear*-D F V a3 c b9 bad62 q d5 x h ubn ubd ufF udP f ub1 u y;lia;rcases n with n|n|n;clear*-A D J K c bad62 d5 d6 n ubd udP r u y;lia;clear*-D J K W p c bad62 q d2 d5 x e5 n ubn ubd ufF f ub1 t;lia
 obtain c7|c7:=c7;clear*-K c c7 e5 n udP t;lia;clear*-D J K W p c bad62 q c7 d2 d5 x e5 n ubn ubd ufF f y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D W a3 a6 c d5 f ub1;lia;obtain ufF|ufF:=ufF;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain aa|aa:=aa;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;clear*-ubn ub1;lia;clear*-J bad62 x ab ubd f ub1 y;lia;clear*-ucp ub3 aa ub1 u;lia;clear*-D V p a6 b2 c d5 d6 d9 e5 ub3 ufF f ub1 y;lia;clear*-D V a3 a6 d5 ucp ub3 ufF f aa ub1 u w y;lia;clear*-b8 d6 ub3 ub1;lia;clear*-D p a6 c d9 f ub1;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-I K Q a3 p c bad62 d5 d6 x n ubn ubd ufF f aa r t;lia;clear*-D Q a3 p c bad62 d2 d9 x n ubn ubd f aa r y;lia;clear*-D I K p c bad62 q d5 d6 d9 x ucp ubn ubd ufF f r u w;lia;obtain c7|c7:=c7;obtain ucp|ucp|ucp:=ucp
 clear*-b1 ucp ubd;lia;clear*-D K a3 p b2 c bad62 c7 d0 d2 d9 x e5 ucp ubn ubd ufF f t u;lia;clear*-D K p c b9 bad62 q c7 d0 d2 d9 x ucp ubn ubd ufF f t u;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-D J K Q p bad62 c7 d0 d2 d6 x n ucr ubd ufF f r u y;lia;clear*-D J K p c bad62 d0 d2 d9 x e5 n ucr ubn ubd ufF f t;lia;clear*-D J K p c bad62 c7 d0 d2 d9 x e5 n ucr ubn ubd ufF f y;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-ucr ucp;lia;obtain ucd|ucd:=ucd;clear*-G I J K p c b8 bad62 q d6 x h j ucr ucp ubn ubd ucd t;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-D p c b9 bad62 d2 d6 d9 x n ucp ubn ubd ucd f r y;lia;clear*-D p c bad62 q d2 d9 x n ucr ucp ubn ubd f r y;lia;clear*-D F I V W a3 a8 b2 b8 b9 bad62 d5 x h ubn ubd udP f w y;lia;obtain a6|a6:=a6;clear*-A F I K P W a6 a8 b9 bad62 h j ud9 ubn ubd w y;lia
 obtain ufF|ufF:=ufF;clear*-A D J V W a3 p a6 a8 bad62 d2 d5 x ubn ubd ufF f w y;lia;obtain uei|uei:=uei;obtain q|q:=q;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P q ucp ub3 u;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-a6 b9 q n ub3 f r;lia;obtain c|c:=c;clear*-K c c7 e5 n udP t;lia;clear*-G K W p c b9 c7 d0 d9 e5 n ud9 udP r t u;lia;obtain ubc|ubc|ubc|ubc:=ubc;clear*-a6 b9 q d4 ubc ub3 f r u;lia;clear*-a6 b9 q ubc ub3 f r;lia;clear*-D p a8 b9 bad62 q c7 d2 d4 e5 ubc ubn ubd f r u y;lia;rcases n with n|n|n;clear*-J b1 bad62 d6 n ab ubc ubd f y;lia;clear*-A E I K P W a6 b1 b9 bad62 q c7 h n ubc ubn f r t;lia;clear*-E b1 n ubc;lia;clear*-D V p a6 a8 b9 bad62 q d2 d5 ucp ubn ubd uei udP f u w y;lia;obtain ucd|ucd:=ucd;obtain c7|c7:=c7;clear*-G K P Q p a8 bad62 q c7 d0 d2 j ubn ubd ucd ufF t;lia
 clear*-A D P Q W p a8 b2 bad62 q c7 d2 e5 ubn ubd ucd f y;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-A D J K P W p a8 b9 bad62 d0 d2 n ubn ubd ucd ufF f r w;lia;obtain udP|udP:=udP;obtain c|c:=c;obtain c7|c7:=c7;clear*-K c c7 e5 n udP t;lia;obtain c2|c2|c2:=c2;clear*-D J K P Q W c b8 bad62 c2 d5 d8 n ubn ubd ucd udP f t;lia;clear*-D J p a8 b1 c bad62 c2 q c7 d2 d5 d8 x e5 n ubn ubd f y;lia;clear*-D K W p a8 b2 c bad62 c2 q c7 d2 d5 d8 x n ubn ubd udP f u;lia;clear*-A D K W p c bad62 q d0 d2 d9 x e5 n ubn ubd ucd udP f t u;lia;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;obtain aa|aa:=aa;obtain c2|c2|c2:=c2;clear*-D V W p a8 bad62 c2 d2 d5 d8 x ucp ubn ubd ucd udP f aa w y;lia;clear*-D V p b1 b2 bad62 c2 d2 d5 d8 x ucp ubn ubd ucd uei udP f aa u w y;lia;clear*-D V W p a8 b2 bad62 c2 d2 d5 d8 x n ucp ubn ubd udP f u w y;lia;clear*-A D J Q V a3 p bad62 d2 d5 x ubn ubd uei udP f aa w y;lia
 clear*-A D V p bad62 q d2 d5 x ucp ubn ubd ucd uei udP f u w y;lia;obtain q|q:=q;obtain ucp|ucp|ucp:=ucp;clear*-b1 ucp ubd;lia;clear*-P q ucp ub3 u;lia;obtain ucd|ucd:=ucd;clear*-A D P p a8 b9 bad62 d2 ud9 ucp ubn ubd ucd uei f w y;lia;obtain c2|c2|c2:=c2;clear*-D I K P p a8 b9 bad62 c2 q d2 d6 d8 h ubn ubd uei f r t w;lia;obtain uds|uds:=uds;clear*-A D P p a8 b9 bad62 q d2 ab ubn ubd uei f uds w y;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-D I K P p a8 b1 b9 bad62 c2 q d2 d8 h n ubn ucd uei f uds r w;lia;obtain ubc|ubc|ubc|ubc:=ubc;clear*-D p b9 bad62 c2 q d2 d4 d8 x ubc ubn ubd uei f uds r u w y;lia;clear*-D I K P p a8 b1 b9 bad62 c2 q d2 d8 h ubc ubn ucd uei f uds r w;lia;obtain udP|udP:=udP;obtain c|c:=c;clear*-D K p a8 c b9 bad62 c2 q d2 d4 d5 d8 e5 ubc ubn ubd udP f t u;lia;clear*-D K p a8 b2 c b9 bad62 c2 q d0 d2 d8 d9 e5 n ubc ubn ubd uei udP f u;lia
 clear*-D V p a8 b2 b9 bad62 c2 q d2 d4 d5 d8 ubc ubn ubd udP f u w y;lia;clear*-E b1 n ubc;lia;obtain c|c:=c;clear*-D p a8 b2 c b9 bad62 c2 d2 d5 d6 d8 x ubn ubd uei f u w y;lia;clear*-D p b2 c b9 bad62 c2 q d2 d6 d8 d9 x ubn ubd ucd uei f u y;lia;obtain ucr|ucr|ucr:=ucr;clear*-b1 ucr ubd;lia;rcases n with n|n|n;clear*-A D J Q p b2 bad62 d2 d6 x n ucr ubd uei f r w y;lia;clear*-A D J P a3 p a8 bad62 q d2 n ubn ubd uei f r w y;lia;clear*-A D J Q p b2 bad62 d2 x n ucr ubn ubd uei f r w y;lia;obtain uds|uds:=uds;clear*-A D P p a8 b9 bad62 d2 d6 ubn uei f uds r w y;lia;obtain c|c:=c;obtain c2|c2|c2:=c2;clear*-D K P p a8 c b9 bad62 c2 d2 d5 d8 ubn ubd uei ufF f uds t;lia;rcases n with n|n|n;clear*-J bad62 x n ab ubd f y;lia;clear*-D K P p a8 b1 c b9 bad62 c2 d2 d5 d8 n ubn ubd uei ufF f uds w;lia;obtain udP|udP:=udP;obtain c7|c7:=c7;clear*-K c c7 e5 n udP t;lia;clear*-D J p b1 c bad62 c2 q c7 d2 d5 d8 x e5 n ucr ubn ubd f y;lia
 clear*-D J V p b1 b2 bad62 c2 q d2 d5 d8 x n ucr ubn ubd udP f w y;lia;clear*-D p b2 c bad62 c2 q d2 d5 d6 d8 x ucr ubn ubd uei f u w y;lia;clear*-A D a3 p b2 c bad62 q d2 d9 x ucr ubn ubd uei f r y;lia
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
lemma r71qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have aa:=row_d r pr;simp only[grade] at aa;have c:=r.data.site;have t:=r.bs;have x:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have q:=r.data.plane_upper;have ab:=r.data.determinant;have ae:=r.data.companion;have af:=r.data.source;have ac:=r.data.second_source;have ag:=r.data.denominator;have j:=r.data.second_factor;have ar:=r.data.second_wronskian;have au:=r.data.polar;have ah:=r.data.polar_lower;have av:=r.data.leading_odd;have ai:=r.data.quartic;have aj:=r.data.fourth;have aw:=r.data.second_companion;have ak:=r.data.parity37;have al:=r.g0;have ax:=r.g1;have ad:=r.node;have p:=r.par;have ay:=r.s0;have n:=r.ke;have am:=r.boost;have an:=r.h0;have ao:=r.hc;have ap:=r.tp;have az:=r.ro;have aq:=r.one;have aA:=r.sharp;have aB:=r.sharper;have tr:=r.tr;have red:=r.red;have aC:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd⟩⟩:=he;subst zd;refine uDwb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-c;omega
 .clear*-c;omega
 .clear*-c;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-x;omega
 .clear*-x;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r9;omega
 .clear*-q r8;omega
 .clear*-ab;omega
 .clear*-ac j;omega
 .clear*-ac j;omega
 .clear*-j r44 r6 r7;omega
 .clear*-al;omega
 .clear*-ag;omega
 .clear*-r45;omega
 .clear*-ap;omega
 .clear*-aj;omega
 .clear*-j ai r44 r7;omega
 .clear*-q ae r8 r9;omega
 .clear*-q ah r8 r9;omega
 .clear*-c t am;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-ez;omega
 .clear*-ty;omega
 .clear*-tw;omega
 .clear*-ex ey je op we;omega
 .clear*-nc;omega
 .clear*-nd;omega
 .clear*-pa;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-aa;omega
 .clear*-ak n c ab;omega
 .clear*-ad r44 j c;omega
 .clear*-c r7 r6 x af;omega
 .clear*-ad r44 j c;omega
 .clear*-c;omega
 .clear*-t c;omega
 .clear*-t c;omega
 .clear*-n p j na nb;omega
 .clear*-n p j na nb;omega
 .clear*-n p j na nb;omega
 .clear*-n p j na nb;omega
 .clear*-r47;omega
 .clear*-;omega
 .clear*-aq;omega
 .clear*-n;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQb71
