import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionQa71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionQa71
section ProofsCompanionQb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mY7{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<=i)
 (b1:0<=-i+e)
 (d4:0<=1-e)
 (y:0<=H)
 (t:0<=1-i-H)
 (P:0<=a)
 (a8:0<=a-z)
 (E:0<=z)
 (e1:0<=1-z)
 (b8:0<=m)
 (b2:sX o g m)
 (d6:0<=k+2*i-m)
 (Q:0<=-2*d+o)
 (b9:0<=1+2*d-o)
 (u:aab a d o i)
 (a3:0<=g)
 (a5:0<=yy)
 (j:0<=-l+2*s-o)
 (A:0<=k+3*i+T)
 (d8:tZ T π₀)
 (c2:a6S a i π₀ e m d o)
 (r:sR l i m)
 (e5:CJ a i R m)
 (n:NP b m k i)
 (V:Dy k a R H xr)
 (K:tC k a R H xr)
 (G:AD l a o R g yr)
 (D:tO l a o R g yr)
 (d5:BL a o R T g uu)
 (d0:GC a o R T g uu)
 (d9:0<=a-o-yy+R-g+zz)
 (h:DV a o yy R g zz)
 (w:Pq xr yr)
 (C:Gp yr uu zz)
 (d2:0<=1+yy+v-g)
 (F:PD yy v g zz)
 (I:Pa yy v g xr yr zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:bZAY R T)
 (a6:oS s)
 (c6:Ms d)
 (c7:oS yr)
 (M:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (wb:Ha a e i m k z)
 (U:Gk e g o d)
 (we:0<=1+o)
 (x:aqx e o d g)
 (wc:0<=1-i)
 (B:0<=1-b)
 (q:EZ b i)
 (wa:Mh s)
 (S:abp R T)
 (L:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(2))
 (O:0<=(-2)-(k-1*xr-1*uu)\/0<=(k-1*xr-1*uu)-(0))
 (c:eU9 s l o)
 (p:ab4 d)
 (N:bZO b a k R)
 (wd:0<=-k\/0<=k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! f;rcases c with c|c;obtain q|q:=q;obtain c6|c6:=c6;clear*-G I J K P a8 b2 b8 b9 f c6 d6 h M q c u y;lia;clear*-G I J K a3 a8 b0 b8 f c6 d6 h j M q c u y;lia;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-G I K P a8 b2 b8 f d6 e5 h j x B q c t u;lia;obtain L|L:=L;clear*-G I K P a8 b8 b9 f d5 d6 h j we x B q L c t;lia;clear*-G I K P a8 b9 f d0 d6 e5 h j we x B q L c t;lia;obtain q|q:=q;obtain a6|a6:=a6;obtain c6|c6:=c6;clear*-J P a8 b9 f c6 M q c u y;lia;clear*-G I J K a3 a6 a8 b0 b8 f c6 d6 h j M q u y;lia;obtain c6|c6:=c6;clear*-J P a8 b9 f c6 M q c u y;lia;obtain wd|wd:=wd;clear*-G I J K a3 a6 a8 b0 f d6 e1 h M q c wd r;lia;rcases w with w|w;obtain C|C:=C;clear*-A D F J V a8 b0 C f d5 h q c wd w y;lia;clear*-D V a5 b0 C f c6 d2 d9 e1 q c wd w y;lia;obtain C|C:=C
 clear*-A D J b0 C f d5 q u w y;lia;clear*-D J a5 b0 C b9 f d2 d6 d9 e1 q c wd r u w y;lia;rcases w with w|w;obtain L|L:=L;rcases W with W|W;obtain O|O:=O;obtain x|x|x:=x;clear*-b1 x q;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b2 b8 f d5 d6 h j x B q L t u;lia;obtain C|C:=C;obtain p|p:=p;obtain N|N|N|N|N|N|N:=N;clear*-B N;lia;clear*-A D J K C f d5 d6 q O N r u y;lia;clear*-x wc p N u;lia;clear*-D V W a3 a6 b2 C b8 d5 d6 wc L c N y;lia;clear*-D V a3 a6 C d5 x wc L O c p N u y;lia;clear*-b8 d6 wc N;lia;clear*-D W a3 a6 C d5 c N;lia;clear*-A D I K Q a3 C f d5 e1 h B q L O c p t;lia;obtain p|p:=p;obtain N|N|N|N|N|N|N:=N;clear*-B N;lia;clear*-J f e1 M q c N y;lia
 clear*-x wc p N u;lia;clear*-D V a5 a6 b2 C d5 d6 d9 e5 wc L c N y;lia;clear*-D V a5 a6 C d5 d9 x wc L c p N u w y;lia;clear*-b8 d6 wc N;lia;clear*-D a5 a6 C d9 c N;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-I K Q a3 a5 C f d5 d6 e1 n B q L c p r t;lia;clear*-D Q a3 a5 C f d2 d9 e1 n B q c p r y;lia;obtain C|C:=C;clear*-D I W a8 C b8 b9 f d5 d6 e1 h x B q L c u y;lia;obtain c6|c6:=c6;clear*-D I a5 a8 C b8 b9 f c6 d5 d6 d9 x B q L c u y;lia;clear*-D I K a5 C b9 f c6 d5 d6 d9 e1 x B q L c r t u;lia;obtain a6|a6:=a6;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-G I K P W a6 a8 b2 b8 f d5 d6 h j x B q O t u;lia;clear*-G I K W a6 a8 b9 f d5 h j M we x B q O t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 f c6 d5 M B q L c u w y;lia
 obtain C|C:=C;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-D F I V W a3 a6 C f d5 e1 h x B q O c u y;lia;clear*-D I W C b9 f c6 d5 e1 h x B q L O c u y;lia;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-D F I V W a3 a5 a6 C f d5 d9 e1 x B q O c u y;lia;clear*-D I W a5 C b9 f c6 d5 d9 e1 x B q L O c u y;lia;obtain a6|a6:=a6;obtain c2|c2|c2:=c2;clear*-G I K P W a6 a8 b2 b8 b9 f c2 d8 h M B q t;lia;clear*-A G I K P W a6 a8 b1 b2 b9 f c2 d8 h j we B q t;lia;clear*-G I K P W a6 a8 b2 b9 f c2 d6 d8 h j M we B q t;lia;obtain c6|c6:=c6;clear*-D V a6 a8 b9 f c6 d5 M B q L c u w y;lia;obtain U|U|U:=U;clear*-b1 U q;lia;obtain x|x|x:=x;clear*-b1 x q;lia;obtain p|p:=p;clear*-A D V W a6 a8 f M U x wc B c p w y;lia
 obtain S|S:=S;obtain C|C:=C;obtain c2|c2|c2:=c2;clear*-A D I K Q W a3 a8 C f c2 d5 d8 e1 h B q c p t;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-A D I K P Q W a3 a8 b1 C f c2 d5 d8 h n B q c p t;lia;clear*-D Q V a3 a5 b1 C f c2 d2 d5 d8 e1 n B q S c p w y;lia;clear*-D F Q V W a3 a5 C f c2 d2 d5 d6 d8 e1 h B q c p w y;lia;clear*-A D Q V W a3 a5 C f d2 d9 e1 B q c p w y;lia;obtain c2|c2|c2:=c2;obtain C|C:=C;clear*-A D I K Q a3 a8 C f c2 d5 d8 e1 h B q S c p t;lia;clear*-A D F I K a3 a5 a6 C f c2 d8 d9 e1 B q S c p u;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;obtain C|C:=C;clear*-A D I K P Q a3 a8 b1 C f c2 d5 d8 h n B q S c p t;lia;clear*-A D I K P Q a5 a6 a8 b1 b2 C f c2 d8 d9 n B S c p t;lia;obtain wa|wa:=wa;clear*-F G I K P Q a3 a8 b1 f c2 d8 h j n B q wa S p t;lia
 obtain wd|wd:=wd;obtain wb|wb|wb|wb:=wb;obtain C|C:=C;clear*-D F V a3 a8 C f c2 d4 d5 d8 h n wb x B q S c wd w y;lia;clear*-D F I K Q a5 b2 C f c2 d4 d8 d9 e1 n wb B wa S c p wd;lia;obtain C|C:=C;clear*-D a3 b1 C c2 d5 d8 wb wc wa c;lia;clear*-D a5 b1 C c2 d8 d9 wb wc wa S c;lia;obtain C|C:=C;clear*-D F V a3 a8 C f c2 d4 d5 d8 h n wb x B q S c wd w y;lia;clear*-D F I K Q a5 a8 b2 C f c2 d8 d9 e1 n wb B S c p wd y;lia;clear*-E b1 n wb;lia;obtain C|C:=C;clear*-D F V a3 a5 a8 b1 C f c2 d2 d5 d8 h n x B q c wd w y;lia;clear*-D F V a5 b1 C f c2 d2 d5 d8 d9 e1 n x B q wa S L c w y;lia;obtain C|C:=C;clear*-D F Q V a3 a8 C f c2 d5 d6 d8 e1 h B q S c p w y;lia;clear*-D F Q a5 b2 C f c2 d6 d8 d9 e1 U B q S c p y;lia;clear*-U x;lia
 obtain x|x|x:=x;clear*-b1 x q;lia;clear*-U x;lia;obtain wa|wa:=wa;clear*-A G I K P W a8 f c6 d5 h j U x B q wa L t;lia;obtain C|C:=C;obtain S|S:=S;clear*-A D V a5 C f c6 d2 d5 e1 U x B q S c w y;lia;obtain c2|c2|c2:=c2;clear*-A D F I K C b9 f c2 d5 d8 e1 h M x B q wa S c;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-D b1 C c2 d5 d8 n x wc wa c;lia;clear*-D F V a5 a8 b1 C b9 f c2 d2 d5 d8 h n x B q wa c w y;lia;clear*-D F V C f c2 c6 d5 d6 d8 e1 h U x B q wa S c w y;lia;clear*-A D F V W a5 C f c6 d5 d9 e1 x B q wa L c w y;lia;obtain S|S:=S;obtain O|O:=O;obtain C|C:=C;obtain c7|c7:=c7;clear*-A K P C c7 wc L O t w;lia;rcases W with W|W;rcases n with n|n|n;clear*-A D J C f c7 d5 n q u y;lia;clear*-D I J K W a5 a8 C b9 f d2 d5 e1 e5 h n B q L c t;lia
 clear*-D K W a5 a8 C b9 f c7 d2 d5 e1 e5 n B q L c y;lia;clear*-A D P V W a5 a8 C b9 f c7 d2 d5 B q c w y;lia;obtain c7|c7:=c7;clear*-D K a5 a8 C b9 f c7 d0 d2 d9 e1 B q L c t u w;lia;obtain a6|a6:=a6;rcases n with n|n|n;clear*-G I J K a6 a8 b9 f d0 d6 e1 h n M q L r u y;lia;clear*-G I K P a6 a8 b9 f d0 e5 h j n we B q L t;lia;clear*-D I K a5 a6 a8 b8 b9 f c7 d2 e5 h n B q c u;lia;obtain c6|c6:=c6;clear*-D V a5 a6 a8 C b9 f c6 d2 d6 d9 e5 wc B c u w y;lia;obtain x|x|x:=x;clear*-b1 x q;lia;obtain U|U|U:=U;clear*-b1 U q;lia;rcases n with n|n|n;clear*-D J K Q a5 f c7 d0 d2 d6 e1 n U q L c r u y;lia;clear*-D J K a5 C f d0 d2 d9 e1 e5 n U B q L c t;lia;clear*-D J K a5 C f c7 d0 d2 d9 e1 e5 n U B q L c y;lia;clear*-U x;lia;obtain U|U|U:=U;clear*-b1 U q;lia;clear*-U x;lia
 obtain wa|wa:=wa;clear*-G I J K a5 C b8 f c6 d6 e1 h j U x B q wa t;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-D a5 C b9 f d2 d6 d9 e1 n x B q wa c r y;lia;clear*-D a5 C f c6 d2 d9 e1 n U x B q c r y;lia;obtain C|C:=C;clear*-D V a5 a8 C b9 f d2 d5 e1 B q S L O c w y;lia;clear*-D V a5 a8 C b9 f d2 d9 e1 B q S L O c u w y;lia;obtain C|C:=C;clear*-A D P V a5 a8 C b9 f d2 d5 B q S L c w y;lia;clear*-A D V a5 a8 C b9 f d0 d2 d9 we B q S L c u w y;lia;rcases W with W|W;obtain O|O:=O;obtain c6|c6:=c6;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-P c6 x wc u;lia;obtain L|L:=L;clear*-D I V a8 b8 b9 f c6 d5 d6 h x B q L c u w y;lia;obtain a6|a6:=a6;clear*-G I K P a6 a8 b9 f d0 d6 e5 h j x B q L t u;lia;obtain C|C:=C
 clear*-D W a6 b2 C b9 c6 d5 e5 wc c u;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-a6 b9 c6 n wc c r;lia;clear*-D a5 a6 a8 C b9 f c6 d2 d9 e5 n x B q c u y;lia;obtain a6|a6:=a6;clear*-G I K P Q a6 a8 b2 b8 f c6 d6 e5 h j B q t;lia;obtain C|C:=C;obtain N|N|N|N|N|N|N:=N;clear*-B N;lia;clear*-A D J K C f d5 d6 q O N r u y;lia;obtain x|x|x:=x;clear*-b1 x q;lia;obtain p|p:=p;clear*-x wc p N u;lia;clear*-A D Q W a3 a5 C f d2 d5 d6 e1 e5 B q c p u y;lia;clear*-A D I K W a5 C f c6 d2 d5 d6 e1 e5 h x B q c u;lia;clear*-D J Q W a3 a6 b2 C f d5 d6 e5 B q c N y;lia;obtain L|L:=L;clear*-D F V a3 C b9 f c6 d5 e1 h B q L O c N u y;lia;rcases n with n|n|n;clear*-A D J K C f d5 d6 n q O r u y;lia;clear*-D J K W a5 C f c6 d2 d5 e1 e5 n B q L c N t;lia
 obtain c7|c7:=c7;clear*-K C c7 e5 n O t;lia;clear*-D J K W a5 C f c6 c7 d2 d5 e1 e5 n B q L c y;lia;clear*-b8 d6 wc N;lia;clear*-D W a3 a6 C d5 c N;lia;obtain L|L:=L;obtain x|x|x:=x;clear*-b1 x q;lia;obtain p|p:=p;obtain N|N|N|N|N|N|N:=N;clear*-B N;lia;clear*-J f e1 M q c N y;lia;clear*-x wc p N u;lia;clear*-D V a5 a6 b2 C d5 d6 d9 e5 wc L c N y;lia;clear*-D V a3 a6 d5 x wc L c p N u w y;lia;clear*-b8 d6 wc N;lia;clear*-D a5 a6 C d9 c N;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-I K Q a3 a5 C f d5 d6 e1 n B q L c p r t;lia;clear*-D Q a3 a5 C f d2 d9 e1 n B q c p r y;lia;clear*-D I K a5 C f c6 d5 d6 d9 e1 x B q L c r u w;lia;obtain c7|c7:=c7;obtain x|x|x:=x
 clear*-b1 x q;lia;clear*-D K a3 a5 b2 C f c7 d0 d2 d9 e1 e5 x B q L c t u;lia;clear*-D K a5 C b9 f c6 c7 d0 d2 d9 e1 x B q L c t u;lia;obtain U|U|U:=U;clear*-b1 U q;lia;rcases n with n|n|n;clear*-D J K Q a5 f c7 d0 d2 d6 e1 n U q L c r u y;lia;clear*-D J K a5 C f d0 d2 d9 e1 e5 n U B q L c t;lia;clear*-D J K a5 C f c7 d0 d2 d9 e1 e5 n U B q L c y;lia;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-U x;lia;obtain wa|wa:=wa;clear*-G I J K a5 C b8 f c6 d6 e1 h j U x B q wa t;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-D a5 C b9 f d2 d6 d9 e1 n x B q wa c r y;lia;clear*-D a5 C f c6 d2 d9 e1 n U x B q c r y;lia;clear*-D F I V W a3 a8 b2 b8 b9 f d5 e1 h B q O c w y;lia;obtain a6|a6:=a6;clear*-A F I K P W a6 a8 b9 f h j we B q w y;lia
 obtain L|L:=L;clear*-A D J V W a3 a5 a6 a8 f d2 d5 e1 B q L c w y;lia;obtain S|S:=S;obtain c6|c6:=c6;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-P c6 x wc u;lia;obtain O|O:=O;obtain c7|c7:=c7;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-a6 b9 c6 n wc c r;lia;obtain C|C:=C;clear*-K C c7 e5 n O t;lia;clear*-G K W a5 C b9 c7 d0 d9 e5 n we O r t u;lia;obtain wb|wb|wb|wb:=wb;clear*-a6 b9 c6 d4 wb wc c r u;lia;clear*-a6 b9 c6 wb wc c r;lia;clear*-D a5 a8 b9 f c6 c7 d2 d4 e5 wb B q c r u y;lia;rcases n with n|n|n;clear*-J b1 f d6 n M wb q c y;lia;clear*-A E I K P W a6 b1 b9 f c6 c7 h n wb B c r t;lia;clear*-E b1 n wb;lia;clear*-D V a5 a6 a8 b9 f c6 d2 d5 x B q S O c u w y;lia;obtain wa|wa:=wa;obtain c7|c7:=c7;clear*-G K P Q a5 a8 f c6 c7 d0 d2 j B q wa L t;lia
 clear*-A D P Q W a5 a8 b2 f c6 c7 d2 e5 B q wa c y;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-A D J K P W a5 a8 b9 f d0 d2 n B q wa L c r w;lia;obtain O|O:=O;obtain C|C:=C;obtain c7|c7:=c7;clear*-K C c7 e5 n O t;lia;obtain c2|c2|c2:=c2;clear*-D J K P Q W C b8 f c2 d5 d8 n B q wa O c t;lia;clear*-D J a5 a8 b1 C f c2 c6 c7 d2 d5 d8 e1 e5 n B q c y;lia;clear*-D K W a5 a8 b2 C f c2 c6 c7 d2 d5 d8 e1 n B q O c u;lia;clear*-A D K W a5 C f c6 d0 d2 d9 e1 e5 n B q wa O c t u;lia;obtain x|x|x:=x;clear*-b1 x q;lia;obtain p|p:=p;obtain c2|c2|c2:=c2;clear*-D V W a5 a8 f c2 d2 d5 d8 e1 x B q wa O c p w y;lia;clear*-D V a5 b1 b2 f c2 d2 d5 d8 e1 x B q wa S O c p u w y;lia;clear*-D V W a5 a8 b2 f c2 d2 d5 d8 e1 n x B q O c u w y;lia;clear*-A D J Q V a3 a5 f d2 d5 e1 B q S O c p w y;lia
 clear*-A D V a5 f c6 d2 d5 e1 x B q wa S O c u w y;lia;obtain c6|c6:=c6;obtain x|x|x:=x;clear*-b1 x q;lia;clear*-P c6 x wc u;lia;obtain wa|wa:=wa;clear*-A D P a5 a8 b9 f d2 we x B q wa S c w y;lia;obtain c2|c2|c2:=c2;clear*-D I K P a5 a8 b9 f c2 c6 d2 d6 d8 h B q S c r t w;lia;obtain wd|wd:=wd;clear*-A D P a5 a8 b9 f c6 d2 M B q S c wd w y;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-D I K P a5 a8 b1 b9 f c2 c6 d2 d8 h n B wa S c wd r w;lia;obtain wb|wb|wb|wb:=wb;clear*-D a5 b9 f c2 c6 d2 d4 d8 e1 wb B q S c wd r u w y;lia;clear*-D I K P a5 a8 b1 b9 f c2 c6 d2 d8 h wb B wa S c wd r w;lia;obtain O|O:=O;obtain C|C:=C;clear*-D K a5 a8 C b9 f c2 c6 d2 d4 d5 d8 e5 wb B q O c t u;lia;clear*-D K a5 a8 b2 C b9 f c2 c6 d0 d2 d8 d9 e5 n wb B q S O c u;lia
 clear*-D V a5 a8 b2 b9 f c2 c6 d2 d4 d5 d8 wb B q O c u w y;lia;clear*-E b1 n wb;lia;obtain C|C:=C;clear*-D a5 a8 b2 C b9 f c2 d2 d5 d6 d8 e1 B q S c u w y;lia;clear*-D a5 b2 C b9 f c2 c6 d2 d6 d8 d9 e1 B q wa S c u y;lia;obtain U|U|U:=U;clear*-b1 U q;lia;rcases n with n|n|n;clear*-A D J Q a5 b2 f d2 d6 e1 n U q S c r w y;lia;clear*-A D J P a3 a5 a8 f c6 d2 n B q S c r w y;lia;clear*-A D J Q a5 b2 f d2 e1 n U B q S c r w y;lia;obtain wd|wd:=wd;clear*-A D P a5 a8 b9 f d2 d6 B S c wd r w y;lia;obtain C|C:=C;obtain c2|c2|c2:=c2;clear*-D K P a5 a8 C b9 f c2 d2 d5 d8 B q S L c wd t;lia;rcases n with n|n|n;clear*-J f e1 n M q c y;lia;clear*-D K P a5 a8 b1 C b9 f c2 d2 d5 d8 n B q S L c wd w;lia;obtain O|O:=O;obtain c7|c7:=c7;clear*-K C c7 e5 n O t;lia;clear*-D J a5 b1 C f c2 c6 c7 d2 d5 d8 e1 e5 n U B q c y;lia
 clear*-D J V a5 b1 b2 f c2 c6 d2 d5 d8 e1 n U B q O c w y;lia;clear*-D a5 b2 C f c2 c6 d2 d5 d6 d8 e1 U B q S c u w y;lia;clear*-A D a3 a5 b2 C f c6 d2 d9 e1 U B q S c r y;lia
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTJ(r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have n:=dNU r pr
 simp only[grade] at n
 have p:=r.data.site
 have M:=r.bs
 have F:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have t:=r.data.plane_upper
 have u:=r.data.determinant
 have B:=r.data.OU
 have C:=r.data.source
 have x:=r.data.second_source
 have D:=r.data.denominator
 have c:=r.data.second_factor
 have wa:=r.data.second_wronskian
 have wb:=r.data.polar
 have E:=r.data.polar_lower
 have wc:=r.data.leading_odd
 have G:=r.data.quartic
 have I:=r.data.GW
 have wd:=r.data.second_companion
 have K:=r.data.parity37
 have L:=r.g0
 have wf:=r.g1
 have A:=r.node
 have q:=r.par
 have wg:=r.s0
 have j:=r.ke
 have N:=r.lI
 have O:=r.h0
 have S:=r.hc
 have U:=r.tp
 have wh:=r.ro
 have V:=r.one
 have wi:=r.sharp
 have wj:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wk:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine mY7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-O;omega
 ·clear*-S;omega
 ·clear*-F;omega
 ·clear*-F;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-t r8;omega
 ·clear*-u;omega
 ·clear*-x c;omega
 ·clear*-x c;omega
 ·clear*-c r44 r6 r7;omega
 ·clear*-L;omega
 ·clear*-D;omega
 ·clear*-r45;omega
 ·clear*-U;omega
 ·clear*-I;omega
 ·clear*-c G r44 r7;omega
 ·clear*-t B r8 r9;omega
 ·clear*-t E r8 r9;omega
 ·clear*-p M N;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-n;omega
 ·clear*-K j p u;omega
 ·clear*-A r44 c p;omega
 ·clear*-p r7 r6 F C;omega
 ·clear*-A r44 c p;omega
 ·clear*-p;omega
 ·clear*-M p;omega
 ·clear*-M p;omega
 ·clear*-j q c na nb;omega
 ·clear*-j q c na nb;omega
 ·clear*-j q c na nb;omega
 ·clear*-j q c na nb;omega
 ·clear*-r47;omega
 ·clear*-;omega
 ·clear*-V;omega
 ·clear*-j;omega
