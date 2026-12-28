import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofE6463x120p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgZ:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;linarith only[ζ,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,l,un,erz,j];linarith only[ζ,h.q.hc,h.q.he.1,h.b0,h.so,l,h.pay.floor,un,ez,erz,az,hz.hw,j];linarith only[ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,l,un,ez,kwz,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain y|y:=step53 k 2;rcases h.vCases with l|⟨l,u0,o,u1,u2,u3⟩;linarith only[ζ,n,h.q.he.1,s,h.q.hr,h.b0,h.so,t,x,un,hg,hw,l];obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,n,s,h.b0,h.so,t,x,un,hg,ie,l,o,j];linarith only[h.q.hv.2,hw,y,l,j];obtain l|l:=h.byR74 0;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,n,s,h.b0,t,x,un,uv,hg,ie,y,l,j];linarith only[ζ,n,h.q.hv.2,h.b0,h.pay.floor,un,uv,av,rb,hg,ie,hw,l,j];obtain j|j:=step53 k 3;rcases h.vCases with m|⟨m,u4,u5,d,u6,u7⟩;linarith only[ζ,n,h.q.he.1,s,h.b0,h.so,t,x,un,hg,hw,y,m];linarith only[ζ,n,s,h.b0,t,x,un,hg,ie,l,j,m,d];obtain m|m:=h.byR74 1;linarith only[ζ,n,s,h.b0,t,x,un,uv,hg,ie,hw,j,m];linarith only[ζ,n,s,h.b0,h.so,t,x,un,uv,hg,ie,hw,m]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.pay.pole.1
  have o:=h.q.hc
  have u0:=h.q.hi
  have u4:=h.q.hv.1
  have u6:=h.pay.pos
  have u9:=h.q.hv.2
  have v0:=h.q.he.2
  have v2:=h.q.he.1
  have v5:=high.w5
  have v7:=h.q.ha
  have v9:=high.w2
  have y0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  obtain u2|u2:=h.byR74 21
  ·obtain m|m:=step53 r 42;exact FQ.f6 Yb 0 u4 u9 v7 hg ie lm m;rcases h.vCases with n|⟨n,u5,y9,w0,w1,w3⟩;rcases h.bucket hg with l|⟨l,y4⟩|⟨l,y4⟩|⟨l,y4⟩;obtain y|y:=ubV hb0 (by decide) 2;linarith only[v0,u4,u9,v7,h.b0,h.so,hg,j,u2,y];rcases h.ubv high.toHigh53 with ⟨t,d⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1,y6⟩|⟨t,d,v1,u1,y6⟩;rcases h.cash67 with s|⟨s,y7⟩;exact FQ.f1 Y8 0 t s;linarith only[ζ,o,u9,h.b0,y0,un,lm,j,u2,m,n,l,y,y7];linarith only[ζ,o,h.b0,x,un,j,u2,m,n,l,y,d,v1,u1];linarith only[ζ,o,v0,h.b0,x,un,lm,j,u2,n,l,y,d,u1];linarith only[u4,u9,hg,ie,lm,j,u2,d];linarith only[u4,u9,hg,ie,lm,j,u2,d];exact FQ.f6 Yb 1 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 2 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 3 v0 u4 u9 v7 lm u2 l;linarith only[v0,u9,hg,j,v9,u2,n,u5]
  ·rcases h.vCases with m|⟨m,v4,w4,y5,w6,w7⟩
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;obtain l|l:=ubV hb0 (by decide) 2;obtain y|y:=h.byR74 25;obtain t|t:=step53 k 37;obtain s|s:=ubV hb0 (by decide) 1;linarith only[v0,u4,u9,v7,h.b0,h.so,hg,j,y,s];linarith only[u4,u9,v7,h.b0,h.so,hg,j,t,s];obtain s|s:=step53 i 0;linarith only[v0,u4,v7,h.b0,hg,la,j,l,y,s];linarith only[ζ,o,h.b0,u6,x,un,hg,ie,m,l,y,t,s];rcases h.ueM high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;obtain s|s:=h.byT74 0;linarith only[ζ,o,v2,u4,h.b0,h.so,u6,av,hg,ie,j,l,t,s];obtain u7|u7:=step53 k 38;linarith only[ζ,o,v2,u4,h.b0,h.so,u6,un,hg,ie,y,s,u7];linarith only[ζ,o,v2,u0,h.b0,h.so,u6,un,hg,m,l,s,u7];obtain s|s:=step53 k 38;linarith only[ζ,o,v2,u4,h.b0,h.so,u6,x,un,hg,ie,y,s];linarith only[ζ,o,v2,u0,h.b0,u6,x,un,j,m,n,l,t,s];obtain s|s:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y9 0 ay d s;obtain u7|u7:=step53 r 52;linarith only[u4,h.b0,h.so,hg,ie,j,l,y,d,u7];obtain v3|v3:=h.byR74 26;linarith only[ζ,o,u0,h.b0,h.so,u6,x,un,hg,m,l,u7,v3];linarith only[ζ,o,v2,u0,h.b0,h.so,u6,x,un,hg,m,l,v3];linarith only[ζ,o,v0,u4,u9,h.b0,h.so,x,y0,un,hg,j,l,v1];rcases h.ubv high.toHigh53 with ⟨y,u3⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8,y8⟩|⟨y,u3,y1,v8,y8⟩;rcases h.cash67 with t|⟨t,d⟩;exact FQ.f1 Y8 0 y t;linarith only[ζ,o,v2,h.b0,y0,un,ie,lm,j,v5,m,n,l,d];linarith only[ζ,o,v2,u0,h.b0,x,un,j,u2,m,n,l,u3,v8];rcases h.ueM high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;exact FQ.f1 Y8 1 y t;linarith only[u0,j,u2,m,n,u3,y1,t];linarith only[ζ,o,u0,h.b0,x,un,j,u2,m,n,l,u3,v1,u1];obtain s|s:=step53 i 0;obtain u7|u7:=step53 a 18;obtain v3|v3:=ubS (ubj a) (by decide) 8;obtain u8|u8:=h.byR74 25;obtain y2|y2:=step53 a 14;obtain y3|y3:=ubS (ubj a) (by decide) 6;obtain v6|v6:=h.byR74 24;linarith only[ζ,o,h.b0,x,un,j,v5,m,n,l,u3,u1,s,v6];linarith only[ζ,o,u0,h.b0,x,un,ay,j,m,n,l,u3,u1,y3,v6];obtain v6|v6:=step53 r 50;linarith only[ya,hg,j,v5,m,u3,s,y3,v6];linarith only[ζ,o,v0,u0,h.b0,x,un,j,m,n,l,u1,y2,v6];linarith only[ζ,o,h.b0,x,un,j,v5,m,n,l,u1,s,u8,y2];linarith only[ζ,o,u0,h.b0,x,un,ay,j,m,n,l,u3,u1,v3,u8];obtain u8|u8:=step53 w 93;linarith only[ζ,o,v0,u0,h.b0,x,un,ya,hg,j,m,l,u1,v3,u8];linarith only[j,v5,m,n,u3,s,u7,u8];obtain v3|v3:=step53 p 52;linarith only[y0,j,v5,m,n,l,u3,s,u7,v3];obtain u8|u8:=step53 e 0;exact FQ.f3 Ya 0 u0 m u3 u8;linarith only[ζ,o,h.b0,x,y0,un,j,v5,m,n,l,s,u7,u8];exact FQ.f3 Ya 1 v0 m u3 s;linarith only[ζ,o,v2,h.b0,x,un,ie,lm,j,v5,m,n,l,v8];linarith only[ζ,o,v2,h.b0,x,un,ie,lm,j,v5,m,n,l,v8];linarith only[ζ,v2,u0,h.b0,h.so,u6,x,un,lm,j,v9,m,n,u5];linarith only[ζ,v2,u0,h.b0,h.so,u6,x,un,lm,j,v9,m,n,u5];linarith only[ζ,u0,u4,h.b0,h.so,u6,x,un,cm,ie,lm,j,v9,u5]
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;obtain l|l:=ubV hb0 (by decide) 2;obtain y|y:=step53 w 76;obtain t|t:=ubV hb0 (by decide) 1;linarith only[hg,hw,j,v4,y5,t];linarith only[ζ,o,u0,h.b0,u6,x,un,hg,ie,j,m,v4,y,t];linarith only[j,v4,y5,n,l,y];linarith only[ζ,o,u0,h.b0,x,y0,un,ie,j,u2,m,v4,n,l];linarith only[ζ,u0,h.b0,h.so,u6,x,un,ie,j,v9,m,v4,n,u5];linarith only[ζ,u0,h.b0,h.so,u6,x,un,ie,j,v9,m,v4,n,u5];linarith only[ζ,u0,h.b0,h.so,u6,x,un,cm,ie,j,v9,m,v4,u5]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x120p0r0

section ProofsLocalPay71PriceProofE6463x233p0r15
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCga {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨s,m⟩|⟨s,m⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩;linarith only[ζ,n,d,u0,h.bi,h.so,x,yn,ay,ezr,erz,az,l,s];obtain j|j:=step53 e 0;linarith only[ζ,n,d,h.q.hr,h.q.hs,h.bi,x,y,ut,yn,erz,kz,j];linarith only[ζ,n,d,u0,h.bi,x,y,ut,yn,ay,erz,l,m,j];obtain j|j:=ubV hwke (by decide) 0;linarith only[u1,l,m,t,j];linarith only[ζ,n,u1,d,u0,h.b0,h.so,x,y,ut,ay,az,l,j];obtain j|j:=ubV hwke (by decide) 0;linarith only[u1,l,m,t,j];linarith only[ζ,n,d,u0,h.bi,h.so,x,y,ut,ay,erz,az,l,j];obtain j|j:=ubV hwke (by decide) 0;linarith only[u1,l,m,t,j];linarith only[ζ,n,d,u0,h.bi,h.so,x,y,ut,ay,erz,az,l,j];linarith only[ζ,n,d,u0,h.bi,x,y,ut,ay,erz,az,l,m,o];linarith only[ζ,n,u0,h.b0,h.so,x,y,ut,ay,ez,erz,l,m,o];linarith only[ζ,n,u0,h.bi,h.so,y,h.pay.floor,ut,ay,hmin,ez,erz,az,hz.hw,l];linarith only[ζ,n,u1,d,h.q.hK,h.b0,h.so,x,y,ut,yn,hmin,kwz,l]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have t:=h.pay.pole.1
  have x:=h.q.he.2
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  refine LB fun ζ=>?_
  rcases ubV hb0 (by clear ζ;omega) 0 with y|y;obtain o|o:=step53 w 0;rcases h.vCases with l|⟨l,u5,u1,u2,u6,u0⟩;rcases ubV hb0 (by clear ζ;omega) (-1) with j|j;linarith only[ζ,n,x,d,h.q.hK,h.bi,s,t,ut,yn,hmin,hg,o,l,j];linarith only[ζ,n,d,h.bi,h.so,s,t,re,ut,yn,hmin,hg,o,l,j];obtain j|j:=step53 w (-1);rcases ubV hb0 (by clear ζ;omega) (-1) with m|m;linarith only[ζ,n,x,d,h.bi,h.so,s,t,un,uk,yn,hmin,hg,l,m];linarith only[ζ,n,x,d,h.bi,s,t,yn,hmin,hg,l,u1,u0,j,m];obtain m|m:=ubV hwke (by decide) 0;linarith only[x,u2,j,m];linarith only[ζ,n,d,h.bi,s,t,yn,hmin,hg,ie,y,o,l,u0,m];obtain l|l:=step53 i 0;obtain j|j:=step53 k 0;linarith only[h.q.hv.1,h.b0,h.so,o,l,j];rcases h.vCases with m|⟨m,u7,u8,u9,v0,u3⟩;linarith only[ζ,n,x,d,h.bi,h.so,s,t,ut,yn,hmin,hg,y,j,m];linarith only[ζ,n,x,h.b0,h.so,s,t,yn,hmin,hg,y,o,l,m,u3];obtain j|j:=step53 k (-1);linarith only[ζ,n,x,h.q.hv.1,h.q.hv.2,h.b0,h.so,s,t,re,uk,yn,hmin,hg,j];linarith only[ζ,n,x,h.q.hv.2,h.bi,h.so,s,t,ut,yn,hmin,hg,y,l,j];linarith only[ζ,n,x,d,h.bi,h.so,s,t,av,yn,ay,hmin,hg,ie,hw,y]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.he.2
  have l:=high.eq
  have t:=h.pay.pole.1
  have o:=h.q.hc
  have u0:=h.pay.pos
  have u2:=h.q.hv.1
  have u7:=h.q.hi
  have u8:=h.q.hv.2
  have v0:=high.w2
  have v2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  refine LB fun ζ=>?_
  rcases h.vCases with s|⟨s,u5,y7,y8,y4,v1⟩;rcases ubV hb0 (by clear ζ;omega) 2 with m|m;obtain n|n:=ubV hrp (by decide) (-206);obtain x|x:=h.byH74 128;linarith only[j,u2,u8,v2,h.b0,h.so,hg,l,m,n,x];obtain d|d:=ubV htri (by decide) 411;linarith only[j,u2,u8,v2,h.b0,h.so,hg,l,m,x,d];obtain u9|u9:=ubV hgap (by decide) 207;linarith only[ζ,o,j,u2,h.b0,h.so,u0,t,ut,yn,hg,la,l,m,d,u9];obtain u6|u6:=h.byH74 129;linarith only[j,u2,u8,v2,h.b0,h.so,l,m,d,u9,u6];obtain y2|y2:=ubV hgre (by decide) (-414);obtain v4|v4:=ubV hkpe (by decide) 312;linarith only[ζ,o,u2,v2,h.b0,u0,un,ut,yn,hg,ie,la,l,m,u6,v4];obtain v5|v5:=ubV hgap (by decide) 209;linarith only[ζ,o,j,u2,h.b0,h.so,u0,t,ut,yn,hg,la,l,m,v4,v5];obtain v6|v6:=h.byH74 130;linarith only[j,m,v4,v5,v6];obtain v7|v7:=ubV hgap (by decide) 210;linarith only[ζ,o,j,u2,h.b0,h.so,u0,t,ut,yn,hg,la,l,m,v6,v7];obtain v8|v8:=ubV hkpe (by decide) 315;linarith only[j,u2,u8,v2,h.b0,h.so,hg,l,m,v7,v8];obtain v9|v9:=ubV hgap (by decide) 211;linarith only[ζ,o,j,u2,h.b0,h.so,u0,t,ut,yn,hg,la,l,m,v8,v9];linarith only[ζ,o,j,u2,v2,h.b0,h.so,u0,t,ut,yn,hg,la,l,m,v9];linarith only[j,u2,u8,v2,h.b0,h.so,hg,l,m,u6,y2];linarith only[ζ,o,j,u7,u2,h.b0,h.so,u0,t,ut,yn,hmin,hg,m,n];rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.ubv high.toHigh53 with ⟨x,y⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1,y0⟩|⟨x,y,u4,u1,y0⟩;rcases h.cash67 with d|⟨d,v3⟩;exact FQ.f1 Y8 0 x d;linarith only[ζ,o,j,u8,h.bi,h.pay.floor,un,ay,hmin,lm,l,high.w5,s,m,n,v3];linarith only[ζ,o,j,u2,u8,h.bi,t,ut,yn,hmin,l,v0,m,n,u4,u1];rcases h.ueM high.toHigh53 with ⟨d,v3⟩|d|⟨d,v3,y3,y1⟩|⟨d,v3,y3,y1⟩;exact FQ.f1 Y8 1 x d;linarith only[ζ,o,j,h.bi,t,ut,yn,hmin,lm,l,s,m,n,y,u1,d];linarith only[ζ,o,j,h.bi,t,ut,ay,hmin,l,s,m,n,y,v3,y3,y1];obtain u9|u9:=step53 b 0;obtain u6|u6:=step53 i 0;linarith only[ζ,o,j,t,h.pay.floor,ut,ay,hmin,l,high.w5,s,m,n,y1,u9,u6];linarith only[j,s,y,u6];exact FQ.f4 Yc 0 j h.bi s y u9;linarith only[ζ,o,u8,h.bi,t,ut,ay,hmin,ie,lm,l,high.w5,s,m,n,u1];linarith only[ζ,o,u8,h.bi,t,ut,ay,hmin,ie,lm,l,high.w5,s,m,n,u1];linarith only[ζ,j,u7,h.b0,h.so,u0,t,ut,yn,hmin,lm,la,l,s,n,u3];linarith only[ζ,j,u7,h.b0,h.so,u0,t,ut,yn,cm,hmin,lm,la,l,s,n];linarith only[ζ,j,u7,h.b0,h.so,u0,t,ut,yn,cm,hmin,lm,la,l,s,u3];rcases ubV hb0 (by clear ζ;omega) 2 with m|m;linarith only[ζ,o,j,u7,h.b0,h.so,u0,t,yn,hmin,hg,l,s,u5,v1,m];rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.ubv high.toHigh53 with ⟨x,y⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1,y0⟩|⟨x,y,u4,u1,y0⟩;exact FQ.f1 Y8 1 y4 x;linarith only[ζ,o,j,u7,h.bi,t,ay,hmin,l,v0,s,u5,v1,m,n,u1];linarith only[j,u7,v0,s,u5,u4];linarith only[ie,v0,s,u5,y];linarith only[ie,v0,s,u5,y];linarith only[ζ,j,u7,h.b0,h.so,u0,t,ay,hmin,l,v0,s,u5,v1,n,u3];linarith only[ζ,j,u7,h.b0,h.so,u0,t,ay,cm,hmin,l,v0,s,u5,v1,n];linarith only[ζ,j,u7,h.b0,h.so,u0,t,yn,cm,hmin,l,v0,s,u5,v1,u3]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x233p0r15

section ProofsLocalPay71PriceProofE6463x88y0r5
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgc:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain j|j:=step53 k 2;rcases h.vCases with l|⟨l,t,n,s,x,y⟩;obtain m|m:=step53 k 0;linarith only[ζ,h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,hg,hw,m];linarith only[ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,l,m];linarith only[ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,j,l,n,s];linarith only[ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=high.eq
  have y:=h.q.hc
  have d:=h.q.hi
  have u3:=high.w5
  have u4:=h.pay.pole.1
  have u5:=h.q.he.1
  have u6:=h.q.hv.1
  have u8:=h.q.hp
  have v3:=high.w2
  have v4:=h.q.he.2
  have v8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  obtain s|s:=ubV hb0 (by decide) 2
  ·obtain l|l:=step53 r 205;obtain o|o:=ubS u8 (by decide) 102;obtain m|m:=step53 i 0;linarith only[ζ,u6,h.b0,un,ut,cm,hg,la,x,s,l,o,m];obtain n|n:=ubS u8 (by decide) 101;linarith only[v4,u6,v8,h.q.ha,h.b0,h.so,hg,x,s,n];linarith only[ζ,u6,h.b0,h.so,un,ut,cm,hg,ie,s,m,n];linarith only[u5,l,o];obtain o|o:=ubS u8 (by decide) 102;linarith only[v4,l,o];linarith only[ζ,d,u6,h.b0,h.so,un,ut,cm,hg,s,l,o]
  ·rcases h.bucket hg with l|⟨l,u9⟩|⟨l,u9⟩|⟨l,u9⟩
   ·rcases h.ubv high.toHigh53 with ⟨o,u2⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1,y2⟩|⟨o,u2,v0,v1,y2⟩
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=h.byT74 0;obtain t|t:=ubS (ubj a) (by decide) 1;obtain j|j:=step53 p 1665;rcases h.cash67 with u0|⟨u0,y3⟩;exact FQ.f1 Y8 0 o u0;linarith only[u5,u6,ay,ie,lm,x,s,l,o,n,t,j,y3];obtain u0|u0:=step53 k 213;linarith only[ζ,y,h.bi,ay,ie,lm,x,s,l,o,m,n,t,u0];linarith only[ζ,y,u5,d,h.bi,ay,lm,x,l,o,m,n,t,u0];obtain j|j:=ubS u8 (by decide) 86;linarith only[ζ,y,h.bi,ya,ie,lm,u3,s,l,o,m,n,t,j];obtain u0|u0:=step53 k 213;linarith only[u6,v8,ie,u3,s,l,j,u0];linarith only[ζ,y,u5,d,h.bi,u3,s,l,o,m,n,u0];rcases h.cash67 with t|⟨t,y0⟩;exact FQ.f1 Y8 0 o t;obtain j|j:=ubS (ubj a) (by decide) 1;obtain u0|u0:=step53 p 1647;obtain u1|u1:=step53 k 213;linarith only[ζ,y,h.bi,un,ay,ie,lm,x,s,l,m,y0,j,u0,u1];linarith only[ζ,y,u5,d,h.bi,un,ay,lm,x,l,m,y0,j,u0,u1];obtain u1|u1:=step53 k 213;linarith only[ζ,y,h.bi,un,ay,ie,lm,x,s,l,m,n,j,u1];linarith only[ζ,y,u5,d,h.bi,un,ay,lm,x,l,m,n,j,u1];obtain u0|u0:=ubS u8 (by decide) 86;obtain u1|u1:=step53 w 343;linarith only[ζ,y,v4,d,h.bi,un,ya,hg,x,s,m,n,j,u1];linarith only[ζ,y,h.bi,un,ie,u3,s,l,m,n,u0,u1];obtain u1|u1:=step53 k 213;linarith only[u6,v8,ie,u3,s,l,u0,u1];linarith only[ζ,y,u5,d,h.bi,un,u3,s,l,m,n,u1];exact FQ.f1 Y8 0 o v2
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;linarith only[ζ,y,d,h.bi,u4,un,lm,x,s,l,u2,v0,m];linarith only[ζ,y,v4,d,h.bi,u4,un,x,v3,s,l,m,u7]
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases h.ueM high.toHigh53 with ⟨n,v9⟩|n|⟨n,v9,y1,y4⟩|⟨n,v9,y1,y4⟩;exact FQ.f1 Y8 1 o n;linarith only[ζ,y,d,h.bi,u4,un,lm,x,s,l,u2,m,n];linarith only[ζ,y,d,h.bi,u4,un,x,s,l,u2,m,v9,y1];obtain t|t:=step53 k 213;linarith only[v4,lm,x,s,l,u2,m,t];linarith only[ζ,y,d,h.bi,u4,un,u3,s,l,u2,m,t];linarith only[v4,d,v3,v0,m,u7]
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=ubS (ubj a) (by decide) 1;obtain t|t:=step53 p 1666;obtain j|j:=step53 k 213;linarith only[ζ,y,h.bi,u4,un,ay,ie,lm,x,s,l,m,n,j];linarith only[u5,u6,ay,ie,x,u3,l,v1,n,t,j];obtain j|j:=step53 k 213;linarith only[ζ,y,h.bi,u4,un,ay,ie,lm,x,s,l,m,n,j];linarith only[ζ,y,u5,d,h.bi,u4,un,ay,lm,x,l,m,n,j];obtain t|t:=ubS u8 (by decide) 86;obtain j|j:=step53 w 343;linarith only[ya,hg,x,u2,n,t,j];linarith only[ζ,y,h.bi,u4,un,ie,u3,s,l,m,t,j];obtain j|j:=step53 k 213;linarith only[u6,v8,ie,u3,s,l,t,j];linarith only[ζ,y,u5,d,h.bi,u4,un,u3,s,l,m,j];linarith only[ie,v3,u2,m,u7]
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=ubS (ubj a) (by decide) 1;obtain t|t:=step53 p 1666;obtain j|j:=step53 k 213;linarith only[ζ,y,h.bi,u4,un,ay,ie,lm,x,s,l,m,n,j];linarith only[u5,u6,ay,ie,x,u3,l,v1,n,t,j];obtain j|j:=step53 k 213;linarith only[ζ,y,h.bi,u4,un,ay,ie,lm,x,s,l,m,n,j];linarith only[ζ,y,u5,d,h.bi,u4,un,ay,lm,x,l,m,n,j];obtain t|t:=ubS u8 (by decide) 86;obtain j|j:=step53 w 343;linarith only[ya,hg,x,u2,n,t,j];linarith only[ζ,y,h.bi,u4,un,ie,u3,s,l,m,t,j];obtain j|j:=step53 k 213;linarith only[u6,v8,ie,u3,s,l,t,j];linarith only[ζ,y,u5,d,h.bi,u4,un,u3,s,l,m,j];linarith only[ie,v3,u2,m,u7]
   ·linarith only[ζ,d,h.q.ha,h.bi,h.so,un,ut,lm,la,x,v3,l,u9]
   ·linarith only[ζ,d,h.q.ha,h.bi,h.so,un,ut,lm,la,x,v3,l,u9]
   ·linarith only[ζ,d,u6,h.bi,h.so,un,ut,cm,lm,la,x,v3,u9]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x88y0r5
