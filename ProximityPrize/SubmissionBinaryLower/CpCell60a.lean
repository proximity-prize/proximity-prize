import ProximityPrize.SubmissionBinaryLower.CpTree60b
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 7350000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_a (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .pa k l s a d o i b yy P R H T v):
 0<=grade .pa k l s a d o (a%2) i b yy P R H T v w:=by
 have n:=r.data.site;have r3:=r.bs;have q:=r.data.leading;have r6:=r.data.middle;have t:=r.data.factor;have x:=r.data.wronskian;have r9:=r.data.plane;have ab:=r.data.plane_upper;have ac:=r.data.determinant;have ae:=r.data.companion;have ad:=r.data.source;have aa:=r.data.second_source;have aj:=r.data.denominator;have c:=r.data.second_factor;have ak:=r.data.second_wronskian;have al:=r.data.polar;have am:=r.data.polar_lower;have aA:=r.data.leading_odd;have af:=r.data.quartic;have an:=r.data.fourth;have ao:=r.data.second_companion;have ag:=r.data.parity37;have ah:=r.g0;have aB:=r.g1;have ap:=r.node;have p:=r.par;have aq:=r.s0;have j:=r.ke;have ai:=r.boost;have ar:=r.h0;have au:=r.hc;have av:=r.tp;have aw:=r.ro;have ax:=r.one;have aC:=r.sharp;have ay:=r.sharper;have tr:=r.tr;have red:=r.red;have az:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pb,pc⟩:=old₁ true;obtain ⟨pa,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,nc⟩:=he;subst zd;clear*-eu ex ey ez hh je la na nb nc op pa pb pc pd pe previous n ab ac ae ad aa aj c ak al am af an ao ag ah ap r3 p aq j ai ar au av aw ax ay r43 r44 r45 r47 q r6 t x r9 red tr tu tv tw tx ty tz we az;refine tree_a (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-n;omega
 .clear*-r3;omega
 .clear*-r3;omega
 .clear*-n;omega
 .clear*-n;omega
 .clear*-ar;omega
 .clear*-au;omega
 .clear*-hh;omega
 .clear*-q;omega
 .clear*-q;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r9;omega
 .clear*-ab x;omega
 .clear*-ac;omega
 .clear*-ac r9;omega
 .clear*-aa c;omega
 .clear*-aa c;omega
 .clear*-c r44 r6 t;omega
 .clear*-ah;omega
 .clear*-aq;omega
 .clear*-aj;omega
 .clear*-az;omega
 .clear*-red;omega
 .clear*-r45;omega
 .clear*-r47;omega
 .clear*-n ad aa c r44 q r6 t;omega
 .clear*-n ad aa c r44 q r6 t;omega
 .clear*-n ad aa c r44 q r6 t;omega
 .clear*-av;omega
 .clear*-aw;omega
 .clear*-an;omega
 .clear*-c af r44 t;omega
 .clear*-c af r44 r6 t r9;omega
 .clear*-ae x;omega
 .clear*-ab ae x r9;omega
 .clear*-ab am x r9;omega
 .clear*-al x;omega
 .clear*-n c ah ap r43 r44 t;omega
 .clear*-n r3 ai q;omega
 .clear*-n r3 ai;omega
 .clear*-n ac r3 ax r9;omega
 .clear*-n ag q;omega
 .clear*-c ao r43;omega
 .clear*-c ak ay r43;omega
 .clear*-x tr;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-ez;omega
 .clear*-tx;omega
 .clear*-ty;omega
 .clear*-tz;omega
 .clear*-tu;omega
 .clear*-tv;omega
 .clear*-tw;omega
 .clear*-la;omega
 .clear*-la;omega
 .clear*-ex ey je op we;omega
 .clear*-na;omega
 .clear*-nb;omega
 .clear*-previous;omega
 .clear*-pa;omega
 .clear*-pb;omega
 .clear*-pc;omega
 .clear*-pd;omega
 .clear*-pe;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-na;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nc;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-c p;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-c p j;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-j;omega
 .clear*-ex;omega
 .clear*-c p;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-eu;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-c p j;omega
 .clear*-c p j;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-eu c p;omega
 .clear*-j;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-eu c p;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-n ag q;omega
 .clear*-;omega
 .clear*-c p;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-c p;omega
 .clear*-eu c p;omega
 .clear*-eu c p;omega
 .clear*-eu;omega
