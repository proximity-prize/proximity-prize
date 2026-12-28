import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.Mask71
import ProximityPrize.SubmissionBinaryLower.CrossArithmeticHa68
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionSecond73
import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import ProximityPrize.SubmissionBinaryLower.CompanionNrStep6473
import ProximityPrize.SubmissionBinaryLower.CompanionNrStep1673
import ProximityPrize.SubmissionBinaryLower.CompanionNrSec273
import ProximityPrize.SubmissionBinaryLower.CompanionNrSec873
import ProximityPrize.SubmissionBinaryLower.CompanionNrSec1673
import ProximityPrize.SubmissionBinaryLower.CompanionRoot73
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep31673
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep33273
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep30473
import ProximityPrize.SubmissionBinaryLower.CompanionEb73
import ProximityPrize.SubmissionBinaryLower.CompanionEightF73
import ProximityPrize.SubmissionBinaryLower.CompanionHaU73
import ProximityPrize.SubmissionBinaryLower.CompanionNs73
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep30573
import ProximityPrize.SubmissionBinaryLower.CompanionNqPayEven72
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlatSec72
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlatEven72
import ProximityPrize.SubmissionBinaryLower.CompanionNqFlatSec72
import ProximityPrize.SubmissionBinaryLower.CompanionNqFlatEven72
import ProximityPrize.SubmissionBinaryLower.CompanionPb72
import ProximityPrize.SubmissionBinaryLower.CompanionFourU72
import ProximityPrize.SubmissionBinaryLower.CompanionHaXBase72
import ProximityPrize.SubmissionBinaryLower.CompanionNs72
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
import ProximityPrize.SubmissionBinaryLower.CompanionFourU71
import ProximityPrize.SubmissionBinaryLower.CompanionHaU71
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71
import ProximityPrize.SubmissionBinaryLower.CompanionQa71
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNs71
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionHaX68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=18*k-3*l-22*s+8*a+16*d-1*o-4*(a%2)+66*i-7*b+22*yy-2*R+11*H+1*T+11*v+4*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=uAHr r pr
 have score62:=row62i r pr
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
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDqY (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - prev67;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX68
section ProofsCompanionCharge71
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufY (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four => if flag then 9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee else 6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v
 | .eight => if active then (if flag then 0 else 118*k-74*l+20*a-54*o+1392*i-1180*b+1888*yy+1888*H+19*w) else 9*k-12*s+2*a-12*d+8*o-12*z+40*i+144*H
 | .ha => if flag then (if alt then 23*k-17*l+21*a+90*d-51*o-7*z+138*i-72*b+161*yy+10*v else 9*k-6*l-2*s+7*a+25*d-14*o-2*z+36*i-9*b+27*yy+16*H+3*v+4*fee) else (if alt then 0 else 25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v)
 | .pb => if alt then 5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v else 28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v
 | .qa => 0
 | .qb => 3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v
 | .eb => 0
 | .ns => if alt then (5*k-6*l-4*s-4*a+2*d+6*o-2*z+32*i+14*P) else 0
 | .lg => 0
 | .nr => if alt then (if flat then (if pure then (if fine then (if even then (if deeper then (if top then 14293454964*k-2250752174*l-17382068852*s+4456381378*a+8691034426*d-1992819472*o-4456381378*z+50321516179*i-7066027454*b+640372456*yy+4065023026*P-148966949*R+320186228*v else (match tier with | .two => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .four => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .eight => 1089*k-265*l-1086*s+269*a+618*d-155*o-269*z+3789*i-431*b+166*yy+137*P-71*R+3*H+83*v+68*sec | .full => 3*k-4*s+3*a+3*d-3*z+14*i+3*P+2*T+1*Pay )) else 597*k-107*l-607*s+159*a+307*d-85*o-159*z+2076*i-290*b+38*yy+99*P-1*R+45*T+19*v+20*Pay) else 1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec) else 0) else 16*k-2*l-17*s+6*a+10*d+1*o-6*z+60*i-9*b+6*yy+7*P-1*R+16*H+6*T+3*v+3*Pay) else 0) else if flat then (if pure then (if fine then 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v else 17*k-4*l-13*s+4*a+8*d+1*o-4*z+80*i-25*b+6*yy+4*P-2*R+32*H+6*T+3*v+3*Pay) else 0) else 3*k-2*s+a-z+10*i+2*T+Pay
 | .nq => if alt then (if flat then (if pure then (if fine then (if even then 0 else 5*k-6*l-6*s+6*a+13*d-1*o-5*z+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec) else (if even then 98*k-35*l-113*s+45*a+56*d+25*o-45*z+392*i+106*P-59*R+42*H+28*T+60*w+9*Pay else 15*k-8*l-11*s+1*a+13*d-1*o-1*z+66*i-21*b+11*P-6*R+38*H+2*T+7*w+1*Pay)) else 0) else 0) else if flat then (if pure then (if fine then (if even then (if deeper then 14*k-5*l-19*s+7*a+6*d+3*o-7*z+49*i+12*P-8*R+6*H+8*w else 104*k-25*l-89*s+25*a+49*d-19*o-25*z+351*i-32*b+11*P-4*R+8*T+6*w+4*Pay) else 0) else (if even then 0 else 0)) else 0) else 0
 | _ => 0
theorem uAra {c:Tag} {flag active flat pure fine even alt deeper top:Bool} {tier:SecTier73} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1)
    (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay /\ ((c=.nq\/c=.nr)->uwk flat pure fine R T Pay))
    (hard72:e=1->i=0->∀ j:ℤ,o=2*j->m≤a\/2*m≤h)
    (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
    (more:(g₁=0\/zd=0) /\ (if even then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec))
    (layer73:fine=true->if deeper then (R-T)%32=0 /\ (if top then (R-T)%64=0 else R-T-(R-T)%64<=Pay) else R-T-(R-T)%32<=Pay)
    (more73:even=true->utv tier g₁ zd sec):
    0 <= ufY c flag active flat pure fine even alt deeper top tier k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
  have pole0:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  cases c with
  | nq =>
    have site:=root.2 (Or.inl rfl)
    cases alt
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·cases even
      ·exact le_refl (0:ℤ)
      ·exact le_refl (0:ℤ)
     ·cases even
      ·exact le_refl (0:ℤ)
      ·have level:=layer73 rfl
       cases deeper
       ·exact uDBx r p exc exc0 exc1 Pay (site.2 rfl rfl) level more.1 more.2 hard72 (common rfl) local66 pole0
       ·exact uDBy r p exc exc0 exc1 (site.2 rfl rfl) level.1 more.1 more.2 hard72 (common rfl) local66 pole0
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·cases even
      ·exact uBCp r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact uDBw r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) more.1 more.2 hard72 (common rfl) local66 pole0
     ·cases even
      ·exact uDBp r p exc exc0 exc1 sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact le_refl (0:ℤ)
  | nr =>
    have site:=root.2 (Or.inr rfl)
    cases alt
    ·cases flat
     ·exact uDBz r p Pay site.1 (common rfl) hard72
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·exact uDBm r p Pay site.1.2 (site.2 rfl rfl) (common rfl) local66
     ·exact u5J r p (site.2 rfl rfl) (common rfl) local66
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact uDBs r p Pay site.1.1 site.1.2 (common rfl) local66
     cases fine
     ·exact le_refl (0:ℤ)
     cases even
     ·exact uDBr r p sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66
     ·have m73:=more73 rfl
      have q73:=layer73 rfl
      cases deeper
      ·exact uDB4 r p more.1 more.2 (site.2 rfl rfl) Pay q73 (common rfl) hard72 local66
      cases top
      ·cases tier
       ·exact uDB1 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB2 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB3 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB0 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
      ·exact uDB5 r p more.1 more.2 q73.2 (common rfl) hard72 local66
  | eb => exact le_refl (0:ℤ)
  | ns =>
    cases alt
    ·exact le_refl (0:ℤ)
    ·exact r73ns r p (common rfl)
  | pb =>
    cases alt
    ·exact uDBv r p
    ·exact r72pb r p
  | qa => exact le_refl (0:ℤ)
  | qb => exact r71qb r p
  | four =>
    cases flag
    ·exact uDBt r p det0
    ·exact uDBo r p det0
  | eight =>
    cases active
    ·exact uDB7 r p det0
    ·cases flag
     ·exact uDB6 r p det0
     ·exact le_refl (0:ℤ)
  | ha =>
    cases flag
    ·cases alt
     ·exact r73haX r p det0
     ·exact le_refl (0:ℤ)
    ·cases alt
     ·exact r71haU r p det0
     ·exact r73haU r p det0
  | lg => exact le_refl (0:ℤ)
  | _ => exact le_refl (0:ℤ)
theorem uCMk {F:Type} (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈set,ufY c flag active flat pure fine even alt deeper top tier (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufY c flag active flat pure fine even alt deeper top tier (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
  cases c
  case' pb => cases alt
  case' qa => cases alt<;>cases flat
  case' four => cases flag
  case' ha => cases flag<;>cases alt
  case' eight => cases active<;>cases flag
  case' ns => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' true =>
          cases even
          case' true =>
            cases deeper
            case' true =>
              cases top
              case' false => cases tier
    all_goals cases alt
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        all_goals cases even <;> cases deeper
    all_goals cases alt
  all_goals simp only[ufY,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem uCMj (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀) (ex:exc<=X₀) (se:sec<=S₀):
    0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
  cases c
  case' pb => cases alt
  case' qa => cases alt<;>cases flat
  case' four => cases flag
  case' ha => cases flag<;>cases alt
  case' eight => cases active<;>cases flag
  case' ns => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' true =>
          cases even
          case' true =>
            cases deeper
            case' true =>
              cases top
              case' false => cases tier
    all_goals cases alt
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        all_goals cases even <;> cases deeper
    all_goals cases alt
  all_goals simp only[ufY,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionCharge71
section ProofsCompanionHaXPlus67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGCr,jGNH,jGzf,jGzg,jGW7,jGzh,jGzi,jGzj,jGzk,jGW8,jGzl,jGzm,jGzn,jGzo,jGW9,jGXA,jGzp,jGXB,jGzq,jGzr].getD i jGCr) (fun i=>[(wL5),(wAb),((fun t=>jD (t%268435456) (t >>> 28))),(wEA),(wDF),(wBM),(wPt),(wBC),(wT5),(wAa),(wD8),(wYQ),(waU),(wDS),(wB1),(wAN),(wJu),(wDE),(wTj),(wAy),(wGq),(wHH),(wFb),(wC7),(wCY),(wH9),(wLG),(wB8),(wBs),(wC4),(wRY),(wHZ),(wCT),(wBq),(wEK),(wAX),(wIJ),(wVs),(wTs),(way),(wJE),(wDe),(wEM),(wKU),(wVl),(wT0),(wAD),(wNA),(wEV),(wK1),(wEe),(wGw),(wCm),(wK),(wHg),(wBN),(wE0),(wA2),(wAJ),(wGp),(wHJ),(wT),(wVc),(wGM),(wEk),(wQ9),(wBO),(wU),(wCJ),(wGe),(wCH),(wBU),(wA9),(wX),(wD6),(wAT),(wEX),(wL9),(wAA),(wCz),(wAC),(wM),(wDG),(wBJ),(wCS),(wC0),(wF6),(wU6),(wFE),(wPr),(wDb),(wCo),(wS),(wBg),(wBY),(wAs),(wDL),(wE4),(waX),(wAd),(wCa),(wCr),(wAH),(wCQ),(wDJ),(wDT),(wBK),(wAe),(wAM),(wI0),(wEc),(wA0)].getD i (wL5)) (wL5) 7 5 7
set_option maxHeartbeats 140000000 in
private theorem uDly {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (h1:0<= -d+o-z+i)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (a5:bZBJ a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (f4:bZ9 xr yr)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (c7:bZAZ uu zz yr)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (j2:bZHU k s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (h9:0<= 2-rB)
 (c6:0<= 2*w+rB)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:bZJc w yr rE zz rA)
 (g8:0<= 2-rF)
 (m2:bZH a)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (n5:bZH v)
 (h7:bZH yy)
 (q9:bZCh k a)
 (m1:0<= 3-d\/0<= -4+d)
 (h4:bZJM R)
 (d7:bZH d)
 (c3:bZAi rA)
 (n:bZHV yy g rA)
 (P:bZH i)
 (j9:bZAB w)
 (w8:bZM2 l a o g)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (r1:bZOw R T uu rB rE)
 (u8:bZGN R T zz)
 (l0:bZEG yy g xr rA rE)
 (s9:0<= -12+yy-R+T-g+2*zz+rA\/0<= 8-yy+R-T+g-2*zz-rA)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (score62:0<= 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (u78:bZMW R T)
 (ud9:0<= 1+o)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
   jFAt
  (jP 22 (bKA 0x203e391818137f1f2c19e1b8b26e1c70bf893092fb04837c30b58094a6d6860d00b58b2d063a8198f04ea024a196542a13053237bfeb512d44e04b00b4b480980bc245385ac0948137f5a30680b5965a18ea19d40928cb2a2a130a6470bfad1663eeb52702b08633bb080b3e1428812811804defc1e234a5b03e2fbf20c801fc007c005c00ee518cb4d3818a22413e902d80411488620bb71ab1a302dc56356029d13a6b007d9dc0b9d8f7c6383d43803cd45ae76606f80b49470880bd105783e07811fa4531987f59108f95194dcd8f8dc911c07712780831039f0dc577a1c01c0ec8016ed3ec474804a1c0dc13c11c707f0707607604e01c0ca036c0b106ff10c4f442eff028a1480bbd291f090311013f6291f1148f0148f50315189900099015fdb0079d0f11909f87377f523e2523e3ca9a09ec6315b76523eb92d3601e05971f41749f023c60402091610ddfc10380e85b6004059109c174089043f47c1525c8b3120c49204e4ddff049f65816f0b04702703813fdf37039446612e120d0100889715e1e385f7fac97ec1907ec8f834d81b1c900ce56c3b318673c0a02390b03c7b0eef02ef8439c01ce1329e2ae60f4b1c2faf42bcc68a80e971fec2d86e6f819e04ffc8e3230e0c5df0c8c0931aec242e1690ae00b80adc257e1c31c2fc875efa293d2c1ec2785ef904606045f43c74a80c6786e2cbc6fff0596a2f4bec1404ef4f60254e1fe0a066ac0883f0cc36404a9c1fe0aaac0883f08883cc0df2401c6a109cd3a01d44130c245a501a4263e288e1cb1beff5806014b5037f5759eb0d6cbec2801f46bc08b4e480ed70e96040b68104dc7128f2810806c4f40627a12851a288dbc2eb586fbf28fc038ec12e88a04604d528fcfdebe0ca3f27a3b2c045eb2a3d02ebf02b490363bc33d480c02b28643860218260e051064585dc6f7f1ec09e035869dd53e8d392b2ec2781e97f81287481a622988f549a298175095e6051d1b378482184e7852ec0976130be2845c288f9c2fbd52b8a68a8ee98cbec3080e2d) (jP 22 (jP 34 (bKA 0x7c703c058137e63bcc30af0ca0641f03e00e0bc2cf389f98b8f5696af60d9077e7812022fa38603cc403838102055387f68107652d360a4e772904f808bec8428921830e9985200bb21ee48f4e1fdbf03224eb1a590360e8ff4086230914f544d4dc2098053f0011476261181b0a29c3fb13c832f22c141eed101bc09a61825106881fc278645c289cd8fe7206f82309c063380727b40024ad201f82e20a0c4a01bc80b20e68321041c3a07241ece1fec141810602f88da081818a27dcc76083e241de24045f470c0798807070b0aa70fed0246048a5a6c149cf049c19e169727981804e2cf11380388c60e7037b326226dce0fd38291a7cba1d25dac219be248aa3342f3d4406047f6e00a4c196a6423e0ef7e1be1e60052c216cc6707e87fc50ffc10fff465ad6ccaec0390b242f02e2b402fbc088e381159f7983a409b02906f21f7045b0e85ac460a494e813bba29e6a6c7e7335d11c2642a0543e07ded16d2fae2c339af0060c14c09be7c24282621278588057ccebc5dac264703ec1c27c484c4d252ac1f19e442c107f073f121d71161442883070b337bfc2c1c05c0b80fd26b4ec1c18e240b23d1e802c8137d00202093d075e014232c40aa812350ed0026798d408e0717e773015ed47a3fe8099c527d3b0aa5fc21529f01d9022fb221eca088220763d3e1840014e32be00400484618d40241c8898241b89463381f644fa7d1b849c8d6174b784eec073c183c09fe3906168d078a20104638a87192ab14ebe703e5cb881b02e5f226a377679bd61eec929d6158af765b40c98117f7e1d1d24981211d26078f85da01ec22480490947c09b057a0a059bef94468b116d454ad2e47615c8f86318013075e8acc30a8063188a162c0b970bcc247813505cbcdfff661d78c45a2014869011c174ace010ee078260184601896381f9e0909c300498f27d60b89fa20ae53880981b026fac799601ae0bbb19c2ce6cbeb3abc0b104c0497ac1894e3204609be3ce6540031f000a60802a08609b2f8b76f00f2589266c0182b261e82e58e03f604dfe4c60cc0b1cc118551f8774e774c4e9f88a31b1fa2bdfc988cd2c4697f1ac0314b202782ef0380604dfb1dcc41fb91d85d8978bf89c6bbee9582bc50b496dec1a13e810c4611b86ac1a3023f6aa4560d5acd48a271359d9dc3861a371f18df7b54550e0d5e9420ecc0dfc4725e29e86b80ab01bfd00f59bfda5715bfc9bf0170961c0957189c707f54e06ff037f82ee12688225c132f6b892f3585723c68902c855059026f2220ebaa454892c5d9d070be14fc54b383f63867244355011faa041e2090f08ab0116986c10a902a11c6048c3a7f016c0cc7076c6fbfab04d1c0b2e22e06ab1e80c1ab400290d242802e64025822fc43682732e4ae0101f805cc2473ec07869337df885172b96282734a4ec218fe7c0b813fe7e6f804f5b452b8a8e12d84f604008d03c19859f389f9fef65abec1f8ee49) (bKA 0x1f102188c2323949e035e04dfbbc605c793cb25bc316f853500a530a200a20021e22c7e713e53f91161a4f3e4f2c93fb0a49fb7081e028b0c8380ffd48921ec781e2148234a70b9b03598caab89f4f381f5221b95e42e80d9312079f03cb5f6b0b29b997282ee181b0c63ce07f021f0e1a231e4220d8397485ac09cf7c0dde07aa791589ca20c17bd916d5e703cb92e7725f43a89b97601fec1afb59eb816f1d52fd04e3728278a218aa027c07f96f002b9e29347e1789422f9b33a4c5300af6e9a3e6fa6356349381cda7af69ef33a0c5e2701fd8e4e02f993040b7020d3961f01702d508c93580b38137c930820049b266b0c9b00f21b6b06f9e04dc618c12dc28ef9c4fdfe435fc5359ede82f293bdac2ba4e7f025865c08be2c46e6fb01f880812fe07a040f01a7208199b9c0fff0e0ba1878bf9ebbd6b7ec26a3fb6027408beeb0e32094ac80d01b655280428dc5029404cac25b14be2108ce07dd661cee49d07ee49f7ec2a17e9820e6941b81475856f017106261465069589b80dc22270133848f4e27c291e5f21030dd24986c2722f7e0479200ec5a9adc0ca261472ef03482fa6126f0f881220183817c46ff389f8b5d90bad67ec2621e17)) (jP 35 (bKA 0x448628198811771b556909206903000ae4c2dac9d9bfe9c0ff90100be9c0b70e9df407c848a72649c07408bc1041058bb7026251827863f03a02a0b642645ecdef823562173247490245ed016f12dd71f782f30c36809c0abd1bf057dc885b073c85c04d8f02cc0eeb881e0243ca2a0bee4569ce0796ee76efa19e6e7dcafb82fef6b4b816f1b1cf646e11070ade34b6041ea4502dce658c095199482d23164af1b5e0330ecb3bca6279bdf5222522340e68a2025cbd2f8bb5f82f8acbe3816f1b1c732b98190119083a50480f789975906304c702bc8221b008a0011f11a06d6e53a2703f243c974591abeec60177ef4002de2fb7e740a17c6a84644d6059c09bc931040126d2bcf0dec44d80f236d61be7826e618c25b8a3be713eff435fca6b76f606f42f2a77b016f175b73f8258cb81178b2374adf05be5ec0fc80825fc1e820781a7410666e703ff8e0bc30f2fee5be0bbed6f816f159af58070c6f3c37825f2ac63780de2800515a07c080127084a239c0fbcc3bc4de0283b25176121a7260839a506e051d60c4c2026116f017106261465069589b80dc22270133848f4e27c291e5f1261008186e924c3616d9f42f90cb01d33808bf624ddb1b80e102426c3632b9580a3c5ba764dff44c0ffe00500be86816e2331e810914e45824049d43a007eb6470bb0a950f8f0ada553fc986efa89471b1c02bd1c5802fb9816e2332ef5182e37896055e353c5f42909748fa8d8bf4df9c0f79c2e0976200af7c1500be6b816e22b1efd0053c3b024fdc258a066e36d31847d9140284d1c170ee737bfb8b709bf05c1580bf9891073e24b0eb88c1072e4b80ee3c2781a2b51d23cbd6f37bcba2e4b85e39806c0015e3c25017dd816e23afe34e8164847a2c01d0ce022ff63d8370070204213606c195c2b005198b713b2713e89809bcf000a5a1b612177724c8c0c530bee4c02d01df03f8c3deadc48309a404315444ca95cc5085d0b064c57f381efb92525d9a748d2f57613414030cbd538a9016f1b96f2a38301511402d75da1b8c065f1894782ed8426c01b42b6e006c83c10860281a1443820dd909a2d381f5da7b6b3aed8528c94b16c33acf15089380dd059e4021989a0e90166c474045824ac00b82b8623e889307f0160d9bdfc4c2f287e5eb009db9012dc2eb257bec302bffe017e5006b961e33dce413c08278af7012b19e302c30162f05d60486078a1184018400fe389f8a3c048fbcf73904f11b9e9417ec34aae3040c07ff11a2a80e36cf184130007896101104929bdf5585ee571502de1da9ef85c09fcff7c09f55e15f1aa5754725b27b08046878ccb3e713cfc0d7578d805f57816e23a8e3b) (jP 50 (jP 62 (wHJ 0x442c350a011843d00bfbb52117b676a006e640ce58f8e02c59f46218221817ec24f14a58f893d1c2f22f76ed5c819f1171816f) (jP 69 (wT 0x6608c097f300e44d5389338614393a15c060240361ac5ff11c6eff330ebcdcb7c5b816f) (jP 67 (jP 56 (jP 66 (bKA 0x400304ecf5381d022fe478807fd62102291060586865190f0a3cb56703d1008354202277562152db02de253defcae46bc0f7dd1ff2974b1e54805d0ef92fe9ec2cb97be703c281107ef1ce1248aee63c9aa58f02de27bae4cc09b90176716189cf49860b223e383c1a38518e1b98defff601bc24c7098c107111b3926121c961ac2991e336022c309bc97b186c2289e5404da3f4c12f81a31103e4b579bffe35c06430150594919b44916083e293feed1fc035f5255c91e3467a49c429f0a91358450f0a70078c92b02b06afe6ffe257053002765a440f9dc92762a5ec2d3ef265617b40380c799bfd37542910cb59f3c41e260930822d82bc4181209404c48d98e6fff2d7c0cb5c0619d465060a6065e03d292a3482e0d) (jP 34 (wEk 0x2800f0a02c900601e8088c82384ba134a0060a311482918b670801bbf900a60774add9dbc0d45b476) (jP 81 (bKA 0xf484ec6047fc33de7a5715e25ccf8307715e6bbebc97060c4671e1ca9ec1ad4ed900f5aa0a385704feb2ac33019d98e46505a1de4bf46389fcbde5f735ded79b97426bdddcc70cad8e05bc4a93e42c09fe68195e04f2900e5d8a3c91d17d19cafcd77a3c1c022c8074c86f7278356ee05bc46a7c8047e4cc9b82d0b22223276475005295d2526bbcec205495a6e6c6205bc3ba5caa60ba3a6ba498c88680190400f7b0d9fc1b3354a70ab7720c6013ce4d99aef38693f18e4186563adcd98ab745a816f13a8f1a582017fe446ebc9f493057120150bb5606b0ad9363f4088852e89bd8665a67ea51c9f44dbd74016f14a8768b04bdd2ca0b10c9dc15c3500d0b86009580d60ad9363fa04dd0110891097304dec2cfea77d68b410151527f340031021e8bee2da32a28e2a0828023ce23666bbfc04f8445f53f50ab0d59c5b4245528e4169613a7783182b7c0ffe804f01efd7f3d279596f84a4f24d1619be49a21c23f28c72531876acaa86373f96e2d7f13cbf966fe6cdffa52783647b643e134402be3a4df1c99ecf80e7eb213088bbc3b921483327e18c791dfb3db970794a79aef6e79ce51612267bcee8770aab8f70fc02be2dccee9248e58770f996be445f01b139004c11c31b639873c047e12cf363f1af52d788f9175e1b0f0b70db9f25eb5f7072545b67e2cc356a82806c0b8137fe7fc240c8e2bf12c4f83f0bdc2b1bffa006f0a3806cfc16950f60f65f82a047fe18b9e9242621585011e92f13988bcd77c8c836a8135814cdc0479b291ec20cae9780a050049fb6a03b22086b26e95c8909fcabe6c7c4e259e6c32ae3b602f817694605bc4693dc9d9301c08bd63b9469472380685f2b99dcafc9dcd77cdc71a384c2844dc8f88e05bc4191db10a01e972c0604dfe5149b9481c84b909b9258118af9aeff6bf938a7d11c7c7ee37075400dc0b788d1f88e05a154608049e04ca8358684c88c81236e6c7c8b6d52022b552451dc386eac12498ec3000b789cebb96a986b0500eb41a68137fea502d28332688034978b15ccc8fb2299c6db1711c6451b4f175269818a02d9c5d17669b9067900702de2fb6f385c60604dec03ff898190af94b831b2f2f65478af8a147143eee0eaa0e02de1dc6e29c8127502f6c260b6873d0ea9e29700f841e2c9c661e20ddfc2617c40970513e08a538302ee9ca4e0d395f60179ec2f45e27f2d811f8a116ee47cba0265fc44fdfb0a132f4653bcd77b37276f7382e113fb9dc47c0d5a0f02de28c4e85385cc56b73c0ac08ff39268358e4388205310b09474a862bac4939aef99e2dcc60421c9d813a44387d289fb0990f94030c5e52d47810848028156940a99b4fa38e0460b80a94030523b06f0b8e649700030d4b463e708d820912fe2bde267e6bbe95c4a9e84002a04400286bcece612fb0928fa94a5e5f0f518dfee50d18117860d2c017238898441c83c81cb2c4c4712d686e1a700ef8639fe703c883e6d7b70e318f6be6220ff3005c0cc5f6c01702de3c41e51) (bKA 0x821e457045e6ea21b3a197004a6651e4a688626e5966c7eef8c14257b3721e3b816f10af77e6c422a807ad5305cf51d35a23221b112142407bda6df61009b2548599b9362f8a09363f15d2fa353834235398f374022ccd1a205bc4ea3c4e91137410080584b1b6fd10849823526348406010fc2cbbc58443584017f4d6b1510a364408864845888954a826594da6c7dbd91c040882aca2dc8de30a05bc4fb9cb8a22aa89018fde41c61c7513222f1144d2215322c56527293536de788547986f4343b2365ca278b5205bc56b7f65804ff20062e99c4f87a8680b31b90186b016ae073450637c367f0d7911686297d85304e470c70c05c380b9d0f5041ba4a68807d4809a25407b565c7805d9a4235a0c8418073e177c6ef25a029152d428b1a21202cd8fa24d078f10bba78f8d28e95c6ef121bca22c088605bc5db5cb9d242de8a3560af872646ae4d5074884487f682af0e92a07cd29553378c6207fc6d3be6e057c07e10f974900ff0f580aec601f3702dc6bb3cfa164543057c432872883e4202c985e1f49f93216a2e8acf36de2702be3f7f403fc8602bbae22702dc52b1e28fe8bdb3010f8044377148d90723803521fc8d142245112c14d8fd0a06bfc7ee7141970b8380af89d5fb97242981bb25332817018fe964046ec2e1260264e4816232e26a66c5e0dde1ba1cdb7b57480803d0565818fb76170f7d56cb016f186b79c6a7a4107383f616a02e0e7f22b76062af2e62b5297888b9010016262c21d1516e08a22c15e391212a45439b1fc0223468504586d1c8ab14bb0930fa919dd72254cfd4223e00563811785fcd0912cf22848581fe8c80c6e1e775c23f9b017cb3c84a98358af3940a9bce07bfd1c4c8eef03fd1fa40e3ccff477244b3c2fdd6b49ef7816f0291497258170a2d)))) (bKA 0x6c6a7e60e42428e3526031e1019181d8512150a9124c4213b14a92842d134b94b14e1fc065860e57c5d9ca15c581816f16b179c805045f160031402092159b2f95d1314a3861609b0fe3024c127182d9a70d0c2020028357149c17f104c467290c12fb14b79b4fdb9e86296b95fce7f33fd614b078ae82a045e4d3258a480008fa2148494102e4684f254f389e5f5738ac7a76987f02de21dfe09)) (bKA 0x22364217153d3f0c485303de49e5021509a4842425c91482b97a6fff1c3938dc4c0b786fa7d105428ea224e041ef489fa1614d2270ab64b4024a14be89082ed97fa0d43929aef63e5d8e78087d172b76680b381a015f16b47412020f2a79a8388888c9d91d4014a574949aef3b2874a56a3b04a98816f0f23772241863c29f020fc68f9a5211d3e134d92140592ab4c201d58289b297285b43e61bcf9f82a645ddd120f8d376b601fdc16c02be3367ef016045f387304629c7984514405c27712c4383f0a5cdffee81ce998ae012a1f66f81028107cb1c085a0e2021a2544888278ad37ffd0cecb4056c1965ee014050089e2d8f60e4500a807622043589ba2b88904fe2af9bffc4041fb3b6628ec2264ee05103a5c64c34de2110d8a184018440a115b37ff3ec61f3b98aec1b63fc0a2077864c34de2110d8a184018440a115b37ff3f0e770196aec1ae3e15)))) (bKA 0x7c868c05c09bf1840000151811931805836709e05e2160a0c56737ff47c233a3311f61077f40848a727e1123530701b80822326612b0a01190d84e8ba9c3fe305108d8e82c9b60e71f60482ff8b8348058f7322f383fb0c81b76c4816f0a37744fa6053704ff82a6c60eec9a5419e80836c585c01a42cf30924f84f38106c6465e287de6f7e694274a1a7ab22921a9e9c763c0a94b52af61bb6f1f7053c2f30a9cc11019f6984cee0580e9e4e908f0850724c7947cc9832a839bdf698b8e3887a1e0cff7169c29ab57b816f18f675b821c3ce043edbe315ee0662f12a78bd836c87a12e7144f09170ab01e996d00800ae385f15ed6ebb771af929fc9af816f18b5f02d46008809be02129c00812240096c01c1d4bae1e05cb10870bd4709d2c1c8120d2db02de236ae24011d4c002af383e26000518b2129840db80d84de713ce89791ddf10524b02de20dfe3f817ca0ce30b3a11788093c5687b6120f0b9056003807603f0790521ce27d13af89c93d89aec26cee13)))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,⟨B,N⟩⟩⟩,⟨⟨b5,I⟩,⟨d0,⟨b0,e4⟩⟩⟩⟩,⟨⟨⟨d5,C⟩,⟨g5,⟨p,a2⟩⟩⟩,⟨⟨E,⟨t,q⟩⟩,⟨h1,⟨L,e5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,Xh⟩,⟨W,⟨c0,M⟩⟩⟩,⟨⟨c2,⟨h,Q⟩⟩,⟨a5,⟨F,c4⟩⟩⟩⟩,⟨⟨⟨f4,d4⟩,⟨c1,⟨c7,J⟩⟩⟩,⟨⟨b9,⟨g7,g0⟩⟩,⟨G,⟨j2,a6⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨s2,S⟩,⟨V,⟨h9,c6⟩⟩⟩,⟨⟨j3,a3⟩,⟨r,⟨g8,m2⟩⟩⟩⟩,⟨⟨⟨b6,r5⟩,⟨n5,⟨h7,q9⟩⟩⟩,⟨⟨m1,⟨h4,d7⟩⟩,⟨c3,⟨n,P⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,w8⟩,⟨B8,⟨j5,k7⟩⟩⟩,⟨⟨r1,⟨u8,l0⟩⟩,⟨s9,⟨old62,score61⟩⟩⟩⟩,⟨⟨⟨score62,u78⟩,⟨ud9,⟨ubW,ub3⟩⟩⟩,⟨⟨ubn,⟨ubd,plush1⟩⟩,⟨plush2,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBc (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=3*k-5*s+3*a+6*d-1*o-4*(a%2)+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=uAHr r pr
 have score62:=row62i r pr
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
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDly (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaXPlus67
