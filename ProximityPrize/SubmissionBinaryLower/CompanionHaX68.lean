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
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep30373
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

import ProximityPrize.SubmissionBinaryLower.CompanionQaFlat72
import ProximityPrize.SubmissionBinaryLower.CompanionLg72
import ProximityPrize.SubmissionBinaryLower.CompanionFourU72
import ProximityPrize.SubmissionBinaryLower.CompanionHaX72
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
import ProximityPrize.SubmissionBinaryLower.CompanionNqCross71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNs71
set_option linter.all false
set_option Elab.async false
section ProofsCompanionHaX68
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤18*k-3*l-22*s+8*a+16*d-1*o-4*(a%2)+66*i-7*b+22*yy-2*R+11*H+1*T+11*v+4*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=row_i61 r pr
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree68haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·simp only[grade61] at score61;linarith only[score61]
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX68

section ProofsCompanionCharge71
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def grade71 (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four => if flag then 9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee else 6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v
 | .eight => if active then (if flag then 0 else 118*k-74*l+20*a-54*o+1392*i-1180*b+1888*yy+1888*H+19*w) else 9*k-12*s+2*a-12*d+8*o-12*z+40*i+144*H
 | .ha => if flag then (if alt then 23*k-17*l+21*a+90*d-51*o-7*z+138*i-72*b+161*yy+10*v else 9*k-6*l-2*s+7*a+25*d-14*o-2*z+36*i-9*b+27*yy+16*H+3*v+4*fee) else (if alt then 37*(9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w)+1*(10*k-11*l+3*s+15*a+32*d-17*o-21*z+48*i-4*b+39*yy-1*R+2*H+12*v+2*w) else 25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v)
 | .pb => if alt then 5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v else 28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v
 | .qa => if alt then (if flat then 8*k-7*l+2*s-2*a+3*d-3*z+32*i-7*b+11*yy-6*R+14*H+1*T+5*v+7*w else 8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w) else 8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w
 | .qb => 3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v
 | .eb => 60*k+21*s+23*a-52*d+54*o+39*z+749*i-594*b+118*v
 | .ns => if alt then (5*k-6*l-4*s-4*a+2*d+6*o-2*z+32*i+14*P) else 23*k-18*l-9*s-3*a+31*d-4*o+3*z+127*i-37*b+23*P+1*R+1*H
 | .lg => 2*k-2*l-1*s+3*a-4*d+3*o-1*z+11*i-4*b+2*yy-3*H+2*v
 | .nr => if alt then (if flat then (if pure then (if fine then (if even then (if deeper then (if top then 14293454964*k-2250752174*l-17382068852*s+4456381378*a+8691034426*d-1992819472*o-4456381378*z+50321516179*i-7066027454*b+640372456*yy+4065023026*P-148966949*R+320186228*v else (match tier with | .two => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .four => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .eight => 1089*k-265*l-1086*s+269*a+618*d-155*o-269*z+3789*i-431*b+166*yy+137*P-71*R+3*H+83*v+68*sec | .full => 3*k-4*s+3*a+3*d-3*z+14*i+3*P+2*T+1*Pay )) else 597*k-107*l-607*s+159*a+307*d-85*o-159*z+2076*i-290*b+38*yy+99*P-1*R+45*T+19*v+20*Pay) else 1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec) else 0) else 16*k-2*l-17*s+6*a+10*d+1*o-6*z+60*i-9*b+6*yy+7*P-1*R+16*H+6*T+3*v+3*Pay) else 6*k-1*s+5*a+3*d+1*o-4*z+32*i-10*b+2*yy+4*P-1*R+8*H+10*T+1*v+5*Pay) else if flat then (if pure then (if fine then 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v else 17*k-4*l-13*s+4*a+8*d+1*o-4*z+80*i-25*b+6*yy+4*P-2*R+32*H+6*T+3*v+3*Pay) else 3*k-5*s+3*a+2*d+2*o-3*z+12*i-2*b+6*yy+3*P-1*R+2*H+2*T+3*v+1*Pay) else 3*k-2*s+a-z+10*i+2*T+Pay
 | .nq => if alt then (if flat then (if pure then (if fine then (if even then 34*k-10*l-36*s+12*a+12*d-12*z+115*i-12*b+12*P-9*R+10*w else 5*k-6*l-6*s+6*a+13*d-1*o-5*z+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec) else (if even then 98*k-35*l-113*s+45*a+56*d+25*o-45*z+392*i+106*P-59*R+42*H+28*T+60*w+9*Pay else 15*k-8*l-11*s+1*a+13*d-1*o-1*z+66*i-21*b+11*P-6*R+38*H+2*T+7*w+1*Pay)) else 4*k-5*s+4*a+6*d-4*z+18*i+7*b+6*P+1*R+8*H+3*T+1*Pay) else 0) else if flat then (if pure then (if fine then (if even then (if deeper then 14*k-5*l-19*s+7*a+6*d+3*o-7*z+49*i+12*P-8*R+6*H+8*w else 104*k-25*l-89*s+25*a+49*d-19*o-25*z+351*i-32*b+11*P-4*R+8*T+6*w+4*Pay) else 67*k-24*l-72*s+25*a+6*d+13*o-25*z+231*i-38*b+32*P-32*R+154*H+34*w) else (if even then 13*k-5*l-10*s+1*a+8*d-1*o-1*z+48*i-7*b+5*P-2*R+28*H+1*T+4*w else 91*k-28*l-88*s+12*a+60*d-12*o-12*z+325*i-7*b+36*P-13*R+4*T+16*w+2*Pay)) else 4*k+4*d+24*i-8*b+4*P+2*R+8*H+6*T+Pay) else 0
 | _ => 0

theorem charge71 {c:Tag} {flag active flat pure fine even alt deeper top:Bool} {tier:SecTier73} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:rootSite67 c flat R T Pay ∧ ((c=.nq∨c=.nr)→deepSite69 flat pure fine R T Pay))
    (hard72:e=1→i=0→∀ j:ℤ,o=2*j→m≤a∨2*m≤h)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
    (more:(g₁=0∨zd=0) ∧ (if even then (g₁-zd)%2=0 ∧ g₁%2=0 else g₁-(g₁-zd)%2≤sec ∧ g₁-g₁%2≤sec))
    (layer73:fine=true→if deeper then (R-T)%32=0 ∧ (if top then (R-T)%64=0 else R-T-(R-T)%64≤Pay) else R-T-(R-T)%32≤Pay)
    (more73:even=true→secSite73 tier g₁ zd sec):
    0 ≤ grade71 c flag active flat pure fine even alt deeper top tier k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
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
     ·exact r73NqStep305 r p exc exc0 exc1 Pay site.1.1 site.1.2 (common rfl) hard72
     cases fine
     ·cases even
      ·exact r73NqStep303 r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) hard72 (common rfl) local66 pole0
      ·exact r71NqCross r p exc exc0 exc1 (common rfl) pole0
     ·cases even
      ·exact r71NqEighthFlat r p exc exc0 exc1 (site.2 rfl rfl) (common rfl) local66 pole0
      ·have level:=layer73 rfl
       cases deeper
       ·exact r73NqStep316 r p exc exc0 exc1 Pay (site.2 rfl rfl) level more.1 more.2 hard72 (common rfl) local66 pole0
       ·exact r73NqStep332 r p exc exc0 exc1 (site.2 rfl rfl) level.1 more.1 more.2 hard72 (common rfl) local66 pole0
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact r72NqFourthRoot r p exc exc0 exc1 Pay site.1.1 site.1.2 (common rfl) local66 pole0
     cases fine
     ·cases even
      ·exact r72NqEighthRoot r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact r73NqStep304 r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) more.1 more.2 hard72 (common rfl) local66 pole0
     ·cases even
      ·exact r72NqFlatSec r p exc exc0 exc1 sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact r72NqFlatEven r p exc exc0 exc1 more.1 more.2 (site.2 rfl rfl) (common rfl) local66 pole0
  | nr =>
    have site:=root.2 (Or.inr rfl)
    cases alt
    ·cases flat
     ·exact r73NrBase r p Pay site.1 (common rfl) hard72
     cases pure
     ·exact r71NrFourthRoot r p Pay site.1.1 site.1.2 (common rfl) local66
     cases fine
     ·exact r71NrEighthRoot r p Pay site.1.2 (site.2 rfl rfl) (common rfl) local66
     ·exact r71NrEighthFlat r p (site.2 rfl rfl) (common rfl) local66
    ·cases flat
     ·exact r72NrRoot r p Pay site.1 (common rfl) local66
     cases pure
     ·exact r72NrFourthRoot r p Pay site.1.1 site.1.2 (common rfl) local66
     cases fine
     ·exact le_refl (0:ℤ)
     cases even
     ·exact r72NrFlatSec r p sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66
     ·have m73:=more73 rfl
      have q73:=layer73 rfl
      cases deeper
      ·exact r73NrStep16 r p more.1 more.2 (site.2 rfl rfl) Pay q73 (common rfl) hard72 local66
      cases top
      ·cases tier
       ·exact r73NrSec2 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact r73NrSec4 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact r73NrSec8 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact r73NrSec16 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
      ·exact r73NrStep64 r p more.1 more.2 q73.2 (common rfl) hard72 local66
  | eb => exact r73eb r p
  | ns =>
    cases alt
    ·exact r71ns r p (common rfl)
    ·exact r73ns r p (common rfl)
  | pb =>
    cases alt
    ·exact r72pbFlat r p
    ·exact r72pb r p
  | qa =>
    cases alt
    ·exact r71qa r p
    cases flat
    ·exact r71qa r p
    ·exact r72QaFlat r p (root.1 rfl)
  | qb => exact r71qb r p
  | four =>
    cases flag
    ·exact r72fourU r p det0
    ·exact r71fourM r p det0
  | eight =>
    cases active
    ·exact r73eightF r p det0
    ·cases flag
     ·exact r73eightB r p det0
     ·exact le_refl (0:ℤ)
  | ha =>
    cases flag
    ·cases alt
     ·exact r73haX r p det0
     ·simp only[grade71,Bool.false_eq_true,ite_false,ite_true];linarith only [r71haXAlt r p det0, r72haX r p det0]
    ·cases alt
     ·exact r71haU r p det0
     ·exact r73haU r p det0
  | lg => exact r72lg r p
  | _ => exact le_refl (0:ℤ)

theorem grade71_total {F:Type} (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F→ℤ):
    (∑ x∈set,grade71 c flag active flat pure fine even alt deeper top tier (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    grade71 c flag active flat pure fine even alt deeper top tier (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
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
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade71_raise (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:SecTier73) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0≤grade71 c flag active flat pure fine even alt deeper top tier k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀) (ex:exc≤X₀) (se:sec≤S₀):
    0≤grade71 c flag active flat pure fine even alt deeper top tier k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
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
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionCharge71

section ProofsCompanionHaXPlus67
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67bhaX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (c7:0≤ uu-zz∨0≤ -yr+uu)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (h9:0≤ 2-rB)
 (c6:0≤ 2*w+rB)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (g8:0≤ 2-rF)
 (m2:0≤ -a∨0≤ -1+a)
 (b6:0≤ -1-d∨0≤ d)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (n5:0≤ -v∨0≤ -1+v)
 (h7:0≤ -yy∨0≤ -1+yy)
 (q9:0≤ -k-2*a∨0≤ -4+k+2*a)
 (m1:0≤ 3-d∨0≤ -4+d)
 (h4:0≤ -4*R∨0≤ -4+4*R)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j9:0≤ -1-w∨0≤ w)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (r1:0≤ -4-R+T-uu+rB-rE∨0≤ R-T+uu-rB+rE)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (s9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (score62:0≤ 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (plusaug123:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 43 (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_27) (.branch 3 row68_104 (.branch 4 row68_7 row68_9))) (.branch 7 (.branch 6 row68_8 row68_4) (.branch 8 row68_18 (.branch 9 row68_5 row68_115)))) (.branch 15 (.branch 12 (.branch 11 row68_109 row68_105) (.branch 13 row68_2 (.branch 14 row68_3 row68_33))) (.branch 18 (.branch 16 row68_65 (.branch 17 row68_0 row68_35)) (.branch 19 row68_80 (.branch 20 row68_1 row68_116))))) (.branch 32 (.branch 26 (.branch 23 (.branch 22 row68_388 row68_224) (.branch 24 row68_191 (.branch 25 row68_129 row68_130))) (.branch 29 (.branch 27 row68_151 (.branch 28 row68_135 row68_179)) (.branch 30 row68_343 (.branch 31 row68_152 row68_153)))) (.branch 37 (.branch 34 (.branch 33 row68_225 row68_237) (.branch 35 row68_307 (.branch 36 row68_522 row68_231))) (.branch 40 (.branch 38 row68_405 (.branch 39 row68_60 row68_181)) (.branch 41 row68_209 (.branch 42 row68_287 row68_228)))))) (.branch 64 (.branch 53 (.branch 48 (.branch 45 (.branch 44 row68_21 row68_124) (.branch 46 row68_426 (.branch 47 row68_284 (.leaf (.le (.num 0) (.add (.mulL 2 (.var 14)) (.var 24))))))) (.branch 50 (.branch 49 row68_68 row68_192) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 20)) (.var 26))) (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 14)) (.var 20)) (.var 22)) (.var 23))))) (.branch 52 row68_285 row68_390)))) (.branch 58 (.branch 55 (.branch 54 row68_45 row68_394) (.branch 56 row68_280 (.branch 57 row68_393 row68_541))) (.branch 61 (.branch 59 row68_803 (.branch 60 (.leaf (.alt (.le (.num 0) (.mulL (-4) (.var 10))) (.le (.num 0) (.add (.neg (.num 4)) (.mulL 4 (.var 10)))))) row68_55)) (.branch 62 row68_402 (.branch 63 row68_427 row68_63))))) (.branch 75 (.branch 69 (.branch 66 (.branch 65 row68_259 row68_408) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))))) (.branch 68 row68_490 row68_409))) (.branch 72 (.branch 70 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.num 4)) (.var 10)) (.var 12)) (.var 21)) (.var 24)) (.var 26))) (.le (.num 0) (.add (.sub (.add (.sub (.var 10) (.var 12)) (.var 21)) (.var 24)) (.var 26))))) (.branch 71 row68_488 row68_602)) (.branch 73 row68_804 (.branch 74 row68_407 row68_406)))) (.branch 80 (.branch 77 (.branch 76 row68_722 row68_489) (.branch 78 row68_61 (.branch 79 row68_99 row68_12))) (.branch 83 (.branch 81 row68_16 (.branch 82 row68_31 row68_327)) (.branch 84 row68_805 (.branch 85 row68_723 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 5 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 15 (.var 7))) (.mulL 3 (.var 8))) (.mulL 5 (.var 9))) (.mulL 1 (.var 10))) (.mulL 7 (.var 11))) (.mulL 2 (.var 13))) (.mulL 2 (.var 14))) (.num 0))))))))))
  (.step 22 (.step 32 (.step 50 (.step 62 (.sum 24 21 0x84640641141e61840c2eac4828f4327aac588cc02c22a46222a44a4c04aa17a43425e41425e41251e0403384244484027aa87c0e841a4a24a822a06400dc94) (.step 65 (.step 61 (.step 67 (.step 66 (.sum 21 21 0x123406140423090302c8641f45a59816035070f08c42940a302550090d13c0f443c1421e09150100788051f0862ba541401900492836082) (.step 34 (.sum 28 21 0x28d84aa22d44a8007749425200840e3b8825d1187c460507a25200640e96c5a016dc540137c5037b0044252004009484323a3b82c0108c1c189f414189f41250a3c0c88dc4061d6bc02) (.sum 21 21 0x1124063b042051141908183b4321ae2d3300b0f4954b10440ee1a3801e8a6828354120521419900a5b0f8704a83b0320032500a84018882))) (.sum 13 8 0x816502a10d49a611515a840882)) (.sum 13 8 0x816502a0f507ca4d308a840882)) (.sum 15 16 0x4864916a0161462289492a8e1a40408848900903e241a495041932101882))) (.step 62 (.sum 21 20 0x58203219078e0878124502e2061091209486592458610161c12a8248685cc142e609250100bc848624029103e0d5068d095070064) (.sum 24 20 0x2ba40633243c65440c2814322b6c5a72002c37841c34e4aa0e84340744140744125020403a64025e887c2f041a3644a8086422332064003c94f1f420))) (.step 62 (.sum 16 18 0xc4063416641e640c444814328458802c444a44aa1c144c12204024244402807c141a44a8) (.step 57 (.step 67 (.step 66 (.sum 14 4 0x2210c622102086) (.step 69 (.sum 15 19 0x9078a19443840585128a55143e38287049820242488b85009a30141a294852a20451420) (.step 56 (.step 59 (.step 63 (.step 55 (.step 81 (.step 60 (.step 61 (.step 34 (.sum 14 17 0x24062210c165030c5a40b0c3a32a884441e8c5e3048c0261f0ca82228c20) (.sum 26 23 0x17804aa51452a005e4945240229490084ca9c1f27b207a15b81c949045e20651680a0454524011149043a29210d0a4843292d40b018b41c13230504c8c12bfb90303cf40ae235018fc4402)) (.sum 19 20 0x1080c11032103f1c40a089543d0d0f03d1e43e280f0791983c3b3707008804781f164371e4a60895005088983900c94)) (.sum 19 17 0x4e4060a108a503016190407e148b441128825514078030ec0f1482a301e07c04144212a0483924420)) (.sum 12 2 0x87e8a2)) (.sum 22 14 0xd910199e40ca881f83641c031028d644a3592a81644c0d61d8f24023681b8d24a81b01ca8a420)) (.sum 15 17 0xcaa1948728064d088490fca1f062d0c4a187ca0b0e101c1a382c70492063c06)) (.sum 14 16 0x221140c30c902c5028c4a32a8c3e500104021d8c0281f0ca432a0c20)) (.sum 22 16 0xa1501965c0c0b70c8d745a3040b03b41c2d9128b64aa16c1000dc4c0ed09264070135008d707c24d068954a8)))) (.sum 22 16 0xa1501965c0c0b70c8d745a3040b03b41c2d9128b64aa16c1000dc4c0ed0904d40235c2189341a2552a264420)) (.sum 15 14 0x32030c3248b500b122524aa20811091201207c483492a0c396420)))) (.step 22 (.step 34 (.step 62 (.sum 19 18 0x342031f416a483c29030a2245045858058210408225104aa0e86038110260a23c122c849401f0ba0d0c4a8) (.step 56 (.step 63 (.step 81 (.step 57 (.step 60 (.step 32 (.step 50 (.step 66 (.sum 19 20 0x1a9544d2a048424607e0f0e4251883a2d1d4561a8940c110e8200ec3411864940b076115d4202483839030420525402) (.sum 21 18 0xac954464a82b0423481facc0f82e8722b032039168168a8810442b0200570c8e48401241c502060b902a6480c6e402)) (.sum 20 17 0x2b4aa2d4a8b207e3407c228722b0640945a044542b0402b43c15c32934201e41c4240c3040a5040653402)) (.step 67 (.step 66 (.sum 14 4 0x2210c622102086) (.step 55 (.step 69 (.sum 23 21 0x41641e0dc864aa10e06c0160d241c0588201711282e25507443e09d82813b048a802000244c174848aa11711a23017141a0e89481112a154045134420) (.step 61 (.sum 18 20 0x9901850844d0301432401f8545a150e8440a1112894aa0c110a07a15178740207148f07c1d2a04872142289420) (.sum 22 21 0x6c4aa1592a1c04a6021252aa07e7001f1c007a2f01e1348728981c26606e7011982c44a2e4101c043e3810d05cc321e80b0c440c95902814402))) (.sum 22 17 0x28e4061ac2119e40c0d70caa207e0d9070e240a359128d64aa059130f24021ad181ac07c3681b8d24a82861ca8a420))) (.sum 24 16 0x8434062e5c0c013c3224645a17102c07d41c0b14101bf44a1bf4aa02704002ec4c0c74242460861ea41a1384a87bc420))) (.sum 18 17 0x204063d058c40c19168e02c1112844aa0b0c0504411000c0783d048607c1028824a8121c9e420)) (.step 78 (.sum 23 16 0xea080c729168f90160ea4102c88945912a811e180470440a4800069131482121ca07c4581383f92a066c396ea420) (.step 32 (.sum 17 19 0x1b2a92950309ce03f101f020e4445a36250410018680c32341621090184554200a0f03072180d0c02) (.sum 18 15 0x1a406030cac07e19168802c29128a4aa04100c42469008607c18270e4a8061c9e420)))) (.sum 12 2 0x87e8a2)) (.step 60 (.step 57 (.step 32 (.step 50 (.step 66 (.step 59 (.step 67 (.sum 17 17 0x140862842101f810ec18722a312010088681c324016110890840241c120d0905048246408) (.sum 21 16 0xe620306d030b48b448410192250c92a8468604604405a261190905f0ec5a0863d20d16128014950e6420)) (.sum 22 21 0x5f4060a42114840c2450c8a445a7240b07741c3811884e40a2dd2a84a4340950502541252c1008b87640d0083e41a3292a04a4222dc193c8420)) (.sum 24 19 0x1de4aa0e84a81084a42e608400e07eb9807c09b0721de064039c5401744c37b0441de04010843e020c3205402c23242014441a4ab40c9d8406)) (.step 61 (.step 66 (.sum 24 21 0x5194060c908415043c20e40c0544321b345a19202c11b41c0c946208a4101504aa010c3417104001e44c0b042424241a0ed4a8010c22150064021456909420) (.sum 19 21 0x6640617108610f202060cc320a8a811028d2550a844900f44905092091a0400480427180920d024a4149504e1c8d03206420)) (.sum 23 20 0x7b8780131401ae06051432039810103168fa8160dac1c07b9543ea11057e1a15f07a339080165090ee83e13441a05a9502ad0881ec3248dc20))) (.step 67 (.step 66 (.sum 14 4 0x2210c622102086) (.step 69 (.sum 23 21 0x41641e0dc864aa10e06c0160d241c0588201711282e25507443e09d82813b048a802000244c174848aa11711a23017141a0e89481112a154045134420) (.step 61 (.step 64 (.sum 16 21 0xd40620844c16240c607e245a502c243a241014aa1c305044407a245e4c122080607c341a34a0208a6420) (.sum 21 16 0x30a550a92a1841001007c10c39041168228a82704009e1904c0b1288401941c2c20d3b1033b680c0d402)) (.step 81 (.sum 25 22 0x279b80c2240843bbe0632161f875d05829dc101366250ad32a80b78600b704407e21a07e01e883887c07544c0fc2332a201f0c158347338a211225207e129801292885b420) (.step 53 (.step 65 (.sum 25 18 0x4a954a33c9e79ee4d000925110010510007c88003d00df13002a89465b044196e18332c0b1090845df042002fe0e01330314b1814d99406) (.sum 20 19 0x6e4064cc0c07c324907e1e02c3441cf306a1444a144aa144342843e0f04003c4c28466df41a354a0284a63242014082)) (.step 55 (.step 52 (.sum 15 17 0x5c06482c9031c3f145a505881a86250caa18604111209186820f83068e505420) (.step 64 (.sum 19 21 0x7c323e810052a8861a2107a4287c601e0782021466820e018201f8342107c630dc15068e24f034a04294c0b088dc3900c94) (.sum 20 16 0x8a4064640c074320245a05c541a06a1c4aa0e04038080040680207c0841a040a20a4a80e87220420))) (.sum 17 13 0x11c063206321f850583c1028350b12859540c4c28370f068d940f420))))))) (.sum 24 16 0x8434062e5c0c013c3224645a17102c07d41c0b14101bf44a1bf4aa02704002ec4c0c74242460861ea41a1384a87bc420))) (.sum 20 16 0x12caa1fca07007e0d07c140720d45a0345412c4a0704403c302082c4d42009c1c2f41a3e4108fc06)) (.sum 15 17 0x5c06482c3031c3f145a505870406250caa1860411103c241220f83068e505420))) (.sum 18 17 0x344063f058840c29169602c0d07044102112884aa0f0c070443f0488424c81c0a07c3506864a8))) (.step 62 (.sum 22 19 0x1c04061e5059f541e1971222dc585a00b030410171128604aa21811043434125050c24122f10922d87c271068484a80d508800c94) (.step 32 (.step 53 (.sum 22 20 0x23f0188a40c05f0c80345a2620b119c1c26902bcc06a05b12826caa104110384340710501c4120bc1000307cd2d06873ca0009250c5420) (.step 66 (.sum 23 20 0x21280c1d821021a1908d45a3f00580b90703b23103041039e0d41b91283725504f04414b8683f010003a260e342409e950297088a5a2b4cb420) (.step 50 (.sum 21 20 0x67203100210d483c1c4501021901916970058c406a202552f01107c86804c1400e141810920c0f80c4a01325407d088800c904420) (.sum 23 20 0x26c9542d12a0c003e36006a26c0c81291680862a04e4501be0883cc1009b21e04e4340f38646f80b0db2125f442013883c0c90402e206478406)))) (.step 67 (.step 66 (.sum 14 4 0x2210c622102086) (.step 50 (.step 57 (.sum 27 22 0x2c696031b4f8847d328182f150c8c9841608a6c1c05bd8a868292a98e50220d20434078b87c1a410501182146d3e07c2bdc834062d2781e2e520dcaca819d10e45e2819002824a333ac20) (.sum 27 22 0x16d6203172608401c48a01cbd0c967b01607be41020bc954c1b0110883a1a08c843e11078280b5b0a0e7c2125c9807c2b148342321290607254037842207520e4397819002024a3d54420)) (.step 57 (.step 55 (.sum 20 19 0x8a4062d0844040c03c32054540440a1a4aa1a0440c43e0240207460ce07c2406e1241a264a40a4a80a8721a06406420) (.sum 24 19 0x7d440614908420843c55640c0a4c3217e02c1ce41c2084aa20804403e44c14946072c07c2ca06e35a41a0844a01464a80ba872208064d2a420)) (.sum 24 18 0x590406088c1612843c17845a25002c09b41c0884101284aa128044088c1200c44c25c4242a007c29541a0d84a808b8721280648b8420)))) (.sum 24 16 0x8434062e5c0c013c3224645a17102c07d41c0b14101bf44a1bf4aa02704002ec4c0c74242460861ea41a1384a87bc420))))) (.step 35 (.step 34 (.step 62 (.sum 19 21 0x684063e82d49079621e0a40c288914116160162c43a10820411288255074301c088b0118260a23c122c849401f0ba0d0c4a8) (.step 67 (.step 32 (.step 50 (.step 69 (.sum 16 23 0x9c063416541e3c3c0c5a582c0c1c141024aa58461c144c12246644245c5c3c60087c441a24a61ca82064588a8c20) (.step 66 (.sum 24 24 0x804aa0604a80024928a408624808407c0642c446207c45a41404637404041443c41443a17c43409643241802c0f242416242258c42017641e12241c1e341a061c14061c12040410) (.sum 22 24 0x2512a86f4a81a129004c92228228f3084f301f001064229178dd0464b8110760401d50f16743a0eb0d016c305f00b096426031091714200fd0684a4103f303307406))) (.step 66 (.sum 24 23 0x68bc061770844a443c2ed40c1b7c2606dc321c6c5a4b182c20341c1774622ee43a0e14101c24aa04e4342ee04625204006d42400649234341a151ca81b606425fc56e08c20) (.step 61 (.step 57 (.sum 19 21 0x6640617108610f202060cc320a8a811028d2550a844900f44905092091a0400480427180920d024a4149504e1c8d03206420) (.sum 26 22 0xc5810187dd084a575078dc543c0101168c5502c309d0e82c241026492a8043c30280811292f07a309c11897b04051150900f845242190687dd4a418a92a04e987225ec190017496)) (.sum 20 20 0x16caa0f4a807ca04507c2707a1e45a16c4a1c846030441cc3c1cc3a01c304382c274260e424964200bc1c2941a2e40c76c06)))) (.step 66 (.sum 14 4 0x2210c622102086) (.step 69 (.sum 23 22 0x20b20f06443c0dc8647410e06c0160d241c0588201711282e2550d804609d82813b048a802000244c174848aa11711a23017141a0e89481112a154045134420) (.step 57 (.step 61 (.step 63 (.sum 18 20 0x9901850844d0301432401f8545a150e8440a1112894aa0c110a07a15178740207148f07c1d2a04872142289420) (.step 64 (.sum 18 22 0xe1018c084210f1840c59099807e31169e02c510e864aa0f0c13044081e8c45e20118c080e81f1241a4928008723022a4420) (.sum 21 21 0x1ba4060e042049079a48180e4320603f0191683887410c54062051512a8c00f41c45e02e0a017048e01001607c1fa0d0792a0490e41c08a))) (.sum 20 20 0x124aa0c4a8184a4064a0180848607c2607a028721244a100460b0440843e1043a05c303602c26426484201241a3040c70406)) (.sum 19 22 0x2020305884248782d0986e2d1d02c2f8742d04032250bcaa068602e1102e2f12046208480f0091c3e0e41a139501e1c82c4538c20))))) (.sum 20 20 0x76c061cc3c2e40c274261e45a4382c0bc1c1cc3a16c4a16caa01c30030441c8460e424450862941a07ca00f4a82745696420))) (.step 67 (.step 32 (.step 62 (.sum 22 22 0x2a12a87e4a800924bc607cf19160a444a2b9122700463981127043c9c10e8734349d00b14242416508b6041e41d068d24161ff05151c1215104316406) (.step 53 (.sum 22 23 0x8fc062630f08a40c05f0c80345a2620b119c1c2630e89a40af301a816c4a09b2a8410440e10d0988460710501c4120bc1000307cd2d06873ca0009250c5420) (.step 66 (.sum 19 23 0x4901840421c43c0e84c0d0c8422d2302c0283821188e21d1e06a0c894192a8182208c343808c381008212024a00895023088c22b4a420) (.step 50 (.sum 21 23 0x339018801086a41e5c21e071140408640645a5c0162e10e9880d4404aa5e0220f90d17008c04c1400e141810920c0f80c4a01325407d088800c904420) (.sum 23 22 0x9b2550b44a83000f8d801a89b03204a45a0218a8139140df0230df0441e6080bd10f0df21d04e4340f38646f80b0db2125f442013883c0c90402e206478406))))) (.step 62 (.sum 22 22 0x2a12a87e4a800924bc607cf19160a444a2b9122700463981127043c9c10e8734349d00b14242416508b6041e41d068d24161ff05151c1215104316406) (.step 66 (.sum 14 4 0x2210c622102086) (.step 69 (.sum 23 22 0x20b20f06443c0dc8647410e06c0160d241c0588201711282e2550d804609d82813b048a802000244c174848aa11711a23017141a0e89481112a154045134420) (.step 57 (.step 50 (.sum 22 24 0x9d3018c98842b50f1ae40c1610c8d082c103070c6c3a04f150ba4aa5e01106443431a11834c140470a32607c0152489041a03d27819ca41932a0598722c019180c20) (.step 55 (.sum 20 19 0x8a4062d0844040c03c32054540440a1a4aa1a0440c43e0240207460ce07c2406e1241a264a40a4a80a8721a06406420) (.sum 25 23 0x4c5101829210865943c59e2060a490981498645f202c16c20e12a50e88849542f90440a4a2f0d801180b889881d07c2e6037198906825c9402b84a80a24390be419029211592c420))) (.step 50 (.sum 24 24 0x56a4062de08447043c0e84325a602c00841c57e43a0fc4101f84aa5fe04421743457e046115c1405cc28364424b7807c01449224441a10e4a417a4a805a4220680721d0064776420) (.sum 20 22 0x5f4060f41e37c3c124261945a3702c0b41c01c6226c3a0a410144aa1284401c5e25046284242b87c2e41a0f4a80c072128640188a90420))))))) (.sum 17 21 0xf4062a1e19030a84c445a501609070a874344a1a550411018685046121228218c83414a0125403088c8ad6420))) (.step 50 (.step 62 (.sum 25 22 0x259080c043c1619fa0f13c703003889045f45845c816076d1890348742fe4100eda25110d2a863f86881a046021e09001909013e80445f07c01ee490d452a03b60c8012496) (.step 69 (.sum 20 22 0x804060c4160a4501640c0445a2e02c1443a0e4101a4aa0a4342e04606c1412c12024241a45c044020407c0f41a124a81a0641a08a22420) (.step 67 (.step 56 (.step 66 (.step 32 (.step 65 (.step 59 (.sum 26 21 0x1b3240632d821011741c338118809941001292a865b4300c0b05004ac1203a10a006f44c00550d8650876cb6021805841a617d2783c542200a8190004494012908061a082) (.sum 23 22 0x2b020302a0844968180d90980922d2a602c0288384911892521d01640a2409540550c05421a24a0460530ec25821809a4900841a1b09503e8190a221004f082)) (.step 59 (.sum 23 19 0x16b1018c884200e45a06083897d18814a2a20841019c9540dd0c01561a12304012a0ed8d82186920d00a4a008c9503381907521002a882) (.step 61 (.step 63 (.sum 22 21 0x2324060e0210a440c0190c93207e0511686202c3191884a43a0210409a4aa0c81e84a046110100078762e9008fe0862712a08e06403125890420) (.sum 20 22 0xf8406030846640c0c432fc07e4045a6402c2f4626443a3e4102c4aa29c343407a640461b0400c44e098766041a6c4a02c0647842011882)) (.sum 19 22 0x35a03090844881885098ca2d3702c3a8c4590e84208144aa068600b0d0583d160460608019090043b1241a1e950501928a1002882)))) (.sum 14 4 0x2210c622102086)) (.step 34 (.sum 20 23 0x28caa1eca8014920888a26884ba87c1e06408c5e20c5a380463584440c3a0d43407c306902c2f42669c200241e1241a154104940cda40600c02) (.step 81 (.step 61 (.step 57 (.sum 27 23 0x11d01018884042386a40c1108864c0180b180321d00f040a2f309546630110e22a1a0e3207a600c08c16b70500f261400c244e6bdc0f818910683fe2500f524a81b600e4442019006924a0966420) (.step 59 (.step 54 (.step 53 (.sum 25 22 0x2ee95400a4a422c2500051253e080d407086403d631001b1300cd8944d084600521f13430e84608680054302a081601c30982ee8407d2c1cd0b20d14d7030b9e814915406) (.step 76 (.step 65 (.step 33 (.sum 14 6 0x9018c304108c3621c8882) (.step 78 (.step 55 (.sum 21 20 0xbe203181030980581b4621a21d0491287495401c300721a0d0119a08000b070114372a82712c144088720c03200c1b0019280c496) (.step 60 (.sum 17 20 0xaa030b030984c902c1a31130e8689434aa0e1812118908468782e12101b9213814a01254081c860d8b420) (.sum 20 21 0xbb4065140c064262802c144622243a1644a164aa0a43001c34220464a4001f042220780744e1e06e1c09c340a21406c524200c882))) (.step 23 (.sum 14 10 0x221202e81aa07a4108c3681c209c21b0882) (.sum 17 24 0x22031621088181432122d0c0b88058443a1205092ab00f440461821050a0186d20701201182704950107210320e1b051046404)))) (.step 64 (.step 78 (.sum 21 22 0x3d280c1408442a06081098148648402c2421d0790405c894504aa038220770d09008d3c40001a271401f1dc138ce0a20a032039258a084017882) (.step 23 (.sum 22 23 0x38d4063e42107cc321b7168fb82e5e80b15443a78d0400686a0f71294ecaa35011097c348a61e80a45e528118e2c028a01f127ca83bc1900a08a06125897882) (.sum 17 22 0xb1082432122d0c0b88058443a2208092a880882434c03d10118285018769038090088100609c12541019030d86404))) (.sum 23 22 0x38920306a0842dc8187190981aa191fb45a8040588350e94d2081d74aa1a3868834118032271234025b4100e8c1f03f20d02f09834e9501a8192e6a100c5882))) (.sum 20 22 0xaa406204260745a3402c344622743a2e4100f4aa13c300d434270461587600c520707c014921641a150981f0a2034a80d0642706c1d420))) (.step 33 (.sum 12 4 0x844842c6086c) (.step 64 (.step 23 (.sum 20 22 0x244aa174a815ca4090a202c96b588601080b587a918703786c220640144c2b8460984215c3e2bc3a114328f02e3082c44c24014106e406) (.sum 18 24 0x4d018e40c110c8845a120b8e02c390e85410192a84044150d2807a381198400070a0144e481c200861020080a2092a08064201b09404)) (.sum 23 22 0x214603126c0c00789007309810a2c1fe82c38287429d04078a550afc3401e87c7041183102102140204210c69820006e4900f4a417795003c1b001a4b0d3c20)))) (.sum 18 21 0x3040610211e40c090c8c45a480b06462490e8a4aa110d0a07a48119e400091384876481f0c41a2828844a8281918420))) (.step 33 (.sum 19 22 0x76550aca8099480628898426707c1a0f43a190722d0e046300885e108261f0e43a09860a40b0da1337c201883415041020658406) (.step 59 (.step 54 (.step 76 (.step 53 (.sum 25 22 0x2ee95400a4a422c2500051253e080d407086403d631001b1300cd8944d084600521f13430e84608680054302a081601c30982ee8407d2c1cd0b20d14d7030b9e814915406) (.step 65 (.sum 18 21 0x34aa2428870980a209b07c541e8406c481a8446219168344a081081436090c1202c2d0981c2291080c40c75018c400) (.step 64 (.sum 18 21 0x34aa242895098102102080fc1f2907a681a840641916910441b0d02432700b07426310906c22e1080241a35018c400) (.sum 18 19 0xe4aa312a0488270201207c081e9045a401187042410e84c34880b12426c1080641a41041040cf90186402)))) (.sum 20 22 0xaa406204260745a3402c344622743a2e4100f4aa13c300d434270461587600c520707c014921641a150981f0a2034a80d0642706c1d420)) (.step 64 (.step 53 (.sum 19 21 0x2d406268180b098281611c1c0f8c40b0e892055506a05894152a816180a43e0508c05132420d0d4a0149480a190283605420) (.step 65 (.step 21 (.step 70 (.step 71 (.step 58 (.sum 22 23 0x3982a2d10187440c0290980e4320411617e02c241028244aa93011118434b610f839c28b101c010086bb01d0044926c90686c0a21c50881c0640701b16c08c) (.sum 20 22 0xe64063a40c284264e02c384622243a0e44a124aa1c430014343e07a220460a400200420f876a20863808e3c07402492360a25042019082)) (.sum 22 23 0x3f82ae11019ee40c0690c8364588f80b21e43a1191289a4aa0ac1110ac3487811a544000ff0a00a44e0d02389a07c041248f041a6e82883406419108058882)) (.sum 25 24 0x268c1532e10f0dac8185284483382191b0116191005929443a29920815c12a9b240889a343494a0230a890009a38506c00867980401191068800950ce006467003600a125a12084065c08c)) (.step 76 (.sum 18 21 0x34aa242895098102102080fc1f2907a681a840641916910441b0d02432700b07426310906c22e1080241a35018c400) (.step 23 (.sum 21 21 0x7a4060860601f0981686518458474170b60b0b7874214100d65516e118da800458427ec384602187d130388a201e540581902c0d804c96) (.step 71 (.step 58 (.step 70 (.sum 21 23 0x820a96d80c20c1615e0622e0b05e8c43640a056250372a82f860780441e21a0ce1ea2287cd0070444430bc239be0e801c924320d0a2288518448888c) (.step 68 (.sum 21 22 0x1b954288a24444c0072485e11cdf088ccc433401c0150c839c626ee2c27e118dc0849fc3a09e1a05f0c07505820c264320d0af0306c814b6c06) (.sum 20 22 0x7a406a043c10c0c07c260b4320cc582d82c6d43a214101acaa6d0466d400570420c8868e888388a203ca8160641606c04c96ae4205008c))) (.sum 20 22 0xe64063a40c284264e02c384622243a0e44a124aa1c430014343e07a220460a400200420f876a20863808e3c07402492360a25042019082)) (.sum 22 24 0x1c00aa5fc0650f03019c4817d0cb424581c00b90b82c38f0e801c103492a81b43e38e1188cc000961081ac1895a1c0d908e0881f01b4a424f2a0be064051258e0404))))) (.step 71 (.step 72 (.sum 17 21 0x17c064e0625098a8b4c82c2a31090e818200c4a1655070c0b0f4343e10232b000611c7c1a3c51081903120f420) (.sum 18 23 0x1a406210f0244839098443229169e02c510e98410192a87044270d14046c1000408006239241a482888064261b04090910809882)) (.sum 19 22 0x3e2032040c34890190c8322d3202c64874c90405225164aa1a088670d190237e4000c89c30239b03e3041a6c14430191e2100d882)))) (.sum 23 22 0x214603126c0c00789007309810a2c1fe82c38287429d04078a550afc3401e87c7041183102102140204210c69820006e4900f4a417795003c1b001a4b0d3c20))) (.sum 16 19 0xe406840c6426445aa02c2462443a240a24aa207a4046c40020421876607c641a60a22064c420)))) (.step 65 (.step 63 (.sum 12 2 0x87e8a2) (.step 54 (.step 57 (.sum 31 23 0x33bb12a92a682500089049400ac89241fe9021191de03f1fe9007c103900e41fe9019005fd226244b404617eec088912d10e8a121a1a03fd243249ef8058018df0a0677621001fce41c2f96883404a9b05162bd20640a9c406) (.step 33 (.sum 14 6 0x9018c304108c3621c8882) (.step 76 (.step 78 (.sum 20 21 0xa24062ac0c0bc265302c13c6245c3a22c1001c4a184aa034301c434458463489c464a0808a2058720d8640606c014940149618420) (.step 53 (.sum 25 22 0x2ee95400a4a422c2500051253e080d407086403d631001b1300cd8944d084600521f13430e84608680054302a081601c30982ee8407d2c1cd0b20d14d7030b9e814915406) (.step 61 (.step 23 (.sum 14 10 0x221202e81aa07a4108c3681c209c21b0882) (.sum 17 24 0x22031621088181432122d0c0b88058443a1205092ab00f440461821050a0186d20701201182704950107210320e1b051046404)) (.sum 15 11 0x80b20351044186901ea03e20984138508a2100882)))) (.sum 24 22 0xba240600488431840c20642601245836602c3a646230c43a37840a0de4aa19443030c0463bf042098c361aa41a1ac09829a4a007e06432c86c00c4940cc4201e8882)))) (.step 33 (.sum 12 4 0x844842c6086c) (.step 21 (.sum 20 22 0x402ac1c0644c0c0dc26044328602c71c3a22c101144a204aa0384436c34718460442800c4e03c9234c1a5f4a0a18a2080640806c20420) (.step 64 (.step 53 (.sum 19 21 0x2d406268180b098281611c1c0f8c40b0e892055506a05894152a816180a43e0508c05132420d0d4a0149480a190283605420) (.step 76 (.step 23 (.sum 20 22 0xb44061dc0c1fc327602e8a02c1b4103f4aa91044294345143e19c1408c2804c4c654242041a8a098514a42d4a8184223f0649006c3f420) (.sum 24 23 0x99c4064a5c0c1d2c3218c82e7ce02c11006a3a54aa87b04426b43446b43e010414089c28039c4c3f74241004027ce09846b4a42df4a81584223a506481006c3a5420319404)) (.step 23 (.sum 23 22 0x101a03051c0c04c84c0a70ca17a2c22302e2220586f10e851a080674aa05b8686f0118870213c807085e10c00f2487904c11b4a044a14414c1902983600d496) (.step 61 (.sum 26 23 0x4d182a1abb0304064320ce51684d182e1f540b087b43a035b0403664aa98281e887b046237f00006f0421b93061c320708b4421897e08003602602804a8203019080c06c00652589a3404) (.step 71 (.step 52 (.sum 22 22 0x9370194a40c0d5099e887e01f1616a82c0e11894543a01f1285ccaa0170c08c4345141183388602c238768682c70680f8984572802d06401525055420) (.step 70 (.sum 20 23 0x9bc063340c114266182c0a4624743a15c100bc4a16caa0243020c340b87a0943e47046048860408e02c9225c1a43ca06f8a206064194200488c) (.step 68 (.sum 16 16 0x24060c26545814622c3a0c3028462842507090865088108e18682c1a30981c9e) (.sum 20 22 0x82c06bf43c1040c09c260d4320dc583482c80c3a274101bcaa80846668420d88607080aa08848ca08b0a21a0641a06c05496cd4205f88c)))) (.sum 22 24 0x1c00aa5fc0650f03019c4817d0cb424581c00b90b82c38f0e801c103492a81b43e38e1188cc000961081ac1895a1c0d908e0881f01b4a424f2a0be064051258e0404)))))) (.sum 23 22 0x214603126c0c00789007309810a2c1fe82c38287429d04078a550afc3401e87c7041183102102140204210c69820006e4900f4a417795003c1b001a4b0d3c20)))))) (.sum 18 21 0x3340608210e40c35098143239169e02c450e914101912884aa1f0d1104605139607c5506964a0bc2882064910805882))))) (.step 54 (.sum 19 21 0x544063d8184b0989a2d2002c038384f1886e1d07410038943d2a81a180d84601898e81c0c03e0c41a1695036190303605456) (.step 53 (.sum 19 21 0x2d406268180b098281611c1c0f8c40b0e892055506a05894152a816180a43e0508c05132420d0d4a0149480a190283605420) (.step 63 (.step 78 (.sum 22 22 0x971018bf40c0d10982245a2000b0544621010e801c540890402c44a1c92a80a4300510f8400462d81c005c520881f05c09c0512904a4a810019006496) (.sum 15 16 0x580c3030624487e1058318861d0c10189452a8423187068046270e540864)) (.sum 23 22 0x258e031a640c07784d01a1f960816040c6250b87442f04018035036c4a18495400b0c092a1a00543e50b08c01b13861038152c1a4729400152901dc3200a494))))) (.step 34 (.sum 17 20 0xba0323030e84c545a58160307088c4443a0e08112a82860204420232021878340c9e1a541019068ad1420) (.step 54 (.sum 17 20 0xba0323030e84c545a581603070c8c4443a0e08112a82860404640430f068193c34a82032081b068ad1420) (.step 66 (.sum 19 22 0x2c20304884408186d098722d2902c2e8c4390e82a0800c4a1d954130c0261f0e0461210c310680e5004ca415950381906a2b37c20) (.step 23 (.sum 16 20 0xbc06440c3c261c5a102e582c3462243a141024aa0c30143e20462086141a14a41ca820640c565c20) (.step 21 (.sum 18 20 0x60aa640641030c42629169602c11188a43a11040444a212a83434281181c2830218641a192a0406409159e420) (.step 61 (.sum 23 25 0x5b82a97380c2a821113a0605742605a86439d1682dc171fe02c18e8c469d0e855e081214aa086868bbc1e82821f1a70461e78000871380860c0a00860a09483212a0908320b7404) (.step 63 (.step 81 (.step 33 (.sum 12 4 0x844842c6086c) (.step 71 (.sum 17 22 0x2f80c9c0c4a130f16990585c621e1d0304059541c302c3d070f8708cac0008210c218311c7c1a3c510729050c8f420) (.sum 20 25 0xd82affc067740c274480342605432504580d82e5a02c1f4625743a21c10294aa174341443e57046c9c000bc4e280861e08e3dc1a640a2144a4290641b404))) (.sum 12 2 0x87e8a2)) (.sum 16 22 0xfc06640c1c26887e245a502c2c623c3a1c100c4a24aa0c301434143e38460c4e20864c1a54a014a418646420))))))))))) (.step 62 (.sum 21 21 0x1224060b60b2110787287839c0c08a2430d161360589443a102081012a85b8689404603e0a0790485c8488a07c01e490750686095039064) (.step 67 (.step 32 (.step 53 (.sum 19 21 0x1c406088783b030121300c322605855070821d0e40a980d4152a8361a1004602080101f006494141a16940052a020320d420) (.sum 19 21 0x734063187815140e60616c260286443169b81620c3a188209e1a8c655054344108c081003e1201c02520f8472a0c4326ac20)) (.step 66 (.sum 14 4 0x2210c622102086) (.step 69 (.sum 22 25 0x24641e1b90c9544383600b05641c0b10405c4aa0f90d01843e3601186dc140430481f4285401000244c2e90922c45c6e11805c07c3d5068744a41112a05c0648b022914420) (.step 57 (.step 34 (.sum 23 24 0x1f89542a12a03d2520544a00129241a82287204244407c0790e42001903522f03445a2d408c29c1100321e1d443a0ea86807b0c15f0161424264c884024106930a06542406) (.sum 25 24 0x1f52550a712a020094814e4a001e249034c2283a61089eb07c0a4c390a7c1901a68bc7640460a9822067d0f106e87430c434034e1929580b04f484c92842007a20e08390691988190fc406)) (.step 63 (.sum 15 16 0xd80c90f0e240c26e0fca0b121d24aa408cd092201207c595021c90327c20) (.sum 17 20 0xee030f0f0f8182426c83f0316270581c1c861d1d04099546c3484230c1f01924941a6e50041c870c8b420)))))) (.sum 19 19 0x169018921e2140c2484c4916920160841c24874031503208124aa2408c1909006292408630834312a090325a420)))))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,⟨B,N⟩⟩⟩,⟨⟨b5,I⟩,⟨d0,⟨b0,e4⟩⟩⟩⟩,⟨⟨⟨d5,C⟩,⟨g5,⟨p,a2⟩⟩⟩,⟨⟨E,⟨t,q⟩⟩,⟨h1,⟨L,e5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,Xh⟩,⟨W,⟨c0,M⟩⟩⟩,⟨⟨c2,⟨h,Q⟩⟩,⟨a5,⟨F,c4⟩⟩⟩⟩,⟨⟨⟨f4,d4⟩,⟨c1,⟨c7,J⟩⟩⟩,⟨⟨b9,⟨g7,g0⟩⟩,⟨G,⟨j2,a6⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨s2,S⟩,⟨V,⟨h9,c6⟩⟩⟩,⟨⟨j3,a3⟩,⟨r,⟨g8,m2⟩⟩⟩⟩,⟨⟨⟨b6,r5⟩,⟨n5,⟨h7,q9⟩⟩⟩,⟨⟨m1,⟨h4,d7⟩⟩,⟨c3,⟨n,P⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,w8⟩,⟨B8,⟨j5,k7⟩⟩⟩,⟨⟨r1,⟨u8,l0⟩⟩,⟨s9,⟨old62,score61⟩⟩⟩⟩,⟨⟨⟨score62,plusaug123⟩,⟨plusaug14,⟨plusaug24,plusaug26⟩⟩⟩,⟨⟨plusaug29,⟨plusaug30,plush1⟩⟩,⟨plush2,⟨plusprev,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67bhaX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-5*s+3*a+6*d-1*o-4*(a%2)+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=row_i61 r pr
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree67bhaX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·simp only[grade61] at score61;linarith only[score61]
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaXPlus67
