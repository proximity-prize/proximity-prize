import ProximityPrize.SubmissionBinaryLower.CompanionQaRootNarrow72
import ProximityPrize.SubmissionBinaryLower.CompanionNrRootNarrow72
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlatExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEvenNarrow72
import ProximityPrize.SubmissionBinaryLower.CompanionQaFlatExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEvenExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNrRootExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlatExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNsExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootSecondExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRootExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionHaX72
import ProximityPrize.SubmissionBinaryLower.CompanionPb72
import ProximityPrize.SubmissionBinaryLower.CompanionPbExtra72
import ProximityPrize.SubmissionBinaryLower.CompanionLg72
import ProximityPrize.SubmissionBinaryLower.CompanionFourU72
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
import ProximityPrize.SubmissionBinaryLower.CompanionFourM71
import ProximityPrize.SubmissionBinaryLower.CompanionFourU71
import ProximityPrize.SubmissionBinaryLower.CompanionHaU71
import ProximityPrize.SubmissionBinaryLower.CompanionHaX71
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71
import ProximityPrize.SubmissionBinaryLower.CompanionPb71
import ProximityPrize.SubmissionBinaryLower.CompanionQa71
import ProximityPrize.SubmissionBinaryLower.CompanionQb71
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionNqCross71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNs71
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc nar:ℤ}
def grade71 (c:Tag) (flag flat pure fine even alt plus72:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec nar:ℤ):ℤ:=match c with
 | .four => if flag then 9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee else if alt then 14*k-2*s+7*a-2*d+3*o-3*z+46*i-6*b+2*R+13*H+9*v else 13*k-2*l+3*s+8*a-20*d+9*o+14*z+26*i-15*b+5*yy+4*R+3*H+1*T+8*v+2*fee
 | .ha => if flag then 9*k-6*l-2*s+7*a+25*d-14*o-2*z+36*i-9*b+27*yy+16*H+3*v+4*fee else if plus72 then 88*k-49*l-42*s+49*a+87*d-19*o-36*z+364*i-42*b+183*yy+18*T+91*v else (if alt then 9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w else 59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v)
 | .pb => if plus72 then 2*k+1*a-4*d+4*o-3*z+10*i-4*T+4*v else if alt then 12*k+5*s+4*a-21*d+31*o+52*i-5*b+19*H-31*T+31*v else 7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v
 | .qa => if plus72 then (if flat then 23*k-21*l-2*a+18*d+1*o-17*z+104*i-22*b+51*yy-20*R+23*H+25*v+22*w else 111576894*k-28679898*l+9530546*a+22571022*d+50795428*o-12584984*z+580000000*i-194473890*b+178011744*yy-28679898*R+124161878*H+130637986*T+89005872*v+28679898*w+65318993*Pay+124161878*nar) else 8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w
 | .qb => 3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v
 | .ns => if plus72 then 10*k-16*l-2*s-8*a+37*d-3*o-2*z+104*i-40*b+31*P+4*exc else 23*k-18*l-9*s-3*a+31*d-4*o+3*z+127*i-37*b+23*P+1*R+1*H
 | .nr => if flat then (if pure then (if fine then (if plus72 then 10116*k-1772*l-11168*s+2788*a+5582*d-1628*o-2788*z+35004*i-5015*b+541*yy+44*R+1780*P+270*v else 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v) else 17*k-4*l-13*s+4*a+8*d+1*o-4*z+80*i-25*b+6*yy+4*P-2*R+32*H+6*T+3*v+3*Pay) else if plus72 then 98*k-11*l-98*s+29*a+44*d+11*o-29*z+356*i-55*b+47*yy-9*R+41*T+34*P+21*v+19*Pay else 3*k-5*s+3*a+2*d+2*o-3*z+12*i-2*b+6*yy+3*P-1*R+2*H+2*T+3*v+1*Pay) else if plus72 then 23*k-7*l-34*s+11*a+19*d+7*o-11*z+103*i-16*b+14*yy-7*R+8*H+19*P+7*v+8*nar else 5618152*k-1689747*l-7082864*s+1696186*a+3387562*d+1226799*o-1696186*z+23080000*i-2762676*b+2762676*yy-1381338*R+11540*H+3076564*P+1381338*v+11540*exc
 | .nq => if flat then (if pure then (if fine then (if plus72 then 1277515*k-397670*l-1354320*s+428744*a+381504*d+53330*o-428744*z+4400000*i-558360*b-423530*R+79190*H+488164*P+451000*w+1320*exc else 67*k-24*l-72*s+25*a+6*d+13*o-25*z+231*i-38*b+32*P-32*R+154*H+34*w) else if plus72 then (if even then (if alt then 244*k-99*l-325*s+80*a+112*d+61*o-80*z+954*i+69*b-153*R+320*H+234*P+160*w+257*nar else 100*k-44*l-68*s+28*a-12*d+46*o-28*z+364*i-90*R+93*H+41*T+80*P+90*w) else 18*k-37*l+65*d-7*o+96*i-14*b-24*R+39*P+26*w+96*sec) else 13*k-5*l-10*s+1*a+8*d-1*o-1*z+48*i-7*b+5*P-2*R+28*H+1*T+4*w) else 0) else 0
 | .lg => 15*k-28*l+26*s+31*a-48*d+11*o-39*z+75*i+1*b+15*yy+1*R-12*H+11*v
 | _ => 0

theorem charge71 {c:Tag} {flag active flat pure fine even alt plus72:Bool} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:rootSite67 c flat R T Pay ∧ ((c=.nq∨c=.nr)→deepSite69 flat pure fine R T Pay))
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
    (nar0:0≤nar) (nar1:e=1→i=0→H=0→0<a→2≤a∨1≤h→1≤nar)
    (qa72:c.zero=true→e=0→a=0→h=0→ o=0→k%4=0∨4*g≤k)
    (more:(g₁=0∨zd=0) ∧ (if even then (g₁-zd)%2=0 ∧ g₁%2=0 else g₁-(g₁-zd)%2≤sec ∧ g₁-g₁%2≤sec)):
    0 ≤ grade71 c flag flat pure fine even alt plus72 k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec nar := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))


  cases c with
  | nq =>
    have site:=root.2 (Or.inl rfl)
    cases flat
    ·exact le_refl (0:ℤ)
    cases pure
    ·exact le_refl (0:ℤ)
    cases fine
    ·cases plus72
     ·exact r71NqCross r p exc exc0 exc1 (common rfl) pole0
     ·have e8:(R-T)%8=0:=site.1.2
      have loc:R-T-(R-T)%16≤Pay:=site.2 rfl rfl
      cases even
      ·simp only[Bool.false_eq_true,ite_false] at more
       exact r72NqEighthRootSecondExtra r p exc exc0 exc1 more.1 more.2.2 Pay e8 loc (common rfl) local66 pole0
      ·simp only[ite_true] at more
       cases alt
       ·exact r72NqEighthRootEvenExtra r p exc exc0 exc1 more.1 more.2.1 Pay e8 loc (common rfl) local66 pole0
       ·exact r72NqEighthRootEvenNarrow r p exc exc0 exc1 more.1 more.2.1 Pay e8 loc (common rfl) local66 pole0 nar nar0 nar1
    ·cases plus72
     ·exact r71NqEighthFlat r p exc exc0 exc1 (site.2 rfl rfl) (common rfl) local66 pole0
     ·exact r72NqEighthFlatExtra r p exc exc0 exc1 (site.2 rfl rfl) (common rfl) local66 pole0
  | nr =>
    have site:=root.2 (Or.inr rfl)
    cases flat
    ·cases plus72
     ·exact r72NrRootExtra r p Pay (root.1 rfl) (common rfl) local66 exc exc0 exc1
     ·exact r72NrRootNarrow r p Pay (root.1 rfl) (common rfl) local66 exc exc0 exc1 nar nar0 nar1
    cases pure
    ·cases plus72
     ·exact r71NrFourthRoot r p Pay site.1.1 site.1.2 (common rfl) local66
     ·exact r72NrFourthRootExtra r p Pay site.1.1 site.1.2 (common rfl) local66
    cases fine
    ·exact r71NrEighthRoot r p Pay site.1.2 (site.2 rfl rfl) (common rfl) local66
    ·cases plus72
     ·exact r71NrEighthFlat r p (site.2 rfl rfl) (common rfl) local66
     ·exact r72NrEighthFlatExtra r p (site.2 rfl rfl) (common rfl) local66 exc exc0 exc1
  | lg => exact r72lg r p
  | ns =>
    cases plus72
    ·exact r71ns r p (common rfl)
    ·exact r72nsExtra r p (common rfl) exc exc0 exc1
  | pb =>
    cases plus72
    ·cases alt
     ·exact r71pb r p
     ·exact r72pb r p
    ·exact r72pbExtra r p
  | qa =>
    cases plus72
    ·exact r71qa r p
    cases flat
    ·exact r72QaRootNarrow r p Pay (root.1 rfl) exc exc0 exc1 nar nar0 nar1 (qa72 rfl)
    ·exact r72QaFlatExtra r p (root.1 rfl) exc exc0 exc1
  | qb => exact r71qb r p
  | four =>
    cases flag
    ·cases alt
     ·exact r71fourU r p det0
     ·exact r72fourU r p det0
    ·exact r71fourM r p det0
  | ha =>
    cases flag
    ·cases plus72
     ·cases alt
      ·exact r71haX r p det0
      ·exact r71haXAlt r p det0
     ·exact r72haX r p det0
    ·exact r71haU r p det0
  | _ => exact le_refl (0:ℤ)

theorem grade71_total {F:Type} (c:Tag) (flag flat pure fine even alt plus72:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec nar:F→ℤ):
    (∑ x∈set,grade71 c flag flat pure fine even alt plus72 (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x) (nar x))=
    grade71 c flag flat pure fine even alt plus72 (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x) (∑ x∈set,nar x):=by
  cases c
  case' four => cases flag<;>cases alt
  case' ha =>
    cases flag
    case' false => cases plus72<;>cases alt
  case' qa => cases plus72<;>cases flat
  case' ns => cases plus72
  case' pb => cases plus72<;>cases alt
  case' nr => cases flat<;>cases pure<;>cases fine<;>cases plus72
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine<;>cases plus72<;>cases even<;>cases alt
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade71_raise (c:Tag) (flag flat pure fine even alt plus72:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec nar j V₀ W₀ F₀ E₀ X₀ S₀ N₀:ℤ)
    (r:0≤grade71 c flag flat pure fine even alt plus72 k l s a d o z i b yy P R H T v w fee Pay exc sec nar) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀) (ex:exc≤X₀) (se:sec≤S₀) (nn:nar≤N₀):
    0≤grade71 c flag flat pure fine even alt plus72 k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀ N₀:=by
  cases c
  case' four => cases flag<;>cases alt
  case' ha =>
    cases flag
    case' false => cases plus72<;>cases alt
  case' qa => cases plus72<;>cases flat
  case' ns => cases plus72
  case' pb => cases plus72<;>cases alt
  case' nr => cases flat<;>cases pure<;>cases fine<;>cases plus72
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine<;>cases plus72<;>cases even<;>cases alt
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
