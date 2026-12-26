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
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def grade71 (c:Tag) (flag flat pure fine even alt:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four => if flag then 9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee else 13*k-2*l+3*s+8*a-20*d+9*o+14*z+26*i-15*b+5*yy+4*R+3*H+1*T+8*v+2*fee
 | .ha => if flag then 9*k-6*l-2*s+7*a+25*d-14*o-2*z+36*i-9*b+27*yy+16*H+3*v+4*fee else (if alt then 9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w else 59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v)
 | .pb => 7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v
 | .qa => 8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w
 | .qb => 3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v
 | .ns => 23*k-18*l-9*s-3*a+31*d-4*o+3*z+127*i-37*b+23*P+1*R+1*H
 | .nr => if flat then (if pure then (if fine then 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v else 17*k-4*l-13*s+4*a+8*d+1*o-4*z+80*i-25*b+6*yy+4*P-2*R+32*H+6*T+3*v+3*Pay) else 3*k-5*s+3*a+2*d+2*o-3*z+12*i-2*b+6*yy+3*P-1*R+2*H+2*T+3*v+1*Pay) else 0
 | .nq => if flat then (if pure then (if fine then 67*k-24*l-72*s+25*a+6*d+13*o-25*z+231*i-38*b+32*P-32*R+154*H+34*w else 13*k-5*l-10*s+1*a+8*d-1*o-1*z+48*i-7*b+5*P-2*R+28*H+1*T+4*w) else 0) else 0
 | _ => 0

theorem charge71 {c:Tag} {flag active flat pure fine even alt:Bool} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:rootSite67 c flat R T Pay ∧ ((c=.nq∨c=.nr)→deepSite69 flat pure fine R T Pay))
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
    (more:(g₁=0∨zd=0) ∧ (if even then (g₁-zd)%2=0 ∧ g₁%2=0 else g₁-(g₁-zd)%2≤sec ∧ g₁-g₁%2≤sec)):
    0 ≤ grade71 c flag flat pure fine even alt k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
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
    ·exact r71NqCross r p exc exc0 exc1 (common rfl) pole0
    ·exact r71NqEighthFlat r p exc exc0 exc1 (site.2 rfl rfl) (common rfl) local66 pole0
  | nr =>
    have site:=root.2 (Or.inr rfl)
    cases flat
    ·exact le_refl (0:ℤ)
    cases pure
    ·exact r71NrFourthRoot r p Pay site.1.1 site.1.2 (common rfl) local66
    cases fine
    ·exact r71NrEighthRoot r p Pay site.1.2 (site.2 rfl rfl) (common rfl) local66
    ·exact r71NrEighthFlat r p (site.2 rfl rfl) (common rfl) local66
  | ns => exact r71ns r p (common rfl)
  | pb => exact r71pb r p
  | qa => exact r71qa r p
  | qb => exact r71qb r p
  | four =>
    cases flag
    ·exact r71fourU r p det0
    ·exact r71fourM r p det0
  | ha =>
    cases flag
    ·cases alt
     ·exact r71haX r p det0
     ·exact r71haXAlt r p det0
    ·exact r71haU r p det0
  | _ => exact le_refl (0:ℤ)

theorem grade71_total {F:Type} (c:Tag) (flag flat pure fine even alt:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F→ℤ):
    (∑ x∈set,grade71 c flag flat pure fine even alt (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    grade71 c flag flat pure fine even alt (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
  cases c
  case' four => cases flag
  case' ha =>
    cases flag
    case' false => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true => cases fine
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true => cases fine
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade71_raise (c:Tag) (flag flat pure fine even alt:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0≤grade71 c flag flat pure fine even alt k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀) (ex:exc≤X₀) (se:sec≤S₀):
    0≤grade71 c flag flat pure fine even alt k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
  cases c
  case' four => cases flag
  case' ha =>
    cases flag
    case' false => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true => cases fine
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true => cases fine
  all_goals simp only[grade71,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
