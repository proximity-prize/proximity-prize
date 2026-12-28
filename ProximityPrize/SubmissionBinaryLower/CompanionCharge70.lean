import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot70
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEven70
import ProximityPrize.SubmissionBinaryLower.CompanionCharge69
import ProximityPrize.SubmissionBinaryLower.CompanionEight70
import ProximityPrize.SubmissionBinaryLower.CompanionPb70
import ProximityPrize.SubmissionBinaryLower.CompanionNs70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufL (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four => 0
 | .eight => 17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H
 | .ha => 0
 | .pb => 14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v
 | .qb => 0
 | .ns => 0
 | .lg => 0
 | .nr => if flat then (if pure then 38*k-6*l-44*s+10*a+22*d-4*o-10*z+131*i-15*b+8*yy+6*P-1*R+4*v else 9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay) else 3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v
 | .nq => if flat then (if pure then (if fine then 21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w else (if even then 16*k-5*l-18*s+5*a+6*d+1*o-5*z+55*i+8*P-6*R+11*H+6*w else 0)) else 0) else 0
 | _ => 0
theorem uArZ {c:Tag} {flag active flat pure fine even:Bool} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1)
    (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay /\ ((c=.nq\/c=.nr)->uwk flat pure fine R T Pay))
    (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
    (more:(g₁=0\/zd=0) /\ (if even then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec)):
    0 <= ufL c flag flat pure fine even k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
  have pole0:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  cases c with
  | lg => exact le_refl (0:ℤ)
  | nq =>
    have site:=(root.2 (Or.inl rfl))
    cases flat
    ·exact le_refl (0:ℤ)
    cases pure
    ·exact le_refl (0:ℤ)
    cases fine
    ·have e8:(R-T)%8=0:=site.1.2
     have loc:R-T-(R-T)%16<=Pay:=site.2 rfl rfl
     cases even
     ·exact le_refl (0:ℤ)
     ·simp only[ite_true] at more
      exact uDBk r p exc exc0 exc1 more.1 more.2.1 Pay e8 loc (common rfl) local66 pole0
    ·exact uBCn r p exc exc0 exc1 (site.2 rfl rfl) (common rfl) local66 pole0
  | nr =>
    have site:=(root.2 (Or.inr rfl)).1
    cases flat
    ·exact u2m r p Pay (root.1 rfl) (common rfl) local66
    simp only[u0s,ite_true] at site
    cases pure
    ·exact uBCo r p Pay site.1 site.2 (common rfl) local66
    ·exact u5I r p site.2 (common rfl) local66
  | ns => exact le_refl (0:ℤ)
  | pb => exact r70pb r p
  | qb => exact le_refl (0:ℤ)
  | eight => exact uAks r p det0
  | four => exact le_refl (0:ℤ)
  | ha => exact le_refl (0:ℤ)
  | _ => exact le_refl (0:ℤ)
theorem uCMi {F:Type} (c:Tag) (flag flat pure fine even:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈set,ufL c flag flat pure fine even (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufL c flag flat pure fine even (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
  cases c
  case' four => cases flag
  case' ha => cases flag
  case' pa => cases flag
  case' qa => cases flat
  case' nr =>
    cases flat
    case' true => cases pure
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' false => cases even
  all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem uCMh (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0<=ufL c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀) (ex:exc<=X₀) (se:sec<=S₀):
    0<=ufL c flag flat pure fine even k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
  cases c
  case' four => cases flag
  case' ha => cases flag
  case' pa => cases flag
  case' qa => cases flat
  case' nr =>
    cases flat
    case' true => cases pure
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' false => cases even
  all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
