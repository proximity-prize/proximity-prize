import ProximityPrize.SubmissionBinaryLower.CpBoost62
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
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO exc:ℤ}
def ufL(c:Tag)(j e f h g:Bool)(k l s a d o z i b yy P R H T v w kO Pay exc sec:ℤ):ℤ:=match c with
 | .four=>0
 | .aaD=>17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H
 | .ha=>0
 | .pb=>14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v
 | .qb=>0
 | .ns=>0
 | .lg=>0
 | .nr=>if e then (if f then 38*k-6*l-44*s+10*a+22*d-4*o-10*z+131*i-15*b+8*yy+6*P-1*R+4*v else 9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay) else 3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v
 | .nq=>if e then (if f then (if h then 21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w else (if g then 16*k-5*l-18*s+5*a+6*d+1*o-5*z+55*i+8*P-6*R+11*H+6*w else 0)) else 0) else 0
 | _=>0
lemma hGW{c:Tag}{I active u x A z:Bool}{Pay sec:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:aaj c k l s a d o i b yy P R H T v)
    (J:ulN c I active (k+4*H) o l a g yy R T v w kO)
    (n:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
    (q:c.zero=false->d+2*min g g₁<=P)(D:u2s c u R T Pay/\((c=.nq\/c=.nr)->uwk u x A R T Pay))
    (E:0<=exc)(G:e=1->i=0->H=0->0<a->1<=exc)
    (B:(g₁=0\/zd=0)/\(if z then (g₁-zd)%2=0/\g₁%2=0 else g₁-(g₁-zd)%2<=sec/\g₁-g₁%2<=sec)):
    0<=ufL c I u x A z k l s a d o (a%2) i b yy P R H T v w kO Pay exc sec:=by
  have C:e=1->i=0->a=1->h=0->m<=1:=by
   intro N U L S
   by_contra! O
   exact(not_le.mpr O) (n N U L 0 (by clear*-S;omega) (by omega))
  cases c with
  | lg=>exact le_refl (0:ℤ)
  | nq=>
    have t:=(D.2 (Or.inl rfl))
    cases u
    ·exact le_refl (0:ℤ)
    cases x
    ·exact le_refl (0:ℤ)
    cases A
    ·have M:(R-T)%8=0:=t.1.2
     have K:R-T-(R-T)%16<=Pay:=t.2 rfl rfl
     cases z
     ·exact le_refl (0:ℤ)
     ·simp only[ite_true] at B
      exact mhR r p exc E G B.1 B.2.1 Pay M K (q rfl) n C
    ·exact hPr r p exc E G (t.2 rfl rfl) (q rfl) n C
  | nr=>
    have t:=(D.2 (Or.inr rfl)).1
    cases u
    ·exact u2m r p Pay (D.1 rfl) (q rfl) n
    simp only[u0s,ite_true] at t
    cases x
    ·exact hPs r p Pay t.1 t.2 (q rfl) n
    ·exact u5I r p t.2 (q rfl) n
  | ns=>exact le_refl (0:ℤ)
  | pb=>exact jTI r p
  | qb=>exact le_refl (0:ℤ)
  | aaD=>exact fu8 r p J
  | four=>exact le_refl (0:ℤ)
  | ha=>exact le_refl (0:ℤ)
  | _=>exact le_refl (0:ℤ)
lemma lWp{F:Type}(c:Tag)(e f g j h:Bool)(set:Finset F)(k l s a d o z i b yy P R H T v w kO Pay exc sec:F->ℤ):
  (∑ x∈set,ufL c e f g j h (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (kO x) (Pay x) (exc x) (sec x))=
  ufL c e f g j h (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,kO x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
 cases c
 case' four=>cases e
 case' ha=>cases e
 case' pa=>cases e
 case' qa=>cases f
 case' nr=>
  cases f
  case' true=>cases g
 case' nq=>
  cases f
  case' true=>
    cases g
    case' true=>
     cases j
     case' false=>cases h
 all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma lWo(c:Tag)(e f g m h:Bool)(k l s a d o z i b yy P R H T v w kO Pay exc sec j q t n E₀ u p:ℤ)
  (r:0<=ufL c e f g m h k l s a d o z i b yy P R H T v w kO Pay exc sec)(B:i<=j)(D:v<=q)(E:w<=t)(A:kO<=n)(x:Pay<=E₀)(y:exc<=u)(C:sec<=p):
  0<=ufL c e f g m h k l s a d o z j b yy P R H T q t n E₀ u p:=by
 cases c
 case' four=>cases e
 case' ha=>cases e
 case' pa=>cases e
 case' qa=>cases f
 case' nr=>
  cases f
  case' true=>cases g
 case' nq=>
  cases f
  case' true=>
   cases g
   case' true=>
    cases m
    case' false=>cases h
 all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
