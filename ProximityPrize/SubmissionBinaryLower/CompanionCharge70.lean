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
def ufL (c:Tag)(j e f h g:Bool)(k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four=>0
 | .eight=>17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H
 | .ha=>0
 | .pb=>14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v
 | .qb=>0
 | .ns=>0
 | .lg=>0
 | .nr=>if e then (if f then 38*k-6*l-44*s+10*a+22*d-4*o-10*z+131*i-15*b+8*yy+6*P-1*R+4*v else 9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay) else 3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v
 | .nq=>if e then (if f then (if h then 21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w else (if g then 16*k-5*l-18*s+5*a+6*d+1*o-5*z+55*i+8*P-6*R+11*H+6*w else 0)) else 0) else 0
 | _=>0
lemma uArZ {c:Tag} {ah active x z ab aa:Bool} {Pay sec:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(p:Prior c k l s a d o i b yy P R H T v)(ai:ulN c ah active (k+4*H) o l a g yy R T v w fee)(q:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)(t:c.zero=false→d+2*min g g₁<=P)(ad:u2s c x R T Pay /\ ((c=.nq\/c=.nr)->uwk x z ab R T Pay))(af:0<=exc)(ag:e=1→i=0->H=0->0<a->1<=exc)(ac:(g₁=0\/zd=0) /\ (if aa then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec)):
    0 <= ufL c ah x z ab aa k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec:=by
  have ae:e=1→i=0→a=1->h=0→m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (q en iz an 0 (by clear*-hn;omega) (by omega))
  cases c with
  | lg=>exact le_refl (0:ℤ)
  | nq =>
    have n:=(ad.2 (Or.inl rfl))
    cases x
    .exact le_refl (0:ℤ)
    cases z
    .exact le_refl (0:ℤ)
    cases ab
    .have e8:(R-T)%8=0:=n.1.2
     have loc:R-T-(R-T)%16<=Pay:=n.2 rfl rfl
     cases aa
     .exact le_refl (0:ℤ)
     .simp only[ite_true] at ac
      exact uDBk r p exc af ag ac.1 ac.2.1 Pay e8 loc (t rfl) q ae
    .exact uBCn r p exc af ag (n.2 rfl rfl) (t rfl) q ae
  | nr =>
    have n:=(ad.2 (Or.inr rfl)).1
    cases x
    .exact u2m r p Pay (ad.1 rfl) (t rfl) q
    simp only[u0s,ite_true] at n
    cases z
    .exact uBCo r p Pay n.1 n.2 (t rfl) q
    .exact u5I r p n.2 (t rfl) q
  | ns=>exact le_refl (0:ℤ)
  | pb=>exact r70pb r p
  | qb=>exact le_refl (0:ℤ)
  | eight=>exact uAks r p ai
  | four=>exact le_refl (0:ℤ)
  | ha=>exact le_refl (0:ℤ)
  | _=>exact le_refl (0:ℤ)
lemma uCMi {F:Type}(c:Tag)(f g h m j:Bool)(e:Finset F)(k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈e,ufL c f g h m j (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufL c f g h m j (∑ x∈e,k x) (∑ x∈e,l x) (∑ x∈e,s x) (∑ x∈e,a x) (∑ x∈e,d x) (∑ x∈e,o x) (∑ x∈e,z x)
     (∑ x∈e,i x) (∑ x∈e,b x) (∑ x∈e,yy x) (∑ x∈e,P x) (∑ x∈e,R x) (∑ x∈e,H x) (∑ x∈e,T x)
     (∑ x∈e,v x) (∑ x∈e,w x) (∑ x∈e,fee x) (∑ x∈e,Pay x) (∑ x∈e,exc x) (∑ x∈e,sec x):=by
  cases c
  case' four=>cases f
  case' ha=>cases f
  case' pa=>cases f
  case' qa=>cases g
  case' nr =>
    cases g
    case' true=>cases h
  case' nq =>
    cases g
    case' true =>
      cases h
      case' true =>
        cases m
        case' false=>cases j
  all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma uCMh (c:Tag)(e f g m h:Bool)(k l s a d o z i b yy P R H T v w fee Pay exc sec j q t n E₀ x p:ℤ)(r:0<=ufL c e f g m h k l s a d o z i b yy P R H T v w fee Pay exc sec)(ij:i<=j)(vv:v<=q)(ww:w<=t)(ff:fee<=n)(y:Pay<=E₀)(ex:exc<=x)(se:sec<=p):
    0<=ufL c e f g m h k l s a d o z j b yy P R H T q t n E₀ x p:=by
  cases c
  case' four=>cases e
  case' ha=>cases e
  case' pa=>cases e
  case' qa=>cases f
  case' nr =>
    cases f
    case' true=>cases g
  case' nq =>
    cases f
    case' true =>
      cases g
      case' true =>
        cases m
        case' false=>cases h
  all_goals simp only[ufL,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
