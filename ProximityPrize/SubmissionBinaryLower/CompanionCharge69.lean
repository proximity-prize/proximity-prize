import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionEa69
import ProximityPrize.SubmissionBinaryLower.CompanionPaFlat69
import ProximityPrize.SubmissionBinaryLower.CompanionQaRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEven69
import ProximityPrize.SubmissionBinaryLower.IntSum69
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionSecond69
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF
private lemma hDh(x:L)(p q:K[X])(d:p≠0)(j:q≠0)
  (h:IsCoprime p q):ord x (ext (ji p))=0\/ord x (ext (ji q))=0:=by
 rw[LD,LD]
 by_contra! b
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr j
 have f:(p.map jK).eval x=0:=(rootMultiplicity_pos c).mp (by omega)
 have k:(q.map jK).eval x=0:=(rootMultiplicity_pos g).mp (by omega)
 obtain⟨u,v,e⟩:=h
 have a:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,f,k,mul_zero,add_zero] at a
 exact zero_ne_one a
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionSecond69
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO exc:ℤ}
def ufi(c:Tag)(g h j f e:Bool)(k l s a d o z i b yy P R H T v w kO Pay exc sec:ℤ):ℤ:=match c with
 | .ha=>0
 | .ea=>2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w
 | .eb=>5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v
 | .pa=>if g then 4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*kO else 11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v
 | .pb=>0
 | .qa=>0
 | .nr=>0
 | .nq=>if h then (if j then (if f then 0 else (if e then 15*k-5*l-17*s+7*a+14*d-1*o-7*z+55*i+12*P-4*R+2*T+4*w+1*Pay else 0)) else 0) else 0
 | _=>0
lemma hGV{c:Tag}{z active q A x u:Bool}{Pay sec:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:aaj c k l s a d o i b yy P R H T v)
    (C:ulN c z active (k+4*H) o l a g yy R T v w kO)
    (n:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
    (B:c.zero=false->d+2*min g g₁<=P)(O:u2s c q R T Pay/\((c=.nq\/c=.nr)->uwk q A x R T Pay))
    (M:0<=exc)(N:e=1->i=0->H=0->0<a->1<=exc)
    (t:(g₁=0\/zd=0)/\(if u then (g₁-zd)%2=0/\g₁%2=0 else g₁-(g₁-zd)%2<=sec/\g₁-g₁%2<=sec)):
    0<=ufi c z q A x u k l s a d o (a%2) i b yy P R H T v w kO Pay exc sec:=by
  have J:e=1->i=0->a=1->h=0->m<=1:=by
   intro W iz U hn
   by_contra! F
   exact(not_le.mpr F) (n W iz U 0 (by clear*-hn;omega) (by omega))
  cases c with
  | nq=>
    have D:=(O.2 (Or.inl rfl))
    cases q
    ·exact le_refl (0:ℤ)
    cases A
    ·exact le_refl (0:ℤ)
    cases x
    ·have V:(R-T)%8=0:=D.1.2
     have S:R-T-(R-T)%16<=Pay:=D.2 rfl rfl
     cases u
     ·simp only[Bool.false_eq_true,ite_false] at t
      exact le_refl (0:ℤ)
     ·simp only[ite_true] at t
      exact mhN r p exc M N t.1 t.2.1 Pay V S (B rfl) n J
    ·exact le_refl (0:ℤ)
  | nr=>exact le_refl (0:ℤ)
  | ea=>exact jTG r p
  | eb=>exact jTH r p
  | pa=>
    cases z
    ·exact mhP r p C
    ·exact mhQ r p C
  | pb=>exact le_refl (0:ℤ)
  | ha=>exact le_refl (0:ℤ)
  | qa=>exact le_refl (0:ℤ)
  | _=>exact le_refl (0:ℤ)
lemma lWn{F:Type}(c:Tag)(e f g j h:Bool)(set:Finset F)(k l s a d o z i b yy P R H T v w kO Pay exc sec:F->ℤ):
  (∑ x∈set,ufi c e f g j h (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (kO x) (Pay x) (exc x) (sec x))=
  ufi c e f g j h (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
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
 all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma lWm(c:Tag)(e f g m h:Bool)(k l s a d o z i b yy P R H T v w kO Pay exc sec j q t n E₀ u p:ℤ)
  (r:0<=ufi c e f g m h k l s a d o z i b yy P R H T v w kO Pay exc sec)(B:i<=j)(D:v<=q)(J:w<=t)(A:kO<=n)(x:Pay<=E₀)(y:exc<=u)(C:sec<=p):
  0<=ufi c e f g m h k l s a d o z j b yy P R H T q t n E₀ u p:=by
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
 all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
