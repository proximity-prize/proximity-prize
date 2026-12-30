import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionEa69
import ProximityPrize.SubmissionBinaryLower.CompanionPaFlat69
import ProximityPrize.SubmissionBinaryLower.CompanionQaRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEven69
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum69
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionSecond69
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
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
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private lemma nz69 (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma cop69 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let a:=C A.gamma⁻¹
 have unit:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*a,v-u*a*A.nu,?_⟩
 unfold NativeAlphaData.secondG alphaG
 calc
  _=u*(a*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private lemma uAk8 (x:L)(p q:K[X])(c:p≠0)(f:q≠0)(h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have b:=(Polynomial.map_ne_zero_iff (jK).injective).mpr c;have d:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f;have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos b).mp (by omega)
 have g:(q.map jK).eval x=0:=(rootMultiplicity_pos d).mp (by omega)
 obtain ⟨u,v,e⟩:=h;have a:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,g,mul_zero,add_zero] at a
 exact zero_ne_one a
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionSecond69
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufi (c:Tag)(g h j f e:Bool)(k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .ha=>0
 | .ea=>2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w
 | .eb=>5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v
 | .pa=>if g then 4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee else 11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v
 | .pb=>0
 | .qa=>0
 | .nr=>0
 | .nq=>if h then (if j then (if f then 0 else (if e then 15*k-5*l-17*s+7*a+14*d-1*o-7*z+55*i+12*P-4*R+2*T+4*w+1*Pay else 0)) else 0) else 0
 | _=>0
lemma uArY {c:Tag} {z active n aa x t:Bool} {Pay sec:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(p:Prior c k l s a d o i b yy P R H T v)(ac:ulN c z active (k+4*H) o l a g yy R T v w fee)(ab:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)(ae:c.zero=false→d+2*min g g₁<=P)(ai:u2s c n R T Pay /\ ((c=.nq\/c=.nr)->uwk n aa x R T Pay))(ag:0<=exc)(ah:e=1→i=0->H=0->0<a->1<=exc)(q:(g₁=0\/zd=0) /\ (if t then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec)):
    0 <= ufi c z n aa x t k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec:=by
  have af:e=1→i=0→a=1->h=0→m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (ab en iz an 0 (by clear*-hn;omega) (by omega))
  cases c with
  | nq =>
    have ad:=(ai.2 (Or.inl rfl))
    cases n
    .exact le_refl (0:ℤ)
    cases aa
    .exact le_refl (0:ℤ)
    cases x
    .have e8:(R-T)%8=0:=ad.1.2
     have loc:R-T-(R-T)%16<=Pay:=ad.2 rfl rfl
     cases t
     .simp only[Bool.false_eq_true,ite_false] at q
      exact le_refl (0:ℤ)
     .simp only[ite_true] at q
      exact uDBg r p exc ag ah q.1 q.2.1 Pay e8 loc (ae rfl) ab af
    .exact le_refl (0:ℤ)
  | nr=>exact le_refl (0:ℤ)
  | ea=>exact r69ea r p
  | eb=>exact r69eb r p
  | pa =>
    cases z
    .exact uDBi r p ac
    .exact uDBj r p ac
  | pb=>exact le_refl (0:ℤ)
  | ha=>exact le_refl (0:ℤ)
  | qa=>exact le_refl (0:ℤ)
  | _=>exact le_refl (0:ℤ)
lemma uCMg {F:Type}(c:Tag)(f g h m j:Bool)(e:Finset F)(k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈e,ufi c f g h m j (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufi c f g h m j (∑ x∈e,k x) (∑ x∈e,l x) (∑ x∈e,s x) (∑ x∈e,a x) (∑ x∈e,d x) (∑ x∈e,o x) (∑ x∈e,z x)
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
  all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma uCMf (c:Tag)(e f g m h:Bool)(k l s a d o z i b yy P R H T v w fee Pay exc sec j q t n E₀ x p:ℤ)(r:0<=ufi c e f g m h k l s a d o z i b yy P R H T v w fee Pay exc sec)(ij:i<=j)(vv:v<=q)(ww:w<=t)(ff:fee<=n)(y:Pay<=E₀)(ex:exc<=x)(se:sec<=p):
    0<=ufi c e f g m h k l s a d o z j b yy P R H T q t n E₀ x p:=by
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
  all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
