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
private theorem nz69 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop69 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.secondG alphaG
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem uAk8 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionSecond69
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufi (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .ha => 0
 | .ea => 2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w
 | .eb => 5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v
 | .pa => if flag then 4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee else 11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v
 | .pb => 0
 | .qa => 0
 | .nr => 0
 | .nq => if flat then (if pure then (if fine then 0 else (if even then 15*k-5*l-17*s+7*a+14*d-1*o-7*z+55*i+12*P-4*R+2*T+4*w+1*Pay else 0)) else 0) else 0
 | _ => 0
theorem uArY {c:Tag} {flag active flat pure fine even:Bool} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)
    (common:c.zero=false→d+2*min g g₁<=P) (root:u2s c flat R T Pay /\ ((c=.nq\/c=.nr)->uwk flat pure fine R T Pay))
    (exc0:0<=exc) (exc1:e=1→i=0->H=0->0<a->1<=exc)
    (more:(g₁=0\/zd=0) /\ (if even then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec)):
    0 <= ufi c flag flat pure fine even k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
  have pole0:e=1→i=0→a=1->h=0→m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  cases c with
  | nq =>
    have site:=(root.2 (Or.inl rfl))
    cases flat
    .exact le_refl (0:ℤ)
    cases pure
    .exact le_refl (0:ℤ)
    cases fine
    .have e8:(R-T)%8=0:=site.1.2
     have loc:R-T-(R-T)%16<=Pay:=site.2 rfl rfl
     cases even
     .simp only[Bool.false_eq_true,ite_false] at more
      exact le_refl (0:ℤ)
     .simp only[ite_true] at more
      exact uDBg r p exc exc0 exc1 more.1 more.2.1 Pay e8 loc (common rfl) local66 pole0
    .exact le_refl (0:ℤ)
  | nr => exact le_refl (0:ℤ)
  | ea => exact r69ea r p
  | eb => exact r69eb r p
  | pa =>
    cases flag
    .exact uDBi r p det0
    .exact uDBj r p det0
  | pb => exact le_refl (0:ℤ)
  | ha => exact le_refl (0:ℤ)
  | qa => exact le_refl (0:ℤ)
  | _ => exact le_refl (0:ℤ)
theorem uCMg {F:Type} (c:Tag) (flag flat pure fine even:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈set,ufi c flag flat pure fine even (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufi c flag flat pure fine even (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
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
  all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem uCMf (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0<=ufi c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀) (ex:exc<=X₀) (se:sec<=S₀):
    0<=ufi c flag flat pure fine even k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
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
  all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
