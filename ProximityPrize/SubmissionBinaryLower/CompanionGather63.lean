import ProximityPrize.SubmissionBinaryLower.CompanionQaContact72
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.CompanionCharge71
import ProximityPrize.SubmissionBinaryLower.CompanionCharge69
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionFourM68
import ProximityPrize.SubmissionBinaryLower.CompanionEight68
import ProximityPrize.SubmissionBinaryLower.CompanionHaX68
import ProximityPrize.SubmissionBinaryLower.CompanionHb68
import ProximityPrize.SubmissionBinaryLower.CompanionEb68
import ProximityPrize.SubmissionBinaryLower.CompanionQaFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionLg68
import ProximityPrize.SubmissionBinaryLower.CompanionNqRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionPbPlus67
import ProximityPrize.SubmissionBinaryLower.CompanionHaXPlus67
import ProximityPrize.SubmissionBinaryLower.CompanionEa64
import ProximityPrize.SubmissionBinaryLower.CompanionPb66
import ProximityPrize.SubmissionBinaryLower.CompanionNr66
import ProximityPrize.SubmissionBinaryLower.CompanionNq66
import ProximityPrize.SubmissionBinaryLower.CompanionQa65
import ProximityPrize.SubmissionBinaryLower.CompanionEb64
import ProximityPrize.SubmissionBinaryLower.CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.CompanionFourM65
import ProximityPrize.SubmissionBinaryLower.CompanionFourU65
import ProximityPrize.SubmissionBinaryLower.CompanionEight67
import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.CompanionFourM64
import ProximityPrize.SubmissionBinaryLower.CompanionHb64
import ProximityPrize.SubmissionBinaryLower.CompanionFourM63
import ProximityPrize.SubmissionBinaryLower.CompanionFourU63
import ProximityPrize.SubmissionBinaryLower.CompanionHb63
import ProximityPrize.SubmissionBinaryLower.CompanionQb63
import ProximityPrize.SubmissionBinaryLower.CompanionTilt63

set_option linter.all false

section UnitCompanionCharge68
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def grade68 (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w fee Pay:ℤ):ℤ:=match c with
 | .four => if flag then 10*k-7*s+7*a+4*d-2*o-15*z+46*i-27*b+7*R+34*H+2*v else 0
 | .eight => 8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H
 | .ha => if flag then 0 else 18*k-3*l-22*s+8*a+16*d-1*o-4*z+66*i-7*b+22*yy-2*R+11*H+1*T+11*v+4*w
 | .hb => 2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v
 | .eb => 2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v
 | .pb => 11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v
 | .qa => if flat then 6*k-2*l-4*s-1*a+1*d+3*o-1*z+30*i-17*b+6*yy-3*R+13*H+1*T+3*v+5*w else 0
 | .qb => 5*k-1*l-8*s-1*a+1*d+8*o-4*z+34*i-16*b+12*yy-4*R+7*H+6*v
 | .lg => 3*k-2*l-1*s+3*a-1*d+1*o-4*z+15*i-3*b+5*yy+2*v
 | .nq => if flat then (if pure then 38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w else 7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*Pay) else 4*k-1*l+2*a+2*o-2*z+22*i-6*b+4*P-1*R+8*H+6*T+1*w+3*Pay
 | .nr => if flat then 21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v else 2*k-1*s+1*a+1*o-1*z+8*i-2*b+2*yy-1*R+5*H+2*T+1*v+1*Pay
 | _ => 0

theorem charge68 {c:Tag} {flag active flat pure:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:rootSite67 c flat R T Pay ∧ (c=.nq→nqSite68 flat pure R T Pay))
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade68 c flag flat pure k l s a d o (a%2) i b yy P R H T v w fee Pay := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))

  cases c with
  | nq =>
    have site68:=root.2 rfl
    cases flat
    ·exact r68NqRoot r p exc exc0 exc1 Pay site68 (common rfl) pole0
    simp only [nqSite68,ite_true] at site68
    cases pure
    ·exact r68NqFourthRoot r p exc exc0 exc1 Pay site68.1 site68.2 (common rfl) local66 pole0
    ·exact r68NqFourthFlat r p exc exc0 exc1 site68.2 (common rfl) local66 pole0
  | eb => exact r68eb r p
  | pb => exact r68pb r p
  | lg => exact r68lg r p
  | hb => exact r68hb r p
  | qb => exact r68qb r p
  | eight => exact r68eight r p det0
  | four =>
    cases flag
    ·exact le_refl (0:ℤ)
    ·exact r68fourM r p det0
  | ha =>
    cases flag
    ·exact r68haX r p det0
    ·exact le_refl (0:ℤ)
  | qa =>
    cases flat
    ·exact le_refl (0:ℤ)
    ·exact r68QaFlat r p (root.1 rfl)
  | nr =>
    cases flat
    ·exact r68NrRoot r p Pay (root.1 rfl) (common rfl) local66
    ·exact r68NrFlat r p (root.1 rfl) (common rfl) local66
  | _ => exact le_refl (0:ℤ)

theorem grade68_total {F:Type} (c:Tag) (flag flat pure:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay:F→ℤ):
    (∑ x∈set,grade68 c flag flat pure (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x))=
    grade68 c flag flat pure (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x):=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[grade68,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade68_raise (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w fee Pay j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade68 c flag flat pure k l s a d o z i b yy P R H T v w fee Pay) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀):
    0≤grade68 c flag flat pure k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[grade68,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionCharge68

section UnitCompanionGather63
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxHeartbeats 1200000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}

theorem r67beight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
    0≤k+2*d+3*i+T:=by
 have tp:=r.tp
 by_cases pos:0≤d
 ·omega
 have vals:d= -1 ∧ o= -1 ∧ i=1 ∧ e=1 ∧ a=0 ∧ y=1:=by
  have se:=r.data.site
  have an:=r.data.leading
  have hn:=r.data.middle
  have eq:=r.data.factor
  have so:=r.data.source
  have ss:=r.data.second_source
  have fo:=r.data.second_factor
  omega
 have gp:0<g:=by
  have gy:=(r.node vals.2.2.2.1).1
  split at gy <;>omega
 have yr:yy=0:=r.red.resolve_left (ne_of_gt gp)
 obtain ⟨xr,_,_,zr,eq,_,_,ez,_,_,pick⟩:=r.raw.atPlace
 have pt:=pick.old rfl
 simp only [Tag.route,Route.point] at pt
 obtain ⟨_,_,_,z₀,_,_,_,ez₀,info⟩:=det0
 simp only [detail64] at info
 have cong:z₀%4=0:=info.2.1
 have k4:k%4=0:=by omega
 have t4:T%4=3:=by omega
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
def grade63 (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee:ℤ):ℤ:=match c with
 | .ea => 2*k-l-d+o+6*i-R+2*H+v+2*w
 | .eight => 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H
 | .four => if flag then 3*k-l+9*i-R+v+4*fee else 2*k-s+a+d+6*i+v
 | .ha => if flag then 2*k-2*l+a-z+10*i-b+4*fee else k-l+a+2*d-o-z+4*i+4*yy+2*v
 | .hb => 2*k-l-s+a-3*z+9*i+2*yy+H+v
 | .nq => 5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w
 | .pb => k+a-d+2*o-z+4*i-2*T+2*v
 | .qa => k-d+o+2*z+3*i-2*b+T
 | .qb => 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v
 | .tilt => 3*k-2*l+4*a+12*d-6*o-6*z+12*i
 | _ => 0

theorem charge63 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee):
    0 ≤ grade63 c flag k l s a d o (a%2) i b yy P R H T v w fee := by
  cases c with
  | ea => exact r63ea r p
  | eight => exact r63eight r p
  | four =>
    cases flag
    ·exact r63fourU r p det0
    ·exact r63fourM r p det0
  | ha =>
    cases flag
    ·exact r63haX r p det0
    ·exact r63haU r p det0
  | hb => exact r63hb r p
  | nq => exact r63nq r p
  | pb => exact r63pb r p
  | qa => exact r63qa r p
  | qb => exact r63qb r p
  | tilt => exact r63tilt r p
  | _ => exact le_refl (0:ℤ)

variable {exc:ℤ}
theorem r64ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0≤k-2*d+o+a%2+2*i+T:=by
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,_,_,_,pick⟩:=r.raw.atPlace
 have ht:=r.tp
 have site:=r.data.site
 have fac:=r.data.second_factor
 have src:=r.data.second_source
 have ke:=r.ke
 have even:u₀%2=0:=(show Half (g-yy) (R-T) x₀ y₀ u₀ z₀ from pick.new).e
 omega
def grade64 (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => if active then
     (if flag then 2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*fee
      else 2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*w)
    else 7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H
 | .pb => k+a+3*i-2*T+2*v+2*o-4*d
 | .ea => 2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w
 | .eb => 1*k+1*a+1*d+1*z+1*i+1*v
 | .hb => 2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v
 | .nr => 17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v
 | .nq => 8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc
 | .qa => 2*k+1*a+3*z+6*i-4*b+2*T
 | .ns => k-2*d+o+z+2*i+T
 | .ha => if flag then 0 else 2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v
 | .four => if flag then 2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R else 3*k+2*a-4*z+12*i+2*v
 | _ => 0
theorem charge64 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade64 c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | eight =>
    cases active
    ·exact r64eightF r p det0
    cases flag
    ·exact r64eightB r p det0
    ·exact r64eightQ r p det0
  | pb => exact r64pb r p
  | ea => exact r64ea r p
  | eb => exact r64eb r p
  | hb => exact r64hb r p
  | nr => exact r64nr r p
  | nq => exact r64nq r p exc exc0 exc1
  | qa => exact r64qa r p
  | ns => exact r64ns r
  | ha =>
    cases flag
    ·exact r64haX r p det0
    ·exact le_refl (0:ℤ)
  | four =>
    cases flag
    ·exact r64fourU r p det0
    ·exact r64fourM r p det0
  | _ => exact le_refl (0:ℤ)

def grade65 (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .hb => 2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v
 | .qb => 1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v
 | .tilt => 2*k-2*l+1*a-1*z+10*i-2*b+2*w
 | .ea => 2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w
 | .eb => 1*k-1*s+1*d+2*z+1*i
 | .qa => 2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v
 | .nr => 74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v
 | .ns => 2*k-1*l-2*s+1*o+8*i+2*P
 | .ha => if flag then 0 else 3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v
 | .nq => 7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w
 | .four => if flag then 4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v else 1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H
 | .eight => 4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H
 | _ => 0
theorem charge65 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade65 c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | hb => exact r65hb r p
  | qb => exact r65qb r p
  | tilt => exact r65tilt r p
  | ea => exact r65ea r p
  | eb => exact r65eb r p
  | qa => exact r65qa r p
  | nr => exact r65nr r p
  | ns => exact r65ns r p
  | ha =>
    cases flag
    ·exact r65haX r p det0
    ·exact le_refl (0:ℤ)
  | nq => exact r65nq r p exc exc0 exc1
  | four =>
    cases flag
    ·exact r65fourU r p det0
    ·exact r65fourM r p det0
  | eight => exact r65eight r p det0
  | _ => exact le_refl (0:ℤ)

def grade66 (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .four => if flag then 1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H else 3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v
 | .ha => if flag then 0 else 1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v
 | .ea => 3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v
 | .eb => 1*k+1*d+2*z+3*i-2*b+1*v
 | .pb => 3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v
 | .nr => 161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v
 | .nq => 16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*exc
 | .eight => 7*k-2*l-5*s+2*a+3*d-2*o-2*z+24*i-8*b+1*R+2*H
 | _ => 0

theorem charge66 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade66 c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  have pole4:e=1→i=0→a=1→h=4→m≤2:=by
   intro en iz an hn
   by_contra! hm
   have le:=local66 en iz an 1 (by clear * - hn;omega) (by omega)
   clear * - le hm;omega
  cases c with
  | four =>
    cases flag
    ·exact r66fourU r p det0
    ·exact r66fourM r p det0
  | ha =>
    cases flag
    ·exact r66haX r p det0
    ·exact le_refl (0:ℤ)
  | ea => exact r66ea r p
  | eb => exact r66eb r p
  | pb => exact r66pb r p
  | nr => exact r66nr r p pole4
  | nq => exact r66nq r p pole0 exc exc0 exc1
  | eight => exact r66eight r p
  | _ => exact le_refl (0:ℤ)

def grade66b (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => 7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H
 | .ha => if flag then 0 else 3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v
 | .pb => 1*k+2*o+4*i-2*T+2*v
 | _ => 0

theorem charge66b {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade66b c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | ha =>
    cases flag
    ·exact r66bhaX r p det0
    ·exact le_refl (0:ℤ)
  | pb => exact r66bpb r p
  | eight => exact r66beight r p
  | _ => exact le_refl (0:ℤ)

def grade67b (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => 1*k+2*d+3*i+1*T
 | .ha => if flag then 0 else 3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w
 | .pb => 10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v
 | _ => 0

theorem charge67b {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade67b c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | ha =>
    cases flag
    ·exact r67bhaX r p det0
    ·exact le_refl (0:ℤ)
  | pb => exact r67bpb r p
  | eight => simpa only [grade67b,one_mul] using r67beight r det0
  | _ => exact le_refl (0:ℤ)

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade63_total {F:Type} (c:Tag) (flag:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee:F→ℤ):
    (∑ x∈set,grade63 c flag (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x))=
    grade63 c flag (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x):=by
  cases c<;>cases flag<;>simp only[grade63,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade63_raise (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee j V₀ W₀ F₀:ℤ)
    (r:0≤grade63 c flag k l s a d o z i b yy P R H T v w fee) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀):
    0≤grade63 c flag k l s a d o z j b yy P R H T V₀ W₀ F₀:=by
  cases c<;>cases flag<;>simp only[grade63,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem grade64_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade64 c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade64 c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade64,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade64_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade64 c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade64 c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade64,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem grade65_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade65 c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade65 c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade65,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade65_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade65 c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade65 c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade65,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem grade66_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade66 c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade66 c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade66,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade66_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade66 c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade66 c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade66,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem grade66b_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade66b c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade66b c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade66b,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade66b_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade66b c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade66b c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade66b,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem grade67b_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade67b c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade67b c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade67b,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade67b_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade67b c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade67b c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade67b,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz63 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support63 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension63 (u:E) (un:u≠0) (s:Finset L) (h:support63 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

private noncomputable def excSites64 (D:KerD45Data):Finset L:=
 (nativeExceptionalTwoSites D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
private noncomputable def fee64 (D:KerD45Data) (x:L):ℤ:=
 if x∈excSites64 D then 1 else 0
private theorem feeSum64 (D:KerD45Data) (S:Finset L):
  (∑ x∈S,fee64 D x)≤(B6407H16Total.nativeExceptional D:ℤ):=by
 unfold fee64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈excSites64 D)⊆excSites64 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(excSites64 D).card=B6407H16Total.nativeExceptional D:=by
  rw[excSites64,Finset.card_map,nativeExceptionalTwoSites_fibre]
  rfl
 rw[eq] at le
 exact_mod_cast le
private theorem exceptional64 {D:KerD45Data} {x:L} (cap:∀ i,D.k i≤3)
  (n:ord x (ext (planeMap Ndom))=1)
  (lo:squarePolarAllowance D x=0) (hi:alphaThreeCredit D x=0)
  (a:0<ord x (ext (planeMap (D.gj 2)))):1≤fee64 D x:=by
 have node:∃ j:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  rw[square_polar_order_locator_exterior x h] at n
  exact zero_ne_one n
 obtain ⟨j,jx⟩:=node
 rw[terminal_allowance_at jx] at lo
 rw[alphaThreeCredit_at D j x jx] at hi
 have two:D.k j=2:=by
  have ca:=cap j
  split_ifs at lo hi <;> omega
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
  rw[jx,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
  exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
 have mem:x∈excSites64 D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,jx.symm⟩
 simp only[fee64,if_pos mem,le_refl]
open B6401KerDOrders in
private theorem oddNarrow72 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (B6407ExteriorNative.gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (B6407ExteriorNative.gj_derivative D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem narrow_zero72 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private noncomputable def narrowGrid72 (D:KerD45Data):Finset L:=
 (AlphaTerminalLog6430.narrowSites65 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
private noncomputable def narrowFee72 (D:KerD45Data) (x:L):ℤ:=
 if x∈narrowGrid72 D then 1 else 0
private theorem narrowSum72 (D:KerD45Data) (S:Finset L):
  (∑ x∈S,narrowFee72 D x)≤((AlphaTerminalLog6430.narrowSites65 D).card:ℤ):=by
 unfold narrowFee72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈narrowGrid72 D)⊆narrowGrid72 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 rw[narrowGrid72,Finset.card_map] at le
 exact_mod_cast le
private theorem narrowAt72 {D:KerD45Data} {x:L} (cap:∀ i,D.k i≤3) (bn:D.gj 1≠0)
  (n:ord x (ext (planeMap Ndom))=1)
  (lo:squarePolarAllowance D x=0) (hi:alphaThreeCredit D x=0)
  (a:0<ord x (ext (planeMap (D.gj 2))))
  (step:2≤ord x (ext (planeMap (D.gj 2)))∨1≤ord x (ext (planeMap (D.gj 1)))-1):
  1≤narrowFee72 D x:=by
 have exc:=exceptional64 cap n lo hi a
 have member:x∈excSites64 D:=by
  by_contra hn
  simp only[fee64,if_neg hn] at exc
  omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp member
 rw[nativeExceptionalTwoSites_fibre] at hj
 obtain ⟨two,bad⟩:=(Finset.mem_filter.mp hj).2
 have jx:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have cond:j∈AlphaTerminalLog6430.narrowSites65 D:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
  rcases step with high|high
  ·right
   have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j):=by
    rw[jx,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at high
    exact_mod_cast high
   exact (oddNarrow72 D _).2.trans (narrow_zero72 _ _ D.g2_ne_zero lead).2
  ·left
   have mid:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=by
    rw[jx,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at high
    omega
   exact (oddNarrow72 D _).1.trans (narrow_zero72 _ _ bn mid).2
 have mem:x∈narrowGrid72 D:=Finset.mem_map.mpr ⟨j,cond,hx⟩
 simp only[narrowFee72,if_pos mem,le_refl]
theorem collect63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518826)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    ∃ flag active:Bool,0≤grade63 c flag k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ∧
    0≤grade64 c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    0≤grade65 c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    0≤grade66 c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    0≤grade66b c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    0≤grade67b c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    ∃ flat pure fine even:Bool,
    0≤grade67 c flag flat k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) ∧
    0≤grade68 c flag flat pure k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) ∧
    0≤grade69 c flag flat pure fine even k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (B6407H16Total.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)) ∧
    0≤grade70 c flag flat pure fine even k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (B6407H16Total.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)) ∧
    ∀ alt plus72, 0≤grade71 c flag flat pure fine even alt plus72 k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (B6407H16Total.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)) ((AlphaTerminalLog6430.narrowSites65 D).card:ℤ):=by
  obtain ⟨flag,active,extra,_,limit,info⟩:=j.bonus
  obtain ⟨flat,pure,fine,charge,_,bound67,at67⟩:=rootWitness69 A j Rn Tn norm
  obtain ⟨even,cost2,_,lim2,at2⟩:=secondWitness69 A B bn width
  refine ⟨flag,active,?_⟩
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=support63 (ext k)∪support63 (ext u)
  let S₂:=support63 (ext B.next)∪(support63 (ext A.P)∪support63 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support63 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=support63 (ext den)∪(support63 v∪((support63 (ext R)∪support63 (ext T))∪(support63 w∪(support63 extra∪(support63 charge∪support63 cost2)))))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:support63 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:support63 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:support63 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:support63 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:support63 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:support63 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:support63 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:support63 (ext R)∪support63 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cwe:support63 w∪(support63 extra∪(support63 charge∪support63 cost2))⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:support63 w⊆set:=Finset.subset_union_left.trans cwe
  have ce:support63 extra⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans cwe)
  have cc69:support63 charge∪support63 cost2⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans cwe)
  have cc67:support63 charge⊆set:=Finset.subset_union_left.trans cc69
  have cc2:support63 cost2⊆set:=Finset.subset_union_right.trans cc69
  have dc2:(∑ x∈set,ord x cost2)=spatialDegree cost2:=
   sum_ord_eq_intDegree cost2 set (Finset.subset_union_left.trans cc2) (Finset.subset_union_right.trans cc2)
  have dc67:(∑ x∈set,ord x charge)=spatialDegree charge:=
   sum_ord_eq_intDegree charge set (Finset.subset_union_left.trans cc67) (Finset.subset_union_right.trans cc67)
  have cr:support63 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extension63 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extension63 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:support63 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extension63 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extension63 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extension63 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extension63 a (nz63 _ D.g2_ne_zero) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[extended_polynomial_order];omega
  let b:=orderOneCredit D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extension63 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=sum_extension63 den (nz63 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have de:(∑ x∈set,ord x extra)=spatialDegree extra:=
   sum_ord_eq_intDegree extra set (Finset.subset_union_left.trans ce) (Finset.subset_union_right.trans ce)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extension63 A.P h set cp
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade63 c flag (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra):=by
    obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge63 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_
    dsimp only[val]
    rw[sub_add_cancel]
    exact info x
   have cost:=Finset.sum_nonneg row; have form:=grade63_total c flag set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade63_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade64 c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge64 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade64_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade64_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade65 c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge65 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade65_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade65_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade66 c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge66 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade66_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade66_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade66b c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge66b rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade66b_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade66b_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade67b c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge67b rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade67b_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade67b_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  ·refine ⟨flat,pure,fine,even,?_⟩
   constructor
   ·have row (x:L) (_:x∈set):
      0≤grade67 c flag flat (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
       (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
     obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
     rw[pn]
     refine charge67 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x).1 (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_
     ·dsimp only[val]
      rw[sub_add_cancel]
      exact info x
     ·intro no
      have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
      exact commonOrder67 A B x pn67
     ·intro he hi hv ha
      exact exceptional64 cap (me.trans he) hi hv ha
    have cost:=Finset.sum_nonneg row; have form:=grade67_total c flag flat set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
       (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
       (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
       (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
    rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67] at cost
    exact grade67_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega)
   ·constructor
    ·have row (x:L) (_:x∈set):
       0≤grade68 c flag flat pure (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
        (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
        (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
      obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
      rw[pn]
      refine charge68 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ ⟨(at67 x).1,fun e=>((at67 x).2 (Or.inl e)).1⟩ (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_
      ·dsimp only[val]
       rw[sub_add_cancel]
       exact info x
      ·intro no
       have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
       exact commonOrder67 A B x pn67
      ·intro he hi hv ha
       exact exceptional64 cap (me.trans he) hi hv ha
     have cost:=Finset.sum_nonneg row; have form:=grade68_total c flag flat pure set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
        (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
        (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
        (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
     rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67] at cost
     exact grade68_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega)
    ·constructor
     ·have row (x:L) (_:x∈set):
        0≤grade69 c flag flat pure fine even (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
         (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
         (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
       obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
       rw[pn]
       refine charge69 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (at2 x)
       ·dsimp only[val]
        rw[sub_add_cancel]
        exact info x
       ·intro no
        have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
        exact commonOrder67 A B x pn67
       ·intro he hi hv ha
        exact exceptional64 cap (me.trans he) hi hv ha
      have cost:=Finset.sum_nonneg row; have form:=grade69_total c flag flat pure fine even set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
         (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
         (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
         (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
      rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
      exact grade69_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (feeSum64 D set) (by clear * - lim2;omega)
     ·constructor
      ·have row (x:L) (_:x∈set):
         0≤grade70 c flag flat pure fine even (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
          (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
          (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
        obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
        rw[pn]
        refine charge70 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (at2 x)
        ·dsimp only[val]
         rw[sub_add_cancel]
         exact info x
        ·intro no
         have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
         exact commonOrder67 A B x pn67
        ·intro he hi hv ha
         exact exceptional64 cap (me.trans he) hi hv ha
       have cost:=Finset.sum_nonneg row; have form:=grade70_total c flag flat pure fine even set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
          (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
          (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
          (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
       rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
       exact grade70_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (feeSum64 D set) (by clear * - lim2;omega)
      ·intro alt plus72
       have row (x:L) (_:x∈set):
         0≤grade71 c flag flat pure fine even alt plus72 (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
          (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
          (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2) (narrowFee72 D x):=by
        obtain ⟨e,m,π₀,me,local66,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
        rw[pn]
        refine charge71 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (show 0≤narrowFee72 D x by unfold narrowFee72;split<;>decide) ?_ ?_ (at2 x)
        ·dsimp only[val]
         rw[sub_add_cancel]
         exact info x
        ·intro no
         have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
         exact commonOrder67 A B x pn67
        ·intro he hi hv ha
         exact exceptional64 cap (me.trans he) hi hv ha
        ·intro he hi hv ha step
         apply narrowAt72 cap bn (me.trans he) hi hv ha
         simpa only[he] using step
        ·intro hz he ha hh ho
         have wr:=rw₀.data.wronskian
         have b0:ord x (ext (planeMap (D.gj 1)))=0:=by clear * - hh he;omega
         have q0:ord x (ext (planeMap q))%2=0:=by clear * - wr ho;omega
         have t0:=qa_contact72 A p0 bn qn r p2 q2 r2 cap primitive x (j.same.mp hz) (me.trans he) ha b0 q0
         have l0:=rw₀.hh
         have l1:=rw₀.h0
         have av:val x=ord x (ext (nativeDeterminantValue p q r)):=by
          dsimp only[val,k]
          clear * - l0 l1 he
          omega
         rw[av]
         rcases t0 with t0|t0
         ·exact Or.inl t0
         ·right
          linarith only [wr,ho,t0]
       have cost:=Finset.sum_nonneg row; have form:=grade71_total c flag flat pure fine even alt plus72 set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
          (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
          (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
          (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2) (narrowFee72 D)
       rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
       exact grade71_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (feeSum64 D set) (by clear * - lim2;omega) (narrowSum72 D set)



end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionGather63
