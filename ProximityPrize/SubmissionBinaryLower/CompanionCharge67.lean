import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionCross67
import ProximityPrize.SubmissionBinaryLower.CompanionNs67
import ProximityPrize.SubmissionBinaryLower.CompanionNqCross67
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionFourUFlat67
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionEight67
import ProximityPrize.SubmissionBinaryLower.CompanionEbFlat67
import ProximityPrize.SubmissionBinaryLower.CompanionQaFlat67
import ProximityPrize.SubmissionBinaryLower.CompanionQaRoot67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def grade67 (c:Tag) (flag flat:Bool) (k l s a d o z i b yy P R H T v w fee Pay:ℤ):ℤ:=match c with
 | .ns => k-l+d-z+5*i+P
 | .four => if flag then 0 else 4*k-1*l+2*a-1*z+13*i+2*v
 | .ha => if flag then 0 else 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+1*v
 | .eight => 15*k-3*l-13*s+5*a+13*d-7*o-3*z+50*i-24*b+13*yy+3*R+23*H
 | .eb => 14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v
 | .nq => 5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w
 | .qa => if flat then 3*k+1*o+9*i-4*b+2*yy+3*T+1*v+1*w else 4*k-2*l+1*a+2*d-1*o+1*z+17*i-5*b+4*yy+2*T+2*v+1*Pay
 | .nr => if flat then 25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v else 4*k-1*s+1*a-1*d+3*o-1*z+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay
 | _ => 0

theorem charge67 {c:Tag} {flag active flat:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:rootSite67 c flat R T Pay)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade67 c flag flat k l s a d o (a%2) i b yy P R H T v w fee Pay := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  cases c with
  | nq => exact r67NqCross r p exc exc0 exc1 (common rfl) pole0
  | ns => exact r67ns r p
  | eb => exact r67EbFlat r p
  | eight => exact r67eight r p det0
  | four =>
    cases flag
    ·exact r67FourUFlat r p det0
    ·exact le_refl (0:ℤ)
  | ha =>
    cases flag
    ·exact r67haX r p det0
    ·exact le_refl (0:ℤ)
  | qa =>
    cases flat
    ·exact r67QaRoot r p Pay (root rfl)
    ·exact r67QaFlat r p (root rfl)
  | nr =>
    cases flat
    ·exact r67NrRoot r p Pay (root rfl) (common rfl) local66
    ·exact r67NrFlat r p (root rfl) (common rfl) local66
  | _ => exact le_refl (0:ℤ)

theorem grade67_total {F:Type} (c:Tag) (flag flat:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay:F→ℤ):
    (∑ x∈set,grade67 c flag flat (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x))=
    grade67 c flag flat (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x):=by
  cases c<;>cases flag<;>cases flat<;>simp only[grade67,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade67_raise (c:Tag) (flag flat:Bool) (k l s a d o z i b yy P R H T v w fee Pay j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade67 c flag flat k l s a d o z i b yy P R H T v w fee Pay) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀):
    0≤grade67 c flag flat k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases flat<;>simp only[grade67,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
