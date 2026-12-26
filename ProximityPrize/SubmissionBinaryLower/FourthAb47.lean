import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftRatio47

set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
def grade62 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .tilt => k-l+2*a+2*d-4*z+7*i+w
 | .eb => 2*k-s+a-d+o+6*i+2*v
 | .four => 3*k-2*s+a+d+z+8*i+v
 | .eight => 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H
 | .ha => 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w
 | .hb => 2*k-l-s+a-2*z+8*i-2*b+2*yy+v
 | .qa => 2*k+d+z+7*i-2*b+2*T
 | .nq => 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w
 | .nr => 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | _ => grade c k l s a d o z i b yy P R H T v w

theorem charge62 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ grade62 c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | tilt => exact row62h r p
  | eb => exact row62g r p
  | four => exact row62k r p
  | eight => exact row62l r p
  | ha => exact row62i r p
  | hb => exact row62j r p
  | qa => exact row62c r p
  | nq => exact row62q r p
  | nr => exact row62r r p
  | _ => exact charge r p

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade62_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,grade62 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    grade62 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[grade62,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade62_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤grade62 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤grade62 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[grade62,grade] at *<;>omega

def supplement63 (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth => 0≤28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28) ∧ 0≤12*k-8*s+4*a+4*d+4*z+32*p+(B+4*R-4194304+28) ∧ (0≤4*(3*k-l+9*p-R)+(B+4*R-4194304)+28 ∧ 0≤2*k-2*s+2*a+d-2*z+8*p-8*b+2*R ∧ 0≤2*(4*k-s+2*a+2*d-j-2*z+14*p-4*b+R+v)+(B+4*R-4194304+28) ∧ 0≤k-s+a-2*z+5*p-4*b+R+v ∧ 0≤20*k-14*s+14*a+8*d-4*j-30*z+92*p-54*b+14*R+68*v+1*(B+4*R-4194304+28) ∨ 0≤4*(3*k-l+9*p-R)+(B+4*R-4194304)+28+B-2*e+4*o+28 ∧ 0≤2*k-2*s+2*a+d-2*z+8*p-8*b+2*R ∧ 0≤2*(4*k-s+2*a+2*d-j-2*z+14*p-4*b+R+v)+(B+4*R-4194304+28) ∧ 0≤k-s+a-2*z+5*p-4*b+R+v ∧ 0≤20*k-14*s+14*a+8*d-4*j-30*z+92*p-54*b+14*R+68*v+1*(B+4*R-4194304+28) ∨ 0≤4*(2*k-s+a+d+6*p)+(B+4*R-4194304)+28 ∧ 0≤2*(3*k+2*a-4*z+12*p)+(B+4*R-4194304+28) ∧ 0≤k-s+a-3*z+6*p-4*b+R+2*v ∧ 0≤4*(3*k-l+a-d-3*z+12*p+v)+(B+4*R-4194304+28) ∧ 0≤2*(4*k-l+2*a-z+13*p)+(B+4*R-4194304+28))
 | .eighth52 => 0≤7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R ∧ 0≤10*k-6*l+3*a+4*d-6*j-11*z+49*p-21*b+2*R+9*v ∧ (0≤4*k-2*l-s+a+d-j-4*z+17*p-8*b+R+4*v) ∧ 0≤4*k-2*l-s+2*a-3*d-5*z+17*p-8*b+R+v ∧ 0≤7*k-2*l-5*s+2*a+3*d-2*j-2*z+24*p-8*b+R+2*v ∧ 0≤7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v ∧ 0≤15*k-3*l-13*s+5*a+13*d-7*j-3*z+50*p-24*b+13*y+3*R+23*v ∧ 0≤k+2*d+3*p+R-524288 ∧ 0≤8*k-1*l-8*s+3*a+9*d-4*j-5*z+31*p-17*b+2*R+24*v ∧
    (0≤7*k-9*s+2*a+3*d-2*z+24*p-8*b+R+2*v ∨
     0≤2*k-2*l+s-a+d-z+8*p+2*y-R+(u-y+7) ∨
     0≤2*k-l-s+d+6*p+2*y-R+(u-y+7))
 | .root41 => 0≤21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3) ∧ 0≤46*k-28*l-20*s+20*a+40*d-20*j-8*z+148*p+74*y-8*R+16*v+37*(u-y+3)  ∧ 0≤12*k-17*s+6*a-d+7*j-11*z+49*p-2*b+22*y-R+2*v+2*(R-524288)+11*(u-y+3) ∧ (0≤2*k-2*l+a-z+10*p-b ∨ 0≤k-l+a+2*d-j-z+4*p+4*y+2*(u-y+3) ∧ 0≤2*k-l+z+8*p-b+4*y+(R-524288)+2*(u-y+3) ∧ 0≤3*k-l-3*s+a+2*d+10*p+4*y+2*(u-y+3) ∧ 0≤k-l+a+6*d-2*j+7*p+2*y+(u-y+3) ∧ 0≤3*k-5*s+a+3*d+j+12*p+2*y+(u-y+3) ∧ 0≤2*k-3*s+2*a+6*d-2*j-2*z+13*p-4*b+2*y+3*v+(u-y+3) ∧ 0≤3*k-5*s+3*a+6*d-j-4*z+15*p-3*b+5*y-R+7*v+2*(u-y+3) ∧ 0≤18*k-3*l-22*s+8*a+16*d-1*j-4*z+66*p-7*b+22*y-2*R+11*v+1*(R-524288)+11*(u-y+3)) ∨ 0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3) ∧ 0≤2*k-l-s+a-2*z+8*p-2*b+2*y+(u-y+3) ∧ (0≤2*k-l-s+a-3*z+9*p+2*y+v+u-y+3) ∧ 0≤2*k-l-s+a-3*z+9*p-b+2*y+v+u-y+3 ∧ 0≤2*k-l-s+a+2*d-j-2*z+8*p-3*b+2*y+v+(u-y+3) ∧ 0≤2*k-1*l-2*s-1*a+2*d+2*j+12*p-5*b+7*y-2*R+5*v+3*(u-y+3)
 | .tilt41 => 0≤2*k-2*l+a-z+10*p-b ∧ 0≤k-l+2*a+2*d-4*z+7*p ∧ (0≤3*k-2*l+4*a+12*d-6*j-6*z+12*p) ∧ 0≤2*k-2*l+a-z+10*p-2*b
 | .even => 0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o) ∧ (0≤8*(2*k-l-d+j+6*p-R+2*v)+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)) ∧ 0≤8*(2*k-l-2*d+j+6*p-R+2*v)+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o) ∧ 0≤4*(2*k-l-s+z+7*p-b-R+2*v)+(4*u-4*y+B-2*e+4*o) ∧ 0≤4*(3*k-2*s+a+2*d-j+9*p+v)+(B+4*R-4194304) ∨ 0≤8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304) ∧ 0≤2*(253*k-254*s+260*a-180*d+234*j+180*z+660*p-240*b+50*y-100*v)+25*(B+4*R-4194304) ∧ 0≤8*k-4*s+4*a-4*d+4*j+24*p+(B+4*R-4194304) ∧ 0≤8*(k+a+d+z+p)+(B+4*R-4194304) ∧ 0≤k-s+d+2*z+p ∧ 0≤8*(k+d+2*z+3*p-2*b)+(B+4*R-4194304) ∧ 0≤2*(14*k-9*l+12*s+10*a+8*d-11*j+24*z+24*p-12*b+12*v)+3*(B+4*R-4194304) ∧ 0≤16*k+16*a-16*d+8*j+32*z+48*p-32*b+3*(B+4*R-4194304)
 | .product => 0≤24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304) ∨ 0≤3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304) ∧ (0≤4*(k+a-d+2*j-z+4*p-2*(R-524288))+2*(B+4*R-4194304)) ∧ 0≤2*(k+a-4*d+2*j+3*p-2*(R-524288))+(B+4*R-4194304) ∧ 0≤2*(3*k+3*a-4*d+6*j-9*z+18*p-6*(R-524288))+3*(B+4*R-4194304) ∧ 0≤2*(k+2*j+4*p-2*(R-524288))+(B+4*R-4194304) ∧ 0≤4*(10*k+s+a-3*d+18*j-z+42*p-3*b+y+10*v-18*(R-524288))+19*(B+4*R-4194304) ∧ 0≤11*k+3*a+2*d+1*j-2*z+51*p-15*b+2*v-1*(R-524288)+2*(B+4*R-4194304) ∧ ((0≤k+a+3*p+2*(R-524288)+2*(j-2*d)+(k+4*v-2*o-2*R) ∧ 0≤2*(k+a-d+2*j-z+4*p-2*(R-524288))+8*(R-524288)+2*(k+4*v-2*o-2*R)) ∨ (0≤k+a+3*p+2*(R-524288)+2*(j-2*d)+(2*(u-y)) ∧ 0≤2*(k+a-d+2*j-z+4*p-2*(R-524288))+8*(R-524288)+2*(2*(u-y))))
 | .quotient => 0≤4*k-3*l-a+13*p-2*R+4*v ∧ 0≤2*k+d+z+7*p-2*b+2*(R-524288) ∧ (0≤k-d+j+2*z+3*p-2*b+(R-524288)) ∧ 0≤2*k+a+3*z+6*p-4*b+2*(R-524288) ∧ 0≤2*k-l+a+2*d-j+9*p-3*b+4*y+(R-524288)+2*(u-y) ∧ (0≤3*k+j+9*p-4*b+2*y+3*(R-524288)+(u-y) ∧ 0≤6*k-2*l-4*s-1*a+1*d+3*j-1*z+30*p-17*b+6*y-3*R+13*v+1*(R-524288)+3*(u-y) ∨ 0≤4*(4*k-2*l+a+2*d-j+z+17*p-5*b+4*y+2*(R-524288)+2*(u-y))+B-4*R) ∨ 0≤2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y) ∧ (0≤2*k-l+a+2*d-j-z+9*p-3*b+4*y+(R-524288)+2*(u-y)) ∧ 0≤k-l+j-2*z+5*p+2*y-R+(u-y) ∧ 0≤5*k-1*l-8*s-1*a+1*d+8*j-4*z+34*p-16*b+12*y-4*R+7*v+6*(u-y)
 | .logarithm => 0≤k-l+5*p+y ∧ 0≤3*k-2*l-1*s+3*a-1*d+1*j-4*z+15*p-3*b+5*y

def persist63 (k l s a d j z p b y R v B h P E:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∧ 0≤12*k-4*l-10*s+a+4*d-z+49*p-8*b+4*P-2*R+(R-524288) ∧ (0≤5*k-2*l-4*s+a+j-z+18*p-4*b+2*P) ∧ 0≤8*k-3*l-8*s+2*a+2*d+j-2*z+28*p+4*P-2*R+2*E ∧ 0≤7*k-3*l-6*s+a+3*d-z+25*p-b+3*P-2*R ∧ 0≤16*k-6*l-16*s+4*a+6*d+j-4*z+57*p-b+8*P-4*R+v+E ∧ 0≤5*k-3*l-6*s+4*a+3*j-4*z+20*p-b+6*P-4*R+2*v ∧ (0≤16*k-4*l+8*a+8*j-8*z+88*p-24*b+16*P-4*R+32*v+24*(R-524288)+3*(B-4*R) ∨ 0≤38*k-21*l-43*s+17*a-10*d+24*j-17*z+130*p-8*b+38*P-31*R+21*v ∨ 0≤28*k-16*l-24*s+8*a-4*d+16*j-8*z+132*p-36*b+28*P-24*R+36*v+8*(R-524288)+1*(B-4*R)) ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-8*b+2*P-2*R+(a+h-2*j+4*y) ∧ 0≤332*k-60*l-372*s+88*a+108*d+52*j-88*z+1196*p-192*b+192*y+20*P-32*R+4*(R-524288)+24*(a+h-2*j-4*y) ∧ 0≤17*k-3*l-19*s+4*a+7*d+j-4*z+60*p-8*b+8*y+P-R+(a+h-2*j-4*y) ∧ 0≤4*(74*k-8*l-92*s+24*a+38*d+6*j-24*z+265*p-56*b+50*y-3*R)+25*(a+h-2*j-4*y) ∧ 0≤2*(161*k-26*l-188*s+42*a+86*d-42*z+568*p-68*b+68*y+18*P-6*R)+17*(a+h-2*j-4*y) ∧ (0≤25*k-5*l-28*s+6*a+12*d-6*z+87*p-9*b+8*y+4*P-2*R+21*v+(a+h-2*j-4*y) ∧ 0≤21*k-4*l-24*s+4*a+11*d-4*z+74*p-8*b+8*y+3*P-2*R+1*(a+h-2*j-4*y) ∨ 0≤2*(4*k-s+a-d+3*j-z+19*p-7*b+4*y-2*R+4*v+5*(R-524288))+(a+h-2*j-4*y)+B-4*R ∧ 0≤8*k-4*s+4*a+4*j-4*z+32*p-8*b+8*y-4*R+20*v+8*(R-524288)+1*(a+h-2*j-4*y)+1*(B-4*R)) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P ∧ 0≤k-2*d+j+z+2*p+(R-524288) ∧ 0≤2*k-l-2*s+j+8*p+2*P ∧ 0≤k-l+d-z+5*p+P

set_option maxHeartbeats 58000000 in
theorem pay63 (c:Tag) (flag active flat pure:Bool) (k l s a d j z p b y R v B u e o h P T m D E V:ℤ)
    (first:0≤grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (snd:0≤grade61 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0≤grade62 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (bonus:0≤grade63 c flag k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D))
    (bonus64:0≤grade64 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus65:0≤grade65 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66:0≤grade66 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66b:0≤grade66b c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus67:0≤grade67 c flag flat k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus68:0≤grade68 c flag flat pure k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus67b:0≤grade67b c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (vc:V≤c.route.cap ((B-2097152)/2+2*T) m R)
    (strong:c=.pb→2*V≤4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
    (c.zero=true→supplement63 c.route k l s a d j z p b y R v B u e o) ∧
    (c.zero=false→persist63 k l s a d j z p b y R v B h P E):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade68,grade67b,grade67,grade66b,grade66,grade65,grade64,grade63,cap63,ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,grade62,grade61,grade,Route.cap,
    Bool.true_eq_false,Bool.false_eq_true,supplement63,supplement,persist63,
    false_implies,true_implies,and_true,true_and] at *<;>(first | omega | (cases flat<;>cases pure<;>simp only[Bool.false_eq_true,ite_false,ite_true] at bonus67 bonus68<;>omega))

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz62 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support62 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension62 (u:E) (un:u≠0) (s:Finset L) (h:support62 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem collect62 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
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
    0≤grade62 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=support62 (ext k)∪support62 (ext u)
  let S₂:=support62 (ext B.next)∪(support62 (ext A.P)∪support62 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support62 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=support62 (ext den)∪(support62 v∪((support62 (ext R)∪support62 (ext T))∪support62 w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:support62 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:support62 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:support62 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:support62 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:support62 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:support62 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:support62 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:support62 (ext R)∪support62 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:support62 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:support62 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extension62 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extension62 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:support62 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extension62 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extension62 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extension62 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extension62 a (nz62 _ D.g2_ne_zero) set ca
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
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extension62 A.layer.next A.layer.next_ne _ cl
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
   have h:=sum_extension62 den (nz62 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extension62 A.P h set cp
  have row (x:L) (_:x∈set):
    0≤grade62 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact charge62 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=grade62_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact grade62_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem map_ne48 (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=> vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem source_balance48 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.cross_zero_proportional B hp
 have mn:Ndom≠0:=by
  intro z;have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  map_ne48 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (map_ne48 _ (mul_ne_zero D.g2_ne_zero bn)) (map_ne48 _ mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) yn,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,spatialDegree_algebraMap,locator_degree] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=map_ne48 _ (C_ne_zero.mpr kn)
 rw[spatialDegree_mul (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  spatialDegree_mul (pow_ne_zero 4 cn) yn,spatialDegree_pow B.next_ne,
  spatialDegree_pow cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
set_option maxHeartbeats 6500000
theorem companion_projection6430
  (t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ) (ee:0≤E)
  (nz:0≤z) (zt:z≤t) (za:z≤a) (qa:2*o+1≤a+h) (n0:0≤n₀) (n1:0≤n₁) (nv:0≤v)
  (parts:p=n₀+n₁) (m6:0≤u) (y0:0≤y)
  (m8:a≤t) (m9:h+2≤t) (m10:0≤c)
  (m11:k+c+5≤2*t) (m12:2*o+c+3≤2*t) (m13:o=j+2*y)
  (m14:2097152-b-4*u≤4*Zz) (m15:4*u+2*d≤j)
  (comp:e≤o+t-4∨e≤2*o+2*c-2)
  (pol:e≤k∨e≤2*a+4*r) (rev:2*a+4*r≤k∨2*a+4*r≤e)
  (quartic:b=max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
  (plane:2*(a+r+fo-j-y)≤t-2∨4*(a+r+fo-j-y)≤2*(a+t-o)-c-7)
  (m26:524288+4*v≤r+k+3*p)
  (m29:1048576+o-e+2*Zz+j-2*d≤3*k+10*p-12*v+a-z)
  (den:fo≤d+2*u) (ru:4*r≤b)
  (short46:1000*t+1308*(2*n₀+n₁)≤313142000+1197*v)
  (branch:
   (a+h=3*j-2*d∧fo=d+2*y∧2*(524288+j+y)-e≤2*Zz ∧
    3*(1048576+o-e)+18*Zz+max (4*n₁) (n₁+3*z)≤18*k+4*a+6*d+60*p-72*v ∧
    0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*n₁ ∧
    z≤j-d+p ∧
    ((((Cp60.supplement63 .fourth (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤40*(k-4*v)-8*(1048576+o-e)-28*Zz+12*a+20*d-12*j-8*z+132*p-16*n₁+8*y+(b+4*r-4194304)+28+4*r+8*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤9*(k-4*v)-12*(Zz)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∧
     0≤16*(k-4*v)-2*(1048576+o-e)-8*Zz+8*a+8*d-6*j-4*z+52*p-16*n₁+4*y+4*r+(b+4*r-4194304+28) ∨
     Cp60.supplement63 .eighth52 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤17*(k-4*v)-(1048576+o-e)-20*Zz+5*a+10*d-3*j-3*z+56*p-8*n₁+y+2*r+4*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤7*(k-4*v)-2*(1048576+o-e)-5*Zz+2*a-2*z+24*p-8*n₁+r ∧
     0≤22*(k-4*v)-9*(1048576+o-e)-10*Zz+9*a+14*d-12*j+69*p-30*n₁+y+4*r+4*v) ∨
     Cp60.supplement63 .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤10*(k-4*v)-7*(1048576+o-e)-Zz+4*a+9*d-7*j-2*z+39*p-6*n₁+10*y+5*(u-y+3) ∧
     0≤10*(k-4*v)-2*(1048576+o-e)-10*(Zz)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
     0≤11*(k-4*v)-16*Zz+4*a+8*d-2*z+40*p-4*n₁+8*y+4*(u-y+3) ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-3*(Zz)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∧
     0≤13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*n₁+16*y+8*(u-y+3) ∨
     Cp60.supplement63 .tilt41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-(1048576+o-e)-2*Zz+a+6*d-3*j+z+10*p-2*n₁+2*y ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-2*(Zz)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
     0≤16*(k-4*v)-8*(1048576+o-e)+4*a-4*z+56*p+4*y+(b+4*r-4194304) ∧
     0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r) ∧
     0≤3*(k-4*v)-2*(1048576+o-e)+a+2*d-j-2*z+11*p) ∨
     Cp60.supplement63 .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤3*(k-4*v)-4*(Zz)+2*(a)+2*(d)-4*(z)+12*(p) ∧
     0≤9*(k-4*v)-(1048576+o-e)-2*Zz+3*a+3*d-2*j-z+33*p-5*n₁+y+(b+4*r-4194304) ∧
     0≤48*(k-4*v)-8*Zz+16*a+184*p-40*n₁+7*(b+4*r-4194304)+8*(E+v) ∧
     0≤48*(k-4*v)-24*Zz+16*a+8*d+176*p-32*n₁+5*(b+4*r-4194304) ∧
     0≤54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304)) ∨
    Cp60.supplement63 .product (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤6*(k-4*v)+3*a-z+20*p-2*n₁+b+4*r-4194304 ∧
     0≤12*(k-4*v)-1*(1048576+o-e)-6*(Zz)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
     0≤9*(k-4*v)-4*(Zz)+3*(a)+d-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+2*a-z+20*p-n₁+3*v+(b+4*r-4194304) ∨
     Cp60.supplement63 .quotient (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤7*(k-4*v)-4*(1048576+o-e)-2*Zz+2*a+4*d-3*j+25*p-3*n₁+4*y+2*(u-y)∧0≤ k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
     (0≤41*(k-4*v)-8*(1048576+o-e)-39*Zz+8*a+19*d-5*j+6*z+137*p-14*n₁+6*y+3*(u-y) ∨
     0≤40*(k-4*v)-24*(1048576+o-e)+8*a+16*d-16*j+144*p-16*n₁+16*y+8*(u-y)+(b+4*r-4194304)) ∨
     Cp60.supplement63 .logarithm (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o ∧
     0≤k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
   (2*P+j+1≤a+h ∧
    2*(1048576+o-e)+2*Zz≤4*k+P+d+14*p-16*v∧d≤fo ∧
    0≤6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
    (4*(u+y)≤ a+h-2*j+2*(fo-d)∨2*d+4*(u+y)≤2*P) ∧
    (2*(P+r)≤2*y+t-4∨4*(P+r)≤4*y+2*(h+t-o)-c-7) ∧
    (2097152-b-2*(fo-d)≤4*Zz∨524288-r-u≤Zz) ∧
    0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P ∧
    0≤6*(k-4*v)-2*(1048576+o-e)-6*Zz+a+3*d-z+22*p+3*P ∧
    Cp60.persist63 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b h P E)):
  292863*1000000≤1000000*t+2436490*n₀+1218181*n₁-1087331*v-67688*z ∨
  295072*1000000≤1000000*t+2490636*n₀+1245221*n₁-1108016*v-63613*z ∨
  275399*1000000≤1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E ∨
  279222*1000000≤1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E ∨
  280168*1000000≤1000000*t+2280921*n₀+1140374*n₁-1126357*v-109203*z+126*E ∨
  280327*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E ∨
  282147*1000000≤1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E ∨
  291820*1000000≤1000000*t+2476003*n₀+1237926*n₁-1146104*v-72630*z+149*E ∨
  280367*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E ∨
  291993*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*v-72576*z+22780*E ∨
  289951*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E ∨
  275209*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E ∨
  295355*1000000≤1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E ∨
  288177*1000000≤1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E ∨
  284972*1000000≤1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E ∨
  285700*1000000≤1000000*t+2350477*n₀+1175133*n₁-1103560*v-85519*z+146*E ∨
  290157*1000000≤1000000*t+2446384*n₀+1223102*n₁-1143624*v-74742*z+147*E ∨
  284226*1000000≤1000000*t+2325379*n₀+1162566*n₁-1100485*v-89951*z+135*E ∨
  289106*1000000≤1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E ∨
  284144*1000000≤1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E:=by
 have splitC:2*e-2*o-2*t+7-c≤0∨(e≤2*o+2*c-2∧e≤2*a+4*r):=by
  rcases comp with h1|h2
  ·left;linarith only[h1,m10]
  rcases pol with q1|q2
  ·left;linarith only[h2,q1,m11]
  exact Or.inr ⟨h2,q2⟩
 have splitF:b-t+a-2*c+4≤0∨b≤4*c-4:=by
  rw[quartic]
  rcases max_choice (t-a-4) (max (4*c-4) (h-a+2*c-2)) with w|w<;>rw[w]
  ·left;linarith only[m10]
  rcases max_choice (4*c-4) (h-a+2*c-2) with w|w<;>rw[w]
  ·exact Or.inr le_rfl
  ·left;linarith only[m9]
 have fu:b-t+a-4*c+4≤0:=by
  rcases splitF with f|f
  ·linarith only[f,m10]
  ·linarith only[f,m8]
 have ss:4*(a+r+fo-j-y-t)+2*o+c+7≤0:=by
  rcases plane with w|w
  ·linarith only[w,m12]
  ·linarith only[w,m8]
 by_contra fail
 push Not at fail
 obtain ⟨obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,obj12,obj13,obj14,obj15,obj16,obj17,obj18,obj19⟩:=fail
 rcases branch with ⟨yh,m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b,paid47,cut⟩
 ·have m18:3*(1048576+o-e)+18*Zz+4*n₁≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_left (4*n₁) (n₁+3*z)]
  have m19:3*(1048576+o-e)+18*Zz+(n₁+3*z)≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_right (4*n₁) (n₁+3*z)]
  rcases rows with (more|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,alt⟩|⟨cut,u0⟩
  ·rcases more with (⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost,credit⟩:=cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·rcases splitF with splitFA0|splitFA0
     ·rcases credit with ⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c67⟩
      ·linarith only[ee,qa,n0,nv,parts,y0,m10,m11,m13,m14,m15,ru,fu,obj5,obj6,yh,splitCA0,credit,c65,c68]
      ·linarith only[ee,qa,n0,nv,parts,y0,m9,m10,m11,m13,ru,fu,obj5,obj6,yh,m17,splitCA0,credit,c65,c68]
      ·linarith only[ee,n0,nv,parts,y0,m8,m10,m11,m13,m14,m15,ru,ss,obj6,m16,m17,splitCA0,splitFA0,credit,c65,c67]
     ·rcases rev with revA0|revA0
      ·rcases credit with ⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c67⟩
       ·linarith only[ee,n0,nv,parts,m10,m11,m14,m15,fu,obj6,splitCA0,splitFA0,revA0,credit,c65,c66,c68]
       ·linarith only[ee,qa,n0,nv,parts,y0,m9,m10,m11,m13,fu,ss,obj6,m16,m17,u4,splitCA0,splitFA0,revA0,credit,c68]
       ·linarith only[ee,n0,nv,parts,y0,m8,m10,m11,m13,m14,m15,fu,ss,obj6,m16,m17,splitCA0,revA0,credit,c65,c67]
      ·rcases credit with ⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c67⟩
       ·linarith only[ee,qa,n0,nv,parts,y0,m10,m11,m13,m14,m15,fu,obj6,yh,m17,u4,splitCA0,splitFA0,revA0,credit,c68]
       ·linarith only[ee,qa,n0,nv,parts,y0,m9,m10,m11,m13,fu,obj6,yh,m17,u4,splitCA0,splitFA0,revA0,credit,c68]
       ·linarith only[ee,qa,n0,nv,parts,y0,m8,m9,m10,m11,m13,fu,ss,obj6,m16,m17,splitCA0,revA0,credit,c65,c67]
    ·rcases credit with ⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c68⟩|⟨credit,c64,c65,c66,c67⟩
     ·linarith only[ee,qa,n0,nv,parts,y0,m9,m10,m11,m12,m13,fu,ss,obj6,yh,m16,m17,u4,splitCA0,credit,c68]
     ·linarith only[ee,za,qa,n0,nv,parts,m9,m11,m13,ru,fu,ss,obj6,yh,m16,m17,u4,splitCA0,credit,c66,c68]
     ·linarith only[ee,n0,nv,parts,y0,m8,m9,m11,m13,ru,fu,ss,obj8,yh,m16,m17,splitCA0,cut,credit,c65,c67]
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost,credit,c65,c66,new66,c67,c67b,c68,extra⟩:=cut
    rcases extra with c64|c64|c64
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases comp with compA0|compA0
      ·linarith only[ee,qa,n0,nv,parts,m10,m11,m13,m14,m15,ru,fu,ss,obj11,yh,m16,u2,c65,new66,c67,compA0,c68]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,ss,obj2,yh,m16,m17,u2,new66,c67,splitCA0,compA0,c68]
     ·linarith only[ee,qa,n0,nv,parts,m10,m11,m12,m13,ss,obj2,yh,m16,m17,u2,new66,c67,splitCA0,splitCA1,c68]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases comp with compA0|compA0
      ·linarith only[ee,qa,n0,nv,parts,y0,m10,m11,m13,m14,m15,fu,obj11,yh,m17,u2,compA0,new66,c67,c64]
      ·linarith only[ee,qa,n0,nv,parts,y0,m8,m11,m12,m13,m15,obj11,yh,m17,u2,splitCA0,compA0,new66,c67,c64]
     ·linarith only[ee,qa,n0,nv,parts,y0,m11,m12,m13,m15,ss,obj11,yh,m16,m17,u2,splitCA0,splitCA1,c67,c64]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases comp with compA0|compA0
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,fu,obj11,yh,u2,compA0,credit,new66,c67,c67b,c64]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m15,obj11,yh,m17,u2,splitCA0,compA0,new66,c67,c67b,c64]
     ·linarith only[ee,n0,nv,parts,m8,m10,m11,m12,m13,m15,ss,obj11,m16,m17,u2,splitCA0,splitCA1,credit,c64]
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,cut61,boost,credit⟩|⟨cut,boost,credit,c64,c65,c68⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases credit with credit|⟨credit,c64,c65,c66,new66,c67,c67b,c68⟩
      ·linarith only[ee,nz,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,m26,fu,obj6,yh,u4,splitCA0,cut,cut61,credit]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m14,m15,m26,fu,obj11,yh,m17,boost,splitCA0,credit,c65,c68]
     ·rcases credit with credit|⟨credit,c64,c65,c66,new66,c67,c67b,c68⟩
      ·linarith only[ee,n0,nv,parts,y0,m8,m11,m12,m13,m15,ss,obj3,obj11,m16,m17,splitCA0,splitCA1,cut,cut61,credit]
      ·linarith only[ee,n0,nv,parts,m8,m10,m11,m12,m13,m15,ss,obj11,m16,m17,cut61,boost,splitCA0,splitCA1,credit,c68]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,qa,n0,parts,y0,m8,m10,m11,m12,m13,m15,m26,obj11,yh,m17,u1,c64,c65,splitCA0,c68]
     ·linarith only[ee,n0,parts,y0,m8,m10,m11,m12,m13,m15,ss,obj11,m16,m17,u1,c64,c65,splitCA0,splitCA1,c68]
   ·simp only[Cp60.supplement63] at cut
    obtain ⟨cut,boost,credit,c65⟩:=cut
    rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[ee,nz,n0,nv,parts,y0,m8,m9,m10,m11,m13,ru,fu,ss,obj6,yh,m16,u3,splitCA0,cut]
    ·linarith only[ee,n0,nv,parts,y0,m8,m11,m12,m13,m26,ss,obj3,m16,m17,u0,splitCA0,splitCA1,credit,c65]
  ·simp only[Cp60.supplement63] at cut
   rcases cut with ⟨cut,credit,c64,c65,c66⟩|⟨cut,cut61,boost,c64,c65,c66,c67,c68⟩
   ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[ee,n0,nv,parts,m8,m9,m10,m11,m13,m15,ru,fu,obj14,yh,m17,u4,cut,c64,c66,splitCA0]
    ·linarith only[ee,n0,nv,parts,m8,m9,m10,m11,m12,m13,m15,fu,ss,obj14,yh,m16,m17,u4,cut,c64,c66,splitCA0]
   ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
    ·linarith only[ee,n0,nv,parts,m8,m10,m11,m13,ru,fu,ss,obj6,obj16,m16,m17,cut,boost,splitCA0,c68]
    ·rcases splitF with splitFA0|splitFA0
     ·linarith only[ee,n0,nv,parts,m8,m9,m10,m11,m13,ru,ss,obj6,obj16,yh,m16,m17,cut,boost,splitCA0,splitFA0,c68]
     ·rcases rev with revA0|revA0
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,fu,obj6,obj16,yh,m17,cut,boost,splitCA0,revA0,c68]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,fu,obj6,obj16,yh,m17,cut,boost,splitCA0,revA0,c68]
  ·simp only[Cp60.supplement63] at cut
   rcases cut with cut|⟨cut,credit,c65,c66,new66,c67b,c68,extra⟩
   ·rcases rev with revA0|revA0
    ·linarith only[ee,za,n0,nv,parts,m9,m10,m11,ru,fu,obj7,obj16,yh,cut,revA0]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,zt,qa,n0,nv,parts,m9,m10,m11,fu,obj7,obj16,yh,cut,revA0,splitCA0]
     ·linarith only[ee,zt,qa,n0,nv,parts,m9,m10,m11,m12,fu,obj7,obj16,yh,cut,revA0,splitCA0]
   ·rcases extra with ⟨alpha64,cut64⟩|⟨alpha64,cut64⟩
    ·rcases rev with revA0|revA0
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,fu,obj13,obj16,yh,u4,revA0,cut,c66]
     ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,fu,obj16,yh,u4,revA0,splitCA0,cut,c66,alpha64,cut64]
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,fu,obj7,obj13,yh,u4,revA0,splitCA0,c66,new66,alpha64,cut64]
    ·rcases rev with revA0|revA0
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,fu,obj13,obj16,yh,u4,revA0,cut,c66]
     ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m15,fu,obj7,yh,u4,revA0,splitCA0,cut,c66,alpha64,cut64]
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m15,fu,ss,obj7,yh,m16,c66,new66,alpha64,cut64,revA0,splitCA0,c68]
  ·rcases alt with u2|u2
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,boost,credit,c64,c65,c67⟩|⟨cut,credit,c65,c68⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases c67 with ⟨c67,c68⟩|c67
      ·linarith only[ee,qa,n0,nv,parts,m8,m9,m10,m11,m13,m15,m26,obj11,yh,m17,u1,cut,boost,splitCA0,c68]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m15,m26,fu,obj3,yh,m17,u1,splitCA0,cut,c67]
     ·linarith only[m11,cut,m12,short46,splitCA1,splitCA0,n1,n0,parts,nv]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,m15,m26,m29,obj11,yh,m17,cut,credit,splitCA0,c68]
     ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m15,ss,obj11,yh,m16,m17,m19,u1,splitCA0,splitCA1,cut]
   ·simp only[Cp60.supplement63] at cut
    rcases cut with ⟨cut,boost,credit,c64,c65,c67⟩|⟨cut,credit,c65,c68⟩
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·rcases c67 with ⟨c67,c68⟩|c67
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m12,m13,m15,m26,obj11,yh,m17,u1,cut,boost,splitCA0,c68]
      ·linarith only[ee,qa,n0,nv,parts,m8,m10,m11,m13,m15,m26,fu,obj3,yh,m17,u1,splitCA0,cut,c67]
     ·linarith only[short46,m11,m12,nv,splitCA1,cut,n1,parts,splitCA0,n0]
    ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
     ·linarith only[ee,qa,n0,nv,parts,m8,m9,m10,m11,m13,m15,m26,m29,obj11,yh,m17,cut,credit,splitCA0,c68]
     ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m15,ss,obj11,yh,m16,m17,m19,u1,splitCA0,splitCA1,cut]
  ·simp only[Cp60.supplement63] at cut
   obtain ⟨cut,c68⟩:=cut
   rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[ee,zt,qa,n0,parts,m6,m10,m11,m12,m13,m15,obj1,obj7,yh,u0,splitCA0,cut]
   ·linarith only[ee,za,qa,n0,parts,y0,m9,m11,m13,ss,obj6,obj8,yh,m16,m17,cut,u0,splitCA0,splitCA1,c68]
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·linarith only[w,m12]
   ·linarith only[w,m9]
  simp only[Cp60.persist63] at cut
  rcases cut with cut|⟨cut,boost,credit,c64,c65,c66,c67,c68⟩|⟨cut,boost,c64,c65,c66,c67⟩|⟨cut,c64,c65,c67⟩
  ·linarith only[bb,cut,fu,m10,m11,m13,m15,m6,n0,n1,nv,nz,parts,short46,za]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·rcases c68 with c68|c68|c68
    ·linarith only[n0,parts,m8,m9,m11,m13,m14,m15,short46,fu,obj17,obj18,m27,p7b,bb,cut,boost,c66,splitCA0,c68]
    ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,fu,obj17,obj19,m27,p7b,bb,c67,splitCA0,c68]
    ·linarith only[ee,n0,n1,nv,parts,m8,m9,m10,m11,m14,m15,m26,short46,fu,obj17,m27,p7b,splitCA0,c68]
   ·rcases poles with polesA0|polesA0
    ·rcases c68 with c68|c68|c68
     ·linarith only[n0,parts,m8,m9,m11,m13,short46,fu,ss,obj17,obj18,m27,p7b,bb,cut,boost,c66,splitCA0,splitCA1,polesA0,c68]
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m26,fu,ss,obj17,obj19,m27,p7b,bb,c67,splitCA0,splitCA1,polesA0,c68]
     ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m26,short46,fu,ss,obj17,m27,m30,p7b,bb,splitCA0,splitCA1,polesA0,c68]
    ·linarith only[n0,n1,nv,parts,m8,m10,m11,m12,m13,m14,m15,fu,obj3,p7b,bb,c65,c66,c67,splitCA0,polesA0]
  ·rcases comp with compA0|compA0
   ·rcases pol with polA0|polA0
    ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,fu,obj6,obj17,obj19,m27,p7b,bb,compA0,polA0,c66]
    ·rcases c67 with ⟨c67,c68⟩|⟨c67,c68⟩
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,m26,short46,fu,ss,obj14,df,p7b,bb,compA0,polA0,c68]
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,fu,ss,obj6,df,p7b,bb,cut,c66,compA0,polA0,c68]
   ·rcases splitF with splitFA0|splitFA0
    ·linarith only[ee,qa,n0,nv,parts,m8,m9,m10,m11,m13,m14,m15,m26,obj6,obj17,obj19,m27,p7b,compA0,splitFA0,c66]
    ·rcases pol with polA0|polA0
     ·rcases c67 with ⟨c67,c68⟩|⟨c67,c68⟩
      ·linarith only[ee,zt,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,fu,obj14,obj17,m27,p7b,bb,compA0,polA0,c68]
      ·linarith only[ee,n0,nv,parts,y0,m8,m9,m11,m13,m14,m15,fu,obj3,obj17,obj19,m27,p7b,bb,compA0,polA0,c66,c67]
     ·rcases poles with polesA0|polesA0
      ·rcases c67 with ⟨c67,c68⟩|⟨c67,c68⟩
       ·linarith only[ee,za,n0,nv,parts,m9,m11,m13,m26,fu,ss,obj14,obj17,m27,p7b,bb,compA0,splitFA0,polA0,polesA0,c68]
       ·linarith only[ee,n0,nv,parts,y0,m9,m11,m13,fu,ss,obj3,obj17,obj19,m27,p7b,bb,compA0,splitFA0,polA0,polesA0,c66,c67]
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,fu,ss,obj13,obj19,df,p7b,bb,compA0,polesA0,cut,c66]
  ·rcases splitC with splitCA0|⟨splitCA0,splitCA1⟩
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,fu,obj13,obj19,m27,m30,paid47,bb,splitCA0,c65,c67]
   ·rcases poles with branch62|branch62;{linarith only[ee,n0,parts,m8,m9,m11,m13,m26,fu,ss,obj13,obj19,m27,m30,paid47,bb,splitCA0,splitCA1,branch62,c65,c67]};{linarith only[ee,qa,n0,parts,m8,m9,m10,m11,m13,m15,obj6,obj13,m30,p7b,bb,splitCA0,splitCA1,branch62,cut,c65]}
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem native_companion_bound6430 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Φn:A.secondPhi B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<325960001+1053*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 292863*1000000≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 295072*1000000≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 275399*1000000≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279222*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280168*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280327*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282147*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 291820*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280367*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 291993*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289951*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 275209*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ) ∨
 295355*1000000≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288177*1000000≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284972*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+139*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285700*1000000≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 290157*1000000≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284226*1000000≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+135*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289106*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+30003*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284144*1000000≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+119*(B6407H16Total.nativeExceptional D:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤ t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2≤ t:=by
  have e:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)≤ pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0≤((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole:=by
  have h:=A.second_phi_infinity B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have degreeBudget:4*dz+2*d₂≤ d₁:=A.second_layer_degree_lower B
 have loss:(1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r):=by
  unfold e E₀
  rw[spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e≤k∨e≤2*a+4*ρ)∧(2*a+4*ρ≤ k∨2*a+4*ρ≤ e):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr locator_structure.2.1)
  have an:=nz _ D.g2_ne_zero
  have rel:E₀=Kd+b:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=spatialDegree_add_le (rel ▸ EN)
  rw[←rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=spatialDegree_add_le (rev ▸ bn')
  rw[←rev,bdeg] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
 have zCap:z≤a:=by
  obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
  have hdn:B6407ScaledShearPullback.denominator (D.gj 2)≠0:=
   fun h=> D.g2_ne_zero (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1≤ a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[←q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=> dep (derivative_of_natDegree_zero z))
  rw[←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
 have den:fo≤d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)≤dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0≤a:=by unfold a;positivity
  have ln:0≤l:=by unfold l;positivity
  have en:0≤ε:=le_max_left _ _
  have v0:0≤(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<325960001+1053*(D.n3:ℤ) at gateI
  have t0:0≤t:=by unfold t;clear * - w0;omega
  clear * - kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.companion_T_degree39 B Rn Tn Φn norm large
 have tr:=Cp60.exactT A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill61:=Cp60.collect61 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill62:=Cp60.collect62 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 obtain ⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,bill67,bill68⟩:=Cp60.collect63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.distance_eq A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay63 c flag active flat pure (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A) (B6407H16Total.nativeExceptional D:ℤ)
   (spatialDegree V) bill bill61 bill62 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill67b cp.vc (by
    intro hv
    have step:=cp.pb hv
    change 2*spatialDegree V≤4*spatialDegree T+max (k-2*(d₁+2*dy)-2*ρ) (2*Cp60.height A) at step
    rw[←fdeg] at step
    clear * - step
    omega) (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
 refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  kcap phiCap fdeg poleBudget degreeBudget comp polar.1 polar.2 rfl
  (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den ru short46 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨A.source_balance48 B bn Pzero,(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
    finite.2.2 Pzero
   linarith only[loss,f]
  ·exact (total.2 Pzero).1
  ·rw[loss]
   simp only[one_mul]
   obtain ⟨aux,row⟩:=(total.2 Pzero).2.2
   have newCost:=plus.1 (cp.same.mpr Pzero)

   generalize c.route=tag at row newCost
   have fresh:=(row true).2
   have aux40:=(row true).1.1
   have add43:=(row true).1.2
   have add45:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=> exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | fourth=>
    left;left;left;left
    refine ⟨newCost,?_⟩
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304+28:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0≤8*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
    exact ⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=> exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | tilt41=>
    left;left
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0≤4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0≤10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (nativeShiftedQuotient s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine ⟨newCost,?_⟩
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤9*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((B6407H16Total.nativeExceptional D:ℤ)+D.n3) at row
    change 0≤6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0≤27*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
    exact ⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine ⟨newCost,?_⟩
    change 0≤6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤12*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
    change 0≤9*(k-4*(D.n3:ℤ))-4*pole+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
    change 0≤6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at fresh
    exact ⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    simp only[Companion32.extra53,ite_true,Companion32.secondCap53,Companion32.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=> exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1≤ a+h:=by
   have hb:=A.first_cross_degree bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.cross_degree_split6438 B bn Pzero
  have odd:d₂≤fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (nativeShiftedQuotient s q r)+2*pole ≤
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[loss,f]
  ·rw[loss]
   exact total.1 Pzero
  ·have split:=A.split_infinity_6434 B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain ⟨route,prod39,paid,paidB⟩:=Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pzero
   rw[loss]
   exact ⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def CrossObjective6430 (D:KerD45Data):Prop:=
 (292863*1000000≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) ∨
 295072*1000000≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) ∨
 275399*1000000≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279222*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280168*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280327*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282147*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 291820*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280367*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (291993*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289951*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 275209*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ) ∨
 295355*1000000≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288177*1000000≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284972*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285700*1000000≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 290157*1000000≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284226*1000000≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289106*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284144*1000000≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 (287844*1000000≤1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) ∨
 288003*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) ∨
 287008*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((narrowSites65 D).card:ℤ)))
theorem eighth_or_paid64 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (h:¬eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):
  CrossObjective6430 D:=by
 unfold CrossObjective6430
 iterate 12 right
 unfold eighthGuard64 at h
 simp only[terminalCoordinates] at h
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast at h ⊢
 linarith only[h]
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<325960001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤315700000+1145*(D.n3:ℤ)):
  CrossObjective6430 D∨(A.secondPhi B=0∧Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)):=by
 by_cases h:A.secondPhi B=0
 ·by_cases e8gate:eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (eighth_or_paid64 A B r e8gate)
  by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inr ⟨h,core_leading48 input h short39 tight42 extra65 e8gate obj⟩
  left
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have hComp:=native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 input.cap input.primitive
  unfold CrossObjective6430
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
section
def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<325960001+1053*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤315700000+1145*(D.n3:ℤ) ∧
  (¬ CrossObjective6430 D)∧A.secondPhi B=0 ∧
  StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
  Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335000)∧D.n0+D.n1≤18600 ∧
  D.n3≤18750∧209657≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤89350+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤341200:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1274*(2*(D.n0:ℤ)+D.n1)≤312583000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤18600:=by exact_mod_cast lo
 have vh:D.n3≤18750:=by exact_mod_cast hi
 have hd:212890≤(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335000)∧D.n0+D.n1≤18600 ∧
  D.n3≤18750∧209657≤(denominator (D.gj 2)).natDegree:=by
 have:=h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤335000)∧D.n0+D.n1≤18600 ∧
  D.n3≤18750∧209657≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open Fourth47
def abTail48 (D:KerD45Data):Prop:=
 1000*cost D+1286*(2*D.n0+D.n1)≤312258000+1210*D.n3 ∧
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<289811000000
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1308*(2*D.n0+D.n1)≤313142000+1197*D.n3∧D.gj 1≠0∧abTail48 D
theorem AbInput47.mu63 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<285700000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
 omega
theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem AbInput47.high49 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem ab_num47 (t n m v d:ℤ)
  (nn:0≤ n) (mn:0≤ m) (vn:0≤ v)
  (h:2097166+11*v≤7*t+8*(n+m))
  (even:t-d+2097166+11*v≤7*t+8*(n+m)) (deg:d≤t)
  (sh:1000*t+1286*(2*n+m)≤312258000+1210*v)
  (width:1000*t+1274*(n+m)≤312583000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<289811000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<290157000000)
  (bonus: ¬ 289951*1000000≤1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2476003*n+1237926*m-1146104*v-72630*d<291820000000)
  (no: ¬ 288003*1000000≤1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m≤352548∧n+m+v≤78697∧v≤33698∧209657≤ d ∧
   t+n+m≤318851+v∧100*t+200*(n+m)≤36705000∧4*t+5*(n+m)≤1057644+d∧7*(t+n+m)≤1420300+3*d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
theorem AbInput47.low65 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  (denominator (D.gj 2)).natDegree≤cost D ∧
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<290157000000:=by
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<290157000000:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem AbInput47.all60 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤352548)∧D.n0+D.n1+D.n3≤78697 ∧
  D.n3≤33698∧209657≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤318851+D.n3 ∧
   100*cost D+200*(D.n0+D.n1)≤36705000 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1057644+(denominator (D.gj 2)).natDegree∧
    7*(cost D+(D.n0+D.n1))≤1420300+3*(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[loc_deg,low_card] at width
 obtain ⟨shB,tail⟩:=tail
 have even:=f.even67
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have nrow: ¬FourthRow47 D:=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 10 right
  right;left
  unfold FourthRow47 at paid
  omega
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<290157000000:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)<291820000000:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 have bonus: ¬ 289951*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width ⊢
 unfold wY at high sh shB lo even adeg width ⊢
 have b:=ab_num47 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤352548)∧D.n0+D.n1≤78697 ∧
  D.n3≤33698∧209657≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤352548)∧D.n0+D.n1≤78697 ∧
  D.n3≤33698∧209657≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem AbInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
   100*cost D+200*(D.n0+D.n1)≤36705000 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1057644+(denominator (D.gj 2)).natDegree∧
    7*(cost D+(D.n0+D.n1))≤1420300+3*(denominator (D.gj 2)).natDegree:=
 h.all60.2.2.2.2.2
