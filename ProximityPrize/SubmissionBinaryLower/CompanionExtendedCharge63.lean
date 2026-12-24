import ProximityPrize.SubmissionBinaryLower.CompanionEightRow63
import ProximityPrize.SubmissionBinaryLower.CompanionHbRow63
import ProximityPrize.SubmissionBinaryLower.CompanionEaRow63
import ProximityPrize.SubmissionBinaryLower.CompanionPbRow63
import ProximityPrize.SubmissionBinaryLower.CompanionHaRow63
import ProximityPrize.SubmissionBinaryLower.CompanionQbRow63
import ProximityPrize.SubmissionBinaryLower.CompanionRow63
set_option Elab.async false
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

def grade63 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .tilt => k-l+2*a+2*d-4*z+7*i+w
 | .eb => 2*k-s+a-d+o+6*i+2*v
 | .four => 3*k-2*s+a+d+z+8*i+v
 | .eight => 5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H
 | .ha => 2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v
 | .hb => 3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v
 | .qa => 2*k+d+z+7*i-2*b+2*T
 | .qb => 2*k-2*s+a+2*d-z+9*i-4*b+4*yy+T+2*v
 | .nq => 23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P
 | .nr => 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | .ea => 4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w
 | .pb => k+a-4*d+2*o-z+4*i-2*T+2*v
 | _ => grade c k l s a d o z i b yy P R H T v w

theorem upgrade63 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (old:0 ≤ grade62 c k l s a d o (a%2) i b yy P R H T v w):
    0 ≤ grade63 c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | nq => exact row63q r p
  | qb => exact row63d r p
  | eight => exact row63l r p
  | hb => exact row63j r p
  | ea => exact row63f r p
  | pb => exact row63b r p
  | ha => exact row63i r p
  | _ => exact old

theorem charge63 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ grade63 c k l s a d o (a%2) i b yy P R H T v w := by
  exact upgrade63 r p (charge62 r p)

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

theorem grade63_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,grade63 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    grade63 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[grade63,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade63_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤grade63 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤grade63 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[grade63,grade] at *<;>omega

def supplement62 (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth => 0≤28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28) ∧ 0≤12*k-8*s+4*a+4*d+4*z+32*p+(B+4*R-4194304+28)
 | .eighth52 => 0≤7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R ∧ 0≤10*k-6*l+3*a+4*d-6*j-11*z+49*p-21*b+2*R+9*v
 | .root41 => 0≤21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3) ∧ 0≤46*k-28*l-20*s+20*a+40*d-20*j-8*z+148*p+74*y-8*R+16*v+37*(u-y+3)  ∧ 0≤12*k-17*s+6*a-d+7*j-11*z+49*p-2*b+22*y-R+2*v+2*(R-524288)+11*(u-y+3) ∨ 0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3) ∧ 0≤2*k-l-s+a-2*z+8*p-2*b+2*y+(u-y+3)
 | .tilt41 => 0≤2*k-2*l+a-z+10*p-b ∧ 0≤k-l+2*a+2*d-4*z+7*p
 | .even => 0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o) ∨ 0≤8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304) ∧ 0≤2*(253*k-254*s+260*a-180*d+234*j+180*z+660*p-240*b+50*y-100*v)+25*(B+4*R-4194304) ∧ 0≤8*k-4*s+4*a-4*d+4*j+24*p+(B+4*R-4194304)
 | .product => 0≤24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)∨0≤3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient => 0≤4*k-3*l-a+13*p-2*R+4*v ∧ 0≤2*k+d+z+7*p-2*b+2*(R-524288) ∨ 0≤2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .logarithm => 0≤k-l+5*p+y

def persist62 (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∧ 0≤12*k-4*l-10*s+a+4*d-z+49*p-8*b+4*P-2*R+(R-524288) ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-8*b+2*P-2*R+(a+h-2*j+4*y) ∧ 0≤332*k-60*l-372*s+88*a+108*d+52*j-88*z+1196*p-192*b+192*y+20*P-32*R+4*(R-524288)+24*(a+h-2*j-4*y) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P

theorem pay62 (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
    (first:0≤grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (snd:0≤grade61 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0≤grade62 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
    (c.zero=true→supplement62 c.route k l s a d j z p b y R v B u e o) ∧
    (c.zero=false→persist62 k l s a d j z p b y R v B h P):=by
  cases c<;>simp only[Tag.zero,Tag.route,Tag.limit,grade62,grade61,grade,Route.cap,
    Bool.true_eq_false,Bool.false_eq_true,supplement62,supplement,persist62,
    false_implies,true_implies,and_true,true_and] at *<;>omega

def supplement63 (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth => 0≤28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28) ∧ 0≤12*k-8*s+4*a+4*d+4*z+32*p+(B+4*R-4194304+28) ∧ (0≤52*k-4*l+20*a-12*z+172*p-32*b+8*R+4*(R-524288)+7*(B+4*R-4194304+28) ∨ 0≤5*k+a+j+16*p+2*y+4*v-(R-524288)+(B+4*R-4194304+28))
 | .eighth52 => 0≤7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R ∧ 0≤10*k-6*l+3*a+4*d-6*j-11*z+49*p-21*b+2*R+9*v ∧ 0≤5*k-6*s+3*a+2*d-10*z+25*p-16*b+2*R+25*v
 | .root41 => 0≤21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3) ∧ 0≤46*k-28*l-20*s+20*a+40*d-20*j-8*z+148*p+74*y-8*R+16*v+37*(u-y+3)  ∧ 0≤12*k-17*s+6*a-d+7*j-11*z+49*p-2*b+22*y-R+2*v+2*(R-524288)+11*(u-y+3) ∧ 0≤2*k-3*s+3*a+8*d-3*j-4*z+8*p+2*y+8*v+(u-y+3) ∧ (0≤4*k-8*s+4*a+2*d+2*j-4*z+17*p-4*b+6*y+R+17*v+3*(u-y+3) ∨ 0≤13*k-26*s+11*a+22*d+2*j-9*z+52*p-2*b+52*y+52*v+26*(u-y+3)) ∨ 0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3) ∧ 0≤2*k-l-s+a-2*z+8*p-2*b+2*y+(u-y+3) ∧ 0≤3*k-5*s+a+6*d-3*z+12*p-4*b+4*y-R+12*v+2*(u-y+3)
 | .tilt41 => 0≤2*k-2*l+a-z+10*p-b ∧ 0≤k-l+2*a+2*d-4*z+7*p
 | .even => 0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o) ∧ 0≤8*k-2*l-8*d+6*j+6*z+24*p-6*b-4*R+24*v+(B+4*R-4194304)+(4*u-4*y+B-2*e+4*o) ∨ 0≤8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304) ∧ 0≤2*(253*k-254*s+260*a-180*d+234*j+180*z+660*p-240*b+50*y-100*v)+25*(B+4*R-4194304) ∧ 0≤8*k-4*s+4*a-4*d+4*j+24*p+(B+4*R-4194304)
 | .product => 0≤24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)∨0≤3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304) ∧ 0≤2*k+2*a-8*d+4*j-2*z+8*p-4*(R-524288)+(B+4*R-4194304)
 | .quotient => 0≤4*k-3*l-a+13*p-2*R+4*v ∧ 0≤2*k+d+z+7*p-2*b+2*(R-524288) ∨ 0≤2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y) ∧ 0≤2*k-2*s+a+2*d-z+9*p-4*b+4*y+(R-524288)+2*(u-y)
 | .logarithm => 0≤k-l+5*p+y

def persist63 (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∧ 0≤12*k-4*l-10*s+a+4*d-z+49*p-8*b+4*P-2*R+(R-524288) ∧
 0≤23*k-9*l-20*s+7*a+5*d+2*j-7*z+89*p-13*b-4*R+5*v+9*P ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-8*b+2*P-2*R+(a+h-2*j+4*y) ∧ 0≤332*k-60*l-372*s+88*a+108*d+52*j-88*z+1196*p-192*b+192*y+20*P-32*R+4*(R-524288)+24*(a+h-2*j-4*y) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P

theorem pay63 (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
    (first:0≤grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (snd:0≤grade61 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0≤grade62 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff63:0≤grade63 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (four63:c=.four→(0≤52*k-4*l+20*a-12*z+172*p-32*b+8*R+4*(R-524288)+7*(B+4*R-4194304+28) ∨ 0≤5*k+a+j+16*p+2*y+4*v-(R-524288)+(B+4*R-4194304+28)))
    (haU63:c=.ha→(0≤4*k-8*s+4*a+2*d+2*j-4*z+17*p-4*b+6*y+R+17*v+3*(m+3) ∨ 0≤13*k-26*s+11*a+22*d+2*j-9*z+52*p-2*b+52*y+52*v+26*(m+3)))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
    (c.zero=true→supplement63 c.route k l s a d j z p b y R v B u e o) ∧
    (c.zero=false→persist63 k l s a d j z p b y R v B h P):=by
  cases c<;>simp only[eq_self,Tag.zero,Tag.route,Tag.limit,grade63,grade62,grade61,grade,Route.cap,
    Bool.true_eq_false,Bool.false_eq_true,supplement63,supplement,persist63,
    false_implies,true_implies,and_true,true_and] at *<;>omega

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
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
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

theorem collect63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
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
    0≤grade63 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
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
    0≤grade63 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact charge63 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=grade63_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact grade63_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
