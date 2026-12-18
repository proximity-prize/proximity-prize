import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.Sphere51Support
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
inductive Mode53 where
 | g | f | p | a | even
 deriving DecidableEq
def Mode53.spec : Mode53 → Spec
 | .g => gSpec45
 | .f => pSpec45
 | .p => ⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
 | .a => ⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
 | .even => gSpec45
def Mode53.zero (m:Mode53) (H t z L xT yT:ℤ) : Prop :=
 match m with
 | .g => Zero45 H t L xT yT
 | .f => ZeroP45 H t L xT yT
 | .even => t=0 ∨ H≤2*t ∨ 2*t≤ -H
 | _ => Zero m.spec H t z L xT yT
def Mode53.far (m:Mode53) (H t G a k r w i xT yT:ℤ) : Prop :=
 match m with
 | .g => Far45 H t yT ∧ (G=H → 4*t=H → 0≤xT)
 | .f => FarP45 H t yT ∧ (t<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)
 | _ => m.spec.low*H+m.spec.penalty*min 0 (4*t)≤yT
def Mode53.main (m:Mode53) (H t G L xT yT:ℤ): Prop :=
 (2*H≤G → m.spec.rest*H≤ yT) ∧
 (G=2*H → 4*t≤9*H ∨ (4*t=10*H ∧ 0≤L) ∨ 11*H≤4*t) ∧
 (G=3*H → 4*t≤15*H ∨ (4*t=16*H ∧ 0≤L ∧ -H≤xT) ∨ 17*H≤4*t) ∧
 (G=H → Main m.spec H t L xT yT) ∧
 (G=H → 7*H≤4*t → (4*t=7*H ∧ -(match m with | .g=>8 | .f=>9 | _=>6)*H≤yT) ∨ 8*H≤4*t)
structure Line53 where
 n : ℤ
 b : ℤ
 v : ℤ
 k : ℤ
 r : ℤ
 e : ℤ
 w : ℤ
 a : ℤ
 c : ℤ
 j : ℤ
 p : ℤ
 t : ℤ
 g : ℤ
 z : ℤ
 l : ℤ
 x : ℤ
 s : ℤ
def Line53.val (d:Line53) (k r e w a G c b v i p T z L xT yT j:ℤ) : ℤ :=
 d.n*(i-b)+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.a*a+d.c*c+d.j*j+d.p*p+d.t*T+
 d.g*G+d.z*z+d.l*L+d.x*xT+d.s*yT
def Line53.price (d:Line53) (k r e w a G c b v i p T u z L xT yT j:ℤ) : ℤ :=
 d.val k (r-u) e (w-u) (a-a%2+2*T-2*u) G c b v i p T z L xT yT j
def Level53 (P H:ℤ) : Prop := if P=2048 then P≤H else H=P
structure Frame53 (k r e w a H G c b v i p T u z L xT:ℤ) : Prop where
 q : Point6435 k r w e v i a H G c L xT
 b0 : 0≤b
 bi : b≤ i
 so : 4*v-3*i+b≤2*k-w
 cz : 0≤z
 hg : H∣G
 hc : c=G-H*((G/H)%2)
 hd : 16∣H
 pay : Reserve53 k r w e v i a G p T u
structure Zero53 (k r e w v i:ℤ) : Prop where
 src : i=1 → e=0
 hw : w≤r+i
 gap : e=1 → w<r
 neg : w<0 → -w≤k
 hv : v=1 → e=0 ∧ 2≤r ∧ w≤0 ∧ (w<0 → 1-w≤k)
structure High53 (k r e w a H G b v i:ℤ) : Prop where
 hi : H≤G
 src : i+v≤e
 hw : r<w
 eq : w=2*G+a-r
 w2 : w≤2*r+i-4*v
 w5 : 5*w≤4*G+4*r-2*e+5*i+2
structure Rules53 (m:Mode53) (P:ℤ) (d:Line53) : Prop where
 zero : ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → m.zero H (k-r+w) z L xT yT →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far : ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r ∨ 2*G+a≤w+r) →
  (4*(k-r+w)≤H ∨ (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w)) →
  m.far H (k-r+w) G a k r w i xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
 near : ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near m.spec G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e
 main : ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → m.main H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
structure EvenRules53 (P:ℤ) (d:Line53) : Prop where
 zero : ∀ {k r e w a H c b v i p T u:ℤ},
  Frame53 k r e w a H 0 c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  Zero53 k r e w v i → Mode53.even.zero H (k-r+w) 0 0 0 0 →
  0≤d.price k r e w a 0 c b v i p T u 0 0 0 0 0
 small : ∀ {k r e w a H G c b v i p T u:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  H≤G → i+v≤e → w≤r+i → 0≤d.price k r e w a G c b v i p T u 0 0 0 0 e
 main : ∀ {k r e w a H G c b v i p T u:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  High53 k r e w a H G b v i → 0≤d.price k r e w a G c b v i p T u 0 0 0 0 e
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
