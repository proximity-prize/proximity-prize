import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def uADe (u v w:ℚ):Prop := u=v /\ w<=u \/ u=w /\ v<=u \/ v=w /\ u<=v
def ulQ (x:ℕ->ℚ):Prop:=
 uADe (x 10) (x 11) (2*x 8+4*x 14) /\
 uADe (x 8+x 9-2*x 15+4*((x 18-x 19)/2)) (x 15-2*x 19+4*x 16) (2*(x 17-x 19))
private theorem cyc74 {u v w:E} (un:u≠0) (vn:v≠0) (wn:w≠0) (h:u+v=w) :
 (spatialDegree u<=spatialDegree v\/spatialDegree u<=spatialDegree w) /\
 (spatialDegree v<=spatialDegree u\/spatialDegree v<=spatialDegree w) /\
 (spatialDegree w<=spatialDegree u\/spatialDegree w<=spatialDegree v):=by
 have a:v+w=u:=by rw[<-h,<-add_assoc,add_comm v u,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have b:u+w=v:=by rw[<-h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have hx:=ukm (a ▸ un)
 have hy:=ukm (b ▸ vn)
 have hz:=ukm (h ▸ wn)
 rw[a] at hx
 rw[b] at hy
 rw[h] at hz
 exact ⟨le_max_iff.mp hx,le_max_iff.mp hy,le_max_iff.mp hz⟩
private theorem tr74 (a b c:ℤ) (h:(a<=b\/a<=c)/\(b<=a\/b<=c)/\(c<=a\/c<=b)):
 uADe a b c:=by
 unfold uADe
 push_cast
 rcases (show a=b /\ c<=a \/ a=c /\ b<=a \/ b=c /\ a<=b by omega) with q|q|q
 .exact Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩
 .exact Or.inr (Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
 .exact Or.inr (Or.inr ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
theorem uBkx (data:A.TerminalData B r) (input:NativeInputs A r) :
  ulQ (terminalCoordinates A B r):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have On:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 let d₂:=spatialDegree B.next
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let x:=terminalCoordinates A B r
 have kN:Kd≠0:=data.det_ne
 have Rn:R≠0:=data.R_ne
 constructor
 .have nzShift:=ukT s p0 q r q2 r2
  have EN:E₀≠0:=mul_ne_zero (plane_ne qn) nzShift
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=plane_ne (C_ne_zero.mpr ue4.2.1)
  have an:=plane_ne D.ucc
  have rel:Kd+b=E₀:=(utn s p q r p2 q2 r2 R T norm).symm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have h₀:=cyc74 kN (mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)) EN rel
  change (k<=spatialDegree b\/k<=e)/\(spatialDegree b<=k\/spatialDegree b<=e)/\(e<=k\/e<=spatialDegree b) at h₀
  rw[bdeg] at h₀
  have f:=tr74 k e (2*a+4*ρ) (by omega)
  push_cast at f
  exact f
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have nn:Ndom≠0:=by intro hn;have :=udu;rw[hn,natDegree_zero] at this;exact (by decide : (0:ℕ)≠2097152) this
 have n0:=plane_ne nn
 have βn:=div_ne_zero (plane_ne (mul_ne_zero D.ucc bn)) n0
 change udN D≠0 at βn
 have be:spatialDegree (udN D)=a+h:=by
  unfold udN
  rw[ufz (plane_ne (mul_ne_zero D.ucc bn)) n0,spatialDegree_algebraMap,
   spatialDegree_algebraMap,natDegree_mul D.ucc bn,udu]
  dsimp only[a,h]
  push_cast
  ring
 have de:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have yn:planeMap A.Y≠0:=fun hn=>βn (by rw[de,hn,mul_zero])
 rw[de,uc8 (pow_ne_zero _ A.layer.next_ne) yn,udA A.layer.next_ne] at be
 have we:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun hn=>plane_ne qn (by rw[we,hn,zero_pow (by decide),mul_zero])
 have ge:=congrArg spatialDegree we
 rw[spatialDegree_algebraMap,uc8 A.layer.next_ne (pow_ne_zero _ gn),udA gn] at ge
 have eqG:=utm bn q qn q2 width On
 have eQ:=A.uABu bn width
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=plane_ne A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have h₀:=cyc74 (mul_ne_zero n0 (pow_ne_zero 2 Pn)) (mul_ne_zero yn (pow_ne_zero 2 eQ.1))
   (mul_ne_zero A.layer.next_ne (pow_ne_zero 4 gn)) A.uAu6
 rw[uc8 n0 (pow_ne_zero 2 Pn),uc8 yn (pow_ne_zero 2 eQ.1),
  uc8 A.layer.next_ne (pow_ne_zero 4 gn),udA Pn,udA gn,
  udA eQ.1,spatialDegree_algebraMap,udu,eQ.2] at h₀
 change (q.natDegree:ℤ)=1048576+φ at eqG
 change uADe ((a:ℚ)+h-2*d₁+4*((fo-d₂:ℚ)/2)) ((d₁:ℚ)-2*d₂+4*dy) (2*((dp:ℚ)-d₂))
 rw[show 4*((fo-d₂:ℚ)/2)=2*((fo:ℚ)-d₂) by ring]
 have tt:=tr74 (a+h-2*d₁+2*(fo-d₂)) (d₁-2*d₂+4*dy) (2*(dp-d₂)) (by
  dsimp only[dp,d₁,fo] at *
  clear * - be eqG ge h₀ fdeg
  omega)
 push_cast at tt
 exact tt
structure Geo74 (x:ℕ->ℚ):Prop where
 degrees:DegreeRows x
 tr:ulQ x
theorem uAig (input:NativeInputs A r) (zero:A.secondPhi B=0):
 Geo74 (terminalCoordinates A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 exact ⟨u7r data input,uBkx data input⟩
end ProximityPrize.SubmissionBinaryLower.ucl
