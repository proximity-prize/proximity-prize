import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
def G1S (u v w:ℚ):Prop:=u=v/\ w<=u \/u=w/\ v<=u \/v=w/\ u<=v
def ulQ (x:ℕ->ℚ):Prop:=
 G1S (x 10) (x 11) (2*x 8+4*x 14)/\
 G1S (x 8+x 9-2*x 15+4*((x 18-x 19)/2)) (x 15-2*x 19+4*x 16) (2*(x 17-x 19))
private theorem K2 {u v w:E} (un:u≠0) (vn:v≠0) (wn:w≠0) (h:u+v=w):
 (Mb u<=Mb v\/Mb u<=Mb w)/\
 (Mb v<=Mb u\/Mb v<=Mb w)/\
 (Mb w<=Mb u\/Mb w<=Mb v):=by
 have a:v+w=u:=by rw[<-h,<-add_assoc,add_comm v u,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have b:u+w=v:=by rw[<-h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have hx:=ukm (a ▸ un)
 have hy:=ukm (b ▸ vn)
 have hz:=ukm (h ▸ wn)
 rw[a] at hx
 rw[b] at hy
 rw[h] at hz
 exact ⟨le_max_iff.mp hx,le_max_iff.mp hy,le_max_iff.mp hz⟩
private theorem FWN (a b c:ℤ) (h:(a<=b\/a<=c)/\(b<=a\/b<=c)/\(c<=a\/c<=b)):
 G1S a b c:=by
 unfold G1S
 push_cast
 rcases (show a=b/\ c<=a \/a=c/\ b<=a \/b=c/\ a<=b by omega) with q|q|q
 .exact Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩
 .exact Or.inr (Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
 .exact Or.inr (Or.inr ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
theorem M7X (data:A.AFC B r) (input:AaX A r):
  ulQ (SV A B r):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩:=input
 have On:ABB (udN D)≠0:=by
  rw[A.Ow.odd_eq]
  exact mul_ne_zero A.Ow.next_ne (pow_ne_zero _ (AXR A.Ow.ASI))
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=Mb Kd
 let AS6:=KT q*ud5 s q r
 let e:=Mb AS6
 let ε:=max 0 (Mb (iV s)-wY)
 let φ:=Mb (ABB (udN D))
 let ρ:=Mb R
 let AHl:=Mb A.Ow.next
 let dy:ℤ:=A.Ow.den.natDegree
 let dp:=Mb A.P
 let AHT:=Mb B.next
 let fo:=Mb (ABB A.Ow.next)
 let x:=SV A B r
 have kN:Kd≠0:=data.CHH
 have Rn:R≠0:=data.A3X
 constructor
 .have FGz:=ukT s p0 q r q2 r2
  have EN:AS6≠0:=mul_ne_zero (AXR qn) FGz
  let b:=KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4
  have cn':=AXR (C_ne_zero.mpr ue4.2.1)
  have an:=AXR D.ucc
  have rel:Kd+b=AS6:=(utn s p q r p2 q2 r2 R T norm).symm
  have Ec8:Mb b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    AAJ,AAJ,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have h₀:=K2 kN (mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)) EN rel
  change (k<=Mb b\/k<=e)/\(Mb b<=k\/Mb b<=e)/\(e<=k\/e<=Mb b) at h₀
  rw[Ec8] at h₀
  have f:=FWN k e (2*a+4*ρ) (by omega)
  push_cast at f
  exact f
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.B07 B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (AXR data.Cpz)) eq.symm
 have nn:LY≠0:=by intro hn;have:=udu;rw[hn,natDegree_zero] at this;exact (by decide:(0:ℕ)≠2097152) this
 have n0:=AXR nn
 have βn:=div_ne_zero (AXR (mul_ne_zero D.ucc bn)) n0
 change udN D≠0 at βn
 have be:Mb (udN D)=a+h:=by
  unfold udN
  rw[ufz (AXR (mul_ne_zero D.ucc bn)) n0,AAJ,
   AAJ,natDegree_mul D.ucc bn,udu]
  dsimp only[a,h]
  push_cast
  ring
 have de:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
 have yn:KT A.Y≠0:=fun hn=>βn (by rw[de,hn,mul_zero])
 rw[de,uc8 (pow_ne_zero _ A.Ow.next_ne) yn,udA A.Ow.next_ne] at be
 have we:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have gn:KT A.G≠0:=fun hn=>AXR qn (by rw[we,hn,zero_pow (by decide),mul_zero])
 have ge:=congrArg Mb we
 rw[AAJ,uc8 A.Ow.next_ne (pow_ne_zero _ gn),udA gn] at ge
 have eqG:=utm bn q qn q2 width On
 have eQ:=A.FWo bn width
 have AY6:φ=AHl+2*dy:=by
  have eq:=congrArg Mb A.Ow.odd_eq
  have dn:=AXR A.Ow.ASI
  rw[uc8 A.Ow.next_ne (pow_ne_zero _ dn),udA dn,AAJ] at eq
  exact eq
 have h₀:=K2 (mul_ne_zero n0 (pow_ne_zero 2 Pn)) (mul_ne_zero yn (pow_ne_zero 2 eQ.1))
   (mul_ne_zero A.Ow.next_ne (pow_ne_zero 4 gn)) A.MxW
 rw[uc8 n0 (pow_ne_zero 2 Pn),uc8 yn (pow_ne_zero 2 eQ.1),
  uc8 A.Ow.next_ne (pow_ne_zero 4 gn),udA Pn,udA gn,
  udA eQ.1,AAJ,udu,eQ.2] at h₀
 change (q.natDegree:ℤ)=1048576+φ at eqG
 change G1S ((a:ℚ)+h-2*AHl+4*((fo-AHT:ℚ)/2)) ((AHl:ℚ)-2*AHT+4*dy) (2*((dp:ℚ)-AHT))
 rw[show 4*((fo-AHT:ℚ)/2)=2*((fo:ℚ)-AHT) by ring]
 have tt:=FWN (a+h-2*AHl+2*(fo-AHT)) (AHl-2*AHT+4*dy) (2*(dp-AHT)) (by
  dsimp only[dp,AHl,fo] at*
  clear * - be eqG ge h₀ AY6
  omega)
 push_cast at tt
 exact tt
structure Geo74 (x:ℕ->ℚ):Prop where
 degrees:DD2 x
 tr:ulQ x
theorem HDM (input:AaX A r) (zero:A.Akq B=0):
 Geo74 (SV A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 exact ⟨u7r data input,M7X data input⟩
end ProximityPrize.SubmissionBinaryLower.ucl
