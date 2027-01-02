import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
def dho(u v w:ℚ):Prop:=u=v/\w<=u\/u=w/\v<=u\/v=w/\u<=v
def ulQ(x:ℕ→ℚ):Prop:=
 dho (x 10) (x 11) (2*x 8+4*x 14) /\
 dho (x 8+x 9-2*x 15+4*((x 18-x 19)/2)) (x 15-2*x 19+4*x 16) (2*(x 17-x 19))
private lemma glj{u v w:E}(f:u≠0)(g:v≠0)(j:w≠0)(h:u+v=w):
 (jO u<=jO v\/jO u<=jO w) /\
 (jO v<=jO u\/jO v<=jO w) /\
 (jO w<=jO u\/jO w<=jO v):=by
 have a:v+w=u:=by rw[<-h,<-add_assoc,add_comm v u,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have b:u+w=v:=by rw[<-h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=ukm (a ▸ f)
 have d:=ukm (b ▸ g)
 have e:=ukm (h ▸ j)
 rw[a] at c
 rw[b] at d
 rw[h] at e
 exact⟨le_max_iff.mp c,le_max_iff.mp d,le_max_iff.mp e⟩
private lemma cKR(a b c:ℤ)(h:(a<=b\/a<=c)/\(b<=a\/b<=c)/\(c<=a\/c<=b)):
 dho a b c:=by
 unfold dho
 push_cast
 rcases(show a=b/\c<=a\/a=c/\b<=a\/b=c/\a<=b by omega) with q|q|q
 ·exact Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩
 ·exact Or.inr (Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
 ·exact Or.inr (Or.inr ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
lemma fx3(data:A.OR B r)(n:aeF A r):
  ulQ (pU A B r):=by
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩:=n
 have On:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero _ (adZ A.lU.abU))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let N:=PE p q r
 let k:=jO N
 let j:=ji q*Uy s q r
 let e:=jO j
 let ε:=max 0 (jO (Ec s)-wY)
 let φ:=jO (Hj (St D))
 let ρ:=jO R
 let d:=jO A.lU.next
 let U:ℤ:=A.lU.den.natDegree
 let S:=jO A.P
 let c:=jO B.next
 let y:=jO (Hj A.lU.next)
 let x:=pU A B r
 have kN:N≠0:=data.bis
 have Q:R≠0:=data.am0
 constructor
 ·have l:=ukT s p0 q r q2 r2
  have EN:j≠0:=mul_ne_zero (adZ qn) l
  let b:=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4
  have m:=adZ (C_ne_zero.mpr ue4.2.1)
  have J:=adZ D.GV
  have V:N+b=j:=(utn s p q r p2 q2 r2 R T norm).symm
  have o:jO b=2*a+4*ρ:=by
   unfold b
   rw[EU (mul_ne_zero m (pow_ne_zero _ J)) (pow_ne_zero _ Q),
    EU m (pow_ne_zero _ J),El J,El Q,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have g:=glj kN (mul_ne_zero (mul_ne_zero m (pow_ne_zero 2 J)) (pow_ne_zero 4 Q)) EN V
  change (k<=jO b\/k<=e)/\(jO b<=k\/jO b<=e)/\(e<=k\/e<=jO b) at g
  rw[o] at g
  have f:=cKR k e (2*a+4*ρ) (by omega)
  push_cast at f
  exact f
 have O:A.P≠0:=by
  intro z
  have u:=A.aIC B
  rw[z] at u
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (adZ data.a2g)) u.symm
 have nn:jF≠0:=by intro I;have:=UZ;rw[I,natDegree_zero] at this;exact(by decide:(0:ℕ)≠2097152) this
 have M:=adZ nn
 have βn:=div_ne_zero (adZ (mul_ne_zero D.GV bn)) M
 change St D≠0 at βn
 have i:jO (St D)=a+h:=by
  unfold St
  rw[ufz (adZ (mul_ne_zero D.GV bn)) M,spatialDegree_algebraMap,
   spatialDegree_algebraMap,natDegree_mul D.GV bn,UZ]
  dsimp only[a,h]
  push_cast
  ring
 have F:St D=A.lU.next^2*ji A.Y:=A.lU.factor
 have W:ji A.Y≠0:=fun I=>βn (by rw[F,I,mul_zero])
 rw[F,EU (pow_ne_zero _ A.lU.next_ne) W,El A.lU.next_ne] at i
 have we:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have H:ji A.G≠0:=fun I=>adZ qn (by rw[we,I,zero_pow (by decide),mul_zero])
 have ge:=congrArg jO we
 rw[spatialDegree_algebraMap,EU A.lU.next_ne (pow_ne_zero _ H),El H] at ge
 have v:=utm bn q qn q2 width On
 have L:=A.cL9 bn width
 have w:φ=d+2*U:=by
  have u:=congrArg jO A.lU.odd_eq
  have dn:=adZ A.lU.abU
  rw[EU A.lU.next_ne (pow_ne_zero _ dn),El dn,spatialDegree_algebraMap] at u
  exact u
 have g:=glj (mul_ne_zero M (pow_ne_zero 2 O)) (mul_ne_zero W (pow_ne_zero 2 L.1))
   (mul_ne_zero A.lU.next_ne (pow_ne_zero 4 H)) A.hJl
 rw[EU M (pow_ne_zero 2 O),EU W (pow_ne_zero 2 L.1),
  EU A.lU.next_ne (pow_ne_zero 4 H),El O,El H,
  El L.1,spatialDegree_algebraMap,UZ,L.2] at g
 change (q.natDegree:ℤ)=1048576+φ at v
 change dho ((a:ℚ)+h-2*d+4*((y-c:ℚ)/2)) ((d:ℚ)-2*c+4*U) (2*((S:ℚ)-c))
 rw[show 4*((y-c:ℚ)/2)=2*((y:ℚ)-c) by ring]
 have tt:=cKR (a+h-2*d+2*(y-c)) (d-2*c+4*U) (2*(S-c)) (by
  dsimp only[S,d,y] at *
  clear*-i v ge g w
  omega)
 push_cast at tt
 exact tt
structure Geo74 (x:ℕ→ℚ):Prop where
 degrees:bcD x
 tr:ulQ x
lemma dsu(a:aeF A r)(zero:A.ag5 B=0):
 Geo74 (pU A B r):=by
 obtain⟨data⟩:=A.u4y B a.p0 a.bn r a.p2 a.q2 a.r2
  a.Tn zero a.norm a.width
 exact⟨u7r data a,fx3 data a⟩
