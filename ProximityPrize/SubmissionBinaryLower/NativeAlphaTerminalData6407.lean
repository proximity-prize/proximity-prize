import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY lY.kA
open Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma cL9(A:CQ s p q R T)(k:D.gj 1≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  A.Q≠0/\jO A.Q=1048576+jO (Hj A.lU.next):=by
 let M:=ji jF
 let a:=ji (C (jF.coeff 1))
 let f:=A.lU.next
 let u:=Hj f
 have j:u≠0:=A.nextOdd_ne
 have g:f≠0:=A.lU.next_ne
 have m:a≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have l:A.Q^2=a*f+M*u^2:=by
  change rationalDerivative (M*f)=_
  rw[TA]
  change rationalDerivative (ji jF)*f+M*u^2=_
  rw[ufU,ue4.1]
 have t:jO (a*f)=jO f:=by
  rw[EU m g]
  dsimp only[a]
  rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have o:jO (M*u^2)=2097152+2*jO u:=by
  rw[EU Mn (pow_ne_zero _ j),El j]
  rw[spatialDegree_algebraMap,UZ]
  rfl
 have b:=di8 k
 have v:St D=f^2*ji A.Y:=A.lU.factor
 have x:ji A.Y≠0:=nz _ (uic (c:=C A.eta) A.lU.coprime).ne_zero
 rw[v,EU (pow_ne_zero _ g) x,El g,spatialDegree_algebraMap] at b
 have d:=A.l7j k
 change -((D.n0+D.n1:ℕ):ℤ)<=jO u at d
 have w:=D.hWF_lo
 change 5242875<=D.W_F+1 at w
 change D.W_F+1-5242875+2*(D.n0+D.n1)<537681 at width
 have e:jO (a*f)< jO (M*u^2):=by
  rw[t,o]
  omega
 have h:=usV (mul_ne_zero m g) (mul_ne_zero Mn (pow_ne_zero _ j)) e
 have n:A.Q≠0:=fun z=>h.1 (by rw[<-l,z,zero_pow (by decide)])
 have r:=h.2
 rw[<-l,El n,o] at r
 refine⟨n,?_⟩
 change jO A.Q=1048576+jO u
 omega
lemma uln(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (b:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  A.tA B≠0/\(A.tA B).natDegree=524288+B.den.natDegree:=by
 obtain⟨qn,eq⟩:=A.cL9 b width
 have e:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
 have a:A.tA B≠0:=fun z=>qn (by rw[e,z,map_zero,zero_pow (by decide),mul_zero])
 have d:=congrArg jO e
 rw[EU B.next_ne (pow_ne_zero _ (nz _ a)),
  El (nz _ a),spatialDegree_algebraMap] at d
 have c:=congrArg jO B.odd_eq
 rw[EU B.next_ne (pow_ne_zero _ (nz _ B.abU)),
  El (nz _ B.abU),spatialDegree_algebraMap] at c
 exact⟨a,by omega⟩
lemma hR5(A:CQ s p q R T)
  (H:D.gj 1≠0)(o:q≠0)(u:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(M:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  let a:ℤ:=(D.gj 2).natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let S:=jO A.lU.next
  let V:ℤ:=A.lU.den.natDegree
  let i:=jO (Hj A.lU.next)
  let J:=jO (Hj (St D))
  let e:=max 0 (jO (Ec s)-wY)
  let x:=a+jO R+i-S-V
  2*x<=t-2\/4*x<=2*(a+t-J)-e-7:=by
 let a:=ji (D.gj 2)
 let v:=Ec s
 let g:=ji p/ji q
 let γ:=ji (C A.gamma)
 let G:=ji A.G
 let left:=Hj (a*v)
 let right:=Hj (a*g)
 let b:=γ*a*R/(A.lU.next*G)*A.Q
 have W:left=right+b:=(A.cMT o).2
 have j:b=left+right:=by rw[W,add_comm right b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have n:=nz _ D.GV
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have y:G≠0:=by
  have e:ji q=A.lU.next*G^2:=A.lU.wronskian
  intro z
  exact nz _ o (by rw[e,z,zero_pow (by decide),mul_zero])
 obtain⟨Qn,Qd⟩:=A.cL9 H width
 have O:b≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn n) u)
  (mul_ne_zero A.lU.next_ne y)) Qn
 have U:=A.cuo H o M width
 have td:jO b=524288+((D.gj 2).natDegree:ℤ)+jO R+
   jO (Hj A.lU.next)-jO A.lU.next-A.lU.den.natDegree:=by
  unfold b
  rw[EU (div_ne_zero (mul_ne_zero (mul_ne_zero γn n) u)
   (mul_ne_zero A.lU.next_ne y)) Qn,
   ufz (mul_ne_zero (mul_ne_zero γn n) u) (mul_ne_zero A.lU.next_ne y),
   EU (mul_ne_zero γn n) u,EU γn n,
   EU A.lU.next_ne y,Qd]
  dsimp only[γ,a,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,U]
  push_cast
  ring
 have w:(wY:ℤ)=1048575:=by decide
 have P:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero 2 (nz _ A.lU.abU))
 have m (I:left≠0):2*jO left<=(D.W_F:ℤ)-4*wY:=by
  have F:left^2=ji ((D.Pj 2).comp (X^2)):=us8 s 2
  have h:=congrArg jO F
  rw[El I,spatialDegree_algebraMap,ujX] at h
  have f:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.W_F-4*wY at f
  have wf:=D.hWF_lo
  change 5242875<=D.W_F+1 at wf
  omega
 have c (rn:right≠0):p≠0:=fun z=>rn (by
  unfold right g
  rw[z,map_zero,zero_div,mul_zero]
  exact uwc umm)
 have k (rn:right≠0):
   2*jO right<=((D.gj 2).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have L:=c rn
  have d:=u5M (a*g) rn
  unfold g at d
  rw[EU n (div_ne_zero (nz _ L) (nz _ o)),
   ufz (nz _ L) (nz _ o),spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*jO right+1<=((D.gj 2).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have r:(left≠0/\jO b<=jO left) \/
   (right≠0/\jO b<=jO right):=by
  by_cases B:left=0
  ·have rn:right≠0:=fun z=>O (by rw[j,B,z,zero_add])
   exact Or.inr ⟨rn,by rw[j,B,zero_add]⟩
  by_cases N:right=0
  ·exact Or.inl ⟨B,by rw[j,N,add_zero]⟩
  have h:=ukm (j ▸ O)
  rw[<-j] at h
  exact(le_max_iff.mp h).elim (fun h=>Or.inl ⟨B,h⟩) (fun h=>Or.inr ⟨N,h⟩)
 rcases r with ⟨I,h⟩|⟨rn,h⟩
 ·left
  have l:=m I
  omega
 ·right
  have pc:=u2V s 2 0 p (c rn) p2
  change 2*(p.natDegree:ℤ)+max 0 (jO (Ec s)-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
  have qd:=utm H q o M width P
  have rb:=k rn
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
noncomputable def adO (A:CQ s p q R T):E:=
 A.lU.next*ji A.G*A.phi+(ji (C A.gamma))^2*ji (D.gj 2)*R^2
noncomputable def arz (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 ji (C A.gamma)*ji (A.ab7 B)
noncomputable def aeo (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 B.next*A.arz B
noncomputable def apl (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 A.adO/(A.aeo B)^2
noncomputable def bcW (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 ji (A.tA B)/(A.aeo B)^3
structure OR (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)(r:K[X]) where
 direction:E
 direction_ne:direction≠0
 R_eq:R=ji (A.tA B)*direction
 cjo:T=ji B.den*direction
 amv:A.phi=A.arz B*direction
 root_ne:A.adO≠0
 abU:A.aeo B≠0
 secondG_ne:A.tA B≠0
 a2g:A.ab7 B≠0
 det:PE p q r=A.adO^2
 E_eq:ji q*Uy s q r=(A.lU.next*ji A.G*A.phi)^2
 aIC:A.arz B=ji A.G*ji B.den+ji (A.tA B)*ji A.lU.den
 K_eq:A.adO=(ji (C A.gamma))^2*ji (D.gj 2)*(ji (A.tA B))^2*direction^2+
  A.lU.next*ji A.G*A.arz B*direction
 slope_eq:(D.f1.map ji).eval (Ec s)=
  (ji (C A.gamma))^4*ji (D.gj 2)*(ji jF)^3*
   ji (Kr (C A.eta) B.num B.den)*direction^4
noncomputable def OR.S {A:CQ s p q R T}
 {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
 (data:OR A B r):E:=PE p q r*data.direction
lemma u4y(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(O:D.gj 1≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (j:q^2=(D.gj 2*D.gj 1).derivative)(k:r^2=(D.gj 1*D.gj 0).derivative)
  (J:T≠0)(zero:A.ag5 B=0)
  (a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  Nonempty (OR A B r):=by
 obtain⟨U,rr,tt,ph⟩:=A.hHx B zero
 have L:U≠0:=fun e=>J (by rw[tt,e,mul_zero])
 have f:=A.bQE r p0 p2 j k a
 have I:=A.ltJ B zero f
 have t:A.ab7 B≠0:=fun e=>I (by rw[A.aIC B,e,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have u:A.aeo B≠0:=mul_ne_zero B.next_ne
  (mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ t))
 have v:=(A.uln B O width).1
 have o:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have d:ji q*Uy s q r=(A.lU.next*ji A.G*A.phi)^2:=by
  rw[A.bsm r p2 j k a]
  calc
   _=(A.lU.next*(ji A.G)^2)*(A.lU.next*A.phi^2):=
    congrArg (fun S:E=>S*(A.lU.next*A.phi^2)) o
   _=_:=by ring
 have gamma:(ji (C A.gamma))^4=ji (C (jF.coeff 1)):=by
  rw[<-map_pow,<-C_pow,A.gamma_eq]
 have n:=utn s p q r p2 j k R T a
 have c:PE p q r=A.adO^2:=by
  unfold adO
  rw[add_pow_char _ _ 2,<-d,mul_pow,mul_pow,<-pow_mul,<-pow_mul,gamma,n]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have H:A.adO≠0:=fun z=>
  ukF s p q r p2 j k (by rw[c,z,zero_pow (by decide:(2:ℕ)≠0)])
 have ab7:A.arz B=ji A.G*ji B.den+ji (A.tA B)*ji A.lU.den:=by
  unfold arz
  simpa only[map_mul,map_add] using congrArg ji (A.dhN B)
 have l:A.adO=(ji (C A.gamma))^2*ji (D.gj 2)*(ji (A.tA B))^2*U^2+
   A.lU.next*ji A.G*A.arz B*U:=by
  unfold adO
  calc
   _=A.lU.next*ji A.G*(A.arz B*U)+
     ji (C A.gamma)^2*ji (D.gj 2)*(ji (A.tA B)*U)^2:=
    congrArg₂ (fun x y:E=>A.lU.next*ji A.G*x+
     ji (C A.gamma)^2*ji (D.gj 2)*y^2) ph rr
   _=_:=by ring
 let M:=ji jF
 let b:=ji (Kr (C A.eta) B.num B.den)
 let g:=ji (C A.gamma)
 have m:M*(ji B.den)^4=g^4*b+(ji (A.tA B))^4:=by
  have h:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
  simpa only[M,b,g,map_mul,map_add,map_pow] using congrArg ji h
 have w:R^4+M*T^4=g^4*b*U^4:=by
  calc
   _=(ji (A.tA B)*U)^4+M*(ji B.den*U)^4:=
    congrArg₂ (fun x y:E=>x^4+M*y^4) rr tt
   _=_:=by
    linear_combination U^4*m+((ji (A.tA B))^4*U^4)*CharTwo.two_eq_zero (R:=E)
 have N:ji (D.gj 2)≠0:=nz _ D.GV
 have h:=(div_eq_iff N).mp a
 have P:(D.f1.map ji).eval (Ec s)=
   g^4*ji (D.gj 2)*M^3*b*U^4:=by
  calc
   _=(M^3*(R^4+M*T^4))*ji (D.gj 2):=by
    change _=(M^3*(R^4+M*T^4))*_
    rw[h]
    dsimp only[M]
    ring
   _=_:=by rw[w];ring
 exact⟨⟨U,L,rr,tt,ph,H,u,v,t,c,d,ab7,l,P⟩⟩
lemma OR.resultant{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:OR A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative):
  ji D.ResY=(ji (C A.gamma))^4*(ji jF)^11*ji (D.gj 2)*
   ji (Kr (C A.eta) B.num B.den)*data.S^4:=by
 have d:(ji p)^2+ji q*ji r=
   (ji jF)^2*PE p q r:=by
  unfold PE
  rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 exact l2y s (ji p) (ji q) (ji r) (ji jF)
  (PE p q r) ((ji (C A.gamma))^4) (ji (Kr (C A.eta) B.num B.den))
  data.direction (by rw[<-map_pow,p2]) (by rw[<-map_pow,a]) (by rw[<-map_pow,b]) d data.slope_eq
lemma OR.OU{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:OR A B r):
  let V:=A.apl B
  let S:=data.S
  let d:=A.aeo B
  let c:=A.bcW B
  let a:=(ji (C A.gamma))^2*ji (D.gj 2)
  let b:=ji (Kr (C A.eta) B.num B.den)
  V*S*b+ji B.den*(d*V)^4=
   ji B.den*a*c^2*S^2/V+
    (ji (A.tA B)/d)*S*b*ji A.lU.den*B.next*V:=by
 exact b9Q.identity A.adO (PE p q r) data.S
  (A.aeo B) (A.apl B) (A.bcW B) (ji A.G) (ji (A.tA B))
  (ji (Kr (C A.eta) B.num B.den)) data.direction A.lU.next B.next
  (A.arz B) ((ji (C A.gamma))^2*ji (D.gj 2))
  (ji A.lU.den) (ji B.den) data.root_ne data.abU data.det rfl rfl rfl rfl
  B.factor data.aIC data.K_eq
