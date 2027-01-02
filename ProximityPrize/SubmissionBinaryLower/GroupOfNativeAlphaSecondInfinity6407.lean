import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma eb9{D:kA}(S:pX D)
  (k:(D.f1.map ji).eval (Ec S)≠0):
  jO ((D.f1.map ji).eval (Ec S))<=
   ((D.W_F:ℤ)-5242874)+4*wY+4*max 0 (jO (Ec S)-wY):=by
 let v:=Ec S
 let ε:=max 0 (jO v-wY)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 have l:=D.hWF_lo
 change 5242875<=D.W_F+1 at l
 have w:(wY:ℤ)=1048575:=by decide
 have A:=D.uh3 2
 have B:=D.uh3 1
 have C:=D.uh3 0
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at A
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at B
 change (D.gj 0).natDegree<=D.W_F+1-1048575 at C
 have n:jO v<=(wY:ℤ)+ε:=by
  have e:=le_max_right (0:ℤ) (jO v-wY)
  unfold ε
  omega
 have m:0<=ε:=le_max_left _ _
 have f:a*v^4=0\/jO (a*v^4)<=t+4*wY+4*ε:=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  right
  rw[EU (nz _ D.GV) (pow_ne_zero _ z),El z]
  rw[spatialDegree_algebraMap]
  unfold t
  omega
 have g:b*v^2=0\/jO (b*v^2)<=t+4*wY+4*ε:=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  by_cases j:D.gj 1=0
  ·exact Or.inl (by dsimp only[b];rw[j,map_zero,zero_mul])
  right
  rw[EU (nz _ j) (pow_ne_zero _ z),El z]
  rw[spatialDegree_algebraMap]
  unfold t
  omega
 have h:c=0\/jO c<=t+4*wY+4*ε:=by
  right
  dsimp only[c]
  rw[spatialDegree_algebraMap]
  unfold t
  omega
 have d:(D.f1.map ji).eval (Ec S)=a*v^4+b*v^2+c:=by
  rw[(unF S).1]
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
 rw[d] at k ⊢
 exact(hTO f g h k).trans (by rw[max_self,max_self])
lemma ft4{D:kA}(S:pX D)
  (p0:S.P0≠0)(O:D.gj 1≠0)(p q r:K[X])(Q:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (x:q^2=(D.gj 2*D.gj 1).derivative)(y:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(m:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (g:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ)):
  R≠0 /\
  524288+4*(D.n3:ℤ)<=jO R+jO (PE p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=ji (D.gj 2)
 let M:=ji jF
 let H:=(D.f1.map ji).eval (Ec S)
 let k:=PE p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (jO (Ec S)-wY)
 have G:=nz _ D.GV
 have u:M≠0:=Mn
 have W:=ue4.2.1
 have P:rationalDerivative M=ji (C (jF.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have L:rationalDerivative M≠0:=P.symm ▸ nz _ (C_ne_zero.mpr W)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[P,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have B:H≠0:=(u4a (0:K) G u m L mU norm).1
 have N:U≠0:=mul_ne_zero u (pow_ne_zero _ m)
 have f:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=>div_ne_zero B G (by rw[f,z,mul_zero])
 have h:=eb9 S B
 change jO H<=t+4194300+4*ε at h
 have hT:=hBS S p0 O p q r Q p2 x y R T m norm cap
 have o:=hBT S p0 O p q r Q p2 x y R T m norm cap
 change -jO T+4*(D.n3:ℤ)<=jO k+3*l at o
 have kN:k≠0:=ukF S p q r p2 x y
 have j:=u4z S kN p2 x y
 change jO k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at j
 have s:jO k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at A
 change 5242875<=D.W_F+1 at wf
 have n:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have J:=congrArg jO f
 rw[ufz B G,EU (pow_ne_zero _ u) wn,El u] at J
 dsimp only[a,M] at J
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,UZ] at J
 have F:jO U=2097152+4*jO T:=by
  unfold U
  rw[EU u (pow_ne_zero _ m),El m]
  dsimp only[M]
  rw[spatialDegree_algebraMap,UZ]
  rfl
 have c (b:jO U<=jO w):False:=by
  have e:((D.gj 2).natDegree:ℤ)+8388608+4*jO T<=jO H:=by omega
  change 1000*t+1360*l<337685001+1053*(D.n3:ℤ) at g
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<=l:=by unfold l;positivity
  clear*-o s h e n g v0 l0
  omega
 have v:R≠0:=by
  intro z
  apply c
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have V:4*jO R=2097152+4*jO T:=by
  by_contra h
  have p:jO (R^4)≠jO U:=by
   rw[El v,F]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(usV (pow_ne_zero _ v) N left).2
   apply c
   change jO U<=jO (R^4+U)
   rw[d]
  ·have d:=(usV N (pow_ne_zero _ v) right).2
   apply c
   change jO U<=jO (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine⟨v,?_⟩
 change 524288+4*(D.n3:ℤ)<=jO R+jO k+3*l
 omega
lemma l5V{D:kA}(S:pX D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(f:R≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  2*((D.gj 2).natDegree:ℤ)+4*jO R<=
   max (jO (PE p q r))
    (jO (ji q*Uy S q r)):=by
 let k:=PE p q r
 let u:=ji q*Uy S q r
 let a:=ji (D.gj 2)
 let c:=ji (C (jF.coeff 1))
 let b:=c*a^2*R^4
 have h:u=k+b:=utn S p q r p2 l m R T norm
 have z:k+u=b:=by rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have g:c≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have e:a≠0:=nz _ D.GV
 have j:b≠0:=mul_ne_zero (mul_ne_zero g (pow_ne_zero _ e)) (pow_ne_zero _ f)
 have d:=ukm (z.symm ▸ j)
 rw[z,EU (mul_ne_zero g (pow_ne_zero _ e)) (pow_ne_zero _ f),
  EU g (pow_ne_zero _ e),El e,El f] at d
 dsimp only[a,c] at d
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at d
 simpa only[Nat.cast_zero,Nat.cast_ofNat,zero_add,k,u] using d
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
local notation (priority:=high) "X" => Polynomial.X
universe u
variable {F:Type u} [Field F] [CharP F 2]
local notation "EF" => FractionRing F[X]
local notation "ι" => algebraMap F[X] EF
private lemma uy1(a:F[X])(h:a≠0):ι a≠0:=
 fun z=>h ((IsFractionRing.injective F[X] EF) (by simpa using z))
private lemma dxL(c:F[X])(a:c.natDegree=0):
  (X+c^2*X^2:F[X]).natDegree=1\/(X+c^2*X^2:F[X]).natDegree=2:=by
 by_cases z:c=0
 ·left
  simp[z,natDegree_X]
 ·right
  have d:(c^2*(X:F[X])^2).natDegree=2:=by
   rw[natDegree_mul (pow_ne_zero _ z) (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_pow,a,natDegree_X]
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[d,natDegree_X];decide),d]
private lemma hAX(c:F[X])(a:c.natDegree=0):(X+c^2*X^2:F[X])≠0:=by
 intro z
 have h:=dxL c a
 rw[z,natDegree_zero] at h
 omega
private lemma hKL(u v L:EF)(j:v≠0)(k:L≠0)
  (b:jO L=1\/jO L=2):
  u^4+L*v^4≠0 /\
   4*jO v<=jO (u^4+L*v^4) /\
   (u=0\/4*jO u<=jO (u^4+L*v^4)):=by
 have g:=mul_ne_zero k (pow_ne_zero 4 j)
 have d:jO (L*v^4)=jO L+4*jO v:=by
  rw[EU k (pow_ne_zero 4 j),El j]
  omega
 by_cases h:u=0
 ·rw[h,zero_pow (by decide),zero_add]
  rcases b with h|h<;>exact⟨g,by omega,Or.inl rfl⟩
 have l:=pow_ne_zero 4 h
 have e:jO (u^4)=4*jO u:=by rw[El h];omega
 have a:jO (u^4)≠jO (L*v^4):=by
  rw[d,e]
  rcases b with z|z<;>omega
 rcases lt_or_gt_of_ne a with f|c
 ·obtain⟨n,eq⟩:=usV l g f
  exact⟨n,by omega,Or.inr (by omega)⟩
 ·obtain⟨n,eq⟩:=usV g l c
  rw[add_comm] at n eq
  exact⟨n,by omega,Or.inr (by omega)⟩
lemma dsa(c n d:F[X])(g:c.natDegree=0)(k:d≠0):
  4*max n.natDegree d.natDegree<=(Kr c n d).natDegree:=by
 have e:=hKL (ι n) (ι d) (ι (X+c^2*X^2))
  (uy1 d k) (uy1 _ (hAX c g)) (by
   rw[spatialDegree_algebraMap]
   rcases dxL c g with h|h<;>simp[h])
 have f:ι (Kr c n d)=(ι n)^4+ι (X+c^2*X^2)*(ι d)^4:=by
  simp only[Kr,map_add,map_mul,map_pow]
  ring
 have a:=e.2.1
 have b:=e.2.2
 rw[<-f,spatialDegree_algebraMap,spatialDegree_algebraMap] at a
 have j:(4*n.natDegree:ℤ)<=(Kr c n d).natDegree:=by
  rcases b with z|z
  ·have l:n=0:=(IsFractionRing.injective F[X] EF) (by simpa using z)
   rw[l,natDegree_zero]
   positivity
  ·rw[<-f,spatialDegree_algebraMap,spatialDegree_algebraMap] at z
   exact z
 obtain h|h:=le_total n.natDegree d.natDegree
 ·rw[max_eq_right h]
  exact_mod_cast a
 ·rw[max_eq_left h]
  exact_mod_cast j
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma ei2(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
  jO A.lU.next=2*jO B.next+(Kr (C A.eta) B.num B.den).natDegree:=by
 have b:=uy1 _ (uic (c:=C A.eta) B.coprime).ne_zero
 have a:=congrArg jO B.factor
 rw[EU (pow_ne_zero 2 B.next_ne) b,El B.next_ne,
  spatialDegree_algebraMap] at a
 omega
lemma mmf(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
  4*(max B.num.natDegree B.den.natDegree:ℤ)+2*jO B.next<=
   jO A.lU.next:=by
 have b:=dsa (C A.eta) B.num B.den (natDegree_C _) B.abU
 have a:4*(max B.num.natDegree B.den.natDegree:ℤ)<=(Kr (C A.eta) B.num B.den).natDegree:=by
  exact_mod_cast b
 have c:=A.ei2 B
 omega
noncomputable def aea (D:kA)(s:pX D):ℤ:=
 let t:=(D.W_F:ℤ)-5242874
 let a:=((D.gj 2).natDegree:ℤ)
 let h:=((D.gj 1).natDegree:ℤ)-2097152
 let e:=max 0 (jO (Ec s)-wY)
 max (t-a-4) (max (4*e-4) (h-a+2*e-2))
private lemma mhq(A:CQ s p q R T)(f:T≠0):
  let V:=R^4+ji jF*T^4
  V≠0/\4*jO T<=jO V /\
   (R+ji A.nu*T=0\/4*jO (R+ji A.nu*T)<=jO V):=by
 let m:=ji jF
 let u:=R+ji A.nu*T
 let L:=(X+(C A.eta)^2*X^2:K[X])
 let γ:=ji (C A.gamma)
 let V:=R^4+m*T^4
 have c:γ≠0:=uy1 _ (C_ne_zero.mpr A.gamma_ne)
 have e:ji L≠0:=uy1 _ (hAX (C A.eta) (natDegree_C _))
 have j:jO (γ^4*ji L)=1\/jO (γ^4*ji L)=2:=by
  rw[EU (pow_ne_zero _ c) e,El c]
  dsimp only[γ]
  rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,zero_add,spatialDegree_algebraMap]
  rcases dxL (C A.eta) (natDegree_C _) with h|h
  ·left;change (L.natDegree:ℤ)=1;exact_mod_cast h
  ·right;change (L.natDegree:ℤ)=2;exact_mod_cast h
 have split:V=u^4+(γ^4*ji L)*T^4:=by
  have d:jF=A.nu^4+(C A.gamma)^4*L:=A.loc
  have g:m=(ji A.nu)^4+γ^4*ji L:=by
   change ji jF=_
   exact(congrArg ji d).trans (by simp only[map_add,map_pow,map_mul,γ])
  unfold V u
  have a (x y:E):(x+y)^4=x^4+y^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  rw[a,mul_pow,g]
  ring
 have b:=hKL u T (γ^4*ji L) f (mul_ne_zero (pow_ne_zero _ c) e) j
 rw[<-split] at b
 exact b
private lemma mhp(V:E)(n:V≠0)
  (f:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*V):
  jO V<=aea D s-2097152:=by
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 let v:=Ec s
 let m:=ji jF
 have k:a≠0:=uy1 _ D.GV
 have l:m≠0:=uy1 _ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega)
 have j:a*v^4+b*v^2+c=a*(m^3*V):=by
  have e:(D.f1.map ji).eval (Ec s)=a*v^4+b*v^2+c:=by
   rw[(unF s).1]
   simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
  rw[e] at f
  exact((div_eq_iff k).1 f).trans (mul_comm _ _)
 have p:a*(m^3*V)≠0:=mul_ne_zero k (mul_ne_zero (pow_ne_zero 3 l) n)
 have y:a*v^4+b*v^2+c≠0:=fun zero=>p (j.symm.trans zero)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let g:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let e:=max 0 (jO v-wY)
 have r:jO v<=1048575+e:=by
  have w:=le_max_right 0 (jO v-wY)
  change jO v-1048575<=e at w
  omega
 have B:a*v^4=0\/jO (a*v^4)<=g+4194300+4*e:=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  right
  rw[EU k (pow_ne_zero _ z),El z]
  change jO (ji (D.gj 2))+_<=_
  rw[spatialDegree_algebraMap]
  omega
 have C:b*v^2=0\/jO (b*v^2)<=4194302+h+2*e:=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  by_cases u:b=0
  ·exact Or.inl (by rw[u,zero_mul])
  right
  rw[EU u (pow_ne_zero _ z),El z]
  change jO (ji (D.gj 1))+_<=_
  rw[spatialDegree_algebraMap]
  unfold h
  omega
 have G:c=0\/jO c<=4194300+t:=by
  right
  change jO (ji (D.gj 0))<=_
  rw[spatialDegree_algebraMap]
  have o:=D.uh3 0
  have A:=D.hWF_lo
  change (D.gj 0).natDegree<=D.W_F+1-1048575 at o
  change 5242875<=D.W_F+1 at A
  unfold t
  omega
 have d:=hTO B C G y
 rw[j,EU k (mul_ne_zero (pow_ne_zero _ l) n),
  EU (pow_ne_zero _ l) n,El l] at d
 change jO (ji (D.gj 2))+(3*jO (ji jF)+jO V)<=_ at d
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,UZ] at d
 change g+(3*2097152+jO V)<=_ at d
 unfold aea
 change jO V<=max (t-g-4) (max (4*e-4) (h-g+2*e-2))-2097152
 rcases le_max_iff.mp d with x|c
 ·rcases le_max_iff.mp x with a|b
  ·have q:=le_max_left (4*e-4) (h-g+2*e-2)
   have H:=le_max_right (t-g-4) (max (4*e-4) (h-g+2*e-2))
   omega
  ·have q:=le_max_right (4*e-4) (h-g+2*e-2)
   have H:=le_max_right (t-g-4) (max (4*e-4) (h-g+2*e-2))
   omega
 ·have q:=le_max_left (t-g-4) (max (4*e-4) (h-g+2*e-2))
  omega
lemma u2l(A:CQ s p q R T)(e:T≠0)
  (c:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  4*jO T<=aea D s-2097152 /\
   (R+ji A.nu*T=0\/4*jO (R+ji A.nu*T)<=aea D s-2097152):=by
 let V:=R^4+ji jF*T^4
 obtain⟨vn,tc,uc⟩:=A.mhq e
 have a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=(ji jF)^3*V:=by
  rw[c]
  unfold V
  ring
 have d:=mhp V vn a
 exact⟨tc.trans d,uc.imp_right (fun b=>b.trans d)⟩
lemma mmi(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (k:T≠0)(j:A.ag5 B≠0)
  (c:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  2097152-aea D s-4*(max B.num.natDegree B.den.natDegree:ℤ)<=
   -4*jO (A.ag5 B):=by
 let u:=R+ji A.nu*T
 let d:=ji B.den
 let n:=ji B.num
 let g:=ji (C A.gamma)
 let h:ℤ:=max B.num.natDegree B.den.natDegree
 have e:=A.u2l k c
 have o:A.ag5 B=d*u+g*n*T:=by
  unfold ag5 tA aDT
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*jO (d*u)<=aea D s-2097152+4*h:=by
  have w:=right_ne_zero_of_mul hn
  rw[EU (left_ne_zero_of_mul hn) w]
  change 4*(jO (ji B.den)+jO u)<=_
  rw[spatialDegree_algebraMap]
  have b:=e.2.resolve_left w
  change 4*jO u<=aea D s-2097152 at b
  have m:(B.den.natDegree:ℤ)<=h:=le_max_right _ _
  omega
 have a (hn:g*n*T≠0):4*jO (g*n*T)<=aea D s-2097152+4*h:=by
  have f:=left_ne_zero_of_mul hn
  rw[EU f k,EU (left_ne_zero_of_mul f) (right_ne_zero_of_mul f)]
  change 4*(jO (ji (C A.gamma))+jO (ji B.num)+jO T)<=_
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  have m:(B.num.natDegree:ℤ)<=h:=le_max_left _ _
  have b:=e.1
  omega
 have v:d*u+g*n*T≠0:=o ▸ j
 have b:4*jO (d*u+g*n*T)<=aea D s-2097152+4*h:=by
  by_cases l:d*u=0
  ·rw[l,zero_add]
   exact a (fun r=>v (by rw[l,r,zero_add]))
  by_cases r:g*n*T=0
  ·rw[r,add_zero]
   exact first l
  rcases le_max_iff.mp (ukm v) with z|z
  ·have t:=first l
   omega
  ·have t:=a r
   omega
 rw[<-o] at b
 omega
