import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem H9U {D:Mt} (S:Ra D)
  (hn:(D.f1.map KT).eval (iV S)≠0):
  Mb ((D.f1.map KT).eval (iV S))<=
   ((D.Mg:ℤ)-5242874)+4*wY+4*max 0 (Mb (iV S)-wY):=by
 let v:=iV S
 let ε:=max 0 (Mb v-wY)
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 have wf:=D.ARc
 change 5242875<=D.Mg+1 at wf
 have w:(wY:ℤ)=1048575:=by decide
 have A:=D.uh3 2
 have B:=D.uh3 1
 have C:=D.uh3 0
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at A
 change (D.gj 1).natDegree<=D.Mg+1-3145725 at B
 change (D.gj 0).natDegree<=D.Mg+1-1048575 at C
 have va:Mb v<=(wY:ℤ)+ε:=by
  have e:=le_max_right (0:ℤ) (Mb v-wY)
  unfold ε
  omega
 have ep:0<=ε:=le_max_left _ _
 have AlY:a*v^4=0\/Mb (a*v^4)<=t+4*wY+4*ε:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  right
  rw[uc8 (nz _ D.ucc) (pow_ne_zero _ z),udA z]
  rw[AAJ]
  unfold t
  omega
 have A9Z:b*v^2=0\/Mb (b*v^2)<=t+4*wY+4*ε:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  by_cases b0:D.gj 1=0
  .exact Or.inl (by dsimp only[b];rw[b0,map_zero,zero_mul])
  right
  rw[uc8 (nz _ b0) (pow_ne_zero _ z),udA z]
  rw[AAJ]
  unfold t
  omega
 have DAT:c=0\/Mb c<=t+4*wY+4*ε:=by
  right
  dsimp only[c]
  rw[AAJ]
  unfold t
  omega
 have form:(D.f1.map KT).eval (iV S)=a*v^4+b*v^2+c:=by
  rw[(unF S).1]
  simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
 rw[form] at hn ⊢
 exact (M6T AlY A9Z DAT hn).trans (by rw[max_self,max_self])
theorem Jpd {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3)
  (gate:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):
  R≠0/\
  524288+4*(D.n3:ℤ)<=Mb R+Mb (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=KT (D.gj 2)
 let M:=KT LY
 let H:=(D.f1.map KT).eval (iV S)
 let k:=udG p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (Mb (iV S)-wY)
 have aN:=nz _ D.ucc
 have mn:M≠0:=Mn
 have Md:=ue4.2.1
 have md:Ou M=KT (C (LY.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:Ou M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (Ou M)=0:=by rw[md,AKm,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=>div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=H9U S HN
 change Mb H<=t+4194300+4*ε at h
 have hT:=Mr0 S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw
 have hT3:=Mr1 S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw
 change -Mb T+4*(D.n3:ℤ)<=Mb k+3*l at hT3
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have IvJ:=u4z S kN p2 q2 r2
 change Mb k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at IvJ
 have US:Mb k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.ARc
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at A
 change 5242875<=D.Mg+1 at wf
 have Eca:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have dw:=congrArg Mb form
 rw[ufz HN aN,uc8 (pow_ne_zero _ mn) wn,udA mn] at dw
 dsimp only[a,M] at dw
 rw[AAJ,AAJ,udu] at dw
 have dU:Mb U=2097152+4*Mb T:=by
  unfold U
  rw[uc8 mn (pow_ne_zero _ Tn),udA Tn]
  dsimp only[M]
  rw[AAJ,udu]
  rfl
 have dominant (b:Mb U<=Mb w):False:=by
  have Ile:((D.gj 2).natDegree:ℤ)+8388608+4*Mb T<=Mb H:=by omega
  change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at gate
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<=l:=by unfold l;positivity
  clear * - hT3 US h Ile Eca gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have oY:4*Mb R=2097152+4*Mb T:=by
  by_contra h
  have p:Mb (R^4)≠Mb U:=by
   rw[udA Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  .have d:=(usV (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change Mb U<=Mb (R^4+U)
   rw[d]
  .have d:=(usV UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change Mb U<=Mb (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine ⟨Rn,?_⟩
 change 524288+4*(D.n3:ℤ)<=Mb R+Mb k+3*l
 omega
theorem SSq {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Rn:R≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  2*((D.gj 2).natDegree:ℤ)+4*Mb R<=
   max (Mb (udG p q r))
    (Mb (KT q*ud5 S q r)):=by
 let k:=udG p q r
 let u:=KT q*ud5 S q r
 let a:=KT (D.gj 2)
 let lam:=KT (C (LY.coeff 1))
 let b:=lam*a^2*R^4
 have h:u=k+b:=utn S p q r p2 q2 r2 R T norm
 have z:k+u=b:=by rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have an:a≠0:=nz _ D.ucc
 have nn:b≠0:=mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)
 have d:=ukm (z.symm ▸ nn)
 rw[z,uc8 (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
  uc8 ln (pow_ne_zero _ an),udA an,udA Rn] at d
 dsimp only[a,lam] at d
 rw[AAJ,AAJ,natDegree_C] at d
 simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add,k,u] using d
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
local notation (priority := high) "X" => Polynomial.X
universe u
variable {F:Type u} [Field F] [CharP F 2]
local notation "EF" => FractionRing F[X]
local notation "ι" => algebraMap F[X] EF
private theorem uy1 (a:F[X]) (h:a≠0):ι a≠0:=
 fun z=>h ((IsFractionRing.injective F[X] EF) (by simpa using z))
private theorem GS6 (c:F[X]) (hc:c.natDegree=0):
  (X+c^2*X^2:F[X]).natDegree=1\/(X+c^2*X^2:F[X]).natDegree=2:=by
 by_cases z:c=0
 .left
  simp[z,natDegree_X]
 .right
  have d:(c^2*(X:F[X])^2).natDegree=2:=by
   rw[natDegree_mul (pow_ne_zero _ z) (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_pow,hc,natDegree_X]
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[d,natDegree_X];decide),d]
private theorem K2 (c:F[X]) (hc:c.natDegree=0):(X+c^2*X^2:F[X])≠0:=by
 intro z
 have h:=GS6 c hc
 rw[z,natDegree_zero] at h
 omega
private theorem K3 (u v L:EF) (vn:v≠0) (Ln:L≠0)
  (BgV:Mb L=1\/Mb L=2):
  u^4+L*v^4≠0/\
   4*Mb v<=Mb (u^4+L*v^4)/\
   (u=0\/4*Mb u<=Mb (u^4+L*v^4)):=by
 have lv:=mul_ne_zero Ln (pow_ne_zero 4 vn)
 have d:Mb (L*v^4)=Mb L+4*Mb v:=by
  rw[uc8 Ln (pow_ne_zero 4 vn),udA vn]
  omega
 by_cases h:u=0
 .rw[h,zero_pow (by decide),zero_add]
  rcases BgV with h|h<;>exact ⟨lv,by omega,Or.inl rfl⟩
 have uu:=pow_ne_zero 4 h
 have e:Mb (u^4)=4*Mb u:=by rw[udA h];omega
 have K4:Mb (u^4)≠Mb (L*v^4):=by
  rw[d,e]
  rcases BgV with z|z<;>omega
 rcases lt_or_gt_of_ne K4 with small|ZU
 .obtain ⟨n,eq⟩:=usV uu lv small
  exact ⟨n,by omega,Or.inr (by omega)⟩
 .obtain ⟨n,eq⟩:=usV lv uu ZU
  rw[add_comm] at n eq
  exact ⟨n,by omega,Or.inr (by omega)⟩
theorem HC2 (c n d:F[X]) (hc:c.natDegree=0) (dn:d≠0):
  4*max n.natDegree d.natDegree<=(ACN c n d).natDegree:=by
 have e:=K3 (ι n) (ι d) (ι (X+c^2*X^2))
  (uy1 d dn) (uy1 _ (K2 c hc)) (by
   rw[AAJ]
   rcases GS6 c hc with h|h<;>simp[h])
 have form:ι (ACN c n d)=(ι n)^4+ι (X+c^2*X^2)*(ι d)^4:=by
  simp only[ACN,map_add,map_mul,map_pow]
  ring
 have a:=e.2.1
 have b:=e.2.2
 rw[<-form,AAJ,AAJ] at a
 have bd:(4*n.natDegree:ℤ)<=(ACN c n d).natDegree:=by
  rcases b with z|z
  .have nn:n=0:=(IsFractionRing.injective F[X] EF) (by simpa using z)
   rw[nn,natDegree_zero]
   positivity
  .rw[<-form,AAJ,AAJ] at z
   exact z
 obtain h|h:=le_total n.natDegree d.natDegree
 .rw[max_eq_right h]
  exact_mod_cast a
 .rw[max_eq_left h]
  exact_mod_cast bd
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] LY
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem Jrb (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
  Mb A.Ow.next=2*Mb B.next+(ACN (C A.eta) B.num B.den).natDegree:=by
 have nn:=uy1 _ (uic (c:=C A.eta) B.coprime).ne_zero
 have eq:=congrArg Mb B.factor
 rw[uc8 (pow_ne_zero 2 B.next_ne) nn,udA B.next_ne,
  AAJ] at eq
 omega
theorem Skn (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
  4*(max B.num.natDegree B.den.natDegree:ℤ)+2*Mb B.next<=
   Mb A.Ow.next:=by
 have b:=HC2 (C A.eta) B.num B.den (natDegree_C _) B.ASI
 have b':4*(max B.num.natDegree B.den.natDegree:ℤ)<=(ACN (C A.eta) B.num B.den).natDegree:=by
  exact_mod_cast b
 have eq:=A.Jrb B
 omega
noncomputable def Aaa (D:Mt) (s:Ra D):ℤ:=
 let t:=(D.Mg:ℤ)-5242874
 let a:=((D.gj 2).natDegree:ℤ)
 let h:=((D.gj 1).natDegree:ℤ)-2097152
 let e:=max 0 (Mb (iV s)-wY)
 max (t-a-4) (max (4*e-4) (h-a+2*e-2))
private theorem K6 (A:Ym s p q R T) (Tn:T≠0):
  let V:=R^4+KT LY*T^4
  V≠0/\4*Mb T<=Mb V/\
   (R+KT A.nu*T=0\/4*Mb (R+KT A.nu*T)<=Mb V):=by
 let m:=KT LY
 let u:=R+KT A.nu*T
 let L:=(X+(C A.eta)^2*X^2:K[X])
 let γ:=KT (C A.gamma)
 let V:=R^4+m*T^4
 have gn:γ≠0:=uy1 _ (C_ne_zero.mpr A.AoP)
 have Ln:KT L≠0:=uy1 _ (K2 (C A.eta) (natDegree_C _))
 have ld:Mb (γ^4*KT L)=1\/Mb (γ^4*KT L)=2:=by
  rw[uc8 (pow_ne_zero _ gn) Ln,udA gn]
  dsimp only[γ]
  rw[AAJ,natDegree_C,Nat.cast_zero,mul_zero,zero_add,AAJ]
  rcases GS6 (C A.eta) (natDegree_C _) with h|h
  .left;change (L.natDegree:ℤ)=1;exact_mod_cast h
  .right;change (L.natDegree:ℤ)=2;exact_mod_cast h
 have split:V=u^4+(γ^4*KT L)*T^4:=by
  have pre:LY=A.nu^4+(C A.gamma)^4*L:=A.loc
  have eq:m=(KT A.nu)^4+γ^4*KT L:=by
   change KT LY=_
   exact (congrArg KT pre).trans (by simp only[map_add,map_pow,map_mul,γ])
  unfold V u
  have four (x y:E):(x+y)^4=x^4+y^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  rw[four,mul_pow,eq]
  ring
 have sep:=K3 u T (γ^4*KT L) Tn (mul_ne_zero (pow_ne_zero _ gn) Ln) ld
 rw[<-split] at sep
 exact sep
private theorem K5 (V:E) (Vn:V≠0)
  (CRK:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*V):
  Mb V<=Aaa D s-2097152:=by
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 let v:=iV s
 let m:=KT LY
 have An:a≠0:=uy1 _ D.ucc
 have Mn:m≠0:=uy1 _ (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega)
 have form:a*v^4+b*v^2+c=a*(m^3*V):=by
  have e:(D.f1.map KT).eval (iV s)=a*v^4+b*v^2+c:=by
   rw[(unF s).1]
   simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
  rw[e] at CRK
  exact ((div_eq_iff An).1 CRK).trans (mul_comm _ _)
 have non:a*(m^3*V)≠0:=mul_ne_zero An (mul_ne_zero (pow_ne_zero 3 Mn) Vn)
 have dn:a*v^4+b*v^2+c≠0:=fun zero=>non (form.symm.trans zero)
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let ad:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let e:=max 0 (Mb v-wY)
 have K7:Mb v<=1048575+e:=by
  have w:=le_max_right 0 (Mb v-wY)
  change Mb v-1048575<=e at w
  omega
 have pa:a*v^4=0\/Mb (a*v^4)<=ad+4194300+4*e:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  right
  rw[uc8 An (pow_ne_zero _ z),udA z]
  change Mb (KT (D.gj 2))+_<=_
  rw[AAJ]
  omega
 have pb:b*v^2=0\/Mb (b*v^2)<=4194302+h+2*e:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  by_cases z':b=0
  .exact Or.inl (by rw[z',zero_mul])
  right
  rw[uc8 z' (pow_ne_zero _ z),udA z]
  change Mb (KT (D.gj 1))+_<=_
  rw[AAJ]
  unfold h
  omega
 have pc:c=0\/Mb c<=4194300+t:=by
  right
  change Mb (KT (D.gj 0))<=_
  rw[AAJ]
  have Kw:=D.uh3 0
  have lo:=D.ARc
  change (D.gj 0).natDegree<=D.Mg+1-1048575 at Kw
  change 5242875<=D.Mg+1 at lo
  unfold t
  omega
 have upper:=M6T pa pb pc dn
 rw[form,uc8 An (mul_ne_zero (pow_ne_zero _ Mn) Vn),
  uc8 (pow_ne_zero _ Mn) Vn,udA Mn] at upper
 change Mb (KT (D.gj 2))+(3*Mb (KT LY)+Mb V)<=_ at upper
 rw[AAJ,AAJ,udu] at upper
 change ad+(3*2097152+Mb V)<=_ at upper
 unfold Aaa
 change Mb V<=max (t-ad-4) (max (4*e-4) (h-ad+2*e-2))-2097152
 rcases le_max_iff.mp upper with ab|c
 .rcases le_max_iff.mp ab with a|b
  .have q:=le_max_left (4*e-4) (h-ad+2*e-2)
   have q':=le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
   omega
  .have q:=le_max_right (4*e-4) (h-ad+2*e-2)
   have q':=le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
   omega
 .have q:=le_max_left (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
  omega
theorem u2l (A:Ym s p q R T) (Tn:T≠0)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  4*Mb T<=Aaa D s-2097152/\
   (R+KT A.nu*T=0\/4*Mb (R+KT A.nu*T)<=Aaa D s-2097152):=by
 let V:=R^4+KT LY*T^4
 obtain ⟨vn,tc,uc⟩:=A.K6 Tn
 have CRK:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=(KT LY)^3*V:=by
  rw[normal]
  unfold V
  ring
 have vc:=K5 V vn CRK
 exact ⟨tc.trans vc,uc.imp_right (fun b=>b.trans vc)⟩
theorem Skq (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Tn:T≠0) (phi:A.Akq B≠0)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  2097152-Aaa D s-4*(max B.num.natDegree B.den.natDegree:ℤ)<=
   -4*Mb (A.Akq B):=by
 let u:=R+KT A.nu*T
 let d:=KT B.den
 let n:=KT B.num
 let g:=KT (C A.gamma)
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 have pair:=A.u2l Tn normal
 have eq:A.Akq B=d*u+g*n*T:=by
  unfold Akq WT Brl
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*Mb (d*u)<=Aaa D s-2097152+4*dz:=by
  have un:=right_ne_zero_of_mul hn
  rw[uc8 (left_ne_zero_of_mul hn) un]
  change 4*(Mb (KT B.den)+Mb u)<=_
  rw[AAJ]
  have b:=pair.2.resolve_left un
  change 4*Mb u<=Aaa D s-2097152 at b
  have m:(B.den.natDegree:ℤ)<=dz:=le_max_right _ _
  omega
 have second (hn:g*n*T≠0):4*Mb (g*n*T)<=Aaa D s-2097152+4*dz:=by
  have gn':=left_ne_zero_of_mul hn
  rw[uc8 gn' Tn,uc8 (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
  change 4*(Mb (KT (C A.gamma))+Mb (KT B.num)+Mb T)<=_
  rw[AAJ,AAJ,natDegree_C]
  have m:(B.num.natDegree:ℤ)<=dz:=le_max_left _ _
  have b:=pair.1
  omega
 have nn:d*u+g*n*T≠0:=eq ▸ phi
 have b:4*Mb (d*u+g*n*T)<=Aaa D s-2097152+4*dz:=by
  by_cases l:d*u=0
  .rw[l,zero_add]
   exact second (fun r=>nn (by rw[l,r,zero_add]))
  by_cases r:g*n*T=0
  .rw[r,add_zero]
   exact first l
  rcases le_max_iff.mp (ukm nn) with z|z
  .have t:=first l
   omega
  .have t:=second r
   omega
 rw[<-eq] at b
 omega
