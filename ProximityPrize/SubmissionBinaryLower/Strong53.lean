import ProximityPrize.SubmissionBinaryLower.D8
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
open H74
local notation "ψ" => (Polynomial.mapRingHom (algebraMap K L))
local notation "μ" => (RingHom.comp (algebraMap K L) emb)
theorem i9N(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^4))(ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  U.natDegree<=4500->Sw (A.tA B) U GA<=4096:=by
 intro U small
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num GA ueg ujv 32768
  (by decide) (Kt emb ueg 5 (by decide) (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hi:S.U.natDegree<=4500:=by omega
 let c:=S.U.natDegree/64
 have eq:c=max a.natDegree S.e.natDegree:=by unfold c;omega
 have cc:max S.e.natDegree a.natDegree<=c:=by omega
 have cp:IsCoprime S.e a:=by
  have d:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at d
  exact(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp d
 apply bound 4096
 by_cases sm:S.U.natDegree<=4096
 ·exact f.witness (f.direct _ sm)
 have st:Step μ (ψ a) (ψ S.e) 8:=by
  have hd (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map _
  intro P Q dp dq av al low high
  exact cancel81 μ (by rw[hd,natDegree_map];omega) (by rw[hd,natDegree_map];omega) (by rw[hd,natDegree_map];omega)
   dp dq ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr f.en) (cp.map ψ) av al low high
 let M:=(32768+17*c+8*S.U.natDegree)/17
 have init:Witness S M:=by
  apply f.drZ (17*c) 8 c 17 _ st _ cc _ (by decide) (by decide)
  all_goals try unfold M
  all_goals unfold c
  all_goals omega
 have j:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 (by decide) (by decide+kernel)
 exact f.ujm sep j init c (2*c) 47 64 4096 cc
   (by unfold M c;omega) (by unfold c;omega) (by decide) (by decide) (by unfold c;omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.DE
end
section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section
section NewGrid
variable {F:Type} [Field F]{S:Source F}{a b p:F[X]}
private theorem nzc(f:Frame S 256 8192 a b p)
  (lo:4096< S.U.natDegree)(hi:S.U.natDegree<4480):
  Pb S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=33:=by omega
 by_cases small:S.e.natDegree=16
 ·by_cases eq:S.U.natDegree=4224
  ·have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain⟨u,v⟩:=f.ae1 rfl step cc
   apply FU u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  ·have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain⟨u,v⟩:=f.ae1 rfl step cc
   apply FU u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
 ·let T:=S.U.natDegree-256*S.e.natDegree
  have low:512<=T:=by unfold T;omega
  have high:T<=4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain⟨u,v⟩:=f.ae1 rfl step cc
  apply FU u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
end NewGrid
structure f4A (H z y m:ℤ):Prop extends dD7 H z y m where
 level16_64:H=16->31000<=y\/192*m<=2097152+67*y
 level64_47:H=64->(y<=8320/\5*m<=8192+3*y)\/65536+z<=8*y
 level32_51:H=32->y<=15744->384*m<=2097152+16*z+131*y
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private theorem k3V(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem iFL(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^4))(ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<4500 \/
    4096*Sw (A.tA B) U GA<=2097152+2131*(U.natDegree:ℤ):=by
 intro U
 rcases dHr A B 4 J e jn en gd ed num GA (by decide) with aIp | small | sharp
 ·rcases fJG A B J e jn en gd ed num GA with high | low | paid
  ·exact Or.inl high
  ·exact False.elim ((not_lt_of_ge aIp) low)
  ·exact Or.inr (Or.inr paid)
 ·exact Or.inr (Or.inl small)
 ·exact Or.inr (Or.inr sharp)
theorem i40(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  f4A ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Sw (A.tA B) U GA):=by
 intro U
 refine⟨cU9 A B j J e jn en gd ed num GA,?_,?_,?_⟩
 ·intro hh
  have h4:j=4:=k3V _ 4 hh
  subst j
  exact lZi A B J e jn en gd ed num GA
 ·intro hh
  have h6:j=6:=k3V _ 6 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree<=8*U.natDegree
  ·exact .inr (by omega)
  have QZ:=(cU9 A B 6 J e jn en gd ed num GA).level64_46 (by decide)
  change ((U.natDegree:ℤ)<=8320/\3*Sw (A.tA B) U GA<=8448+(U.natDegree:ℤ))\/65536+(B.den.natDegree:ℤ)<=8*(U.natDegree:ℤ) at QZ
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree<=4096
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  ·have:=bound _ (f.witness (nzc f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=k3V _ 5 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=8192
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
  let c:=S.e.natDegree+S.U.natDegree/128
  let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
  have q:=f.cPN c (3*c) M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by unfold M;omega) (by omega)
  have:=bound _ (f.witness q)
  unfold M c at this
  omega
end
end
end ProximityPrize.SubmissionBinaryLower.DE
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
section
private theorem nUf(data:A.OR B r)(x:L)(m:ℤ){kind:oY}
 (site:ax8 D x kind)(pr:aaH kind (data.Em x m)):
 let n:=data.Em x m
 0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1->n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  omega
 have loc:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
 have cp:IsCoprime A.G A.lU.den:=by
  obtain⟨u,v,h⟩:=A.lU.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold CQ.G aDT
  calc
   _=u*(iv*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:jF≠0:=by
  intro z
  have h:=Hv.UZ
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (ji jF))=0:=site.aiF.1.trans away
 change 0<ord x (ext (ji A.G)) at ha
 change ord x (ext (ji A.Y))=0
 rw[LD] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.lU.den.map jK).eval x≠0:=by
  intro en
  obtain⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.lU.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(jF.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def u9V(x:ℕ→ℚ)(z db dt back δ:ℚ):Prop:=
 ene x z db δ back \/
 ∃P:ℤ,jY.uwV P/\
  (32<=P/\T60.bEN P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (nJ x) (jH x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23)) /\
  jY.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (nJ x) (jH x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem idl(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (r:K[X])(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:=jH (pU A B r)
 let z:ℚ:=(pU A B r 18-pU A B r 19)/2
 let j:ℚ:=DE.Sw (A.tA B) U GA
 let c:ℚ:=(∑ x∈GA,uf0 5 J x:ℤ)
 y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256):=by
 dsimp only
 rw[<-uqq (A:=A) (B:=B) (r:=r),<-umx (A:=A) (B:=B) (r:=r)]
 have h:=DE.iWn A B J e Jn en df gd ed num GA
 dsimp only at h
 exact_mod_cast h
theorem lLZ(data:A.OR B r)(input:aeF A r)
  (jS OY T₀:K[X])(cn:jS≠0)(pn:OY≠0)(tn:T₀≠0)(as4:um0 data jS OY T₀)
  (j:ℕ)(level:4<=j)(large:32<=((2^j:ℕ):ℤ))
  (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (hpower:bWq data j)(dr74:rationalDerivative (rho data)=0)
  :u9V (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ) jS.natDegree OY.natDegree
   (ujD D jS OY) T₀.natDegree:=by
 right
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (ji (A.tA B))
 let rv:=ext R
 let k:=ext A.adO
 let d:=ext (A.aeo B)
 let y:=ext (A.Rq B)
 let alW:=ji (D.gj 2)
 let db:=ext (ji jS)
 let dt:=ext (ji OY)
 let ds:=ext (ji T₀)
 let GA:Finset L:=((
  ((((HQ g∪HQ rv)∪(HQ k∪HQ d)) ∪
   (HQ y∪(uil D∪ui8 D)))∪HQ (ext alW)) ∪
   ((D.gj 2).map jK).roots.toFinset)∪HQ db)∪(HQ dt∪HQ ds) ∪
   (HQ (ext A.lU.next)∪HQ (T60.ur9 A))
 let joint:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) GA
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:HQ ds⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have dgds:jO ds=T₀.natDegree:=by rw[uec jK _ (adZ tn)];exact spatialDegree_algebraMap _
 have sdb:HQ db⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sdt:HQ dt⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have dgdb:jO db=jS.natDegree:=by rw[uec jK _ (adZ cn)];exact spatialDegree_algebraMap _
 have dgdt:jO dt=OY.natDegree:=by rw[uec jK _ (adZ pn)];exact spatialDegree_algebraMap _
 have sg:HQ g⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sr:HQ rv⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sk:HQ k⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sd:HQ d⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sy:HQ y⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have sa:HQ (ext alW)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext alW)%2
 have osum:(∑ x∈GA,odd x)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV GA (by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,alW]
  rw[LD];omega
 have asum:(∑ x∈GA,ord x (ext alW))=((D.gj 2).natDegree:ℤ):=by
  rw[Fh (ext alW) GA sa,uec jK alW (adZ D.GV)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by exact_mod_cast usT D jS OY GA
 have low:=umP D GA
 have charge:=u09 A B j J e Jn en df gPow dPow GA
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain⟨mn,dz,dy,dc⟩:=ehZ A B input.bn input.width j J e gPow dPow GA
 have aKA:=DE.usJ A B j J e Jn en gPow dPow num43 GA
 have extraFlat71:=DE.eea
   (fun f h y=>DE.ece.eeO (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 GA
 have levels:=(jY.eei j H rfl large).1
 let U:=jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ)(d':jY.jA)(lev:jY.ubJ P H)
   (eligible:jY.oU .even P d')(x:L)(_:x∈GA):
   0<=d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dt) (ord x g)
    (uf0 j J x) (TN D x) (PA D x) (Fb D x)
    (uhB D jS OY x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain⟨kind,Sp⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.alx input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.aij x Sp
  obtain⟨_,ai,av⟩:=Sp.aiF
  let n:=data.Em x m
  change aaH kind n at pr
  have hg:=uk9 j J Jn x
  have hz:=uk9 j e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero->TN D x=0:=by intro h;subst kind;exact up1 Sp
  obtain⟨hh,Cl,_,_⟩:=ayb j level
  have one:=eiT (D:=D) x
  rw[ai] at one
  have one0:0<=TN D x:=by unfold TN;split<;>decide
  have hs:=data.bYq A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.aij x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.aij x Sp jS OY pr
  have ticket:=data.utH input.p2 input.q2 input.r2 jS OY x Sp pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain⟨dz',_,good⟩:=valid
  have val:=(as4 x m kind Sp pr).i79 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh Cl hGdiv hc km dz' lev good (nUf data x m Sp pr)
  simp only[jY.jA.Sp,jY.jA.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=jY.lhf (db:=(jS.natDegree:ℤ)) (dt:=(OY.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=jO R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((sY.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) aKA extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[jY.aNE]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[jY.jA.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh g GA sg,Fh rv GA sr,Fh k GA sk,
    Fh d GA sd,Fh y GA sy,uo9 D input.cap GA sv,
    urE D GA sb,osum,asum,Fh db GA sdb,Fh dt GA sdt,
    Fh ds GA sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at claim
 simp only[pU] at claim
 push_cast at claim
 refine⟨min H 2048,levels,⟨le_min large (by decide),?_⟩,?_⟩
 ·refine⟨?_,?_,?_⟩
  ·intro hp
   have hj:j=5:=by
    have val:H=32:=by omega
    have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
    exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
   subst j
   have sf:HQ (ext A.lU.next)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have st:HQ (T60.ur9 A)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.i8f data input J e Jn en gPow dPow hpower dr74 GA sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine⟨_,_,claim.1,?_,?_,?_,claim.2.2⟩
   simp only[pU] at fees ⊢
   push_cast at fees ⊢
   exact fees
   have fees:=T60.fees81 data input J e Jn en gPow dPow hpower dr74 GA sg sr sk sd sy sv sb sf st asum osum
   replace fees:=Int.cast_nonneg (R:=ℚ) fees
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   simp only[pU] at fees ⊢
   push_cast at fees ⊢
   exact fees
   have hc:=idl A B r J e Jn en df gPow dPow num43 GA
   simp only[pU] at hc ⊢
   push_cast at hc ⊢
   exact hc
  ·intro hp
   have hH:H=64\/H=128\/H=256:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only[H];exact_mod_cast small
    omega
   have sf:HQ (ext A.lU.next)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have st:HQ (T60.ur9 A)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.i8g data input j hj hH J e Jn en gPow dPow hpower dr74 GA sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   have eq:min H 2048=H:=min_eq_left (by omega)
   refine⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[pU] at fees ⊢
   push_cast at fees ⊢
   rw[eq]
   exact fees
  ·intro hp
   have hH:512<=H:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only[H];exact_mod_cast small
    omega
   have sf:HQ (ext A.lU.next)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have st:HQ (T60.ur9 A)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.iy6 data input j hj hH J e Jn en gPow dPow hpower dr74 GA sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[pU] at fees ⊢
   push_cast at fees ⊢
   exact fees
 simp only[pU]
 push_cast
 exact⟨_,_,_,_,claim⟩
section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
theorem iAw{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=96*i-64*b-160*v+50*k+30*r+144*e-46*w+48*(a-a%2)+21*c-6*g+48*D:=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,_,_,hold78⟩:=h
 obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have src1:g=0\/i=0\/e=1:=by clear*-src ii iv vn gn;omega
 have vd:v=0\/v=1:=by omega
 have dlow: -1<=D:=by clear*-loU;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have gl:g=0\/g=16\/(g>=32/\2*g<=3*c):=by clear*-gn gd hc;omega
 have ak:0<=a-a%2:=by omega
 have al:a-1<=a-a%2:=by omega
 have ne:0<=e:=en
 have er0:r-e=2*((r-e)/2):=by clear*-er;omega
 clear*-so vd dlow ak al gl src1 parts ii bi bn vn iv en eu er rn kn av cn km gd cs hc loU zd ord an
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·clear*-gz hw neg three away vd so dlow ak ii bi bn vn iv en eu er rn kn cn km loU zd ord
  rcases vd with v0|v1
  ·omega
  obtain⟨r0,w0,x⟩:=three v1
  omega
 have ve:v=0\/e=1:=vd.imp_right ve0
 clear ve0
 rcases pp with ⟨gr,wr,fw,hs,hi⟩|⟨hw,nd,vr,h,hn,alt⟩|⟨hw,wr,fw,_⟩
 ·clear*-gr wr fw hs hi so ii bi bn vn iv en eu er rn kn cn km gd hc dlow ak al src1 ve gl loU ord zz gp
  rcases gl with hg|hg|hg<;>omega
 ·clear*-hw nd vr h hn alt so ii bi bn vn iv en eu er rn kn cn gd hc dlow ak al src1 ve gl an gp
  rcases gl with hg|hg|hg<;>omega
 ·clear*-av an hw wr fw so ii bi bn vn iv en eu er rn kn cn km gd hc dlow ak al src1 ve gl loU ord zz gp
  rcases gl with hg|hg|hg
  ·omega
  ·rcases le_or_gt u 0 with h|h
   ·omega
   rcases le_or_gt u 1 with h1|h1
   ·omega
   rcases le_or_gt u 2 with h2|h2
   ·lia
   rcases le_or_gt u 3 with h3|h3
   ·rcases le_or_gt r 11 with hr|hr
    ·rcases le_or_gt i 0 with hh|hh<;>omega
    rcases le_or_gt r 12 with hr1|hr1
    ·omega
    rcases le_or_gt r 13 with hr2|hr2<;>omega
   clear*-zz ord hw wr fw ii bi iv bn vn en eu ak al dlow an src1 ve hg h3 cn
   omega
  ·obtain⟨g2,gg⟩:=hg
   have cg:g<=c+16:=by clear*-hc;omega
   have g4:g=32/\c=32\/g=48\/64<=g:=by clear*-gd hc g2;omega
   rcases g4 with ⟨g4,c4⟩|g4|g4
   ·clear*-hw wr fw so ii bi iv bn vn en eu ak al dlow an src1 ve g4 c4
    omega
   ·rcases le_or_gt u 7 with h7|h7
    ·clear*-zz ord hw wr fw so ii bi iv bn vn en eu ak al dlow an src1 ve g4 cg h7
     omega
    rcases le_or_gt u 8 with h8|h8
    ·have dd:0<=D:=by clear*-h7 h8 loU;omega
     clear*-hw wr fw so ii bi iv bn vn en eu ak al dd an src1 ve g4 cg h8 h7 zz ord er
     lia
    clear*-zz ord hw wr fw ii bi iv bn vn en eu ak al dlow an src1 ve g4 cg h8
    omega
   ·clear*-hw wr fw so ii bi iv bn vn en eu ak al dlow an src1 ve g4 cg
    omega
theorem itc{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=46960259*i-8209417*b-68212444*v+20809092*k+13297130*r-4047429*e-15334527*w+844694*(a-a%2)-5578099*g+4929981*c-70249841*db+44624796*D-24929029*ds+621725*H+19743939*(if 0<g then e else 0):=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,b4m,hs80,hold78⟩:=h
 obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear*-ii;dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear*-ii;dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear*-ii;dsimp only[A];omega
 have a0:2*A<=a:=by clear*-ii;dsimp only[A];omega
 have a1:a<=2*A+1:=by clear*-ii;dsimp only[A];omega
 have eqG:g=16*G:=by clear*-gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear*-hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear*-hc;clear*-hc;omega
 have c1:g<=c+16:=by clear*-hc;clear*-hc;omega
 have eqL:k-r+w=8*Lq:=by clear*-km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear*-ii;dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear*-ii;dsimp only[B];omega
 have er0:r-e=2*R:=by clear*-er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear*-ii;dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear*-ii;dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear*-loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear*-pos an
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear*-pos kn
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear*-pos so
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·exact Or.inr (pos dp).1
  ·exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear*-pos gn d0
  by_cases dp:0<ds
  ·by_cases gp:0<g
   ·exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   ·exact Or.inr (Or.inl (by omega))
  ·exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  ·exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear*-src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear*-av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear*-gn gd;clear*-gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear*-gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  ·omega
  ·omega
 have zlo:0<=Zh:=by clear*-en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear*-en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear*-gl;dsimp only[Zh];split<;>omega
 have zz0:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear*-parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  ·refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   ·obtain⟨vr,vl,vn⟩:=three hv;omega
   ·omega
  ·omega
 have gp0:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  ·exact .inl gz
  ·exact .inr (.inl ⟨q,by omega,t,u⟩)
  ·dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  ·exact .inr (.inr (.inr ⟨q,s,t⟩))
 have zz:(g>=16/\i+v<=e)\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  rcases zz0 with EV|sm
  ·refine .inl ⟨EV,?_⟩
   clear*-src1 vz iv EV en
   omega
  ·exact .inr sm
 have gp:g=0\/(w<=r+i/\g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/(w<=r+i/\k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/(w>=r+i+1/\w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(ds>=1\/g<=0\/2*r-w+e-a>=0\/e>=1+i\/5*(8*k-4*w+a+e)+35*e-25-21*i<=H)/\(g=0\/g>=32\/((i>=1\/k<=13\/k>=15\/r<=10\/r>=12\/Lq<=2\/Lq>=4\/g>=32\/40<=H)/\(i>=1\/k<=13\/k>=15\/r<=11\/r>=13\/Lq<=2\/Lq>=4\/g>=32\/30<=H)))):=by
  by_cases close:w<=r+i
  ·rcases gp0 with zero|⟨a1,a2,a3,a4⟩|⟨b1,b2,b3,b4⟩|⟨hw,h1,h2⟩
   ·exact .inl zero
   ·exact .inr (.inl ⟨close,a1,a2,a3,a4⟩)
   ·exact .inr (.inr (.inl ⟨close,b1,b2,b3,b4⟩))
   ·clear*-close hw an iv vn rn
    refine .inr (.inl ⟨close,?_,.inl ?_,.inr ?_,?_⟩)<;>omega
  ·rcases high with small|⟨hw,h1,h2⟩
   ·exact(close small).elim
   refine .inr (.inr (.inr ⟨by omega,hw,h1,h2,?_,?_⟩))
   ·clear*-close hw hold78 iv ii vn eu
    omega
   ·rcases size with zero|ge|large
    ·exact .inl zero
    ·refine .inr (.inr ⟨?_,?_⟩)
     ·clear*-ge hw eqL one ii
      omega
     ·clear*-ge hw eqL two ii
      omega
    ·exact .inr (.inl large.1)
 rw[eqA] at dt ⊢
 change 0<=46960259*i-8209417*b-68212444*v+20809092*k+13297130*r-4047429*e-15334527*w+844694*(2*A)-5578099*g+4929981*c-70249841*db+44624796*D-24929029*ds+621725*H+19743939*Zh
 by_contra! hn
 have hf:46960259*i-8209417*b-68212444*v+20809092*k+13297130*r-4047429*e-15334527*w+844694*(2*A)-5578099*g+4929981*c-70249841*db+44624796*D-24929029*ds+621725*H+19743939*Zh<=-1:=by clear*-hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 ·rcases zz with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
   ·linarith only[hf,q1z0x0,q3z0x0]
   ·rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3,q4z1x4⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3,q4z2x4⟩|⟨q4z3x0,q4z3x1,q4z3x2,q4z3x3,q4z3x4,q4z3x5⟩
    ·linarith only[hf,q1z0x0,q4z0]
    ·rcases IR R (7) with rb0z0x0|rb0z1x0
     ·linarith only[eu,er0,q1z0x0,q4z1x1,rb0z0x0]
     ·rcases size with rb1z0x0|rb1z1x0|⟨rb1z2x0,rb1z2x1⟩
      ·linarith only[q1z0x0,rb1z0x0]
      ·rcases IR k (10) with rb2z0x0|rb2z1x0
       ·rcases vz with rb3z0x0|rb3z1x0|rb3z2x0
        ·linarith only[hf,hp,d0,cn,ii,bn,en,dt,b1,er0,s0,dlow,so2,q0z0,q3z1x1,q4z1x0,rb0z1x0,rb1z1x0,rb3z0x0]
        ·linarith only[rb1z1x0,rb3z1x0]
        ·linarith only[hf,hp,d0,cn,ii,bn,iv,dt,b1,er0,s0,dlow,so2,q0z0,q3z1x1,rb0z1x0,rb1z1x0,rb2z0x0,rb3z2x0]
       ·linarith only[hf,hp,cn,ii,bi,eu,dt,b1,er0,s0,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z1x0,rb0z1x0,rb1z1x0,rb2z1x0]
      ·linarith only[hf,hp,d0,ii,bn,iv,dt,b1,s0,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z1x0,q4z1x1,rb1z2x0,rb1z2x1]
    ·rcases q4z2x4 with q5z0|q5z1
     ·linarith only[hf,ii,bn,vn,rn,hp,dt,d0,nlo,c1,s0,af,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z2x1,q5z0]
     ·rcases size with q7z0|q7z1
      ·linarith only[hf,q1z0x0,q7z0]
      ·rcases q7z1 with q9z0|⟨q9z1x0,q9z1x1⟩
       ·rcases IR N (0) with q10z0|q10z1
        ·linarith only[hf,hp,cn,bi,bn,eu,so,dt,s0,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z2x1,q4z2x2,q5z1,q10z0]
        ·rcases q4z2x3 with rb0z0x0|rb0z1x0
         ·linarith only[hf,hp,d0,cn,ii,bn,rn,nlo,dt,s0,so2,q0z0,q1z0x1,q3z1x1,q4z2x1,q9z0,q10z1,rb0z0x0]
         ·linarith only[hf,hp,cn,bi,bn,eu,so,nlo,dt,s0,so2,q0z0,q1z0x1,q3z1x1,q4z2x1,q9z0,q10z1,rb0z1x0]
       ·linarith only[hf,hp,d0,bi,bn,eu,rn,nlo,dt,s0,so2,q0z0,q1z0x1,q3z1x1,q4z2x1,q5z1,q9z1x0,q9z1x1]
    ·rcases IR B (0) with q5z0|q5z1
     ·linarith only[hf,bn,vn,iv,so,an,eqL,b1,q1z0x0,q4z3x0,q4z3x1,q5z0]
     ·rcases IR r (10) with q6z0|q6z1
      ·linarith only[hf,vn,iv,an,q1z0x0,q4z3x1,q4z3x2,q6z0]
      ·rcases IR Lq (2) with q7z0|q7z1
       ·rcases IR R (5) with q8z0|q8z1
        ·linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q1z0x0,q4z3x1,q7z0,q8z0]
        ·rcases IR w (19) with q9z0|q9z1
         ·rcases av1 with q10z0|q10z1
          ·rcases IR R (6) with q11z0|q11z1
           ·linarith only[hf,hp,an,cn,ii,bi,dt,a0,eqL,b0,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z0]
           ·linarith only[hf,hp,ii,bi,en,dt,c1,eqL,b0,er0,s0,dlow,af,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z1]
          ·rcases vz with rb0z0x0|rb0z1x0|rb0z2x0
           ·linarith only[hf,hp,ii,bi,dt,a0,c1,eqL,b0,dlow,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q10z1,rb0z0x0]
           ·linarith only[q1z0x0,rb0z1x0]
           ·rcases IR N (-1) with rb1z0x0|rb1z1x0
            ·linarith only[nhi,dlow,q5z1,q7z0,rb1z0x0]
            ·rcases IR R (6) with rb2z0x0|rb2z1x0
             ·linarith only[er0,q1z0x0,q4z3x1,q9z0,q10z1,rb0z2x0,rb2z0x0]
             ·linarith only[hf,hp,ii,bi,iv,nlo,dt,a0,c1,eqL,b0,er0,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q10z1,rb0z2x0,rb1z1x0,rb2z1x0]
         ·rcases size with q10z0|q10z1
          ·linarith only[hf,q1z0x0,q10z0]
          ·rcases q10z1 with q11z0|⟨q11z1x0,q11z1x1⟩
           ·rcases IR A (0) with q13z0|q13z1
            ·rcases IR i (0) with q14z0|q14z1
             ·linarith only[hf,bn,vn,so,a1,eqL,q4z3x1,q7z0,q9z1,q11z0,q13z0,q14z0]
             ·linarith only[hf,hp,cn,bi,vn,dt,a1,eqL,b0,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q8z1,q11z0,q13z0,q14z1]
            ·linarith only[hf,bn,vn,en,cn,hp,d0,eqL,s0,dlow,so2,q0z0,q1z0x1,q3z1x1,q5z1,q7z0,q9z1,q11z0,q13z1]
           ·linarith only[hf,bn,vn,iv,so,an,eqL,q4z3x0,q4z3x1,q7z0,q11z1x0]
       ·rcases size with q8z0|q8z1
        ·linarith only[hf,q1z0x0,q8z0]
        ·rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
         ·rcases q4z3x5 with q11z0|q11z1|⟨q11z2x0,q11z2x1⟩
          ·linarith only[hf,q1z0x0,q11z0]
          ·linarith only[hf,q9z0,q11z1]
          ·rcases sh with q12z0|q12z1|q12z2|q12z3
           ·rcases av1 with q13z0|q13z1
            ·rcases IR k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases IR R (5) with q15z0|q15z1
              ·rcases IR Lq (3) with q16z0|q16z1
               ·rcases IR i (0) with q19z0|q19z1
                ·rcases IR w (21) with q20z0|q20z1
                 ·rcases q11z2x0 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8
                  ·linarith only[hf,q19z0,q21z0]
                  ·linarith only[hf,eqL,q6z1,q7z1,q20z0,q21z1]
                  ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q4z3x1,q15z0,q16z0,q21z2]
                  ·linarith only[hf,q6z1,q21z3]
                  ·linarith only[hf,eu,er0,q15z0,q21z4]
                  ·linarith only[hf,q7z1,q21z5]
                  ·linarith only[hf,q16z0,q21z6]
                  ·linarith only[hf,q9z0,q21z7]
                  ·linarith only[hf,an,cn,ii,bi,dt,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q6z1,q7z1,q12z0,q13z0,q15z0,q20z0,q21z8]
                 ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q20z1]
                ·linarith only[hf,hp,cn,bi,dt,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q6z1,q9z0,q12z0,q13z0,q14z1,q15z0,q16z0,q19z1]
               ·linarith only[hf,hp,cn,ii,bi,dt,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x3,q6z1,q9z0,q12z0,q13z0,q15z0,q16z1]
              ·rcases IR Lq (3) with q16z0|q16z1
               ·rcases IR R (6) with q17z0|q17z1
                ·rcases IR A (0) with q18z0|q18z1
                 ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z0]
                 ·rcases IR w (22) with q19z0|q19z1
                  ·rcases q11z2x1 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8
                   ·linarith only[hf,hp,cn,bi,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z1,q19z0,q20z0]
                   ·linarith only[hf,en,eqL,er0,q7z1,q15z1,q19z0,q20z1]
                   ·linarith only[hf,hp,cn,ii,bi,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q12z0,q13z0,q16z0,q17z0,q18z1,q20z2]
                   ·linarith only[hf,en,er0,q15z1,q20z3]
                   ·linarith only[hf,hp,cn,ii,bi,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z0,q18z1,q19z0,q20z4]
                   ·linarith only[hf,q7z1,q20z5]
                   ·linarith only[hf,q16z0,q20z6]
                   ·linarith only[hf,q9z0,q20z7]
                   ·linarith only[hf,cn,ii,bi,en,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z1,q19z0,q20z8]
                  ·rcases IR i (0) with q20z0|q20z1
                   ·rcases IR A (1) with q21z0|q21z1
                    ·linarith only[hf,a1,er0,q4z3x1,q4z3x3,q9z0,q17z0,q19z1,q20z0,q21z0]
                    ·rcases IR w (23) with q22z0|q22z1
                     ·rcases hs80 with new0b0|new0b1|new0b2|new0b3|new0b4|new0b5|new0b6|new0b7|new0b8|new0b9
                      ·linarith only[hf,q12z0,new0b0]
                      ·linarith only[hf,q1z0x0,new0b1]
                      ·linarith only[hf,eu,er0,q17z0,q19z1,new0b2]
                      ·linarith only[hf,q4z3x1,new0b3]
                      ·linarith only[hf,q4z3x1,new0b4]
                      ·linarith only[hf,a0,er0,q1z0x0,q4z3x1,q4z3x3,q17z0,q20z0,q21z1,new0b5]
                      ·linarith only[hf,q20z0,new0b6]
                      ·linarith only[hf,a0,q21z1,new0b7]
                      ·linarith only[hf,eu,er0,q4z3x1,q9z0,q17z0,q19z1,new0b8]
                      ·linarith only[hf,cn,ii,bi,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q7z1,q12z0,q13z0,q17z0,q21z1,q22z0,new0b9]
                     ·linarith only[hf,eu,er0,q4z3x3,q9z0,q17z0,q20z0,q22z1]
                   ·rcases q4z3x4 with rb0z0x0|rb0z1x0|rb0z2x0|rb0z3x0|rb0z4x0
                    ·linarith only[q12z0,rb0z0x0]
                    ·linarith only[q9z0,rb0z1x0]
                    ·linarith only[hf,hp,cn,bi,a1,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q20z1,rb0z2x0]
                    ·linarith only[eu,q20z1,rb0z3x0]
                    ·linarith only[hf,cn,bi,a1,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q12z0,q13z0,q14z1,q16z0,q17z0,q20z1,rb0z4x0]
                ·rcases q4z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                 ·linarith only[hf,q12z0,q18z0]
                 ·linarith only[hf,q1z0x0,q18z1]
                 ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z2]
                 ·linarith only[hf,hp,cn,ii,bi,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z3]
                 ·rcases IR w (24) with q19z0|q19z1
                  ·linarith only[hf,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z4,q19z0]
                  ·linarith only[hf,cn,bi,en,a1,eqL,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q12z0,q13z0,q18z4,q19z1]
               ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q9z0,q12z0,q13z0,q15z1,q16z1]
            ·rcases IR v (0) with q15z0|q15z1
             ·rcases IR R (5) with q16z0|q16z1
              ·rcases IR i (0) with q17z0|q17z1
               ·linarith only[hf,eu,er0,q1z0x0,q4z3x1,q4z3x3,q13z1,q16z0,q17z0]
               ·linarith only[hf,hp,cn,bi,dt,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q6z1,q7z1,q9z0,q12z0,q13z1,q15z0,q17z1]
              ·linarith only[hf,hp,cn,ii,bi,en,dt,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z1]
             ·rcases IR R (5) with rb0z0x0|rb0z1x0
              ·linarith only[iv,eu,er0,q4z3x1,q4z3x2,q9z0,q13z1,q15z1,rb0z0x0]
              ·linarith only[hf,hp,cn,ii,bi,dt,eqL,b1,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q7z1,q9z0,q12z0,q13z1,q15z1,rb0z1x0]
           ·linarith only[hf,q4z3x0,q12z1]
           ·linarith only[hf,hp,d0,cn,ii,bn,eu,a1,b1,s0,dlow,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q12z2]
           ·rcases IR S (0) with q13z0|q13z1
            ·rcases IR k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases IR R (6) with q15z0|q15z1
              ·rcases IR Lq (3) with q17z0|q17z1
               ·rcases IR ds (0) with q18z0|q18z1
                ·rcases IR i (0) with q19z0|q19z1
                 ·rcases IR R (5) with q20z0|q20z1
                  ·rcases av1 with q21z0|q21z1
                   ·rcases IR w (21) with q22z0|q22z1
                    ·rcases q11z2x0 with q23z0|q23z1|q23z2|q23z3|q23z4|q23z5|q23z6|q23z7|q23z8
                     ·linarith only[hf,q19z0,q23z0]
                     ·linarith only[hf,eqL,q6z1,q7z1,q22z0,q23z1]
                     ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q4z3x1,q17z0,q20z0,q23z2]
                     ·linarith only[hf,q6z1,q23z3]
                     ·linarith only[hf,eu,er0,q20z0,q23z4]
                     ·linarith only[hf,q7z1,q23z5]
                     ·linarith only[hf,q17z0,q23z6]
                     ·linarith only[hf,q9z0,q23z7]
                     ·linarith only[hf,an,cn,ii,bi,dt,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q6z1,q7z1,q18z0,q20z0,q21z0,q22z0,q23z8]
                    ·linarith only[hf,eu,er0,q4z3x3,q9z0,q19z0,q20z0,q22z1]
                   ·linarith only[hf,eu,er0,q1z0x0,q4z3x1,q4z3x3,q19z0,q20z0,q21z1]
                  ·rcases IR w (23) with q21z0|q21z1
                   ·rcases av1 with q22z0|q22z1
                    ·rcases IR A (1) with q23z0|q23z1
                     ·rcases q11z2x1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8
                      ·linarith only[hf,q19z0,q24z0]
                      ·linarith only[hf,vn,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q19z0,q20z1,q24z1]
                      ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q15z0,q17z0,q18z0,q22z0,q24z2]
                      ·linarith only[hf,en,er0,q20z1,q24z3]
                      ·linarith only[hf,hp,cn,ii,bi,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z0,q18z0,q22z0,q23z0,q24z4]
                      ·linarith only[hf,q7z1,q24z5]
                      ·linarith only[hf,q17z0,q24z6]
                      ·linarith only[hf,q9z0,q24z7]
                      ·rcases IR e (0) with q25z0|q25z1
                       ·rcases IR A (0) with q26z0|q26z1
                        ·linarith only[hf,cn,ii,bi,a1,eqL,er0,dlow,zlo,q0z0,q1z0x1,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q24z8,q25z0,q26z0]
                        ·rcases IR w (22) with q27z0|q27z1
                         ·linarith only[hf,cn,ii,bi,a0,eqL,er0,dlow,zlo,q0z0,q1z0x1,q4z3x1,q5z1,q7z1,q18z0,q20z1,q24z8,q25z0,q26z1,q27z0]
                         ·linarith only[hf,er0,q4z3x3,q9z0,q15z0,q19z0,q25z0,q27z1]
                       ·linarith only[hf,cn,ii,bi,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q22z0,q23z0,q24z8,q25z1]
                     ·rcases hs80 with new0b0|new0b1|new0b2|new0b3|new0b4|new0b5|new0b6|new0b7|new0b8|new0b9
                      ·linarith only[hf,q18z0,new0b0]
                      ·linarith only[hf,q1z0x0,new0b1]
                      ·linarith only[hf,eu,a0,er0,q1z0x0,q4z3x1,q15z0,q23z1,new0b2]
                      ·linarith only[hf,q4z3x1,new0b3]
                      ·linarith only[hf,q4z3x1,new0b4]
                      ·linarith only[hf,a0,er0,q1z0x0,q4z3x1,q4z3x3,q15z0,q19z0,q23z1,new0b5]
                      ·linarith only[hf,q19z0,new0b6]
                      ·linarith only[hf,a0,q23z1,new0b7]
                      ·linarith only[hf,eu,a0,er0,q1z0x0,q4z3x1,q15z0,q23z1,new0b8]
                      ·linarith only[hf,cn,ii,bi,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q7z1,q15z0,q18z0,q21z0,q22z0,q23z1,new0b9]
                    ·linarith only[hf,hp,cn,ii,bi,en,dt,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q22z1]
                   ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q21z1]
                 ·rcases q4z3x4 with rb0z0x0|rb0z1x0|rb0z2x0|rb0z3x0|rb0z4x0
                  ·linarith only[q18z0,rb0z0x0]
                  ·linarith only[q9z0,rb0z1x0]
                  ·linarith only[hf,hp,cn,bi,eu,a1,eqL,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q14z1,q17z0,q18z0,q19z1,rb0z2x0]
                  ·linarith only[eu,q19z1,rb0z3x0]
                  ·linarith only[hf,cn,bi,eu,a1,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q14z1,q15z0,q17z0,q18z0,q19z1,rb0z4x0]
                ·linarith only[hf,vn,iv,eu,er0,af,q1z0x0,q4z3x1,q12z3,q13z0,q15z0,q18z1]
               ·linarith only[hf,hp,cn,ii,bi,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q4z3x3,q9z0,q12z3,q13z0,q15z0,q17z1]
              ·rcases av1 with q16z0|q16z1
               ·rcases IR Lq (3) with q17z0|q17z1
                ·rcases IR A (4) with q19z0|q19z1
                 ·rcases IR R (7) with q20z0|q20z1
                  ·rcases IR A (2) with q21z0|q21z1
                   ·rcases b4m with new0b0|⟨new0b1x0,new0b1x1⟩
                    ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z1,q16z0,q21z0,new0b0]
                    ·linarith only[hf,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z3,q13z0,q15z1,q16z0,q21z0,new0b1x0]
                   ·rcases IR ds (0) with q22z0|q22z1
                    ·rcases IR k (13) with q23z0|q23z1
                     ·linarith only[hf,vn,iv,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q15z1,q23z0]
                     ·rcases q4z3x4 with q24z0|q24z1|q24z2|q24z3|q24z4
                      ·linarith only[hf,q22z0,q24z0]
                      ·linarith only[hf,q1z0x0,q24z1]
                      ·linarith only[hf,hp,cn,ii,bi,a0,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z1,q16z0,q21z1,q22z0,q24z2]
                      ·linarith only[hf,hp,cn,ii,bi,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q15z1,q16z0,q22z0,q24z3]
                      ·linarith only[hf,cn,ii,bi,en,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q16z0,q17z0,q20z0,q21z1,q22z0,q23z1,q24z4]
                    ·linarith only[hf,hp,cn,ii,bi,eu,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z3,q13z0,q16z0,q20z0,q21z1,q22z1]
                  ·rcases b4m with new0b0|⟨new0b1x0,new0b1x1⟩
                   ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q16z0,q19z0,q20z1,new0b0]
                   ·linarith only[hf,cn,ii,bi,en,a1,eqL,er0,s1,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q13z0,q16z0,q19z0,q20z1,new0b1x0]
                 ·rcases IR k (14) with q20z0|q20z1
                  ·rcases q4z3x4 with q21z0|q21z1|q21z2|q21z3|q21z4
                   ·rcases b4m with new0b0|⟨new0b1x0,new0b1x1⟩
                    ·linarith only[hf,q21z0,new0b0]
                    ·linarith only[hf,bn,vn,cn,eqL,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z3,q13z0,q19z1,q20z0,q21z0,new0b1x1]
                   ·linarith only[hf,q1z0x0,q21z1]
                   ·linarith only[hf,eu,a0,eqL,q4z3x1,q7z1,q9z0,q19z1,q20z0,q21z2]
                   ·linarith only[hf,eu,a0,eqL,q4z3x1,q4z3x3,q7z1,q9z0,q19z1,q20z0,q21z3]
                   ·linarith only[hf,cn,bi,en,a0,eqL,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q13z0,q16z0,q19z1,q21z4]
                  ·rcases b4m with new0b0|⟨new0b1x0,new0b1x1⟩
                   ·linarith only[hf,hp,cn,ii,bi,en,so,a1,eqL,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q16z0,q17z0,q20z1,new0b0]
                   ·linarith only[hf,ii,bn,en,cn,eqL,s1,dlow,so2,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q13z0,q16z0,q17z0,q19z1,q20z1,new0b1x1]
                ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q9z0,q12z3,q13z0,q15z1,q16z0,q17z1]
               ·linarith only[hf,hp,cn,ii,bi,en,dt,eqL,b1,er0,dlow,af,q0z0,q1z0x1,q3z1x1,q4z3x1,q7z1,q9z0,q13z0,q15z1,q16z1]
            ·rcases IR A (5) with sp0|sp0
             ·rcases b4m with rb0z0x0|⟨rb0z1x0,rb0z1x1⟩
              ·linarith only[s0,q13z1,rb0z0x0]
              ·rcases av1 with rb1z0x0|rb1z1x0
               ·linarith only[hf,hp,cn,ii,bi,en,a1,eqL,b1,s0,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z3,q13z1,sp0,rb1z0x0]
               ·linarith only[dt,a0,s0,q13z1,rb1z1x0]
             ·rcases b4m with rb0z0x0|⟨rb0z1x0,rb0z1x1⟩
              ·linarith only[s0,q13z1,rb0z0x0]
              ·rcases av1 with rb1z0x0|rb1z1x0
               ·linarith only[hf,hp,cn,ii,bn,en,eqL,b1,s0,dlow,so2,q0z0,q3z1x1,q7z1,q9z0,q12z3,q13z1,sp0,rb1z0x0]
               ·linarith only[a0,sp0,rb1z1x0]
         ·rcases IR S (0) with q10z0|q10z1
          ·rcases IR C (0) with q11z0|q11z1
           ·linarith only[hf,eqC,q9z1x0,q9z1x1,q11z0]
           ·rcases IR G (2) with q12z0|q12z1
            ·linarith only[hf,hp,ii,bn,en,so,dt,eqG,eqC,b1,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q10z0,q11z1,q12z0]
            ·rcases IR B (3) with q13z0|q13z1
             ·linarith only[hf,hp,d0,ii,bn,en,so,dt,eqG,eqC,eqL,b1,dlow,af,q0z0,q1z0x1,q3z1x1,q4z3x1,q10z0,q11z1,q12z1,q13z0]
             ·rcases IR Lq (8) with q14z0|q14z1
              ·linarith only[hf,hp,d0,ii,bn,en,dt,eqL,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q9z1x1,q10z0,q13z1,q14z0]
              ·rcases IR C (1) with q15z0|q15z1
               ·linarith only[hf,hp,ii,bi,eu,a1,eqC,eqL,b1,s1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q4z3x3,q9z1x1,q10z0,q14z1,q15z0]
               ·linarith only[hf,hp,ii,bn,en,so,dt,eqC,c1,b1,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q10z0,q15z1]
          ·linarith only[hf,hp,ii,bn,eu,dt,b1,s0,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q9z1x0,q9z1x1,q10z1]
  ·rcases matchZ with ⟨q2z0x0,q2z0x1⟩|⟨q2z1x0,q2z1x1⟩
   ·rcases IR R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases IR Lq (-1) with q4z0|q4z1
     ·rcases q1z1x1 with rb0z0x0|rb0z1x0
      ·linarith only[hf,hp,d0,cn,bn,iv,eu,kn,dt,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z0x0,q4z0,rb0z0x0]
      ·linarith only[hf,hp,d0,cn,ii,bn,iv,eu,dt,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z0x0,q4z0,rb0z1x0]
     ·rcases IR B (-1) with q5z0|q5z1
      ·linarith only[hf,b1,q4z1,q5z0]
      ·rcases IR e (0) with q6z0|q6z1
       ·rcases q1z1x2 with q7z0|⟨q7z1x0,q7z1x1,q7z1x2⟩
        ·linarith only[hf,hp,d0,cn,ii,bi,rn,dt,eqL,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q6z0,q7z0]
        ·linarith only[hf,hp,d0,cn,ii,bi,iv,dt,eqL,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z0,q7z1x0,q7z1x1]
       ·rcases IR R (0) with q7z0|q7z1
        ·rcases q1z1x2 with q8z0|⟨q8z1x0,q8z1x1,q8z1x2⟩
         ·rcases IR Lq (0) with q9z0|q9z1
          ·rcases IR S (0) with q11z0|q11z1
           ·rcases IR w (0) with q12z0|q12z1
            ·linarith only[hf,hp,cn,ii,bi,dt,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q12z0]
            ·rcases IR i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,eqL,er0,q7z0,q9z0,q12z1,q13z0]
             ·rcases IR w (1) with q14z0|q14z1
              ·linarith only[hf,hp,cn,bi,dt,eqL,er0,dlow,so2,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q13z1,q14z0]
              ·linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q7z0,q9z0,q14z1]
           ·linarith only[hf,hp,cn,ii,bi,eu,dt,eqL,er0,s0,dlow,det,zlo,q0z0,q2z0x0,q5z1,q7z0,q8z0,q9z0,q11z1]
          ·linarith only[hf,hp,cn,ii,bi,eu,dt,eqL,b1,er0,s0,dlow,det,zlo,q0z0,q1z1x0,q2z0x0,q7z0,q8z0,q9z1]
         ·linarith only[hf,eu,er0,q7z0,q8z1x0]
        ·rcases IR Lq (0) with q8z0|q8z1
         ·linarith only[hf,hp,d0,cn,ii,bn,iv,dt,eqL,er0,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z1,q7z1,q8z0]
         ·rcases b4m with rb0z0x0|⟨rb0z1x0,rb0z1x1⟩
          ·linarith only[hf,hp,cn,ii,bi,iv,eu,so,dt,eqL,b1,dlow,zlo,q0z0,q1z1x0,q2z0x0,q8z1,rb0z0x0]
          ·rcases av1 with rb1z0x0|rb1z1x0
           ·linarith only[hf,hp,cn,ii,bi,eu,dt,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q1z1x0,q2z0x0,q8z1,rb1z0x0]
           ·linarith only[hf,cn,bn,iv,eu,dt,a0,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q8z1,rb0z1x0,rb0z1x1,rb1z1x0]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,q2z1x0,q3z0]
    ·rcases q1z1x2 with rb0z0x0|⟨rb0z1x0,rb0z1x1,rb0z1x2⟩
     ·linarith only[hf,hp,d0,ii,bn,en,dt,c1,b1,s0,dlow,so2,q0z0,q1z1x0,q2z1x0,q2z1x1,q3z1x1,rb0z0x0]
     ·linarith only[hf,hp,d0,ii,bn,iv,en,dt,c1,b1,s0,dlow,so2,q0z0,q2z1x0,q2z1x1,q3z1x1,rb0z1x1]
    ·rcases q3z2x4 with q4z0|q4z1
     ·linarith only[hf,hp,d0,ii,bn,iv,en,rn,so,nlo,dt,c1,s0,af,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z0]
     ·rcases IR N (0) with q5z0|q5z1
      ·linarith only[hf,hp,bi,bn,iv,en,so,dt,c1,s0,so2,q0z0,q2z1x0,q2z1x1,q3z2x1,q3z2x2,q4z1,q5z0]
      ·rcases IR G (1) with q6z0|q6z1
       ·rcases q1z1x2 with rb0z0x0|⟨rb0z1x0,rb0z1x1,rb0z1x2⟩
        ·linarith only[hf,hp,d0,cn,ii,bn,en,rn,nlo,dt,eqG,s0,so2,q0z0,q2z1x1,q3z2x1,q5z1,q6z0,rb0z0x0]
        ·linarith only[hf,hp,d0,cn,ii,bn,iv,en,nlo,dt,eqG,s0,so2,q0z0,q2z1x1,q3z2x1,q5z1,q6z0,rb0z1x0]
       ·linarith only[hf,hp,d0,bi,bn,iv,en,rn,nlo,dt,eqG,c1,s0,so2,q0z0,q2z1x1,q3z2x1,q4z1,q6z1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases IR B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,hp,d0,cn,ii,bi,dt,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q1z1]
theorem fQV{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=999996*i-305624*b-1071292*v+582440*k+295693*r-572509*e-417552*w+96723*(a-a%2)+126329*c-112905*g+903269*D-797909*db-1015028*ds+949734*(if 0<g then e else 0):=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,_,_,hold78⟩:=h
 obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear*-ii;dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear*-ii;dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear*-ii;dsimp only[A];omega
 have a0:2*A<=a:=by clear*-ii;dsimp only[A];omega
 have a1:a<=2*A+1:=by clear*-ii;dsimp only[A];omega
 have eqG:g=16*G:=by clear*-gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear*-hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear*-hc;clear*-hc;omega
 have c1:g<=c+16:=by clear*-hc;clear*-hc;omega
 have eqL:k-r+w=8*Lq:=by clear*-km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear*-ii;dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear*-ii;dsimp only[B];omega
 have er0:r-e=2*R:=by clear*-er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear*-ii;dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear*-ii;dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear*-loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear*-pos an
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear*-pos kn
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear*-pos so
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·exact Or.inr (pos dp).1
  ·exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear*-pos gn d0
  by_cases dp:0<ds
  ·by_cases gp:0<g
   ·exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   ·exact Or.inr (Or.inl (by omega))
  ·exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  ·exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear*-src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear*-av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear*-gn gd;clear*-gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear*-gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  ·omega
  ·omega
 have zlo:0<=Zh:=by clear*-en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear*-en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear*-gl;dsimp only[Zh];split<;>omega
 have zz0:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear*-parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  ·refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   ·obtain⟨vr,vl,vn⟩:=three hv;omega
   ·omega
  ·omega
 have gp0:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  ·exact .inl gz
  ·exact .inr (.inl ⟨q,by omega,t,u⟩)
  ·dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  ·exact .inr (.inr (.inr ⟨q,s,t⟩))
 have zz:(g>=16/\i+v<=e)\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  rcases zz0 with EV|sm
  ·refine .inl ⟨EV,?_⟩
   clear*-src1 vz iv EV en
   omega
  ·exact .inr sm
 have gp:g=0\/(w<=r+i/\g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/(w<=r+i/\k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/(w>=r+i+1/\w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(ds>=1\/g<=0\/2*r-w+e-a>=0\/e>=1+i\/5*(8*k-4*w+a+e)+35*e-25-21*i<=H)/\(g=0\/g>=32\/((i>=1\/k<=13\/k>=15\/r<=10\/r>=12\/Lq<=2\/Lq>=4\/g>=32\/40<=H)/\(i>=1\/k<=13\/k>=15\/r<=11\/r>=13\/Lq<=2\/Lq>=4\/g>=32\/30<=H)))):=by
  by_cases close:w<=r+i
  ·rcases gp0 with zero|⟨a1,a2,a3,a4⟩|⟨b1,b2,b3,b4⟩|⟨hw,h1,h2⟩
   ·exact .inl zero
   ·exact .inr (.inl ⟨close,a1,a2,a3,a4⟩)
   ·exact .inr (.inr (.inl ⟨close,b1,b2,b3,b4⟩))
   ·clear*-close hw an iv vn rn
    refine .inr (.inl ⟨close,?_,.inl ?_,.inr ?_,?_⟩)<;>omega
  ·rcases high with small|⟨hw,h1,h2⟩
   ·exact(close small).elim
   refine .inr (.inr (.inr ⟨by omega,hw,h1,h2,?_,?_⟩))
   ·clear*-close hw hold78 iv ii vn eu
    omega
   ·rcases size with zero|ge|large
    ·exact .inl zero
    ·refine .inr (.inr ⟨?_,?_⟩)
     ·clear*-ge hw eqL one ii
      omega
     ·clear*-ge hw eqL two ii
      omega
    ·exact .inr (.inl large.1)
 rw[eqA] at dt ⊢
 change 0<=999996*i-305624*b-1071292*v+582440*k+295693*r-572509*e-417552*w+96723*(2*A)+126329*c-112905*g+903269*D-797909*db-1015028*ds+949734*(Zh)
 by_contra! hn
 have hf:999996*i-305624*b-1071292*v+582440*k+295693*r-572509*e-417552*w+96723*(2*A)+126329*c-112905*g+903269*D-797909*db-1015028*ds+949734*(Zh)<=-1:=by clear*-hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 ·rcases zz with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  ·rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3,q2z1x4⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3,q2z2x4⟩|⟨q2z3x0,q2z3x1,q2z3x2,q2z3x3,q2z3x4,q2z3x5⟩
   ·linarith only[hf,q1z0x0,q2z0]
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·linarith only[hf,q1z0x0,q3z0x0]
    ·linarith only[hf,dt,bi,vn,so,cn,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q1z0x1,q2z1x0,q2z1x1,q3z1x0,q3z1x1]
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·linarith only[hf,q1z0x0,q3z0x0]
    ·rcases q2z2x4 with q4z0|q4z1
     ·linarith only[hf,dt,d0,bn,vn,iv,rn,cn,nlo,a0,s0,so2,zlo,q0z0,q1z0x0,q2z2x1,q3z1x0,q3z1x1,q4z0]
     ·rcases IR N (0) with q5z0|q5z1
      ·linarith only[hf,dt,d0,bn,vn,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q2z2x1,q3z1x0,q3z1x1,q4z1,q5z0]
      ·linarith only[hf,dt,d0,ii,bn,vn,rn,cn,nlo,c1,s0,so2,zlo,q0z0,q2z2x1,q3z1x1,q5z1]
   ·rcases IR B (0) with q3z0|q3z1
    ·linarith only[hf,bn,vn,iv,so,an,eqL,b1,q1z0x0,q2z3x0,q2z3x1,q3z0]
    ·rcases matchZ with ⟨q4z0x0,q4z0x1⟩|⟨q4z1x0,q4z1x1⟩
     ·linarith only[hf,q1z0x0,q4z0x0]
     ·rcases size with q5z0|q5z1
      ·linarith only[hf,q1z0x0,q4z1x0,q5z0]
      ·rcases IR r (10) with q6z0|q6z1
       ·linarith only[hf,dt,d0,vn,eu,a0,q1z0x0,q1z0x1,q2z3x1,q2z3x2,q4z1x0,q6z0]
       ·rcases q5z1 with q9z0|⟨q9z1x0,q9z1x1⟩
        ·rcases IR B (1) with q11z0|q11z1
         ·rcases sh with q12z0|q12z1|q12z2|q12z3
          ·rcases IR Lq (2) with q14z0|q14z1
           ·rcases IR r (12) with q15z0|q15z1
            ·linarith only[hf,bn,vn,iv,so,an,eqL,q1z0x0,q2z3x1,q4z1x0,q14z0,q15z0]
            ·rcases IR i (0) with q16z0|q16z1
             ·rcases IR k (9) with q17z0|q17z1
              ·linarith only[hf,dt,bn,vn,so,an,cn,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q12z0,q16z0,q17z0]
              ·rcases vz with q18z0|q18z1|q18z2
               ·rcases IR e (0) with q19z0|q19z1
                ·rcases IR R (6) with q20z0|q20z1
                 ·linarith only[hf,er0,q15z1,q19z0,q20z0]
                 ·rcases IR A (0) with q21z0|q21z1
                  ·linarith only[hf,ii,bi,en,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q17z1,q18z0,q20z1,q21z0]
                  ·linarith only[hf,ii,bn,vn,en,so,cn,eqL,er0,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q20z1,q21z1]
                ·linarith only[hf,dt,ii,vn,so,cn,eqL,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q17z1,q19z1]
               ·linarith only[hf,q1z0x0,q4z1x0,q18z1]
               ·linarith only[hf,dt,ii,vn,so,cn,eqL,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q17z1,q18z2]
             ·linarith only[hf,dt,vn,so,cn,a1,eqL,dlow,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q16z1]
           ·rcases IR k (12) with q15z0|q15z1
            ·linarith only[hf,vn,eu,eqL,q1z0x1,q2z3x3,q6z1,q9z0,q14z1,q15z0]
            ·rcases IR R (5) with q16z0|q16z1
             ·rcases IR w (21) with q17z0|q17z1
              ·linarith only[hf,dt,ii,bi,cn,eqL,er0,dlow,q0z0,q2z3x2,q3z1,q4z1x1,q6z1,q9z0,q12z0,q14z1,q16z0,q17z0]
              ·rcases IR i (0) with q18z0|q18z1
               ·linarith only[hf,eu,er0,q2z3x3,q9z0,q16z0,q17z1,q18z0]
               ·linarith only[hf,bi,iv,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x1,q4z1x1,q6z1,q9z0,q11z0,q12z0,q15z1,q16z0,q18z1]
             ·rcases IR N (-1) with q17z0|q17z1
              ·rcases av1 with q18z0|q18z1
               ·rcases IR A (1) with q19z0|q19z1
                ·rcases IR A (0) with q21z0|q21z1
                 ·linarith only[hf,ii,bi,vn,cn,a1,eqL,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q14z1,q16z1,q21z0]
                 ·rcases IR w (22) with q22z0|q22z1
                  ·linarith only[hf,ii,bi,cn,eqL,er0,dlow,zlo,zhi,q0z0,q3z1,q9z0,q12z0,q14z1,q16z1,q18z0,q21z1,q22z0]
                  ·linarith only[hf,vn,a1,er0,q1z0x1,q2z3x1,q2z3x3,q9z0,q16z1,q19z0,q22z1]
                ·rcases IR w (23) with q20z0|q20z1
                 ·linarith only[hf,ii,bi,cn,nhi,a0,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q12z0,q17z0,q18z0,q19z1,q20z0]
                 ·rcases src1 with q21z0|q21z1|q21z2
                  ·linarith only[hf,q1z0x0,q4z1x0,q21z0]
                  ·rcases IR k (13) with q22z0|q22z1
                   ·linarith only[hf,nhi,eqL,dlow,zlo,zhi,q2z3x3,q3z1,q9z0,q17z0,q20z1,q21z1,q22z0]
                   ·linarith only[hf,ii,bi,cn,a1,eqL,b1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q12z0,q18z0,q20z1,q22z1]
                  ·linarith only[hf,bi,cn,nhi,a1,eqL,dlow,q0z0,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q12z0,q15z1,q17z0,q18z0,q20z1,q21z2]
               ·linarith only[hf,ii,bi,cn,nhi,a1,eqL,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q3z1,q9z0,q12z0,q16z1,q17z0,q18z1]
              ·linarith only[hf,ii,bi,eu,cn,nlo,a1,eqL,er0,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q12z0,q14z1,q16z1,q17z1]
          ·linarith only[hf,q2z3x0,q12z1]
          ·linarith only[hf,dt,bn,vn,iv,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q4z1x0,q4z1x1,q11z0,q12z2]
          ·rcases IR S (0) with q13z0|q13z1
           ·rcases IR Lq (2) with q14z0|q14z1
            ·rcases IR r (12) with q15z0|q15z1
             ·linarith only[hf,bn,vn,iv,so,an,eqL,q1z0x0,q2z3x1,q4z1x0,q14z0,q15z0]
             ·rcases IR R (6) with q16z0|q16z1
              ·rcases IR i (0) with q17z0|q17z1
               ·rcases IR w (19) with q18z0|q18z1
                ·linarith only[hf,dt,ii,bi,so,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q14z0,q15z1,q16z0,q18z0]
                ·linarith only[hf,bn,vn,eu,so,eqL,er0,q14z0,q16z0,q17z0,q18z1]
               ·linarith only[hf,dt,d0,vn,cn,a1,eqL,er0,dlow,so2,q0z0,q2z3x1,q3z1,q4z1x1,q9z0,q13z0,q14z0,q15z1,q16z0,q17z1]
              ·rcases IR A (0) with q17z0|q17z1
               ·linarith only[hf,dt,ii,bi,cn,a1,eqL,er0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q13z0,q16z1,q17z0]
               ·linarith only[hf,d0,ii,bn,vn,cn,eqL,er0,dlow,so2,zlo,q0z0,q3z1,q4z1x1,q9z0,q13z0,q14z0,q16z1,q17z1]
            ·rcases IR A (2) with q15z0|q15z1
             ·rcases IR R (6) with q16z0|q16z1
              ·rcases IR ds (0) with q17z0|q17z1
               ·rcases IR v (0) with q18z0|q18z1
                ·rcases IR A (0) with q19z0|q19z1
                 ·rcases IR R (5) with q20z0|q20z1
                  ·rcases IR w (21) with q21z0|q21z1
                   ·linarith only[hf,dt,ii,bi,cn,eqL,er0,dlow,q0z0,q3z1,q4z1x1,q6z1,q9z0,q14z1,q17z0,q18z0,q20z0,q21z0]
                   ·rcases IR i (0) with q22z0|q22z1
                    ·linarith only[hf,eu,er0,q2z3x3,q9z0,q20z0,q21z1,q22z0]
                    ·linarith only[hf,bi,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1,q4z1x1,q6z1,q9z0,q14z1,q17z0,q18z0,q19z0,q20z0,q22z1]
                  ·linarith only[hf,ii,bi,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q2z3x1,q3z1,q9z0,q14z1,q17z0,q18z0,q19z0,q20z1]
                 ·rcases IR w (22) with q20z0|q20z1
                  ·linarith only[hf,ii,bi,cn,a0,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q14z1,q17z0,q18z0,q19z1,q20z0]
                  ·rcases IR R (5) with q21z0|q21z1
                   ·linarith only[hf,vn,eu,er0,q1z0x1,q2z3x3,q9z0,q20z1,q21z0]
                   ·rcases IR e (0) with q22z0|q22z1
                    ·linarith only[hf,vn,er0,q1z0x1,q2z3x3,q9z0,q16z0,q20z1,q22z0]
                    ·linarith only[hf,bi,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q14z1,q15z0,q17z0,q18z0,q21z1,q22z1]
                ·linarith only[hf,bi,iv,eu,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q2z3x2,q3z1,q4z1x1,q9z0,q14z1,q16z0,q17z0,q18z1]
               ·linarith only[hf,vn,iv,eu,er0,af,q1z0x0,q2z3x1,q4z1x0,q12z3,q13z0,q16z0,q17z1]
              ·linarith only[hf,ii,bi,cn,a1,eqL,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z0,q14z1,q15z0,q16z1]
             ·rcases av1 with q16z0|q16z1
              ·rcases IR D (-1) with q17z0|q17z1
               ·rcases IR k (14) with q18z0|q18z1
                ·rcases IR ds (0) with q20z0|q20z1
                 ·rcases IR k (13) with q21z0|q21z1
                  ·linarith only[hf,bi,vn,cn,a0,eqL,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q14z1,q15z1,q20z0,q21z0]
                  ·linarith only[hf,ii,bi,cn,a1,eqL,b1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q15z1,q16z0,q20z0,q21z1]
                 ·linarith only[hf,vn,cn,a1,eqL,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z0,q17z0,q18z0,q20z1]
                ·linarith only[hf,ii,bi,cn,a1,eqL,b1,s1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q13z0,q15z1,q16z0,q18z1]
               ·linarith only[hf,bi,cn,a1,eqL,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q12z3,q13z0,q14z1,q15z1,q16z0,q17z1]
              ·linarith only[hf,a0,q15z1,q16z1]
           ·linarith only[hf,dt,ii,bi,cn,a1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z1]
         ·linarith only[hf,dt,ii,bi,cn,a0,eqL,b0,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q11z1]
        ·rcases IR C (0) with q10z0|q10z1
         ·linarith only[hf,eqC,q9z1x0,q9z1x1,q10z0]
         ·rcases IR G (2) with q11z0|q11z1
          ·linarith only[hf,dt,bi,vn,iv,so,an,eqG,eqC,b1,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q4z1x1,q10z1,q11z0]
          ·rcases IR Lq (7) with q12z0|q12z1
           ·linarith only[hf,dt,bn,vn,so,an,eqG,eqC,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q4z1x1,q10z1,q11z1,q12z0]
           ·rcases IR B (3) with q13z0|q13z1
            ·linarith only[hf,b1,q12z1,q13z0]
            ·rcases IR Lq (8) with q14z0|q14z1
             ·linarith only[hf,dt,bi,vn,so,eqG,c1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x2,q4z1x1,q11z1,q13z1,q14z0]
             ·rcases IR C (1) with q15z0|q15z1
              ·linarith only[hf,dt,ii,bi,a0,eqC,c1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q14z1,q15z0]
              ·linarith only[hf,dt,d0,bi,vn,a0,eqC,c1,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x2,q4z1x1,q15z1]
  ·rcases q1z1x3 with q2z0|q2z1
   ·rcases IR B (-1) with q3z0|q3z1
    ·linarith only[hf,dt,ii,bi,iv,eu,kn,cn,c1,eqL,b1,s0,det,so2,zlo,q0z0,q2z0,q3z0]
    ·rcases IR R (-1) with q4z0|q4z1
     ·linarith only[hf,eu,rn,er0,q4z0]
     ·rcases gl with q5z0|q5z1
      ·rcases q1z1x2 with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       ·rcases IR e (0) with q7z0|q7z1
        ·rcases IR Lq (0) with q8z0|q8z1
         ·linarith only[hf,dt,bi,vn,rn,so,cn,eqL,s0,det,so2,zlo,q0z0,q2z0,q5z0,q7z0,q8z0]
         ·linarith only[hf,dt,bi,iv,rn,cn,eqL,s0,so2,zlo,q0z0,q1z1x0,q2z0,q5z0,q6z0,q7z0,q8z1]
        ·rcases IR Lq (0) with q8z0|q8z1
         ·rcases IR k (-1) with q9z0|q9z1
          ·linarith only[hf,d0,bn,vn,iv,eqL,b0,er0,s0,so2,q3z1,q4z1,q7z1,q9z0]
          ·rcases IR R (0) with q10z0|q10z1
           ·rcases IR S (0) with q11z0|q11z1
            ·rcases IR A (1) with q12z0|q12z1
             ·rcases IR ds (0) with q13z0|q13z1
              ·rcases IR i (0) with q14z0|q14z1
               ·rcases IR w (0) with q15z0|q15z1
                ·linarith only[hf,dt,ii,bi,cn,eqL,b0,er0,zlo,q0z0,q2z0,q3z1,q4z1,q5z0,q6z0,q7z1,q13z0,q15z0]
                ·linarith only[hf,bn,vn,eu,so,eqL,er0,q8z0,q10z0,q14z0,q15z1]
               ·linarith only[hf,dt,bi,eu,cn,eqL,er0,zlo,q0z0,q2z0,q5z0,q6z0,q8z0,q9z1,q10z0,q13z0,q14z1]
              ·linarith only[hf,dt,q12z0,q13z1]
             ·linarith only[hf,d0,ii,bn,vn,eu,cn,eqL,er0,so2,zlo,q0z0,q2z0,q4z1,q5z0,q8z0,q11z0,q12z1]
            ·linarith only[hf,dt,bi,iv,eu,cn,eqL,er0,s0,det,zlo,q0z0,q2z0,q5z0,q6z0,q8z0,q10z0,q11z1]
           ·linarith only[hf,dt,ii,bn,vn,eu,so,cn,eqL,er0,s0,so2,zlo,q0z0,q2z0,q5z0,q8z0,q10z1]
         ·linarith only[hf,dt,bi,iv,eu,cn,eqL,s0,det,so2,zlo,q0z0,q1z1x0,q2z0,q5z0,q6z0,q8z1]
       ·linarith only[hf,dt,ii,bi,iv,eu,so,cn,eqL,s0,so2,zlo,q0z0,q2z0,q5z0,q6z1x0,q6z1x1]
      ·rcases gp with q6z0|⟨q6z1x0,q6z1x1,q6z1x2,q6z1x3,q6z1x4⟩|⟨q6z2x0,q6z2x1,q6z2x2,q6z2x3,q6z2x4⟩|⟨q6z3x0,q6z3x1,q6z3x2,q6z3x3,q6z3x4,q6z3x5⟩
       ·linarith only[hf,q5z1,q6z0]
       ·rcases matchZ with ⟨q7z0x0,q7z0x1⟩|⟨q7z1x0,q7z1x1⟩
        ·linarith only[hf,q5z1,q7z0x0]
        ·rcases src1 with q8z0|q8z1|q8z2
         ·linarith only[hf,q5z1,q7z1x0,q8z0]
         ·linarith only[hf,dt,bi,vn,so,cn,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q5z1,q6z1x0,q6z1x1,q7z1x0,q7z1x1,q8z1]
         ·linarith only[hf,dt,bi,vn,iv,so,cn,b1,s0,dlow,so2,q0z0,q1z1x0,q5z1,q6z1x0,q6z1x1,q7z1x0,q7z1x1,q8z2]
       ·rcases matchZ with ⟨q7z0x0,q7z0x1⟩|⟨q7z1x0,q7z1x1⟩
        ·linarith only[hf,q5z1,q7z0x0]
        ·rcases q6z2x4 with q8z0|q8z1
         ·linarith only[hf,dt,d0,bn,vn,iv,rn,cn,nlo,a0,s0,so2,zlo,q0z0,q5z1,q6z2x1,q7z1x0,q7z1x1,q8z0]
         ·rcases IR N (0) with q9z0|q9z1
          ·linarith only[hf,dt,d0,bn,vn,iv,cn,nlo,s0,so2,zlo,q0z0,q5z1,q6z2x1,q7z1x0,q7z1x1,q8z1,q9z0]
          ·linarith only[hf,dt,d0,ii,bn,vn,rn,cn,nlo,c1,s0,so2,zlo,q0z0,q6z2x1,q7z1x1,q9z1]
       ·linarith only[hf,q1z1x0,q6z3x0]
   ·rcases IR R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases IR D (1) with q4z0|q4z1
     ·rcases IR N (0) with q5z0|q5z1
      ·rcases gp with q6z0|⟨q6z1x0,q6z1x1,q6z1x2,q6z1x3,q6z1x4⟩|⟨q6z2x0,q6z2x1,q6z2x2,q6z2x3,q6z2x4⟩|⟨q6z3x0,q6z3x1,q6z3x2,q6z3x3,q6z3x4,q6z3x5⟩
       ·rcases IR Lq (-1) with q7z0|q7z1
        ·linarith only[hf,dt,ii,bi,iv,eu,kn,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q3z1,q6z0,q7z0]
        ·rcases IR e (0) with q8z0|q8z1
         ·linarith only[hf,dt,ii,bn,vn,rn,so,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q8z0]
         ·rcases IR w (0) with q9z0|q9z1
          ·rcases q1z1x2 with q10z0|⟨q10z1x0,q10z1x1,q10z1x2⟩
           ·rcases IR S (0) with q11z0|q11z1
            ·linarith only[hf,dt,ii,bi,eu,cn,eqL,er0,det,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q9z0,q10z0,q11z0]
            ·linarith only[hf,dt,bi,eu,cn,eqL,er0,s0,det,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q9z0,q10z0,q11z1]
           ·linarith only[hf,dt,d0,ii,bi,eu,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q9z0,q10z1x0,q10z1x1]
          ·rcases q1z1x2 with q10z0|⟨q10z1x0,q10z1x1,q10z1x2⟩
           ·rcases IR R (0) with q11z0|q11z1
            ·rcases IR Lq (0) with q12z0|q12z1
             ·rcases IR w (1) with q13z0|q13z1
              ·rcases IR i (0) with q14z0|q14z1
               ·linarith only[hf,d0,bn,vn,eu,eqL,er0,s0,so2,q9z1,q11z0,q12z0,q14z0]
               ·rcases IR ds (0) with q15z0|q15z1
                ·linarith only[hf,dt,bi,cn,eqL,er0,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q10z0,q13z0,q14z1,q15z0]
                ·linarith only[hf,vn,iv,eu,eqL,er0,s0,det,q9z1,q11z0,q12z0,q15z1]
              ·linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q11z0,q12z0,q13z1]
             ·linarith only[hf,dt,bi,iv,eu,cn,eqL,er0,s0,so2,zlo,q0z0,q1z1x0,q2z1,q3z1,q6z0,q10z0,q12z1]
            ·linarith only[hf,dt,d0,bn,vn,eu,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q9z1,q11z1]
           ·linarith only[hf,q9z1,q10z1x1]
       ·rcases IR i (0) with q7z0|q7z1
        ·rcases gl with q8z0|q8z1
         ·rcases IR Lq (0) with q9z0|q9z1
          ·rcases IR D (0) with q10z0|q10z1
           ·rcases IR e (0) with q11z0|q11z1
            ·linarith only[hf,dt,bi,so,cn,eqL,er0,s0,det,so2,zlo,q0z0,q2z1,q3z1,q7z0,q8z0,q10z0,q11z0]
            ·rcases IR S (0) with q12z0|q12z1
             ·rcases IR Lq (-1) with q13z0|q13z1
              ·linarith only[hf,dt,ii,bi,iv,eu,kn,so,cn,eqL,b1,dlow,det,zlo,q0z0,q8z0,q12z0,q13z0]
              ·rcases IR k (0) with q15z0|q15z1
               ·linarith only[hf,bn,vn,so,eqL,er0,q3z1,q7z0,q11z1,q13z1,q15z0]
               ·rcases q1z1x2 with q16z0|⟨q16z1x0,q16z1x1,q16z1x2⟩
                ·linarith only[hf,dt,ii,bi,eu,cn,eqL,det,so2,zlo,q0z0,q2z1,q8z0,q9z0,q12z0,q15z1,q16z0]
                ·linarith only[hf,dt,d0,ii,bi,eu,cn,eqL,so2,zlo,q0z0,q2z1,q8z0,q12z0,q13z1,q16z1x0,q16z1x1]
             ·linarith only[hf,dt,bi,vn,eu,kn,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q3z1,q7z0,q8z0,q11z1,q12z1]
           ·linarith only[hf,dt,d0,ii,bn,vn,eu,rn,cn,eqL,s0,so2,zlo,q0z0,q8z0,q9z0,q10z1]
          ·linarith only[hf,dt,ii,bi,iv,eu,cn,eqL,s0,det,so2,zlo,q0z0,q1z1x0,q2z1,q6z1x0,q8z0,q9z1]
         ·linarith only[hf,dt,d0,bi,vn,eu,kn,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z1x1,q7z0,q8z1]
        ·rcases gl with q8z0|q8z1
         ·rcases IR Lq (-1) with q9z0|q9z1
          ·linarith only[hf,dt,bi,iv,eu,kn,cn,eqL,b1,er0,s0,dlow,so2,zlo,q0z0,q3z1,q7z1,q8z0,q9z0]
          ·rcases IR e (0) with q10z0|q10z1
           ·linarith only[hf,dt,d0,bn,vn,rn,cn,eqL,s0,so2,zlo,q0z0,q2z1,q7z1,q8z0,q9z1,q10z0]
           ·rcases IR k (-1) with q11z0|q11z1
            ·linarith only[hf,bn,vn,iv,so,eqL,er0,q3z1,q9z1,q10z1,q11z0]
            ·rcases IR S (0) with q12z0|q12z1
             ·rcases IR ds (0) with q13z0|q13z1
              ·rcases IR Lq (0) with q14z0|q14z1
               ·rcases IR R (0) with q15z0|q15z1
                ·linarith only[hf,dt,bi,iv,eu,cn,eqL,er0,zlo,q0z0,q2z1,q7z1,q8z0,q11z1,q13z0,q14z0,q15z0]
                ·linarith only[hf,dt,vn,eu,so,cn,eqL,er0,zlo,q0z0,q2z1,q7z1,q8z0,q9z1,q11z1,q13z0,q15z1]
               ·linarith only[hf,dt,vn,eu,so,cn,eqL,er0,zlo,q0z0,q1z1x0,q2z1,q3z1,q6z1x0,q7z1,q8z0,q10z1,q13z0,q14z1]
              ·linarith only[hf,dt,bi,vn,eu,cn,eqL,er0,so2,zlo,q0z0,q2z1,q3z1,q7z1,q8z0,q10z1,q11z1,q12z0,q13z1]
             ·linarith only[hf,dt,bi,vn,eu,cn,eqL,er0,s0,det,so2,zlo,q0z0,q2z1,q3z1,q8z0,q10z1,q11z1,q12z1]
         ·linarith only[hf,dt,d0,bn,vn,eu,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z1,q6z1x1,q7z1,q8z1]
       ·rcases matchZ with ⟨q8z0x0,q8z0x1⟩|⟨q8z1x0,q8z1x1⟩
        ·rcases IR e (0) with q9z0|q9z1
         ·linarith only[hf,dt,ii,bn,vn,rn,so,cn,s0,so2,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q9z0]
         ·rcases IR w (0) with q10z0|q10z1
          ·rcases q1z1x2 with q11z0|⟨q11z1x0,q11z1x1,q11z1x2⟩
           ·rcases IR S (0) with q12z0|q12z1
            ·linarith only[hf,dt,ii,bi,eu,cn,er0,det,zlo,q0z0,q3z1,q6z2x1,q6z2x2,q8z0x0,q9z1,q10z0,q11z0,q12z0]
            ·linarith only[hf,dt,bi,eu,cn,er0,s0,det,zlo,q0z0,q3z1,q6z2x1,q6z2x2,q8z0x0,q9z1,q10z0,q11z0,q12z1]
           ·linarith only[hf,dt,d0,ii,bi,eu,cn,s0,so2,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q10z0,q11z1x0,q11z1x1]
          ·rcases IR S (0) with q11z0|q11z1
           ·rcases IR R (0) with q12z0|q12z1
            ·rcases IR i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,er0,q6z2x1,q10z1,q12z0,q13z0]
             ·rcases IR w (1) with q14z0|q14z1
              ·rcases IR ds (0) with q15z0|q15z1
               ·linarith only[hf,dt,bi,iv,cn,er0,zlo,q0z0,q3z1,q6z2x1,q6z2x2,q8z0x0,q9z1,q13z1,q14z0,q15z0]
               ·linarith only[hf,dt,bi,iv,eu,cn,er0,det,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q10z1,q11z0,q12z0,q15z1]
              ·linarith only[hf,bn,vn,iv,eu,so,er0,q6z2x1,q12z0,q14z1]
            ·linarith only[hf,dt,d0,ii,bn,vn,eu,cn,er0,so2,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q11z0,q12z1]
           ·linarith only[hf,dt,ii,bi,iv,eu,so,cn,s0,det,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q11z1]
        ·rcases q6z2x4 with q9z0|q9z1
         ·linarith only[hf,dt,bn,vn,iv,so,cn,a0,s0,so2,zlo,q0z0,q5z0,q6z2x1,q6z2x2,q8z1x0,q8z1x1,q9z0]
         ·linarith only[hf,dt,bn,vn,iv,so,cn,s0,so2,zlo,q0z0,q5z0,q6z2x1,q6z2x2,q8z1x0,q8z1x1,q9z1]
       ·linarith only[hf,q1z1x0,q6z3x0]
      ·linarith only[hf,nlo,q4z0,q5z1]
     ·rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3,q5z1x4⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3,q5z2x4⟩|⟨q5z3x0,q5z3x1,q5z3x2,q5z3x3,q5z3x4,q5z3x5⟩
      ·linarith only[hf,dt,bi,vn,iv,eu,so,cn,er0,s0,so2,zlo,q0z0,q1z1x0,q3z1,q4z1,q5z0]
      ·linarith only[hf,dt,bi,vn,iv,eu,so,cn,er0,s0,so2,zlo,q0z0,q1z1x0,q3z1,q4z1,q5z1x0,q5z1x1]
      ·rcases matchZ with ⟨q6z0x0,q6z0x1⟩|⟨q6z1x0,q6z1x1⟩
       ·linarith only[hf,dt,ii,bn,vn,eu,so,cn,er0,s0,so2,zlo,q0z0,q3z1,q4z1,q5z2x1,q6z0x0]
       ·linarith only[hf,dt,ii,bn,vn,so,cn,c1,er0,s0,so2,zlo,q0z0,q3z1,q4z1,q5z2x1,q6z1x1]
      ·linarith only[hf,q1z1x0,q5z3x0]
 ·rcases IR B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,dt,d0,ii,bi,so,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q1z1]
theorem itd{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=999996*i-305624*b-1071292*v+582440*k+295693*r+377225*e-417552*w+96723*(a-a%2)+126329*c-112905*g+903269*D-797909*db-1015028*ds:=by
 obtain⟨_,_,_,_,_,en,_⟩:=h.base.1.toSite
 have le:(if 0<g then e else 0)<=e:=by split<;>simp [en]
 linarith only[le,fQV h m]
theorem iAy{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=999996*i-1070214*v+550911*k+323236*r-716923*e-401848*w+51111*(a-a%2)+126392*c-131225*g+1049829*D+9876*H-1070214*db-648634*ds+989672*(if 0<g then e else 0):=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,_,_,hold78⟩:=h
 obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear*-ii;dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear*-ii;dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear*-ii;dsimp only[A];omega
 have a0:2*A<=a:=by clear*-ii;dsimp only[A];omega
 have a1:a<=2*A+1:=by clear*-ii;dsimp only[A];omega
 have eqG:g=16*G:=by clear*-gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear*-hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear*-hc;clear*-hc;omega
 have c1:g<=c+16:=by clear*-hc;clear*-hc;omega
 have eqL:k-r+w=8*Lq:=by clear*-km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear*-ii;dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear*-ii;dsimp only[B];omega
 have er0:r-e=2*R:=by clear*-er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear*-ii;dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear*-ii;dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear*-loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear*-pos an
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear*-pos kn
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear*-pos so
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·exact Or.inr (pos dp).1
  ·exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear*-pos gn d0
  by_cases dp:0<ds
  ·by_cases gp:0<g
   ·exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   ·exact Or.inr (Or.inl (by omega))
  ·exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  ·exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear*-src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear*-av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear*-gn gd;clear*-gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear*-gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  ·omega
  ·omega
 have zlo:0<=Zh:=by clear*-en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear*-en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear*-gl;dsimp only[Zh];split<;>omega
 have zz0:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear*-parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  ·refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   ·obtain⟨vr,vl,vn⟩:=three hv;omega
   ·omega
  ·omega
 have gp0:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  ·exact .inl gz
  ·exact .inr (.inl ⟨q,by omega,t,u⟩)
  ·dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  ·exact .inr (.inr (.inr ⟨q,s,t⟩))
 have zz:(g>=16/\i+v<=e)\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  rcases zz0 with EV|sm
  ·refine .inl ⟨EV,?_⟩
   clear*-src1 vz iv EV en
   omega
  ·exact .inr sm
 have gp:g=0\/(w<=r+i/\g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/(w<=r+i/\k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/(w>=r+i+1/\w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(ds>=1\/g<=0\/2*r-w+e-a>=0\/e>=1+i\/5*(8*k-4*w+a+e)+35*e-25-21*i<=H)/\(g=0\/g>=32\/((i>=1\/k<=13\/k>=15\/r<=10\/r>=12\/Lq<=2\/Lq>=4\/g>=32\/40<=H)/\(i>=1\/k<=13\/k>=15\/r<=11\/r>=13\/Lq<=2\/Lq>=4\/g>=32\/30<=H)))):=by
  by_cases close:w<=r+i
  ·rcases gp0 with zero|⟨a1,a2,a3,a4⟩|⟨b1,b2,b3,b4⟩|⟨hw,h1,h2⟩
   ·exact .inl zero
   ·exact .inr (.inl ⟨close,a1,a2,a3,a4⟩)
   ·exact .inr (.inr (.inl ⟨close,b1,b2,b3,b4⟩))
   ·clear*-close hw an iv vn rn
    refine .inr (.inl ⟨close,?_,.inl ?_,.inr ?_,?_⟩)<;>omega
  ·rcases high with small|⟨hw,h1,h2⟩
   ·exact(close small).elim
   refine .inr (.inr (.inr ⟨by omega,hw,h1,h2,?_,?_⟩))
   ·clear*-close hw hold78 iv ii vn eu
    omega
   ·rcases size with zero|ge|large
    ·exact .inl zero
    ·refine .inr (.inr ⟨?_,?_⟩)
     ·clear*-ge hw eqL one ii
      omega
     ·clear*-ge hw eqL two ii
      omega
    ·exact .inr (.inl large.1)
 rw[eqA] at dt ⊢
 change 0<=999996*i-1070214*v+550911*k+323236*r-716923*e-401848*w+51111*(2*A)+126392*c-131225*g+1049829*D+9876*H-1070214*db-648634*ds+989672*(Zh)
 by_contra! hn
 have hf:999996*i-1070214*v+550911*k+323236*r-716923*e-401848*w+51111*(2*A)+126392*c-131225*g+1049829*D+9876*H-1070214*db-648634*ds+989672*(Zh)<=-1:=by clear*-hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 ·rcases zz with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
   ·linarith only[hf,q1z0x0,q3z0x0]
   ·rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3,q4z1x4⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3,q4z2x4⟩|⟨q4z3x0,q4z3x1,q4z3x2,q4z3x3,q4z3x4,q4z3x5⟩
    ·linarith only[hf,q1z0x0,q3z1x0,q4z0]
    ·linarith only[hf,hp,dt,d0,ii,bn,vn,c1,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z1x0,q4z1x1]
    ·rcases q4z2x4 with q5z0|q5z1
     ·linarith only[hf,hp,dt,bn,vn,rn,so,nlo,a0,c1,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z2x1,q4z2x2,q5z0]
     ·rcases size with q7z0|q7z1
      ·linarith only[hf,q1z0x0,q3z1x0,q7z0]
      ·rcases q7z1 with q9z0|⟨q9z1x0,q9z1x1⟩
       ·rcases IR N (0) with q10z0|q10z1
        ·linarith only[hf,hp,dt,bn,vn,so,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z2x1,q5z1,q10z0]
        ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,cn,nlo,s0,so2,zlo,q0z0,q3z1x1,q4z2x1,q9z0,q10z1]
       ·linarith only[hf,hp,dt,bn,vn,rn,so,nlo,c1,s0,so2,zlo,q0z0,q3z1x1,q4z2x1,q4z2x2,q5z1,q9z1x0]
    ·rcases IR B (0) with q5z0|q5z1
     ·linarith only[hf,hp,dt,d0,bn,vn,so,a0,c1,eqL,b1,dlow,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z3x1,q5z0]
     ·rcases IR r (10) with q6z0|q6z1
      ·linarith only[hf,vn,iv,an,q1z0x0,q3z1x0,q4z3x1,q4z3x2,q6z0]
      ·rcases IR Lq (2) with q7z0|q7z1
       ·rcases IR R (5) with q8z0|q8z1
        ·linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,eqL,er0,q1z0x0,q3z1x0,q4z3x1,q7z0,q8z0]
        ·rcases IR w (19) with q9z0|q9z1
         ·rcases av1 with q10z0|q10z1
          ·rcases IR R (6) with q11z0|q11z1
           ·linarith only[hf,hp,dt,d0,ii,a0,c1,eqL,b0,er0,dlow,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z0]
           ·linarith only[hf,hp,dt,ii,a0,c1,eqL,b0,er0,dlow,zlo,zhi,q0z0,q1z0x0,q3z1x0,q4z3x1,q5z1,q9z0,q10z0,q11z1]
          ·linarith only[hf,hp,dt,d0,ii,bn,c1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q5z1,q7z0,q9z0,q10z1]
         ·rcases size with q10z0|q10z1
          ·linarith only[hf,q1z0x0,q3z1x0,q10z0]
          ·rcases q10z1 with q11z0|⟨q11z1x0,q11z1x1⟩
           ·rcases IR A (0) with q13z0|q13z1
            ·rcases IR i (0) with q14z0|q14z1
             ·linarith only[hf,d0,bn,vn,a1,eqL,s0,so2,q4z3x1,q7z0,q9z1,q11z0,q13z0,q14z0]
             ·linarith only[hf,hp,dt,vn,a1,c1,eqL,b0,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q8z1,q11z0,q13z0,q14z1]
            ·linarith only[hf,hp,bn,vn,so,a0,c1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z3x1,q5z1,q7z0,q13z1]
           ·linarith only[hf,hp,dt,bn,vn,so,a0,c1,eqL,dlow,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q6z1,q7z0,q11z1x0]
       ·rcases size with q8z0|q8z1
        ·linarith only[hf,q1z0x0,q3z1x0,q8z0]
        ·rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
         ·rcases q4z3x5 with q11z0|q11z1|⟨q11z2x0,q11z2x1⟩
          ·linarith only[hf,q1z0x0,q3z1x0,q11z0]
          ·linarith only[hf,q9z0,q11z1]
          ·rcases sh with q12z0|q12z1|q12z2|q12z3
           ·rcases av1 with q13z0|q13z1
            ·rcases IR k (12) with q14z0|q14z1
             ·linarith only[hf,vn,eu,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases IR R (5) with q15z0|q15z1
              ·rcases IR Lq (3) with q16z0|q16z1
               ·rcases IR i (0) with q19z0|q19z1
                ·rcases IR w (21) with q20z0|q20z1
                 ·rcases q11z2x0 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8
                  ·linarith only[hf,q19z0,q21z0]
                  ·linarith only[hf,eqL,q6z1,q7z1,q20z0,q21z1]
                  ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q9z0,q12z0,q13z0,q16z0,q20z0,q21z2]
                  ·linarith only[hf,q6z1,q21z3]
                  ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q7z1,q9z0,q12z0,q13z0,q20z0,q21z4]
                  ·linarith only[hf,q7z1,q21z5]
                  ·linarith only[hf,q16z0,q21z6]
                  ·linarith only[hf,q9z0,q21z7]
                  ·linarith only[hf,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q6z1,q7z1,q9z0,q12z0,q13z0,q20z0,q21z8]
                 ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q20z1]
                ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q6z1,q9z0,q12z0,q13z0,q14z1,q15z0,q16z0,q19z1]
               ·linarith only[hf,hp,ii,vn,eu,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x2,q9z0,q12z0,q15z0,q16z1]
              ·rcases IR Lq (3) with q16z0|q16z1
               ·rcases IR R (6) with q17z0|q17z1
                ·rcases IR A (0) with q18z0|q18z1
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z0]
                 ·rcases IR w (22) with q19z0|q19z1
                  ·rcases q11z2x1 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8
                   ·linarith only[hf,hp,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q7z1,q9z0,q12z0,q13z0,q15z1,q18z1,q19z0,q20z0]
                   ·linarith only[hf,eqL,er0,zlo,zhi,q7z1,q15z1,q19z0,q20z1]
                   ·linarith only[hf,hp,ii,cn,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q9z0,q12z0,q13z0,q16z0,q17z0,q18z1,q20z2]
                   ·linarith only[hf,er0,zlo,zhi,q15z1,q20z3]
                   ·linarith only[hf,hp,ii,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q7z1,q9z0,q12z0,q13z0,q17z0,q18z1,q19z0,q20z4]
                   ·linarith only[hf,q7z1,q20z5]
                   ·linarith only[hf,q16z0,q20z6]
                   ·linarith only[hf,q9z0,q20z7]
                   ·linarith only[hf,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q7z1,q9z0,q12z0,q13z0,q15z1,q18z1,q19z0,q20z8]
                  ·rcases IR i (0) with q20z0|q20z1
                   ·rcases IR A (1) with q21z0|q21z1
                    ·linarith only[hf,a1,er0,q4z3x1,q4z3x3,q9z0,q17z0,q19z1,q20z0,q21z0]
                    ·rcases IR w (23) with q22z0|q22z1
                     ·linarith only[hf,hp,ii,cn,a0,eqL,b1,er0,dlow,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q7z1,q12z0,q13z0,q17z0,q21z1,q22z0]
                     ·linarith only[hf,eu,er0,q4z3x3,q9z0,q17z0,q20z0,q22z1]
                   ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q9z0,q12z0,q13z0,q14z1,q15z1,q16z0,q20z1]
                ·rcases q4z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                 ·linarith only[hf,q12z0,q18z0]
                 ·linarith only[hf,q1z0x0,q3z1x0,q18z1]
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z2]
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q12z0,q13z0,q17z1,q18z3]
                 ·rcases IR w (24) with q19z0|q19z1
                  ·linarith only[hf,dt,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z4,q19z0]
                  ·linarith only[hf,cn,a1,eqL,b1,dlow,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q12z0,q13z0,q18z4,q19z1]
               ·linarith only[hf,hp,ii,cn,a1,eqL,b1,dlow,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q6z1,q9z0,q12z0,q13z0,q16z1]
            ·rcases IR v (0) with q15z0|q15z1
             ·rcases IR R (5) with q16z0|q16z1
              ·rcases IR i (0) with q17z0|q17z1
               ·linarith only[hf,eu,er0,q1z0x0,q3z1x0,q4z3x1,q4z3x3,q13z1,q16z0,q17z0]
               ·linarith only[hf,hp,dt,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q6z1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z0,q17z1]
              ·linarith only[hf,hp,dt,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z1]
             ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q7z1,q9z0,q12z0,q13z1,q15z1]
           ·linarith only[hf,q4z3x0,q12z1]
           ·linarith only[hf,hp,bn,vn,iv,so,cn,a1,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q4z3x2,q12z2]
           ·rcases IR S (0) with q13z0|q13z1
            ·rcases IR k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases IR R (6) with q15z0|q15z1
              ·rcases IR Lq (3) with q17z0|q17z1
               ·rcases IR ds (0) with q18z0|q18z1
                ·rcases IR i (0) with q19z0|q19z1
                 ·rcases IR R (5) with q20z0|q20z1
                  ·rcases av1 with q21z0|q21z1
                   ·rcases IR w (21) with q22z0|q22z1
                    ·rcases q11z2x0 with q23z0|q23z1|q23z2|q23z3|q23z4|q23z5|q23z6|q23z7|q23z8
                     ·linarith only[hf,q19z0,q23z0]
                     ·linarith only[hf,eqL,q6z1,q7z1,q22z0,q23z1]
                     ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q9z0,q17z0,q18z0,q21z0,q22z0,q23z2]
                     ·linarith only[hf,q6z1,q23z3]
                     ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q7z1,q9z0,q18z0,q21z0,q22z0,q23z4]
                     ·linarith only[hf,q7z1,q23z5]
                     ·linarith only[hf,q17z0,q23z6]
                     ·linarith only[hf,q9z0,q23z7]
                     ·linarith only[hf,dt,ii,cn,eqL,b1,dlow,zlo,q0z0,q3z1x1,q6z1,q7z1,q9z0,q18z0,q21z0,q22z0,q23z8]
                    ·linarith only[hf,eu,er0,q4z3x3,q9z0,q19z0,q20z0,q22z1]
                   ·linarith only[hf,eu,er0,q1z0x0,q3z1x0,q4z3x1,q4z3x3,q19z0,q20z0,q21z1]
                  ·rcases IR w (23) with q21z0|q21z1
                   ·rcases av1 with q22z0|q22z1
                    ·rcases IR A (1) with q23z0|q23z1
                     ·rcases q11z2x1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8
                      ·linarith only[hf,q19z0,q24z0]
                      ·linarith only[hf,eqL,er0,zlo,zhi,q4z3x3,q7z1,q9z0,q19z0,q20z1,q24z1]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q9z0,q17z0,q18z0,q20z1,q22z0,q24z2]
                      ·linarith only[hf,er0,zlo,zhi,q20z1,q24z3]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q15z0,q18z0,q22z0,q23z0,q24z4]
                      ·linarith only[hf,q7z1,q24z5]
                      ·linarith only[hf,q17z0,q24z6]
                      ·linarith only[hf,q9z0,q24z7]
                      ·rcases IR e (0) with q25z0|q25z1
                       ·rcases IR A (0) with q26z0|q26z1
                        ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q18z0,q20z1,q22z0,q24z8,q26z0]
                        ·rcases IR w (22) with q27z0|q27z1
                         ·linarith only[hf,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q7z1,q9z0,q18z0,q20z1,q22z0,q24z8,q26z1,q27z0]
                         ·linarith only[hf,er0,zhi,q3z1x1,q4z3x3,q9z0,q15z0,q19z0,q25z0,q27z1]
                       ·linarith only[hf,dt,ii,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q7z1,q9z0,q18z0,q20z1,q21z0,q22z0,q24z8,q25z1]
                     ·linarith only[hf,hp,ii,cn,a0,eqL,b1,er0,dlow,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q7z1,q15z0,q18z0,q21z0,q22z0,q23z1]
                    ·linarith only[hf,hp,dt,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q4z3x1,q7z1,q9z0,q18z0,q20z1,q22z1]
                   ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q21z1]
                 ·linarith only[hf,hp,iv,cn,a1,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q6z1,q9z0,q14z1,q17z0,q18z0,q19z1]
                ·linarith only[hf,hp,dt,ii,iv,eu,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q7z1,q9z0,q12z3,q13z0,q15z0,q18z1]
               ·linarith only[hf,hp,dt,d0,ii,iv,eu,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q9z0,q12z3,q13z0,q15z0,q17z1]
              ·rcases av1 with q16z0|q16z1
               ·rcases IR Lq (3) with q17z0|q17z1
                ·rcases IR A (4) with q19z0|q19z1
                 ·rcases IR R (7) with q20z0|q20z1
                  ·rcases IR A (2) with q21z0|q21z1
                   ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z3,q13z0,q15z1,q16z0,q21z0]
                   ·rcases IR ds (0) with q22z0|q22z1
                    ·rcases IR k (13) with q23z0|q23z1
                     ·linarith only[hf,vn,eu,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q15z1,q23z0]
                     ·rcases q4z3x4 with q24z0|q24z1|q24z2|q24z3|q24z4
                      ·linarith only[hf,q22z0,q24z0]
                      ·linarith only[hf,q1z0x0,q3z1x0,q24z1]
                      ·linarith only[hf,hp,ii,cn,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q15z1,q16z0,q21z1,q22z0,q24z2]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q15z1,q16z0,q22z0,q24z3]
                      ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q9z0,q16z0,q17z0,q20z0,q22z0,q23z1,q24z4]
                    ·linarith only[hf,hp,ii,eu,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q7z1,q9z0,q12z3,q13z0,q16z0,q20z0,q21z1,q22z1]
                  ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,s1,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q13z0,q16z0,q19z0,q20z1]
                 ·rcases IR k (14) with q20z0|q20z1
                  ·rcases q4z3x4 with q21z0|q21z1|q21z2|q21z3|q21z4
                   ·linarith only[hf,hp,bn,vn,cn,eqL,b1,dlow,so2,q0z0,q1z0x1,q3z1x1,q7z1,q9z0,q12z3,q13z0,q19z1,q20z0,q21z0]
                   ·linarith only[hf,q1z0x0,q3z1x0,q21z1]
                   ·linarith only[hf,hp,ii,eu,cn,a0,eqL,b1,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z3,q13z0,q16z0,q19z1,q21z2]
                   ·linarith only[hf,eu,a0,eqL,q4z3x1,q4z3x3,q7z1,q9z0,q19z1,q20z0,q21z3]
                   ·linarith only[hf,bn,vn,cn,a0,eqL,b1,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q13z0,q19z1,q21z4]
                  ·linarith only[hf,hp,ii,cn,a1,eqL,b1,s1,dlow,zlo,q0z0,q3z1x1,q4z3x1,q9z0,q13z0,q16z0,q17z0,q19z1,q20z1]
                ·linarith only[hf,hp,dt,iv,cn,a0,eqL,b1,s1,dlow,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q9z0,q13z0,q16z0,q17z1]
               ·linarith only[hf,hp,dt,ii,iv,cn,a0,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q15z1,q16z1]
            ·linarith only[hf,hp,ii,bn,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q7z1,q9z0,q12z3,q13z1]
         ·rcases IR S (0) with q10z0|q10z1
          ·rcases IR C (0) with q11z0|q11z1
           ·linarith only[hf,eqC,c1,q9z1x0,q11z0]
           ·rcases IR G (2) with q12z0|q12z1
            ·linarith only[hf,hp,dt,ii,bn,vn,so,a0,eqG,eqC,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x2,q10z0,q11z1,q12z0]
            ·rcases IR B (3) with q13z0|q13z1
             ·linarith only[hf,hp,dt,bn,vn,so,an,eqG,eqC,eqL,b1,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q10z0,q11z1,q12z1,q13z0]
             ·rcases IR Lq (8) with q14z0|q14z1
              ·linarith only[hf,hp,dt,d0,ii,bn,vn,an,c1,eqL,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x2,q10z0,q13z1,q14z0]
              ·rcases IR C (1) with q15z0|q15z1
               ·linarith only[hf,hp,dt,ii,bn,iv,a0,eqC,c1,eqL,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q10z0,q14z1,q15z0]
               ·linarith only[hf,hp,dt,d0,bn,vn,iv,an,eqC,c1,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q10z0,q15z1]
          ·linarith only[hf,hp,dt,bn,vn,a0,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q9z1x0,q9z1x1,q10z1]
  ·rcases matchZ with ⟨q2z0x0,q2z0x1⟩|⟨q2z1x0,q2z1x1⟩
   ·rcases IR R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases IR Lq (-1) with q4z0|q4z1
     ·linarith only[hf,hp,dt,ii,bn,iv,eu,kn,so,cn,eqL,b1,s0,dlow,det,zlo,q0z0,q2z0x0,q4z0]
     ·rcases IR B (-1) with q5z0|q5z1
      ·linarith only[hf,b1,q4z1,q5z0]
      ·rcases IR e (0) with q6z0|q6z1
       ·rcases q1z1x2 with q7z0|⟨q7z1x0,q7z1x1,q7z1x2⟩
        ·linarith only[hf,hp,dt,ii,bn,rn,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q6z0,q7z0]
        ·linarith only[hf,hp,dt,ii,bn,iv,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z0,q7z1x0,q7z1x1]
       ·rcases IR R (0) with q7z0|q7z1
        ·rcases q1z1x2 with q8z0|⟨q8z1x0,q8z1x1,q8z1x2⟩
         ·rcases IR Lq (0) with q9z0|q9z1
          ·rcases IR S (0) with q11z0|q11z1
           ·rcases IR w (0) with q12z0|q12z1
            ·linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q12z0]
            ·rcases IR i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,eqL,er0,q7z0,q9z0,q12z1,q13z0]
             ·rcases IR w (1) with q14z0|q14z1
              ·linarith only[hf,hp,dt,cn,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q13z1,q14z0]
              ·linarith only[hf,d0,bn,vn,iv,eu,eqL,er0,so2,q7z0,q9z0,q11z0,q14z1]
           ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,s0,dlow,det,zlo,q0z0,q2z0x0,q5z1,q7z0,q8z0,q9z0,q11z1]
          ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,s0,dlow,det,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q7z0,q8z0,q9z1]
         ·linarith only[hf,eu,er0,q7z0,q8z1x0]
        ·rcases IR Lq (0) with q8z0|q8z1
         ·linarith only[hf,hp,dt,ii,bn,vn,eu,so,cn,eqL,er0,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q7z1,q8z0]
         ·linarith only[hf,hp,dt,ii,bn,iv,eu,cn,eqL,er0,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q7z1,q8z1]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,q2z1x0,q3z0]
    ·linarith only[hf,hp,dt,d0,ii,bn,vn,c1,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z1x0,q2z1x1,q3z1x0,q3z1x1]
    ·rcases q3z2x4 with q4z0|q4z1
     ·linarith only[hf,hp,dt,bn,vn,iv,rn,so,an,nlo,a0,c1,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z0]
     ·rcases IR N (0) with q5z0|q5z1
      ·linarith only[hf,hp,dt,bn,vn,iv,so,nlo,c1,s0,det,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z1,q5z0]
      ·rcases IR G (1) with q6z0|q6z1
       ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,nlo,eqG,c1,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q5z1,q6z0]
       ·linarith only[hf,hp,dt,bn,vn,rn,so,nlo,eqG,c1,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q3z2x2,q4z1,q6z1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases IR B (-1) with q1z0|q1z1
  ·linarith only[hf,hp,dt,d0,ii,rn,cn,a0,eqL,b1,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x4,q0z1x5,q1z0]
  ·linarith only[hf,hp,dt,d0,ii,bn,so,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q1z1]
theorem fJt{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=999996*i-1124074*v+564927*k+351511*r-415932*w+36992*(a-a%2)+133462*c-145357*g+1162883*D+14601*H-1897297*db-507108*ds+428468*(if 0<g then e else 0):=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,_,_,hold78⟩:=h
 obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear*-ii;dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear*-ii;dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear*-ii;dsimp only[A];omega
 have a0:2*A<=a:=by clear*-ii;dsimp only[A];omega
 have a1:a<=2*A+1:=by clear*-ii;dsimp only[A];omega
 have eqG:g=16*G:=by clear*-gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear*-hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear*-hc;clear*-hc;omega
 have c1:g<=c+16:=by clear*-hc;clear*-hc;omega
 have eqL:k-r+w=8*Lq:=by clear*-km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear*-ii;dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear*-ii;dsimp only[B];omega
 have er0:r-e=2*R:=by clear*-er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear*-ii;dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear*-ii;dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear*-loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear*-pos an
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear*-pos kn
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear*-pos so
  by_cases dp:0<ds
  ·have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  ·dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·exact Or.inr (pos dp).1
  ·exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear*-pos gn d0
  by_cases dp:0<ds
  ·by_cases gp:0<g
   ·exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   ·exact Or.inr (Or.inl (by omega))
  ·exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear*-pos d0
  by_cases dp:0<ds
  ·have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  ·exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear*-src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear*-av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear*-gn gd;clear*-gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear*-gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  ·omega
  ·omega
 have zlo:0<=Zh:=by clear*-en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear*-en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear*-gl;dsimp only[Zh];split<;>omega
 have zz0:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear*-parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  ·refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   ·obtain⟨vr,vl,vn⟩:=three hv;omega
   ·omega
  ·omega
 have gp0:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear*-parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  ·exact .inl gz
  ·exact .inr (.inl ⟨q,by omega,t,u⟩)
  ·dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  ·exact .inr (.inr (.inr ⟨q,s,t⟩))
 have zz:(g>=16/\i+v<=e)\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  rcases zz0 with EV|sm
  ·refine .inl ⟨EV,?_⟩
   clear*-src1 vz iv EV en
   omega
  ·exact .inr sm
 have gp:g=0\/(w<=r+i/\g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/(w<=r+i/\k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/(w>=r+i+1/\w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(ds>=1\/g<=0\/2*r-w+e-a>=0\/e>=1+i\/5*(8*k-4*w+a+e)+35*e-25-21*i<=H)/\(g=0\/g>=32\/((i>=1\/k<=13\/k>=15\/r<=10\/r>=12\/Lq<=2\/Lq>=4\/g>=32\/40<=H)/\(i>=1\/k<=13\/k>=15\/r<=11\/r>=13\/Lq<=2\/Lq>=4\/g>=32\/30<=H)))):=by
  by_cases close:w<=r+i
  ·rcases gp0 with zero|⟨a1,a2,a3,a4⟩|⟨b1,b2,b3,b4⟩|⟨hw,h1,h2⟩
   ·exact .inl zero
   ·exact .inr (.inl ⟨close,a1,a2,a3,a4⟩)
   ·exact .inr (.inr (.inl ⟨close,b1,b2,b3,b4⟩))
   ·clear*-close hw an iv vn rn
    refine .inr (.inl ⟨close,?_,.inl ?_,.inr ?_,?_⟩)<;>omega
  ·rcases high with small|⟨hw,h1,h2⟩
   ·exact(close small).elim
   refine .inr (.inr (.inr ⟨by omega,hw,h1,h2,?_,?_⟩))
   ·clear*-close hw hold78 iv ii vn eu
    omega
   ·rcases size with zero|ge|large
    ·exact .inl zero
    ·refine .inr (.inr ⟨?_,?_⟩)
     ·clear*-ge hw eqL one ii
      omega
     ·clear*-ge hw eqL two ii
      omega
    ·exact .inr (.inl large.1)
 rw[eqA] at dt ⊢
 change 0<=999996*i-1124074*v+564927*k+351511*r-415932*w+36992*(2*A)+133462*c-145357*g+1162883*D+14601*H-1897297*db-507108*ds+428468*(Zh)
 by_contra! hn
 have hf:999996*i-1124074*v+564927*k+351511*r-415932*w+36992*(2*A)+133462*c-145357*g+1162883*D+14601*H-1897297*db-507108*ds+428468*(Zh)<=-1:=by clear*-hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 ·rcases zz with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  ·rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3,q2z1x4⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3,q2z2x4⟩|⟨q2z3x0,q2z3x1,q2z3x2,q2z3x3,q2z3x4,q2z3x5⟩
   ·linarith only[hf,q1z0x0,q2z0]
   ·linarith only[hf,hp,dt,ii,bn,vn,so,cn,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z1x0,q2z1x1]
   ·rcases q2z2x4 with q3z0|q3z1
    ·linarith only[hf,hp,dt,d0,bn,vn,iv,rn,nlo,a0,c1,s0,so2,zlo,q0z0,q1z0x0,q2z2x1,q3z0]
    ·rcases matchZ with ⟨q4z0x0,q4z0x1⟩|⟨q4z1x0,q4z1x1⟩
     ·linarith only[hf,q1z0x0,q4z0x0]
     ·rcases IR C (0) with q6z0|q6z1
      ·rcases IR N (0) with q7z0|q7z1
       ·linarith only[hf,hp,dt,d0,bn,vn,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q2z2x1,q3z1,q4z1x0,q4z1x1,q7z0]
       ·linarith only[hf,hp,dt,d0,ii,bn,vn,rn,nlo,eqC,c1,s0,so2,zlo,q0z0,q2z2x1,q6z0,q7z1]
      ·linarith only[hf,hp,dt,d0,bn,vn,iv,rn,nlo,eqC,s0,so2,zlo,q0z0,q2z2x1,q2z2x2,q3z1,q6z1]
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·linarith only[hf,q1z0x0,q3z0x0]
    ·rcases IR B (0) with q4z0|q4z1
     ·linarith only[hf,hp,dt,bn,vn,so,an,a0,c1,eqL,b1,dlow,zlo,q0z0,q1z0x0,q1z0x1,q2z3x1,q3z1x0,q3z1x1,q4z0]
     ·rcases IR r (10) with q5z0|q5z1
      ·linarith only[hf,dt,d0,vn,iv,a0,q1z0x0,q2z3x1,q2z3x2,q3z1x0,q5z0]
      ·rcases size with q6z0|q6z1
       ·linarith only[hf,q1z0x0,q3z1x0,q6z0]
       ·rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        ·rcases IR Lq (2) with q8z0|q8z1
         ·rcases IR R (5) with q9z0|q9z1
          ·linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q1z0x0,q2z3x1,q3z1x0,q8z0,q9z0]
          ·rcases IR v (0) with q10z0|q10z1
           ·rcases IR e (0) with q11z0|q11z1
            ·rcases IR R (6) with q12z0|q12z1
             ·linarith only[hf,dt,d0,bn,vn,so,a0,eqL,er0,q1z0x0,q1z0x1,q2z3x1,q3z1x0,q8z0,q11z0,q12z0]
             ·rcases IR A (0) with q13z0|q13z1
              ·linarith only[hf,hp,ii,bn,en,so,cn,a1,eqL,er0,s0,dlow,so2,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q10z0,q12z1,q13z0]
              ·linarith only[hf,hp,ii,bn,vn,en,so,cn,eqL,er0,s0,dlow,so2,q0z0,q3z1x1,q4z1,q7z0,q8z0,q12z1,q13z1]
            ·linarith only[hf,hp,dt,bn,vn,so,an,cn,eqL,er0,s0,dlow,so2,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z0,q9z1,q11z1]
           ·linarith only[hf,hp,dt,bn,iv,so,an,cn,eqL,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q3z1x0,q4z1,q8z0,q10z1]
         ·rcases posY with q9z0|q9z1|q9z2
          ·rcases q2z3x5 with q10z0|q10z1|⟨q10z2x0,q10z2x1⟩
           ·linarith only[hf,q1z0x0,q3z1x0,q10z0]
           ·linarith only[hf,q7z0,q10z1]
           ·rcases IR Lq (3) with q11z0|q11z1
            ·rcases IR k (12) with q13z0|q13z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q2z3x3,q5z1,q7z0,q8z1,q13z0]
             ·rcases IR R (5) with q15z0|q15z1
              ·rcases IR v (0) with q16z0|q16z1
               ·rcases IR i (0) with q17z0|q17z1
                ·rcases q10z2x0 with q18z0|q18z1|q18z2|q18z3|q18z4|q18z5|q18z6|q18z7|q18z8
                 ·linarith only[hf,q17z0,q18z0]
                 ·linarith only[hf,eqL,er0,q2z3x3,q5z1,q7z0,q8z1,q15z0,q17z0,q18z1]
                 ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q2z3x1,q3z1x0,q11z0,q15z0,q18z2]
                 ·linarith only[hf,q5z1,q18z3]
                 ·linarith only[hf,eu,er0,q15z0,q18z4]
                 ·linarith only[hf,q8z1,q18z5]
                 ·linarith only[hf,q11z0,q18z6]
                 ·linarith only[hf,q7z0,q18z7]
                 ·rcases IR w (21) with q19z0|q19z1
                  ·linarith only[hf,dt,ii,cn,eqL,er0,dlow,q0z0,q3z1x1,q4z1,q5z1,q7z0,q8z1,q9z0,q15z0,q16z0,q18z8,q19z0]
                  ·linarith only[hf,eu,er0,q2z3x3,q7z0,q15z0,q17z0,q19z1]
                ·linarith only[hf,hp,dt,cn,eqL,er0,dlow,q0z0,q3z1x1,q4z1,q5z1,q7z0,q9z0,q11z0,q13z1,q15z0,q16z0,q17z1]
               ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,dlow,q0z0,q2z3x2,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z0,q16z1]
              ·rcases av1 with q16z0|q16z1
               ·rcases IR A (0) with q17z0|q17z1
                ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q2z3x1,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q17z0]
                ·rcases IR R (6) with q18z0|q18z1
                 ·rcases IR A (1) with q19z0|q19z1
                  ·rcases q10z2x1 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8
                   ·linarith only[hf,hp,vn,cn,a1,eqL,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z1,q19z0,q20z0]
                   ·linarith only[hf,vn,a1,eqL,er0,q1z0x1,q2z3x1,q2z3x3,q7z0,q8z1,q15z1,q19z0,q20z1]
                   ·linarith only[hf,hp,ii,cn,eqL,er0,dlow,zlo,q0z0,q3z1x1,q4z1,q7z0,q9z0,q11z0,q16z0,q17z1,q18z0,q20z2]
                   ·linarith only[hf,er0,zlo,zhi,q15z1,q20z3]
                   ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q16z0,q18z0,q19z0,q20z4]
                   ·linarith only[hf,q8z1,q20z5]
                   ·linarith only[hf,q11z0,q20z6]
                   ·linarith only[hf,q7z0,q20z7]
                   ·rcases IR w (22) with q21z0|q21z1
                    ·linarith only[hf,ii,cn,eqL,er0,dlow,zlo,zhi,q0z0,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q17z1,q20z8,q21z0]
                    ·linarith only[hf,vn,a1,er0,q1z0x1,q2z3x1,q2z3x3,q7z0,q15z1,q19z0,q21z1]
                  ·rcases q2z3x4 with q20z0|q20z1|q20z2|q20z3|q20z4
                   ·linarith only[hf,q9z0,q20z0]
                   ·linarith only[hf,q1z0x0,q3z1x0,q20z1]
                   ·linarith only[hf,hp,ii,cn,a0,eqL,er0,dlow,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q19z1,q20z2]
                   ·rcases IR w (23) with q21z0|q21z1
                    ·linarith only[hf,hp,ii,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q2z3x1,q3z1x0,q3z1x1,q4z1,q8z1,q9z0,q16z0,q18z0,q19z1,q21z0]
                    ·linarith only[hf,eu,er0,q2z3x3,q7z0,q18z0,q20z3,q21z1]
                   ·linarith only[hf,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q2z3x1,q2z3x3,q3z1x0,q3z1x1,q4z1,q9z0,q11z0,q13z1,q16z0,q18z0,q19z1,q20z4]
                 ·rcases q2z3x4 with q19z0|q19z1|q19z2|q19z3|q19z4
                  ·linarith only[hf,q9z0,q19z0]
                  ·linarith only[hf,q1z0x0,q3z1x0,q19z1]
                  ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q2z3x1,q4z1,q7z0,q8z1,q9z0,q16z0,q18z1,q19z2]
                  ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q2z3x3,q3z1x1,q4z1,q7z0,q8z1,q9z0,q16z0,q18z1,q19z3]
                  ·linarith only[hf,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1,q7z0,q8z1,q9z0,q16z0,q18z1,q19z4]
               ·linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q4z1,q7z0,q8z1,q9z0,q15z1,q16z1]
            ·linarith only[hf,hp,ii,cn,a1,eqL,b1,dlow,zlo,q0z0,q1z0x1,q2z3x1,q2z3x2,q2z3x3,q3z1x1,q7z0,q9z0,q11z1]
          ·linarith only[hf,q1z0x0,q3z1x0,q9z1]
          ·rcases IR Lq (3) with q10z0|q10z1
           ·rcases q2z3x5 with q11z0|q11z1|⟨q11z2x0,q11z2x1⟩
            ·linarith only[hf,q1z0x0,q3z1x0,q11z0]
            ·linarith only[hf,q7z0,q11z1]
            ·rcases sh with q12z0|q12z1|q12z2|q12z3
             ·rcases IR R (5) with q13z0|q13z1
              ·rcases q2z3x4 with q14z0|q14z1|q14z2|q14z3|q14z4
               ·linarith only[hf,q12z0,q14z0]
               ·linarith only[hf,q1z0x0,q3z1x0,q14z1]
               ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q5z1,q7z0,q8z1,q9z2,q12z0,q13z0,q14z2]
               ·linarith only[hf,q9z2,q14z3]
               ·linarith only[hf,dt,cn,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q5z1,q7z0,q8z1,q9z2,q12z0,q13z0,q14z4]
              ·rcases IR A (1) with q14z0|q14z1
               ·rcases q11z2x1 with q15z0|q15z1|q15z2|q15z3|q15z4|q15z5|q15z6|q15z7|q15z8
                ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z0,q13z1,q14z0,q15z0]
                ·linarith only[hf,a1,eqL,er0,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q13z1,q14z0,q15z1]
                ·linarith only[hf,hp,cn,a1,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q5z1,q7z0,q9z2,q10z0,q12z0,q15z2]
                ·linarith only[hf,er0,zlo,zhi,q13z1,q15z3]
                ·linarith only[hf,hp,cn,a1,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q14z0,q15z4]
                ·linarith only[hf,q8z1,q15z5]
                ·linarith only[hf,q10z0,q15z6]
                ·linarith only[hf,q7z0,q15z7]
                ·rcases IR w (22) with q17z0|q17z1
                 ·rcases IR A (0) with q18z0|q18z1
                  ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q13z1,q15z8,q18z0]
                  ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q7z0,q8z1,q9z2,q12z0,q13z1,q15z8,q17z0,q18z1]
                 ·linarith only[hf,a1,er0,q2z3x1,q2z3x3,q7z0,q9z2,q13z1,q14z0,q17z1]
               ·rcases q2z3x4 with q15z0|q15z1|q15z2|q15z3|q15z4
                ·linarith only[hf,q12z0,q15z0]
                ·linarith only[hf,q1z0x0,q3z1x0,q15z1]
                ·linarith only[hf,hp,cn,a0,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q14z1,q15z2]
                ·linarith only[hf,q9z2,q15z3]
                ·rcases IR R (6) with q16z0|q16z1
                 ·linarith only[hf,cn,a0,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q7z0,q8z1,q9z2,q12z0,q14z1,q15z4,q16z0]
                 ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q12z0,q14z1,q15z4,q16z1]
             ·linarith only[hf,q2z3x0,q12z1]
             ·linarith only[hf,hp,bn,vn,so,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q3z1x0,q3z1x1,q9z2,q10z0,q12z2]
             ·rcases IR S (0) with q13z0|q13z1
              ·rcases IR A (1) with q14z0|q14z1
               ·rcases IR R (6) with q16z0|q16z1
                ·rcases IR ds (0) with q17z0|q17z1
                 ·rcases q2z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                  ·linarith only[hf,q17z0,q18z0]
                  ·linarith only[hf,q1z0x0,q3z1x0,q18z1]
                  ·rcases IR R (5) with q20z0|q20z1
                   ·linarith only[hf,hp,dt,cn,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q5z1,q7z0,q8z1,q9z2,q17z0,q18z2,q20z0]
                   ·rcases q11z2x1 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8
                    ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q14z0,q17z0,q20z1,q21z0]
                    ·linarith only[hf,a1,eqL,er0,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q14z0,q20z1,q21z1]
                    ·linarith only[hf,hp,dt,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q7z0,q9z2,q10z0,q16z0,q17z0,q21z2]
                    ·linarith only[hf,er0,zlo,zhi,q20z1,q21z3]
                    ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q14z0,q16z0,q17z0,q21z4]
                    ·linarith only[hf,q8z1,q21z5]
                    ·linarith only[hf,q10z0,q21z6]
                    ·linarith only[hf,q7z0,q21z7]
                    ·rcases IR A (0) with q22z0|q22z1
                     ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q17z0,q20z1,q21z8,q22z0]
                     ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q17z0,q18z2,q20z1,q21z8,q22z1]
                  ·linarith only[hf,q9z2,q18z3]
                  ·rcases IR k (13) with q19z0|q19z1
                   ·rcases IR R (5) with q20z0|q20z1
                    ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q5z1,q7z0,q8z1,q9z2,q17z0,q18z4,q20z0]
                    ·linarith only[hf,a1,eqL,er0,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q14z0,q19z0,q20z1]
                   ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q16z0,q17z0,q18z4,q19z1]
                 ·linarith only[hf,dt,q14z0,q17z1]
                ·linarith only[hf,hp,dt,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q14z0,q16z1]
               ·rcases IR k (14) with q15z0|q15z1
                ·rcases q2z3x4 with q16z0|q16z1|q16z2|q16z3|q16z4
                 ·linarith only[hf,hp,bn,vn,cn,a1,eqL,b1,dlow,so2,q0z0,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z3,q13z0,q15z0,q16z0]
                 ·linarith only[hf,q1z0x0,q3z1x0,q16z1]
                 ·linarith only[hf,hp,cn,a0,eqL,b1,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z3,q13z0,q14z1,q15z0,q16z2]
                 ·linarith only[hf,q9z2,q16z3]
                 ·rcases IR k (13) with q17z0|q17z1
                  ·rcases IR i (0) with q18z0|q18z1
                   ·linarith only[hf,a0,eqL,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q14z1,q17z0,q18z0]
                   ·linarith only[hf,cn,eqL,b1,s1,dlow,af,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q7z0,q8z1,q9z2,q13z0,q14z1,q16z4,q18z1]
                  ·linarith only[hf,d0,bn,cn,a1,eqL,b1,dlow,so2,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q13z0,q16z4,q17z1]
                ·linarith only[hf,hp,cn,a1,eqL,b1,s1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q12z3,q13z0,q15z1]
              ·linarith only[hf,hp,ii,bn,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z3,q13z1]
           ·linarith only[hf,hp,dt,bn,so,cn,a0,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q2z3x3,q7z0,q9z2,q10z1]
        ·rcases IR C (0) with q8z0|q8z1
         ·linarith only[hf,eqC,q7z1x0,q7z1x1,q8z0]
         ·rcases IR G (2) with q9z0|q9z1
          ·linarith only[hf,hp,dt,d0,bn,vn,iv,a0,eqG,eqC,b1,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q8z1,q9z0]
          ·rcases IR Lq (7) with q10z0|q10z1
           ·linarith only[hf,hp,dt,d0,bn,vn,so,a0,eqG,c1,eqL,b1,dlow,zlo,q0z0,q1z0x1,q2z3x1,q3z1x1,q9z1,q10z0]
           ·rcases IR B (3) with q11z0|q11z1
            ·linarith only[hf,b1,q10z1,q11z0]
            ·rcases IR Lq (8) with q12z0|q12z1
             ·linarith only[hf,hp,dt,ii,bn,vn,so,an,c1,eqL,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q11z1,q12z0]
             ·rcases IR C (1) with q13z0|q13z1
              ·linarith only[hf,hp,dt,ii,bn,iv,an,eqC,c1,eqL,b1,s0,dlow,so2,zlo,zhi,q0z0,q2z3x1,q2z3x3,q12z1,q13z0]
              ·linarith only[hf,hp,dt,bn,vn,iv,so,an,a0,eqC,c1,b1,dlow,zlo,zhi,q0z0,q2z3x1,q2z3x3,q13z1]
  ·rcases IR Lq (1) with q2z0|q2z1
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·rcases IR Lq (0) with q4z0|q4z1
     ·rcases IR B (-1) with q5z0|q5z1
      ·linarith only[hf,hp,dt,ii,bn,iv,rn,kn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q3z0x0,q5z0]
      ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q3z0x0,q4z0,q5z1]
     ·linarith only[hf,hp,dt,ii,bn,iv,rn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q3z0x0,q4z1]
    ·rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3,q4z1x4⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3,q4z2x4⟩|⟨q4z3x0,q4z3x1,q4z3x2,q4z3x3,q4z3x4,q4z3x5⟩
     ·linarith only[hf,q3z1x0,q4z0]
     ·linarith only[hf,hp,dt,ii,bn,vn,so,c1,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z0,q3z1x0,q4z1x1]
     ·rcases q4z2x4 with q5z0|q5z1
      ·linarith only[hf,hp,dt,d0,bn,vn,iv,so,nlo,a0,c1,zlo,q0z0,q1z1x0,q3z1x0,q4z2x0,q4z2x1,q5z0]
      ·rcases IR N (0) with q6z0|q6z1
       ·linarith only[hf,hp,dt,bn,vn,iv,so,nlo,c1,s0,det,zlo,q0z0,q3z1x0,q4z2x1,q5z1,q6z0]
       ·rcases IR G (1) with q7z0|q7z1
        ·linarith only[hf,hp,dt,ii,bn,rn,so,nlo,eqG,c1,s0,det,so2,zlo,q0z0,q4z2x1,q6z1,q7z0]
        ·linarith only[hf,hp,dt,ii,bn,iv,rn,so,nlo,eqG,c1,s0,det,zlo,q0z0,q4z2x1,q5z1,q7z1]
     ·linarith only[hf,q1z1x0,q4z3x0]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,hp,dt,ii,bn,iv,cn,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q1z1x0,q2z1,q3z0]
    ·linarith only[hf,hp,dt,ii,bn,iv,c1,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q1z1x0,q2z1,q3z1x0,q3z1x1]
    ·linarith only[hf,eqL,q2z1,q3z2x1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases IR B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,hp,dt,d0,ii,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q1z1]
theorem is3{i b v k r e w a g c D db ds H:ℤ}
 (h:bHw i b v k r e w a g c D db ds H)
 (m:bOO i b v k r e w a g ds):
  0<=999996*i-1124074*v+564927*k+351511*r+428468*e-415932*w+36992*(a-a%2)+133462*c-145357*g+1162883*D+14601*H-1897297*db-507108*ds:=by
 obtain⟨_,_,_,_,_,en,_⟩:=h.base.1.toSite
 have le:(if 0<g then e else 0)<=e:=by split<;>simp [en]
 linarith only[le,fJt h m]
end
set_option maxHeartbeats 12000000 in
theorem mLJ(data:A.OR B r)(input:aeF A r)
  (jS OY T₀:K[X])(cn:jS≠0)(pn:OY≠0)(tn:T₀≠0)(as4:um0 data jS OY T₀)
  (j:ℕ)(level:4<=j)
  (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (f:EL)(hf:rho data=f^(2^(j-2)))(hdr:rationalDerivative f=0):
  u9W (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ) \/
  u9V (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ) jS.natDegree OY.natDegree
   (ujD D jS OY) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact aXd data (by rw[hf,z,zero_pow (by positivity)])
 have he:bWq data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=b0a data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
  obtain⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<- hr,hf,tI x fn,pow,hv]
  exact⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 ·subst j
  obtain⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have pay72:=lM0 data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  ·left;left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using lM6 st)
  by_cases a4M:jH (pU A B r)<=15494
  ·right;left
   have OZ:=jUT data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8 dz jS OY T₀ cn pn tn as4
   refine⟨a4M,?_,?_,?_,?_,?_,?_,?_⟩
   ·have t:=OZ 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 8990 0 16800 1200
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _=>by linarith only[bbT st])
    simpa using t
   ·exact pay72 true (by simp [dz]) 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp)
     (by decide) (by decide) 0 0 (fun _=>by simp) (fun st=>by linarith only[iN8 st])
   ·have t:=OZ 999996 305624 1071292 582440 295693 (-377225) 417552 96723 126329 112905 903269 0 797909 1015028
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[itd st mv])
    simpa using t
   ·have t:=OZ 999996 0 1124074 564927 351511 (-428468) 415932 36992 133462 145357 1162883 14601 1897297 507108
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[is3 st mv])
    simpa using t
   ·have t:=OZ 96 64 160 50 30 (-144) 46 48 21 6 48 0 0 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[iAw st mv])
    simpa using t
   ·intro lo
    have num:2^4*J.natDegree=524288+B.den.natDegree:=by
     have d:=(A.uln B input.bn input.width).2
     rw[gPow,natDegree_pow] at d
     exact d
    rw[<-umx (A:=A) (B:=B) (r:=r)] at lo
    have bd (GA:Finset L):(19743939:ℚ)*DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) GA<=19743939*4096:=by
     have h:=DE.i9N A B J e Jn en gPow dPow num GA (by exact_mod_cast lo)
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
    have t:=OZ 46960259 8209417 68212444 20809092 13297130 4047429 15334527 844694 4929981 5578099 44624796 621725 70249841 24929029
     (by decide) (by decide) (by decide) (by decide) 19743939 _ bd
     (fun st mv=>by linarith only[itc st mv])
    simpa using t
   ·by_cases lo:jH (pU A B r)<=4500
    ·exact Or.inl lo
    right
    have row:=pay72 true (by simp [dz])
    have num:2^4*J.natDegree=524288+B.den.natDegree:=by
     have d:=(A.uln B input.bn input.width).2
     rw[gPow,natDegree_pow] at d
     exact d
    let U:=Kr (C A.eta) B.num B.den
    let M:ℕ:=(2097152+2131*U.natDegree)/4096
    have yyLo:4500<=U.natDegree:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at lo
     exact_mod_cast (lt_of_not_ge lo).le
    have yyHi:U.natDegree<17248:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at a4M
     exact lt_of_le_of_lt (by exact_mod_cast a4M:U.natDegree<=15494) (by decide)
    have mb (GA:Finset L):DE.Sw (A.tA B) U GA<=(M:ℤ):=by
     rcases DE.dHr A B 4 J e Jn en gPow dPow num GA (by decide) with aIp|small|sharp
     ·exact(not_le_of_gt yyHi (by exact_mod_cast aIp)).elim
     ·exact(not_lt_of_ge yyLo (by exact_mod_cast small)).elim
     change 4096*DE.Sw (A.tA B) U GA<=2097152+2131*(U.natDegree:ℤ) at sharp
     unfold M
     omega
    have upper (z:ℤ)(zp:0<=z)(GA:Finset L):
      (z:ℚ)*DE.Sw (A.tA B) U GA<=(z:ℚ)*(M:ℚ):=by
     have q:=Int.cast_le (R:=ℚ).mpr (mb GA)
     push_cast at q
     exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
    refine⟨M,(lt_of_not_ge lo).le,?_,?_,?_,?_,?_,?_⟩
    ·rw[<-umx (A:=A) (B:=B) (r:=r)]
     change 4096*(M:ℚ)<=2097152+2131*U.natDegree
     exact_mod_cast (show 4096*M<=2097152+2131*U.natDegree by unfold M;omega)
    ·refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
       7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using iAx st)
     intro GA
     simpa only[Int.cast_ofNat] using upper 7235792 (by decide) GA
    ·refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
       2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using hJI st)
     intro GA
     simpa only[Int.cast_ofNat] using upper 2886696 (by decide) GA
    ·have t:=OZ 999996 0 1124074 564927 351511 0 415932 36992 133462 145357 1162883 14601 1897297 507108
      (by decide) (by decide) (by decide) (by decide) 428468 _ (upper 428468 (by decide))
      (fun st mv=>by linarith only[fJt st mv])
     simpa using t
    ·have t:=OZ 999996 305624 1071292 582440 295693 572509 417552 96723 126329 112905 903269 0 797909 1015028
      (by decide) (by decide) (by decide) (by decide) 949734 _ (upper 949734 (by decide))
      (fun st mv=>by linarith only[fQV st mv])
     simpa using t
    ·have t:=OZ 999996 0 1070214 550911 323236 716923 401848 51111 126392 131225 1049829 9876 1070214 648634
      (by decide) (by decide) (by decide) (by decide) 989672 _ (upper 989672 (by decide))
      (fun st mv=>by linarith only[iAy st mv])
     simpa using t
  left;right
  have row:=pay72 true (by simp [dz])
  by_cases large:36000<=jH (pU A B r)
  ·right
   refine⟨large,?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using lM1 st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  left
  have mid:15494<=jH (pU A B r):=(lt_of_not_ge a4M).le
  refine⟨mid,?_⟩
  refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
    2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using hJI st)
  intro GA
  rw[<-umx (A:=A) (B:=B) (r:=r)] at large mid ⊢
  rcases DE.iFL A B J e Jn en gPow dPow num GA with high|low|sharp
  ·exact False.elim (large (by exact_mod_cast (le_trans (by decide:(36000:ℤ)<=65536) high)))
  ·exact False.elim ((not_lt_of_ge mid) (by exact_mod_cast (lt_of_lt_of_le low (by decide:(4500:ℤ)<=15494))))
  have qlow:=Int.cast_le (R:=ℚ).mpr sharp
  push_cast at qlow ⊢
  linarith only[qlow]
 have lvl:32<=((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5<=j by omega)
  exact_mod_cast hp
 have dr74:rationalDerivative (rho data)=0:=by
  have eq:(2:ℕ)^(j-2)=2^(j-3)*2:=by rw[<-pow_succ,show j-3+1=j-2 by omega]
  rw[hf,eq,pow_mul,uhJ]
 exact Or.inr (lLZ data input jS OY T₀ cn pn tn as4 j level lvl J e Jn en df gPow dPow he dr74)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitNativeEven53
section UnitStrong53
namespace ProximityPrize.SubmissionBinaryLower.ucl
open jZ
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStrong53
