import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
open H74
local notation "ψ" => (Polynomial.mapRingHom (algebraMap K L))
local notation "μ" => (RingHom.comp (algebraMap K L) emb)
theorem mass80(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.secondG B=J^(2^4))(ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  U.natDegree<=4500->Mass (A.secondG B) U sites<=4354:=by
 intro U small
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide+kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hi:S.U.natDegree<=4500:=by omega
 let c:=S.U.natDegree/64
 have eq:c=max a.natDegree S.e.natDegree:=by unfold c;omega
 have cc:max S.e.natDegree a.natDegree<=c:=by omega
 have cp:IsCoprime S.e a:=by
  have d:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at d
  exact(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp d
 have st (n:ℕ)(rg:Range c n):Step μ (ψ a) (ψ S.e) n:=by
  have hd (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map _
  have rn:Range (max (ψ a).natDegree (ψ S.e).natDegree) n:=by rwa[hd,hd,<-eq]
  intro P Q dp dq av al low high
  exact cancelled μ (A74.uCbT μ) rn dp dq ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr f.en) (cp.map ψ) av al low high
 apply bound 4354
 by_cases sm:S.U.natDegree<=4354
 ·exact f.witness (f.direct _ sm)
 apply f.uAUa (15*c) 7 c 15 _ (st 7 (by unfold Range c;omega)) _ cc _ (by decide) (by decide)
 all_goals unfold c
 all_goals omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
section NewGrid
variable {F:Type} [Field F]{S:Source F}{a b p:F[X]}
private theorem mid47(f:Frame S 256 8192 a b p)
  (lo:4096< S.U.natDegree)(hi:S.U.natDegree<4480):
  Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=33:=by omega
 by_cases small:S.e.natDegree=16
 ·by_cases eq:S.U.natDegree=4224
  ·have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  ·have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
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
  obtain⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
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
structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16->31000<=y\/192*m<=2097152+67*y
 level64_47:H=64->(y<=8320/\5*m<=8192+3*y)\/65536+z<=8*y
 level32_51:H=32->y<=15744->384*m<=2097152+16*z+131*y
variable {D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
private theorem uAkU(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem evenCap79(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.secondG B=J^(2^4))(ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<4500 \/
    4096*Mass (A.secondG B) U sites<=2097152+2131*(U.natDegree:ℤ):=by
 intro U
 rcases pair76 A B 4 J e jn en gd ed num sites (by decide) with wide | small | sharp
 ·rcases tail16aux79 A B J e jn en gd ed num sites with high | low | paid
  ·exact Or.inl high
  ·exact False.elim ((not_lt_of_ge wide) low)
  ·exact Or.inr (Or.inr paid)
 ·exact Or.inr (Or.inl small)
 ·exact Or.inr (Or.inr sharp)
theorem caps47(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.secondG B=J^(2^j))(ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps47 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_⟩
 ·intro hh
  have h4:j=4:=uAkU _ 4 hh
  subst j
  exact uCRN A B J e jn en gd ed num sites
 ·intro hh
  have h6:j=6:=uAkU _ 6 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree<=8*U.natDegree
  ·exact .inr (by omega)
  have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
  change ((U.natDegree:ℤ)<=8320/\3*Mass (A.secondG B) U sites<=8448+(U.natDegree:ℤ))\/65536+(B.den.natDegree:ℤ)<=8*(U.natDegree:ℤ) at old
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree<=4096
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  ·have:=bound _ (f.witness (mid47 f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=uAkU _ 5 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=8192
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
  let c:=S.e.natDegree+S.U.natDegree/128
  let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
  have q:=f.smallSquare c (3*c) M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by unfold M;omega) (by omega)
  have:=bound _ (f.witness q)
  unfold M c at this
  omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:ubN}{s:ubh D}{p q r:K[X]}{R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem uCbX(data:A.TerminalData B r)(x:L)(m:ℤ){kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind)(pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1->n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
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
 ReserveRows75 x z db δ back \/
 ∃P:ℤ,ubf.uwV P/\
  (32<=P/\T60.uAYk P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) /\
  ubf.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem chargeRat629x79(A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (r:K[X])(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.secondG B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 let y:=yDegree (terminalCoordinates A B r)
 let z:ℚ:=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2
 let j:ℚ:=ucG.Mass (A.secondG B) U sites
 let c:ℚ:=(∑ x∈sites,uf0 5 J x:ℤ)
 y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256):=by
 dsimp only
 rw[<-uqq (A:=A) (B:=B) (r:=r),<-umx (A:=A) (B:=B) (r:=r)]
 have h:=ucG.full629 A B J e Jn en df gd ed num sites
 dsimp only at h
 exact_mod_cast h
theorem uCA6(data:A.TerminalData B r)(input:NativeInputs A r)
  (cut pole T₀:K[X])(cn:cut≠0)(pn:pole≠0)(tn:T₀≠0)(moved:um0 data cut pole T₀)
  (j:ℕ)(level:4<=j)(large:32<=((2^j:ℕ):ℤ))
  (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))
  (hpower:uADC data j)(dr74:rationalDerivative (rho data)=0)
  :u9V (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (ujD D cut pole) T₀.natDegree:=by
 right
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites:Finset L:=((
  ((((terminalSupport g∪terminalSupport rv)∪(terminalSupport k∪terminalSupport d)) ∪
   (terminalSupport y∪(uil D∪ui8 D)))∪terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)∪terminalSupport db)∪(terminalSupport dt∪terminalSupport ds) ∪
   (terminalSupport (ext A.layer.next)∪terminalSupport (T60.ur9 A))
 let joint:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sdt:terminalSupport dt⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)];exact spatialDegree_algebraMap _
 have sg:terminalSupport g⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have low:=umP D sites
 have charge:=u09 A B j J e Jn en df gPow dPow sites
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain⟨mn,dz,dy,dc⟩:=uAXL A B input.bn input.width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have levels:=(ubf.uASd j H rfl large).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ)(d':ubf.Line53)(lev:ubf.ubJ P H)
   (eligible:ubf.ub6 .even P d')(x:L)(_:x∈sites):
   0<=d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (uf0 j J x) (uem D x) (udQ D x) (ucY D x)
    (uhB D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain⟨kind,atSite⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 j J Jn x
  have hz:=uk9 j e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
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
  have bcz:kind=.zero->uem D x=0:=by intro h;subst kind;exact up1 atSite
  obtain⟨hh,h16,_,_⟩:=H_properties j level
  have one:=uAjE (D:=D) x
  rw[ai] at one
  have one0:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain⟨dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (uCbX data x m atSite pr)
  simp only[ubf.Line53.atSite,ubf.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=ubf.uBTM (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[ubf.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[ubf.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,osum,asum,ucW db sites sdb,ucW dt sites sdt,
    ucW ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim
 push_cast at claim
 refine⟨min H 2048,levels,⟨le_min large (by decide),?_⟩,?_⟩
 ·refine⟨?_,?_,?_⟩
  ·intro hp
   have hj:j=5:=by
    have val:H=32:=by omega
    have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
    exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
   subst j
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.fees74 data input J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine⟨_,_,claim.1,?_,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   exact fees
   have hc:=chargeRat629x79 A B r J e Jn en df gPow dPow num43 sites
   simp only[terminalCoordinates] at hc ⊢
   push_cast at hc ⊢
   exact hc
  ·intro hp
   have hH:H=64\/H=128\/H=256:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only[H];exact_mod_cast small
    omega
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.fees76 data input j hj hH J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   have eq:min H 2048=H:=min_eq_left (by omega)
   refine⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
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
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.feesHigh79 data input j hj hH J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   exact fees
 simp only[terminalCoordinates]
 push_cast
 exact⟨_,_,_,_,claim⟩
section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
theorem payRange80{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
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
theorem payMotion80{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=100000120*i-112254791*v+56196762*k+35299593*r-10625191*e-41392866*w+3208420*(a-a%2)-14670041*g+13294509*c-189085852*db+117360333*D-72372604*ds+1531947*H+54496667*(if 0<g then e else 0):=by
 obtain⟨h,hp,dt,d0,bp,raw,one,two,fee80,hs80,hold78⟩:=h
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
  rcases zz0 with big|sm
  ·refine .inl ⟨big,?_⟩
   clear*-src1 vz iv big en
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
 change 0<=100000120*i-112254791*v+56196762*k+35299593*r-10625191*e-41392866*w+3208420*(2*A)-14670041*g+13294509*c-189085852*db+117360333*D-72372604*ds+1531947*H+54496667*Zh
 by_contra! hn
 have hf:100000120*i-112254791*v+56196762*k+35299593*r-10625191*e-41392866*w+3208420*(2*A)-14670041*g+13294509*c-189085852*db+117360333*D-72372604*ds+1531947*H+54496667*Zh<=-1:=by clear*-hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 ·rcases zz with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
   ·linarith only[hf,q1z0x0,q3z0x0]
   ·rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3,q4z1x4⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3,q4z2x4⟩|⟨q4z3x0,q4z3x1,q4z3x2,q4z3x3,q4z3x4,q4z3x5⟩
    ·linarith only[hf,q1z0x0,q4z0]
    ·linarith only[hf,ii,bn,vn,hp,dt,d0,c1,b1,s0,dlow,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z1x0,q4z1x1]
    ·rcases q4z2x4 with q5z0|q5z1
     ·linarith only[hf,ii,bn,vn,rn,hp,dt,d0,nlo,c1,s0,af,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z2x1,q5z0]
     ·rcases size with q7z0|q7z1
      ·linarith only[hf,q1z0x0,q7z0]
      ·rcases q7z1 with q9z0|⟨q9z1x0,q9z1x1⟩
       ·rcases ugX N (0) with q10z0|q10z1
        ·linarith only[hf,ii,bn,vn,cn,hp,dt,d0,s0,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z2x1,q4z2x2,q5z1,q10z0]
        ·linarith only[hf,ii,bn,vn,rn,cn,hp,dt,d0,nlo,s0,so2,q0z0,q1z0x1,q3z1x1,q4z2x1,q9z0,q10z1]
       ·linarith only[hf,ii,bn,vn,rn,hp,dt,d0,nlo,s0,so2,q0z0,q1z0x1,q3z1x1,q4z2x1,q5z1,q9z1x0,q9z1x1]
    ·rcases ugX B (0) with q5z0|q5z1
     ·linarith only[hf,bn,vn,iv,so,an,eqL,b1,q1z0x0,q4z3x0,q4z3x1,q5z0]
     ·rcases ugX r (10) with q6z0|q6z1
      ·linarith only[hf,vn,iv,an,q1z0x0,q4z3x1,q4z3x2,q6z0]
      ·rcases ugX Lq (2) with q7z0|q7z1
       ·rcases ugX R (5) with q8z0|q8z1
        ·linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q1z0x0,q4z3x1,q7z0,q8z0]
        ·rcases ugX w (19) with q9z0|q9z1
         ·rcases av1 with q10z0|q10z1
          ·rcases ugX R (6) with q11z0|q11z1
           ·linarith only[hf,ii,hp,dt,d0,c1,eqL,b0,er0,s0,dlow,af,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z0]
           ·linarith only[hf,ii,en,hp,dt,c1,eqL,b0,er0,s0,dlow,af,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z1]
          ·linarith only[hf,ii,bn,hp,dt,a0,c1,eqL,b0,s0,dlow,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q10z1]
         ·rcases size with q10z0|q10z1
          ·linarith only[hf,q1z0x0,q10z0]
          ·rcases q10z1 with q11z0|⟨q11z1x0,q11z1x1⟩
           ·rcases ugX A (0) with q13z0|q13z1
            ·rcases ugX i (0) with q14z0|q14z1
             ·linarith only[hf,bn,vn,so,a1,eqL,q4z3x1,q7z0,q9z1,q11z0,q13z0,q14z0]
             ·linarith only[hf,vn,cn,hp,dt,a1,eqL,b0,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q8z1,q11z0,q13z0,q14z1]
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
            ·rcases ugX k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases ugX R (5) with q15z0|q15z1
              ·rcases ugX Lq (3) with q16z0|q16z1
               ·rcases ugX i (0) with q19z0|q19z1
                ·rcases ugX w (21) with q20z0|q20z1
                 ·rcases q11z2x0 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8
                  ·linarith only[hf,q19z0,q21z0]
                  ·linarith only[hf,eqL,q6z1,q7z1,q20z0,q21z1]
                  ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q4z3x1,q15z0,q16z0,q21z2]
                  ·linarith only[hf,q6z1,q21z3]
                  ·linarith only[hf,eu,er0,q15z0,q21z4]
                  ·linarith only[hf,q7z1,q21z5]
                  ·linarith only[hf,q16z0,q21z6]
                  ·linarith only[hf,q9z0,q21z7]
                  ·linarith only[hf,ii,cn,dt,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q6z1,q7z1,q9z0,q12z0,q13z0,q15z0,q20z0,q21z8]
                 ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q20z1]
                ·linarith only[hf,cn,hp,dt,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q5z1,q9z0,q12z0,q13z0,q14z1,q15z0,q16z0,q19z1]
               ·linarith only[hf,ii,cn,hp,dt,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x3,q6z1,q9z0,q12z0,q13z0,q15z0,q16z1]
              ·rcases ugX Lq (3) with q16z0|q16z1
               ·rcases ugX R (6) with q17z0|q17z1
                ·rcases ugX A (0) with q18z0|q18z1
                 ·linarith only[hf,ii,en,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z0]
                 ·rcases ugX w (22) with q19z0|q19z1
                  ·rcases q11z2x1 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8
                   ·linarith only[hf,vn,cn,hp,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q5z1,q7z1,q9z0,q12z0,q15z1,q18z1,q19z0,q20z0]
                   ·linarith only[hf,en,eqL,er0,q7z1,q15z1,q19z0,q20z1]
                   ·linarith only[hf,ii,cn,hp,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q12z0,q13z0,q16z0,q17z0,q18z1,q20z2]
                   ·linarith only[hf,en,er0,q15z1,q20z3]
                   ·linarith only[hf,ii,cn,hp,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z0,q18z1,q19z0,q20z4]
                   ·linarith only[hf,q7z1,q20z5]
                   ·linarith only[hf,q16z0,q20z6]
                   ·linarith only[hf,q9z0,q20z7]
                   ·linarith only[hf,ii,en,cn,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z1,q19z0,q20z8]
                  ·rcases ugX i (0) with q20z0|q20z1
                   ·rcases ugX A (1) with q21z0|q21z1
                    ·linarith only[hf,a1,er0,q4z3x1,q4z3x3,q9z0,q17z0,q19z1,q20z0,q21z0]
                    ·rcases ugX w (23) with q22z0|q22z1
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
                      ·linarith only[hf,ii,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q7z1,q12z0,q13z0,q17z0,q21z1,q22z0,new0b9]
                     ·linarith only[hf,eu,er0,q4z3x3,q9z0,q17z0,q20z0,q22z1]
                   ·linarith only[hf,cn,hp,a1,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q12z0,q13z0,q14z1,q15z1,q16z0,q20z1]
                ·rcases q4z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                 ·linarith only[hf,q12z0,q18z0]
                 ·linarith only[hf,q1z0x0,q18z1]
                 ·linarith only[hf,ii,en,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z2]
                 ·linarith only[hf,ii,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z3]
                 ·rcases ugX w (24) with q19z0|q19z1
                  ·linarith only[hf,ii,en,cn,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z4,q19z0]
                  ·linarith only[hf,vn,en,cn,a1,eqL,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q12z0,q18z4,q19z1]
               ·linarith only[hf,ii,en,cn,hp,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q9z0,q12z0,q13z0,q15z1,q16z1]
            ·rcases ugX v (0) with q15z0|q15z1
             ·rcases ugX R (5) with q16z0|q16z1
              ·rcases ugX i (0) with q17z0|q17z1
               ·linarith only[hf,eu,er0,q1z0x0,q4z3x1,q4z3x3,q13z1,q16z0,q17z0]
               ·linarith only[hf,cn,hp,dt,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q6z1,q7z1,q9z0,q12z0,q13z1,q15z0,q17z1]
              ·linarith only[hf,ii,en,cn,hp,dt,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z1]
             ·linarith only[hf,ii,cn,hp,dt,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q7z1,q9z0,q12z0,q13z1,q15z1]
           ·linarith only[hf,q4z3x0,q12z1]
           ·linarith only[hf,bn,vn,en,cn,hp,d0,a1,b1,s0,dlow,so2,q0z0,q1z0x0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q12z2]
           ·rcases ugX S (0) with q13z0|q13z1
            ·rcases ugX k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases ugX R (6) with q15z0|q15z1
              ·rcases ugX Lq (3) with q17z0|q17z1
               ·rcases ugX ds (0) with q18z0|q18z1
                ·rcases ugX i (0) with q19z0|q19z1
                 ·rcases ugX R (5) with q20z0|q20z1
                  ·rcases av1 with q21z0|q21z1
                   ·rcases ugX w (21) with q22z0|q22z1
                    ·rcases q11z2x0 with q23z0|q23z1|q23z2|q23z3|q23z4|q23z5|q23z6|q23z7|q23z8
                     ·linarith only[hf,q19z0,q23z0]
                     ·linarith only[hf,eqL,q6z1,q7z1,q22z0,q23z1]
                     ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q4z3x1,q17z0,q20z0,q23z2]
                     ·linarith only[hf,q6z1,q23z3]
                     ·linarith only[hf,eu,er0,q20z0,q23z4]
                     ·linarith only[hf,q7z1,q23z5]
                     ·linarith only[hf,q17z0,q23z6]
                     ·linarith only[hf,q9z0,q23z7]
                     ·linarith only[hf,ii,cn,dt,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q6z1,q7z1,q9z0,q18z0,q20z0,q21z0,q22z0,q23z8]
                    ·linarith only[hf,eu,er0,q4z3x3,q9z0,q19z0,q20z0,q22z1]
                   ·linarith only[hf,eu,er0,q1z0x0,q4z3x1,q4z3x3,q19z0,q20z0,q21z1]
                  ·rcases ugX w (23) with q21z0|q21z1
                   ·rcases av1 with q22z0|q22z1
                    ·rcases ugX A (1) with q23z0|q23z1
                     ·rcases q11z2x1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8
                      ·linarith only[hf,q19z0,q24z0]
                      ·linarith only[hf,vn,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q19z0,q20z1,q24z1]
                      ·linarith only[hf,ii,en,cn,hp,dt,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q9z0,q15z0,q17z0,q18z0,q22z0,q24z2]
                      ·linarith only[hf,en,er0,q20z1,q24z3]
                      ·linarith only[hf,ii,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z0,q18z0,q22z0,q23z0,q24z4]
                      ·linarith only[hf,q7z1,q24z5]
                      ·linarith only[hf,q17z0,q24z6]
                      ·linarith only[hf,q9z0,q24z7]
                      ·rcases ugX e (0) with q25z0|q25z1
                       ·rcases ugX A (0) with q26z0|q26z1
                        ·linarith only[hf,ii,en,cn,a1,eqL,er0,dlow,zlo,q0z0,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q22z0,q24z8,q26z0]
                        ·rcases ugX w (22) with q27z0|q27z1
                         ·linarith only[hf,ii,en,cn,eqL,er0,dlow,zlo,q0z0,q5z1,q7z1,q9z0,q18z0,q20z1,q22z0,q24z8,q26z1,q27z0]
                         ·linarith only[hf,er0,q4z3x3,q9z0,q15z0,q19z0,q25z0,q27z1]
                       ·linarith only[hf,ii,cn,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q22z0,q23z0,q24z8,q25z1]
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
                      ·linarith only[hf,ii,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q3z1x1,q4z3x1,q5z1,q7z1,q15z0,q18z0,q21z0,q22z0,q23z1,new0b9]
                    ·linarith only[hf,ii,en,cn,hp,dt,eqL,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q18z0,q20z1,q22z1]
                   ·linarith only[hf,eu,er0,q4z3x3,q9z0,q15z0,q19z0,q21z1]
                 ·linarith only[hf,eu,cn,hp,dt,a1,eqL,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q9z0,q14z1,q17z0,q18z0,q19z1]
                ·linarith only[hf,vn,iv,eu,er0,af,q1z0x0,q4z3x1,q12z3,q13z0,q15z0,q18z1]
               ·linarith only[hf,ii,cn,hp,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q4z3x3,q9z0,q12z3,q13z0,q15z0,q17z1]
              ·rcases av1 with q16z0|q16z1
               ·rcases ugX Lq (3) with q17z0|q17z1
                ·rcases ugX A (4) with q19z0|q19z1
                 ·rcases ugX R (7) with q20z0|q20z1
                  ·rcases ugX A (2) with q21z0|q21z1
                   ·rcases fee80 with new0b0|⟨new0b1x0,new0b1x1⟩
                    ·linarith only[hf,ii,en,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z1,q16z0,q21z0,new0b0]
                    ·linarith only[hf,ii,en,cn,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z3,q13z0,q15z1,q16z0,q21z0,new0b1x0]
                   ·rcases ugX ds (0) with q22z0|q22z1
                    ·rcases ugX k (13) with q23z0|q23z1
                     ·linarith only[hf,vn,iv,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q15z1,q23z0]
                     ·rcases q4z3x4 with q24z0|q24z1|q24z2|q24z3|q24z4
                      ·linarith only[hf,q22z0,q24z0]
                      ·linarith only[hf,q1z0x0,q24z1]
                      ·linarith only[hf,ii,cn,hp,a0,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q15z1,q16z0,q21z1,q22z0,q24z2]
                      ·linarith only[hf,ii,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q15z1,q16z0,q22z0,q24z3]
                      ·linarith only[hf,ii,en,cn,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q16z0,q17z0,q20z0,q21z1,q22z0,q23z1,q24z4]
                    ·linarith only[hf,ii,eu,cn,hp,eqL,er0,dlow,q0z0,q3z1x1,q5z1,q7z1,q9z0,q12z3,q13z0,q16z0,q20z0,q21z1,q22z1]
                  ·rcases fee80 with new0b0|⟨new0b1x0,new0b1x1⟩
                   ·linarith only[hf,ii,en,cn,hp,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q16z0,q19z0,q20z1,new0b0]
                   ·linarith only[hf,ii,en,cn,a1,eqL,er0,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z3,q13z0,q16z0,q19z0,q20z1,new0b1x0]
                 ·rcases ugX k (14) with q20z0|q20z1
                  ·rcases q4z3x4 with q21z0|q21z1|q21z2|q21z3|q21z4
                   ·rcases fee80 with new0b0|⟨new0b1x0,new0b1x1⟩
                    ·linarith only[hf,q21z0,new0b0]
                    ·linarith only[hf,bn,vn,cn,eqL,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q5z1,q7z1,q9z0,q12z3,q13z0,q19z1,q20z0,q21z0,new0b1x1]
                   ·linarith only[hf,q1z0x0,q21z1]
                   ·linarith only[hf,eu,a0,eqL,q4z3x1,q7z1,q9z0,q19z1,q20z0,q21z2]
                   ·linarith only[hf,eu,a0,eqL,q4z3x1,q4z3x3,q7z1,q9z0,q19z1,q20z0,q21z3]
                   ·linarith only[hf,bn,vn,en,cn,a0,eqL,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q5z1,q7z1,q9z0,q13z0,q19z1,q21z4]
                  ·rcases fee80 with new0b0|⟨new0b1x0,new0b1x1⟩
                   ·linarith only[hf,ii,en,cn,hp,a1,eqL,dlow,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q16z0,q17z0,q19z1,q20z1,new0b0]
                   ·linarith only[hf,ii,bn,en,cn,eqL,s1,dlow,so2,q0z0,q3z1x1,q4z3x1,q5z1,q9z0,q13z0,q16z0,q17z0,q19z1,q20z1,new0b1x1]
                ·linarith only[hf,ii,en,cn,hp,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q9z0,q12z3,q13z0,q15z1,q16z0,q17z1]
               ·linarith only[hf,ii,en,cn,hp,dt,eqL,b1,er0,dlow,af,q0z0,q1z0x1,q3z1x1,q4z3x1,q7z1,q9z0,q13z0,q15z1,q16z1]
            ·rcases ugX A (5) with sp0|sp0
             ·linarith only[hf,ii,bn,cn,hp,a1,eqL,b1,s0,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q7z1,q9z0,q12z3,q13z1,sp0]
             ·linarith only[hf,ii,bn,en,cn,hp,eqL,b1,s0,dlow,so2,q0z0,q1z0x1,q3z1x1,q7z1,q9z0,q12z3,q13z1,sp0]
         ·rcases ugX S (0) with q10z0|q10z1
          ·rcases ugX C (0) with q11z0|q11z1
           ·linarith only[hf,eqC,q9z1x0,q9z1x1,q11z0]
           ·rcases ugX G (2) with q12z0|q12z1
            ·linarith only[hf,bn,vn,en,an,hp,dt,d0,eqG,eqC,b1,dlow,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q10z0,q11z1,q12z0]
            ·rcases ugX B (3) with q13z0|q13z1
             ·linarith only[hf,bn,vn,en,so,an,hp,dt,eqG,eqC,eqL,b1,dlow,af,q0z0,q1z0x1,q3z1x1,q4z3x1,q10z0,q11z1,q12z1,q13z0]
             ·rcases ugX Lq (8) with q14z0|q14z1
              ·linarith only[hf,bn,vn,en,so,hp,dt,eqC,eqL,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q10z0,q11z1,q13z1,q14z0]
              ·rcases ugX C (1) with q15z0|q15z1
               ·linarith only[hf,ii,hp,dt,eqC,eqL,b1,s1,dlow,af,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q4z3x3,q9z1x1,q10z0,q14z1,q15z0]
               ·linarith only[hf,bn,vn,en,so,hp,dt,eqC,c1,b1,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q10z0,q15z1]
          ·linarith only[hf,bn,vn,en,hp,dt,b1,s0,dlow,af,so2,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q9z1x0,q9z1x1,q10z1]
  ·rcases matchZ with ⟨q2z0x0,q2z0x1⟩|⟨q2z1x0,q2z1x1⟩
   ·rcases ugX R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases ugX Lq (-1) with q4z0|q4z1
     ·linarith only[hf,ii,bn,iv,eu,cn,hp,dt,d0,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q2z0x0,q4z0]
     ·rcases ugX B (-1) with q5z0|q5z1
      ·linarith only[hf,b1,q4z1,q5z0]
      ·rcases ugX e (0) with q6z0|q6z1
       ·rcases q1z1x2 with q7z0|⟨q7z1x0,q7z1x1,q7z1x2⟩
        ·linarith only[hf,ii,bn,rn,cn,hp,dt,d0,eqL,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q6z0,q7z0]
        ·linarith only[hf,ii,bn,iv,cn,hp,dt,d0,eqL,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z0,q7z1x0,q7z1x1]
       ·rcases ugX R (0) with q7z0|q7z1
        ·rcases q1z1x2 with q8z0|⟨q8z1x0,q8z1x1,q8z1x2⟩
         ·rcases ugX Lq (0) with q9z0|q9z1
          ·rcases ugX S (0) with q11z0|q11z1
           ·rcases ugX w (0) with q12z0|q12z1
            ·linarith only[hf,ii,cn,hp,dt,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q12z0]
            ·rcases ugX i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,eqL,er0,q7z0,q9z0,q12z1,q13z0]
             ·rcases ugX w (1) with q14z0|q14z1
              ·linarith only[hf,cn,hp,dt,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q13z1,q14z0]
              ·linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q7z0,q9z0,q14z1]
           ·linarith only[hf,ii,eu,cn,hp,dt,eqL,er0,s0,dlow,det,zlo,q0z0,q2z0x0,q5z1,q7z0,q8z0,q9z0,q11z1]
          ·linarith only[hf,ii,eu,cn,hp,dt,eqL,b1,er0,s0,dlow,det,zlo,q0z0,q1z1x0,q2z0x0,q7z0,q8z0,q9z1]
         ·linarith only[hf,eu,er0,q7z0,q8z1x0]
        ·rcases ugX Lq (0) with q8z0|q8z1
         ·linarith only[hf,ii,bn,vn,cn,hp,dt,d0,eqL,er0,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z1,q7z1,q8z0]
         ·linarith only[hf,ii,bn,iv,cn,hp,dt,eqL,b1,er0,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q6z1,q7z1,q8z1]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,q2z1x0,q3z0]
    ·linarith only[hf,ii,bn,vn,hp,dt,d0,c1,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z1x0,q2z1x1,q3z1x1]
    ·rcases q3z2x4 with q4z0|q4z1
     ·linarith only[hf,bn,vn,iv,rn,hp,dt,d0,nlo,c1,s0,af,so2,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z0]
     ·rcases ugX N (0) with q5z0|q5z1
      ·linarith only[hf,bn,vn,iv,hp,dt,d0,c1,s0,so2,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q3z2x2,q4z1,q5z0]
      ·rcases ugX G (1) with q6z0|q6z1
       ·linarith only[hf,ii,bn,vn,rn,cn,hp,dt,d0,nlo,eqG,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q5z1,q6z0]
       ·linarith only[hf,bn,vn,iv,rn,hp,dt,d0,nlo,eqG,c1,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q4z1,q6z1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases ugX B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,ii,rn,an,cn,hp,dt,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6,q1z1]
theorem pay_fit79{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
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
  rcases zz0 with big|sm
  ·refine .inl ⟨big,?_⟩
   clear*-src1 vz iv big en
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
     ·rcases ugX N (0) with q5z0|q5z1
      ·linarith only[hf,dt,d0,bn,vn,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q2z2x1,q3z1x0,q3z1x1,q4z1,q5z0]
      ·linarith only[hf,dt,d0,ii,bn,vn,rn,cn,nlo,c1,s0,so2,zlo,q0z0,q2z2x1,q3z1x1,q5z1]
   ·rcases ugX B (0) with q3z0|q3z1
    ·linarith only[hf,bn,vn,iv,so,an,eqL,b1,q1z0x0,q2z3x0,q2z3x1,q3z0]
    ·rcases matchZ with ⟨q4z0x0,q4z0x1⟩|⟨q4z1x0,q4z1x1⟩
     ·linarith only[hf,q1z0x0,q4z0x0]
     ·rcases size with q5z0|q5z1
      ·linarith only[hf,q1z0x0,q4z1x0,q5z0]
      ·rcases ugX r (10) with q6z0|q6z1
       ·linarith only[hf,dt,d0,vn,eu,a0,q1z0x0,q1z0x1,q2z3x1,q2z3x2,q4z1x0,q6z0]
       ·rcases q5z1 with q9z0|⟨q9z1x0,q9z1x1⟩
        ·rcases ugX B (1) with q11z0|q11z1
         ·rcases sh with q12z0|q12z1|q12z2|q12z3
          ·rcases ugX Lq (2) with q14z0|q14z1
           ·rcases ugX r (12) with q15z0|q15z1
            ·linarith only[hf,bn,vn,iv,so,an,eqL,q1z0x0,q2z3x1,q4z1x0,q14z0,q15z0]
            ·rcases ugX i (0) with q16z0|q16z1
             ·rcases ugX k (9) with q17z0|q17z1
              ·linarith only[hf,dt,bn,vn,so,an,cn,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q12z0,q16z0,q17z0]
              ·rcases vz with q18z0|q18z1|q18z2
               ·rcases ugX e (0) with q19z0|q19z1
                ·rcases ugX R (6) with q20z0|q20z1
                 ·linarith only[hf,er0,q15z1,q19z0,q20z0]
                 ·rcases ugX A (0) with q21z0|q21z1
                  ·linarith only[hf,ii,bi,en,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q17z1,q18z0,q20z1,q21z0]
                  ·linarith only[hf,ii,bn,vn,en,so,cn,eqL,er0,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q20z1,q21z1]
                ·linarith only[hf,dt,ii,vn,so,cn,eqL,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q17z1,q19z1]
               ·linarith only[hf,q1z0x0,q4z1x0,q18z1]
               ·linarith only[hf,dt,ii,vn,so,cn,eqL,dlow,q0z0,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q17z1,q18z2]
             ·linarith only[hf,dt,vn,so,cn,a1,eqL,dlow,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q14z0,q15z1,q16z1]
           ·rcases ugX k (12) with q15z0|q15z1
            ·linarith only[hf,vn,eu,eqL,q1z0x1,q2z3x3,q6z1,q9z0,q14z1,q15z0]
            ·rcases ugX R (5) with q16z0|q16z1
             ·rcases ugX w (21) with q17z0|q17z1
              ·linarith only[hf,dt,ii,bi,cn,eqL,er0,dlow,q0z0,q2z3x2,q3z1,q4z1x1,q6z1,q9z0,q12z0,q14z1,q16z0,q17z0]
              ·rcases ugX i (0) with q18z0|q18z1
               ·linarith only[hf,eu,er0,q2z3x3,q9z0,q16z0,q17z1,q18z0]
               ·linarith only[hf,bi,iv,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x1,q4z1x1,q6z1,q9z0,q11z0,q12z0,q15z1,q16z0,q18z1]
             ·rcases ugX N (-1) with q17z0|q17z1
              ·rcases av1 with q18z0|q18z1
               ·rcases ugX A (1) with q19z0|q19z1
                ·rcases ugX A (0) with q21z0|q21z1
                 ·linarith only[hf,ii,bi,vn,cn,a1,eqL,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z0,q14z1,q16z1,q21z0]
                 ·rcases ugX w (22) with q22z0|q22z1
                  ·linarith only[hf,ii,bi,cn,eqL,er0,dlow,zlo,zhi,q0z0,q3z1,q9z0,q12z0,q14z1,q16z1,q18z0,q21z1,q22z0]
                  ·linarith only[hf,vn,a1,er0,q1z0x1,q2z3x1,q2z3x3,q9z0,q16z1,q19z0,q22z1]
                ·rcases ugX w (23) with q20z0|q20z1
                 ·linarith only[hf,ii,bi,cn,nhi,a0,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q12z0,q17z0,q18z0,q19z1,q20z0]
                 ·rcases src1 with q21z0|q21z1|q21z2
                  ·linarith only[hf,q1z0x0,q4z1x0,q21z0]
                  ·rcases ugX k (13) with q22z0|q22z1
                   ·linarith only[hf,nhi,eqL,dlow,zlo,zhi,q2z3x3,q3z1,q9z0,q17z0,q20z1,q21z1,q22z0]
                   ·linarith only[hf,ii,bi,cn,a1,eqL,b1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q12z0,q18z0,q20z1,q22z1]
                  ·linarith only[hf,bi,cn,nhi,a1,eqL,dlow,q0z0,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q12z0,q15z1,q17z0,q18z0,q20z1,q21z2]
               ·linarith only[hf,ii,bi,cn,nhi,a1,eqL,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q3z1,q9z0,q12z0,q16z1,q17z0,q18z1]
              ·linarith only[hf,ii,bi,eu,cn,nlo,a1,eqL,er0,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q12z0,q14z1,q16z1,q17z1]
          ·linarith only[hf,q2z3x0,q12z1]
          ·linarith only[hf,dt,bn,vn,iv,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q4z1x0,q4z1x1,q11z0,q12z2]
          ·rcases ugX S (0) with q13z0|q13z1
           ·rcases ugX Lq (2) with q14z0|q14z1
            ·rcases ugX r (12) with q15z0|q15z1
             ·linarith only[hf,bn,vn,iv,so,an,eqL,q1z0x0,q2z3x1,q4z1x0,q14z0,q15z0]
             ·rcases ugX R (6) with q16z0|q16z1
              ·rcases ugX i (0) with q17z0|q17z1
               ·rcases ugX w (19) with q18z0|q18z1
                ·linarith only[hf,dt,ii,bi,so,cn,a0,eqL,er0,dlow,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q14z0,q15z1,q16z0,q18z0]
                ·linarith only[hf,bn,vn,eu,so,eqL,er0,q14z0,q16z0,q17z0,q18z1]
               ·linarith only[hf,dt,d0,vn,cn,a1,eqL,er0,dlow,so2,q0z0,q2z3x1,q3z1,q4z1x1,q9z0,q13z0,q14z0,q15z1,q16z0,q17z1]
              ·rcases ugX A (0) with q17z0|q17z1
               ·linarith only[hf,dt,ii,bi,cn,a1,eqL,er0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q13z0,q16z1,q17z0]
               ·linarith only[hf,d0,ii,bn,vn,cn,eqL,er0,dlow,so2,zlo,q0z0,q3z1,q4z1x1,q9z0,q13z0,q14z0,q16z1,q17z1]
            ·rcases ugX A (2) with q15z0|q15z1
             ·rcases ugX R (6) with q16z0|q16z1
              ·rcases ugX ds (0) with q17z0|q17z1
               ·rcases ugX v (0) with q18z0|q18z1
                ·rcases ugX A (0) with q19z0|q19z1
                 ·rcases ugX R (5) with q20z0|q20z1
                  ·rcases ugX w (21) with q21z0|q21z1
                   ·linarith only[hf,dt,ii,bi,cn,eqL,er0,dlow,q0z0,q3z1,q4z1x1,q6z1,q9z0,q14z1,q17z0,q18z0,q20z0,q21z0]
                   ·rcases ugX i (0) with q22z0|q22z1
                    ·linarith only[hf,eu,er0,q2z3x3,q9z0,q20z0,q21z1,q22z0]
                    ·linarith only[hf,bi,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1,q4z1x1,q6z1,q9z0,q14z1,q17z0,q18z0,q19z0,q20z0,q22z1]
                  ·linarith only[hf,ii,bi,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q2z3x1,q3z1,q9z0,q14z1,q17z0,q18z0,q19z0,q20z1]
                 ·rcases ugX w (22) with q20z0|q20z1
                  ·linarith only[hf,ii,bi,cn,a0,eqL,dlow,zlo,q0z0,q1z0x0,q2z3x1,q3z1,q4z1x0,q4z1x1,q14z1,q17z0,q18z0,q19z1,q20z0]
                  ·rcases ugX R (5) with q21z0|q21z1
                   ·linarith only[hf,vn,eu,er0,q1z0x1,q2z3x3,q9z0,q20z1,q21z0]
                   ·rcases ugX e (0) with q22z0|q22z1
                    ·linarith only[hf,vn,er0,q1z0x1,q2z3x3,q9z0,q16z0,q20z1,q22z0]
                    ·linarith only[hf,bi,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q14z1,q15z0,q17z0,q18z0,q21z1,q22z1]
                ·linarith only[hf,bi,iv,eu,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q2z3x2,q3z1,q4z1x1,q9z0,q14z1,q16z0,q17z0,q18z1]
               ·linarith only[hf,vn,iv,eu,er0,af,q1z0x0,q2z3x1,q4z1x0,q12z3,q13z0,q16z0,q17z1]
              ·linarith only[hf,ii,bi,cn,a1,eqL,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z0,q14z1,q15z0,q16z1]
             ·rcases av1 with q16z0|q16z1
              ·rcases ugX D (-1) with q17z0|q17z1
               ·rcases ugX k (14) with q18z0|q18z1
                ·rcases ugX ds (0) with q20z0|q20z1
                 ·rcases ugX k (13) with q21z0|q21z1
                  ·linarith only[hf,bi,vn,cn,a0,eqL,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1,q4z1x1,q9z0,q14z1,q15z1,q20z0,q21z0]
                  ·linarith only[hf,ii,bi,cn,a1,eqL,b1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q15z1,q16z0,q20z0,q21z1]
                 ·linarith only[hf,vn,cn,a1,eqL,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z0,q17z0,q18z0,q20z1]
                ·linarith only[hf,ii,bi,cn,a1,eqL,b1,s1,dlow,zlo,q0z0,q2z3x1,q4z1x1,q9z0,q11z0,q13z0,q15z1,q16z0,q18z1]
               ·linarith only[hf,bi,cn,a1,eqL,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q12z3,q13z0,q14z1,q15z1,q16z0,q17z1]
              ·linarith only[hf,a0,q15z1,q16z1]
           ·linarith only[hf,dt,ii,bi,cn,a1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q3z1,q4z1x1,q9z0,q12z3,q13z1]
         ·linarith only[hf,dt,ii,bi,cn,a0,eqL,b0,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q9z0,q11z1]
        ·rcases ugX C (0) with q10z0|q10z1
         ·linarith only[hf,eqC,q9z1x0,q9z1x1,q10z0]
         ·rcases ugX G (2) with q11z0|q11z1
          ·linarith only[hf,dt,bi,vn,iv,so,an,eqG,eqC,b1,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q4z1x1,q10z1,q11z0]
          ·rcases ugX Lq (7) with q12z0|q12z1
           ·linarith only[hf,dt,bn,vn,so,an,eqG,eqC,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q4z1x1,q10z1,q11z1,q12z0]
           ·rcases ugX B (3) with q13z0|q13z1
            ·linarith only[hf,b1,q12z1,q13z0]
            ·rcases ugX Lq (8) with q14z0|q14z1
             ·linarith only[hf,dt,bi,vn,so,eqG,c1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x2,q4z1x1,q11z1,q13z1,q14z0]
             ·rcases ugX C (1) with q15z0|q15z1
              ·linarith only[hf,dt,ii,bi,a0,eqC,c1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x3,q4z1x1,q14z1,q15z0]
              ·linarith only[hf,dt,d0,bi,vn,a0,eqC,c1,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q2z3x2,q4z1x1,q15z1]
  ·rcases q1z1x3 with q2z0|q2z1
   ·rcases ugX B (-1) with q3z0|q3z1
    ·linarith only[hf,dt,ii,bi,iv,eu,kn,cn,c1,eqL,b1,s0,det,so2,zlo,q0z0,q2z0,q3z0]
    ·rcases ugX R (-1) with q4z0|q4z1
     ·linarith only[hf,eu,rn,er0,q4z0]
     ·rcases gl with q5z0|q5z1
      ·rcases q1z1x2 with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       ·rcases ugX e (0) with q7z0|q7z1
        ·rcases ugX Lq (0) with q8z0|q8z1
         ·linarith only[hf,dt,bi,vn,rn,so,cn,eqL,s0,det,so2,zlo,q0z0,q2z0,q5z0,q7z0,q8z0]
         ·linarith only[hf,dt,bi,iv,rn,cn,eqL,s0,so2,zlo,q0z0,q1z1x0,q2z0,q5z0,q6z0,q7z0,q8z1]
        ·rcases ugX Lq (0) with q8z0|q8z1
         ·rcases ugX k (-1) with q9z0|q9z1
          ·linarith only[hf,d0,bn,vn,iv,eqL,b0,er0,s0,so2,q3z1,q4z1,q7z1,q9z0]
          ·rcases ugX R (0) with q10z0|q10z1
           ·rcases ugX S (0) with q11z0|q11z1
            ·rcases ugX A (1) with q12z0|q12z1
             ·rcases ugX ds (0) with q13z0|q13z1
              ·rcases ugX i (0) with q14z0|q14z1
               ·rcases ugX w (0) with q15z0|q15z1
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
         ·rcases ugX N (0) with q9z0|q9z1
          ·linarith only[hf,dt,d0,bn,vn,iv,cn,nlo,s0,so2,zlo,q0z0,q5z1,q6z2x1,q7z1x0,q7z1x1,q8z1,q9z0]
          ·linarith only[hf,dt,d0,ii,bn,vn,rn,cn,nlo,c1,s0,so2,zlo,q0z0,q6z2x1,q7z1x1,q9z1]
       ·linarith only[hf,q1z1x0,q6z3x0]
   ·rcases ugX R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases ugX D (1) with q4z0|q4z1
     ·rcases ugX N (0) with q5z0|q5z1
      ·rcases gp with q6z0|⟨q6z1x0,q6z1x1,q6z1x2,q6z1x3,q6z1x4⟩|⟨q6z2x0,q6z2x1,q6z2x2,q6z2x3,q6z2x4⟩|⟨q6z3x0,q6z3x1,q6z3x2,q6z3x3,q6z3x4,q6z3x5⟩
       ·rcases ugX Lq (-1) with q7z0|q7z1
        ·linarith only[hf,dt,ii,bi,iv,eu,kn,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q3z1,q6z0,q7z0]
        ·rcases ugX e (0) with q8z0|q8z1
         ·linarith only[hf,dt,ii,bn,vn,rn,so,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q8z0]
         ·rcases ugX w (0) with q9z0|q9z1
          ·rcases q1z1x2 with q10z0|⟨q10z1x0,q10z1x1,q10z1x2⟩
           ·rcases ugX S (0) with q11z0|q11z1
            ·linarith only[hf,dt,ii,bi,eu,cn,eqL,er0,det,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q9z0,q10z0,q11z0]
            ·linarith only[hf,dt,bi,eu,cn,eqL,er0,s0,det,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q9z0,q10z0,q11z1]
           ·linarith only[hf,dt,d0,ii,bi,eu,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q9z0,q10z1x0,q10z1x1]
          ·rcases q1z1x2 with q10z0|⟨q10z1x0,q10z1x1,q10z1x2⟩
           ·rcases ugX R (0) with q11z0|q11z1
            ·rcases ugX Lq (0) with q12z0|q12z1
             ·rcases ugX w (1) with q13z0|q13z1
              ·rcases ugX i (0) with q14z0|q14z1
               ·linarith only[hf,d0,bn,vn,eu,eqL,er0,s0,so2,q9z1,q11z0,q12z0,q14z0]
               ·rcases ugX ds (0) with q15z0|q15z1
                ·linarith only[hf,dt,bi,cn,eqL,er0,zlo,q0z0,q2z1,q3z1,q6z0,q7z1,q8z1,q10z0,q13z0,q14z1,q15z0]
                ·linarith only[hf,vn,iv,eu,eqL,er0,s0,det,q9z1,q11z0,q12z0,q15z1]
              ·linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q11z0,q12z0,q13z1]
             ·linarith only[hf,dt,bi,iv,eu,cn,eqL,er0,s0,so2,zlo,q0z0,q1z1x0,q2z1,q3z1,q6z0,q10z0,q12z1]
            ·linarith only[hf,dt,d0,bn,vn,eu,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q6z0,q7z1,q9z1,q11z1]
           ·linarith only[hf,q9z1,q10z1x1]
       ·rcases ugX i (0) with q7z0|q7z1
        ·rcases gl with q8z0|q8z1
         ·rcases ugX Lq (0) with q9z0|q9z1
          ·rcases ugX D (0) with q10z0|q10z1
           ·rcases ugX e (0) with q11z0|q11z1
            ·linarith only[hf,dt,bi,so,cn,eqL,er0,s0,det,so2,zlo,q0z0,q2z1,q3z1,q7z0,q8z0,q10z0,q11z0]
            ·rcases ugX S (0) with q12z0|q12z1
             ·rcases ugX Lq (-1) with q13z0|q13z1
              ·linarith only[hf,dt,ii,bi,iv,eu,kn,so,cn,eqL,b1,dlow,det,zlo,q0z0,q8z0,q12z0,q13z0]
              ·rcases ugX k (0) with q15z0|q15z1
               ·linarith only[hf,bn,vn,so,eqL,er0,q3z1,q7z0,q11z1,q13z1,q15z0]
               ·rcases q1z1x2 with q16z0|⟨q16z1x0,q16z1x1,q16z1x2⟩
                ·linarith only[hf,dt,ii,bi,eu,cn,eqL,det,so2,zlo,q0z0,q2z1,q8z0,q9z0,q12z0,q15z1,q16z0]
                ·linarith only[hf,dt,d0,ii,bi,eu,cn,eqL,so2,zlo,q0z0,q2z1,q8z0,q12z0,q13z1,q16z1x0,q16z1x1]
             ·linarith only[hf,dt,bi,vn,eu,kn,cn,eqL,er0,s0,so2,zlo,q0z0,q2z1,q3z1,q7z0,q8z0,q11z1,q12z1]
           ·linarith only[hf,dt,d0,ii,bn,vn,eu,rn,cn,eqL,s0,so2,zlo,q0z0,q8z0,q9z0,q10z1]
          ·linarith only[hf,dt,ii,bi,iv,eu,cn,eqL,s0,det,so2,zlo,q0z0,q1z1x0,q2z1,q6z1x0,q8z0,q9z1]
         ·linarith only[hf,dt,d0,bi,vn,eu,kn,cn,eqL,s0,so2,zlo,q0z0,q2z1,q6z1x1,q7z0,q8z1]
        ·rcases gl with q8z0|q8z1
         ·rcases ugX Lq (-1) with q9z0|q9z1
          ·linarith only[hf,dt,bi,iv,eu,kn,cn,eqL,b1,er0,s0,dlow,so2,zlo,q0z0,q3z1,q7z1,q8z0,q9z0]
          ·rcases ugX e (0) with q10z0|q10z1
           ·linarith only[hf,dt,d0,bn,vn,rn,cn,eqL,s0,so2,zlo,q0z0,q2z1,q7z1,q8z0,q9z1,q10z0]
           ·rcases ugX k (-1) with q11z0|q11z1
            ·linarith only[hf,bn,vn,iv,so,eqL,er0,q3z1,q9z1,q10z1,q11z0]
            ·rcases ugX S (0) with q12z0|q12z1
             ·rcases ugX ds (0) with q13z0|q13z1
              ·rcases ugX Lq (0) with q14z0|q14z1
               ·rcases ugX R (0) with q15z0|q15z1
                ·linarith only[hf,dt,bi,iv,eu,cn,eqL,er0,zlo,q0z0,q2z1,q7z1,q8z0,q11z1,q13z0,q14z0,q15z0]
                ·linarith only[hf,dt,vn,eu,so,cn,eqL,er0,zlo,q0z0,q2z1,q7z1,q8z0,q9z1,q11z1,q13z0,q15z1]
               ·linarith only[hf,dt,vn,eu,so,cn,eqL,er0,zlo,q0z0,q1z1x0,q2z1,q3z1,q6z1x0,q7z1,q8z0,q10z1,q13z0,q14z1]
              ·linarith only[hf,dt,bi,vn,eu,cn,eqL,er0,so2,zlo,q0z0,q2z1,q3z1,q7z1,q8z0,q10z1,q11z1,q12z0,q13z1]
             ·linarith only[hf,dt,bi,vn,eu,cn,eqL,er0,s0,det,so2,zlo,q0z0,q2z1,q3z1,q8z0,q10z1,q11z1,q12z1]
         ·linarith only[hf,dt,d0,bn,vn,eu,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z1,q6z1x1,q7z1,q8z1]
       ·rcases matchZ with ⟨q8z0x0,q8z0x1⟩|⟨q8z1x0,q8z1x1⟩
        ·rcases ugX e (0) with q9z0|q9z1
         ·linarith only[hf,dt,ii,bn,vn,rn,so,cn,s0,so2,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q9z0]
         ·rcases ugX w (0) with q10z0|q10z1
          ·rcases q1z1x2 with q11z0|⟨q11z1x0,q11z1x1,q11z1x2⟩
           ·rcases ugX S (0) with q12z0|q12z1
            ·linarith only[hf,dt,ii,bi,eu,cn,er0,det,zlo,q0z0,q3z1,q6z2x1,q6z2x2,q8z0x0,q9z1,q10z0,q11z0,q12z0]
            ·linarith only[hf,dt,bi,eu,cn,er0,s0,det,zlo,q0z0,q3z1,q6z2x1,q6z2x2,q8z0x0,q9z1,q10z0,q11z0,q12z1]
           ·linarith only[hf,dt,d0,ii,bi,eu,cn,s0,so2,zlo,q0z0,q6z2x1,q6z2x2,q8z0x0,q10z0,q11z1x0,q11z1x1]
          ·rcases ugX S (0) with q11z0|q11z1
           ·rcases ugX R (0) with q12z0|q12z1
            ·rcases ugX i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,er0,q6z2x1,q10z1,q12z0,q13z0]
             ·rcases ugX w (1) with q14z0|q14z1
              ·rcases ugX ds (0) with q15z0|q15z1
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
 ·rcases ugX B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,dt,d0,ii,bi,so,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q1z1]
theorem pay_basic79{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=999996*i-305624*b-1071292*v+582440*k+295693*r+377225*e-417552*w+96723*(a-a%2)+126329*c-112905*g+903269*D-797909*db-1015028*ds:=by
 obtain⟨_,_,_,_,_,en,_⟩:=h.base.1.toSite
 have le:(if 0<g then e else 0)<=e:=by split<;>simp [en]
 linarith only[le,pay_fit79 h m]
theorem pay_work79{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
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
  rcases zz0 with big|sm
  ·refine .inl ⟨big,?_⟩
   clear*-src1 vz iv big en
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
       ·rcases ugX N (0) with q10z0|q10z1
        ·linarith only[hf,hp,dt,bn,vn,so,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z2x1,q5z1,q10z0]
        ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,cn,nlo,s0,so2,zlo,q0z0,q3z1x1,q4z2x1,q9z0,q10z1]
       ·linarith only[hf,hp,dt,bn,vn,rn,so,nlo,c1,s0,so2,zlo,q0z0,q3z1x1,q4z2x1,q4z2x2,q5z1,q9z1x0]
    ·rcases ugX B (0) with q5z0|q5z1
     ·linarith only[hf,hp,dt,d0,bn,vn,so,a0,c1,eqL,b1,dlow,zlo,q0z0,q1z0x0,q1z0x1,q3z1x0,q3z1x1,q4z3x1,q5z0]
     ·rcases ugX r (10) with q6z0|q6z1
      ·linarith only[hf,vn,iv,an,q1z0x0,q3z1x0,q4z3x1,q4z3x2,q6z0]
      ·rcases ugX Lq (2) with q7z0|q7z1
       ·rcases ugX R (5) with q8z0|q8z1
        ·linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,eqL,er0,q1z0x0,q3z1x0,q4z3x1,q7z0,q8z0]
        ·rcases ugX w (19) with q9z0|q9z1
         ·rcases av1 with q10z0|q10z1
          ·rcases ugX R (6) with q11z0|q11z1
           ·linarith only[hf,hp,dt,d0,ii,a0,c1,eqL,b0,er0,dlow,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q5z1,q9z0,q10z0,q11z0]
           ·linarith only[hf,hp,dt,ii,a0,c1,eqL,b0,er0,dlow,zlo,zhi,q0z0,q1z0x0,q3z1x0,q4z3x1,q5z1,q9z0,q10z0,q11z1]
          ·linarith only[hf,hp,dt,d0,ii,bn,c1,eqL,s0,dlow,so2,zlo,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q5z1,q7z0,q9z0,q10z1]
         ·rcases size with q10z0|q10z1
          ·linarith only[hf,q1z0x0,q3z1x0,q10z0]
          ·rcases q10z1 with q11z0|⟨q11z1x0,q11z1x1⟩
           ·rcases ugX A (0) with q13z0|q13z1
            ·rcases ugX i (0) with q14z0|q14z1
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
            ·rcases ugX k (12) with q14z0|q14z1
             ·linarith only[hf,vn,eu,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases ugX R (5) with q15z0|q15z1
              ·rcases ugX Lq (3) with q16z0|q16z1
               ·rcases ugX i (0) with q19z0|q19z1
                ·rcases ugX w (21) with q20z0|q20z1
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
              ·rcases ugX Lq (3) with q16z0|q16z1
               ·rcases ugX R (6) with q17z0|q17z1
                ·rcases ugX A (0) with q18z0|q18z1
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z0,q15z1,q18z0]
                 ·rcases ugX w (22) with q19z0|q19z1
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
                  ·rcases ugX i (0) with q20z0|q20z1
                   ·rcases ugX A (1) with q21z0|q21z1
                    ·linarith only[hf,a1,er0,q4z3x1,q4z3x3,q9z0,q17z0,q19z1,q20z0,q21z0]
                    ·rcases ugX w (23) with q22z0|q22z1
                     ·linarith only[hf,hp,ii,cn,a0,eqL,b1,er0,dlow,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q7z1,q12z0,q13z0,q17z0,q21z1,q22z0]
                     ·linarith only[hf,eu,er0,q4z3x3,q9z0,q17z0,q20z0,q22z1]
                   ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q9z0,q12z0,q13z0,q14z1,q15z1,q16z0,q20z1]
                ·rcases q4z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                 ·linarith only[hf,q12z0,q18z0]
                 ·linarith only[hf,q1z0x0,q3z1x0,q18z1]
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z2]
                 ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q12z0,q13z0,q17z1,q18z3]
                 ·rcases ugX w (24) with q19z0|q19z1
                  ·linarith only[hf,dt,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z0,q17z1,q18z4,q19z0]
                  ·linarith only[hf,cn,a1,eqL,b1,dlow,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q12z0,q13z0,q18z4,q19z1]
               ·linarith only[hf,hp,ii,cn,a1,eqL,b1,dlow,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q6z1,q9z0,q12z0,q13z0,q16z1]
            ·rcases ugX v (0) with q15z0|q15z1
             ·rcases ugX R (5) with q16z0|q16z1
              ·rcases ugX i (0) with q17z0|q17z1
               ·linarith only[hf,eu,er0,q1z0x0,q3z1x0,q4z3x1,q4z3x3,q13z1,q16z0,q17z0]
               ·linarith only[hf,hp,dt,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q6z1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z0,q17z1]
              ·linarith only[hf,hp,dt,ii,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z0,q13z1,q15z0,q16z1]
             ·linarith only[hf,hp,dt,ii,cn,eqL,b1,dlow,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x2,q7z1,q9z0,q12z0,q13z1,q15z1]
           ·linarith only[hf,q4z3x0,q12z1]
           ·linarith only[hf,hp,bn,vn,iv,so,cn,a1,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q3z1x0,q3z1x1,q4z3x1,q4z3x2,q12z2]
           ·rcases ugX S (0) with q13z0|q13z1
            ·rcases ugX k (12) with q14z0|q14z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q4z3x3,q6z1,q7z1,q9z0,q14z0]
             ·rcases ugX R (6) with q15z0|q15z1
              ·rcases ugX Lq (3) with q17z0|q17z1
               ·rcases ugX ds (0) with q18z0|q18z1
                ·rcases ugX i (0) with q19z0|q19z1
                 ·rcases ugX R (5) with q20z0|q20z1
                  ·rcases av1 with q21z0|q21z1
                   ·rcases ugX w (21) with q22z0|q22z1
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
                  ·rcases ugX w (23) with q21z0|q21z1
                   ·rcases av1 with q22z0|q22z1
                    ·rcases ugX A (1) with q23z0|q23z1
                     ·rcases q11z2x1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8
                      ·linarith only[hf,q19z0,q24z0]
                      ·linarith only[hf,eqL,er0,zlo,zhi,q4z3x3,q7z1,q9z0,q19z0,q20z1,q24z1]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q9z0,q17z0,q18z0,q20z1,q22z0,q24z2]
                      ·linarith only[hf,er0,zlo,zhi,q20z1,q24z3]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q15z0,q18z0,q22z0,q23z0,q24z4]
                      ·linarith only[hf,q7z1,q24z5]
                      ·linarith only[hf,q17z0,q24z6]
                      ·linarith only[hf,q9z0,q24z7]
                      ·rcases ugX e (0) with q25z0|q25z1
                       ·rcases ugX A (0) with q26z0|q26z1
                        ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q18z0,q20z1,q22z0,q24z8,q26z0]
                        ·rcases ugX w (22) with q27z0|q27z1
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
               ·rcases ugX Lq (3) with q17z0|q17z1
                ·rcases ugX A (4) with q19z0|q19z1
                 ·rcases ugX R (7) with q20z0|q20z1
                  ·rcases ugX A (2) with q21z0|q21z1
                   ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q12z3,q13z0,q15z1,q16z0,q21z0]
                   ·rcases ugX ds (0) with q22z0|q22z1
                    ·rcases ugX k (13) with q23z0|q23z1
                     ·linarith only[hf,vn,eu,eqL,er0,q1z0x1,q4z3x3,q7z1,q9z0,q15z1,q23z0]
                     ·rcases q4z3x4 with q24z0|q24z1|q24z2|q24z3|q24z4
                      ·linarith only[hf,q22z0,q24z0]
                      ·linarith only[hf,q1z0x0,q3z1x0,q24z1]
                      ·linarith only[hf,hp,ii,cn,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q7z1,q9z0,q15z1,q16z0,q21z1,q22z0,q24z2]
                      ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q3z1x1,q4z3x1,q4z3x3,q7z1,q9z0,q15z1,q16z0,q22z0,q24z3]
                      ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q3z1x1,q4z3x1,q9z0,q16z0,q17z0,q20z0,q22z0,q23z1,q24z4]
                    ·linarith only[hf,hp,ii,eu,cn,eqL,b1,er0,dlow,q0z0,q3z1x1,q7z1,q9z0,q12z3,q13z0,q16z0,q20z0,q21z1,q22z1]
                  ·linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,s1,dlow,zlo,zhi,q0z0,q4z3x1,q7z1,q9z0,q13z0,q16z0,q19z0,q20z1]
                 ·rcases ugX k (14) with q20z0|q20z1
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
         ·rcases ugX S (0) with q10z0|q10z1
          ·rcases ugX C (0) with q11z0|q11z1
           ·linarith only[hf,eqC,c1,q9z1x0,q11z0]
           ·rcases ugX G (2) with q12z0|q12z1
            ·linarith only[hf,hp,dt,ii,bn,vn,so,a0,eqG,eqC,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x2,q10z0,q11z1,q12z0]
            ·rcases ugX B (3) with q13z0|q13z1
             ·linarith only[hf,hp,dt,bn,vn,so,an,eqG,eqC,eqL,b1,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q10z0,q11z1,q12z1,q13z0]
             ·rcases ugX Lq (8) with q14z0|q14z1
              ·linarith only[hf,hp,dt,d0,ii,bn,vn,an,c1,eqL,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x2,q10z0,q13z1,q14z0]
              ·rcases ugX C (1) with q15z0|q15z1
               ·linarith only[hf,hp,dt,ii,bn,iv,a0,eqC,c1,eqL,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q10z0,q14z1,q15z0]
               ·linarith only[hf,hp,dt,d0,bn,vn,iv,an,eqC,c1,b1,dlow,so2,zlo,q0z0,q3z1x1,q4z3x1,q4z3x3,q10z0,q15z1]
          ·linarith only[hf,hp,dt,bn,vn,a0,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q3z1x1,q4z3x1,q4z3x3,q9z1x0,q9z1x1,q10z1]
  ·rcases matchZ with ⟨q2z0x0,q2z0x1⟩|⟨q2z1x0,q2z1x1⟩
   ·rcases ugX R (-1) with q3z0|q3z1
    ·linarith only[hf,eu,rn,er0,q3z0]
    ·rcases ugX Lq (-1) with q4z0|q4z1
     ·linarith only[hf,hp,dt,ii,bn,iv,eu,kn,so,cn,eqL,b1,s0,dlow,det,zlo,q0z0,q2z0x0,q4z0]
     ·rcases ugX B (-1) with q5z0|q5z1
      ·linarith only[hf,b1,q4z1,q5z0]
      ·rcases ugX e (0) with q6z0|q6z1
       ·rcases q1z1x2 with q7z0|⟨q7z1x0,q7z1x1,q7z1x2⟩
        ·linarith only[hf,hp,dt,ii,bn,rn,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q6z0,q7z0]
        ·linarith only[hf,hp,dt,ii,bn,iv,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q6z0,q7z1x0,q7z1x1]
       ·rcases ugX R (0) with q7z0|q7z1
        ·rcases q1z1x2 with q8z0|⟨q8z1x0,q8z1x1,q8z1x2⟩
         ·rcases ugX Lq (0) with q9z0|q9z1
          ·rcases ugX S (0) with q11z0|q11z1
           ·rcases ugX w (0) with q12z0|q12z1
            ·linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q12z0]
            ·rcases ugX i (0) with q13z0|q13z1
             ·linarith only[hf,bn,vn,eu,so,eqL,er0,q7z0,q9z0,q12z1,q13z0]
             ·rcases ugX w (1) with q14z0|q14z1
              ·linarith only[hf,hp,dt,cn,eqL,er0,dlow,det,zlo,q0z0,q2z0x0,q3z1,q4z1,q5z1,q6z1,q8z0,q11z0,q13z1,q14z0]
              ·linarith only[hf,d0,bn,vn,iv,eu,eqL,er0,so2,q7z0,q9z0,q11z0,q14z1]
           ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,s0,dlow,det,zlo,q0z0,q2z0x0,q5z1,q7z0,q8z0,q9z0,q11z1]
          ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,s0,dlow,det,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q7z0,q8z0,q9z1]
         ·linarith only[hf,eu,er0,q7z0,q8z1x0]
        ·rcases ugX Lq (0) with q8z0|q8z1
         ·linarith only[hf,hp,dt,ii,bn,vn,eu,so,cn,eqL,er0,s0,dlow,so2,zlo,q0z0,q2z0x0,q5z1,q7z1,q8z0]
         ·linarith only[hf,hp,dt,ii,bn,iv,eu,cn,eqL,er0,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z0x0,q5z1,q7z1,q8z1]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,q2z1x0,q3z0]
    ·linarith only[hf,hp,dt,d0,ii,bn,vn,c1,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q2z1x0,q2z1x1,q3z1x0,q3z1x1]
    ·rcases q3z2x4 with q4z0|q4z1
     ·linarith only[hf,hp,dt,bn,vn,iv,rn,so,an,nlo,a0,c1,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z0]
     ·rcases ugX N (0) with q5z0|q5z1
      ·linarith only[hf,hp,dt,bn,vn,iv,so,nlo,c1,s0,det,zlo,q0z0,q2z1x0,q2z1x1,q3z2x1,q4z1,q5z0]
      ·rcases ugX G (1) with q6z0|q6z1
       ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,nlo,eqG,c1,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q5z1,q6z0]
       ·linarith only[hf,hp,dt,bn,vn,rn,so,nlo,eqG,c1,s0,so2,zlo,q0z0,q2z1x1,q3z2x1,q3z2x2,q4z1,q6z1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases ugX B (-1) with q1z0|q1z1
  ·linarith only[hf,hp,dt,d0,ii,rn,cn,a0,eqL,b1,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x4,q0z1x5,q1z0]
  ·linarith only[hf,hp,dt,d0,ii,bn,so,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q1z1]
theorem pay77_131_1{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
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
  rcases zz0 with big|sm
  ·refine .inl ⟨big,?_⟩
   clear*-src1 vz iv big en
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
     ·rcases ugX C (0) with q6z0|q6z1
      ·rcases ugX N (0) with q7z0|q7z1
       ·linarith only[hf,hp,dt,d0,bn,vn,cn,nlo,s0,so2,zlo,q0z0,q1z0x0,q1z0x1,q2z2x1,q3z1,q4z1x0,q4z1x1,q7z0]
       ·linarith only[hf,hp,dt,d0,ii,bn,vn,rn,nlo,eqC,c1,s0,so2,zlo,q0z0,q2z2x1,q6z0,q7z1]
      ·linarith only[hf,hp,dt,d0,bn,vn,iv,rn,nlo,eqC,s0,so2,zlo,q0z0,q2z2x1,q2z2x2,q3z1,q6z1]
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·linarith only[hf,q1z0x0,q3z0x0]
    ·rcases ugX B (0) with q4z0|q4z1
     ·linarith only[hf,hp,dt,bn,vn,so,an,a0,c1,eqL,b1,dlow,zlo,q0z0,q1z0x0,q1z0x1,q2z3x1,q3z1x0,q3z1x1,q4z0]
     ·rcases ugX r (10) with q5z0|q5z1
      ·linarith only[hf,dt,d0,vn,iv,a0,q1z0x0,q2z3x1,q2z3x2,q3z1x0,q5z0]
      ·rcases size with q6z0|q6z1
       ·linarith only[hf,q1z0x0,q3z1x0,q6z0]
       ·rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        ·rcases ugX Lq (2) with q8z0|q8z1
         ·rcases ugX R (5) with q9z0|q9z1
          ·linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q1z0x0,q2z3x1,q3z1x0,q8z0,q9z0]
          ·rcases ugX v (0) with q10z0|q10z1
           ·rcases ugX e (0) with q11z0|q11z1
            ·rcases ugX R (6) with q12z0|q12z1
             ·linarith only[hf,dt,d0,bn,vn,so,a0,eqL,er0,q1z0x0,q1z0x1,q2z3x1,q3z1x0,q8z0,q11z0,q12z0]
             ·rcases ugX A (0) with q13z0|q13z1
              ·linarith only[hf,hp,ii,bn,en,so,cn,a1,eqL,er0,s0,dlow,so2,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q10z0,q12z1,q13z0]
              ·linarith only[hf,hp,ii,bn,vn,en,so,cn,eqL,er0,s0,dlow,so2,q0z0,q3z1x1,q4z1,q7z0,q8z0,q12z1,q13z1]
            ·linarith only[hf,hp,dt,bn,vn,so,an,cn,eqL,er0,s0,dlow,so2,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z0,q9z1,q11z1]
           ·linarith only[hf,hp,dt,bn,iv,so,an,cn,eqL,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q3z1x0,q4z1,q8z0,q10z1]
         ·rcases posY with q9z0|q9z1|q9z2
          ·rcases q2z3x5 with q10z0|q10z1|⟨q10z2x0,q10z2x1⟩
           ·linarith only[hf,q1z0x0,q3z1x0,q10z0]
           ·linarith only[hf,q7z0,q10z1]
           ·rcases ugX Lq (3) with q11z0|q11z1
            ·rcases ugX k (12) with q13z0|q13z1
             ·linarith only[hf,vn,iv,eqL,q1z0x1,q2z3x3,q5z1,q7z0,q8z1,q13z0]
             ·rcases ugX R (5) with q15z0|q15z1
              ·rcases ugX v (0) with q16z0|q16z1
               ·rcases ugX i (0) with q17z0|q17z1
                ·rcases q10z2x0 with q18z0|q18z1|q18z2|q18z3|q18z4|q18z5|q18z6|q18z7|q18z8
                 ·linarith only[hf,q17z0,q18z0]
                 ·linarith only[hf,eqL,er0,q2z3x3,q5z1,q7z0,q8z1,q15z0,q17z0,q18z1]
                 ·linarith only[hf,eu,an,eqL,er0,q1z0x0,q2z3x1,q3z1x0,q11z0,q15z0,q18z2]
                 ·linarith only[hf,q5z1,q18z3]
                 ·linarith only[hf,eu,er0,q15z0,q18z4]
                 ·linarith only[hf,q8z1,q18z5]
                 ·linarith only[hf,q11z0,q18z6]
                 ·linarith only[hf,q7z0,q18z7]
                 ·rcases ugX w (21) with q19z0|q19z1
                  ·linarith only[hf,dt,ii,cn,eqL,er0,dlow,q0z0,q3z1x1,q4z1,q5z1,q7z0,q8z1,q9z0,q15z0,q16z0,q18z8,q19z0]
                  ·linarith only[hf,eu,er0,q2z3x3,q7z0,q15z0,q17z0,q19z1]
                ·linarith only[hf,hp,dt,cn,eqL,er0,dlow,q0z0,q3z1x1,q4z1,q5z1,q7z0,q9z0,q11z0,q13z1,q15z0,q16z0,q17z1]
               ·linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,dlow,q0z0,q2z3x2,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z0,q16z1]
              ·rcases av1 with q16z0|q16z1
               ·rcases ugX A (0) with q17z0|q17z1
                ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,zlo,zhi,q0z0,q2z3x1,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q17z0]
                ·rcases ugX R (6) with q18z0|q18z1
                 ·rcases ugX A (1) with q19z0|q19z1
                  ·rcases q10z2x1 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8
                   ·linarith only[hf,hp,vn,cn,a1,eqL,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z1,q19z0,q20z0]
                   ·linarith only[hf,vn,a1,eqL,er0,q1z0x1,q2z3x1,q2z3x3,q7z0,q8z1,q15z1,q19z0,q20z1]
                   ·linarith only[hf,hp,ii,cn,eqL,er0,dlow,zlo,q0z0,q3z1x1,q4z1,q7z0,q9z0,q11z0,q16z0,q17z1,q18z0,q20z2]
                   ·linarith only[hf,er0,zlo,zhi,q15z1,q20z3]
                   ·linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q16z0,q18z0,q19z0,q20z4]
                   ·linarith only[hf,q8z1,q20z5]
                   ·linarith only[hf,q11z0,q20z6]
                   ·linarith only[hf,q7z0,q20z7]
                   ·rcases ugX w (22) with q21z0|q21z1
                    ·linarith only[hf,ii,cn,eqL,er0,dlow,zlo,zhi,q0z0,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q17z1,q20z8,q21z0]
                    ·linarith only[hf,vn,a1,er0,q1z0x1,q2z3x1,q2z3x3,q7z0,q15z1,q19z0,q21z1]
                  ·rcases q2z3x4 with q20z0|q20z1|q20z2|q20z3|q20z4
                   ·linarith only[hf,q9z0,q20z0]
                   ·linarith only[hf,q1z0x0,q3z1x0,q20z1]
                   ·linarith only[hf,hp,ii,cn,a0,eqL,er0,dlow,q0z0,q2z3x1,q3z1x1,q4z1,q7z0,q8z1,q9z0,q15z1,q16z0,q19z1,q20z2]
                   ·rcases ugX w (23) with q21z0|q21z1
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
          ·rcases ugX Lq (3) with q10z0|q10z1
           ·rcases q2z3x5 with q11z0|q11z1|⟨q11z2x0,q11z2x1⟩
            ·linarith only[hf,q1z0x0,q3z1x0,q11z0]
            ·linarith only[hf,q7z0,q11z1]
            ·rcases sh with q12z0|q12z1|q12z2|q12z3
             ·rcases ugX R (5) with q13z0|q13z1
              ·rcases q2z3x4 with q14z0|q14z1|q14z2|q14z3|q14z4
               ·linarith only[hf,q12z0,q14z0]
               ·linarith only[hf,q1z0x0,q3z1x0,q14z1]
               ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q5z1,q7z0,q8z1,q9z2,q12z0,q13z0,q14z2]
               ·linarith only[hf,q9z2,q14z3]
               ·linarith only[hf,dt,cn,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q5z1,q7z0,q8z1,q9z2,q12z0,q13z0,q14z4]
              ·rcases ugX A (1) with q14z0|q14z1
               ·rcases q11z2x1 with q15z0|q15z1|q15z2|q15z3|q15z4|q15z5|q15z6|q15z7|q15z8
                ·linarith only[hf,hp,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z0,q13z1,q14z0,q15z0]
                ·linarith only[hf,a1,eqL,er0,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q13z1,q14z0,q15z1]
                ·linarith only[hf,hp,cn,a1,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q5z1,q7z0,q9z2,q10z0,q12z0,q15z2]
                ·linarith only[hf,er0,zlo,zhi,q13z1,q15z3]
                ·linarith only[hf,hp,cn,a1,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q14z0,q15z4]
                ·linarith only[hf,q8z1,q15z5]
                ·linarith only[hf,q10z0,q15z6]
                ·linarith only[hf,q7z0,q15z7]
                ·rcases ugX w (22) with q17z0|q17z1
                 ·rcases ugX A (0) with q18z0|q18z1
                  ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q13z1,q15z8,q18z0]
                  ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q7z0,q8z1,q9z2,q12z0,q13z1,q15z8,q17z0,q18z1]
                 ·linarith only[hf,a1,er0,q2z3x1,q2z3x3,q7z0,q9z2,q13z1,q14z0,q17z1]
               ·rcases q2z3x4 with q15z0|q15z1|q15z2|q15z3|q15z4
                ·linarith only[hf,q12z0,q15z0]
                ·linarith only[hf,q1z0x0,q3z1x0,q15z1]
                ·linarith only[hf,hp,cn,a0,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z0,q14z1,q15z2]
                ·linarith only[hf,q9z2,q15z3]
                ·rcases ugX R (6) with q16z0|q16z1
                 ·linarith only[hf,cn,a0,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q7z0,q8z1,q9z2,q12z0,q14z1,q15z4,q16z0]
                 ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q12z0,q14z1,q15z4,q16z1]
             ·linarith only[hf,q2z3x0,q12z1]
             ·linarith only[hf,hp,bn,vn,so,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x0,q2z3x1,q3z1x0,q3z1x1,q9z2,q10z0,q12z2]
             ·rcases ugX S (0) with q13z0|q13z1
              ·rcases ugX A (1) with q14z0|q14z1
               ·rcases ugX R (6) with q16z0|q16z1
                ·rcases ugX ds (0) with q17z0|q17z1
                 ·rcases q2z3x4 with q18z0|q18z1|q18z2|q18z3|q18z4
                  ·linarith only[hf,q17z0,q18z0]
                  ·linarith only[hf,q1z0x0,q3z1x0,q18z1]
                  ·rcases ugX R (5) with q20z0|q20z1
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
                    ·rcases ugX A (0) with q22z0|q22z1
                     ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q17z0,q20z1,q21z8,q22z0]
                     ·linarith only[hf,cn,eqL,b1,er0,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q17z0,q18z2,q20z1,q21z8,q22z1]
                  ·linarith only[hf,q9z2,q18z3]
                  ·rcases ugX k (13) with q19z0|q19z1
                   ·rcases ugX R (5) with q20z0|q20z1
                    ·linarith only[hf,cn,a1,eqL,b1,er0,dlow,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q5z1,q7z0,q8z1,q9z2,q17z0,q18z4,q20z0]
                    ·linarith only[hf,a1,eqL,er0,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q14z0,q19z0,q20z1]
                   ·linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q16z0,q17z0,q18z4,q19z1]
                 ·linarith only[hf,dt,q14z0,q17z1]
                ·linarith only[hf,hp,dt,ii,cn,a1,eqL,b1,er0,dlow,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q14z0,q16z1]
               ·rcases ugX k (14) with q15z0|q15z1
                ·rcases q2z3x4 with q16z0|q16z1|q16z2|q16z3|q16z4
                 ·linarith only[hf,hp,bn,vn,cn,a1,eqL,b1,dlow,so2,q0z0,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z3,q13z0,q15z0,q16z0]
                 ·linarith only[hf,q1z0x0,q3z1x0,q16z1]
                 ·linarith only[hf,hp,cn,a0,eqL,b1,dlow,q0z0,q1z0x1,q2z3x1,q3z1x1,q7z0,q8z1,q9z2,q12z3,q13z0,q14z1,q15z0,q16z2]
                 ·linarith only[hf,q9z2,q16z3]
                 ·rcases ugX k (13) with q17z0|q17z1
                  ·rcases ugX i (0) with q18z0|q18z1
                   ·linarith only[hf,a0,eqL,q2z3x1,q2z3x3,q7z0,q8z1,q9z2,q14z1,q17z0,q18z0]
                   ·linarith only[hf,cn,eqL,b1,s1,dlow,af,q0z0,q1z0x1,q2z3x1,q2z3x3,q3z1x1,q7z0,q8z1,q9z2,q13z0,q14z1,q16z4,q18z1]
                  ·linarith only[hf,d0,bn,cn,a1,eqL,b1,dlow,so2,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q13z0,q16z4,q17z1]
                ·linarith only[hf,hp,cn,a1,eqL,b1,s1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q7z0,q9z2,q10z0,q12z3,q13z0,q15z1]
              ·linarith only[hf,hp,ii,bn,cn,a1,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z0x1,q2z3x1,q7z0,q8z1,q9z2,q12z3,q13z1]
           ·linarith only[hf,hp,dt,bn,so,cn,a0,eqL,b1,dlow,zlo,zhi,q0z0,q1z0x1,q2z3x1,q2z3x3,q7z0,q9z2,q10z1]
        ·rcases ugX C (0) with q8z0|q8z1
         ·linarith only[hf,eqC,q7z1x0,q7z1x1,q8z0]
         ·rcases ugX G (2) with q9z0|q9z1
          ·linarith only[hf,hp,dt,d0,bn,vn,iv,a0,eqG,eqC,b1,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q8z1,q9z0]
          ·rcases ugX Lq (7) with q10z0|q10z1
           ·linarith only[hf,hp,dt,d0,bn,vn,so,a0,eqG,c1,eqL,b1,dlow,zlo,q0z0,q1z0x1,q2z3x1,q3z1x1,q9z1,q10z0]
           ·rcases ugX B (3) with q11z0|q11z1
            ·linarith only[hf,b1,q10z1,q11z0]
            ·rcases ugX Lq (8) with q12z0|q12z1
             ·linarith only[hf,hp,dt,ii,bn,vn,so,an,c1,eqL,s0,dlow,so2,zlo,q0z0,q2z3x1,q2z3x2,q11z1,q12z0]
             ·rcases ugX C (1) with q13z0|q13z1
              ·linarith only[hf,hp,dt,ii,bn,iv,an,eqC,c1,eqL,b1,s0,dlow,so2,zlo,zhi,q0z0,q2z3x1,q2z3x3,q12z1,q13z0]
              ·linarith only[hf,hp,dt,bn,vn,iv,so,an,a0,eqC,c1,b1,dlow,zlo,zhi,q0z0,q2z3x1,q2z3x3,q13z1]
  ·rcases ugX Lq (1) with q2z0|q2z1
   ·rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    ·rcases ugX Lq (0) with q4z0|q4z1
     ·rcases ugX B (-1) with q5z0|q5z1
      ·linarith only[hf,hp,dt,ii,bn,iv,rn,kn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q3z0x0,q5z0]
      ·linarith only[hf,hp,dt,ii,bn,vn,rn,so,cn,eqL,s0,dlow,so2,zlo,q0z0,q3z0x0,q4z0,q5z1]
     ·linarith only[hf,hp,dt,ii,bn,iv,rn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q3z0x0,q4z1]
    ·rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3,q4z1x4⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3,q4z2x4⟩|⟨q4z3x0,q4z3x1,q4z3x2,q4z3x3,q4z3x4,q4z3x5⟩
     ·linarith only[hf,q3z1x0,q4z0]
     ·linarith only[hf,hp,dt,ii,bn,vn,so,c1,eqL,b1,s0,dlow,so2,zlo,q0z0,q2z0,q3z1x0,q4z1x1]
     ·rcases q4z2x4 with q5z0|q5z1
      ·linarith only[hf,hp,dt,d0,bn,vn,iv,so,nlo,a0,c1,zlo,q0z0,q1z1x0,q3z1x0,q4z2x0,q4z2x1,q5z0]
      ·rcases ugX N (0) with q6z0|q6z1
       ·linarith only[hf,hp,dt,bn,vn,iv,so,nlo,c1,s0,det,zlo,q0z0,q3z1x0,q4z2x1,q5z1,q6z0]
       ·rcases ugX G (1) with q7z0|q7z1
        ·linarith only[hf,hp,dt,ii,bn,rn,so,nlo,eqG,c1,s0,det,so2,zlo,q0z0,q4z2x1,q6z1,q7z0]
        ·linarith only[hf,hp,dt,ii,bn,iv,rn,so,nlo,eqG,c1,s0,det,zlo,q0z0,q4z2x1,q5z1,q7z1]
     ·linarith only[hf,q1z1x0,q4z3x0]
   ·rcases gp with q3z0|⟨q3z1x0,q3z1x1,q3z1x2,q3z1x3,q3z1x4⟩|⟨q3z2x0,q3z2x1,q3z2x2,q3z2x3,q3z2x4⟩|⟨q3z3x0,q3z3x1,q3z3x2,q3z3x3,q3z3x4,q3z3x5⟩
    ·linarith only[hf,hp,dt,ii,bn,iv,cn,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q1z1x0,q2z1,q3z0]
    ·linarith only[hf,hp,dt,ii,bn,iv,c1,eqL,b1,s0,dlow,det,so2,zlo,q0z0,q1z1x0,q2z1,q3z1x0,q3z1x1]
    ·linarith only[hf,eqL,q2z1,q3z2x1]
    ·linarith only[hf,q1z1x0,q3z3x0]
 ·rcases ugX B (-1) with q1z0|q1z1
  ·linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  ·linarith only[hf,hp,dt,d0,ii,cn,a0,eqL,dlow,zlo,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q1z1]
theorem pay77_131_0{i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=999996*i-1124074*v+564927*k+351511*r+428468*e-415932*w+36992*(a-a%2)+133462*c-145357*g+1162883*D+14601*H-1897297*db-507108*ds:=by
 obtain⟨_,_,_,_,_,en,_⟩:=h.base.1.toSite
 have le:(if 0<g then e else 0)<=e:=by split<;>simp [en]
 linarith only[le,pay77_131_1 h m]
end
set_option maxHeartbeats 12000000 in
theorem uDiY(data:A.TerminalData B r)(input:NativeInputs A r)
  (cut pole T₀:K[X])(cn:cut≠0)(pn:pole≠0)(tn:T₀≠0)(moved:um0 data cut pole T₀)
  (j:ℕ)(level:4<=j)
  (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))
  (f:EL)(hf:rho data=f^(2^(j-2)))(hdr:rationalDerivative f=0):
  u9W (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) \/
  u9V (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (ujD D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:uADC data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
  obtain⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<- hr,hf,ord_pow x fn,pow,hv]
  exact⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 ·subst j
  obtain⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have pay72:=uCBD data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  ·left;left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using uCBL st)
  by_cases tiny:yDegree (terminalCoordinates A B r)<=13020
  ·right;left
   have bill:=sum75 data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8 dz cut pole T₀ cn pn tn moved
   refine⟨tiny,?_,?_,?_,?_,?_,?_,?_⟩
   ·have t:=bill 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 8990 0 16800 1200
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _=>by linarith only[pay0 st])
    simpa using t
   ·exact pay72 true (by simp [dz]) 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp)
     (by decide) (by decide) 0 0 (fun _=>by simp) (fun st=>by linarith only[payFit76 st])
   ·have t:=bill 999996 305624 1071292 582440 295693 (-377225) 417552 96723 126329 112905 903269 0 797909 1015028
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[pay_basic79 st mv])
    simpa using t
   ·have t:=bill 999996 0 1124074 564927 351511 (-428468) 415932 36992 133462 145357 1162883 14601 1897297 507108
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[pay77_131_0 st mv])
    simpa using t
   ·have t:=bill 96 64 160 50 30 (-144) 46 48 21 6 48 0 0 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
     (fun st mv=>by linarith only[payRange80 st mv])
    simpa using t
   ·intro lo
    have num:2^4*J.natDegree=524288+B.den.natDegree:=by
     have d:=(A.uln B input.bn input.width).2
     rw[gPow,natDegree_pow] at d
     exact d
    rw[<-umx (A:=A) (B:=B) (r:=r)] at lo
    have bd (sites:Finset L):(54496667:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites<=54496667*4354:=by
     have h:=ucG.mass80 A B J e Jn en gPow dPow num sites (by exact_mod_cast lo)
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
    have t:=bill 100000120 0 112254791 56196762 35299593 10625191 41392866 3208420 13294509 14670041 117360333 1531947 189085852 72372604
     (by decide) (by decide) (by decide) (by decide) 54496667 _ bd
     (fun st mv=>by linarith only[payMotion80 st mv])
    simpa using t
   ·by_cases lo:yDegree (terminalCoordinates A B r)<=4500
    ·exact Or.inl lo
    right
    have row:=pay72 true (by simp [dz])
    have num:2^4*J.natDegree=524288+B.den.natDegree:=by
     have d:=(A.uln B input.bn input.width).2
     rw[gPow,natDegree_pow] at d
     exact d
    let U:=alphaY (C A.eta) B.num B.den
    let M:ℕ:=(2097152+2131*U.natDegree)/4096
    have yyLo:4500<=U.natDegree:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at lo
     exact_mod_cast (lt_of_not_ge lo).le
    have yyHi:U.natDegree<17248:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at tiny
     exact lt_of_le_of_lt (by exact_mod_cast tiny:U.natDegree<=13020) (by decide)
    have mb (sites:Finset L):ucG.Mass (A.secondG B) U sites<=(M:ℤ):=by
     rcases ucG.pair76 A B 4 J e Jn en gPow dPow num sites (by decide) with wide|small|sharp
     ·exact(not_le_of_gt yyHi (by exact_mod_cast wide)).elim
     ·exact(not_lt_of_ge yyLo (by exact_mod_cast small)).elim
     change 4096*ucG.Mass (A.secondG B) U sites<=2097152+2131*(U.natDegree:ℤ) at sharp
     unfold M
     omega
    have upper (z:ℤ)(zp:0<=z)(sites:Finset L):
      (z:ℚ)*ucG.Mass (A.secondG B) U sites<=(z:ℚ)*(M:ℚ):=by
     have q:=Int.cast_le (R:=ℚ).mpr (mb sites)
     push_cast at q
     exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
    refine⟨M,(lt_of_not_ge lo).le,?_,?_,?_,?_,?_,?_⟩
    ·rw[<-umx (A:=A) (B:=B) (r:=r)]
     change 4096*(M:ℚ)<=2097152+2131*U.natDegree
     exact_mod_cast (show 4096*M<=2097152+2131*U.natDegree by unfold M;omega)
    ·refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
       7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using paySmall76 st)
     intro sites
     simpa only[Int.cast_ofNat] using upper 7235792 (by decide) sites
    ·refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
       2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
     intro sites
     simpa only[Int.cast_ofNat] using upper 2886696 (by decide) sites
    ·have t:=bill 999996 0 1124074 564927 351511 0 415932 36992 133462 145357 1162883 14601 1897297 507108
      (by decide) (by decide) (by decide) (by decide) 428468 _ (upper 428468 (by decide))
      (fun st mv=>by linarith only[pay77_131_1 st mv])
     simpa using t
    ·have t:=bill 999996 305624 1071292 582440 295693 572509 417552 96723 126329 112905 903269 0 797909 1015028
      (by decide) (by decide) (by decide) (by decide) 949734 _ (upper 949734 (by decide))
      (fun st mv=>by linarith only[pay_fit79 st mv])
     simpa using t
    ·have t:=bill 999996 0 1070214 550911 323236 716923 401848 51111 126392 131225 1049829 9876 1070214 648634
      (by decide) (by decide) (by decide) (by decide) 989672 _ (upper 989672 (by decide))
      (fun st mv=>by linarith only[pay_work79 st mv])
     simpa using t
  left;right
  have row:=pay72 true (by simp [dz])
  by_cases large:36000<=yDegree (terminalCoordinates A B r)
  ·right
   refine⟨large,?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using uCBE st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  left
  have mid:13020<=yDegree (terminalCoordinates A B r):=(lt_of_not_ge tiny).le
  refine⟨mid,?_⟩
  refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
    2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
  intro sites
  rw[<-umx (A:=A) (B:=B) (r:=r)] at large mid ⊢
  rcases ucG.evenCap79 A B J e Jn en gPow dPow num sites with high|low|sharp
  ·exact False.elim (large (by exact_mod_cast (le_trans (by decide:(36000:ℤ)<=65536) high)))
  ·exact False.elim ((not_lt_of_ge mid) (by exact_mod_cast (lt_of_lt_of_le low (by decide:(4500:ℤ)<=13020))))
  have qlow:=Int.cast_le (R:=ℚ).mpr sharp
  push_cast at qlow ⊢
  linarith only[qlow]
 have lvl:32<=((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5<=j by omega)
  exact_mod_cast hp
 have dr74:rationalDerivative (rho data)=0:=by
  have eq:(2:ℕ)^(j-2)=2^(j-3)*2:=by rw[<-pow_succ,show j-3+1=j-2 by omega]
  rw[hf,eq,pow_mul,uhJ]
 exact Or.inr (uCA6 data input cut pole T₀ cn pn tn moved j level lvl J e Jn en df gPow dPow he dr74)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitNativeEven53
section UnitStrong53
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStrong53
