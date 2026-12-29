import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
local notation "emb" =>(algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem zZO (f:Frame S 256 8192 a b p)
 (lo:4096< S.U.natDegree) (hi:S.U.natDegree<4480):
 Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=33:=by omega
 by_cases small:S.e.natDegree=16
 ·by_cases eq:S.U.natDegree=4224
  ·have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  ·have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
 ·let T:=S.U.natDegree-256*S.e.natDegree
  have low:512<=T:=by unfold T;omega
  have high:T<=4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
end NewGrid
structure xNv (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16->31000<=y\/192*m<=2097152+67*y
 level64_47:H=64->(y<=8320/\5*m<=8192+3*y)\/65536+z<=8*y
 level32_51:H=32->y<=15744->384*m<=2097152+16*z+131*y
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uAkU (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem Vnd (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
 (num:2^j*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L):
 let U:=alphaY (C A.eta) B.num B.den
 xNv ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
  (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_⟩
 ·intro hh
  have h4:j=4:=uAkU _ 4 hh
  subst j
  exact uCRN A B J e jn en gd ed num sites
 ·intro hh
  have h6:j=6:=uAkU _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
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
  ·have:=bound _ (f.witness (zZO f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=uAkU _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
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
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem uCbX (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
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
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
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
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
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
def u9V (x:ℕ->ℚ) (z db dt back δ:ℚ):Prop:=
 zi8 x z db δ back\/
 ∃P:ℤ,ubf.uwV P/\
  (32<=P/\T60.ji7 P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))/\
  ubf.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem uCA6 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (j:ℕ) (level:4<=j) (large:32<=((2^j:ℕ):ℤ))
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (hpower:xUC data j) (dr74:rationalDerivative (rho data)=0)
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
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds) ∪
   (terminalSupport (ext A.layer.next) ∪ terminalSupport (T60.ur9 A))
 let joint:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)];exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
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
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=uAXL A B input.bn input.width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.VZ7
  (fun f h y=>ucG.uADG.VTU (algebraMap BF64 _) f h y)
  A B j J e Jn en df gPow dPow num43 sites
 have levels:=(ubf.uASd j H rfl large).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':ubf.Line53) (lev:ubf.ubJ P H)
  (eligible:ubf.ub6 .even P d') (x:L) (_:x∈sites):
  0<=d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
   (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
   (uf0 j J x) (uem D x) (udQ D x) (ucY D x)
   (uhB D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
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
   change uf0 j J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))=
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero->uem D x=0:=by intro h;subst kind;exact up1 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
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
  obtain ⟨dz',_,good⟩:=valid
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
 refine ⟨min H 2048,levels,⟨le_min large (by decide),?_⟩,?_⟩
 ·constructor
  ·intro hp
   have hj:j=5:=by
    have val:H=32:=by omega
    have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
    exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
   subst j
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp[sites,hx]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp[sites,hx]
   have fees:=T60.Fqg data input J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine ⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   exact fees
  ·intro hp
   have hH:H=64\/H=128:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only [H];exact_mod_cast small
    omega
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp[sites,hx]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp[sites,hx]
   have fees:=T60.FBO data input j hj hH J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   have eq:min H 2048=H:=min_eq_left (by omega)
   refine ⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   rw[eq]
   exact fees
 simp only[terminalCoordinates]
 push_cast
 exact ⟨_,_,_,_,claim⟩
theorem uDiY (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (j:ℕ) (level:4<=j)
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
 EvenPlus (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
 u9V (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
  (ujD D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:xUC data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<- hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 ·subst j
  obtain ⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have pay72:=uCBD data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  ·left;left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using uCBL st)
  by_cases tiny:yDegree (terminalCoordinates A B r)<=4500
  ·right;left
   have bill:=sum75 data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8 dz cut pole T₀ cn pn tn moved
   refine ⟨tiny,?_,?_,?_,?_,?_⟩
   ·have t:=bill 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 8990 0 16800 1200
     (by decide) (by decide) (by decide) (by decide) (fun st=>by linarith only[pay0 st])
    simpa using t
   ·have t:=bill 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 8751 34 16991 0
     (by decide) (by decide) (by decide) (by decide) (fun st=>by linarith only[pay1 st])
    simpa using t
   ·exact pay72 true (by simp [dz]) 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp)
     (by decide) (by decide) 0 0 (fun _=>by simp) (fun st=>by linarith only[xJM st])
   ·have t:=bill 96 (-91) (-56) 50 30 (-80) 46 48 21 6 48 0 104 160
     (by decide) (by decide) (by decide) (by decide) (fun st=>by linarith only[xmj st])
    simpa using t
   ·have t:=bill 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 798112 7370 1485671 0
     (by decide) (by decide) (by decide) (by decide) (fun st=>by linarith only[xmK st])
    simpa using t
  left;right
  have row:=pay72 true (by simp [dz])
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  let sites77:=T60.why A B ∪ terminalSupport (rationalDerivative f₈/f₈)
  let p77:=T60.sitePoint77 A B 4 J f₈ 0 0
  have ac77:Site77.booked (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) sites77 p77:=by
   dsimp only [Site77.booked,p77,T60.sitePoint77]
   exact T60.account data input 4 J e Jn en gPow dPow df sites77 Finset.subset_union_left
  have deg77:=umx (A:=A) (B:=B) (r:=r)
  have fr77 : ∀ t,(p77 t).frame false 4 3:=fun t => by
   dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,p77,T60.sitePoint77]
   exact T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f₈ dz hf8 t
  have pl77 : ∀ t,(p77 t).place:=fun t => T60.sitePlace77 data input 4 J f₈ 0 0 t
  have ch77 : ∀ t,(p77 t).c=(p77 t).g-(p77 t).g % 32:=fun t => by
   dsimp only [p77,T60.sitePoint77]
   exact T60.charge16 (A:=A) (B:=B) J Jn gPow t
  have hmass77:ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites77=
   ∑ t ∈ sites77,if 0 < (p77 t).g then (p77 t).e else 0:=by
   simp only [ucG.Mass,p77,T60.sitePoint77,NativeAlphaData.terminalY]
  by_cases large:32000<=yDegree (terminalCoordinates A B r)
  ·right;right
   refine ⟨large,Site77.makeUpper (p:=p77) (S:=sites77) ac77 deg77 fr77 pl77 ch77
    (by simpa only [hmass77] using ucG.uA2fStrict A B J e Jn en gPow dPow num sites77),?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
    0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using uCBE st)
  by_cases mid:17248<=yDegree (terminalCoordinates A B r)
  ·right
   left
   refine ⟨mid,?_⟩
   refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
    2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
   intro sites
   rw[<-umx (A:=A) (B:=B) (r:=r)] at large mid ⊢
   rcases ucG.uA2fStrict A B J e Jn en gPow dPow num sites with high|⟨_,low|sharp⟩
   ·exact False.elim (large (by exact_mod_cast (le_trans (by decide:(32000:ℤ)<=36000) high)))
   ·exact False.elim ((not_lt_of_ge mid) (by exact_mod_cast low))
   have qlow:=Int.cast_le (R:=ℚ).mpr sharp
   push_cast at qlow ⊢
   linarith only[qlow]
  left
  let U:=alphaY (C A.eta) B.num B.den
  let M:ℕ:=(51200+53*U.natDegree)/100
  have yyLo:4500<=U.natDegree:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at tiny
   exact_mod_cast (lt_of_not_ge tiny).le
  have yyHi:U.natDegree<17248:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at mid
   exact_mod_cast (lt_of_not_ge mid)
  have mb (sites:Finset L):ucG.Mass (A.secondG B) U sites<=(M:ℤ):=by
   rcases ucG.pair76 A B 4 J e Jn en gPow dPow num sites (by decide) with wide|small|sharp
   ·exact (not_le_of_gt yyHi (by exact_mod_cast wide)).elim
   ·exact (not_lt_of_ge yyLo (by exact_mod_cast small)).elim
   change 4096*ucG.Mass (A.secondG B) U sites<=2097152+2131*(U.natDegree:ℤ) at sharp
   unfold M
   omega
  have upper (z:ℤ) (zp:0<=z) (sites:Finset L):
   (z:ℚ)*ucG.Mass (A.secondG B) U sites<=(z:ℚ)*(M:ℚ):=by
   have q:=Int.cast_le (R:=ℚ).mpr (mb sites)
   push_cast at q
   exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
  have log77:(∑ x ∈ sites77,(p77 x).D)<=-1:=by
   dsimp only [p77,T60.sitePoint77]
   rw [ucW _ sites77 Finset.subset_union_right]
   exact utG f8n dz
  refine ⟨M,?_,lt_of_not_ge mid,Site77.makePair (p:=p77) (S:=sites77)
   ac77 deg77 fr77 pl77 ch77 log77
   (by simpa only [hmass77] using ucG.pair76 A B 4 J e Jn en gPow dPow num sites77 (by decide)),?_⟩
  ·rw[<-umx (A:=A) (B:=B) (r:=r)]
   change 4500<=(U.natDegree:ℚ)/\100*(M:ℚ)<=51200+53*U.natDegree
   exact_mod_cast (show 4500<=U.natDegree/\100*M<=51200+53*U.natDegree by
    unfold M
    omega)
  ·refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
    7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using qPg st)
   intro sites
   simpa only[Int.cast_ofNat] using upper 7235792 (by decide) sites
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
